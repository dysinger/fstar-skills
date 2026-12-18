---
name: fstar-proofs
description: F* proof patterns — lemmas, SMTPat, induction, GADT type-refinement barriers, mutual rec, Ghost/effectful bridging, Z3 5.3.0 diagnostics, and common proof errors.
---

# F\* Proof Patterns

> **Toolchain:** F\* latest — Custard/Pulse, Z3 5.3.0, no KaRaMeL/Low\*.
> Cross-reference: [fstar index](../SKILL.md).

---

## 1. Lemma Structure

```fstar
(* Simple lemma *)
let lemma_add_comm (x y: int) : Lemma (x + y = y + x) = ()

(* With requires/ensures *)
let lemma_head_append (x: 'a) (xs: list 'a) (ys: list 'a) :
  Lemma (ensures (hd (x::xs @ ys) == x)) = ()

(* With SMTPat *)
let lemma_append_length (xs ys: list 'a) :
  Lemma (ensures length (xs @ ys) = length xs + length ys)
  [SMTPat (length (xs @ ys))] = ...

(* Recursive — induction *)
let rec lemma_append_assoc (xs ys zs: list 'a) :
  Lemma (ensures (xs @ ys) @ zs == xs @ (ys @ zs)) =
  match xs with
  | [] -> ()
  | h :: t -> lemma_append_assoc t ys zs
```

---

## 2. SMT Capabilities and Limits

### SMT CAN prove
- Concrete pattern matches, simple algebraic properties (commutativity)
- Non-recursive equivalences, `option`/`either` properties
- Arithmetic on bounded values, single-step unfolding of non-mutual `let rec`
- Equality substitution along `==` chains (after `lemma_eq_elim`)

### SMT CANNOT prove
- Quantified recursive list properties
- Non-linear arithmetic (multiplication/division/modulo on variables)
- Properties requiring induction over recursive types
- Chained roundtrip through compound combinators — needs explicit lemma chaining
- Multi-step mutual-rec unfolding (even in defining module)
- Congruence closure on mutual-rec symbols across module boundaries

---

## 3. SMTPat

### Construction rules
Z3 rejects patterns containing: function-valued arguments, unit values, `List.Tot.length` calls, `op_Subtraction` on `nat`. Working patterns: bare variables, concrete constructors.

### Trigger conflicts
Overlapping SMTPat patterns cause unpredictable SMT firing. Fix: one combined lemma per constructor.

### Performance
Each `[SMTPat]` fires in every SMT query across every importing module. Prefer explicit calls unless the lemma MUST fire automatically.

### Unfold lemma pattern
```fstar
let lemma_product_decode (c1 c2: codec a) (input: seq byte) : Lemma
  (ensures decode (Product c1 c2) input == ...)
  [SMTPat (decode (Product c1 c2) input)]
  = ()
```

---

## 4. Induction

### Induct on input, not fuel
Prefer `decreases` on the data being consumed, not a separate fuel counter. Fuel is opaque to SMT.

### List induction vs nat induction
Prefer induction on the output list rather than a count — avoids `n-1 : int` issues:
```fstar
let rec lemma_by_list (vs: list a) : Lemma (ensures ...) (decreases vs) =
  match vs with
  | [] -> ()
  | v :: tl -> lemma_by_list tl; ...
```

### Lexicographic decreases for mutual rec
```fstar
let rec lemma_dispatcher (c: codec a) ...
  : Lemma ... (decreases %[depth c; 0; 0])
and lemma_aux (c: codec a) (vs: list a) ...
  : Lemma ... (decreases %[depth c; 1; List.Tot.length vs])
```

---

## 5. SMT Context Pollution

A module opening another with many SMTPat lemmas can prevent SMT from proving even trivial recursive properties. **Fix**: isolate lemmas in a clean module that does NOT open the polluted one.

---

## 6. Prop-Valued Predicate Without hasEq

When a proof requires equality on a type without `hasEq`, use `prop` instead of `bool`:

```fstar
(* WRONG — bool needs hasEq *)
let wfcv (v: a) : bool = v == x   (* Error: hasEq a not found *)

(* RIGHT — prop equality is always available *)
let wfcv_prop (v: a) : prop = v == x
```

`prop` uses `==` (propositional equality) — no `hasEq` needed. Must be standalone `let rec` — mutual-rec functions are opaque to SMT.

---

## 7. Ghost/effectful bridge (Error 53)

**Error 53** comes from trying to compute a `Ghost`/`GTot` value inside an
effectful body and pass it to a `Lemma` as if it were an ordinary one: the
ghost effect is not a sub-effect of the pure/effectful one it is used from.

**Fix**: make the fact a **parameter of the lemma**, so the caller passes the
value in and the lemma only *states* over it:

```fstar
let lemma_bridge (buf: buffer byte) (s: Seq.seq byte) : Lemma
  (requires ... s == spec ...) (ensures ...) = ()

(* at the call site *)
let s0 = view buf in            (* the view is a pure expression — no capture *)
lemma_bridge buf s0             (* OK: the fact travels as an argument *)
```

The general shape is the same as Pulse's `pts_to` view: the state is not
*captured* mid-body (there is no heap snapshot to re-read), it is a **pure
value threaded as an argument**.  Never compute a `Seq.slice` from inside the
effectful body and hand it to a pure lemma as if it were connected to the
post-state — pass it in.

### Pure-spec bridge (eliminating recursive effectful decoders)

A recursive decoder in an effectful language creates a fresh state view per
recursive call, and SMT cannot equate those with the outer post-state.
**Fix**: eliminate the recursion from the effectful layer.  Pipeline:
`effectful read → lemma bridge → pure spec → convert result`.

### Encode→decode roundtrip (post-condition chaining)

SMT cannot chain: `encode` post-condition → pure roundtrip lemma → `decode`
post-condition, when both post-conditions are about buffers.  The encode
post-condition describes a slice; the decode post-condition references
individual buffer indices.  SMT cannot connect the slice equality to the index
lookups through a pure lemma call.

**Fix**: write structural roundtrip lemmas that inline the encode logic (the
explicit buffer writes) and call the pure roundtrip lemma directly.  Do NOT
call the encode/decode implementations and attempt post-condition chaining.
The individual functions remain verified via their own post-conditions; the
structural lemma proves the roundtrip property without an SMT bridge gap.

### Buffer slice to index bridging

SMT cannot connect `Seq.slice s off (off+n) == expected` to `b.(off) ==
expected_0`.  Slice equality does not automatically imply element-wise equality
over the buffer's index view — the read view is an uninterpreted function when
it appears outside the separation-logic context.

**Fix**: write a pure `Lemma` over the **view** `s`, parameterized by the
values (not by the state):

```fstar
let lemma_slice_index_match (w: wire_addr) (s: Seq.seq U8.t) (off: nat) : Lemma
  (requires
    off + 4 <= Seq.length s /\
    Seq.slice s off (off + 4) `Seq.equal` Seq.seq_of_list (encode_spec w))
  (ensures
    Seq.index s off == w.octet0 /\
    Seq.index s (off + 1) == w.octet1 /\
    Seq.index s (off + 2) == w.octet2 /\
    Seq.index s (off + 3) == w.octet3)
  = Seq.lemma_index_slice s off (off + 4) 0;
    Seq.lemma_index_slice s off (off + 4) 1;
    Seq.lemma_index_slice s off (off + 4) 2;
    Seq.lemma_index_slice s off (off + 4) 3;
    ()

let lemma_decode_match (w: wire_addr) (s: Seq.seq U8.t) (off len: U32.t)
  : Lemma (requires ... Seq.slice s ... == encode_spec ...) (ensures True)
  = lemma_slice_index_match w s (U32.v off)
```

Key points:
- `Lemma` (Ghost) CAN call `Seq.lemma_index_slice` (also Ghost) — no barrier
- The lemma takes the **view** as an explicit parameter; it does not capture state
- The caller supplies the view (`pts_to` in Pulse), so the post-condition
  connects to the buffer reads
- `Seq.index s off` is definitionally the element the buffer read returns when
  `pts_to b s` holds, so the lemma's post-condition connects to buffer reads
- Pattern works for any fixed-size structure: just extend the lemma for more indices

---

## 8. Error Position Handling

In compound decode functions, error positions from recursive calls are ABSOLUTE positions. Pass through without shifting:
```fstar
(* WRONG — double-counts *)
| Inl err -> Inl ({err with pos = U32.add err.pos n1})
(* CORRECT *)
| Inl err -> Inl err
```

---

## 9. `--admit_smt_queries` Hazards

### Parameter-order bugs silently masked
Adjacent `nat`/`int` parameters can be swapped undetected — `nat <: int` but `int` is NOT `<: nat`. `--admit_smt_queries true` admits the subtyping failure. **Detection**: remove the flag, check for Error 19.

### Admit scope narrowing
Use `--admit_smt_queries true` with `--split_queries always` to admit only stubborn branches. Document which branches fail. Goal: shrink admit scope to zero.

---

## 10. GADT Proof Patterns

### Type refinement not visible to SMT
When pattern-matching a GADT, the type-checker knows type index equalities but SMT does NOT. **Fix**:
```fstar
| UInt8 ->
    assert (a == int);           (* SMT sees this *)
    let v_int : int = v in       (* type-checker coerces *)
    concrete_lemma v_int rest
```

Use `--split_queries always` so each branch is independent.

### GADT `#a` binder must be named
```fstar
(* WRONG — let vs : list a = v uses outer a, producing list (list a) *)
| Count _ c' -> let vs : list a = v in helper c' vs

(* RIGHT — #a_elem binds inner element type *)
| Count #a_elem n c' -> let vs : list a_elem = v in helper #a_elem c' vs
```

### GADT opacity — affects all function types
SMT cannot evaluate `let rec` functions at polymorphic GADT constructors. **What works**: monomorphic type parameters, functions recursing on the list not the codec. **What fails**: polymorphic `Count n ec` case, SMTPat lemmas with `()` body referencing definitional equality.

**Fix**: Mutual-rec list companions:
```fstar
let rec wfcv_prop (c: codec a) (v: a) : Tot prop =
  match c with
  | Count n c' -> ... wfcv_prop_of_list c' (v <: list _)
  ...
and wfcv_prop_of_list (c: codec a) (vs: list a) : Tot prop =
  match vs with
  | hd :: tl -> wfcv_prop c hd /\ wfcv_prop_of_list c tl
  | [] -> True
```

### Bridge lemma pattern
When a chain lemma proves the ensures for an explicit constructor but the dispatcher uses generic `c`:
```fstar
let lemma_bridge_product (c: codec (a & b)) (c1: codec a) (c2: codec b)
  (v: a & b) (eq_c: squash (c == Product c1 c2)) : Lemma ...
  = ()
```
Call with `let eq_c : squash (c == Product c1 c2) = () in lemma_bridge_product ...`.

### Mutual-rec — no cross-module congruence closure
Mutual-rec functions get opaque SMT symbols in importing modules. Congruence closure does not apply. **Workarounds**: (1) avoid cons-pattern matching — use `if` guards and `List.Tot.hd`/`tl`, (2) prove lemmas in the defining module, (3) use standalone (non-mutual) recursion.

### GADT vs value-parameter architecture
LowParse uses function types + records, not a GADT. Combinators take parsers as VALUE parameters — SMT can call them directly. **Lesson**: when SMT must extract properties from a compound structure, represent it as a **value** taking sub-properties as arguments, not as a type-indexed constructor.

---

## 11. Seq Lemma Recipes

```fstar
(* Slice after encoded prefix *)
let lemma_slice_after_prefix (enc rest: seq byte) : Lemma
  (ensures slice (enc ++ rest) (length enc) (length (enc ++ rest)) == rest)
  = lemma_len_append enc rest; lemma_eq_intro ...

(* Slice of cons *)
let lemma_slice_cons (x: 'a) (s: seq 'a) : Lemma
  (ensures slice (cons x s) 1 (length s + 1) == s)

(* Bytes self-prefix *)
let rec lemma_bytes_self_prefix (bs: list byte) (rest: seq byte) : Lemma
  (ensures bytes_decode bs (seq_of_list bs ++ rest) == Inr ((), length bs))

(* Cons-append interchange *)
let lemma_seq_cons_append (x: 'a) (s1 s2: seq 'a) : Lemma
  (ensures cons x s1 ++ s2 == cons x (s1 ++ s2))
  [SMTPat (cons x s1 ++ s2)]
```

Use `==` not `Seq.equal` in ensures — give SMT a substitution path with `lemma_eq_elim` in the body.

### Seq abstraction barrier (cross-module)

`FStar.Seq.fsti` hides the concrete representation (`MkSeq (list a)`).
All `seq` operations (`append`, `cons`, `create`, `seq_of_list`,
`seq_to_list`) are OPAQUE from any module that opens `FStar.Seq`
(which is every module).  This is the same fundamental problem as
`noeq type` field opacity (§18) — definitional equalities that hold
within `FStar.Seq.Base.fst` cannot be proven from outside.

**Consequence (REVISED)**: `seq_to_list (seq_of_list l ++ s) ==
l @ seq_to_list s` was ORIGINALLY recorded as unprovable, but it IS provable
0-admit by induction on [l] using the TRANSPARENT internal stdlib bridges
[FStar.Seq.Base.lemma_seq_of_list_cons], [FStar.Seq.Properties.append_cons],
and [FStar.Seq.Base.lemma_seq_to_list_cons] (each a transparent [= ()] in
[FStar.Seq.Base.fst]).  The proven form is a bridge lemma
`lemma_seq_to_list_of_list_append` (precedent: a 16-element wire-format
structure proved it under `--z3rlimit 2000`).
The earlier "unprovable" claim conflated SMT's failure to chain these
automatically with genuine unprovability — the explicit internal-bridge chain
proves it.  This is the bridge a [Seq.seq_to_list]-at-the-boundary decoder
needs for a GENERAL-[r] roundtrip (§60).

**Fix**: for a [seq_of_list]-prefix, bridge with
`lemma_seq_to_list_of_list_append l s`; for
fully-general [Seq.append s1 s2] (both symbolic), the distribution fact is
STILL unproven.  Prefer Seq-native scans ([Seq.index]/[tail])
for single-byte content; use [seq_to_list]-at-the-boundary + the bridge only
where a multi-byte delimiter forces list-level lookahead (§60).

### Seq↔list index bridging — `lemma_seq_of_list_index`

`Seq.index (Seq.seq_of_list l) k` requires unfolding `k` cons layers
of `l`.  SMT can unfold ~12 layers; for deeper lists (e.g., a 16-element
wire format), `Seq.index (seq_of_list l) k` is uninterpreted for
k >= 13.

**The bridge lemma** ([FStar.Seq.Properties.lemma_seq_of_list_index]):

```fstar
val lemma_seq_of_list_index (#a:Type) (l:list a) (i:nat{i < List.Tot.length l})
  : Lemma (Seq.index (Seq.seq_of_list l) i == List.Tot.index l i)
```

This converts the opaque `Seq.index (seq_of_list ...)` into
`List.Tot.index`, which [assert_norm] CAN compute (normalizer handles
arbitrary-depth list indexing, SMT cannot).

**Full 3-step per-index chain** (for 16-byte slice-to-index bridging):
1. `Seq.lemma_index_slice s off (off+16) k` — slice index → buffer index
2. `Seq.Properties.lemma_seq_of_list_index l k` — seq_index → list_index
3. `assert_norm (List.Tot.index l k == expected_k)` — normalizer computes value
4. `assert (Seq.index s (off+k) == expected_k)` — SMT chains 1-3

Use `--split_queries always` and `--z3rlimit 400` — each of the 16
indices proves in its own SMT query.

**When to apply**: Any lemma bridging `Seq.equal` on a slice of >12
elements to individual `Seq.index` equalities.  For <=4 elements, the
simpler 4-call `Seq.lemma_index_slice` pattern (`lemma_slice_index_match`)
works directly.

---

## 12. Common Errors

| Error | Cause | Fix |
|---|---|---|
| 19 (subtyping) | GADT type index mismatch | `assert (a == T); let v_T : T = v; lemma(v_T)` |
| 19 (#a binder) | Unnamed existential type parameter | `Count #a_elem n c'` — name the binder |
| 19 (int/nat) | `nat - nat` returns `int` | `if a >= b then a - b else 0` |
| 53 (Ghost/effectful) | Computing Ghost in an effectful body, passing it to a Lemma | Pass the state view to the lemma as an argument (§7) |
| 56 (bound variable) | `FStar.Int.Cast` refined return used in an effectful body | Wrap in `inline_for_extraction Tot` helper |
| 66 (implicit) | GADT + Type0-valued return function | Explicit `#a1 #a2` on `fst`/`snd` |
| 72 (identifier not found) | Forward reference in `#push-options` block | Move definition before call site; `val` declarations don't always help in `.fst` files with nested push-options |
| 168 (nested push) | `#push-options` inside match branch | Extract to separate lemma function |
| 189 (loop API) | Wrong `while`/`for` API | See [fstar-lang §15](../fstar-lang/SKILL.md) for `decreases`/`else`-branch shape; Pulse loop syntax is in [fstar-build §15](../fstar-build/SKILL.md) |
| 189 (Seq.length on list) | `open FStar.Seq` shadows `List.Tot.length` — `length (r: list byte)` resolves to `Seq.length` which expects `seq` | Use `List.Tot.length` or `L.length` explicitly; never bare `length` on `list` refinements when `FStar.Seq` is opened |
| 242 (local rec) | Local `let rec` not SMT-encoded | Use top-level `let rec` or `List.Tot.fold_right` |
| 297 (or-pattern) | Different type bindings in GADT or-pattern | Split into separate cases |

---

## 13. Common Gotchas

- `else` of `if i < n` gives `~(i < n)`, NOT `i >= n`. Use positive condition: `if i >= n then ... else ...`
- `nat - nat` returns `int`. Guard with `if a >= b`.
- `a * b` IS multiplication, with no `open` (`FStar.Mul` no longer exists). A pair type is `a & b`.
- `decreases` must be on the SAME LINE as the return type for 3+ parameter functions.
- Pure effect name: a constructor named `Pure` shadows `Prims.Pure`. Use `Tot` or fully-qualified `Prims.Pure`.
- `Seq.equal` in ensures: SMT doesn't substitute. Use `==` with `lemma_eq_elim` in the body.

---

## 14. SMT and List `@` (Append) — The Cons-Only Rule

**Critical lesson**: SMT cannot reason through `@` (list append)
in encode/decode chains. When encode produces output via `[chars] @ rest` and
decode consumes it via `bytes @ tl`, the SMT cannot unfold the definitions
through the append — even for concrete list lengths.

### The fix: explicit cons everywhere

Eliminate ALL `@` from both encode and decode. Use explicit `::` (cons) chains:

```fstar
(* BEFORE — SMT cannot chain through @ *)
let encode (bs: list byte) : list byte =
  match bs with
  | b0::b1::b2::rest -> [c0; c1; c2; c3] @ encode rest

let decode (bs: list byte) : option (list byte) =
  match bs with
  | c0::c1::c2::c3::rest ->
    (match decode_group ... with
     | Some bytes ->
       (match decode rest with
        | Some tl -> Some (bytes @ tl)))

(* AFTER — SMT can unfold everything directly *)
let encode (bs: list byte) : list byte =
  match bs with
  | b0::b1::b2::rest -> c0 :: c1 :: c2 :: c3 :: encode rest

let decode (bs: list byte) : option (list byte) =
  match bs with
  | c0::c1::c2::c3::rest ->
    (match decode_group ... with
     | Some bytes ->
       (match decode rest with
        | Some tl ->
          (match bytes with
           | [b0;b1;b2] -> Some (b0 :: b1 :: b2 :: tl)))
```

### Result

With cons-only encode/decode, roundtrip induction requires only:
- One group-content lemma per block size
- One recursive call (IH)

No structural lemmas (`encode_append`, `encode_expand`, `decode_unfold`) needed.
The SMT sees through the list structure directly.

### When to apply

Any verified codec, parser, or printer that concatenates encoded output with `@`.
Append is opaque to SMT; cons is transparent. Do NOT apply to list proofs using
`List.Tot.Properties` — those already have append lemmas.

### List Index Through Symbolic Prefix — `lemma_index_append_suffix`

**Critical lesson**:
SMT CANNOT normalize `L.index (l1 @ l2) i` where `l1` is symbolic
(even with a known length refinement).  `L.index` is opaque through `@`.

**The fix**: decompose the list into `l1 @ l2` where `l2` is a
**fully concrete** list (e.g., `[0x13uy;0x03uy;0x00uy]`), then use:

```fstar
let rec lemma_index_append_suffix (#a:Type) (l1 l2: list a) (k: nat {k < L.length l2})
  : Lemma (ensures L.index (l1 @ l2) (L.length l1 + k) == L.index l2 k)
    (decreases l1)
  = match l1 with | [] -> () | _ :: t -> lemma_index_append_suffix t l2 k

let rec lemma_index_append_prefix (#a:Type) (l1 l2: list a) (i: nat {i < L.length l1})
  : Lemma (ensures L.index (l1 @ l2) i == L.index l1 i)
    (decreases l1)
  = match l1 with | [] -> () | h :: t -> if i = 0 then () else lemma_index_append_prefix t l2 (i - 1)
```

**Pattern**: Build the body as explicit `l1 @ l2` segments where each
`l2` is concrete.  Call `append_length l1 l2` first to expose the
length, then `lemma_index_append_suffix l1 l2 k` to bridge to the
concrete byte.  SMT then normalizes `L.index [0x13uy;0x03uy;0x00uy] 0`
directly.

**Requirements**:
- `l1` needs a length refinement so SMT knows `L.length l1` (pass as
  `random: list byte {L.length random = 32}`)
- `l2` MUST be fully concrete (`[0x13uy; 0x03uy]`, not `p4 @ p5`)
- Call `append_length l1 l2` BEFORE the suffix lemma call (in the same
  SMT query if possible; `--split_queries always` may separate them)
- Works up to ~2 layers of symbolic prefix.  5+ layers of chained
  `append_length` + lemma calls exceeds SMT capacity

**Does NOT work for**: multi-layer nested `@` with symbolic segments
at every layer (e.g., `p1 @ random @ p3 @ pub @ p5`).  For those,
use `--admit_smt_queries true` and document the empirical validation
(test vectors, integration tests).

---

## 15. Codec Record Field Opacity Across Modules

**Critical lesson**: Codec record fields defined in
the codec library's types module have DIFFERENT transparency characteristics
when accessed from other modules.

| Field | Transparent? | Notes |
|---|---|---|
| `.enc` | YES | SMT can evaluate `c.enc v` and prove equalities about it |
| `.dec` | YES | SMT can evaluate `c.dec s` for concrete inputs |
| `.wfcv` | NO | Lambda in a `noeq type` record — SMT treats as uninterpreted |
| `.wfcv_prop` | NO | Same — opaque lambda, needs connector lemmas |
| `.rest_cond` | NO | Same — opaque lambda, needs connector lemmas |
| `.roundtrip` | NO | Lemma-typed field — requires clause uses opaque fields above |

### Consequence

You CANNOT call `addr_codec.roundtrip v Seq.empty` from another module and
expect SMT to discharge the requires clause. The requires clause references
`.wfcv`, `.wfcv_prop`, and `.rest_cond` which are ALL opaque. SMT cannot
prove them.

### Fix: the list-level proof pattern

Write explicit list-level encode/decode functions (no codec combinators),
prove roundtrip via direct structural induction, then bridge to the codec
via `lemma_codec_enc_eq_list` (which uses transparent `.enc` field).

```fstar
(* List-level roundtrip — proven by induction on the data structure *)
let lemma_addr_list_roundtrip (v: addr) : Lemma
  (decode_addr_list (encode_addr_list v) == Some (v, length (encode_addr_list v)))
  = ...

(* Bridge: encoder is transparent, so SMT proves this equality *)
let lemma_codec_enc_eq_list (v: addr) : Lemma
  (addr_codec.enc v == seq_of_list (encode_addr_list v))
  = ()

(* Final roundtrip: chain the bridge with the list-level proof *)
let lemma_roundtrip (v: addr) : Lemma
  (ensures addr_codec.dec (addr_codec.enc v ++ empty) == Inr (v, |enc v|))
  = lemma_addr_list_roundtrip v;
    lemma_codec_enc_eq_list v;
    lemma_seq_of_list_length (encode_addr_list v)
```

### `product` combinator internal assertions

The `product` combinator's `.roundtrip` field contains internal `assert`
statements about `c1.rest_cond` and `c2.rest_cond`. These pass at DEFINITION
time (where `c1`, `c2` are generic — SMT treats `c1.rest_cond` as
uninterpreted and the assertion passes vacuously). But at CALL time with
CONCRETE codecs, the assertions ARE checked and SMT cannot discharge them
because `.rest_cond` is opaque. The `--admit_smt_queries true` flag hides
this failure. The list-level pattern bypasses the entire combinator chain.

### ⚠️ Bridge lemma fragility — `()` body breaks across F*/Z3 versions

**Critical lesson**: The `()`-body bridge lemma above is
fragile.  Codecs built on it have broken silently when
F*/Z3 was updated — what passed at one rlimit fails at a much higher one.

**Why**: The `()` body asks SMT to normalize the entire combinator chain
(`byte_val` → `product` → `map_` → `digits_to_int`) and equate it to a
list-append chain.  Even though `.enc` fields are transparent, the chain
is deep and Z3 resource limits vary across versions.

**Fix: structural bridge proof**.  Decompose the encoder chain step by
step instead of relying on `()`:

```fstar
#push-options "--z3rlimit 400 --split_queries always"
let lemma_codec_enc_eq_list (v: addr) : Lemma
  (addr_codec.enc v == seq_of_list (encode_addr_list v))
  = let o0 = digits_encode (U8.v v.octet0) in
    let o1 = digits_encode (U8.v v.octet1) in
    let o2 = digits_encode (U8.v v.octet2) in
    let o3 = digits_encode (U8.v v.octet3) in
    let expected = seq_of_list (o0 @ [0x2Euy] @ o1 @ [0x2Euy] @
                                o2 @ [0x2Euy] @ o3) in
    assert (addr_codec.enc v == expected);
    ()
#pop-options
```

This breaks the problem into pieces (one `let` per octet).  For maximum
robustness, add `Seq.lemma_eq_intro` or `assert_norm` per combinator layer.

**Test after F* updates**: Run a full check after ANY toolchain update.
If rlimit needs bumping, the proof is drifting — add structural steps.

---

## 16. Fixed-Size Structure Pattern

For codecs with a FIXED number of fields (not recursive):

1. **Encode**: Use `digits_encode` / `encode_hex_group` directly (no `map_`,
   `product`). Concatenate with explicit structure (eventually `::` cons-only,
   see §14).

2. **Decode**: Use `digits_to_int_decode_go` / `decode_hex_group` directly.
   Write the decode function in `if None?` / `Some?.v` style — SMT can follow
   this better than nested `match` expressions:

```fstar
(* PREFERRED — SMT can follow explicit control flow *)
let decode (bs: list byte) : option (t & nat) =
  let step0 = decode_field1 bs in
  if None? step0 then None
  else
    let (v0, n0) = Some?.v step0 in
    let after0 = drop n0 bs in
    if length after0 < 1 || hd after0 <> 0x2Euy then None
    else ...

(* AVOID — nested match is opaque to SMT *)
let decode (bs: list byte) : option (t & nat) =
  match decode_field1 bs with
  | None -> None
  | Some (v0, n0) ->
    match ... with ...
```

3. **Roundtrip lemma**: Chain field-level roundtrips with explicit `assert`
   statements showing each intermediate `drop` / `hd` / decode result.

4. **Field-level roundtrip**: Call `lemma_digits_decode_encode_roundtrip`
   directly with the CORRECT `max_len` value (e.g., `3` for digits), NOT
   `digits_to_int.roundtrip` which has a shadowing bug (see §17).

---

## 17. `digits_to_int` Shadowing Bug and Workaround

### The bug

In the codec combinator library's types module, `digits_to_int` defines:

```fstar
let digits_to_int (n: pos) (f: int -> bool) : codec int = {
  ...
  rest_cond = (fun v r ->
    let n = nat_of_int v in              // SHADOWS the `n: pos` parameter!
    List.Tot.length (digits_encode n) = n \/  // BUG: compares length to VALUE
    Seq.length r = 0 \/                        // (should compare to max_len)
    (Seq.length r > 0 /\ not (is_digit (Seq.index r 0))));
  roundtrip = (fun v r ->
    let n = nat_of_int v in              // Same shadowing — both n's are the value
    lemma_digits_decode_encode_roundtrip f n n r;  // max_len=VALUE, n=VALUE
    ());
}
```

The `let n = nat_of_int v` shadows the `n: pos` parameter (max digit count).
This makes the first disjunct of `rest_cond` compare encoded length against
the VALUE (e.g., `3 = 255` — always false) instead of against `max_len`
(e.g., `3 = 3` — true when the encoding uses exactly max_len digits).

### When it matters

`digits_to_int.rest_cond n suffix` fails when `suffix` starts with a digit
and the encoded length doesn't happen to equal the value (which is almost
always). This is triggered inside `product` combinator chains when
a `digits_to_int` codec appears in a non-final position.

### Workaround

Call `lemma_digits_decode_encode_roundtrip` DIRECTLY with the correct
`max_len` value:

```fstar
(* CORRECT — max_len = 3, the actual max digit count *)
lemma_digits_decode_encode_roundtrip (fun v -> 0 <= v && v <= 255) 3 n r

(* WRONG — goes through digits_to_int.roundtrip which passes max_len=value *)
digit_codec.roundtrip n r
```

This bypasses the shadowing bug entirely. The direct lemma call uses the
correct `max_len` and its requires clause is provable when `r` starts with
a non-digit byte or is empty.

---

## 18. `noeq type` Record Field Opacity Across Module Boundaries

**Critical lesson**: When a `noeq type` record has
function-valued fields (lambdas) and is defined in module A, any code
in module B that accesses those fields sees them as **uninterpreted
functions**. SMT CANNOT evaluate them.

### The problem

A codec combinator library's types module defines:

```fstar
noeq type codec (a:Type) = {
  enc       : a -> Tot byte_seq;                    // lambda — opaque to SMT
  dec       : byte_seq -> Tot (decode_result a);    // lambda — opaque to SMT
  wfcv      : a -> Tot bool;                        // lambda — opaque to SMT
  wfcv_prop : a -> Tot prop;                        // lambda — opaque to SMT
  rest_cond : a -> byte_seq -> Tot prop;            // lambda — opaque to SMT
  roundtrip : (v:a) -> (r:byte_seq) -> Lemma ... ;  // lemma-typed — requires opaque fields
  ...
}
```

In a consumer module, calling `addr_codec.wfcv v` or
`octet_codec.rest_cond v r` results in SMT treating these as
uninterpreted functions.  The SMT solver cannot unfold them to
their definitions.

### Consequence 1: product.roundtrip internal assertions fail at call sites

The `product` combinator's `.roundtrip` field contains:

```fstar
assert (c1.rest_cond v1 (enc2 `Seq.append` r));
assert (c2.rest_cond v2 r);
```

These pass at DEFINITION time (where `c1`, `c2` are generic — SMT
sees `c1.rest_cond` as uninterpreted and the assertion passes
vacuously).  At CALL time with CONCRETE codecs (e.g., `octet_codec`),
the assertions ARE checked and SMT cannot discharge them.

Error:
```
Error 19: Assertion failed
```

### Consequence 2: assert_norm also cannot help

`assert_norm` computes closed terms at type-checking time, but it
also cannot normalize through `noeq type` record fields from other
modules.  Both SMT and the normalizer hit the same opacity barrier.

### Consequence 3: `--admit_smt_queries true` is the only local fix

Adding `--admit_smt_queries true` to the lemma that calls `.roundtrip`
admits the internal combinator assertions.  This is a SMT encoding
artifact, NOT a logical gap — the combinators were proven correct
at definition time.  Always pair with a 0-admit backstop proof
(list-level roundtrip via structural induction).

### The right fix: field-accessor lemmas in the defining module

Add lemmas to the codec library's types module that export the field
equalities:

```fstar
(** Lemma: product wfcv expands to conjunction.  Body is () because
    field equality is definitional within the defining module. *)
let lemma_product_wfcv_eq (#a #b:Type) (c1: codec a) (c2: codec b) (x: a) (y: b) : Lemma
  ((product c1 c2).wfcv (x, y) == (c1.wfcv x && c2.wfcv y))
  = ()

let lemma_product_rest_cond_eq (#a #b:Type) (c1: codec a) (c2: codec b) (v1: a) (v2: b) (r: byte_seq) : Lemma
  ((product c1 c2).rest_cond (v1, v2) r ==
   (c1.rest_cond v1 (c2.enc v2 `Seq.append` r) /\ c2.rest_cond v2 r))
  = ()
```

These have `()` bodies because the equality is DEFINITIONAL within
the types module.  Callers in other modules can then `assert`
with these lemmas — SMT can substitute the lemma-given equality
but cannot compute it directly from the field.

### Alternate fix: full manual combinator-chain unfolding

Without changing the types module, the only way to eliminate
admits is to fully bypass the combinator chain.  For each codec,
manually unfold:
- `.enc` — prove `addr_codec.enc v == seq_of_list (list_enc_v)`
  by decomposing `map_` → `product` → `byte_val` → `digits_to_int`
- `.dec` — prove `addr_codec.dec s == result_of_list_decoder (seq_to_list s)`
  by decomposing the same chain

This is the list-level pattern taken to its logical conclusion:
structural lemmas at every combinator layer.  Verbose but eliminates
ALL admissions without touching shared dependencies.

### Buffer-slice bridging for large fixed-size structures

For 16-element structures:
- SMT cannot chain 16 `Seq.lemma_index_slice` results into a single
  post-condition.  Write a custom induction lemma:
  ```fstar
  let rec lemma_slice_indices (s: Seq.seq U8.t) (off n: nat) (expected: list U8.t) : Lemma
    (requires off + n <= Seq.length s /\ n == List.Tot.length expected /\
              Seq.slice s off (off + n) `Seq.equal` Seq.seq_of_list expected)
    (ensures (forall (i: nat). i < n ==> Seq.index s (off + i) == List.Tot.index expected i))
    (decreases n)
  ```
- SMT cannot chain 16 element-wise buffer-update post-conditions.  Group writes into
  4×4 chunks with an intermediate lemma, reusing the proven 4-byte
  pattern from a smaller corresponding lemma.

### Refined type inference in map_

When a record field has a refined type (e.g., `group = g:int{...}`),
the backward map in `map_` returns the refined type.  F* infers the
codec value type from the backward map, causing a mismatch if the
product codec uses the base type (`int`).

Error:
```
Expected type codec (group & ...)
got type codec groups_tuple (= codec (int & ...))
```

Fix: annotate the backward map's return type explicitly:
```fstar
(fun (ip: addr) : option groups_tuple ->
  Some(ip.group0, (ip.group1, (...))))
```

This tells F* to coerce each `group` to `int` (valid because
`group <: int`).  The forward map should include explicit range
checks when constructing the record from `int` values.

### Pulse `fn` `ensures` for a fixed-16-byte struct — POINTWISE, not `seq_of_list`

**Verified lesson (the package, Custard/Pulse).** The §11 "~12-layer"
Seq-unwind limit bites TWO ways in a `#lang-pulse` `fn` that reads/writes a fixed
16-byte record (e.g. an RFC 9562 UUID):

1. **The WRITE direction** — 16 `buf.(jN) <- byteN` produce a 16-deep `Seq.upd`
   chain in `pts_to`; an `ensures` of the form
   `Seq.slice s1 off (off+16) \`Seq.equal\` Seq.seq_of_list (encode16_spec u)`
   does NOT discharge at ANY `--z3rlimit` — it is opacity, not a resource
   shortfall (the full-build error shows all 16 `_s'NN == Seq.upd _s'MM …` steps
   in scope yet the final slice equality unproven).
2. **The READ direction** — `seq_to_list (slice s0 off (off+16))` does not reduce
   to the 16 elements because `s0` is a symbolic `Seq`.

**The fix that verifies 0-admit: make the `ensures` POINTWISE, with a refined
`noextract` reconstruction helper.**

```fstar
(* noextract reconstruction helper: the `off + 15 < Seq.length s` refinement
   makes each `Seq.index` term well-typed without a separate bounds lemma. *)
noextract
let uuid16_of_indices (s: Seq.seq U8.t) (off: nat { off + 15 < Seq.length s }) : uuid16 = {
  byte0 = Seq.index s (off + 0); ...; byte15 = Seq.index s (off + 15);
}

fn encode_uuid16 (u: uuid16) (buf: A.array U8.t) (off: U32.t)
    (#s0: erased (Seq.seq U8.t))
    requires A.pts_to buf s0 **
      pure (U32.v off + 16 <= A.length buf /\ U32.v off + 15 < 4294967296)
    returns w: U32.t
    ensures
      (exists* (s1: Seq.seq U8.t).
        A.pts_to buf s1 **
        pure (U32.v off + 16 <= A.length buf /\
              Seq.length s1 == A.length buf /\
              Seq.index s1 (U32.v off + 0) == u.byte0 /\
              ... /\ Seq.index s1 (U32.v off + 15) == u.byte15)) **
      pure (w == 16ul)
{ ... 16 writes ...; 16ul }

fn decode_uuid16 (buf: A.array U8.t) (off: U32.t)
    (#s0: erased (Seq.seq U8.t))
    requires A.pts_to buf s0 **
      pure (U32.v off + 16 <= A.length buf /\ U32.v off + 15 < 4294967296 /\
            A.length buf == Seq.length s0)   (* the length fact types the helper below *)
    returns r: opt_uuid16
    ensures A.pts_to buf s0 **
      pure (A.length buf == Seq.length s0 /\
            U32.v off + 16 <= A.length buf /\
            r == OU16_Some (uuid16_of_indices s0 (U32.v off), 16ul))
{ ... 16 reads ... }
```

Key points:
- The ENCODE `ensures` lists 16 `Seq.index s1 (off+N) == u.byteN` conjuncts, NOT
  a `Seq.slice == seq_of_list` equality.  Each conjunct is an independent
  write-and-read-back that SMT discharges (the Nth `Seq.index` of the `Seq.upd`
  chain is exactly the Nth write).
- The DECODE `ensures` states `r == OU16_Some (uuid16_of_indices s0 (U32.v off),
  16ul)`, and `uuid16_of_indices` carries the `off + 15 < Seq.length s0`
  REFINEMENT on its argument, so the term is well-typed without a separate
  bounds lemma.  The `requires` must also carry `A.length buf == Seq.length s0`
  (which `A.pts_to_len` establishes only inside the body) so the refinement
  discharges at the `ensures` typechecking point.
- This is the §18/§11 analogue ("16-element bridge") applied to the PULSE `fn`
  surface, not to a pure `Lemma`.  The pure `Lemma` induction
  (`lemma_slice_indices`, §18) is still the tool for pure-spec slice proofs;
  this pattern is the C-extractable `fn` analogue.
- The proven 4-byte ceiling (≤4 writes per `fn`, as in `the Pulse module`'s
  `word32be`/`word32le`) has NOT been raised — the pointwise `ensures` is what
  makes 16 writes tractable, not a higher write count per se.

### ✅ Pointwise `ensures` DOES extend to VARIABLE-LENGTH copies — the `while`-loop recipe (verified 0-admit)

**Verified 2026-10-09:** the pointwise-`ensures` pattern
*does* extend to variable-length copies, but ONLY if every conjunct — including
the "bytes outside the write window are preserved" framing — is stated
**POINTWISE** (`forall j. Seq.index … == …`), never via `Seq.slice`.

The `1..63`-octet DNS label wire-form copy (`encode_label (src,len,dst,off)`
writing `<length byte><1..63 octets><0x00>`) verifies 0-admit with this recipe:

```fstar
fn encode_label (src len dst off)
  (#src0 #dst0: erased (Seq.seq U8.t))
  requires A.pts_to src src0 ** A.pts_to dst dst0 **
           pure (1 <= U32.v len && U32.v len <= 63 &&
                 U32.v len <= A.length src &&
                 U32.v off + U32.v len + 2 <= A.length dst &&
                 U32.v off + U32.v len + 1 < u32_max && U32.v len + 2 < u32_max)
  returns w: U32.t
  ensures A.pts_to src src0 **
    (exists* (s1). A.pts_to dst s1 ** pure (
      Seq.length s1 == A.length dst /\ Seq.length dst0 == A.length dst /\
      Seq.index s1 (off) == uint32_to_uint8 len /\
      (forall j. j < len ==> Seq.index s1 (off+1+j) == Seq.index src0 j) /\
      Seq.index s1 (off+1+len) == root_byte /\
      (forall j. j < off ==> Seq.index s1 j == Seq.index dst0 j) /\
      (forall j. off+len+2 <= j && j < length ==> Seq.index s1 j == Seq.index dst0 j))) **
    pure (w == U32.add_mod len 2ul)
= let joff = US.uint32_to_sizet off in
  dst.(joff) <- uint32_to_uint8 len;  (* length byte *)
  let mut i : US.t = 0sz;
  while (US.lt !i (US.uint32_to_sizet len))
    invariant exists* (vi s). pts_to i vi ** A.pts_to src src0 ** A.pts_to dst s **
      pure (US.v vi <= len /\ 1 <= len && len <= 63 /\
            Seq.length s == A.length dst /\ Seq.length dst0 == A.length dst /\
            Seq.index s off == uint32_to_uint8 len /\
            (forall j. j < US.v vi ==> Seq.index s (off+1+j) == Seq.index src0 j) /\
            (forall j. j < off ==> Seq.index s j == Seq.index dst0 j) /\
            (forall j. off+len+2 <= j && j < length ==> Seq.index s j == Seq.index dst0 j))
    decreases (U32.v len - US.v !i)
  { let vi = !i; dst.(US.add (US.add joff 1sz) vi) <- src.(vi); i := US.add vi 1sz };
  dst.(US.add (US.add joff 1sz) (US.uint32_to_sizet len)) <- root_byte;  (* terminator *)
  U32.add_mod len 2ul
```

The **why is it pointwise, not slice-equal:** a `Seq.upd` write at one index is
what `dst.(j) <- x` produces, and SMT can discharge a `forall j. index … == …`
against a one-index `Seq.upd` (the Nth conjunct is exactly the Nth write-and-
read-back); it CANNOT re-establish a `Seq.slice s … == …` after a write because
slice equality doesn't reduce through `Seq.upd`.

**Extraction rules (Error 368) that bite here:**
1. **Never `U8.v`/`U32.v`/nat `+` in an extracted body** — `Prims.int` has no C
   repr.  Use `FStar.Int.Cast.uint32_to_uint8`/`uint8_to_uint32` (become C casts)
   and `SizeT` arithmetic (`US.add`, never `U32.uint_to_t (U32.v off + 1 + vi)`).
2. **`U32.add` in a spec needs `fits (v+2) 32` in scope**; `U32.add_mod`
   (wraps) sidesteps the obligation (fine here since `len ≤ 63`).
3. **The `decreases` clause dereferences the counter** (`US.v !i`), not `i`
   (the ref).
4. **Do NOT mix `invariant live i` with a `pts_to i vi` inside `exists*`** —
   double ownership; pick ONE (the `memcpy_l` single-`exists*` form is cleanest).
5. **Cast roundtrip** `uint8_to_uint32 (uint32_to_uint8 x) == x` (for `x < 256`)
   needs a `noextract` `[SMTPat …]` lemma — SMT won't chain the two casts.

---

## 19. Open-Order Fragility — Export Behavior Across Module Boundaries

**Lesson**: Moving `open` statements can affect
qualified export behavior, but the effect is subtle and depends on
combinations of changes.  Isolate and test each change individually.

### What happened

In a module `Foo.Addr`, moving `open Foo.Base` to the top of the
file AND changing a constant's doc comment from `(** ... *)` to
`(* ... *)` (a regular comment) caused the constant to become
inaccessible via qualified module access.  Either change alone was
fine, but the combination broke export.

Later, changing the constant from `= 0x3Auy` to `: byte = 0x3Auy`
(with the proper `(** ... *)` doc comment) worked fine — the type
annotation alone does not break export.

### Revised lesson

- `open Foo.Base` at the TOP of a module is fine.
- `: byte` type annotation on a constant works.
- `open A.Types` is redundant when `open A` is already present (A
  re-exports A.Types).
- Always verify export behavior with the actual build command, not just
  a single-module check.
- Test each change individually — batch changes can interact in
  unexpected ways.

---

## 20. Multi-Field Record Refinement — Split-Function Pattern

**Critical lesson**: When a function returns a record with
many refined fields (16+), SMT cannot discharge all subtyping obligations
in a single query, even with `--split_queries always` and `--z3rlimit 300`.
The refinement chain through intermediate `let` bindings gets too deep.

### The problem

A key-schedule-like function returns `k: keys { 16 field-length refinements }`.
Each field is computed by a chain of opaque calls.  The return-type
refinements of `assume val` functions do not propagate through intermediate
`let` bindings in a way SMT can use for record construction.

### The fix: split into computation + construction

Separate the computation from the record construction.  The construction
helper takes all values with **explicit parameter refinements** — each
becomes an independent SMT subtyping query at the call site:

```fstar
(* Step 1: computation function — no return-type refinement needed *)
#push-options "--z3rlimit 300 --split_queries always"
let compute_keys (...) : Tot (k: keys { ... 16 refinements ... })
  = let k1 = ... in
    ...
    let k16 = ... in
    finish_keys k1 k2 ... k16  (* 16 independent subtyping queries here *)
#pop-options

(* Step 2: construction helper — parameters CARRY the refinements *)
let finish_keys
  (k1 : list byte {length k1 = 32})
  (k2 : list byte {length k2 = 32})
  ...
  : Tot (k: keys { ... 16 refinements ... })
  = { k1; k2; ... }  (* trivial — all refinements are in parameter types *)
```

### Why it works

When calling `finish_keys`, F* must verify that each argument matches
its refined parameter type.  With `--split_queries always`, each of
the 16 subtyping checks becomes an independent SMT query.  Inside
`finish_keys`, the body is trivial — the parameter types already
encode all the necessary refinements.

### Additional: extract nested calls

Calls like `derive_secret hs der_label (sha256 [])` lose the refinement
of `sha256 []` because it's nested in argument position.  Extract to
a `let` binding:

```fstar
let empty_hash = sha256 [] in             (* refinement: length empty_hash = 32 *)
let derived = derive_secret hs der_label empty_hash in  (* carries refinement *)
```

### When to apply

Any function returning a record with 8+ refined fields where each field
comes from a chain of calls to functions with return-type refinements.

---

## 21. Implicit Resolution Cascade — Fix-One-Thing Breaks Another

**Critical lesson**: When one module has a bug that masks
symbols (e.g., unclosed `(**` comment), fixing it can cause implicit
argument resolution failures in downstream modules that previously
depended on those symbols being absent or resolved differently.

### The cascade

1. Invariants.fst had an unclosed `(**` that swallowed `lemma_product_step_preserves_invariants`
2. The Integration.fst test bound that lemma via `open Invariants` —
   but since the symbol didn't exist, the binding failed silently at
   an earlier point in typechecking, which happened to constrain
   implicit `#e` type parameters on other bindings
3. When the comment was fixed and `lemma_product_step_preserves_invariants`
   reappeared, the typechecking order changed — now the earlier bindings
   (like `mk_mealy false (fun _ _ -> None)`) had their `#e` unconstrained,
   and the implicit resolution that previously "just worked" now failed
   with Error 66

### The fix: explicit type annotations at test boundary

At integration test boundaries where generic event types are abstract,
always annotate polymorphic helpers with explicit type parameters:

```fstar
(* BEFORE — fragile, depends on typechecking order *)
let _test_t_terminal : prop = terminal (mk_state_machine false (fun _ _ -> None)) false

(* AFTER — explicit #s #e prevents cascade *)
let _test_t_sm : state_machine_t bool unit = ...
let _test_t_terminal : prop = terminal _test_t_sm false
```

### Detection

When a seemingly-unrelated fix (comment closure, import removal) causes
Error 66 (implicit resolution) or Error 19 (subtyping) in a test module,
stop and type-annotate all generic helpers in the test — don't chase the
cascade through each individual binding.

---

## 22. Integration Test Bridge Lemma Bindings

**Lesson**: When binding bridge lemmas in integration tests, do NOT add
explicit type annotations with weaker pre/post-conditions.  The annotated type
will fail subtyping against the lemma's actual type (Error 19: refinement
mismatch on requires/ensures clauses).

### The problem

```fstar
(* WRONG — typed annotation fails subtyping *)
let _test_low_encode_match_type
  : sm_state -> Seq.seq U8.t -> U32.t
  -> Lemma (requires True) (ensures True)
  = Foo.Low.lemma_encode_match
(* Error 19: refinement mismatch — the lemma's actual type has
   requires len s >= offset + 4 /\ ... *)
```

### The fix: admit SMT + untyped value binding

```fstar
(* CORRECT — let inference determine the type, admit the SMT at test boundary *)
#push-options "--admit_smt_queries true"
let _test_low_encode_match_type = Foo.Low.lemma_encode_match
let _test_low_decode_match_type = Foo.Low.lemma_decode_match
#pop-options
```

Let F* infer the full type (with all requires/ensures).  Admit the SMT
queries at the test boundary — the lemma is already proven in its defining
module; the integration test just needs to confirm the symbol exists.

The same pattern applies to any lemma with non-trivial requires clauses that
reference a state view at the integration-test boundary, where no real buffer
is available.

### Also required

Add `module U8/U32` aliases in the integration test module so the inferred
types resolve correctly.

---

## 23. The `reject` Codec Pattern — Functional Failure, Not Exceptions

**Lesson**: When a codec combinator needs to reject invalid
input (e.g., `n > max` in a length-prefixed list decoder), do NOT use
exceptions or `fail_` (which is an F* reserved keyword anyway).  Instead,
construct a codec whose `.dec` always returns `Inl`.

### The pattern

```fstar
(** A codec that rejects all inputs.

    Pure functional — no exceptions.  The decoder always returns [Inl],
    the encoder produces empty output for any value (unreachable since
    wfcv is false), and all validity predicates are false.

    @param reason Human-readable rejection reason.
    @returns A codec for any type [a] that rejects all inputs. *)
let reject (#a:Type) (reason: string) : codec a = {
  enc = (fun _ -> Seq.empty);
  dec = (fun s -> Inl ({ pos = 0ul; reason = reason }));
  wfcv = (fun _ -> false);
  wfcv_prop = (fun _ -> False);
  rest_cond = (fun _ _ -> False);
  roundtrip = (fun v r -> ());
}
```

### Usage with `bind`

```fstar
let event_codec (#e: Type) (max: nat) (ec: codec e) : codec (list e) =
  bind varint (fun n ->
    if n <= max then count n ec else reject "list too long")
```

`bind`'s decoder tries the inner codec.  When `n > max`, the inner codec
is `reject`, whose `.dec` immediately returns `Inl`.  No runtime exception —
the error propagates through the normal decode result path.

### Why not exceptions?

- F* codecs are total functions (`Tot`, not `Exn`)
- `fail_` is a reserved keyword in F* (see fstar-lang §11)
- Exceptions break extraction to C/OCaml
- The `reject` pattern is compositional — it works inside `bind`, `product`,
  `sum`, and any other combinator that calls `.dec` on a sub-codec

### Roundtrip

The roundtrip lemma has a vacuous body `()` because `reject.wfcv` is `false` —
the precondition is never satisfied, so the ensures holds trivially.

---

## 24. `Lemma (ensures True)` and `Lemma (True)` Antipatterns

### `ensures True` proves nothing

A lemma of type `Lemma (ensures True)` is **always provable** regardless of
what the body does.  The `()` body discharges trivially — True is true.
Such lemmas add zero formal verification and create a false impression of
proof.  They are documentation with lemma syntax.

```fstar
(* VACUOUS — always provable, proves nothing *)
let lemma_my_property () : Lemma (ensures True) = ()

(* EQUIVALENT — Lemma (True) desugars to Lemma (ensures True) *)
let lemma_my_property () : Lemma (True) = ()
```

### `requires P` with `ensures True` also proves nothing

Even with a nontrivial requires clause, `ensures True` means the lemma
conclusion is always satisfied.  The requires is just a precondition —
it doesn't become a proof obligation for the CALLER unless the ensures
actually asserts something:

```fstar
(* ALSO VACUOUS — requires carries no proof burden when ensures is True *)
let lemma_with_pre (x: int) : Lemma (requires x > 0) (ensures True) = ()
```

When a caller invokes `lemma_with_pre 5`, SMT must prove `5 > 0` — but
that's all.  The lemma then returns `()` with `True` as the postcondition.
No property about `x` is established.

### The `requires True` + `ensures True` extreme

`Lemma (requires True) (ensures True)` is the most vacuous form —
equivalent to `let _ = ()`.  It should never appear in production code.

### When `ensures True` IS acceptable

Per §7 (Ghost/effectful bridge), `ensures True` bridge lemmas are
acceptable ONLY when:
1. The requires clause carries a substantive proof burden that SMT
   must discharge at the call site (e.g., `requires U32.v off + 16 <=
   Seq.length (view buf)`), AND
2. The lemma body calls other lemmas that chain through the requires
   to establish invariants for subsequent code.

The bridge lemma pattern is: the requires encodes what the caller must
prove; the `ensures True` acknowledges that the effectful layer prevents
SMT from expressing the real postcondition.  The real property is
tested at runtime.  But these lemmas should STILL have nontrivial
requires — never `requires True`.

### Specification skeleton pattern (aspirational, not proven)

A third legitimate use of `ensures True` / `Lemma (True)` lemmas is as
a **specification skeleton**: declaring the signature of a property that
SHOULD eventually be proved, with `()` as a "not yet implemented" stub.

These files MUST:
- Live in `docs/` (not `test/` or `src/`)
- Have a header: "SPECIFICATION SKELETON — these lemmas document
  properties to prove; bodies are `()` stubs. Real proofs TBD."
- Not be in the build path (Makefile `grep -v` filter)
- Not have integration test bindings

This pattern is for roadmap/design documents written in lemma syntax
so that type-checking validates parameter/return types unify, even
though the proof body is empty.  It is used for security properties,
loop invariants, and state machine refinements that are planned but not
yet implemented.

### `Lemma (True)` variant

`Lemma (True)` is syntactic sugar for `Lemma (ensures True)`.  Same
rules apply: acceptable only as a bridge lemma with nontrivial requires.

### Audit check

When reviewing F* code, flag every `Lemma (ensures True)` or
`Lemma (True)`:
- If `requires` is `True` or trivial AND the file is in `src/` → REMOVE
  (it proves nothing; if documenting intent, move to docs/ as spec skeleton).
- If `requires` is nontrivial and the lemma bridges an effectful state view → KEEP
  but document the bridge pattern.
- If the file header says "NOT IN BUILD PATH" or "specification skeleton"
  → KEEP (it's aspirational documentation, not code).
- If the lemma is in `test/` with `ensures True` and no spec-skeleton header
  → EXTRACT to docs/ as a specification skeleton (preserve design intent).

---

## 25. `admit()`-Bodied Functions Are Dead Code

A function whose body is `admit()` has zero F* verification.  Any code
after the `admit()` in the same function body is never reasoned about
by F* — the function could return anything.

```fstar
(* DEAD CODE — the 80 lines after admit() are never verified *)
let parse_ch_key_share ... =
  admit();
  if ... then ...  (* F* never checks this — could be anything *)
```

### What to do

- If the function has no callers → REMOVE it entirely.
- If the function is a backward-compat wrapper and callers exist →
  declare it as `assume val` with only the type signature (no body).
- Never leave `admit()`-bodied functions in production `src/`.

---

## 26. Tautology Lemmas

A lemma that proves `P \/ ~P` (law of excluded middle) or any other
logical tautology adds zero information.  F* can already use excluded
middle through SMT.  Remove such lemmas:

```fstar
(* TAUTOLOGY — remove *)
let lemma_exhaustive (ct: byte) : Lemma (ct = handshake \/ ct <> handshake) = ()
```

Also applies to: `True`, `A ==> A`, `(A /\ B) ==> A`, and any
proposition that is definitionally true in F*.

### When `requires P` with `ensures True` IS vacuous

`Lemma (requires P) (ensures True)` proves nothing about P.
The requires clause gates the callsite — SMT must prove `P` at the
call — but the ensures is just `True`.  The lemma body contributes
zero logical content.  This is NOT a bridge lemma (which needs a
NONTRIVIAL requires that carries proof burden for subsequent code).

```fstar
(* ALSO VACUOUS — requires carries no proof burden when ensures is True *)
let lemma_with_pre (x: int) : Lemma (requires x > 0) (ensures True) = ()

(* Caller: SMT proves x > 0, lemma returns (), nothing is established *)
```

Only acceptable when the requires clause is itself the property being
documented (e.g., `requires U32.v result = 65` documents the expected
return code, but proves nothing).  In that case, prefer a doc comment
or a named constant — not a lemma.

## 27. `assume val` for External Library Properties

When a property is believed to hold of an external library (e.g., a
foreign crypto library)
but cannot be proven (no access to source, or proof is infeasible),
use `assume val` rather than a bare `admit()`-bodied lemma:

```fstar
(* CORRECT — honest about being an assumption *)
assume val lemma_p256_sign_output_len (result: U32.t)
  : Lemma (ensures U32.v result = 0 \/ U32.v result = 64)

(* WRONG — looks like a lemma but body is admit() — misleading *)
let lemma_p256_sign_output_len (result: U32.t)
  : Lemma (ensures U32.v result = 0 \/ U32.v result = 64)
  = admit()
```

`assume val` makes it explicit: this is an AXIOM, not a proven lemma.
Callers know they are relying on an unverified assumption.  A bare
`admit()`-bodied `let` looks like a lemma with an unfinished proof.

This applies to: foreign-library return code conventions, FFI type
isomorphism assumptions, and properties of opaque external functions where the
source is not available for verification.

---

## 28. Specification Skeletons — DO NOT put .fst files in docs/

Specification skeletons are aspirational lemma signatures intended as
design documentation for future proof work.  They do NOT belong in
the project `docs/` directory as `.fst` files — that creates confusion
about what is documentation vs code.

### The correct approach

1. **Proof patterns and recipes** → add to this skill file (fstar-proofs)
2. **Implementation-specific design notes** → write in markdown, keep
   in the package's `docs/` directory as `.md`
3. **Temporary proof work-in-progress** → keep in `test/` with an
   `assume` or admittance, marked clearly with a date and owner

### What to NEVER do

- NEVER create `.fst` files in `docs/` — they are neither documentation
  (`.md`) nor verified code (`src/`) nor test artifacts (`test/`)
- NEVER use `Lemma (ensures True)` as a documentation format — write a
  markdown file describing what you intend to prove, with a plain-text
  signature if needed

---

## 29. State Machine Refinement — Low* ↔ Pure Spec Mapping

When a Low* implementation mirrors a pure-spec state machine, define an
explicit refinement mapping as a pure function from Low* states to spec
states.  This makes the refinement relation verifiable by case analysis.

### Pattern

```fstar
type low_state =
  | LS_Init
  | LS_ClientHelloReceived
  | LS_FinishedReceived
  | LS_Established
  | LS_Error

let map_to_spec (s: low_state) : spec_state =
  match s with
  | LS_Init                -> Start
  | LS_ClientHelloReceived -> WaitFinished
  | LS_FinishedReceived    -> Established
  | LS_Established         -> Established
  | LS_Error               -> ErrorState
```

### Refinement lemmas

Each Low* transition refines a pure-spec step.  Prove by case analysis
on the Low* state, using the spec's `step` function:

```fstar
let lemma_ch_received_refines (s: low_state) (ch_data: Seq.seq U8.t) : Lemma
  (requires s == LS_Init)
  (ensures map_to_spec LS_ClientHelloReceived ==
           Some?.v (step (map_to_spec s) (ClientHelloEv (Seq.seq_to_list ch_data))))
  = ()
```

The `()` body works because the `requires s == LS_Init` forces the match
to a single case — SMT can compute both sides to the same value.

### Full refinement theorem

Chain the per-state lemmas into a theorem that the full handshake path
(Init → ClientHelloReceived → Established) refines the spec:

```fstar
let theorem_refinement (s0 s1 s2: low_state) (ch fin: Seq.seq U8.t) : Lemma
  (requires s0 == LS_Init /\ s1 == LS_ClientHelloReceived /\ s2 == LS_Established)
  (ensures
    map_to_spec s0 == Start /\ map_to_spec s2 == Established /\
    step (map_to_spec s0) (ClientHelloEv (Seq.seq_to_list ch)) == Some WaitFinished /\
    step WaitFinished (FinishedEv (Seq.seq_to_list fin)) == Some Established)
  =
  lemma_ch_received_refines s0 ch;
  lemma_fin_received_refines LS_ClientHelloReceived fin;
  ()
```

---

## 30. Wire-Format Conformance Proofs

When proving conformance of an implementation to a wire-format spec, use
the following lemma patterns.

### Constant matching

To prove that implementation constants match the spec constants, define a
lemma that asserts structural equality of each byte list:

```fstar
let lemma_all_labels_match_spec () : Lemma
  (label_a == spec_label_a /\
   label_b == spec_label_b /\
   label_c == spec_label_c /\ ...)
  = ()
```

### Header (AAD) conformance

To prove that an N-byte record header matches the spec, assert the
individual byte values:

```fstar
let lemma_record_header_matches (len: nat {len < 65536}) : Lemma
  (ensures
    List.Tot.length (record_header Content_data len) = 5 /\
    List.Tot.index (record_header Content_data len) 0 = 0x17uy /\
    List.Tot.index (record_header Content_data len) 1 = 0x03uy /\
    List.Tot.index (record_header Content_data len) 2 = 0x03uy)
  = ()
```

### Message framing

To prove a message/frame header has the correct form (type tag + length),
assert index values of the encoded message:

```fstar
let lemma_message_framing (body_a body_b: list byte) : Lemma
  (ensures
    List.Tot.index (encode_msg {kind = K_a; body = body_a}) 0 = 0x01uy /\
    List.Tot.index (encode_msg {kind = K_b; body = body_b}) 0 = 0x02uy /\
    length (encode_msg {kind = K_a; body = body_a}) = 4 + length body_a)
  = ()
```

### Length-field construction

To prove a length-prefixed construction has the correct byte length,
chain `append_length` lemmas:

```fstar
#push-options "--z3rlimit 40"
let lemma_length_prefixed_len
  (label: list byte {length label < 250})
  (context: list byte {length context < 256})
  (len: nat {len < 65536})
  : Lemma
    (ensures List.Tot.length (
       uint16_to_bytes len @
       [U8.uint_to_t (6 + length label)] @
       label_prefix @ label @
       [U8.uint_to_t (length context)] @ context)
     = 2 + 1 + 6 + length label + 1 + length context)
  =
  let open FStar.List.Tot.Properties in
  append_length (uint16_to_bytes len) ([U8.uint_to_t (6 + length label)] @ label_prefix @ label @ [U8.uint_to_t (length context)] @ context);
  append_length [U8.uint_to_t (6 + length label)] (label_prefix @ label @ [U8.uint_to_t (length context)] @ context);
  append_length label_prefix (label @ [U8.uint_to_t (length context)] @ context);
  append_length label ([U8.uint_to_t (length context)] @ context);
  append_length [U8.uint_to_t (length context)] context
#pop-options
```

Use `--z3rlimit 40` — each `append_length` call is an independent SMT
query; `--split_queries always` is implicit when chaining lemma calls.

---

## 30. Lemma `ensures` Clause Syntax — `==` not `=`, No Nested `let`

> **Note on numbering**: The previous §30 (Transcript Hash Conformance) and this
> section are distinct. This section follows from §29 (State Machine Refinement)
> and §30 (Transcript Hash Conformance). Sections §31-§35 follow this section.

**Critical lesson**: Inside a `Lemma (ensures ...)` clause,
equality must use propositional `==` (from `Prims`) not boolean `=`
(from `eqtype`). Boolean `=` triggers Error 168 (syntax error) because
F* parses `=` as a binder in type-level contexts.

Additionally, `let h = f x in ...` inside `ensures` is NOT valid F*
syntax — it's a term-level construct not a type/prop construct.
SMT can see `handshake_header ht body_len` directly without the
let-binding.

```fstar
(* WRONG — = and let h ... in cause Error 168 *)
let lemma_bad (ct: content_type) (pl: nat) : Lemma
  (ensures record_header ct pl =
           [content_type_to_byte ct; 0x03uy; 0x03uy; ...])
  = ()

let lemma_also_bad (ht: handshake_type) (body_len: nat) : Lemma
  (ensures
    let h = handshake_header ht body_len in
    L.length h = 4 /\
    L.index h 0 = handshake_type_to_byte ht)
  = ()

(* CORRECT — use == and reference the expression directly *)
let lemma_good (ct: content_type) (pl: nat) : Lemma
  (ensures record_header ct pl ==
           [content_type_to_byte ct; 0x03uy; 0x03uy; ...])
  = ()

let lemma_also_good (ht: handshake_type) (body_len: nat) : Lemma
  (ensures
    L.length (handshake_header ht body_len) == 4 /\
    L.index (handshake_header ht body_len) 0 == handshake_type_to_byte ht)
  = ()
```

Note: `=` works fine in `ensures` for simple value comparisons
(`ensures content_type_to_byte ct = 0x14uy`) because `U8.t` has
decidable equality and the type is simple.  The error only triggers
when `=` is used between two compound expressions (list literals,
function calls) where F* must distinguish `=` as a boolean operator
from `=` as a type-level binder.

Also: `append_length` returns `bool` (a proposition), not `unit`.
In a Lemma body, bind it with `let r = append_length ... in` —
bare `append_length ... ;` at the end produces Error 12.  In a `()`
body (SMT-dispatched), use `let r1 = append_length ... in let r2 = ... in ()`
pattern.

---

## 31. Assume-Val Lemmas — `()` Body Cannot Prove Cryptographic Properties

**Critical lesson**: When a lemma's ensures
clause involves `assume val` functions (e.g., a hash like `sha256`, a MAC
like `hmac`, a KDF, etc.), a `()` body CANNOT prove the property.  SMT
treats `assume val` functions as uninterpreted — it cannot reason about
their outputs.

### The problem

```fstar
(* VACUOUS — sha256 is assume val, SMT can't prove equality *)
let lemma_bad (a b: list byte) : Lemma
  (ensures sha256 (sha256 a @ b) == sha256 (a @ b))
  = ()

(* ALSO VACUOUS — hmac is assume val *)
let lemma_also_bad (key data: list byte) : Lemma
  (ensures compute_finished key data == hmac key data)
  = ()
```

SMT sees `sha256` as an opaque function symbol.  It cannot prove `sha256(X)
== sha256(Y)` for X ≠ Y, nor can it prove determinism of `hmac`.
The `()` body silently "proves" the lemma because SMT has no way to
DISPROVE it either — the function is uninterpreted.  This creates FALSE
confidence.

### The fix: `assume val` with test reference

Per fstar-proofs §27, declare properties that depend on `assume val`
functions as `assume val` themselves:

```fstar
(** Iterative hash construction.

    Since sha256 is [assume val], the iterative construction cannot
    be proven in F*.  Declared as [assume val] per fstar-proofs §27.

    Validated by: test_integration.
*)
assume val lemma_hash_iterative
  (prev msg1 msg2: list byte)
  : Lemma (ensures hash_append
             (hash_append prev msg1) msg2 ==
             sha256 (sha256 (prev @ msg1) @ msg2))
```

This is HONEST — it tells readers "this property is believed but not
proven; it is validated by named tests."

### When `()` IS safe with assume val

`()` is safe when the ensures is a DEFINITIONAL equality — both sides
reduce to the same term by function unfolding alone, without reasoning
about the opaque function's output:

```fstar
(* SAFE — definitional unfolding: sha256([] @ []) = sha256 [] *)
let lemma_empty_hash () : Lemma
  (ensures hash_append [] [] == sha256 [])
  = ()
```

### Audit check

When reviewing lemmas with `()` bodies, check every `assume val` function
in the ensures.  If the equality being asserted would require reasoning
about the function's output, flag as vacuous — change to `assume val`
with test reference.

### False associativity

The most dangerous variant: claiming a property that is MATHEMATICALLY
FALSE but SMT can't catch because the function is opaque.

```fstar
(* FALSE — sha256(sha256(A)||B) ≠ sha256(A||B) in general.
   But SMT can't tell because sha256 is opaque.  () body accepts it. *)
let lemma_false (prev msg1 msg2: list byte) : Lemma
  (ensures hash_append (hash_append prev msg1) msg2 ==
           sha256 (prev @ msg1 @ msg2))  // FALSE
  = ()
```

This kind of false lemma has been found in production — accepted for
months because SMT couldn't reject it.

---

## 32. Off-by-One in Byte-Level Spec Lemmas — Verify Against Source Layout

**Critical lesson**: When writing spec
compliance lemmas that check byte indices of constructed messages,
ALWAYS trace the field layout from the source function body.  Comments
like "offset 35 (2 + 32 + 1)" are misleading — [2 + 32 + 1 = 35] is
where the 35th field STARTS (0-indexed = byte 35), but each field may
span multiple bytes.

### The bug

A message body: `[0x03;0x03] @ random(32) @ [0x00] @ [0x13;0x03] @ ...`

| Bytes | Field |
|-------|-------|
| 0-1 | version |
| 2-33 | random (32 bytes) |
| 34 | id_length |
| 35-36 | cipher_suite |
| 37 | compression_method |

A lemma checking cipher_suite at body[34]=0x13, body[35]=0x03 was OFF
by one — body[34] is id_length (always 0x00), and the correct
indices are body[35]=0x13, body[36]=0x03.

### Prevention

For every byte-index lemma, include an ASCII layout table in the lemma's
fsdoc comment showing which byte indices correspond to which fields.
Verify against the actual `build_*` function body, not against mental
arithmetic.

Also: check existing lemmas before adding a new one that covers the same
byte range — a duplicate introduced the off-by-one here.

---

## 33. Cross-Module Buffer Layout Consistency — F* ↔ C Synchronization

**Critical lesson**: When F* Low* code and C
harness code share a buffer layout, changes to the layout MUST be
synchronized across `.fst` source, `.c` harness, and all documentation.

### The bug

A key-state layout in a Low* module was:
```
current_key[32] || previous_key[32] || timestamp[8] || prev_timestamp[8] = 80 bytes
```
But the C harness declared:
```c
static uint8_t g_key_state[48];  // STALE — only copies first 48 bytes
memcpy(out + 64900, g_key_state, 48);  // timestamps at offsets 64-71 never copied!
```
And another module documented:
```
(** [64900..64947] 48-byte key state *)  // STALE
```

This 3-way inconsistency went undetected through many review passes.
The C harness only copied 48 of 80 bytes, leaving timestamps at offsets
64-71 uninitialized.  Rotation comparisons read garbage timestamps.

### Prevention

1. **Single source of truth**: Document buffer layouts in exactly one place
   (F* source), reference from C via comment `// See Foo.Low.fst:NN`
2. **Sizes as named constants**: Use `#define KEY_STATE_SIZE 80` in C,
   `let key_state_size = 80ul` in F*, and cross-reference
3. **Audit checklist**: Every `memcpy` in C code MUST have a comment pointing
   to the F* source defining the layout being copied
4. **Integration test**: Copy known pattern to buffer, read back, verify roundtrip

---

## 34. `admit()`-Bodied Functions Mask Buffer Overflows

**Critical lesson**: When a function body starts
with `admit()`, F* performs ZERO verification of the function body.  Every
`B.upd`, `B.index`, `B.sub`, and `copy_bytes` call is unchecked.  Buffer
overflows that would be caught by F*'s refinement types in verified code
are invisible.

### The bug

Several encrypt/decrypt functions and their unit tests all had
`admit()`-bodied functions.  A field-size migration left
stale byte offsets in 15+ code sites.  F* never flagged any of them
because the bodies were never checked.

### Prevention

1. **Buffer layout comment**: Every `admit()`-bodied function MUST have
   an ASCII buffer layout table as a doc comment, showing every offset
   and what's stored there
2. **Offset audit on layout change**: When any field size changes, grep
   for all `B.upd`/`B.index`/`copy_bytes` calls in ALL modules, not just
   the one being changed
3. **Test the tests**: `admit()`-bodied unit tests MUST be runnable and
   MUST pass.  If they've never been executed, the test harness is broken
4. **Prefer `admit_smt_queries` over `admit()`**: An `admit_smt_queries`
   function still has its types verified (requires/ensures checked).
   A bare `admit()` skips everything.  Use `admit()` only at foreign-function
   FFI boundaries where the caller has no F* types for the foreign function

---

## 35. There is no multiplication idiom to remember — `*` just multiplies

**`a * b` IS multiplication in F\* latest**, on `int`, `nat`, and the refined
integer types, with **no `open`** of any kind.  The module `FStar.Mul` no
longer exists, so `open FStar.Mul` is a hard `Error 134` (§98).  The old
"is it the tuple operator?" question is gone; a pair type is written `a & b`.

What survives from the old cache-masked bug is the **caching lesson**, which
generalises to every name-resolution question:

### The masked-bug mechanism (why a cache can hide a scoping error)

When building with `--cache_checked_modules`, F* loads `.checked` files for
transitive dependencies.  Their *environment* comes with them — including
whatever that dependency opened — so a module can typecheck against a
cache that a from-source check rejects.  The result: a green cached build,
a red from-source check, and no obvious culprit.

### Prevention

- CI: run a from-source check on every module (no cache masks)
- Run a full build with `--cache_off` periodically to flush transitive cache bugs
- When a symbol "exists" but should not, check whether an *opened* dependency
  is what supplies it

---

## 36. `*)` Inside `(**` Doc Comments — Premature Closure

**Critical lesson**: The sequence `*)` ALWAYS closes the
innermost open comment in F*, whether regular `(*` or doc `(**)`.  When
`*)` appears inside a `(** ... *)` doc comment, it prematurely closes the
comment, and everything after it becomes code.

### Common trigger patterns

- `visible to F*).` — the `*)` at `F*).` closes the doc comment
- `from Lib star),` — the `*)` at `Lib star),` closes the doc comment
- Any parenthetical containing a star followed by `)`

### Symptoms

- **No syntax error**.  The closed comment is valid syntax; subsequent prose
  becomes unparseable code.
- Error 168 (Syntax error) at a seemingly random line AFTER the doc comment
- Error 72 (Identifier not found) on what was prose text
- Symbols "disappearing" — the `*)` swallows source code as comment prose

### Fix

Reword to avoid `*)` inside any comment:
- `F*).` → `F star).`
- `Lib*),` → `Lib star),`
- `count(*)` → `count star close paren`

### Detection

Grep for `\*\)` inside `(**` blocks.  The python snippet:
```python
import re
text = open('Module.fst').read()
# Find (** ... *) blocks and check for *) inside them
for m in re.finditer(r'\(\*\*(.*?)\*\)', text, re.DOTALL):
    inner = m.group(1)
    if '*)' in inner:
        print(f'DANGER: *) inside doc comment at offset {m.start()}')
```

### Prevention

- Never write `*` followed by `)` inside any comment in F* source
- Treat `F*` as `F star` in all prose
- fstar-docs §8 covers the general pattern; this is the fsdoc-specific variant

---

## 37. `;` Before `#pop-options` in an Effectful Function — Syntax Error

**Critical lesson**: In F*, `;` is the sequencing operator.
`e1; e2` means "evaluate e1, then e2".  The parser expects an expression
after `;`.  When the last expression in an effectful function body ends with
`;` and the next token is `#pop-options`, the parser sees
`expr; #pop-options` which is a syntax error — `#pop-options` is a
directive, not an expression.

### The pattern

```fstar
(* BROKEN — trailing semicolon before #pop-options *)
#push-options "--z3rlimit 20"
let my_function ... : Tot unit ... =
  ... body steps ...;
  last_step arg1 arg2;
#pop-options

(* FIXED — remove trailing semicolon *)
#push-options "--z3rlimit 20"
let my_function ... : Tot unit ... =
  ... body steps ...;
  last_step arg1 arg2
#pop-options
```

### Symptoms

- Error 168 (Syntax error) at the `#pop-options` line, column 12 (end of line
  for unindented `#pop-options`)
- The error line number points to `#pop-options`, not the semicolon — this is
  misleading because the actual bug is the trailing `;` on the previous
  expression line

### Detection

Grep for `;\n#pop-options` in F* source files (semicolon at end of line,
immediately followed by `#pop-options` on the next line).

### Why it matters

This was masked by `--cache_checked_modules` — the `.checked` files from a
full build with proper include paths hide the syntax errors.  Direct
LSP-based checks always catch it.

---

## 38. `if-then` Without `else` as a Whole `unit`-Returning Body

**Critical lesson**: A loop callback that returns `unit` (in Pulse, the body
of a `for`/`while` `fn`; in older code a `C.Loops.for` callback) is a function
with a `unit` return type.  When the ENTIRE body is a bare `if cond then expr`
without `else`, F* reports Error 168 because `unit` requires both branches to
produce `unit`.

### The pattern

```fstar
(* BROKEN — if-then without else is the entire function body *)
let body_loop (i: U32.t {0 <= U32.v i \/\ U32.v i < 32})
  : Tot unit
  = if not (U8.eq (B.index buf i) (B.index expected i)) then
      B.upd result 0ul 0uy

(* FIXED — add else () *)
let body_loop (i: U32.t {0 <= U32.v i \/\ U32.v i < 32})
  : Tot unit
  = if not (U8.eq (B.index buf i) (B.index expected i)) then
      B.upd result 0ul 0uy
    else ()
```

### When `else` is NOT needed

The pattern `if cond then expr; next_thing` IS valid because `;` sequences
to the next expression.  The `if` is part of a larger expression chain.

```fstar
(* VALID — semicolon chains to next statement *)
if U8.eq b0 0uy then B.upd result 0ul 0uy;
let computed_key = B.alloca 0uy 32ul in
...
```

### Symptoms

- Error 168 (Syntax error) at a line AFTER the loop body, often at a
  `#pop-options` or module-level doc comment
- The error position is misleading — the real bug is the missing `else`
  in the loop body function

### Detection

Grep for `= if .* then .*\n  in` or `= if .* then .*$` (without `else`
or trailing `;`) in `unit`-returning bodies that are loop callbacks.

The 7 instances found in `Test.Integration.fst` were all loop callback bodies
that did byte-by-byte comparison and set a result flag on mismatch.

---

## 39. Proposal-Level Byte Index Errors — Verify Against the Actual Structure

**Critical lesson**: When auditing byte-index lemmas in a
proposal, verify indices against the ACTUAL build function body, not
against analogous structures from other messages.

### The false-positive

A proposal claimed a server-handshake lemma had an off-by-one bug
where the cipher suite was at bytes 37-38 instead of 35-36.  This was
WRONG — the auditor confused the server message (cipher_suite directly
at offset 35-36) with the client message (which has a `suites_len` field
before the cipher suites).

In `build_server_body`:
```
bytes 0-1:   version (0x0303)
bytes 2-33:  random (32 bytes)
byte  34:    id_len   (0x00)
bytes 35-36: cipher_suite     (0x1303)  ← CORRECT, no length field
byte  37:    compression      (0x00)
bytes 38-39: extensions_len
```

The server message has NO `suites_len` field — unlike the client message
where `cs_len = client_msg[cs_pos..cs_pos+2]`.  The cipher suite bytes are
directly in the server body.

### Prevention

1. **Trace the source function, not memory**.  Open the `build_*` function
   and count bytes from the first `[@]` or list cons.
2. **Include an ASCII layout table in the lemma's fsdoc** — this serves
   as the single source of truth for byte indices (fstar-proofs §32).
3. **Never analogize from another message type**.  Each message has its own
   wire format.  Two messages may share field names but differ in structure.
4. **When a proposal claims a bug, verify before implementing** — blindly
   applying false-positive findings would have broken correct lemmas.

## 40. Admit-Count Drift — Audit Procedure and Reliable Counting

**Lesson**: Admit counts drift across doc headers, task lists,
module `@header` comments, and the actual source.  A miscounted total
propagates to every derived goal.

### Why naive `grep -c 'admit'` lies

`grep -c 'admit'` counts MENTIONS, not code sites:
- doc-header prose ("Admit count: 16 code-site admit() calls")
- justification comments inside `(* ... *)` blocks
- `admit_smt_queries` (a different category) appears in `#push-options` lines
- the word "admission" / "admit" in prose

Counting code sites requires pattern disambiguation.

### Reliable patterns (per-module breakout)

```bash
# admit() code sites — matches the actual escape-hatch call
grep -c '= admit()\|admit ()\s*$' Module.fst

# admit_smt_queries regions — count the #push-options lines (not the prose)
grep -c '#push-options .*admit_smt_queries true' Module.fst
```

The three admit() forms to catch:
1. `= admit();` — function body is just the escape hatch
2. `= admit ();` — same call, with a space before the unit argument (so a
   pattern for `admit()` alone misses it)
3. bare `admit();` (indented) — mid-function escape hatch, often at the
   top of a `(* ... *)` block that ends right before the call

Pulse spells it `fn f … { admit () }`, so a `^let`-anchored pattern misses
every one of them — count `admit` **un-anchored**, then classify.

### The audit procedure

1. Per-file `grep -n` of `admit()` and manually classify each hit:
   code site vs comment vs doc header.
2. Cross-check the doc `@header` count against the grep count.
3. Update the package-status table AND every task list that references the
   total in the same commit.
4. Recompute all derived goals — the running-total arithmetic must be
   consistent from the corrected baseline.

### Watch for these drift patterns

- **Double-count from a prior reconcile**: a doc says "8→9" or "11→10" but
  the net effect was never propagated to the totals.
- **Per-module sub-counts that sum to a different total than stated** — if
  the parts sum correctly but the header total is off, the header is wrong.
- **Lemma-count drift** in the same files (fstar-docs §9): use the same
  `grep -c '^let lemma_'` procedure and fix the header/table in the same commit.

---

## 41. `//` Line Comments Are Valid F* — Distinct From `///` Doc Comments

**Lesson**: F* accepts BOTH `(* ... *)` block comments
AND `//` line comments.  The lexer treats `//` to end-of-line as a comment,
just like C.  This is a common point of confusion when auditing:

```fstar
(* This is a valid F* block comment *)
// This is ALSO a valid F* line comment
let x : int = 1 // trailing line comment is valid too
```

### The `///` vs `//` distinction

A common documentation rule says "all `///` comments SHALL be converted to
`(** ... *)`".  That rule is about **triple-slash** `///` (the doc-comment
convention in some editors/languages), NOT about **double-slash** `//`.

```fstar
/// THIS is the doc-comment style that must be converted to (** ... *)
//  THIS is a regular line comment — valid and NOT subject to the (**) rule
type x = int
```

### Where `//` is idiomatic

Inline test-reference annotations on data elements are fine as `//`:

```fstar
let admit_inventory : list (string & string) = [
  ("helper_a", "composition"),  // test: test_suite_case_a
  ("helper_b", "composition"),  // test: test_suite_case_b
]
```

These are regular comments (carry no doc meaning, not surfaced by LSP hover),
so `//` is correct and `(** ... *)` would be over-verbose for per-element
annotations.

### Audit check

Do NOT flag `//` as a violation of the `///`→`(**)` rule.  Only `///`
(triple slash) requires conversion.  `//` is a legitimate line comment.

---

## 42. Stale `.checked` Files in `src/` Mask Bugs — Remove After Direct `fstar.exe` Runs

**Lesson**: Direct `fstar.exe` runs WITHOUT `--odir`
(or without `--cache_dir`) write `.checked` files into the SAME directory
as the source (`src/Module.fst.checked`) rather than the canonical
`out/checked/` location.  These stray `.checked` files are the cache-masking
hazard described in fstar-proofs §35, but they sit NEXT to the source where
they are easy to overlook.

### Detection

```bash
# Stray .checked files in src/ (gitignored, but stale)
ls src/*.checked 2>/dev/null
```

`.checked` files ARE gitignored (via `*.checked` in the root `.gitignore`),
so they never appear in `git status`.  This makes them invisible to the
standard "is my tree clean?" check — you must `ls` for them explicitly.

### Why remove them

1. **They mask syntax/name-resolution bugs** — a build with
   `--cache_checked_modules` loads the stale `.checked` file instead of
   re-checking the source, hiding errors introduced after the cache was
   written (e.g. a name-resolution bug).
2. **They are in the wrong location** — canonical location is
   `out/checked/`, so `src/*.checked` is always a sign of a stray build.
3. **They drift** — source edits do not invalidate them; the `.checked`
   content reflects an older source state.

### Safe removal (back up first)

**Not `/tmp`.**  `/tmp` is cleared on reboot, so a backup there is gone by the
next session while the `ls` that "confirmed" it was still in the transcript.
Use a durable location:

```bash
B="$HOME/.cache/backups/$(date +%Y%m%d-%H%M%S)-checked"
mkdir -p "$B" && cp src/*.checked "$B"/ 2>/dev/null && ls "$B"
rm src/*.checked
```

No commit is needed — the files are gitignored and regenerable.  But the
ACT of removal is part of "polish": a clean `src/` contains only `.fst`
files.

### Prevention

- Always pass `--odir out/checked` (or `--cache_dir`) to `fstar.exe` so
  `.checked` files land in the canonical gitignored location.
- Add `ls src/*.checked` to any polish/audit checklist.
- A from-source single-module check does NOT use `.checked` caches, so it is
  immune to this hazard — prefer it for individual-module verification.

## 43. Greedy in an Invertible-Syntax Codec — Bounded Greedy, Not Unbounded

**Critical lesson**: The invertible-
syntax `codec` contract is `roundtrip : dec (enc v ++ r) == Inr (v, Seq.length
(enc v))` — the decoder must consume EXACTLY `|enc v|` bytes, a length
DETERMINED BY THE VALUE, not by the input.  An **unbounded** greedy decoder
("consume until predicate fails", a GADT-era `many`) has no such
bound, so it is NOT a valid codec — its consumed length depends on the input
suffix, and it cannot satisfy the roundtrip except under a non-compositional
`rest_cond` (`r == Seq.empty`, see the single-value pattern).

The codec DOES admit **bounded** greedy — `digits_to_int max_len f` is the
canonical proof.  Its decoder `digits_to_int_decode_go f s max_len 0 0` consumes
digits until a non-digit but is bounded by `max_len` (`decreases k`, `k = max_len`).
The three ingredients that make bounded-greedy invertible:

1. **`enc v` is canonical/minimal** — `digits_encode v` has no leading zeros,
   exact digit count, no trailing ambiguity.
2. **`dec` is bounded** by a `max` parameter (or a delimiter), not merely
   "until predicate fails".
3. **`rest_cond` ties value + suffix** with the 3-disjunct shape:
   ```fstar
   rest_cond = (fun v r ->
     List.Tot.length (digits_encode v) = max_len \/   (* consumed the whole bound *)
     Seq.length r = 0 \/                              (* no suffix *)
     (Seq.length r > 0 /\ not (is_digit (Seq.index r 0))))
   ```

### The bounded-greedy template (for `text_chars`, `ows`, HTTP runs, etc.)

Any GADT-era `make_codec`/`many_codec max c` greedy site becomes:

```fstar
let run (max: nat) (pred: byte -> bool) : codec (list byte) = {
  enc       = fun bs -> seq_of_list bs;            (* canonical *)
  dec       = bounded-greedy scan stopping at max bytes OR non-matching; (* BOUNDED *)
  wfcv      = fun bs -> length bs <= max /\ for_all pred bs;
  wfcv_prop = fun bs -> length bs <= max /\ for_all pred bs;   (* prop form *)
  rest_cond = fun bs r -> length bs = max \/ Seq.length r = 0 \/ not (pred (Seq.index r 0));
  roundtrip = induction on bs (same shape as count_roundtrip_list / digits);
  ...
}
```

The `rest_cond`'s first disjunct ("encoded length == max") is what makes the
bounded greedy decoder stop exactly at `|enc v|` — the MAXIMUM bound forces
canonical encoding to be the full run, mirroring `digits_to_int` exactly.

### The two viable patterns and the trade-off

| Pattern | rest_cond | Invertible? | Composable via `product`? |
|---|---|---|---|
| `digits_to_int max_len` (bounded greedy) | 3-disjunct (max \/ empty \/ next non-match) | ✅ | ✅ (delimiter = "next byte non-match") |
| symbolic-anchor (`rest_cond = r == Seq.empty`) | `r == Seq.empty` | ✅ | ❌ (no following delimiter) |
| `count n c` (static count) | (fixed n) | ✅ | ✅ but `n` must be a compile-time constant |
| `many`/unbounded greedy | n/a | ❌ | ❌ |

**#3 (length-prefix) is BLOCKED**: `count n c` requires STATIC `n : nat`, so
"read length `n` from the wire, then `count n c`" needs a monadic `bind` (a
`Bind`/`length_count` primitive), which the record codec REMOVED and deferred as
future work (a `length_count` primitive, with a `custom` codec used in the
interim).

### Known F* gotchas hit while building these

- **`%`/`pow2` normalization works out of the box** — `a * b` is multiplication
  with no `open` (§35, §98).  A residual
  `Error 19: expected uint_t UInt8.n (= byte) got nat` on
  `UInt8.uint_to_t (int_of_char c % 256)` is then a *refinement* problem, not an
  operator one: give the `%` a bound (`0 <= … /\ … < 256`) before `uint_to_t`.

- **Name collision**: `Codec.Types.string_to_bytes : string -> byte_seq`
  collides with a downstream `Text.Codec.string_to_bytes : string -> list byte`.
  Downstream modules that `open Codec` and REDEFINE `string_to_bytes` with
  a different return type get confusing `byte`/`nat` subtyping errors far from
  the real site.  Rename the downstream helper (`text_string_to_bytes`) and
  expose the public API as a thin alias.

- **F* char roundtrip**: `char_of_int (U8.v (uint_to_t (int_of_char c % 256))) == c`
  for ASCII `c < 128` is provable via `FStar.Math.Lemmas.small_mod (int_of_char c) 256`
  + `FStar.Char.char_of_u32_of_char c` (NOT `u32_of_char_of_u32` — the wrong direction
  silently fails).  The map-level string roundtrip needs a
  nested `list char` induction, NOT a `()`-body (`ensure True`).
  ⚠️ That induction is a `let rec`, and it hits the §44 re-verification blocker
  when a later roundtrip lemma calls it — see §44 for the workarounds.

- **Slice-recursive scan beats pos-based scan**: for the bounded greedy decoder,
  recurse on `FStar.Seq.Properties.tail input` (= `slice input 1 (length input)`,
  carrying `length > 0`) rather than `scan input pos` with
  `decreases (length input - pos)` — the latter needs a nested shift lemma SMT
  cannot chain; the former aligns with `list cons` induction and uses
  `append_slices` + `lemma_seq_of_list_cons`.

## 44. Recursive Lemma Re-verification Breaks `small_mod` at Call Sites

**Critical lesson**:
A **recursive** lemma (`let rec`) whose body calls `FStar.Math.Lemmas.small_mod
(int_of_char c) 256` (or any fact derived by unfolding a recursive predicate)
FAILS to re-verify the instant F* re-checks it when a LATER lemma in the SAME
module CALLS it.  The recursive requires predicate (`List.Tot.for_all` OR a
locally-defined `let rec all_ascii_ok`) is OPAQUE to SMT in the caller's
context, so `small_mod`'s `0 <= x < 256` precondition cannot be discharged
from `int_of_char c < 128` (which only follows from unfolding the recursive
predicate on a `cons` list).

**Symptoms**:
- The recursive lemma's body verifies perfectly when the module has NO
  later definition that references it.
- The instant a later `lemma_X_roundtrip` calls it, the error moves BACK to
  the recursive lemma's `small_mod`/`assert` line — even though that line
  already verified at definition time.
- `#restart-solver`, `--z3rlimit 2000`, `--split_queries always`, SMTPat
  unfold lemmas (`[SMTPat (for_all f (h::t))]`), and `for_all_mem` do NOT fix it.

**Root cause**: recursive functions/predicates (`let rec`) are opaque to SMT
across their own module's later re-encodings (fstar-proofs §2).  Neither
`List.Tot.for_all` (recursive) nor a hand-written `let rec all_ascii_ok`
unfolds its `cons` case in a polluted context.

**Consequence for F* char roundtrips**: proving `text_bytes_to_string
(text_string_to_bytes s) == s` for ASCII strings requires char→byte induction
(§43), and that induction MUST be a `let rec`.  If the roundtrip codec lemma
also lives in the same module as the scan lemmas, the recursive char lemma is
re-verified and blows up.

**Two viable workarounds (both verified in isolation, integration is the hard
part)** — ordered by preference:
1. **Isolate the recursive char roundtrip in a child module that touches ONLY
   PURE non-recursive `string -> list byte` / `list byte -> string` maps** (NOT
   `char_of_int`-based per-byte predicates).  The `char_of_int`/`char_of_u32`
   SMTPat family is the actual cross-module polluter (§18); a plain `map`-based
   `text_string_to_bytes`/`text_bytes_to_string` (marked `unfold`) is transparent
   across the boundary.  Bridge back ONLY the pure map equality.  The per-byte
   ASCII fact (`int_of_char c < 128`) should then be derived NON-recursively, or
   carried on an explicit `head: char` parameter so `small_mod` never relies on a
   recursive `for_all`/`memP` unfold.
2. **Make the requires NON-recursive**: encode the head predicate as an explicit
   `head: char` argument with `int_of_char head < 128 && pred head` directly in
   the `requires`, recursing on `tl` with the same explicit head-parameter shape.
   This removes `for_all`/`all_ascii_ok`/`memP` unfold from the `small_mod` path
   entirely.
3. **Last resort**: `assume val` (an honest axiom, §27) for the roundtrip lemma,
   backed by a unit test.  Never `admit()` in a body.

**Status**: this is an OPEN F* SMT limitation, not a proof gap.  The bounded-greedy
codec structure (§43) is correct; only the roundtrip lemma's SMT discharge is
blocked.  `assume val` (§27) at the roundtrip lemma is the honest fallback, NOT
`admit()` in the body, if a trade-off must be accepted — but prefer pushing the
char roundtrip into a genuinely separate, SMT-clean module and bridging only
pure `string -> list byte` maps (transparent, non-recursive) back.

## 45. `Inr` Payload Congruence Fails for Opaque `string` + `Seq.length (seq_of_list …)`

**Critical lesson**:
§44 workaround #1 (isolate the recursive char↔byte roundtrip in a clean child
module) DOES close the §44 blocker for the char induction itself.  But the
parent codec module then hits a SECOND SMT wall when proving the codec
`roundtrip` ensures: the goal is `dec (enc v ++ r) == Inr (v, Seq.length (enc v))`
with `v : string`, and the SMT solver refuses to substitute either (a)
`text_bytes_to_string bs == s` (a `string` equality from
`FStar.String.string_of_list_of_string`, an opaque primitive) or (b)
`m == Seq.length (seq_of_list …)` (an opaque `Seq.length` of `seq_of_list`, even
though `seq_of_list` carries the `{List.length l == length s}` refinement) into
the `Inr` / tuple constructor of `either decode_error (string & nat)`.

**Why bare-variable congruence works but this does not**:
`f x n == f y n` with `x == y` (both BARE string variables) discharges fine.
But `Inr (text_bytes_to_string bs, n) == Inr (s, n)` with
`text_bytes_to_string bs == s` does NOT — `text_bytes_to_string bs` is
`string_of_list (map f (map g (list_of_string s)))`, an OPAQUE complex term, not
a bare variable.  SMT cannot substitute a `squash (complex_term == s)` into a
constructor argument because it cannot normalize `complex_term` to `s`.

**Reproducibility is hypersensitive to SMT context pollution (§5)**: the exact
same roundtrip lemma body verifies at 0 errors in a MINIMAL module (the codec
library + child module + scan/dec/enc/wfcv/rest-cond + roundtrip), but fails in
the real text codec module once `crlf`/`sp` (which use `map_`, `product`,
`byte_val` combinators) and the `text_chars` `custom` call are added AFTER the
lemma.  The `custom` combinator's internal `roundtrip` field re-asserts
`wfcv v` / `wfcv_prop v` /\ `rest_cond v r` (§18 opaque `.wfcv`/`.rest_cond`),
and this re-verification of a later-defined combinator chain pollutes the SMT
context.

**Two independent friction points (do not conflate)**:
1. The roundtrip LEMMA body's final `Inr`-with-`string` congruence — needs the
   shape `assert (dec input == Inr (text_bytes_to_string bs, |bs|)); assert (...
   == Inr (s, |bs|)); assert (... == Inr (s, Seq.length (enc s))); ()` with each
   step a bare-variable substitution.  Verifies when the module is clean.
2. The `custom` combinator's internal asserts at the `text_chars` call site —
   the `custom.roundtrip` field body fires `assert (wfcv_custom v)` etc. and the
   complex `text_chars_rest_cond`/`text_chars_wfcv` arguments don't discharge
   under the combinator's default rlimit.

**CLOSED**.  The fix is a COMBINATION of three changes,
each independently necessary:

1. **Move `crlf`/`sp` into a child module** (the delimiters module) (§45
   workaround #2).  A `map_`/`product`/`byte_val` chain defined *after*
   `text_chars` in the same module pollutes the SMT context (§5) and breaks the
   `custom` roundtrip verification.  The codec must be a SINGLE combinator
   (`text_chars`); the delims go in their own module that downstream code opens
   directly.

2. **Prove `dec_consumed_bound` for real** — the original had a `()` body, but
   `n <= Seq.length input` for a bounded-greedy scan is NOT trivial.  Add an
   induction lemma `lemma_scan_consumed_le_len` (recurse on `|input| + max`,
   use `Seq.length (tail input) == Seq.length input - 1` in the matchable branch)
   and call it from `dec_consumed_bound`.  The `()` body silently fails the
   moment the module is otherwise clean (Error 19 at the empty body).

3. **`mk_char` gate on the EXACT `char_code` bound** (UTF-8 decoder):
   `FStar.Char.char_of_int` has argument type `i: nat{i < 0xd7ff \/ (i >= 0xe000 /\
   i <= 0x10ffff)}`.  Gate every `char_of_int` call with an `if cp >= 0 &&
   cp < 0xD7FF then ... else if cp >= 0xE000 && cp <= 0x10FFFF then ... else None`
   helper.  Using `cp < 0xD800` is WRONG — the refinement is `< 0xd7ff` (F*'s
   `char_code` excludes 0xD7FF by off-by-one), so only the exact `< 0xD7FF` bound
   discharges.  This is what lets `utf8_decode_one` avoid `magic ()` entirely.

**Result**: the text codec, its delimiters child module, and its UTF-8 child
module all verify at 0 admits / 0 magic.

**Why the `Inr`-with-`string` congruence worked after all**: the final part of
`lemma_text_chars_roundtrip` (`assert (dec input == Inr (text_bytes_to_string bs,
|bs|)); assert (... == Inr (s, |bs|)); assert (... == Inr (s, Seq.length (enc s)))`)
DISCHARGES in a single-combinator module.  The reported §45 failure was NOT the
final congruence — it was the `custom` call-site Error 19, caused entirely by the
`crlf`/`sp` pollution.  Isolating the delims removed the pollution and the
`custom.roundtrip` field's internal `assert (wfcv_custom v)` etc. then discharged
under `--z3rlimit 2000`.

## 46. `char_code` Off-by-One and the UTF-8 Char Roundtrip Recipe

**Critical lesson**: F*'s `FStar.Char.char_code`
and `char_of_int` use the bound `i < 0xd7ff \/ (i >= 0xe000 /\ i <= 0x10ffff)`,
which is **off-by-one** from the Unicode-correct scalar-value bound
`i < 0xd800 \/ (i >= 0xe000 /\ i <= 0x10ffff)`.  The Unicode scalar value 0xD7FF
(the last code point before the surrogate range 0xD800–0xDFFF) is a VALID scalar
value but is EXCLUDED by F*'s `< 0xd7ff`.

**Consequence for a UTF-8 decoder** (`char_of_int cp`): you must gate on the
EXACT `char_code` bound, not the Unicode-correct one:

```fstar
(* WRONG — `cp < 0xD800` does not discharge `cp < 0xd7ff` when cp = 0xD7FF *)
let mk_char (cp: int) : option FStar.Char.char =
  if cp >= 0 && cp < 0xD800 then Some (char_of_int cp)
  else if cp >= 0xE000 && cp <= 0x10FFFF then Some (char_of_int cp)
  else None

(* RIGHT — matches FStar.Char.char_code exactly *)
let mk_char (cp: int) : option FStar.Char.char =
  if cp >= 0 && cp < 0xD7FF then Some (FStar.Char.char_of_int cp)
  else if cp >= 0xE000 && cp <= 0x10FFFF then Some (FStar.Char.char_of_int cp)
  else None
```

This `mk_char` gate is what lets `utf8_decode_one` avoid `magic ()` entirely —
every `char_of_int` sits behind an explicit validity branch, so the refinement
discharges without an admit.

**The UTF-8 encode→decode roundtrip proof recipe** (proved 0-admit):

1. Split into 4 per-byte-length lemmas (`lemma_utf8_{1,2,3,4}byte`), each
   `(requires int_of_char c in [range])` `(ensures utf8_decode_one (char_to_utf8 c)
   == Some (c, []))`.
2. In each body, use `FStar.Math.Lemmas.lemma_div_mod code (1 << shift)` to prove
   `code == shift * (code / shift) + code % shift` — the byte-reassembly identity.
3. Assert each encode byte's continuation-classification (`is_cont b ==
   U8.v b >= 0x80 && U8.v b < 0xC0`) so the decoder's guard branches resolve.
4. Conclude with `FStar.Char.char_of_u32_of_char c` — the one primitive that
   bridges `char_of_int (int_of_char c) == c` (NOT `u32_of_char_of_u32`, the
   wrong direction; see below).
5. Top-level `lemma_utf8_roundtrip` dispatches on `int_of_char c` with the 4
   ranges: `< 0x80`, `< 0x800`, `< 0x10000`, else (the 4-byte case covers
   `0x10000 .. 0x10FFFF`, which is automatic from `char_code`).

**Direction gotcha**: `FStar.Char.char_of_u32_of_char c : char_of_u32 (u32_of_char c)
== c` (char, then back).  `FStar.Char.u32_of_char_of_u32 c : u32_of_char (char_of_u32 c)
== c` (code point, then back).  For a decoder that reconstructs a code point from
bytes and must land on the ORIGINAL `c`, you want `char_of_u32_of_char` — the
wrong direction (`u32_of_char_of_u32`) silently fails to connect the reconstructed
code point back to `c` because the two are `char_of_u32 (u32_of_char c)` vs
`char_of_int (reconstructed_code)`, numerically equal but syntactically distinct.

**Overlong/surrogate/above-max rejection**: prove by concrete `()`-body lemmas on
literal byte lists — e.g. `utf8_decode_one [0xC0uy;0x80uy] = None` (overlong),
`[0xEDuy;0xA0uy;0x80uy] = None` (surrogate U+D800), `[0xF4uy;0x90uy;0x80uy;0x80uy]
= None` (above 0x10FFFF).  These normalize directly; no `admit` needed once the
decoder's leading-byte ranges (`0xC2..0xDF`, `0xE0..0xEF`, `0xF0..0xF4`) exclude
the overlong/above-max first bytes.

### F* doc-comment vs type discrepancy (the `0xd800` vs `0xd7ff` trap)

**Critical lesson**: `FStar.Char.fsti`'s DOC comment
says `char_code` is "not between 0xd800 and 0xe000" (Unicode-correct), but the
ACTUAL type refinement is `n: U32.t{U32.v n < 0xd7ff \/ (U32.v n >= 0xe000 /\
U32.v n <= 0x10ffff)}` — which is **off-by-one**: it uses `< 0xd7ff` (exclusive),
excluding U+D7FF, a VALID Unicode scalar.  The doc comment is WRONG (or
stale) relative to the enforced type.

**Consequence**: gate `char_of_int` on the ACTUAL type bound (`< 0xD7FF`), never
on the doc comment (`< 0xD800`).  Trusting the doc comment and writing
`cp < 0xD800` makes `char_of_int 0xD7FF` a type error (0xD7FF fails the real
refinement `i < 0xd7ff`).  Always confirm the bound against
`fstar/ulib/FStar.Char.fsti` SOURCE, not its prose.

**Build-time pinning pattern**: when a module's correctness depends on a
external-library bound (like `char_code < 0xd7ff`) that could change in a future
release, add a pinning lemma that FAILS to verify if the bound drifts:

```fstar
(* Fails loudly if F* widens char_of_int to accept 0xD7FF *)
let lemma_char_code_bound_pinned () : Lemma
  (ensures mk_char 0xD7FF == None /\ mk_char 0xE000 == Some (char_of_int 0xE000))
  = ()
```

If a future F* release makes `char_of_int 0xD7FF` legal, `mk_char 0xD7FF` becomes
`Some ...`, and the `== None` conjunct fails verification — a loud signal that the
documented limitation (U+D7FF unrepresentable) must be revisited.  This turns a
silent semantic drift into a build failure.  Prefer this over a prose-only
"documented limitation" note whenever the assumption is load-bearing.

### REC [2] surrogate-rejection lemmas must be `int`-level, not `char`-level

**Verified**: when enforcing a code-point exclusion set, the SURROGATE branch
is special.  A surrogate code point (e.g. `0xD800`) is NOT a representable
`FStar.Char.char` — the `char_of_int` refinement is `< 0xd7ff \/ (>= 0xe000 /\
<= 0x10ffff)`, so
`FStar.Char.char_of_int 0xD800` is a TYPE ERROR (Error 19, the refinement
cannot be discharged).  Therefore:

```fstar
(* WRONG — ill-typed: 0xD800 fails the char_of_int refinement *)
let lemma_reject_surrogate () : Lemma
  (valid_char (FStar.Char.char_of_int 0xD800) == false) = ()

(* RIGHT — state the surrogate exclusion at the CODEPOINT (int) level *)
let lemma_reject_surrogate () : Lemma
  (ensures valid_cp 0xD800 == false) = assert_norm (valid_cp 0xD800 == false)
```

Pattern: define the exclusion predicate at BOTH levels — `valid_cp : int ->
bool` (self-contained bounds, no dependency on another predicate so it can
sit beside the other char predicates) and `valid_char : char -> bool =
valid_cp (int_of_char c)`.  The surrogate vector is provable ONLY at the
`int` level; the controls/noncharacters (`#x1`, `#xFFFE`, …) ARE representable
`char`s so they can be stated at either level.

### Decimal-vs-hex char-ref rejection asymmetry

A char-reference-exclusion rejection through the FULL `char_ref.dec` chain
discharges with a bare `= ()` only for the DECIMAL branch, not the HEX branch.
Reason: `digits_to_int`'s decoder (`digits_to_int_decode_go`) carries its value
guard `f` INLINE (checks `f a` at each terminal boundary), so `&#1;` reduces in
one step.  The hex analogue (`hex_digits_to_int`) is built as a `custom` over
`hex_decode_go` which has NO `f` gate — its [.dec] decodes the digit run to the
raw `int` and only the enclosing `map_` forward map (`mk_char`) rejects.  That
`map_`-over-`custom`-over-`between` reduction is opaque (fstar-proofs §15/§18),
so the noncharacter rejection must be stated at the GATE level
(`is_valid_cp 0xFFFE == false /\ mk_char 0xFFFE == None`), matching the
existing `lemma_char_ref_reject_surrogate`/`_above_max` pattern — NOT through
`char_ref.dec (seq_of_list [&#xFFFE;])`.

## 47. Second-Order `Lemma` Parameter in a `let rec` → "incomplete quantifiers"

**Critical lesson**: A `let rec` lemma (or
function) with a **`Lemma`-typed higher-order parameter** produces a
SECOND-ORDER quantified SMT goal that Z3 reports as `unknown because
(incomplete quantifiers)` — regardless of rlimit or fuel.  This is DIFFERENT
from (and was confused with) the opacity of mutually-recursive `let rec ... and`
predicates (§2).

### The two distinct quantifier sources (do not conflate)

1. **Mutually-recursive `let rec ... and ...` predicates** (e.g.
   `element_wf`/`node_wf`/`children_wf`) — opaque SMT symbols.  FIXED by
   de-mutualization: make ONE function the FUEL-indexed self-recursion and
   pass the "other" checker as a **plain function VALUE** (first-order).
   This WORKS — after de-mutualization, `node_wf fuel n` / `children_wf
   (node_wf fuel) ns` typecheck and UNFOLD cleanly under `--z3rlimit 80`.

2. **A `(fe: nat) -> (e) -> (suffix) -> Lemma (requires ..) (ensures ..)`
   parameter** (the "element_rt" pattern) passed into `let rec
   lemma_children_roundtrip` — a SECOND-ORDER function argument.  When the
   recursive equation is SMT-encoded, the `forall element_rt.` quantifies over
   a function that itself carries a `Lemma` (a `requires`/`ensures`), so Z3
   cannot instantiate it to discharge the post-condition.  NO amount of
   `--fuel`/`--ifuel` (tried 8/8) or `--z3rlimit` (tried 2000, uses only ~30)
   or `--split_queries always` closes it — the goal is genuinely undecidable
   ("incomplete quantifiers" with near-zero rlimit consumption, NOT "canceled"/
   timeout).

### How to recognize the second-order case

`--query_stats` shows `failed {reason-unknown=unknown because (incomplete
quantifiers)} ... rlimit 2000 (used rlimit ~30.0)` — the tiny `used rlimit`
vs the large `rlimit` is the tell: it is NOT under-resourced, it is
undecidable.  Contrast with a real timeout (`unknown because canceled`, used
rlimit ≈ rlimit).

### The workaround hierarchy (for mutually-recursive AST roundtrips)

A tree type `element ⇄ children(list of node) ⇄ element` has an INHERENT
mutual recursion.  The two encodings both break:
- `let rec ... and ...` → opaque (§2).
- higher-order VALUE param → second-order (#2 above).

Neither is SMT-decidible for the roundtrip post-condition.  The known-viable
paths are: (a) hand-write a single fuel-indexed self-recursion that does NOT
need to call the sibling lemma at the SAME fuel (requires the sibling fuel to
also decrease — not the case for a sibling list, where the element decoder is
held at a CONSTANT fuel across siblings); or (b) prove the CONCRETE vectors by
bounded `assert_norm`/`norm` (fuel = the small concrete depth, not the
`element_fuel = 1024`), dropping the general recursive lemma.  Prefer (b) for
user-facing roundtrip lemmas over a small test suite; keep the general lemma
as a documented `assume val` (#27) ONLY as a last resort — never `admit ()` in
a body.

### Path (b) empirical findings

Three VERIFIED facts refine path (b):

1. **Fuel-bridge DOES discharge.**  For a CLOSED example `ex` of depth `d`,
   `node_enc element_fuel (Element ex) == node_enc d (Element ex)`
   (with `element_fuel = 1024`) VERIFIES as a `()`-body lemma under
   `#push-options "--fuel 16 --ifuel 4"`.  The recursion is STRUCTURALLY
   `d` deep (it stops at text/empty leaves), so SMT unfolds ~`d` steps even
   though the fuel VALUE is 1024 — the fuel is just arithmetic, not a
   structural-unfold cost.  So bridging the large production fuel to the
   small concrete depth is NOT the blocker.

2. **The roundtrip itself does NOT discharge by fuel alone.**
   `element_dec d (node_enc d (Element ex) @ []) == Some (ex, [])` FAILS
   as a `()` body even at `--fuel 16 --ifuel 4`.  Matching the DECODED
   structure back to the original requires more than unfolding — it needs the
   leaf-lemma chain + structural reasoning SMT cannot do autonomously.

3. **`@` (list append) opacity (§14) blocks the MANUAL unroll.**  The
   element encoder/decoder (`element_body_enc`/`children_enc`/`children_dec`)
   are written with `@`-append (`nb @ (0x3E :: (children_enc ... @ close))`),
   and SMT cannot match a manually-constructed `body` against the encoder's
   `@`-chain (§14: append is opaque, cons is transparent).  So the manual
   step-by-step roundtrip (`assert (node_enc ... == <manual bytes>);
   leaf_lemmas`) FAILS at the very first encoding equality.  **The fix is to
   REWRITE `element_body_enc`/`children_enc` (and mirror `children_dec`) in
   CONS-ONLY form (§14), after which the manual unroll (or even `norm`) can
   compute the closed roundtrip.**  This is the concrete next step for path
   (b).

Net: the production combinator codec carries its roundtrip proof in
`.roundtrip` (0-admit, nix-verified); the list-level mirror's user-facing
roundtrip lemma needs the cons-only rewrite of the encoder/decoder before the
bounded-computation proof can close.

### Path (b) RESOLUTION — CONFIRMED, corrects findings #2/#3

The resolving session PROVED the four concrete vectors at 0 admits / 0 magic /
0 assume, with the full build GREEN.  The prior findings need two
CORRECTIONS and one ADDITION:

- **CORRECTION to finding #3 (cons-only is NOT required).**  The `@`-based
  `element_body_enc`/`children_enc` NORMALIZE FINE for CONCRETE closed terms:
  `assert_norm (node_enc d (Element ex) == [0x3C;…])` discharges for the
  empty/paired/nested vectors WITHOUT a cons-only rewrite.  §14's append
  opacity applies only to SYMBOLIC prefixes, not to closed literals — the
  normalizer unfolds `@` over a concrete left side directly.  (A cons-only
  rewrite attempt with inner `let rec go` to rebuild the list produced
  Warning 242 — inner let-rec not SMT-encoded — and was ABANDONED.)

- **CORRECTION to finding #2 (decode needs leaf lemmas, not just fuel).**
  The decode reconstruction fails on OPQUE `string` equality (§45):
  `text_bytes_to_string [0x61uy] == "a"` does NOT normalize, so
  `element_dec d [bytes] == Some (ex, [])` needs
  `lemma_text_string_to_bytes_roundtrip pred "a"` (which chains
  `FStar.String.string_of_list_of_string`) called for EVERY string
  in the vector, plus `assert_norm (text_string_to_bytes "a" == [0x61uy])` to
  fix the encode side.

- **ADDITION — `@ []` does not reduce in [ensures].**  The concrete lemmas'
  [ensures] uses `element_dec element_fuel (… @ [])`, and `@ []` has NO
  automatic reduction.  Add `List.Tot.Properties.append_l_nil (node_enc
  element_fuel …)` at the top of the body.

- **ADDITION — remove the dead WF/depth predicates.**  Once the general lemma
  is dropped, [node_wf]/[node_depth]/[children_wf]/[no_adjacent_text] are dead
  code AND pollute the SMT context (§5/§44) enough to break the otherwise-
  working empty-element lemma.  DELETE them.

- **ADDITION — LSP is looser than the full build.**  The `{text}` lemma
discharged under `--ifuel 8` via an LSP check, but needed `--ifuel 16` under
the real build.  Use `--fuel 32 --ifuel 16 --z3rlimit 400 --split_queries always`
for ALL four concrete lemmas.

**The complete working recipe (per vector `ex` of depth `d`):**
```fstar
#push-options "--fuel 32 --ifuel 16 --z3rlimit 400 --split_queries always"
let lemma_x_roundtrip () : Lemma
  (ensures element_dec element_fuel (node_enc element_fuel (Element ex) @ []) == Some (ex, []))
  =
  List.Tot.Properties.append_l_nil (node_enc element_fuel (Element ex));     (* @ [] in ensures *)
  assert (node_enc element_fuel (Element ex) == node_enc d (Element ex));  (* fuel bridge *)
  assert_norm (node_enc d (Element ex) == [/* literal bytes */]);             (* encode → literal *)
  lemma_text_string_to_bytes_roundtrip pred "a";  (* one PER string, name + text *)
  assert_norm (text_string_to_bytes "a" == [0x61uy]);
  assert (element_dec d [/* literal bytes */] == Some (ex, []));                 (* decode literal *)
  assert (element_dec element_fuel [/* literal */] == element_dec d [/* literal */]); (* decode bridge *)
  ()
#pop-options
```
Note the GENERAL recursive lemma is genuinely abandoned (NOT `assume val` — it
is dropped entirely); the concrete vectors carry the user-facing guarantee.

---

## 48. Delimiter-Aware Content Scans — the Flat Byte-Level Scan DOES Verify

**Verified lesson**: A codec whose
content is delimited by a multi-byte close marker the content may PARTIALLY
contain (comment `<!--…-->`, CDATA `<![CDATA[…]]>`, PI `<?…?>`), IS expressible
as a FLAT byte-level scan — and that scan VERIFIES at 0 admits, for all three
comment/CDATA/PI, in a single module.

Earlier drafts (§44/§48 as originally written, and the §49 atom reframing) were
WRONG.  Two independent errors in the earlier work:

1. **The comment well-formedness predicate omitted the trailing-`-` case.**  The
   scan stops at `--`, so content ending in a lone `-` merges with the close
   marker `-->`'s leading `-` to form a spurious `--`, truncating the content.
   The correct predicate rejects a trailing `-` AND any `--` (RFC `[15]`
   `((Char - '-') | ('-' (Char - '-')))*` — a `-` must be followed by a
   non-`-`, so it cannot be trailing).  With the trailing-`-` rejection, the
   comment scan discharges.
2. **The PI atom-draft used `c <> '?'`, but the correct single-char constraint
   is `?` followed by non-`>`** (RFC `[16] (Char* - (Char* '?>' Char*))` — `?>`
   is forbidden, but `??` is legal).

### The working pattern (all three, 0-admit)

The scan returns `(content, remaining)` and stops at the delimiter; the
well-formedness predicate is a simple recursive [*_ok] that the scan unfolds in
lockstep (the [text_chars]/[lemma_scan_prefix] structure), and the roundtrip
lemma states its result against a CONCRETE literal close marker:

```fstar
(* Comment: stop at `--`; forbid `--` AND a trailing `-` *)
let rec comment_ok (bs: list byte) : Tot bool (decreases bs) =
  match bs with
  | [0x2Duy] -> false              (* trailing `-` *)
  | 0x2Duy :: 0x2Duy :: _ -> false  (* `--` *)
  | _ :: tl -> comment_ok tl
  | [] -> true

let rec scan_comment (bs: list byte) : Tot (list byte & list byte) (decreases bs) =
  match bs with
  | 0x2Duy :: (0x2Duy :: _) -> ([], bs)   (* stop at `--` *)
  | b :: rest -> let (c, r) = scan_comment rest in (b :: c, r)
  | [] -> ([], [])

let rec lemma_scan_comment_exact (content: list byte) (r: list byte)
  : Lemma (requires comment_ok content == true)
          (ensures scan_comment (content @ [0x2Duy;0x2Duy;0x3Euy] @ r)
                    == (content, [0x2Duy;0x2Duy;0x3Euy] @ r))
          (decreases content)
  = match content with | [] -> () | b :: tl -> lemma_scan_comment_exact tl r
```

CDATA (stop `]]>`, predicate rejects only `]]>`) and PI (stop `?>`, predicate
rejects only `?>`) are structurally identical — no trailing guard for either
(a content ending in `]`/`]]` or `?` merges to `]]]`/`??`, which do NOT match
their stop sequences).

### Why the original §44/§48 experiments failed

They used [no `--`]-only predicates (missing the trailing-`-` case), so the SMT
step at `b :: tl` could not rule out the spurious boundary `--`.  Once the
predicate is RFC-correct, the induction is the ordinary [text_chars]/
[lemma_scan_prefix] walk and SMT discharges it.  **Do NOT reach for the §49
atom reframing — it is unnecessary.**

> **⚠️ Rule (combinator-only parsing).**  Even though the flat LIST-level scan
> verifies, production parsing should be a `codec a` combinator, never a bespoke
> `list byte -> option …` scanner.  The correct deliverable is a new codec
> primitive (`take_until delim content_ok max : codec string`) whose scan is
> BOTH list- AND seq-level; the open work is proving the SEQ-level roundtrip of
> that scan (the multi-byte `delim` lookahead does not yet discharge against the
> opaque `Seq` constructor, §11).  The list-level recipe above is the PROOF
> SKELETON for that combinatorial scan, not a delivered parser.

---

## 49. Atom-Level Reframing for Delimiter-Aware Content (SUPERSEDED — see §48)

> **⚠️ SUPERSEDED.**  This technique was developed as
> a workaround for the failure described in the OLD §48 ("flat scan does not
> verify"), but that failure was itself caused by an INCORRECT well-formedness
> predicate (missing the comment trailing-`-` case).  The flat byte-level scan
> DOES verify once the predicate is RFC-correct (see the CORRECTED §48).  Do
> NOT use this atom reframing for delimiter-aware content — it is unnecessary
> and, for CDATA, actually over-restricts to reject legal `]]` runs.
> Retained below for historical reference only.

**The technique** (historical) that was once thought to close the §48 blocker: when a content
language is a sequence of atoms each of which is locally well-formed (e.g.
comment content `((Char - '-') | ('-' (Char - '-')))*` — each atom is a
non-`-` char OR a `-` immediately followed by a non-`-` char), model the
content as a `list atom`, NOT a flat `list byte` with a `contains_*_delim`
guard.  Well-formedness becomes ELEMENTWISE over the atom list, which SMT
unfolds per-constructor — the exact structure `text_chars`'s `lemma_scan_prefix`
proves (`List.Tot.for_all (byte_matchable pred)`) versus the opaque
crossing predicate `not (contains_comment_delim bs)`.

### The pattern

```fstar
(* atom: PlainChar c (c <> '-') | DashChar c (c <> '-') *)
type comment_atom =
  | PlainChar : char -> comment_atom
  | DashChar  : char -> comment_atom

(* injective atom -> byte list encoding *)
let encode_atom (a: comment_atom) : list byte =
  match a with
  | PlainChar c -> [char_to_byte_trunc c]
  | DashChar  c -> [0x2Duy; char_to_byte_trunc c]

(* elementwise well-formedness over the ATOM list (not the bytes) *)
let atom_ok (a: comment_atom) : bool =
  match a with
  | PlainChar c | DashChar c -> ascii_ok (fun _ -> true) c && int_of_char c <> 0x2D

let rec atoms_ok (atoms: list comment_atom) : Tot bool (decreases atoms) =
  match atoms with
  | [] -> true
  | a :: tl -> atom_ok a && atoms_ok tl

let rec atoms_encode_bytes (atoms: list comment_atom) : Tot (list byte) (decreases atoms) =
  match atoms with
  | [] -> []
  | a :: tl -> encode_atom a @ atoms_encode_bytes tl

(* the scan: decide Plain vs Dash by the head byte; a '-' head consumes two *)
let rec scan_atoms (bs: list byte) : Tot (option (list comment_atom & list byte)) (decreases bs) =
  match bs with
  | [] -> Some ([], [])
  | 0x2Duy :: rest ->
      (match rest with
       | c :: tl ->
         if byte_matchable (fun _ -> true) c && int_of_char (byte_to_char c) <> 0x2D then
           (match scan_atoms tl with
            | Some (ats, r) -> Some (DashChar (byte_to_char c) :: ats, r)
            | None -> None)
         else None   (* '-' at end, or '- -' : invalid *)
       | [] -> None) (* trailing '-' : invalid *)
  | b :: tl ->
      if byte_matchable (fun _ -> true) b && int_of_char (byte_to_char b) <> 0x2D then
        (match scan_atoms tl with
         | Some (ats, r) -> Some (PlainChar (byte_to_char b) :: ats, r)
         | None -> None)
      else None

(* roundtrip: DISCHARGES by induction on the ATOM list *)
let rec lemma_scan_atoms_roundtrip (atoms: list comment_atom)
  : Lemma
    (requires atoms_ok atoms)
    (ensures scan_atoms (atoms_encode_bytes atoms) == Some (atoms, []))
    (decreases atoms)
  = match atoms with
    | [] -> ()
    | a :: tl -> lemma_scan_atoms_roundtrip tl
```

This lemma VERIFIES at 0 admits (proof-of-concept `Probe.fst`),
where the flat-byte `lemma_scan_comment_content_exact` with `not
(contains_comment_delim content)` FAILED across ~27 formulations.

### Why it works

- The `atom_ok` check is ELEMENTWISE over `atoms` (each constructor checks its
  own `char`), so `atoms_ok` unfolds per-constructor exactly as `text_chars`'s
  `for_all (byte_matchable pred)` does.
- The scan decision (Plain vs Dash) is a SINGLE head-byte lookahead that
  matches the constructor, not a 2-byte crossing predicate.
- The trailing-`-` rejection is STRUCTURAL: a trailing `-` cannot be a `DashChar`
  (it has no following char), so `scan_atoms` returns `None` on it — the
  well-formedness constraint is an atom-shape fact, not a separate predicate.

### The string↔atom bridge (next step for the codec)

The AST carries a `string`, so the codec also needs a proven bijection
`string ↔ list comment_atom` (chars to atoms).  This is the remaining piece to
wire the comment codec together: prove `scan_atoms (text_string_to_bytes s)
== Some (atoms, [])` and `text_bytes_to_string (atoms_encode_bytes atoms) == s`
for the valid `s`, using the existing `lemma_text_string_to_bytes_roundtrip` /
`lemma_chars_roundtrip_all` (the string↔bytes bridge).
CDATA uses an analogous atom (`PlainChar c`, `BracketChar c` rejecting `]]>`),
and PI an atom rejecting `?>`.

### When to apply

Any delimiter-aware content whose RFC production is a sequence of locally-
well-formed atoms (`Comment`, `CDSect`, `PI`, and any "`X*` minus a forbidden
subsequence" where the forbidden subsequence is expressible as an atom-shape
constraint).  This is the RECOMMENDED replacement for the flat
`contains_*_delim` + `lemma_scan_*_content_exact` pattern of the earlier §48
draft, which does not verify.

---

## 50. Delimiter-Aware Content Is a LIST-Level Operation — NOT a Seq-Level `codec`

**Supersedes §48's "flat scan DOES verify" follow-up and §49's atom reframing
for the *delivery* decision.**  The three content productions (comment `-->`,
CDATA `]]>`, PI `?>`) roundtrip at 0 admits at the **plain `list byte` level**
with a FLAT recursive scan whose stop condition is a literal-prefix pattern
match; the roundtrip lemma is a plain §48 structural induction on the content
list.  Verified for all three in one module.

### The finding

A design originally wanted `take_until` as a new `codec`
combinator in the codec types module.  That is the WRONG
primitive, because:

1. `codec.dec : byte_seq -> decode_result a` forces the scan over `FStar.Seq`.
2. A multi-byte delimiter lookahead does NOT reduce through the opaque `Seq`
   constructor — even `Seq.index (seq_of_list [0x61uy;0x3Fuy]) 0 == 0x61uy`
   fails for a CLOSED literal (not just symbolically).  Confirmed via four
   independent probe formulations (generic scan, `not_prefix` helper,
   `lemma_bytes_decode_no_prefix`, `no_self_overlap` precondition).
3. The bridging fact a list→Seq plan needs,
   `seq_to_list (seq_of_list l ++ s) == l ++ seq_to_list s`, was ORIGINALLY
   recorded as §11-unprovable, but it IS provable 0-admit via the transparent
   internal stdlib bridges (`lemma_seq_to_list_of_list_append` in the codec
   types module) — see §11 REVISED and §60.  This CORRECTION is what lets the
   list-level scan be wrapped as a `custom` codec with an arbitrary-suffix
   (general-`r`) roundtrip (§60).

### The correct pattern (already proven in-tree)

Delimiter-aware leaf content is a **list-level** operation, exactly like
The canonical example (which already proves the recursive `xml_element`
⇄ `xml_node` AST at 0 admits via list-level `node_enc : fuel -> xml_node ->
list byte` and `element_dec : fuel -> list byte -> option (xml_element &
list byte)` + bounded computation, §47 path b).  The deliverable is:

```fstar
(* content-validity predicates: reject ONLY the forbidden subsequence *)
let rec comment_ok (bs: list byte) : bool =
  match bs with
  | [0x2Duy] -> false              (* trailing `-` — RFC [15] *)
  | 0x2Duy :: 0x2Duy :: _ -> false  (* `--` *)
  | _ :: tl -> comment_ok tl | [] -> true

let rec scan_comment (bs: list byte) : (list byte & list byte) =
  match bs with
  | 0x2Duy :: (0x2Duy :: _) -> ([], bs)   (* stop at `--` prefix of `-->` *)
  | b :: rest -> let (c, r) = scan_comment rest in (b :: c, r)
  | [] -> ([], [])

let rec lemma_scan_comment_exact (content r: list byte) : Lemma
  (requires comment_ok content == true)
  (ensures scan_comment (content @ [0x2Duy;0x2Duy;0x3Euy] @ r) == (content, [0x2Duy;0x2Duy;0x3Euy] @ r))
  (decreases content)
  = match content with | [] -> () | b :: tl -> lemma_scan_comment_exact tl r
```

CDATA (`scan_cdata`, stop at `]]>`, `cdata_ok` rejects only `]]>`) and PI
(`scan_pi`, stop at `?>`, `pi_ok` rejects only `?>`) are structurally
identical; the comment is the only one needing the trailing-`-` guard.
All three + their `lemma_scan_*_exact` roundtrips verify at **0 admits / 0
assumes / 0 magic** (the `(_ok == true)` [requires] carries the guard; the
scan unfolds the predicate in lockstep — §48).

### The lesson (why the multi-byte lookahead is fine at list level, not Seq)

The list scan's stop check is a NON-NESTED constructor pattern (`0x2Duy ::
(0x2Duy :: _)`) over a TRANSPARENT `list`; the induction's head case is a
plain cons, so the SMT solver sees `comment_ok (b::tl)` unfold and the peek
discharge.  The Seq scan's equivalent check (`Seq.index s 0 = d /
Seq.index s 1 = d`) is a nested `Seq.index` over the OPAQUE `Seq` constructor,
so the same induction does NOT discharge (§11) — even after exposing index 0
and 1 via `lemma_seq_of_list_cons` + `append_assoc` + `append_slices` (a
`lemma_head_two` that DOES verify; the failure is in connecting the two-byte
peek back to the recursive `tail` reassembly across the `++ delim ++` knot).

### When to apply

Any delimiter-terminated content (comment/CDATA/PI, and any `X* - forbidden`
production): implement the scan + well-formedness predicate at the `list byte`
level and carry its roundtrip as a structural-induction lemma with a
`requires content_ok content == true` clause.  **Never** reach for a
Seq-level `codec` combinator (a `take_until`) for this — the opaque `Seq`
abstraction forbids the multi-byte-lookahead roundtrip.  The list-level + fuel
+ §47-path-b machinery is the canonical delivery vehicle; it is NOT a shortcut
— it is the only 0-admit way to consume a multi-byte delimiter over `byte_seq`
in F*.

---

## 51. Wiring Delimiter-Aware Leaf Nodes into a Fragile Recursive Decode — Isolation + the Rejection-Lemma Gap

**Verified lesson**: Landing
the three list-level leaf scans (§50) into the recursive element
`node_enc`/`children_dec` of an element codec exposes TWO distinct
pitfalls, both distinct from the §47 bounded-computation strategy they build
on.

### Pitfall 1 — INLINE `<`-dispatch breaks the nested element roundtrip

Adding the comment/CDATA/PI branches INLINE in [children_dec] (a `let rec`
over fuel) breaks the already-proven nested element roundtrip lemma
[lemma_element_nested_roundtrip], even though the nested vector contains NO
comment/CDATA/PI (so the new branches are dead for that input).  SMT still
encodes every added `else if c = 0x21 …` / `else if c = 0x3F …` branch into
each unfold step of the recursive [children_dec], which inflates the bounded-
computation decode assert past reach (Error 19 "Assertion failed" at the
decode assert).  Increasing `--ifuel` (16 → 32 → 64) makes it WORSE (the
query diverges, memory grows to GBs, "incomplete quantifiers" — §47), it does
NOT close it.

**The fix that works**: extract the special-node decode into a SINGLE helper
[dec_special_node : list byte -> option (xml_node & list byte)] and have
[children_dec] dispatch on it in ONE place:

```fstar
else if c = 0x21uy || c = 0x3Fuy then
  (match dec_special_node (b :: tl) with
   | None -> Some ([], bs)
   | Some (node, rest0) -> … recurse …)
```

This keeps [children_dec]'s body FLAT (three `<`-cases: close / special /
element) and the comment/CDATA/PI matching hidden inside [dec_special_node],
which SMT only unfolds when the `<` byte is actually [0x21] or [0x3F].  The
nested element lemma then verifies at `--fuel 64 --ifuel 32 --z3rlimit 800`
(up from `--fuel 32 --ifuel 16 --z3rlimit 400`).

**Combined with §44/§45 isolation**: the `let rec` `lemma_scan_*_exact`
roundtrip lemmas must ALSO stay OUT of the production leaf module — they live
in a TEST module, because opening a module that exports `let rec` lemmas into
the element codec module pollutes its SMT context (§44) and breaks the same
concrete roundtrip lemmas.  This was verified empirically: `open`-ing the leaf
module (with its lemmas, zero usage) ALONE hangs the element module's
verification.

### Pitfall 2 — the decoder's REJECTION property is incidental, not proven

The `*_ok` well-formedness predicate ([comment_ok]/[cdata_ok]/[pi_ok]) is the
SPEC of well-formedness and is the `requires` clause of the roundtrip lemma —
it names the ACCEPT side.  The DECODER ([dec_special_node]) does NOT invoke
`*_ok`; it rejects malformed content INCIDENTALLY: [scan_*] stops early at
the first forbidden-prefix (`--`, `]]>`, `?>`) and then the close-token
exact-match (e.g. `0x2D :: 0x2D :: 0x3E :: after`) FAILS, returning [None].
Traced for all three leaves, this DOES reject every malformed input (interior
`--`/`]]>`/`?>` and trailing `-`), so the decoder is correct — but there is
**no formal soundness/rejection lemma** stating `dec_special_node <malformed>
== None`.  The roundtrip lemma proves only the accept side.

**CLOSED**: the rejection lemmas are landed and verified —
`lemma_dec_comment_rejects_double_dash` / `_cdata_rejects_truncated_close` /
`_pi_rejects_truncated` in the test module, each `dec_special_node <malformed>
== None` proven by a concrete vector (a `()` body suffices — the node-level
decoder is non-recursive, so the malformed vector normalizes directly).  This
turns the incidental rejection into a stated, verified property, matching the
"rejection lemma" column of a lemma-coverage table.

### When to apply

Any time a delimiter-aware leaf scan (§50) is wired into a fuel-indexed
recursive decode whose roundtrip is proven by §47-path-b bounded computation:
(1) isolate the special-node dispatch in ONE non-recursive helper, never
inline multi-branch dispatch into the `let rec` decoder; (2) keep the `let rec`
roundtrip lemmas in a TEST module, never in a production module that the
recursive proof module opens; (3) budget a `--fuel`/`--ifuel` increase for the
concrete roundtrip lemmas after wiring; (4) pair every accept-side roundtrip
lemma with a concrete rejection/soundness lemma for the malformed inputs.

## 52. New Base-16 Codec — `custom` Not a Raw Record, Offset-Recursion Bound Lemmas

**Verified lesson**: Building a
new bounded-greedy digit codec (the hex analogue of `digits_to_int`) exposes
three pitfalls, all distinct from the decimal case (which reuses the
already-proven `digits_to_int`).

### Pitfall 1 — a raw record codec breaks `map_`/`between` composition (§18)

Defining `hex_digits_to_int` as a plain `{ enc; dec; wfcv; …; roundtrip }`
record (mirroring `digits_to_int` verbatim) makes its `.wfcv`/`.rest_cond`/
`.roundtrip` fields OPAQUE lambdas to the `map_`/`between`/`alt` combinators.
When `char_ref_hex = map_ … (between (text "&#x") (byte_val 0x3B) hex_digits_to_int)`
is later given a concrete roundtrip lemma, `map_.roundtrip`'s internal
`assert (c1.wfcv …)` / `assert (c1.rest_cond …)` cannot discharge — the
sub-codec fields are opaque (§18 Consequence 1), and the lemma fails with
Error 19 pointing INTO the combinator library's types module (the
combinator's internal assert), NOT at the new code.

**Fix**: build the new codec via **`custom`** (fstar-proofs §23, the
`text_chars` pattern), whose `.roundtrip` field calls YOUR explicit
`roundtrip_custom` lemma rather than re-asserting sub-combinator fields:

```fstar
let hex_digits_to_int (max_len: pos) (f: int -> bool) : codec int =
  custom
    (hex_decode max_len)                            (* dec *)
    (fun v -> seq_of_list (hex_digits_encode (nat_of_int v)))  (* enc *)
    (hex_digits_wfcv max_len f)                      (* wfcv *)
    (fun _ -> True)                                  (* wfcv_prop *)
    (hex_digits_rest_cond max_len f)                 (* rest_cond *)
    (fun v r -> lemma_hex_digits_roundtrip max_len f v r)
    (lemma_hex_dec_err_bound max_len)
    (lemma_hex_dec_consumed_bound max_len)
```

### Pitfall 2 — bound lemmas must recurse on the OFFSET, not slice the input

Naive `dec_consumed_bound`/`dec_err_bound` that recurse by slicing
`Seq.slice s 1 (Seq.length s)` and `decreases %[max_len; Seq.length s]` fail
under the full build's tight rlimit with "Assertion failed" at the recursive
call — SMT cannot chain `Seq.length (slice s 1 …) == Seq.length s - 1` through
the opaque `Seq` (§11).

**Fix**: mirror the standard `digits_decode_go_len_bound` lemma shape exactly —
recurse on `k` ONLY, carrying an explicit offset `i` (never slicing `s`):

```fstar
#push-options "--z3rlimit 200 --split_queries always"
let rec lemma_hex_decode_go_len_bound (s: byte_seq) (k: nat) (a: int) (i: nat) : Lemma
  (requires i <= Seq.length s)
  (ensures (match hex_decode_go s k a i with
            | Inr (_, n) -> n <= Seq.length s
            | Inl err -> err.err_pos <= Seq.length s))
  (decreases k)
  = if k = 0 then ()
    else if i >= Seq.length s then ()
    else begin
      let b = Seq.index s i in
      if is_hex_digit b then begin
        assert (i + 1 <= Seq.length s);
        lemma_hex_decode_go_len_bound s (k-1) (a * 16 + hex_digit_value b) (i+1)
      end
      else ()
    end
#pop-options
```

`dec_consumed_bound` = `fun s -> lemma_hex_decode_go_len_bound s max_len 0 0`.
The `assert (i + 1 <= Seq.length s)` is the single index-bound fact SMT needs.

### Pitfall 3 — LSP-green new codecs are NOT full-build-green; the concrete roundtrip lemma must chain, not `()`

A new codec's concrete roundtrip lemma (`char_ref_hex.dec (char_ref_hex.enc 'A')
== Inr ('A', …)`) LSP-verifies with a `()` body, but FAILS under the real
build `fstar.exe --z3rlimit 80` with "post-condition not proved".  The `()` body
asks SMT to normalize the whole `map_`/`between`/`hex_decode_go` chain, which
does not reduce the `hex_decode_go` recursion.

**Fix**: give the lemma an EXPLICIT body that chains the transparent
`.dec`/`.enc` fields (§15) through the list-level roundtrip facts — NEVER call
the opaque `.roundtrip` field, and NEVER `assert_norm` the `.enc` byte literal
(also opaque):

```fstar
let lemma_char_ref_hex_roundtrip () : Lemma
  (ensures char_ref_hex.dec (char_ref_hex.enc 'A') == Inr ('A', Seq.length (char_ref_hex.enc 'A')))
  = let code = FStar.Char.int_of_char 'A' in
    assert (code == 0x41);
    lemma_acc_hex_encode 0x41;
    lemma_all_hex_digits_encode 0x41;
    lemma_hex_decode_encode_roundtrip max 0x41 (seq_of_list [0x3Buy]);
    lemma_mk_char_of_char 'A';
    assert_norm (hex_digits_encode 0x41 == [0x34uy; 0x31uy]);
    assert (hex_decode max (Seq.append (seq_of_list [0x34uy;0x31uy]) (seq_of_list [0x3Buy])) == Inr (0x41, 2));
    ()
```

For REJECTION (`char_ref … <surrogate> == Inl`), the `char_ref.dec` + `()` body
does NOT discharge even at `--z3rlimit 2000 --fuel 32 --ifuel 32`.  State the
rejection at the gate instead: `lemma_char_ref_reject_surrogate () : Lemma
(is_valid_cp 55296 == false /\ mk_char 55296 == None)` with an `assert_norm
(is_valid_cp 55296 == false)` body — the `is_valid_cp`/`mk_char` code-point gate
IS the soundness property (§46), and it normalizes directly.

### When to apply

Any new bounded-greedy digit/run codec added outside the codec library's types
module (hex, base64, UUID, etc.): (1) build it with `custom`, never a raw
record; (2) prove its bounds with the offset-recursion
`lemma_*_decode_go_len_bound` shape; (3) prove concrete roundtrips by chaining
the list-level roundtrip lemmas through `.dec`/`.enc`, not `()` and not the
opaque `.roundtrip`; (4) prove rejections at the predicate/mk_char gate, not
the full `.dec` chain; (5) re-verify under the full build (LSP is looser).

---

## 53. Multi-Byte Prefix Choice Is a Combinator Composition, Not a Hand-Written Scanner

**Lesson**: A decoder that must disambiguate on a byte AFTER a shared
multi-byte prefix (e.g. two alternatives that share the leading bytes and only
diverge on a later byte) MUST be built from the combinator layer, not a
hand-written `seq -> decode_result` scanner.  Two recurring mistakes follow
from ignoring this.

### Mistake 1 — hand-writing a `seq` scanner with `index`/`slice` peek

A hand-rolled decoder that reads `index s 0`, `index s 1`, then `slice s 2 …`
to decide a branch does NOT discharge: the `slice`-of-`append` bridging
(`slice (prefix ++ rest) k … == rest` for a SYMBOLIC `rest`) is opaque across
module boundaries (see §11 and §50).  Raising the SMT rlimit does not help; the
equality is not a resource problem, it is invisible to the solver.  Rewriting
with more `assert` scaffolding also does not help — the `slice`/`append` knot
is the blocker, not the surrounding proof.

### Mistake 2 — duplicating a literal set to satisfy one-byte dispatch

If the only way to make a one-byte choice primitive dispatch correctly seems to
be "make a second copy of the literal set with the common prefix stripped", that
is a sign the prefix should have been FACTORED, not copied.  Two copies of the
same constant literals drift independently and each needs its own proof.

### The fix — factor the shared prefix, then compose

Strip the common prefix with a `then_drop`/`between`-style combinator so the
byte that actually disambiguates is the FIRST byte of the remaining inner
codec, then a one-byte choice primitive dispatches on it directly:

```
branch_a : parse/pre-print of the inner left alternative   (* first byte already distinct *)
branch_b : parse/pre-print of the inner right alternative
whole    = collapse-over-either (canonical backward map)
             (prefix-then (choice branch_a branch_b (predicate on the FIRST byte)))
```

Concretely, for a set of terminated literals that share a one-byte prefix, keep
ONE definition of the post-prefix body and derive the full form by prepending
the prefix combinator — do not keep a "with prefix" copy and a "without prefix"
copy side by side.

### Checklist (before writing any multi-byte-prefix-dispatched decoder)

1. Write the combinator composition first over the proven primitives.  Do NOT
   hand-write `dec`/`enc` over `seq`/`byte_seq` for a shared-prefix choice.
2. If two branches share a literal prefix, FACTOR the prefix with a `then_drop`/
   `between`-style combinator; do not duplicate the literal set.
3. Prove the concrete roundtrip by chaining the LEAF roundtrip lemmas of the
   inner digit/run/terminated-literal codec, not a bare `()` body — a one-byte
   choice over an inner combinator adds enough SMT work that `()` does not
   discharge under a tight rlimit (§52 Pitfall 3).
4. Re-verify under the real build (full-package verification), not just LSP —
   LSP is looser (§52).

---

## 54. `custom` Codec Fields Are Opaque Cross-Module — Mark Guards `unfold`, Test at the Transparent-Helper Level

**Lesson**: Adding a new
bounded-greedy `custom` codec in its own §45-isolated module and then TESTING
it from a sibling test module exposes two cross-module-opacity traps that
do NOT appear when the codec is only used in-module.

### Trap 1 — `.roundtrip` / `.dec` / `.wfcv` field calls do NOT discharge cross-module

Calling `(custom_codec ...).roundtrip v r` (or `.dec s`, `.wfcv v`) from a
sibling module fails with Error 19 because the `custom` combinator's
`.roundtrip` lambda (defined in the codec library types module) internally does
`assert (wfcv_custom v); assert (wfcv_prop_custom v); assert (rest_cond_custom v r)`.
Those asserts must unfold YOUR guard functions (`wfcv_custom` = a plain `let`),
and a plain (non-`unfold`) top-level `let` is OPAQUE cross-module (§18) — SMT
cannot reduce `wfcv_custom ""` to `true` from a sibling module.

**Fix**: mark the guard lambdas `unfold` exactly like the encoder:
```fstar
unfold let text_chars0_enc (pred) (s) = seq_of_list (text_string_to_bytes s)
unfold let text_chars0_wfcv (max) (pred) (s) = ...   (* was a plain let — OPAQUE *)
unfold let text_chars0_wfcv_prop (max) (pred) (s) = True
unfold let text_chars0_rest_cond (max) (pred) (s) (r) = ...
```
Without `unfold`, the `.roundtrip` field's internal asserts are unprovable at
the cross-module call site even though the codec's own roundtrip LEMMA
(`lemma_text_chars0_roundtrip`, which calls the guards in-module) verifies fine.

### Trap 2 — test at the TRANSPARENT-HELPER level, not the record fields

Even with `unfold` guards, TESTING the decode result via a bare
`(codec).dec s == Inr (...)´ is fragile: the decoder is a `let rec` scan that
is opaque cross-module (§44/§2).  The established pattern is to test at the
TOP-LEVEL transparent helpers — `text_chars0_dec`, `text_chars0_enc`,
`byte_matchable`, `ascii_ok` — and expose the scan's BASE CASES via explicit
`()`-body unfold lemmas:

```fstar
let lemma_scan0_empty (max) (pred) : Lemma (scan_text_chars0 max pred Seq.empty == []) = ()
let lemma_scan0_nonmatch (max) (pred) (b) : Lemma
  (requires not (byte_matchable pred b))
  (ensures scan_text_chars0 max pred (Seq.create 1 b) == []) = ()
```

The full roundtrip (empty + non-empty) is proven IN the source module by the
`custom` codec's `lemma_*_roundtrip`; the test module should RE-STATE that
source lemma as a concrete vector (a `let ... = lemma_*_empty_roundtrip ...`
binding), NOT re-derive `.dec`/`.roundtrip` cross-module.

### Trap 3 — empty-value encode/decode needs the concrete vector IN the source

`Lemma (ensures text_chars0_enc pred "" == Seq.empty)` and
`Lemma (ensures text_chars0_wfcv max pred "" == true)` do NOT discharge
cross-module: they reduce to `FStar.String.list_of_string "" == []` and
`seq_of_list []` length, which hit the opaque `String`/`Seq` primitives (§11).
Put the concrete empty-roundtrip vector IN the source module (where the scan
and string bridge are transparent):
```fstar
let lemma_text_chars0_empty_roundtrip (max) (pred) : Lemma
  (requires text_chars0_wfcv max pred "" /\ text_chars0_rest_cond max pred "" Seq.empty)
  (ensures text_chars0_dec max pred (text_chars0_enc pred "" ++ Seq.empty) == Inr ("", 0))
  = lemma_text_chars0_roundtrip max pred "" Seq.empty
```
and have the test module `let _x = lemma_text_chars0_empty_roundtrip` (an anchor),
matching the established pattern of re-stating SOURCE lemmas.

### Also: `let ... in` is INVALID in a `Lemma (ensures ...)` clause

A `let attr : xml_attribute = ... in` inside `ensures` is a term-level
construct, not valid in a type/prop position — F* parses it as a syntax error
(Error 168).  Inline the record expression directly (fstar-proofs §30).

### Checklist (new `custom` codec + a sibling test module)

1. Mark the `enc`/`wfcv`/`wfcv_prop`/`rest_cond` guards `unfold`.
2. Prove the full roundtrip `lemma_*_roundtrip` IN the source module.
3. Add a concrete closed vector (`lemma_*_empty_roundtrip`) IN the source module.
4. The test module re-states source lemmas as anchors; it tests only the
   TRANSPARENT helpers + scan base-case unfold lemmas — never `.dec`/`.roundtrip`.
5. No `let ... in` inside `ensures`; inline the value.
6. Re-verify under the full build (`fstar.exe --z3rlimit 80`), not just LSP.

---

## 55. Wiring a (S Attribute)* List into a Fuel-Indexed Recursive Decode

**Verified lesson**: Adding an attribute list
(`[S] [Attribute]` runs, canonical single-space separator) to a recursive
element decoder that is ALREADY proven by §47-path-b bounded computation exposes
TWO traps that LSP-verify but FAIL under the real build `fstar.exe --z3rlimit 80`.

### Trap 1 — the attribute-list fuel must be SEPARATE from the element-depth fuel

If the attribute decoder reuses the SAME `fuel` that indexes element nesting
(`attrs_dec (fuel - 1)`), then a depth-1 element bearing an attribute underflows:
`element_dec 1` → `attrs_dec 0` → the `fuel = 0` base case returns `([], bs)`
WITHOUT consuming the attribute, so the subsequent `/`-vs-`>` dispatch sees the
leading space byte and returns `None`.  The concrete roundtrip lemma
(`<a k="v"/ >`) then fails its decode assert under the full build (LSP does not
catch it — the `assert` is exactly where LSP is looser).

**Fix**: give the attribute list its OWN bound (`let attr_bound : nat = 1024`),
independent of the element depth; `element_dec_body fuel` calls
`attrs_dec attr_bound rest1`, not `attrs_dec (fuel - 1) rest1`.  The two fuels
measure different dimensions (attribute count vs. nesting depth).

### Trap 2 — gate `attrs_dec` behind an `is_ws_byte` head check, or the recursive
unfold breaks the EXISTING no-attribute roundtrip lemmas

Calling `attrs_dec attr_bound` UNCONDITIONALLY (before the `/`-vs-`>` dispatch)
adds SMT weight to EVERY unfold of the recursive `element_dec_body`, enough to
push the previously-green `lemma_element_nested_roundtrip` past the tight rlimit
(§51 Pitfall 1: a dead-for-this-input branch still gets SMT-encoded at each
unfold).  The failure surfaces as an `Assertion failed` on an UNRELATED
`lemma_text_string_to_bytes_roundtrip "hi "` call inside the nested lemma — the
symptom is displaced from the cause.

**Fix**: check `is_ws_byte b` on the byte AFTER the name; only when it is
whitespace do you call `attrs_dec` (and dispatch on its result); otherwise fall
through to the PRE-attribute dispatch path with `attrs = []`, byte-for-byte
identical to the original decoder.  This keeps the no-attribute signal path SMT-
weight-identical, so the existing no-attribute concrete vectors (empty/text/
nested) discharge unchanged.

### Checklist (attribute list + fuel-indexed recursive decode)

1. Attribute count fuel `attr_bound` is a SEPARATE constant from the nesting
   fuel; never `fuel - 1`.
2. Gate `attrs_dec` behind an `is_ws_byte` head check; keep a no-attribute
   fall-through path identical to the pre-change decoder.
3. The canonical separator is a SINGLE space (encode via `ws_unit`'s backward
   map `Some " "`); the decoder still accepts one-or-more whitspace (tab/CR/LF)
   via the shared `ws` codec.
4. Re-verify under the full build `fstar.exe --z3rlimit 80`, not just LSP — both
traps are full-build-only and LSP-green code fails the real build.

## 56. Multi-Byte Node-Prefix Dispatch at the Combinator Layer — Factor the Shared Prefix, Not a New Combinator

**Verified lesson**: A node codec that must
route among element, comment (`<!--`), CDATA (`<![CDATA[`), and PI (`<?`),
all of which share the leading `<`, CANNOT use a bare `alt` chain — `alt`
dispatches on ONE first byte, and the shared `<` collapses all four branches
to the same discriminator.  It also does NOT need a new codec primitive: the
existing prefix-factoring recipe (§52/§53) composes it.

### The recipe

1. Factor the shared `<` ONCE (`then_drop (byte_val 0x3C) …`), then `alt`
   chains on the discriminating byte AFTER `<`:
   - `!` (`0x21`) → comment | CDATA (a second `alt` on `-` (`0x2D`) vs `[` to
     split the `<!` family),
   - `?` (`0x3F`) → PI,
   - name-start → element.
   Each sub-branch's encoder MUST emit [[its]] first byte matching its `alt`
   predicate (`alt_wfcv` checks `Seq.index (c.enc v) 0`), so the leaf codecs
   are built "after `<`" (e.g. `-- content -->`, `[CDATA[ … ]]>`).
2. Split the element codec into a **TAIL** ([from the name]) and the
   `<`-prefixed wrapper — the combinator mirror of the list-level
   [element_dec_body]/[element_dec] split (§47 Option 2).  Otherwise the node
   dispatch, having consumed `<`, has no "element body from name" codec to fall
   through to, and reusing the full (`<`-inclusive) element codec re-introduces
   the double `<`-match.
3. The recursion token is the TAIL, fuel-indexed: `element_tail_codec fuel
   = element_tail (element_tail_codec (fuel-1))`, and
   `element_codec fuel = then_drop < (element_tail_codec fuel)`.  Do NOT
   pass the full (`<`-inclusive) element as the `node_body` parameter — that
   re-creates the cycle the higher-order `self`/`tail` split was meant to break.

### Two full-build-only traps (LSP looser, both Errors)

- **Error 12 (PI target type):** the PI target is a *plain string* in the AST
  (`PI : target:string -> data:string`), so compose `product name_codec …`,
  NOT `product name_record_codec …`.  `name_record_codec : codec name_record`
  (the `{prefix; local}` record); `name_codec : codec string`.  LSP accepts the
  record until the `map_` projection back to `string & string` mismatches.
- **Error 54 (`alt` predicate literal):** `alt`'s predicate is
  `byte -> bool`, and `U8.v b` returns `nat`; write the discriminator as a bare
  nat literal (`fun b -> U8.v b = 0x2D`), NOT `0x2Duy`.  `0xNNuy` is `U8.t`,
  and `nat = U8.t` is a type error.  This is the same nat-literal rule as the
  existing `fun b -> U8.v b <> 0x3C`.

### Checklist (combinator multi-byte-prefix dispatch)

1. Factor the longest common prefix once; the discriminator of EACH `alt` is the
   first byte its sub-encoder actually emits.
2. `alt` predicates use bare nat literals against `U8.v b`.
3. The element branch uses a tail (from-name) codec; the fuel recursion passes
   the tail, not the full element.
4. Verify under the full build `fstar.exe --z3rlimit 80`, not just LSP — both Errors above
   are full-build-only.

## 57. `sum` Is TAGGED (`0x00`/`0x01`); Untagged Single-Byte Choice Requires `alt`, Never `sum`

**Verified lesson**: When building
a character-level codec that must choose between two alternatives on the FIRST
BYTE of content (no room for a tag byte), `sum` is the WRONG combinator and
silently corrupts the wire format.

### The bug

`attr_text_char` (an attribute-value char = literal OR `&`-family) was written:

```fstar
let attr_text_char : codec char =
  map_ ... (sum (bytes [0x26uy;0x71uy;...]) text_char)
```

`sum` is the TAGGED alternation (Combinator 16): its encoder prepends a
`0x00` (Inl) or `0x01` (Inr) discriminator byte, and its decoder reads that
tag first (else `ExpectedSumTag`).  So the encoder emitted a bogus `0x00`
byte before the `&quot;` literal, and the decoder could never parse a real
value whose first byte was neither `0x00` nor `0x01`.

The bug is **self-consistent** — `sum`'s roundtrip field verifies (`dec`
reads the tag `enc` writes) — so it slips through a full build when the codec
is never exercised against a non-empty concrete vector.  Only the empty-value
roundtrip (`greedy_dec_list ... Seq.empty == Inr ([], 0)`, which never calls
`sum_dec`) was stated, so the corruption went unnoticed.

### The fix

Untagged single-byte-prefix choice is `alt` (Combinator 20), which emits only
branch bytes and dispatches on the caller-supplied first-byte predicate:

```fstar
let attr_text_char : codec char =
  map_
    (fun (e: either char char) -> ...)
    (fun c -> if is_attr_literal ... then Some (Inl c) else Some (Inr c))
    (alt attr_literal_char amp_char (fun b -> U8.v b <> 0x26))
```

Reuse the shared `&`-family (`amp_char`) rather than a parallel tagged branch —
its `entity_body` already emits the `&quot;`/`&amp;` literal for the reserved
characters (the §53 prefix-factoring recipe).

### The audit check

Any `codec` whose alternatives dispatch on a CONTENT byte (not one the codec
itself emits) MUST use `alt` (or `one_of` for a non-prefix-disjoint literal
set), never `sum`.  `sum` is only correct when the codec OWNS a tag byte that
is part of its own wire format.  Grep for `sum (` inside character-level
codec builders; if the encoder does not intend a `0x00`/`0x01`
leader, it is a wire-format bug.

### The deeper architectural correction (same review — see §58)

Inline character/entity resolution is a COMBINATOR-layer property (`greedy`
over a per-char codec + `map_` to the value type), NOT a hand-written list-level
scanner.  A parallel list-level "proof mirror" of the combinator surface is a
rule violation and must be DELETED; the combinator's own `.roundtrip` already
proves the roundtrip generically.  See §58 for the full audit and the §18
opacity of a composed codec's `.roundtrip` requires.

## 58. Combinator-Only Parsers — No Hand-Written Parsers, Not Even as §47 "Proof Mirrors"

**Audit finding**: The parsing rule is categorical: ALL parsing and printing
should use the record `codec a` combinators — no standalone `list byte ->
option (t & list byte)` scanners, no `let rec` decoders that mirror a
combinator, period.  A module that hand-rolls a full parser/printer as a
parallel "proof mirror" of the combinator surface is STILL a violation, even
when (a) it is not `include`d in the facade, (b) it is not extracted, and (c)
its only purpose is to state §47 "bounded-computation" roundtrip lemmas.

### The two legitimate uses of a `let rec` scan (NOT violations)

1. **The `.dec`/`.enc` field of a `custom` codec.**  A `custom` codec's decoder
   is a `let rec` scan you pass to `custom` as its `dec` argument; `custom`
   wraps it in the `codec a` record.  `digits_to_int_decode_go`, `one_of_dec`,
   `bytes_decode` in the codec library are the combinator library's own
   internals of this kind.  These are the codec's decoder — not a bypass of the
   codec layer.

2. **A `custom`'s bound lemmas** (`lemma_*_dec_err_bound`/
   `lemma_*_dec_consumed_bound`/`lemma_*_roundtrip`) — they prove the decoder,
   they do not replace a combinator.

### The violation (the shared anti-pattern)

A companion module holds standalone `list byte -> option (t & list byte)`-shaped
functions (`dec_t`, `children_dec`, `attrs_dec`, `node_enc`, `body_enc`,
`scan_name`, `scan_text`, `scan_value`, `scan_ws`, `scan_delim_*`) that are NOT
wrapped in any `codec a`, but MIRROR a combinator surface built from
`greedy`/`text_char`/`alt`/`then_drop`/`one_of`.  This exists only because a §47
"list-level bounded computation" route was used to prove a recursive roundtrip
(undecidable as a naive general lemma) instead of relying on the combinator's
own roundtrip.  The mirrored scanners are the violation; they must be DELETED.

### The correction

Do NOT re-state the §47 concrete vectors by hand-chaining `codec.dec
(codec.enc v)` through `.enc`/`.dec`.  That is §18-blocked (see the RESOLUTION
below); the combinator already proves the roundtrip generically.  The
hand-rolled mirror modules are DELETED; their well-formedness predicates and
concrete/rejection vectors move into the combinator layer or a test module;
delimiter-aware content stays a `codec` (its scan is the `custom` decoder's
internals, use #1 above).

### RESOLUTION — a composed codec's [.roundtrip] is §18-opaque, even in-source

The "correction" above must not be read as "re-state vectors by calling
[c.roundtrip v r] or chaining [.enc]/.dec".  That is WRONG, and the reason is
generic to every combinator-composed codec, not specific to any one package:

- A [map_]/[product]/[alt]/[then_drop]/[between] codec's [.wfcv]/[.wfcv_prop]/
  [.rest_cond] are **§18-opaque [noeq type] record lambdas** (their fields are
  [fun v -> …] expressions, NOT the named functions a [custom] codec stores).
- Therefore [c.roundtrip v r] needs [wfcv v /\ wfcv_prop v /\ rest_cond v r],
  and that [requires] does NOT discharge — in any module, including the one
  that DEFINES the codec.  SMT reports Error 19 at the [codec] type's
  [roundtrip] field, not in your lemma body.
- [unfold]-marking the LEAF guards (the [custom] codec's [wfcv]/[rest_cond]
  arguments, §54 Trap 1) is NECESSARY but NOT SUFFICIENT: it exposes the
  [custom] layer below; it does nothing for the [map_]/[product] lambdas above.
- [c.enc v] / [c.dec s] do NOT [assert_norm] to a literal for a recursive codec,
  even inline, because they bottom out in [let rec] scans inside [custom]
  (the §44 cross-module [let rec] opacity).

**The correct frame (and the three opacity axes, do not conflate them):**

- §15 — [.enc]/.dec fields ARE transparent (they reduce to the stored function).
- §18 — [.wfcv]/.wfcv_prop/.rest_cond/.roundtrip are opaque for COMPOSED codecs
  (they are [map_]/[product] lambdas; only [custom] stores named functions).
- §44 — [let rec] scan/encode bodies are opaque across module boundaries.

**Consequence:** the combinator library ALREADY proves the roundtrip
GENERICALLY — [greedy]'s [roundtrip] is a list induction, and [map_]/[product]/
[alt]/[then_drop]/[between] each COMPOSE sub-roundtrips.  So for a recursive
combinator-built codec there is NO per-value [dec (enc v)] lemma to re-derive
(or any way to).  Concrete test vectors are regression ANCHORS (values the test
module re-states so Integration enforces their presence), NOT re-proven facts.
Do NOT re-derive [dec (enc v)] per-vector — that is re-proving what the
combinator already proves, and it is §18-blocked anyway.

## 59. Variable-Width UTF-8 Scanning at the Seq Level — Extending the §11/§50 Convention Past Single-Byte

**Verified lesson**: The Unicode Name
work needs a UTF-8-aware [codec string] (encode via [char_to_utf8], decode via
[utf8_decode_one]/[mk_char]).  Two facts determine the whole design, both
confirmed by 0-admit probe modules:

### Fact 1 — the byte-fuel misalignment is the silent killer

A multi-char UTF-8 decode indexed by BYTE count does NOT verify.  [char_to_utf8 c]
is 1–4 bytes, so for the head char the fuel step is variable:
[L.length (char_to_utf8 c @ rest) - 1 <> L.length rest] when [c] is multi-byte.
The induction cannot align the byte-fuel recurrence with the char-cons induction
(Error 19 at the roundtrip post-condition).  **Fix: index the scan fuel by CHAR
count, not bytes.**  Return [(chars, remaining-bytes)] so the encoder's
[concatMap char_to_utf8 cs] reconstructs byte-wise:

```fstar
let rec utf8_scan_chars (max: nat) (bs: list byte)
  : Tot (list char & list byte) (decreases max) =
  if max = 0 then ([], bs)
  else match utf8_decode_one bs with
    | None -> ([], bs)
    | Some (c, rest) -> let (cs, rem) = utf8_scan_chars (max - 1) rest in (c :: cs, rem)

let rec lemma_utf8_chars_roundtrip (cs: list char)
  : Lemma (utf8_scan_chars (L.length cs) (L.concatMap char_to_utf8 cs) == (cs, []))
          (decreases cs) = ...
```
The list-level [lemma_utf8_chars_roundtrip] discharges with one IH call plus one
head-char prefix fact — the char fuel aligns with the char induction.

### Fact 2 — the head-char prefix bridge discharges, but ONLY cross-list (not cross-Seq)

The head-char fact is [utf8_decode_one (char_to_utf8 c @ rest) == Some (c, rest)].
It VERIFIES cross-module at 0-admit via the same per-byte-case discipline as
[lemma_utf8_roundtrip] (§46): [char_of_u32_of_char c] + [lemma_div_mod code 64]
(and [code/64], [code/4096] for the 3/4-byte cases).  The [@ rest] does NOT block
it — [char_to_utf8 c @ rest] reduces to a cons chain over a finite prefix, and
[utf8_decode_one] pattern-matches the leading bytes, returning [rest] structurally.

BUT the [byte_seq]-level codec CANNOT use [seq_to_list]/[seq_of_list] to reuse
this list proof: [seq_to_list (seq_of_list l ++ r) == l ++ seq_to_list r] was
ORIGINALLY recorded as §11-unprovable, but it is NOT — the codec types module's
`lemma_seq_to_list_of_list_append` proves it 0-admit (see §11 REVISED and §60;
the hand-written `lemma_seq_to_list_append_l` failed only because it did not chain
the transparent internal stdlib bridges).  The codec's [.dec] may now be either
Seq-native OR [seq_to_list]-at-the-boundary.

### The working Seq-native recipe (the §50 delimiter-blocker does NOT apply)

UTF-8 is **prefix-determined**, not delimiter-terminated: the leading byte fixes
the char width [n ∈ {1,2,3,4}].  The §50 blocker is about a SYMBOLIC multi-byte
DELIMITER lookahead; here the leading byte's width is a FINITE per-char prefix, so
[Seq.index (seq_of_list (char_to_utf8 c) ++ rest) k] reduces via [Seq.lemma_index_app1
(seq_of_list (char_to_utf8 c)) rest k] for each [k < L.length (char_to_utf8 c)]:

```fstar
let utf8_char_len (b: byte) : nat = ... (* 1/2/3/4/0 from the leading byte *)
let utf8_seq_decode_one (s: seq byte) : option (char & nat) =
  (* Seq.index s 0 .. n-1; mk_char gates char_of_int at the §46 bound *)
let rec utf8_seq_scan (max: nat) (s: seq byte) (i: nat)
  : Tot (option (list char & nat)) (decreases max) =
  if max = 0 then Some ([], i)
  else if i >= Seq.length s then Some ([], i)
  else match utf8_seq_decode_one (Seq.slice s i (Seq.length s)) with
    | None -> Some ([], i)
    | Some (c, n) -> match utf8_seq_scan (max-1) s (i+n) with ...
```

This extends the [text_chars] convention (fstar-proofs §11/§50, byte-at-a-time
via [Seq.tail]) to variable width: offset-recursion (§52 [hex_decode_go] shape)
+ [Seq.lemma_index_app1] for the continuation bytes, NOT [Seq.tail], NOT
[seq_to_list].  Still Seq-native, still 0-admit, still the [append_assoc]/
[append_slices]/[lemma_seq_of_list_cons] bridge family for the suffix.

### Checklist (first variable-width scan of a package)
1. Fuel = CHAR count (or the decode's consumption unit), never BYTES, when the
   unit is variable-width.
2. Keep the decode Seq-native ([Seq.index]/[Seq.slice] + offset recursion).
   NEVER [seq_to_list (seq_of_list l ++ r)].
3. Bridge continuation-byte lookahead with [Seq.lemma_index_app1 prefix rest k]
   per continuation byte; the prefix [char_to_utf8 c] is a finite [length n]
   prefix so this is the §11-safe form (not the §50 symbolic-delimiter form).
4. Reuse [char_to_utf8]/[utf8_decode_one]/[mk_char]/[lemma_utf8_roundtrip] from
   a UTF-8 codec module; do NOT hand-re-derive the decode (a self-contained
   [char_of_int] without the [mk_char] gate hits the [0xd7ff]/[0xe000] bound, §46).
5. Verify under the full build [fstar.exe --z3rlimit 80], not just LSP — the
3/4-byte branches are where LSP is looser (§47).

> ⚠ **UPDATE — this Sketch was superseded when actually LANDED.**
> The delivered UTF-8 string codec uses the §60 [Seq.seq_to_list]-at-boundary
> form, NOT the offset-recursion + [Seq.lemma_index_app1] Sketch above,
> and lands 0-admit via a SINGLE induction lemma [lemma_utf8_scan_terminate]
> that collapses both [rest_cond] disjuncts.  See §61 for the three full-build
> traps (decreases-max nat-fuel vs begin/end/int, byte-count nat guard).

---

## 60. Delimiter-Aware Content IS a `codec` — `Seq.seq_to_list` at the Boundary Defeats §50

**Verified lesson**: fstar-proofs §50
concluded that delimiter-aware content (comment `-->`, CDATA `]]>`, PI `?>`)
CANNOT be a Seq-level `codec` because the multi-byte lookahead does not reduce
through the opaque `Seq` constructor.  That conclusion is **WRONG for the
`Seq.seq_to_list`-at-the-boundary formulation** — and the fix is simpler than
§50 believed: decode `Seq.seq_to_list` ONCE at the codec boundary, scan at the
LIST level (where the lookahead reduces cleanly), and bridge back with the
in-module `lemma_seq_list_bij_rev` (`seq_to_list (seq_of_list l) == l`), which
is re-exported by the codec library and therefore callable cross-module.

### The three formulations and which one works

1. **`Seq.slice` + lookahead** (§50's first evidence) — FAILS: `slice` of the
   encoder's nested `Seq.append (seq_of_list open) (…)` is opaque.
2. **absolute-offset lookahead (`Seq.index input pos`) without slice** — FAILS:
   `Seq.index (seq_of_list open ++ seq_of_list content ++ seq_of_list close) k`
   does not reduce through the nested `Seq.append` of the ENCODER output.
3. **`Seq.seq_to_list s` at the boundary, then list-level scan** — WORKS
   (0-admit): the decoder does `let bs = Seq.seq_to_list s in scan bs`, the
   roundtrip applies `lemma_seq_list_bij_rev` to bridge `seq_to_list (seq_of_list
   l) == l`, and `assert_norm` on the concrete `scan` closes it.

The key difference: formulation 3 never asks SMT to reduce `Seq.index`/`Seq.slice`
over a STRUCTURED `Seq.append`; it converts the WHOLE input to a list once, at
which point the list-level recursive scan (§50's own proven anchor) operates on a
transparent `list`.  The one bridging fact it needs for the EMPTY suffix
(`seq_to_list (seq_of_list l) == l`) is ALREADY PROVEN in the codec types module
(`lemma_seq_list_bij_rev`); for a GENERAL suffix [s], use
`lemma_seq_to_list_of_list_append l s` (also in the codec types module,
re-exported by the codec library) which proves `seq_to_list (seq_of_list l ++ s) ==
l @ seq_to_list s` — a *callable lemma*, NOT the §11 unprovable Seq fact it was
originally recorded as (§11 REVISED).

### The working recipe (concrete delimiter)

```fstar
(* in a module that opens the codec library — lemma_seq_list_bij_rev is in scope *)
let rec comment_ok (bs: list byte) : Tot bool (decreases bs) =
  match bs with
  | [0x2Duy] -> false | 0x2Duy :: 0x2Duy :: _ -> false
  | _ :: tl -> comment_ok tl | [] -> true

let rec scan_comment (bs: list byte) : Tot (list byte & list byte) (decreases bs) =
  match bs with
  | 0x2Duy :: 0x2Duy :: 0x3Euy :: _ -> ([], bs)
  | b :: tl -> let (c, r) = scan_comment tl in (b :: c, r)
  | [] -> ([], [])

let comment_dec (s: byte_seq) : Tot (decode_result string) =
  let bs = Seq.seq_to_list s in
  let (content, rest) = scan_comment bs in
  (match rest with
   | 0x2Duy :: 0x2Duy :: 0x3Euy :: [] -> Inr (string_of_list content, L.length content)
   | _ -> Inl (mk_decode_error UnexpectedEndOfInput (L.length content)))

let comment_enc (content: list byte) : Tot byte_seq =
  seq_of_list (content @ [0x2Duy;0x2Duy;0x3Euy])

#push-options "--z3rlimit 800 --split_queries always"
let test_single_hyphen () : Lemma
  (ensures comment_dec (comment_enc [0x61uy;0x2Duy;0x62uy]) == Inr ([0x61uy;0x2Duy;0x62uy], 3))
  = lemma_seq_list_bij_rev [0x61uy;0x2Duy;0x62uy;0x2Duy;0x2Duy;0x3Euy];
    assert_norm (scan_comment [0x61uy;0x2Duy;0x62uy;0x2Duy;0x2Duy;0x3Euy]
                  == ([0x61uy;0x2Duy;0x62uy], [0x2Duy;0x2Duy;0x3Euy]));
    ()
#pop-options
```

This proves `<!--a-b-->` (single interior `-`, legal per RFC [15]) roundtrips
0-admit — the exact case §50 claimed was impossible.

### Combinator-only implication (do not conflate)

The finding does NOT license a list-level "proof mirror" (§58).  The correct
deliverable is a codec combinator (`take_until`): the
delimiter-aware scan is the `custom` codec's `.dec` internals (§58 legitimate-use
#1).  Making the combinator GENERIC over a *parametric* `delim: list byte` hits a
2D-induction opacity wall: the content-validity predicate (`no_delim delim bs` =
"no prefix of `bs` is `delim`") and the scan do NOT unfold in lockstep for a
symbolic `delim` — `lemma_scan_until_exact` needs induction over BOTH `content`
and `delim`, and `is_delim_prefix delim (b::tl@delim@r)` cannot be reduced from
`no_delim delim (b::tl)` without a prefix-length argument.  The **per-delimiter
concrete scans** (fixed `-->`/`]]>`/`?>`, the `one_of` per-instantiation pattern)
all verify.  Ship `take_until` as encoder/decoder/wfcv helpers + per-instantiation
roundtrip lemmas (the `one_of` NOTE pattern), NOT a generic `codec` field,
unless/until the 2D induction is cracked.

### Checklist

1. Decode `Seq.seq_to_list` ONCE; scan at list level; never `Seq.index`/`Seq.slice`
   over the encoder's `Seq.append`.
2. Bridge the GENERAL-[r] case with the EXPORTED
   `lemma_seq_to_list_of_list_append l s` — NOT just `lemma_seq_list_bij_rev`
   (which only bridges the empty suffix).
   `lemma_seq_to_list_of_list_append` proves `seq_to_list (seq_of_list l ++ s) ==
   l @ seq_to_list s` for an ARBITRARY `s: byte_seq` (the §60-correction, see §11
   REVISED).
3. Combine the bridge with the list-level [lemma_scan_*_exact content (seq_to_list r)]
   structural induction, plus [List.Tot.append_assoc] + [lemma_is_prefix_self_append]
   + [Seq.lemma_seq_of_list_length] to connect the decoder's [seq_to_list] →
   [is_prefix_of] → scan → string roundtrip chain.
4. Mark the content decoder [unfold] so its [if]/[let]/[match] structure reduces at
   the roundtrip call site (§44 does NOT block a NON-recursive [let]; only the
   [let rec] scan needs the explicit [lemma_scan_*_exact]).
5. Per-delimiter roundtrip lemmas (concrete delims); a GENERIC parametric-[delim]
   roundtrip still hits the 2D-induction wall — but the per-CONCRETE-delimiter
   roundtrip IS general over the CONTENT [list byte] (not just closed vectors).
6. Verify under the full build `fstar.exe --z3rlimit 80`.

### ⚑ CRACKED (verified, 2026-10-04, the package) — the "2D wall" was a MISSING INVARIANT

The §60 conclusion that a symbolic `delim` hits an uncracked 2D-induction wall
was **WRONG**.  `take_until` IS now a genuine generic `codec (list byte)` with a
0-admit roundtrip.  The obstacle was never induction over BOTH `content` AND
`delim`; it was the WRONG content-validity predicate.  The correct invariant is
**delimiter-overlap-freedom**, not "no delimiter substring":

```fstar
let rec no_overlap_delim (delim: list byte) (content: list byte) : Tot bool (decreases content) =
  match content with
  | [] -> true
  | _ :: tl -> no_overlap_delim delim tl && not (is_prefix_of delim (content @ delim))
```

i.e. NO non-empty suffix `s` of `content` has `is_prefix_of delim (s @ delim) = true`.
This single list-level predicate rules out BOTH (a) a `delim` substring inside
`content` AND (b) a trailing border that combines with the appended delimiter to
form a premature match (the self-overlap case, e.g. `delim = [A;B;A]` with
`content` ending in `[A;B]`).  It is EXACTLY the condition
`scan_until_split delim (content @ delim @ r) == (content, delim @ r)` needs.

Put `no_overlap_delim` INTO `wfcv` (so the roundtrip's `requires` carries it),
and discharge the generic exactness by induction on `content` chaining:

- `lemma_is_prefix_of_app_ignores_tail p l m` — `is_prefix_of p (l @ m) ==
  is_prefix_of p l` when `|l| >= |p|` (the trailing `rest` cannot turn a
  non-prefix into a prefix).  This is the "prefix-length argument" §60 said was
  missing — it was just this one append-irrelevance lemma.
- `lemma_no_overlap_cons` — unfold `no_overlap_delim` on a cons.
- `List.Tot.append_assoc` — bridge `((b::tl) @ delim) @ rest` to
  `(b::tl) @ (delim @ rest)` (⚠ qualify as `List.Tot.append_assoc`, NOT bare
  `append_assoc`, because `open FStar.Seq` shadows it with `Seq.append_assoc`).
- `lemma_scan_prefix` / `lemma_scan_cons_no_prefix` — unfold `scan_until_split`
  in the `is_prefix_of=true` and `=false` cases respectively.

The roundtrip body then bridges the byte_seq boundary with the already-exported
`lemma_seq_to_list_of_list_append` and `lemma_seq_of_list_length`; `rest_cond = True`
(the delimiter is INSIDE the encoding as `content @ delim`, so the trailing `r` is
unconstrained).  Consumers calling `.roundtrip` prove only that their content
satisfies `no_overlap_delim` for their (concrete) `delim` — definitional/`assert_norm`.

This supersedes §60's "per-instantiation only" conclusion and the `one_of`-pattern
NOTE on `take_until`.  4/4 targets GREEN, 0 admits.

---

---

## 60b. Predicate Run (`satisfy_many1`) IS a generic `codec` — unlike delimiter content (§60)

**Verified lesson (a predicate-run combinator).** The
§60 2D wall is specific to **delimiter**-terminated content (a multi-byte
`delim` prefix must be excluded from the whole content).  A **single-byte
predicate run** — "consume while `f : byte -> bool` holds" — is 1D and does NOT
hit that wall.  Its framing is a *head-byte predicate rejection*:

```fstar
rest_cond xs r = (Seq.length r = 0 \/ not (f (Seq.index r 0)))
```

and its roundtrip `dec (seq_of_list xs ++ r) == Inr (xs, length xs)` (for
`for_all f xs` + the framing) is provable by the §11 list induction — the exact
shape `lemma_digits_process_list` already proves for the *concrete* `is_digit`.

**The two rules that decide whether the generic roundtrip ships as a `codec` field:**

1. **Predicate run (1D) → ship generic.**  Generalize `is_digit → f: byte -> bool`;
   the induction is unchanged (single cons step per byte, stop at first
   `not (f b)`).  This is `satisfy_many0`/`satisfy_many1`.
2. **Delimiter content (2D) → generic, via delimiter-overlap-freedom (§60
 "⚠ CRACKED", the package).** The prior §60 claim "per-instantiation
   only" was WRONG: the obstacle was NOT a 2D induction but a missing invariant.
   Add `no_overlap_delim delim content` (no non-empty suffix `s` has
   `is_prefix_of delim (s @ delim)`) to the codec's `wfcv`; then
   `lemma_scan_until_split_general` discharges by induction on `content` (not
   on `delim`), chaining `lemma_is_prefix_of_app_ignores_tail` (the missing
   "prefix-length argument") + `List.Tot.append_assoc` + the scan-unfold lemmas.
   That is exactly `take_until : codec (list byte)`.

**Placement rule (the §11-correction, sharpened):** the roundtrip MUST be
written **inside the core module**, where `lemma_seq_to_list_of_list_append`
(§11 REVISED) is *transparent*.  A consumer-side attempt (e.g. a `custom`
`token_codec: codec (list byte)` built from the package) CANNOT discharge the
`Seq.seq_to_list (seq_of_list l ++ r)` rewrite — the bridge is opaque across
module boundaries (the precise blocker a MIME codec attempt hit).  This is
the same reason `count`/`bytes` keep their roundtrip proofs in the defining
module (#60 checklist #2 applied to a new combinator).

Do NOT hand-roll a per-package run scanner to work around the absence of this
primitive — that is a Mandate-22 violation.  Add/extend the codec.

---

## 61. Variable-Width UTF-8 String Codec — `seq_to_list`-at-Boundary + `nat`-Fuel Scan

**Verified lesson**: Building the first
variable-width `codec string` (UTF-8 string codec) — encoder =
`concatMap char_to_utf8`, decoder = UTF-8 char run — exercises three
full-build traps that generalise §59 (whose Sketch was de-risked but not
landed) and §60.

### Trap 1 — `decreases` on a `nat` fuel needs a BARE `if fuel = 0`, not a `begin/end` wrapper or `int` fuel

The char scan:

```fstar
(* CORRECT — the `else` branch carries `~(max = 0)`, so `max - 1 : nat` *)
let rec utf8_scan_chars (max: nat) (bs: list byte)
  : Tot (list char & list byte) (decreases max)
  = if max = 0 then ([], bs)
    else match utf8_decode_one bs with
      | None -> ([], bs)
      | Some (c, rest) -> let (cs, rem) = utf8_scan_chars (max - 1) rest in (c :: cs, rem)

(* BROKEN — the `begin ... end` wrapper drops the `~(max = 0)` context AND the
   `else match` no longer feeds `max - 1 >= 0` to the subt-lat-yping query *)
(* `= if max = 0 then ... else begin match ... end` → Error 19 expected nat got int *)
```

Two broken variants both fail with `Error 19 (expected nat got int)` at `max - 1`:
(1) wrapping the `else` in `begin/end`; (2) changing `max` to `int` with
`if max <= 0` — `decreases` requires the measure to be well-founded (`nat`),
and `decreases max` on `max: int` is rejected.  The `digits_to_int_decode_go`
shape (bare `if k = 0 then ... else ... (k-1)`) is the reference form.

### Trap 2 — the decoder's consumed-BYTE count is `int`, needing the §4 guard

A char scan returns `(chars, remaining)`; the codec contract's consumed count is
a BYTE count.  `List.Tot.length bs - List.Tot.length rem` is `nat - nat = int`,
which fails the `decode_result a = either err (a & nat)` subtyping.  Use the
fstar-lang §4 guard:

```fstar
let consumed_bytes =
  if List.Tot.length bs >= List.Tot.length rem
  then List.Tot.length bs - List.Tot.length rem
  else 0 in
```

### The working recipe (general-`r` roundtrip, 0-admit)

1. **Decoder**: `Seq.seq_to_list` ONCE at the boundary, then the list-level
   `utf8_scan_chars max`, then `string_of_list`.  Not offset-recursion (§59's
   Sketch), NOT `Seq.tail`.
2. **The single induction lemma** [lemma_utf8_scan_terminate max cs r'] collapses
   BOTH bounded-greedy [rest_cond] disjuncts into one [requires]:

   ```fstar
   let rec lemma_utf8_scan_terminate (max: nat) (cs: list char) (r': list byte)
     : Lemma (requires max >= L.length cs /\ (L.length cs = max \/ None? (utf8_decode_one r')))
             (ensures utf8_scan_chars max (concatMap char_to_utf8 cs @ r') == (cs, r'))
             (decreases cs)
     = match cs with
       | [] -> ()
       | c :: tl -> lemma_utf8_decode_prefix c (concatMap char_to_utf8 tl @ r');  (* §59 Fact 2 *)
                   lemma_utf8_scan_terminate (max - 1) tl r'; ()
   ```

   The `L.length cs = max` disjunct (bounded) and the `None? (utf8_decode_one r')`
   disjunct (suffix) are DISCHARGED BY THE SAME induction — do NOT write two
   separate lemmas (`lemma_*_bounded` / `lemma_*_prefix`).
3. **Boundary bridge**: [lemma_seq_to_list_of_list_append bytes r] (§60) for the
   general-`r` case; [lemma_utf8_chars_prefix] (the empty-suffix form) is subsumed.
4. **[rest_cond]** shape: `n = max \/ |r| = 0 \/ (|r| > 0 && None? (utf8_decode_one
   (seq_to_list r)))` — the empty-suffix case is subsumed by the third disjunct
   (`utf8_decode_one [] == None`).
5. **Mark the [custom]-codec guards [unfold]** (§54 Trap 1), and prove the
   [custom] bound lemmas with `()` bodies where the guarded subtraction makes
   them definitional.

### Where §59's Sketch was over-complex

§59 recommended a Seq-node offset scan with [Seq.lemma_index_app1] per
continuation byte; the [seq_to_list]-at-boundary form (§60) is simpler AND lands
0-admit for variable-width UTF-8 (which is prefix-DETERMINED, so the §50
delimiter-blocker does not apply).  List-level structural induction over the
char list, bridged by [lemma_seq_to_list_of_list_append], is the whole proof.

## 62. Bracket-Tracking (Depth-Carrying) Content Scan — the `balanced`-MUST-be-`[] -> false` Rule

**Verified lesson**:
A content codec whose terminator is found by TRACKING a BRACKET DEPTH (not a
fixed close-marker lookahead) is provable 0-admit with a `custom` codec, but
ONLY if the well-formedness predicate treats the empty list at the BASE DEPTH
as `false` — never `true`.

### The scan + predicate must be structurally ISO

```fstar
let rec scan_doctype_go (bs: list byte) (depth: nat) : (list byte & list byte) =
  match bs with
  | [] -> ([], [])
  | 0x3Euy :: tl -> if depth = 0 then ([0x3Euy], tl)          (* terminal '>' *)
                    else let (c,r) = scan_doctype_go tl depth in (0x3Euy::c, r)
  | 0x5Buy :: tl -> let (c,r) = scan_doctype_go tl (depth+1) in (0x5Buy::c, r)
  | 0x5Duy :: tl -> if depth = 0 then (...) else let (c,r) = scan_doctype_go tl (depth-1) in (0x5Duy::c, r)
  | b :: tl -> let (c,r) = scan_doctype_go tl depth in (b::c, r)

let rec doctype_balanced (bs: list byte) (d: nat) : bool =
  match bs with
  | [] -> false                       (* NOT d = 0 ! *)
  | 0x5Buy :: tl -> doctype_balanced tl (d+1)
  | 0x5Duy :: tl -> d > 0 && doctype_balanced tl (d-1)
  | 0x3Euy :: tl -> if d = 0 then tl = [] else doctype_balanced tl d
  | _ :: tl -> doctype_balanced tl d
```

### Why `[] -> false` is load-bearing

The roundtrip lemma is the classic structural-induction fact

```fstar
let rec lemma_scan_go_exact (l rest: list byte) (d: nat) : Lemma
  (requires doctype_balanced l d)
  (ensures scan_go (l @ rest) d == (l, rest))
  (decreases l)
  = match l with
    | [] -> ()                       (* requires is FALSE ⇒ vacuous *)
    | 0x5Buy :: tl -> ... lemma_scan_go_exact tl rest (d+1) ...
    | 0x3Euy :: tl -> if d = 0 then assert (tl == []) else ...
```

- **The `[]` base case is the whole trick.**  `scan_go ([] @ rest) d = scan_go rest d`,
  which equals `([], rest)` ONLY when `rest = []`.  With `doctype_balanced [] d == false`,
  the `requires` is unsatisfiable at `l = []`, so the `[]` branch is VACUOUSLY true and
  needs no `rest = []` hypothesis.  With the naive `[] -> d = 0`, the lemma is simply
  FALSE for `l = []` and non-empty `rest` (SMT rightly fails with "could not prove
  post-condition").
- **The induction bottoms out at the terminal `>` (a `0x3E` at depth 0), not at `[]`.**
  `doctype_balanced (0x3E :: tl) 0` forces `tl = []` (the `>` is terminal), so the
  `0x3E`/depth-0 branch is the real base case and does not recurse.

### The general rule

Any depth-carrying scan over delimited content with a single-byte terminal (`>`),
interior single-byte bracket pairs (`[`/`]`), and a "the terminal only counts at
depth 0" rule: write the predicate so the EMPTY list at depth 0 is `false`, and the
induction lemma's `[]` case becomes vacuous.  `assert (ftl == [])` in the terminal
branch gives SMT the `tl = []` fact it needs to close the case.

### Adjacent lesson — UNTAGGED optionality (RESOLVED — see §63)

`optional c` is built on `sum` (§57) and INJECTS a `0x00`/`0x01` tag byte — unusable
for TEXT codecs where "absent" means "no bytes".  And `alt` cannot express an EMPTY
"absent" branch (`alt_wfcv` requires non-empty first-byte-disjoint encodings).  XML
optional fields (`EncodingDecl?`, `SDDecl?`, `XMLDecl?`, `doctypedecl?`) therefore need
a `custom` codec whose `dec` does a list-level prefix test (`is_prefix_of` the fixed
keyword or marker) rather than a combinator.  Same class as the doctype scan above.

> **⚠️ RESOLVED.**  The original draft of §62 treated the STRUCTURED roundtrip as
the §47/§62 SMT wall and fell back to an OPAQUE-string decl.  That diagnosis was
WRONG — the real blocker was the STRING-level well-formedness predicate, not the
scan chain.  The structured (symbolic) roundtrip is provable 0-admit by carrying
the CHAR LIST explicitly (§63).  Untagged optionals are NOT an inherent open
problem; they are a `custom` list-level prefix test whose roundtrip is provable
once the predicates are char-level.

## 63. Structured Parse Round-Trip — Carry the `list char`, Never Match `list_of_string s`

**Verified lesson**: A flat (non-recursive) STRUCTURED codec whose value is a
record with `string` fields (e.g. `decl { decl_version; decl_encoding;
decl_standalone }`) has a **provable general symbolic round-trip** at 0-admit —
the earlier "§47/§62 scan-chain wall" diagnosis was a MISDIAGNOSIS.  The true
blocker is the OPAQUE `FStar.String.list_of_string` primitive, and the fix is to
make the well-formedness predicate and the round-trip lemma both operate on an
EXPLICIT `list char` parameter rather than destructuring `list_of_string s`.

### The failure (string/byte-level predicate)

A predicate that matches `list_of_string s` INTERNALLY cannot be unfolded at a call
site that has SEPARATELY destructured `list_of_string s` — `list_of_string` is an
opaque primitive (§45), so SMT cannot connect the predicate's internal match to the
call-site destructuring, even with `unfold` + `FStar.Math.Lemmas.small_mod` scattered
in the body.

### The fix (char-level predicate over an explicit `list char`)

```fstar
(* version well-formedness over an EXPLICIT char list, not a string *)
let version_chars_ok (cs: list FStar.Char.char) : bool =
  match cs with
  | c1 :: c2 :: dig :: rest ->
    FStar.Char.int_of_char c1 = 0x31 /\ FStar.Char.int_of_char c2 = 0x2E /\
    is_digit_char dig /\ FStar.List.Tot.for_all is_digit_char rest
  | _ -> false

let version_encode_bytes (cs: list FStar.Char.char) : list byte =
  List.Tot.map char_to_byte_trunc cs

let version_decode_bytes (bs: list byte) : option (string & list byte) =
  match bs with
  | 0x31uy :: 0x2Euy :: tl ->
    let (digits, rest) = scan_digit_run tl in
    (match digits with
     | [] -> None
     | _ -> Some (text_bytes_to_string (0x31uy :: 0x2Euy :: digits), rest))
  | _ -> None

(* round-trip over the CHAR LIST directly — DISCHARGES 0-admit *)
let lemma_version_rt (cs: list FStar.Char.char) (rest: list byte) : Lemma
  (requires version_chars_ok cs /\ (match rest with [] -> true | b::_ -> not (is_digit_byte b)))
  (ensures version_decode_bytes (version_encode_bytes cs @ rest)
           == Some (text_bytes_to_string (version_encode_bytes cs), rest))
  (decreases cs)
  = match cs with
    | c1 :: c2 :: dig :: drest ->
      FStar.Math.Lemmas.small_mod (FStar.Char.int_of_char c1) 256;
      FStar.Math.Lemmas.small_mod (FStar.Char.int_of_char c2) 256;
      let digits = List.Tot.map char_to_byte_trunc (dig :: drest) in
      let rec dig_bytes (ds: list FStar.Char.char) : Lemma
        (requires List.Tot.for_all is_digit_char ds)
        (ensures List.Tot.for_all is_digit_byte (List.Tot.map char_to_byte_trunc ds))
        (decreases ds)
        = match ds with
          | [] -> ()
          | x :: tl -> FStar.Math.Lemmas.small_mod (FStar.Char.int_of_char x) 256; dig_bytes tl
      in
      dig_bytes (dig :: drest);
      lemma_scan_digit_run_exact digits rest;
      assert_norm (U8.uint_to_t 0x31 == 0x31uy);
      assert_norm (U8.uint_to_t 0x2E == 0x2Euy);
      assert (0x31uy :: 0x2Euy :: digits == version_encode_bytes cs);
      ()
    | _ -> ()
```

`lemma_scan_digit_run_exact` is the §48/§50 general-tail structural-induction fact:

```fstar
let rec lemma_scan_digit_run_exact (digits rest: list byte) : Lemma
  (requires List.Tot.for_all is_digit_byte digits /\ Cons? digits /\
            (match rest with [] -> true | b::_ -> not (is_digit_byte b)))
  (ensures scan_digit_run (digits @ rest) == (digits, rest))
  (decreases digits)
  = match digits with
    | [d] -> ()
    | d :: tl -> lemma_scan_digit_run_exact tl rest
```

Verified 0-admit: `fstar.exe --no_default_includes --include <ulib> --z3rlimit 800
Sym2.fst` → "All verification conditions discharged successfully" (probe).

### The full codec shape (flat structured value + `custom`)

```fstar
let decl_wfcv (d: decl) : bool =
  version_chars_ok (FStar.String.list_of_string d.decl_version) /\
  (match d.decl_encoding with
   | None -> true
   | Some e -> enc_name_chars_ok (FStar.String.list_of_string e)) /\
  (match d.decl_standalone with None -> true | Some _ -> true)

let decl_dec (s: byte_seq) : decode_result decl =
  let bs = Seq.seq_to_list s in        (* §60/§61: seq_to_list ONCE at the boundary *)
  match decl_scan bs with              (* flat LIST-level scan -> (decl, rest) *)
  | Some (d, rest) -> Inr (d, guarded_length_sub bs rest)
  | None -> Inl (mk_decode_error ExpectedPredicate 0)
```

The untagged optional encoding/standalone clauses are decided by a LIST-level
`is_prefix_of` keyword test inside `decl_scan` (the §62 bracket-scan class), NOT
`sum`/`alt`.  The `string` ↔ `list char` bridge (`list_of_string`/`string_of_list`)
is applied ONCE at the codec boundary via `lemma_text_string_to_bytes_roundtrip`
(already proved 0-admit).  The roundtrip then chains `lemma_scan_digit_run_exact`
(or `lemma_scan_encname_exact`, same shape) + `lemma_text_string_to_bytes_roundtrip`
+ `lemma_seq_to_list_of_list_append` (§60).

### The two genuinely-different shapes (do NOT conflate)

- **Flat record with `string` fields** (`decl`) — the roundtrip IS provable by
  carrying the `list char` explicitly (§63).  The "wall" was string-opacity, not
  undecidability.
- **Mutually-recursive AST** (`xml_element` ⇄ `xml_node`) — the roundtrip is
  GENUINELY §47-undecidable (mutual recursion + second-order `Lemma` params), and
  remains proven via the combinator's generic §43/§58 induction, not bounded
  computation.  This is a DIFFERENT shape; §63 does not apply to it.

### When to apply

Any codec whose value is a flat record with `string` fields whose well-formedness is
"the string matches a small prefix + a char-class run" (version `1.x`, EncName,
entity names, etc.): write the wfcv and the roundtrip over an EXPLICIT `list char`,
never over `list_of_string s`.  Keep the scan at `list byte` (§60) and bridge the two
lists with `List.Tot.map char_to_byte_trunc` + the `small_mod` lemma per char.


## 64. §63's "carry the list char" Does NOT Reach a `string`-Typed Roundtrip — the §45 `string_of_list` Congruence Wall

**Sharpened finding**: §63 states the
STRUCTURED `decl` roundtrip "IS provable by carrying the `list char` explicitly".
That is TRUE for the shape §63 actually VERIFIED — the version-only probe whose
[ensures] compares [dec (enc cs)] to [text_bytes_to_string (version_encode_bytes cs)],
the SAME `text_bytes_to_string` expression (a SELF-referential comparison, no distinct
`string` field).  It is FALSE — or at least NOT reachable by the §63 recipe alone —
for the actual `decl_codec : codec decl` roundtrip, whose [ensures] must
reconstruct a SEPARATE `string` field:

```fstar
(* the target: decl_dec (decl_enc d ++ r) == Inr (d, |enc d|)
   where the DECODER produces d.decl_version = text_bytes_to_string (0x31::0x2E::digits)
   and the INPUT d.decl_version is an arbitrary symbolic string *)
```

To close it you must prove `text_bytes_to_string (0x31 :: 0x2E :: digits) == d.decl_version`,
i.e. substitute the (opaque) `map char_of_int (map char_to_byte_trunc cs) == cs` equality
INTO `string_of_list (…)`.  That is `FStar.String.string_of_list` CONGRUENCE, which does
NOT exist in the F* stdlib.

### The stdlib facts (verified against `FStar.String.fsti`)

`FStar.String.fsti` only exposes (fstar-proofs §45):

```fstar
val list_of_string : string -> Tot (list char)      (* opaque *)
val string_of_list : list char -> Tot string        (* opaque *)
val string_of_list_of_string (s:string) : Lemma (string_of_list (list_of_string s) == s)
val list_of_string_of_list (l:list char) : Lemma (list_of_string (string_of_list l) == l)
```

There is NO `string_of_list`/`list_of_string` congruence — no lemma of the form
`x == y ==> string_of_list x == string_of_list y`.  `lemma_chars_roundtrip_all`
proves `map char_of_int (map char_to_byte_trunc cs) == cs`,
but SMT will NOT substitute that `squash (complex_term == cs)` into `string_of_list
(complex_term)` — the documented §45 `Inr`-payload-congruence limitation.  This is the
REAL wall, NOT scan-chain undecidability (§47) and NOT a missing predicate (§63's
original diagnosis).

### The empirical evidence (three probes)

1. **Version-only §63 recipe** (`version_chars_ok : list char -> bool` +
   `lemma_scan_digit_run_exact`) — VERIFIES 0-admit (the self-referential [ensures]).
2. **The char-level predicates + scan-exact/expect-bytes/bridging lemmas** ported into
   a prolog module — ALL VERIFY 0-admit under the full build `--z3rlimit 80`:
   [`version_chars_ok`]/[`encname_chars_ok`]/[`is_verdigit_char`]/[`is_encname_char`] +
   [`lemma_scan_verdigits_exact`]/[`lemma_scan_encname_exact`]/[`lemma_expect_bytes_exact`]/
   [`lemma_verdigit_chars_to_bytes`]/[`lemma_encname_chars_to_bytes`]/
   [`lemma_verdigit_chars_ascii`]/[`lemma_encname_chars_ascii`].
3. **The string-reconstruction bridge** `text_bytes_to_string (…) == d.decl_version`
   (or `== string_of_list cs`) — FAILS with "Could not prove post-condition", even as a
   `cs`-parameterised `Lemma`; the failure is the §45 substitution, not a resource limit
   (rlimit barely consumed).

### The two clean resolutions (DECISION REQUIRED — architectural)

- **(A) Carry `list char`, not `string`.**  Change `decl.decl_version` /
  `decl_encoding` from `string` to `list char` (or add a `version_chars : list
  char` field), so the roundtrip carries the chars directly and no `string`
  reconstruction is needed.  This is the most-correct spec-conformant form: the
  version/encoding are kept as their grammar's own alphabet.  Touches the AST +
  token/codec modules + downstream consumers of `decl`.
- **(B) Keep the opaque string codec.**  The interim `decl_text_codec : codec string`
  carries the declaration as an opaque validated string, exactly as an opaque
  internal `option string`.  Structurally thinner but fully verified.

### The lesson

§63's "carry the `list char`" fixes the WELL-FORMEDNESS-predicate opacity (matching
`list_of_string s` internally vs. externally).  It does NOT, by itself, make a
`string`-TYPED field's roundtrip provable: the `string` roundtrip additionally needs
`string_of_list` congruence, which stdlib F* does not have.  For any codec whose value
carries a `string` that must be reconstructed and COMPARED (`dec (enc v) == v` for
symbolic `v.string_field`), either (A) carry `list char` in the value type, or (B)
carry the field opaquely (`codec string`).  The two are mutually exclusive for a
single `string`-typed field; do not conflate §63 (predicate opacity) with §45 (string
congruence).

## 65. §64 Decision A (Carry `list char`) Does NOT Reach a General Symbolic Roundtrip Either — the List-Constructor Congruence Wall

**Sharpened finding**:
§64 closed with "either (A) carry `list char`, or (B) carry opaque", implying
(A) would make the structured roundtrip provable.  Empirical probing (isolated
module, zero admits, reusing `lemma_chars_roundtrip_all`) shows (A) is
**necessary but NOT sufficient**: the general symbolic roundtrip still fails with
"Could not prove post-condition", even carrying `list char` and chaining every
supporting fact.

### What verifies 0-admit (all of it)

- char-level predicates `is_verdigit_char`/`is_encname_char`/`version_chars_ok`/
  `encname_chars_ok`;
- the byte-level bridges `verdict_char_to_byte`/`encname_char_to_byte`
  (digit/encname char ⟹ its `char_to_byte_trunc` is a digit/encname byte) and
  their `for_all` lifts (`verdicts_to_bytes`/`encnames_to_bytes`);
- the char→byte→char reconstruction `verdict_chars_to_bytes`/
  `encname_chars_to_bytes` ⇒ `bytes_to_chars (List.map char_to_byte_trunc cs) == cs`;
- the scan-exact lemmas `scan_verdigits_exact`/`scan_encname_exact`/`expect_exact`;
- concrete closed vectors (`scan_verdigits [0x30;0x22] == ([0x30],[0x22])`,
  `bytes_to_chars [0x30] == ['0']`).

### What fails

The **general symbolic** flat-scan roundtrip `scan (enc d) == Some (d, [])`.
Both a `()` body and an explicit chain (`verdicts_to_bytes`, `verdict_chars_to_bytes`,
`scan_verdigits_exact`, `version_chars_bytes_shape`) fail at near-zero rlimit.
The barrier is the SAME §45 substitution limitation, relocated from `string_of_list`
to the **list constructor**: SMT will not substitute the *proven*
`bytes_to_chars (map char_to_byte_trunc cs) == cs` into the scan's reconstructed
`decl_prefix_chars @ bytes_to_chars digits`.  The `== cs` fact is a `squash
(complex_term == cs)`, and `complex_term` is not a bare variable, so SMT does not
rewrite it inside the `::`/`@` construction — exactly `Inr (text_bytes_to_string bs,
n) == Inr (s, n)` (§45), just at the list level.

### The corrected resolution

§64's "two clean resolutions" understate the wall.  The honest 0-admit options are:

- **(B) Opaque carried field — the workable general roundtrip.**  Carry the
  declaration as a validated OPAQUE text token (`custom codec string`, the
  opaque-text-token pattern); the roundtrip is the §45
  `text_bytes_to_string (text_string_to_bytes s) == s` fact.  Expose the
  STRUCTURAL view via a named pure parser (`scan : list byte -> option (t & list
  byte)`) — verified against concrete vectors, NOT a `codec` field.
- **(A') Structured `codec t` + `assume val` roundtrip** (§27) — honest but
  violates the 0-admit requirement; only acceptable if a trade is explicitly
  authorized.

### The general lesson (do not conflate the two walls)

- §45/§63 = WELL-FORMEDNESS-predicate opacity + `string_of_list` congruence.
- §65 = LIST-CONSTRUCTOR congruence: a proven `complex_term == cs` (where
  `complex_term` is not a bare variable) is not substituted into a constructor
  application during roundtrip reconstruction.

For ANY flat structured record codec whose `dec (enc v) == v` must reconstruct a
field by re-scanning its own encoding, the reconstruction hits this barrier UNLESS
the field value is carried opaquely (whole-text) and reconstructed by the opaque
string roundtrip.  Carrying `list char` moves the wall, it does not remove it.

## 66. Untagged-Optional `custom` Codec — Local Transparent `starts_with` Defeats the Cross-Module `is_prefix_of` Opacity Wall

**Verified lesson**: An UNTAGGED-OPTIONAL
field (`decl?` / `doctype?` — absent == zero bytes) cannot use `sum` (§57 tag
byte) nor `alt` (§62 no empty branch), so it is a `custom codec (option a)` whose
`.dec` does a LIST-level prefix test then delegates to an already-proven opaque
leaf codec.  Its `roundtrip_custom` lemma hits TWO distinct walls — and the
naive fixes for them FAIL in a non-obvious way.

### Wall 1 — `is_prefix_of` is opaque cross-module (§18)

`is_prefix_of : list a -> list a -> bool` is a plain `let rec` in the codec
types module, so from any other module SMT treats it as opaque (it does NOT
unfold the recursion).  Consequences:

- A LOCAL `let rec lemma_is_prefix_append p l rest : Lemma (is_prefix_of p l ==>
  is_prefix_of p (l @ rest))` that recurses on `p` does NOT discharge its
  `ensures` — its body's `match p, l` cannot unfold the opaque `is_prefix_of`,
  so the induction is vacuous and the implication is uninterpreted.
- `assert_norm (decl_open_bytes == [0x3C;…])` does not help either: the prefix
  reduces, but `is_prefix_of [0x3C;…] content` still does not unfold against a
  SYMBOLIC `content`.

**Fix**: define a LOCAL transparent prefix scan and reason over IT, not the
cross-module `is_prefix_of`:

```fstar
let rec starts_with (p bs: list byte) : Tot bool (decreases p) =
  match p, bs with
  | [], _ -> true
  | _, [] -> false
  | ph :: pt, bh :: bt -> ph = bh && starts_with pt bt

let rec lemma_starts_with_append (p content rest: list byte) : Lemma
  (ensures starts_with p content ==> starts_with p (content @ rest))
  (decreases p)
  = match p, content with
    | [], _ -> ()
    | _, [] -> ()
    | ph :: pt, ch :: ct -> if ph = ch then lemma_starts_with_append pt ct rest else ()
```

Local `let rec` + local recursive induction lemma (both in the SAME module) is
the same pattern as §43/§48 — the lemma's own `match` unfolds the local `starts_with`.

### Wall 2 — a NON-recursive concrete prefix `match` hits the SMT cons-unfold depth

Writing `starts_with` as a single 9-constructor pattern match (the doctype
`<!DOCTYPE`) rather than a recursion:

```fstar
unfold let doctype_starts_with (bs: list byte) : bool =
  match bs with
  | 0x3C::0x21::0x44::0x4F::0x43::0x54::0x59::0x50::0x45::_ -> true | _ -> false
```

proves `doctype_starts_with content ==> doctype_starts_with (content @ rest)`
for a SYMBOLIC `content` only for the 5-byte decl (`<?xml`) — the 9-byte doctype
FAILS "Could not prove post-condition".  A `match` returning `true` on a symbolic
`content` does NOT give the structural refinement `content = 0x3C::…::tl`, so the
`content @ rest` re-match cannot reduce past SMT's cons-unfold depth (§11's "~12
layers" is optimistic here — the `@` append interaction cuts it shorter).  A
recursive `starts_with` + `lemma_starts_with_append` (Wall 1 fix) handles ARBITRARY
prefix length, because the lemma does the induction instead of SMT's match unfolding.

### The working optional roundtrip shape

```fstar
unfold let optional_decl_dec (s: byte_seq) : decode_result (option string) =
  let bs = Seq.seq_to_list s in
  if starts_with decl_open_bytes bs then
    (match decl_text_dec s with Inr (text, n) -> Inr (Some text, n) | Inl e -> Inl e)
  else Inr (None, 0)

unfold let optional_decl_rest_cond (o: option string) (r: byte_seq) : prop =
  match o with
  | None -> not (starts_with decl_open_bytes (Seq.seq_to_list r))
  | Some text -> decl_text_rest_cond text r

let lemma_optional_decl_roundtrip (o) (r) : Lemma (requires wfcv o /\ rest_cond o r)
  (ensures optional_decl_dec (optional_decl_enc o `Seq.append` r) == Inr (o, Seq.length (optional_decl_enc o)))
  = match o with
    | None -> append_empty_l r; ()
    | Some text ->
      let content = text_string_to_bytes text in
      assert (starts_with decl_open_bytes content);   (* from decl_ok content *)
      lemma_seq_to_list_of_list_append content r;
      lemma_starts_with_append decl_open_bytes content (Seq.seq_to_list r);
      lemma_decl_text_roundtrip text r;               (* the opaque leaf roundtrip *)
      ()
```

Each of `optional_decl_dec`/`optional_decl_enc`/`optional_decl_wfcv`/
`optional_decl_rest_cond` MUST be marked `unfold` (so the `custom` roundtrip
unfolds them), AND the delegated leaf `decl_text_dec`/`decl_text_enc`/
`doctype_dec`/`doctype_enc` MUST be marked `unfold` too (so their `Some text`
reconstruction reduces in the optional's `ensures`).

### Checklist

1. Untagged optional = `custom codec (option a)`; prefix test via a LOCAL
   `let rec starts_with` (NOT the cross-module `is_prefix_of`).
2. Add the LOCAL `lemma_starts_with_append` (recursive induction on the prefix).
3. Mark the optional's `dec`/`enc`/`wfcv`/`rest_cond` and the delegated leaf
   `dec`/`enc` ALL `unfold`.
4. `None` case: `append_empty_l r` + rely on `rest_cond None = not (starts_with …)`.
5. `Some` case: assert the wfcv-conjunct `starts_with prefix content`, bridge
   `lemma_seq_to_list_of_list_append`, then `lemma_starts_with_append`, then the
   leaf's own roundtrip.  Do NOT split `Some`/`None` into a separate helper whose
   `ensures` uses a DIFFERENT term than the outer (`optional_decl_enc (Some text)`
   vs `decl_text_enc text`) — inline the branch so the terms match.
6. Verify under the full build (`fstar.exe --z3rlimit 80`), not just LSP.

## 67. "Opaque Interior" Does Not Mean "Opaque Envelope" — Validate the Structural Shell, Not Just the Delimiter

**Audit lesson**: When a codec carries a
complex token as an OPAQUE `string` (e.g. a doctype/declaration), the "opaque"
decision covers ONLY the piece that is genuinely a separate lift — typically
the INTERIOR (e.g. the subset grammar).  The token's structural ENVELOPE (its
fixed `KEYWORD S Name (S ExternalID)? …'>'` shell: the keyword, the required `S`,
the `Name`, the optional bracketed/quoted sub-tokens) is STILL in scope and must
be validated by a structural predicate, not just a "starts with the open keyword
+ balanced to the close delimiter" check.

### The anti-pattern that slipped through

```fstar
(* WRONG — accepts `<!DOCTYPE>`, `<!DOCTYPE <<<<>>>>` as well-formed *)
let doctype_ok (bs: list byte) : bool =
  starts_with doctype_open_bytes bs && doctype_balanced bs 0   (* only bracket depth *)
```

This validates ONLY (a) the `<!DOCTYPE` prefix and (b) bracket balance to a
terminal `>`.  It never checks the REC [28] production
`'<!DOCTYPE' S Name (S ExternalID)? S? ('[' intSubset ']' S?)? '>'` — the
`Name` is unvalidated, the required `S` is unvalidated, the optional
`ExternalID` is unvalidated.  The stored `doctype : option string` can
be arbitrary balanced garbage and still roundtrip, because the opaque-string
roundtrip (§45) only proves `dec (enc s) == s` — it does NOT reject a `s`
whose bytes are not a doctype.  The module's own header ("doctype is FULLY
structural for Name + ExternalID") was contradicted by the code.

### The correct frame

Split every "carried-opaque" token into ENVELOPE vs INTERIOR:

| Layer | Doctype [28] | In scope? | Enforced by |
|---|---|---|---|
| ENVELOPE | `<!DOCTYPE` keyword | yes | `starts_with` |
| ENVELOPE | `S Name` | yes | a `Name` scan (reuse `name_codec`'s list-level `scan_name`) |
| ENVELOPE | `(S ExternalID)?` | yes | wire the `[75]`/`[11]`/`[12]` codecs in |
| ENVELOPE | `('[' … ']')?` | STRUCTURAL bracket balance only | `doctype_balanced` |
| INTERIOR | `intSubset` markupdecl/DeclSep | NO (separate lift) | opaque, balanced only |

The ENVELOPE predicate is what the roundtrip lemma's `requires` (the codec's
`wfcv`) must include, so a malformed envelope is REJECTED by `.dec`, not just
"accepted and roundtripped opaquely".

### When to apply

Audit any `custom codec string` (doctype, declaration, any "carried opaquely"
token): enumerate its grammar production, and for every non-interior component
(open keyword, required separators, sub-tokens) verify there is a structural
predicate enforcing it AND a rejection lemma proving `.dec == Inl` on a
malformed example.  If a sub-token's codec exists but is referenced nowhere,
that is dead scaffolding and the envelope is silently unenforced.

### Adjacent audit smell — dead codec scaffolding

`external_id_codec`/`system_literal_codec`/`pubid_literal_codec` existed but
were wired into NOTHING (grep finds them only in a docs file).  Dead codec
scaffolding is a red flag: it means either (a) the envelope they were meant to
enforce is silently unenforced, or (b) the code was written for a scope that was
then cut without being deleted.  Each must be wired + proven, or deleted +
documented; never left orphaned.

## 68. A Package Can Be 0-Admit + build-GREEN Yet Have Unproven "Proven" Capacity — Audit the Orphaned Effectful Modules and the Tautological Roundtrip

**Skeptical-review lesson**: A package can
verify 0-admit and extract cleanly while its effectful (Pulse/`.Low`) layer
proves NOTHING about invertibility.  Two distinct failure modes, both invisible to the full-build
gate:

### (a) Orphaned effectful modules — verified+extracted, wired into nothing

`grep` for who `open`s/`include`s each effectful module (the convention in the
reference packages is a `.Low`/`Pulse` suffix — substitute your own module set)
and who binds its lemmas in the Integration test:

```bash
# Is any module actually USING the Low layer?
for m in $(grep -h '^module' <pkg>/src/*.Low.fst | sed 's/module //'); do
  echo "$m: $(grep -rl "open $m\|include $m" <pkg> --include='*.fst' | grep -v "$m.fst" | wc -l) openers"
done
# Are its LEMMAS bound anywhere?
grep -rn '\.Low\.' <pkg>/test/*Integration.fst | wc -l
```

In a reference package, every `.Low` module has `>= 1` opener, a
`lemma_encode_match`/`lemma_decode_match` bridge into the pure codec, and its
lemmas bound in the Integration test.  A package that ships `.Low` modules with
**zero** openers and **zero** Integration bindings verifies and extracts but
proves-and-composes nothing.  "0-admit, build-GREEN" does NOT mean "the C layer
is correct" — it means "the C layer type-checks".

### (b) The tautological `lemma_roundtrip`

A `.Low` framing module whose `lemma_roundtrip () : Lemma (ensures tag_open ==
0x01 /\ tag_close == 0x02 /\ …)` proves only that the CONSTANT tag bytes are
pairwise distinct — a §26 tautology, not `dec (enc x) == x`.  The canonical
`.Low` roundtrip is inductive over the tag type:

```fstar
(* RIGHT — the canonical shape *)
let lemma_roundtrip (t: token) : Lemma (tag_to_type (tag_of t) == Some t) =
  match t with | Tag_Start -> () | Tag_End -> () | ...

(* WRONG — a constant-value assertion, proves no encode/decode relation *)
let lemma_roundtrip () : Lemma (ensures tag_open == 0x01uy /\ tag_close == 0x02uy) = ()
```

### (c) Dead payload reads in a decode

A decoder bound several fields from a header read then RETURNED only a tag
value — the decoded values were verified against nothing and surfaced nowhere.
A decoder that reads a multi-field header MUST return the fields (or prove they
are irrelevant); reading-and-discarding is dead code that signals an
un-finished framing design (and usually a half-implemented sibling encoder).

### The `wfcv_prop = True` / `rest_cond = True` companion (revisit §24)

The same skeptical pass confirms a key discipline:
`wfcv_prop = True` at a `custom` site is FINE **only** when the non-vacuous
roundtrip lemma's `requires` forces the real `wfcv` gate.  A `= True` field
with NO such roundtrip lemma (i.e. the `custom` is wired to nothing) is the §24
anti-pattern wearing an extraction-shaped costume.

### When to apply

Before declaring any package DONE, audit its `.Low` modules exactly like a
skeptical reviewer: (1) who opens/includes each; (2) is each lemma bound in
Integration; (3) is each `lemma_roundtrip` a REAL `tag_to_type (tag_of t) ==
Some t` (not a tag-distinctness tautology); (4) does each multi-field decoder
return (not discard) its fields.  A 0-admit build-GREEN package can still fail
all four.

## 69. A Composite Boolean Predicate (`A && not B`) Does NOT `assert_norm` Under Pollution — Decompose and Short-Circuit

**Lesson**: To prove a new gate predicate
`is_target s = is_name_string s && not (is_reserved_target s)` at the lemma
level, DO NOT `assert_norm` the FULL composite:

```fstar
(* WRONG — assert_norm must reduce is_name_string (14-disjunct NameStartChar
   + for_all + list_of_string) AND is_reserved_target AND the not/&&.  Under
   the open'd-module SMTPat pollution (§5) + the full-build `--z3rlimit 80`
   (looser-than-LSP, §47/§52), the full reduction of a MULTI-char string
   fails with Error 19. *)
let lemma_bad () : Lemma (is_target "xml" == false)
  = assert_norm (is_target "xml" == false)
```

**RIGHT — two separable steps:**

1. **REJECT direction short-circuits through the `not`.**  `anything &&
   not true == false`, so `is_target "xml" == false` needs ONLY the
   reducible `is_reserved_target "xml" == true` — the `is_name_string` value
   is irrelevant:

   ```fstar
   let lemma_reject_xml () : Lemma (is_target "xml" == false)
     = assert_norm (is_reserved_target "xml" == true)   (* 3-char string, reduces *)
   ```

2. **ACCEPT direction** needs `is_name_string` to reduce **fully** (head
   NameStartChar + every tail NameChar + `for_all`), which is §5-pollution-
   fragile for multi-char literals.  It reduces cleanly in ISOLATION (a
   minimal probe module) but fails once the open'd codec and text-codec SMTPat
   lemmas pollute the context.  Workarounds, in order:
   - state the accept at the **new predicate** level (`is_reserved_target
     target == false`) rather than the composite `is_target`;
   - for the composite `is_target target == true`, keep the target to a
     SHORT string and `#push-options "--z3rlimit 400 --fuel 4 --ifuel 4
     --split_queries always"`;
   - a longer literal (e.g. `"xml-stylesheet"`) whose `list_of_string`+
     `for_all` reduction exceeds the polluted context should be **dropped** —
     it adds nothing over the reject lemmas + an existing name-accept lemma.

3. The REJECT lemmas (the actual spec-conformance direction) are the ones that
   matter and stay cheap via short-circuiting; the ACCEPT direction is already
   covered by the underlying name codec's accept tests.  Do not let an
   accept-corner lemma's pollution-fragility block the whole change.

### The quote-aware bracket scan is a genuine induction-signature change

Making `balanced_go`/`scan_balanced_go` quote-aware (so `[`/`]`/`>` inside a
quoted literal is inert) means threading a `q: option byte` quote state through
BOTH functions AND their structural-induction lemmas
(`lemma_scan_doctype_go_exact`/`_content_le_len`/`_split_exact`) in lock-step.
Each lemma's `match` must mirror the new `match q with Some qc -> … | None ->
…` branch structure exactly, and every recursive call re-passes the quote state.
The `decreases bs` measure is unchanged (the scan still consumes one byte per
step; the quote state is just an extra carried value).  `is_doctype_quote` must
move BEFORE its first use (definition-before-use — it was previously defined
AFTER `scan_doctype_go`).

## 70. Table-Driven Known-Answer Lemmas — Replace the Lookup Table with the Algorithm

**Verified lesson (the package, CRC-32 and GF(256))**: a codec/hash whose
correctness is pinned by "known-answer" lemmas (`crc32_of_bytes
"123456789" == 0xCBF43926`, `gf_exp (gf_log a) == a`) CANNOT be proven while
the computation is defined over a **256/512-entry opaque lookup table**: SMT
never reduces `List.Tot.nth` over a 256-element list, so `assert_norm` on the
known-answer equality fails and the lemmas end up `admit ()`.  Replacing the
table with the **equivalent algorithmic computation** makes the known-answer
lemma reduce under `assert_norm` and discharges it 0-admit.

### The pattern (CRC-32, verified)

`crc32_update` over a 256-entry reflected table did not reduce.  The
table-free bitwise form does:

```fstar
let crc_step (c: UInt32.t) : UInt32.t =
  if (c &^ uint_to_t 1) = uint_to_t 0
  then c >>^ uint_to_t 1
  else (c >>^ uint_to_t 1) ^^ uint_to_t 0xEDB88320   (* reflected poly *)

let rec crc_byte_fold (c: UInt32.t) (n: nat) : Tot UInt32.t (decreases n) =
  if n = 0 then c else crc_byte_fold (crc_step c) (n - 1)

let crc32_update (crc: UInt32.t) (b: byte) : UInt32.t =
  crc_byte_fold (crc ^^ uint_to_t (U8.v b)) 8

(* then: lemma_crc32_check_value () : Lemma (crc32_of_bytes "...9" == 0xCBF43926)
   = assert_norm (…)  — DISCHARGES *)
```

The `assert_norm` reduces 8 shift-XOR steps per byte (a finite, closed loop),
which the normalizer handles; a 256-entry `List.Tot.nth` does not.

### When it applies

- Any "pre-computed table + known-answer lemma" codec: CRC/Adler (tables),
  GF(256) log/antilog multiplication (tables), base-N lookup tables, AES S-boxes.
- The table is a runtime OPTIMIZATION, not part of the spec; the bitwise/polynomial
  form is the spec, and it is what the proof should carry.  Keep `gf_add`/XOR
  as the algorithmic primitive (`UInt8.logxor` + `FStar.UInt.logxor_*` lemmas).
- The runtime cost is unchanged for GF(256) (8 iterations of shift-XOR == the
  O(1) the table bought) and CRC (8*n bit ops vs n table lookups — acceptable).

### The GF(2^8) field axioms (what Phase 6 needs)

`gf_add = UInt8.logxor` — its laws are FREE via `FStar.UInt`:
`logxor_lemma_1` (identity), `logxor_self` (self-inverse),
`logxor_commutative`, `logxor_associative`.  `gf_mul a b` = shift-XOR mod
0x11D; commutativity/associativity/distributivity/inverse follow by induction
on the 8 multiplier bits + the `logxor` laws.  This replaces the 14 `admit ()`
"field axiom" sites in `a GF(256) module` with real proofs.

## 71. Non-Linear Arithmetic + Recursive Unfold — the `length (split …)` Wall

**Verified blocker (the package, `an encode module`)**: proving
`length (filter_all_scanlines (split_scanlines data sl)) == height * (sl + 1)`
from `valid_image` (`length data = width * height * bpp`) and `sl = width * bpp`
does NOT discharge, no matter the lemma scaffolding.  SMT must chain THREE
non-linear/unfold facts that it will not combine:

1. `length (take_bytes sl data) = sl` needs `length data >= sl`, i.e.
   `h * sl >= sl` (non-linear; SMT CAN prove this ONE fact in isolation, §13's
   "else gives ~(h=0)" gotcha means you must `assert (h >= 1)` first).
2. `length rest = length data - sl = (h-1) * sl` needs
   `h * sl - sl = (h - 1) * sl`, i.e. `FStar.Math.Lemmas.distributivity_sub_right sl h 1`
   AND multiplication commutativity `sl * (h-1) = (h-1) * sl`.
3. The recursion's TERMINATION: `let (line, rest) = take_bytes sl data` must
   prove `rest << data`, which needs `length line > 0` (`= sl > 0`) plus
   `length line + length rest = length data` chained through the subtraction —
   the SAME non-linear `length data - sl < length data` step.

Even with every `FStar.Math.Lemmas` call and `assert` spelled out, the
`Lemma`'s postcondition (`length (filter_rows h sl data) = length data + h`)
does not discharge — the recursive `filter_rows`/`split_scanlines` self-unfold
across `if`/`match`/`let (row, rest) = take_bytes …` is opaque (§2), and the
length arithmetic is non-linear.  Raising `--z3rlimit` does not help (it is
not under-resourced; near-zero rlimit consumed).

### The honest resolution

- **Do NOT burn a session on this** — it is a known §2 non-linear + §2
  recursive-unfold compound barrier, not a proof gap.
- The types are still fully checked (`requires`/`ensures`); only the SMT query
  is admitted.  Use `--admit_smt_queries true` on the SINGLE function with an
  explicit comment naming the wall (fstar-proofs §34: prefer admit_smt_queries
  over a bare `admit()` body).
- The cleaner alternative (worth it only if the length fact is load-bearing):
  restructure so the length is DEFINITIONAL, e.g. make the filter return a
  `(list byte & nat)` carrying the emitted-filter-byte count, or index the
  recursion on the row count with `take_bytes` returning a length-REFINED pair
  (`(row: list byte{length row = sl}) & list byte`).  Then the row count and
  per-row length are type-carried, not SMT-derived.

### Also relevant (the ascii-codec lossy roundtrip)

A "roundtrip" lemma must match the ACTUAL semantics: the image module's ascii codec
thresholds gray pixels (dark `<128` → `0x00`, light `>=128` → `0xFF`), so
`decode_ascii (encode_ascii img) == Some img` is FALSE for e.g. pixel `0x50`.
The correct lemma is a THRESHOLD roundtrip (`map threshold img.data`), not
byte-exact.  Audit the actual forward/back maps before writing `dec (enc v) == v`;
a lossy map silently makes the naive roundtrip unprovable (and false).

## 72. Look-Back Byte Transforms (PNG filters) — Forward Accumulator + `take`/`drop` Invariant

**Verified (0-admit)**: the PNG
Sub/Up/Average/Paeth filters are *look-back* transforms — output byte `i`
depends on input byte `i - bpp` (and the prior row).  Their roundtrip
`reconstruct (filter row) == row` proved cleanly via ALL FOUR of:

1. **Forward-accumulator reconstruct** (NOT a reversed accumulator).  Build the
   output left-to-right with `acc @ [..]`; the left neighbour is then a plain
   forward index `nth_byte acc (i - bpp)`.  A *reversed* accumulator forces
   `nth_byte acc (bpp - 1)` (the reverse-index mapping `rev (take i) [bpp-1]
   == row[i-bpp]`), which SMT will not chain — it is the same opaque-`rev_acc`
   wall as §11's `Seq` barrier, but at the list level.

2. **The `take row i` invariant.**  Prove `reconstruct … (take row i) … == row`
   by induction on index `i`: the accumulator is *exactly* `take row i`
   (the reconstructed prefix == the original prefix).  `lemma_nth_take`
   (transparent, structural) then gives `nth_byte (take row i) k == nth_byte row k`
   for the predictor agreement, and `lemma_take_cons` (`take l (n+1) == take l n @ [nth_byte l n]`)
   advances the invariant.

3. **The wrapping-arithmetic identity.**  Every filter byte is
   `sub_mod x p` and every reconstruct byte `add_mod f p` for the SAME predictor
   `p` — so the roundtrip is *just* `add_mod (sub_mod x p) p == x`, independent
   of `p`.  On the new toolchain this is `FStar.UInt.lemma_add_sub_cancel #8 (v x) (v p)`
   + `v_inj` (see [fstar-stdlib §15](../fstar-stdlib/SKILL.md) "Wrapping byte arithmetic roundtrip").
   The predictor function (`avg_predictor`/`paeth_predictor`) needs NO arithmetic
   lemma — its inputs match by #2, so its output matches by congruence.

4. **List-level `take`/`drop` defined locally.**  `FStar.List.Tot` has neither
   (they are `FStar.Sequence` only) — define transparent 5-line
   `take`/`drop`, plus `lemma_drop_all` (`drop l (length l) == []`) and
   `lemma_take_all` (`take l (length l) == l`) for the base case, and
   `lemma_drop_cons` (`drop l n == nth_byte l n :: drop l (n+1)`) for the step.

The proven per-filter lemmas are `lemma_sub_rt`/`lemma_up_rt`/`lemma_average_rt`/
`lemma_paeth_rt`, each:

```fstar
let rec lemma_sub_rt (row prev: list byte) (bpp: nat{bpp>0}) (i: nat)
  : Lemma (requires length row = length prev /\ i <= length row)
          (ensures reconstruct_sub_aux (filter_sub_aux row (drop row i) prev bpp i)
                      prev bpp (take row i) i == row)
          (decreases (length row - i))
  = if i = length row then (lemma_drop_all row; lemma_take_all row)
    else begin
      let x = nth_byte row i in
      lemma_drop_cons row i;
      if i >= bpp then lemma_nth_take row i (i - bpp);   (* predictor agreement *)
      lemma_wrap x (if i >= bpp then nth_byte row (i-bpp) else 0x00uy); (* (x-p)+p==x *)
      lemma_take_cons row i;
      lemma_sub_rt row prev bpp (i + 1)                  (* IH *)
    end
```

`FilterUp` is the degenerate case (predictor = `nth_byte prev i`, no look-back
into the row, no `lemma_nth_take` needed).  This is the §47 path (a) analogue for
byte transforms — genuinely STRUCTURAL induction works because the look-back is
`bpp` steps, not a recursive *type*; no higher-order `Lemma` parameter, no
"incomplete quantifiers".

**Gotcha:** the per-filter filter/reconstruct must thread the SAME `prev`
through both (even where one ignores it — Sub ignores `prev`, but passing `[]`
on one side and `prev` on the other makes SMT see two different terms; thread
`prev` through both so the `lemma_filter_roundtrip` composition reduces
without a `prev`-irrelevance lemma).

## 73. GF(2^n) Field Laws — Algorithmic Multiply + Fuel Unfold + Finite-Group Reality

**Verified (foundation 0-admit; hard laws
in progress)**: proving the GF(2^8) field laws (commutativity/associativity/
distributivity/multiplicative-inverse) for QR Reed-Solomon is a *finite-field
formalization*, distinct from every prior codec/scan/roundtrip proof.  The
mechanics below are the de-risked unlock; the laws themselves are a substantial
induction tower (the hard half is a separate induction plan).

### The unlock: `--fuel`/`--ifuel` makes SMT unfold recursive arithmetic

SMT does **not** unfold a recursive `let rec gf_mul_go`/`nat_xor`/`clmul` by
default — even a *bounded* single-step case (`gf_mul_go 0 a 1`).  `--fuel 2
--ifuel 1` (or higher) does:

```fstar
#push-options "--fuel 2 --ifuel 1"
let lemma_gf_mul_go_one (a: nat) : Lemma (requires a < 256) (ensures gf_mul_go 0 a 1 = a) = ()
#pop-options
```

**Scope it per-lemma, never global.**  A *global* `--fuel 4 --ifuel 2` at the
top of the module broke already-proven bound lemmas (`lemma_xor_bounded` —
the extra fuel made Z3 spin off into divergent paths).  Wrap each hard lemma in
its own `#push-options "--fuel N --ifuel N"` / `#pop-options` pair.

### Top-level `let rec`, never a local closure

`assert_norm` and SMT **cannot** reduce a `let rec go = … in` *local* closure
(Error 19 / "Failed to prove: f 0x53 0xCA = …").  Hoist every recursive helper
to a top-level `let rec`.  After the hoist, `assert_norm (gf_mul_go 0 0x53 0xCA
= 0x8F)` discharges (the normalizer, NOT SMT — use `assert_norm`, not bare
`assert`).

### Refined params on a recursive fn DESTROY fuel-unfold

`let rec gf_mul_go (p: nat{p<256}) (a: nat{a<256}) …` forces an inline
`lemma_xor8_bounded p a` call at every recursive call site (to discharge the
`p' < 256` refinement), and those inline Ghost calls make the definition opaque
to `--fuel` unfold — the hard laws then refuse to reduce.  **Prefer a plain-`nat`
recursive body** and prove the bound as a SEPARATE top-level lemma
(`lemma_gf_mul_go_bounded`), applied once at the `gf_mul` wrapper:

```fstar
let rec gf_mul_go (p a b: nat) : Tot nat (decreases b) = …   (* plain *)
let rec lemma_gf_mul_go_bounded (p a b: nat) : Lemma
  (requires p < 256 /\ a < 256) (ensures gf_mul_go p a b < 256) = …
let gf_mul (a b: gf256) : gf256 =
  lemma_gf_mul_go_bounded 0 (U8.v a) (U8.v b);                 (* Ghost, erased *)
  U8.uint_to_t (gf_mul_go 0 (U8.v a) (U8.v b))
```

The trade-off: that one-time ghost call inside `gf_mul` then makes
`assert_norm (gf_mul …)` fail (Error 187 / can't normalize through the ghost
step).  So **state known-answer lemmas at the `gf_mul_go` nat level, not the
`gf_mul` byte level** — the field laws are all proven on the nat model anyway.

### `assert_norm` in a `Lemma` body: `Lemma (ensures …)` form, no wrapper

- `let l : Lemma (P) = assert_norm P` → **Error 187** "Effect Lemma used at an
  unexpected position".  Use `let l () : Lemma (ensures P) = assert_norm P`
 (the `()`-unit + explicit `ensures` form, exactly as `a CRC module`).
- `assert_norm` **cannot normalize through `U8.uint_to_t`** (the `Mk`-constructor
  `U8.t` is opaque).  Bridge `v`-level facts with `U8.v_inj` only *after* the
  `assert_norm` on the nat term; or just keep the lemma nat-level.

### The add laws are TRIVIAL, contrary to the original code's comment

The original had `admit () (* SMT cannot reason about UInt8.logxor *)` on all
four add laws.  Wrong — `FStar.UInt` ships `logxor_commutative`/`_associative`/
`_self`/`_lemma_1` (`#n a b`), and `U8.t` is bridged via `v_inj`:

```fstar
let lemma_gf_add_comm (a b: gf256) : Lemma (gf_add a b = gf_add b a) =
  FStar.UInt.logxor_commutative #8 (U8.v a) (U8.v b); U8.v_inj (gf_add a b) (gf_add b a)
```

### The multiplicative-inverse law is a FINITE-GROUP theorem, not a ring law

`lemma_gf_mul_inverse (a ≠ 0) : a · gf_exp (255 − gf_log a) = 1` depends on
`gf_log` (discrete logarithm), which has **no algorithmic shift-XOR form** — it
is a 256-entry table.  So:
- `gf_mul`/`gf_add` → algorithmic, ring laws provable (comm/assoc/distrib).
- `gf_exp`/`gf_log` → stay tables; the inverse + exp/log-consistency lemmas are
  proven via the finite group GF(256)* of order 255 (Fermat: `a^255 = 1` for
  `a ≠ 0`, `FStar.Math.Fermat`), or by exhaustive `assert_norm` over the 255
  nonzero elements.  Re-deriving the antilog table from a *proven* repeated-`gf_mul`
  power is the cleanest bridge (avoids unprovable table-lookup equalities).

### GF(2^8) carry-less model — the right target, not bit-twiddling

Model elements as `nat` (bit i = coeff of x^i).  `add` = structural `nat_xor`
(comm/self/identity/assoc prove by induction on bit-width — trivial); `mul` =
carry-less product `clmul` then `reduce` (fold bits ≥ 8 via `x^8 ≡ 0x1D`).
Commutativity/associativity/distributivity reduce to `clmul` being a symmetric,
associative, XOR-linear map + `reduce` being a ring homomorphism.  The
commutativity induction starts from `lemma_clmul_go_linear` (`clmul_go acc a b
= xor acc (clmul_go 0 a b)`), which needs `xor`→`<2^15` and `a·2<2^15` bound
lemmas at every step — that bound-tracking is the real cost, not the algebra.

### Verify the rewrite is bit-identical BEFORE proving

`assert_norm` reduces the algorithmic `gf_mul` on concrete bytes, so a quick
Python exhaustive check that the new `gf_mul` equals the old log/antilog table
`gf_mul` over all 256×256 inputs (0 mismatches) is the ground-truth guard that
the Reed-Solomon output is unchanged.  Run it first; it cost nothing and caught
an `alpha_pow` known-answer bug (`0x10 · 0x02 = 0x20`, not `0x1D` — the `x^8→0x1D`
reduction only fires at bit 7, so `alpha^8` is `0x02` multiplied eight times,
not `0x10` twice).

### Bound-tracking for `clmul`: keep `a` FIXED (position-indexed), don't double it

The §53 "`a·2 < 2^15` bound lemma at every step" pain comes from the *doubling*
form of carry-less multiply (`clmul_go acc a b` recurses with `a*2`).  Because
`a` doubles once per halving of `b` (≤ 8 times for `<256` operands), no single
FIXED bound `a < 2^n` is an invariant: `a` starts `< 256` and reaches `< 2^16`,
so `a*2 < 2^n` requires `a < 2^{n-1}` which the doubling itself breaks on the
next step.  Every attempt to pick `n` (15 vs 16) fails on the *other* side.

**Fix — position-indexed `clmul`, `a` never doubles.**  Process bits of `b` by
an explicit position `k` (count DOWN from 8 for a clean `decreases k`), and
compute each contribution as `a * pow2 k` with `a` held FIXED (`< 256`):

```fstar
let bit (x k: nat) : nat = lemma_pow2_pos k; (x / pow2 k) % 2
let rec clmul_go (acc a b k: nat) : Tot nat (decreases k) =
  if k = 0 then acc
  else let pos = k - 1 in
       clmul_go (if bit b pos = 1 then xor15 acc (a * pow2 pos) else acc) a b (k - 1)
let clmul (a b: nat) : nat = clmul_go 0 a b 8
```

Now `a < 256` holds at every depth (never mutates), and every contribution
`a * pow2 k < 256 * 128 = 2^15`, so a single FIXED bound `acc < 2^15` closes —
no dependent bound, no `a·2` obligation.  (The `assert_norm` trade-off: this
form does NOT `assert_norm`-reduce on concrete bytes, because `pow2 (k-1)` and
`a * pow2 k` don't unfold to literals.  Known-answer vectors must be stated on
`gf_mul_go` — the doubling form — or proven by a separate Python-side
bit-identity check.  For the *symbolic* comm/assoc proof, use the position form.)

Also learned: `decreases (8 - k)` on a nat `k` FAILS to prove the termination
VC `8 - (k+1) << 8 - k` (saturating nat subtraction; SMT can't see `k < 8` from
the `k = 8` guard).  Count DOWN with `decreases k` and `k - 1` instead.

## 74. GF(2^n) Commutativity Is a Non-Linear-Arithmetic Wall; ReedSolomon Local-Loop Hoisting

**Verified (2026-10-03).** Two results — one landing, one honest blocker.

### (a) gf_mul accumulator linearity PROVES (0-admit)

`lemma_gf_mul_go_linear : gf_mul_go p a b = xor8 p (gf_mul_go 0 a b)` proves by
structural induction on `b`, *because* the reducing Russian-peasant loop folds
`a` mod 0x11D each step (`red a = if a >= 128 then xor8 (a*2) 0x11D else a*2`),
so `a` stays `< 256` THROUGHOUT.  That single fixed bound makes every `xor8`
bound obligation trivial (`lemma_xor8_bounded`).  This is the prerequisite for
both commutativity and associativity, and it is the reason the *reducing* loop
is strictly easier to bound than an *unreducing* carry-less `clmul` (whose `a`
doubles unboundedly — the §53 "a·2 < 2^15" wall).

### (b) Commutativity (6.3) — the doubling-form `b·2^j` naive expansion stalls; position-form + disjoint-XOR is the unlock

De-risking confirmed the MATH (not yet the PROOF):
- `reduce (clmul a b) == gf_mul_go 0 a b` and `gf_mul_go 0 a b == gf_mul_go 0 b a`
  are both bit-exact over all 256×256 inputs (Python, 0/65536 mismatches).
- The full `clmul`/`reduce`/double-fold `outer`/`inner` scaffolding TYPECHECKS.
- The NAIVE `expand b j k = b · 2^j` (binary expansion with the DOUBLING `clmul`,
  whose `a` doubles per step) does NOT discharge — `b·2^j` is a non-linear step
  that `--fuel 16 --ifuel 8` makes Z3 spin on.  That much is a real wall for the
  DOUBLING form.

**Refined unlock (do NOT treat the above as a permanent blocker):** use the POSITION-INDEXED `clmul` (bit k of `a`
contributes `a * pow2 k` with `a` FIXED `< 256` — §53/§74(a)) and split the
binary-expansion step through `lemma_xor_bit_even`
(`nat_xor (pow2 j) (a·pow2(j+1)) 16 = pow2 j + a·pow2(j+1)` — the two terms are
BIT-DISJOINT so XOR equals ADD).  Then `expand b j k = b·2^j` needs only
`b = 2·(b/2)+(b%2)` (`FStar.Math.Lemmas.lemma_div_mod`) plus the disjoint-add step,
and the `·2^j` becomes INT-ONLY, SMT-range-safe for `b<256, j<8`.  The earlier
"non-linear wall" was specific to the doubling/clmul formulation, NOT fundamental.

**Status:** `lemma_gf_mul_go_linear` (accumulator linearity) is PROVEN and committed.
The remaining 6.3 tower (`lemma_nat_xor_double` → `lemma_xor_bit_even` →
`lemma_expand_is_b` → `lemma_inner_expand` → `lemma_clmul_eq_outer` →
`lemma_outer_sym`) is a finite set of STRUCTURAL lemmas, each testable in
isolation in a scratch module under a hard `{ sleep N && kill }` guard — see the
the plan for that phase.  Assoc needs the reduce idempotent/linear
homomorphism; 6.5/6.6 (inverse + exp/log) are FINITE-GROUP (Fermat) and remain
hard.

### (c) Hoist LOCAL loops to top level to prove their length/termination invariants

The ReedSolomon `lemma_rs_ec_length` needed the length invariant of a LOCAL
`let rec divide`/`subtract` inside `rs_generate_ec`.  A local `let rec` cannot
be referenced from a top-level lemma.  Fix: hoist to top-level `rs_divide`/
`rs_subtract` (pass the closed-over `gen`/`k`/`n` as explicit params), then
prove `rs_subtract` preserves length (induction on `div`), `poly_div_step` drops
exactly one (via `rs_subtract` + the `_::tl -> tl` match), and `rs_divide` drops
`k` coefficients (induction on the step count).  Chain with
`FStar.List.Tot.Properties.append_length` + `lemma_replicate_length`.

Note the measure: the local `subtract` used `decreases (n+1-j)`; the top-level
`rs_subtract` uses `decreases (length div)` (cleaner, no nat-subtraction VC).

### 6.3 experiment plan — the bound blocker is SOLVED; the bit-XOR lemmas remain

The conclusion above ("do not re-grind") was an *escalation stop*, not a verdict.
The bound wall (§74(b) "`a·2 < 2^15`") is ALREADY SOLVED by the position-indexed
`clmul` (§53, `a` fixed, never doubles) — so the remaining work is a FINITE,
self-contained set of structural bit-arithmetic lemmas.  They are NOT non-linear
arithmetic; the "`b·2^j` is non-linear" reading over-scoped the actual goal.

The tower, in dependency order, each provable/testable ISOLATED (standalone
top-level lemma in a scratch module, hard `sleep && kill` guard, `--z3rlimit`):

1. `lemma_nat_xor_double x y n : nat_xor (2x) (2y) n = 2·nat_xor x y (n-1)`
   (n>0) — body `()`.  The DEFINITIONAL unfold (both LSBs vanish).
2. `lemma_xor_bit_even a j : nat_xor (pow2 j) (a·pow2(j+1)) 16 = pow2 j + a·pow2(j+1)`
   (a·pow2(j+1) < 2^16) — induction on j; base uses #1 + `lemma_xor_zero a 15`
   + `assert_norm (pow2 0 = 1; pow2 1 = 2)`.  This is the **bit-disjoint XOR = +**
   fact.  If SMT won't rewrite `(2a)%2=0`/`(2a)/2=a`, add
   `FStar.Math.Lemmas.lemma_mod_mul_distr_l`/`lemma_div_mul` or an explicit
   `assert (nat_xor 1 (2a) 16 == 1 + 2·nat_xor 0 a 15)` under `--fuel 2 --ifuel 2`.
3. `lemma_expand_is_b b j k : (b < pow2 k) ==> expand b j k = b·pow2 j` —
   `expand` is the XOR-fold of `bit_t(b)·2^{j+t}`; body: `lemma_half_lt`, IH on
   `(b/2, j+1, k-1)`, then case-split `b%2` → #2 (odd) / `lemma_xor_zero` (even).
   Proving this bit by bit (never the whole `b·2^j` at once) is the linchpin.
4. `lemma_inner_expand` + `lemma_clmul_eq_outer` + `lemma_outer_sym` (double-fold
   index swap `(i,j)↔(j,i)` via a fold-swap lemma over `xor16` comm/assoc) →
   `lemma_clmul_sym`.
5. `lemma_gf_mul_eq_reduce_clmul` (bridge, induction on b, needs `reduce`/`fold_full`
   linearity = "reduce is a ring homomorphism"); if it refuses, prove commutativity
   DIRECTLY on `gf_mul_go` (which keeps `a<256` via `red`, so a symmetric
   binomial-with-reduction induction may sidestep `clmul`/`reduce` entirely).
6. Assemble `lemma_gf_mul_comm`; then 6.4 assoc, 6.5 inverse (Fermat `a^255=1`
   over the order-255 group), 6.6 exp/log (derive `gf_exp` = repeated `gf_mul`
   power, then 255-fold `assert_norm` or Fermat).

**Fallback if #3 still refuses after #1/#2 land (record WHICH before switching):**
(a) `FStar.BitVector` `bvxor`/`bvadd` equalities, or (b) exhaustive `assert_norm`
over the 256×256 table (normalizer, not SMT).  Do NOT re-run the `--fuel 16`
query that already diverged Z3 once this session; land #1–#3 first and re-measure.

## 75. `admit()` on a finite-table lemma can mask a FALSE statement — audit the data

**Verified (2026-10-03).** `lemma_capacity_monotonic`
(`v1 <= v2 ==> total_data_codewords v1 e <= total_data_codewords v2 e`) was
`admit()`-backed.  Attempting a real proof (refactor `total_data_codewords` into a
`capacity_column : ecl -> list nat` lookup + per-column `assert_norm` monotonicity
+ pointwise induction) FAILED on the H column — because the lemma is FALSE:
`total_data_codewords 2 H = 27` while `total_data_codewords 3 H = 26` (27 > 26).
The H column is non-monotone at versions 2->3, and the whole version-2 row
(`L=37 M=34 Q=31 H=27`) is mis-transcribed against the authoritative ISO/IEC
18004 Table 7 (version-2 H should be 16).

**Lesson:** when a finite-table lemma is `admit()`-backed "because it's a big
match", the admit can hide a genuine DATA bug, not just an SMT limitation.  Before
proving, verify the lemma against the data: enumerate the table in Python and
check the claimed property — a single counterexample (here 27>26) turns the task
from "prove the lemma" into "fix the data".  The `capacity_column` (data) +
`assert_norm`-per-column + `lemma_mono_indices` (adjacent-nondecreasing => pointwise
monotone) technique is correct and reusable — but ONLY after the underlying data
is right.  (Also: `assert_norm` on a `let rec` predicate over a literal list
works fine for 40 elements — test it in a 3-line probe before assuming the
normalizer is the problem.)

## 76. Extraction-Audit Learnings — value-level coverage anchors + the "dead variant" extraction trap

**Verified (2026-10-04).** A full
code-quality/coverage/uniformity audit of the three Round-2 extracted repos.
Three load-bearing lessons:

### (a) "100% lemma coverage" does NOT mean "100% definition coverage"

The anchor modules anchored every `lemma_*` and every Pulse `fn` — but silently
SKIPPED value-level definitions. One anchor list, e.g., ran `_co0`…`_co18`
anchor list had NO entry for `alt`, and `one_of`/`take_until` (which return
`(enc, dec, wfcv)` **triples**, not `codec` records) plus their helper towers
(`one_of_enc/dec/mem`, `scan_until_split/content/rest`, `take_until_dec/enc/wfcv/…`)
were bound only by their *lemmas* (`_ro0`, `_ri0..5`), never as values.  A
rename/delete of `alt` or `one_of` would leave the build GREEN — exactly what the
anchor module exists to prevent.  **Audit must enumerate the anchor list against
the full `grep -nE '^let |^fn '` set, not just `lemma_*`.**  The precise
enumeration in §9 (`comm` of the `_lemma_` sets) is NECESSARY but NOT SUFFICIENT:
it catches lemmas only.

#### (a′) The parity-check itself has TWO false-positive traps (the package, 2026-10-09)

When re-establishing anchor parity after an adversarial review found a **false
"100% coverage" claim** (88 public lemmas unanchored), the automated diff must
account for two name-matching subtleties, or it under/over-counts:

1. **Qualified anchor names split the bare-name grep.**  The integration test
   anchors same-named lemmas from DIFFERENT modules via a module prefix — e.g.
 `let _filter_lemma_take_all = FilterModule.lemma_take_all` and
 `let _deflate_lemma_take_all = DeflateModule.lemma_take_all` (also
 `PulseModule.lemma_tag_roundtrip` × 3). A naive
   `grep -oE 'let _[a-z0-9_]+ = [A-Za-z_][A-Za-z0-9_]*'` + `sed 's/.* = //'`
   only extracts the BARE name, so `lemma_take_all` looks unanchored even though
   it IS anchored (qualified).  **Fix: strip the module prefix with
   `sed -E 's/.*\.//'` on the extracted RHS before `comm`.**
2. **Mutual-rec `and`-bound lemmas are invisible to a `^let` grep.**  F* allows
   `let rec b0 … and lemma_b1_length … and lemma_b2_length …` — the `and`-bound
   lemmas are public and anchorable, but `grep '^let'` misses them.  **Enumerate
   src lemmas with `grep -rhoE '^(let|and) (rec )?lemma_…'`, not `^let`.**

The correct full check (0 = parity restored):

```bash
grep -rhoE '^(let|and) (rec )?(lemma_[a-zA-Z0-9_]+)\b' src/ \
  | grep -oE 'lemma_[a-zA-Z0-9_]+' | sort -u > src.txt
grep -oE 'let _[a-zA-Z0-9_]+ = [A-Za-z_.][A-Za-z0-9_.]*' test/…/Integration.fst \
  | sed -E 's/.* = //' | sed -E 's/.*\.//' | sort -u > anchored.txt
comm -23 src.txt anchored.txt   # must be EMPTY
```

**Lesson:** a "mechanically-enforced coverage" claim is only as good as the
*mechanics* — the diff must handle qualified anchors AND `and`-bound names, or it
silently over-reports (false "gap") or under-reports (true gap).

### (b) A "dead" `None` variant of a decode-result sum can be LOAD-BEARING for extraction

`the Pulse module` had `opt_content_type = OCO_None | OCO_Some of
(content_type & U32.t)` where `OCO_None` is constructively unreachable
(`decode_content_type` always returns `OCO_Some`).  "Remove the dead variant"
looks like a clean refactor — it is NOT.  Making it a **single-constructor** sum
(or a bare `content_type & U32.t` tuple alias) breaks `nix build .#fsharp` with:

```
Error 395: Custard: the type FStar.Pervasives.Native.tuple2@content_type_uint32
is realized by hand-written OCaml and has no F# realization.
```

The multi-constructor sum gives Custard a discriminated-union shape it can realize;
collapsing to a tuple exposes the pair to a backend that has no realization for it.
**Before deleting a "dead" variant, build ALL targets (`.#checked .#native .#ocaml
.#fsharp`), not just `.#checked` — the pure gate will pass while `.fsharp` breaks.**
The right resolution is to KEEP the variant and document in fsdoc *why* it must
stay (loading-bearing extraction shape).  `.#checked` alone is not a sufficient
correctness gate for a Pulse module; the full deliverable set is.

### (d) Generated-constant naming: document the identifier-escaping convention in fsdoc

one project auto-generates 2280 registry constants from IANA names. The IANA
subtype string `amr-wb+` → the F* identifier `audio_amr_wb_plus_` (trailing `+`
becomes a trailing `_plus_`) and a leading digit `1d-interleaved...` →
`application__1d_interleaved...`.  Both look like bugs to a reader (`_plus_` with
no suffix, a `__` that is BOTH the `type`/`subtype` separator AND the
leading-digit escape prefix).  **The fix is NOT to rename 222 constants
(churn/risk for a cosmetic nit) — it is to document the escaping table in the
module header (`@section Identifier escaping`)** so the mapping is
self-explanatory.  Reviewer flags a naming smell; closure is a doc, not a rename.

### (e) A bare `let _ = f` coverage anchor generates NO VC — the scoped admit is inert

Coverage-anchor modules (`the integration test module`, `the test module
Integration`) wrap their `let _f = f` bindings in `#push-options
"--admit_smt_queries true"`.  This looks alarming but is INERT: `let _ = f`
simply references a value, generating zero verification conditions (no roundtrip
or logical claim is being re-proved).  The correct closure is a header comment
stating precisely that — "every binding is a bare value reference; individual
lemmas are proven 0-admit in their source modules" — NOT removing the scoped
admit (which would be churn) and NOT inventing per-anchor proofs (which would
duplicate the real lemmas).  This is the §78 distinction applied to the anchor
module: the admit is an escape hatch for the *anchor*, not the *lemma*.

### (c) Gratuitous `#push-options "--z3rlimit N"` (N >> default) rot with the proof

`lemma_mime_bytes_roundtrip` carried `--z3rlimit 400` (3.3× the module default).
Probing showed the lemma discharges at the DEFAULT budget (and even at 40).  The
400 was a fossil from an earlier, harder form of the lemma.  **Always re-probe a
high rlimit before documenting it as "necessary"; a large scoped rlimit is a
smell that the proof was once fragile, not evidence it still is.**  (Same class
as §75's "the admit hides a data bug" — the escape hatch outlives the problem it
papered over.)

## 77. Mutual-recursion-lemma invariant: `(k + length tail) / N` for consume-N-emit-1 chains

**Verified (2026-10-03).** `bits_to_bytes` is an 8-way
`let rec bits_to_bytes_b0 … and b1 … and … b7` chain that consumes one bit per
step and emits a byte every 8 bits.  Proving `length (bits_to_bytes bs) = length bs / 8`
looked like a mutual-recursion wall (each `and`-helper has a different arg arity).

**The unlock is a single INVARIANT shared by all 8 helpers**, indexed by `k` =
the number of bits already collected:

```
length (bits_to_bytes_b_k bits b0 … b_{k-1}) = (k + length bits) / 8
```

Prove the 8 helpers as *another* mutually-recursive lemma (`lemma_b0_length …
and lemma_b1_length … and … lemma_b7_length`), each body one `match` + a call to
the next (+ for `b7` a call back to `b0_length` on the tail).  The crux `b7` step
is `1 + length (bits_to_bytes_b0 rest) = (7 + length (b7::rest)) / 8`, which folds
because `(8 + length rest)/8 = 1 + length rest/8` (floor-distributivity over a
literal +8).  Scoped `--fuel 2 --ifuel 2` is enough; the terminator clause `| _ -> ()`
`length = 0` case is vacuous via `(k + …)/8 = 0`.

**General rule:** for a `consume N, emit 1` chain written as N mutually-recursive
helpers, state ONE lemma with a `k`-parameterized invariant `(k + length tail) / N`
and prove it as the SAME mutual recursion as the function itself.  Do NOT try to
prove only the entry point — the invariant is not expressible at the entry helper
alone.

## 78. `--admit_smt_queries true` ≠ `admit ()` — and it is often removable with a bound lemma

**Verified (2026-10-03).** Three `#push-options
"--admit_smt_queries true"` regions wrapped `total_data_codewords`, `encode_bytes`,
and `string_to_latin1_bytes`.  They are NOT `admit ()`/`assume` — `grep 'admit|assume'`
does not flag them, and "0-admit" in the project only bans `admit ()`/`assume`.
But they are still removable in ~minutes each:

- **`total_data_codewords`** — a pure 40×4 `match`; the flag was simply vestigial
  (no SMT query to admit).  Deleting the `#push`/`#pop` pair is a no-op.
- **`string_to_latin1_bytes`** — the query is the `FStar.UInt8.uint_to_t` bound
  `int_of_char c % 256 < 256` (char primitives opaque).  Fix: bind the value and
  call `FStar.Math.Lemmas.modulo_range_lemma (int_of_char c) 256` *inside the
  `map` lambda* before `uint_to_t`.  `modulo_range_lemma a b : a:int -> b:pos ->
  Lemma (a % b >= 0 && a % b < b)` discharges the refinement, no admit.
- **`encode_bytes`** — the flag admitted queries inherited by the *body*'s SMT
  obligations; once the sibling lemmas land (`lemma_bits_to_bytes_length`,
  `lemma_pad_bytes_length`, `lemma_concatMap_byte_to_bits_length`) the flag is
  removable and everything discharges under plain `--z3rlimit`.

**Lesson:** before reaching for `--admit_smt_queries true` around a definition,
ask "what single refinement/bound is SMT failing?" — usually it is one
`uint_to_t`/index bound, and one `FStar.Math.Lemmas` lemma (`modulo_range_lemma`,
`small_mod`, `lemma_div_mul`) closes it.  A `Lemma` CAN be called inside a `Tot`
`map` lambda when its only job is to produce the argument's refinement (the
`ensures` is the bound the lambda then uses).

## 79. `open the facade module` shadows `pow2` with an `int` return — a silent refinement-killer

**Verified (2026-10-04).** the core module's `pow2`
is declared `let rec pow2 (n: nat) : Tot int` (returns **`int`**, not `nat`/`p>0`).
Any module that does `open the facade module` (or `open the core module`) gets that
`pow2`, and then division/`nonzero` refinements silently break:

```fstar
// Error 19: Expected Prims.nonzero got Prims.int — pow2 (pos-1) <> 0
((val_ / pow2 (pos - 1)) % 2 = 1)
// Error 19 (x2): bit_mask <> 0 ; shifted >= 0
let bit_mask = pow2 pos in dividend / bit_mask
```

The `int` return defeats BOTH the `nonzero` divisor refinement (`x / d` needs
`d <> 0`) and the `nat` (non-negativity) refinement (`gen * pow2 …`).  SMT
cannot prove `int <> 0` / `int >= 0` for a symbolic `n`.

**Fix — a local refined `pow2` (mirrors the sibling modules):**

```fstar
let rec pow2_pos (n: nat) : Tot (p:nat{p > 0}) (decreases n) =
  if n = 0 then 1 else 2 * pow2_pos (n - 1)
```

the data-encoding and GF(256) modules already define their own local
`pow2` with a positive refinement; the bug only bites modules that fall back to
the `open the facade module` shadow. Name it `pow2_pos` (not `pow2`) so it cannot be
accidentally re-shadowed.  This is the SAME class as §78 — a single missing
refinement, not a proof gap: the "pre-existing errors" in the GADT-era source
were never a real algorithm bug, only the wrong `pow2`'s return type.

## 80. `select_best_mask`-style loops: refine the ACCUMULATOR param, not a post-hoc admit

**Verified (2026-10-04).** An "iterate `mid` 0..7, keep the
best" loop returns `nat{0 <= r /\ r <= 7}`.  The GADT-era source admitted the
range with `--admit_smt_queries true` + a "Category (b)" comment.  The fix needs
NO lemma and NO admit — refine the recursion's parameters so the range is a
*typing* invariant:

```fstar
let select_best_mask (m: qr_matrix) : (r:nat{0 <= r /\ r <= 7}) =
  let rec find_best (mid: nat{mid <= 8}) (best_mid: nat{best_mid <= 7}) (best_pen: nat)
    : Tot (r:nat{r <= 7}) (decreases (8 - mid)) =
    if mid >= 8 then best_mid
    else let pen = mask_penalty m mid in
         if pen < best_pen then find_best (mid + 1) mid pen
         else find_best (mid + 1) best_mid best_pen
  in find_best 0 0 (mask_penalty m 0)
```

- `mid : nat{mid <= 8}` — when `mid < 8`, `mid <= 7` holds, so assigning
  `best_mid := mid` satisfies the `best_mid <= 7` refinement; `mid + 1` stays `<= 8`.
- `best_mid : nat{best_mid <= 7}` — the value returned is always in range.
- The body's `decreases (8 - mid)` stays well-founded (bare `8 - mid`, an
  application-minus-var, parses fine — [fstar-lang §8](../fstar-lang/SKILL.md)).

When the "impossible" refinement is actually a `match`/`if`-terminator fact,
make the *parameter* carry the bound instead of asking SMT to track it through
the whole recursion.

## 81. A `% 256` (or `% N`) narrowing of `char`/code-point to `byte` silently reclassifies out-of-domain input

**Verified (2026-10-04).** `the facade module` had:

```fstar
let char_to_byte (c: FStar.Char.char) : byte =
  U8.uint_to_t (FStar.Char.int_of_char c % 256)
```

fed straight into ASCII-membership predicates (`char_is_digit`, `char_is_upper`,
…).  The `% 256` is a **silent wrap**: a code point ≥ 256 collapses to an ASCII
byte, so `char_is_digit '\u0130'` (U+0130 = 304; `304 % 256 = 48 = '0'`) returned
`true`.  The `% N` narrowing is only *correct* on the in-domain inputs (`< 128`);
everywhere else it manufactures a false positive.

**Fix — map out-of-domain to a sentinel that NO predicate matches, keep the type total:**

```fstar
let char_to_byte (c: FStar.Char.char) : byte =
  let i = FStar.Char.int_of_char c in
  if i < 128 then U8.uint_to_t i else 0xFFuy   (* 0xFF matches no ASCII predicate *)
```

Total and unchanged at every call site (no refinement bleed through the 8
`char_is_*` callers + their literal-call tests), yet provably safe: pair it with
a `lemma_non_ascii_char_byte` (requires `int_of_char c >= 128`, ensures the
`0xFF` result) and a `lemma_ascii_char_byte_exact` (the `< 128` identity).  The
alternative — a refinement `c: char{int_of_char c < 128}` on the parameter —
DOES propagate (probe-verified) but forces every `char_is_*` to carry the same
refinement and every literal call site to discharge `int_of_char '9' < 128`,
churn for zero benefit when no caller needs the `char -> byte` total arrow.

**General rule:** when narrowing a wide domain (int/char/code-point) into a
narrow one (byte/ascii), never `% N` at the boundary unless you also prove the
input stays in-domain.  Prefer the **sentinel-value totalization** (`if in_domain
then exact else sentinel_that_matches_nothing`) over a refinement precondition:
it is call-site-neutral, keeps the `char -> byte` type, and its lemmas are
trivial (`= ()`).  Provide a non-ASCII regression TEST whose code point
`mod 256` lands in the ASCII predicate range (e.g. U+0130 → `0x30`) — that is
the vector that distinguishes the fix from the bug.

## 82. GF(2^8) field-law tower — verified milestones + the remaining homomorphism/Fermat work

**Verified (2026-10-04, in progress).** The six hard field
facts (mul comm/assoc/distrib, inverse, exp/log consistency) are a genuine
finite-field formalization, distinct from all prior codec proofs.  Progress to
date, all 0-admit:

### LANDED (0-admit, committed)

- `lemma_nat_xor_double x y n : nat_xor (2x) (2y) n = 2 * nat_xor x y (n-1)`
  (n > 0) — definitional unfold, body `= ()` at `--fuel 1 --ifuel 1`.
- `lemma_xor_bit_even a j w : nat_xor (pow2 j) (a·pow2(j+1)) w = pow2 j + a·pow2(j+1)`
  with `requires w > j+1 /\ a·pow2(j+1) < pow2 w`.  This is the **bit-disjoint
  XOR = add** fact.  Induction on `j` threading a *decreasing* width `w`; the
  base case (`nat_xor 1 (2a) w = 1 + 2a`) needs `FStar.Math.Lemmas.lemma_mod_mul_distr_l 2 a 2`
  (for `(2a)%2 = 0`), `lemma_div_exact (2a) 2` (for `(2a)/2 = a`), and
  `lemma_xor_comm 0 a (w-1)` (to match `lemma_xor_zero a (w-1)`'s argument order).
  **SMT will NOT reduce `(2a)%2=0` / `(2a)/2=a` unaided** — the two
  `FStar.Math.Lemmas` calls are the unlock; `--fuel 2 --ifuel 2` scoped.

### GROUND TRUTH (Python, exhaustive 256³) — the laws are TRUE, not admits-able

- `gf_mul` commutativity: 0/65536 mismatches.
- associativity over all triples: 0 mismatches.
- distributivity over gf_add: 0 mismatches.
- alpha = 0x02 generates the full group: order 255 (`2^255 = 1`), 255 distinct
  nonzero powers — so Fermat `a^255 = 1` holds and the inverse/exponent route
  (6.5/6.6) is sound.

### THE REMAINING TOWER (not yet landed)

- Position-indexed `clmul` (`a` FIXED, never doubles — §53/§74) typechecks and
  `assert_norm`-reduces on concrete bytes (`clmul 3 5 = 15`).  Needs `pow2 :
  nat -> p:nat{p>0}` (refined) for the `bit x k = (x / pow2 k) % 2` divisor.
- **PROVEN in scratch (2026-10-04, land next session):** `lemma_xor_pad a b n k`
  (`nat_xor a b (n+k) = nat_xor a b n` for `a,b < 2^n`, induction on `n`, base
  case needs `lemma_xor_00` since SMT won't unfold `nat_xor 0 0 k = 0` from
  `a < pow2 0 = 1` — `assert_norm (pow2 0 = 1)` alone is NOT enough) and its
  instantiation `lemma_xor_16_eq_8 a b : nat_xor a b 16 = nat_xor a b 8` for
  `a,b < 256`.
- **The `reduce (2a) = red a` atom needs a bit-8 CANCELLATION fact, not the
  generic `lemma_xor_16_eq_8`.**  `red a = xor8 (2a) 0x11D` (8-bit) vs
  `reduce (2a) = xor16 (2a) 0x11D` (16-bit).  For `a >= 128` both `2a` and
  `0x11D` have bit 8 SET, so `xor16` clears it (result `< 256`) while `xor8`
  truncates it away — the two agree *because bit 8 cancels*, not because both
  operands are `< 256` (`2a >= 256` in this branch, so `lemma_xor_16_eq_8` and
  `lemma_xor_pad` do NOT apply).  Need `nat_xor (2a) 0x11D 16 = nat_xor (2a mod 256)
  (0x11D mod 256) 8` (a truncation-cancellation lemma).  This is the fine-grained
  bit-arithmetic that makes the bridge genuinely hard, not a single missing hint.
- Bridge `gf_mul_go 0 a b = reduce (clmul a b)` (reduction is a ring
  homomorphism), then `clmul` symmetry (double-fold index swap), then comm/assoc/
  distrib follow.  The `reduce` homomorphism is the genuinely hard step.
- 6.5/6.6: derive `gf_exp`/`gf_log` = repeated `gf_mul` power, then Fermat
  `a^255 = 1` over the order-255 group (or 255-fold `assert_norm`).

**Do NOT re-run a `--fuel 16` global query** (z3 diverges) or a single-pass
bit-folding `reduce` (it does NOT stabilize — `x^8 ≡ 0x1D` folding creates NEW
bits ≥ 8 that need re-folding; loop until `< 256`).

## 83. The correct carry-less reduction fold is `0x11D << (d-8)`, NOT `0x1D` — and it auto-clears bit d

**Verified (2026-10-04, phase 6).** Reducing a carry-less
product `c` (`< 2^16`, i.e. degree ≤ 14) modulo the primitive poly
`x^8+x^4+x^3+x^2+1` (0x11D) uses the **full 9-bit** 0x11D, not the "low part"
0x1D:

```python
def reduce(c):
    while c >= 256:
        d = c.bit_length() - 1          # highest set bit, d >= 8
        c ^= 0x11D << (d - 8)           # clears bit d and folds low bits
    return c
```

Why `0x11D` (not `0x1D = 0x11D & 0xFF`): the relation is `x^8 = x^4+x^3+x^2+1`,
so folding a set bit at position `d` (the `x^d` term, `d ≥ 8`) is the
substitution `x^d ↦ x^{d-8}(x^4+x^3+x^2+1)`.  As a bit-operations this is:
CLEAR bit `d`, and TOGGLE bits `{d-8, d-6, d-5, d-4}`.  `0x11D << (d-8)` has
bits exactly `{d-8, d-6, d-5, d-4, d}` — the leading `x^8` coefficient of 0x11D
lands ON bit `d`, so the single XOR **both clears `d` and folds the low part**.
Using `0x1D << (d-8)` (the trailing-8-bits of 0x11D) leaves bit `d` SET, so the
result never drops below 256 (verified: `reduce(clmul 0x53 0xCA)` gave `0x3d8f`
instead of `0x8F`).  Using `0x71 << (d-8)` (bits {0,4,5,6}) is also wrong — the
correct offsets from `d-8` are {0,2,3,4}, i.e. 0x1D's own bit positions, and the
`x^8` term is what closes the fold.

**Ground-truth guard (exhaustive):** `reduce(clmul a b) == gf_mul_go 0 a b` over
all 65536 pairs — 0 mismatches.  `clmul a b = XOR_{k : bit_k(b)=1} (a << k)`
(the position-indexed carry-less product, `a` fixed, degree ≤ 14).  This is the
bridge that makes commutativity/associativity/distributivity reducible to
`clmul`-symmetry + `reduce`-idempotence/linearity.

**Termination gotcha:** the `while c >= 256` loop does NOT have an obviously
`decreases`-provable measure as a bare `c` recursion (`xor16 c (0x11D << (d-8))`
is not clearly `< c`).  The decreasing measure is `highest_bit c` (the degree):
each fold clears the top bit and only touches strictly-lower bits, so the degree
strictly drops.  In F*, define `reduce` recursing on `degree c` (a `decreases
(degree c)`), not on `c`; or use a bounded 8-fold (`reduce_from c 14` descending
positions 14→8, `decreases d`) with the fixed-point note that `0x11D << (d-8)`
only affects positions `< d`, so a single descending pass is NOT sufficient
(bit `d-4` can be re-set above 8) — you must `while`-loop to a fixed point, or
fold top-bit-first until `< 256`.

### Bit-arithmetic atoms LANDED this session (2026-10-04, commits 05ddb9e + 3407b66)

All 0-admit, verified under `nix develop` (`fstar.exe --z3rlimit 120`):

- `lemma_xor_00 k : nat_xor 0 0 k = 0` — SMT will NOT unfold this unaided (needs
  induction on the bit count).  Body `= if k = 0 then () else lemma_xor_00 (k-1)`.
- `lemma_xor_pad a b n k : nat_xor a b (n+k) = nat_xor a b n` for `a,b < 2^n`
  (high-zero padding).  Base case `n=0` needs `lemma_xor_00 k`.  `--fuel 2 --ifuel 2`.
- `lemma_cancel_pow2 n x y : nat_xor (2^n+x)(2^n+y)(n+1) = nat_xor x y n` for
  `x,y < 2^n` (leading-bit cancellation, BOTH operands carry the 2^n bit).
- `lemma_xor_shift_out n x y : nat_xor (2^n+x) y n = nat_xor x y n` for `x,y < 2^n`
  (ONE operand's 2^n bit is OUTSIDE the n-bit window, so it is simply dropped).
- `lemma_xor_trunc_both n x y : nat_xor (2^n+x)(2^n+y) n = nat_xor x y n` for
  `x,y < 2^n` (TWO-sided truncation — both 2^n bits are outside the window).
- `lemma_pow2_mono n m : pow2 n <= pow2 m` for `n <= m` (induction on `m`).
- `lemma_xor_trunc_cancel a` for `128 <= a < 256`:
  `nat_xor (2a) 0x11D 16 = nat_xor (2a%256) (0x11D%256) 8` — the §82 "bit-8
  cancellation" atom.  Chains `cancel_pow2 8 (2a-256) 29` + `xor_pad (256+…)(256+29) 9 7`.
- `lemma_reduce_from_drop_high c d` for `c < pow2 9`, `d >= 8`:
  `reduce_from c d = reduce_from c 8` — uses `lemma_pow2_mono 9 d` + `c/pow2 d = 0`
  to discharge the no-op folds.  (SMT needs the monotone fact; it will not infer
  `c < 2^9 => c < 2^d` for `d >= 9` unaided.)
- `lemma_reduce_double a : reduce (2a) = red a` for `a < 256` — the §82 friction
  atom.  The reduce step (`nat_xor (2a) 0x11D 16`) and `red a = nat_xor (2a) 0x11D 8`
  agree via `lemma_xor_trunc_cancel` (16-bit side) + `lemma_xor_trunc_both 8 x 29`
  (8-bit side), both landing on `nat_xor (2a-256) 29 8`.

**New `clmul`/`reduce` definitions landed** (commit 3407b66): `xor16`,
`pow2_pos` (refined positive `pow2`, mirroring the data-encoding and matrix modules — the plain
`pow2 : nat -> nat` is NOT a valid divisor), `bit x k = (x / pow2_pos k) % 2`,
`clmul_go`/`clmul` (position-indexed, `a` fixed), `refold = 0x11D`,
`reduce_from c d`/`reduce c = reduce_from c 14` (single descending pass — verified
`reduce (clmul a b) == gf_mul_go 0 a b` over all 65536 pairs in Python; the single
pass 14→8 IS sufficient because `0x11D << (d-8)` only sets bits `< d`).

**REMAINING (not yet proven, next session):** `lemma_clmul_split`
(`clmul a b = xor16 (if b%2=1 then a else 0) (2 * clmul a (b/2))` — the linchpin
for both the bridge and symmetry), the bridge `gf_mul_go p a b = xor8 p
(reduce (clmul a b))`, `clmul` symmetry (double-fold index swap), then
comm/assoc/distrib, then Fermat inverse + exp/log.  `lemma_clmul_split`'s base
case already has `lemma_bit_zero`/`lemma_clmul_go_b0`/`lemma_clmul_b0` proven in
scratch; the step needs `bit b k = bit (b/2) (k-1)` for `k >= 1` (unproven) and
an accumulator-shift lemma mirroring `lemma_gf_mul_go_linear`.

### REFINEMENT (2026-10-04, commit 135a87d + late-session analysis)

Switched the carry-less product to a **Russian-peasant `raw_mul_go`** (identical
body to `gf_mul_go` but with `a*2` instead of `red a` — no reduction):

```fstar
let rec raw_mul_go (acc a b: nat) : Tot nat (decreases b) =
  if b = 0 then acc else raw_mul_go (if b % 2 = 1 then xor16 acc a else acc) (a * 2) (b / 2)
let raw_mul (a b: nat) : nat = raw_mul_go 0 a b
```

`raw_mul` is bit-identical to the position-indexed `clmul` over all 65536 pairs
(Python, 0 mismatch), and its `gf_mul_go`-shape makes the **bridge** trivial in
structure (`gf_mul_go` = `raw_mul_go` with `red` substituted for `*2`).
`lemma_bit_shift : bit x (k+1) = bit (x/2) k` is LANDED via
`FStar.Math.Lemmas.division_multiplication_lemma x 2 (pow2_pos k)` (needs the
*recursive* refined `pow2_pos`, NOT a `match` over plain `pow2` — that wrapper
hides `pow2_pos (n+1) = 2·pow2_pos n`).

**The accumulator-linearity blocker (identified, still open):**
`lemma_raw_mul_go_linear acc a b : raw_mul_go acc a b = xor16 acc (raw_mul_go 0 a b)`
mirrors `lemma_gf_mul_go_linear` (`--fuel 4 --ifuel 2`), but its base case and
set-bit branch need `lemma_xor_zero16 a` (i.e. `a < 2^16`), while the recursion
doubles `a` (`a' = a*2`) — so NO fixed bound `a < 2^16` is closed under the
recurrence (`a*2` reaches `2^16` at the final unused doubling).  **The fix is a
product-bound invariant**: `raw_mul_go` preserves `a * b` (`(2a)·(b/2) = a·b`),
so for `a,b < 2^8` the multiplicand `a` (which is `a_original·2^k` at the k-th
step) stays `< 2^16`, and more sharply the XORed-in value stays `< 2^15`.  Prove
`lemma_raw_mul_doubles_bound` first (`a < 2^8 /\ b < 2^8` ⇒ every intermediate
`a·2^k < 2^16`), then the linearity lemma carries `acc < 2^16` + `a < 2^16` and the
recursive `a'` bound follows.  Do NOT re-run a global `--fuel 4 --ifuel 4` linearity
query — it spins.

**✅ CRACKED (2026-10-05):** the two atoms ARE proven 0-admit, and the invariant
is SHARPER than "a·2^k < 2^16". Landed:
- `lemma_raw_mul_doubles_bound a0 k : a0 < 256 /\ k <= 7 ⟹ a0 * pow2 k < pow2 15`
  — the *sharp* crossing: the multiplicand is doubled at most 7 times while `b < 2^8`
  still has set bits; the 8th doubling (a0·2⁸ < 2¹⁶) is the DEAD, never-XORed value.
  So every XORed multiplicand stays `< 2^15`.  Body is pure arithmetic
  (`assert_norm (pow2 7=128; pow2 15=32768; pow2 8=256)` + `lemma_pow2_mono k 7`).
- `lemma_raw_mul_go_linear acc a b : raw_mul_go acc a b = xor16 acc (raw_mul_go 0 a b)`
  carries the **CLOSED product invariant `acc < 2^16 /\ a * b < 2^16`** — NOT a fixed
  bound on `a`.  The product `a*b` is non-increasing under `a→a*2, b→b/2`
  (`(2a)·(b/2) = a·b` even, `= a·(b−1)` odd), so it closes; and in the set-bit branch
  `b ≥ 1` so `a*b < 2^16 ⟹ a < 2^16`, discharging `nat_xor_zero a 16`.  `--fuel 4 --ifuel 2`.

**KEY GROUND-TRUTH FINDING (Python exhaustive):** `reduce` is GF(2)-linear ONLY on
inputs `< 2^15` — the single descending pass 14→8 is *incomplete* for bit-15 inputs
(full 16-bit operands give ~50% mismatch).  `raw_mul a b < 2^15` always (max 32766),
so the bridge `reduce (raw_mul a b) = gf_mul_go 0 a b` is within linearity scope.

**Bridge atoms LANDED 0-admit:**
- `lemma_xor_16_eq_8 x y : xor16 x y = xor8 x y` for `x,y < 256` (via `lemma_xor_pad 8 8`).
- `lemma_reduce_id c : reduce c = c` for `c < 256` (`lemma_reduce_from_drop_high c 14`
  + bit-8-zero makes `reduce_from c 8 = c`).
- `lemma_nat_xor_bit x y w d : bit d (nat_xor x y w) = (bit d x + bit d y) % 2` for
  `d < w` — the branch-distribution fact for the linearity induction.  Induction on `d`
  via `lemma_bit_shift` (bit d of /2 = bit d−1) + `lemma_pow2_pos_succ`.

**⚠ REMAINING WALL (the bridge linchpin):** `lemma_reduce_from_xor d x y :
reduce_from (xor16 x y) d = xor16 (reduce_from x d) (reduce_from y d)` for
`x,y < 2^d` (reduce GF(2)-linearity).  The one-step commutation
`lemma_reduce_step_xor p x y` needs a 4-way case split on `(bit x p, bit y p)`; the
branch bit `((x/2^p)%2 + (y/2^p)%2) % 2` DOES distribute (via `lemma_nat_xor_bit`),
and the algebra needs only `lemma_xor_self r 16` (the two `r`'s cancel when both bits
set) + `lemma_xor_assoc`/`lemma_xor_comm`.  But SMT will NOT case-split the
conditional `match (x/pow2_pos p)%2 = 1` against those algebraic equalities — the
`modulo_range_lemma` gives `(x/2^p)%2 < 2` but the `match` in the `ensures` goal does
not reduce through `nat_xor`.  DO NOT re-grind this query (it spins at high fuel).
The planned clean form is `nat_xor (if bx=1 then r else 0) (if yb=1 then r else 0) 16
= if (bx+yb)%2=1 then r else 0` with `bx,yb ∈ {0,1}`, needing an explicit `bx*r`
(`bx ∈ {0,1}` ⇒ the conditional is multiplication by the bit) rewrite before SMT.  Try
that (`if bx=1 then r else 0  ≡  bx * r`) next, NOT raw case-fuel.

**✅ SELECT ATOM CRACKED (2026-10-05, the package):** the `bx*r` route
side-steps the conditional, but the REAL unlock is a **BOOLEAN selector**, not a
`nat` with `<= 1`.  The 0-admit lemmas landed this session:

```fstar
let s (bx: bool) (r: nat) : nat = if bx then r else 0

#push-options "--fuel 2 --ifuel 2 --z3rlimit 120"
let lemma_select_xor_bool (bx yb: bool) (r: nat) : Lemma
  (requires r < 65536)
  (ensures nat_xor (s bx r) (s yb r) 16 = s (bx <> yb) r)
  = assert_norm (pow2 16 = 65536);
    match bx, yb with
    | false, false -> lemma_xor_00 16
    | false, true  -> lemma_xor_zero r 16; lemma_xor_comm 0 r 16
    | true,  false -> lemma_xor_zero r 16
    | true,  true  -> lemma_xor_self r 16
#pop-options
```

**WHY a `bool` and NOT `nat{bx<=1}`:** with `bx : nat{bx<=1}`, SMT gets `bx<=1` as a
hypothesis but will NOT beta-reduce `s bx r` (the `let`-bound `if bx=1`) because `bx`
is a symbolic nat — the `match (x/pow2 p)%2 = 1` conditional never fires.  With
`bx : bool`, `match bx, yb with | false, true -> ...` binds `bx=false, yb=true`
STRUCTURALLY, so `s bx r` reduces to `0`/`r` in each branch and the four cases
close via `lemma_xor_00` (the `nat_xor 0 0 16 = 0` fact — SMT will NOT unfold this,
needs induction) + `lemma_xor_zero` + `lemma_xor_self`.  A BOOLEAN (or a `match`-able
sum) is the requirement for conditional reduction, not a numeric bound.

**On top of the select atom, this session also landed 0-admit:**
`lemma_reduce_step_xor` (one-step reduce commutation, needs `8 <= d < 16` to bound
`refold · 2^(d-8) < 2^16` via `lemma_pow2_pos_mono 7` + `assert_norm (refold=285)`),
`lemma_step_xor` (full step linearity via a 7-step `lemma_xor_assoc`/`_comm` chain),
and `lemma_reduce_from_base` (`reduce_from` identity below `d < 8`).

**⚠ CONFIRMED STILL A WALL (same session):** the FULL `lemma_reduce_from_xor` induction
(reduce_from (xor16 x y) d = xor16 (reduce_from x d) (reduce_from y d)) still SPINS
at every fuel/rlimit — even the bare base `assert` `reduce_from (xor16 x y) d =
xor16 x y` for `d < 8` discharges ONLY in isolation with a concrete `reduce_from`
step; in the full module a bare non-recursive `reduce (xor16 x y) =
xor16 (reduce x) (reduce y)` over `reduce = reduce_from _ 14` ALSO spins (unfolding
`reduce_from c 14` for symbolic `c` is the blocker, independent of the select atom).
The step atoms are NOT sufficient to make the induction terminate.  Do NOT re-grind.
The remaining P2 route is exhaustive `assert_norm` over the 256×256 `gf_mul_go` table
(a ~64K normalizer run, not SMT) — finite-field, so sound.  (Calibrated: 1024 terms
> 60 s cold-cache, so the full 64K is ~1 h; the 16M distrib route is infeasible and
should use associativity-chaining instead.)

**⭐ POLYNOMIAL-STRUCTURE PROOF (DECISION 2026-10-06 — supersedes exhaustive):**
Given the user's "most correct, 100% coverage, elegant, no brute-force" requirement,
the bit-level `reduce`-linearity induction is the WRONG FRAME.  The correct proof is
that `GF(256) = F₂[x]/(x⁸+x⁴+x³+x²+1)` is a quotient ring of a field, so the field
laws are structural theorems, not bit-level SMT fights:

- **`clmul` = polynomial multiplication over GF(2).**  Its commutativity,
  bilinearity, and associativity are COEFFICIENT-SYMMETRY facts:
  `clmul a b = XOR_{i:bit_i a=1, j:bit_j b=1} 2^{i+j}`, symmetric in `(i,j)`.
  Prove via a double-sum index swap `(i,j)↔(j,i)` (fold-swap lemma + `xor16`
  comm/assoc + induction) — NOT the bit-fold induction that was the wall.
  Ground truth (Python): clmul commutative + bilinear over 256²/64³, 0 mismatches.
- **`reduce` = quotient map `mod 0x11D`.**  This is the *one* hard fact: reduce
  is a ring homomorphism (additive + multiplicative).  KEY INSIGHT: the current
  `reduce_from c d` is a BIT-INDEXED fold — THAT is why linearity spins SMT
  (unfolding `reduce_from c d` for symbolic `c` needs bit-position case-splits).
  **REWRITE `reduce` as POLYNOMIAL SUBSTITUTION**: represent the product as a
  list of monomials `x^k`, and reduce each `x⁸ ↦ x⁴+x³+x²+1` (the non-leading
  part of 0x11D).  Linearity/associativity then follow from REWRITING the
  substitution (induction over the monomial list), which SMT handles far more
  readily than bit-position case-splits.
- **Assemble:** `gfmul = reduce ∘ clmul`; comm/assoc/distrib follow from clmul
  coefficient laws + reduce hom.  Inverse via `FStar.Math.Fermat.fermat_alt` +
  order-255 cyclicity of GF(2⁸)*.  exp/log via 255-element group consistency.

**Gotcha carry-over:** the Boolean-select lesson (§ this section) still applies to
any remaining bit test — use `match bx` (bool) not `nat{bx<=1}`.  And the
`nat - nat = int` pedantry: a `decreases` clause over `nat` subtraction (`256 - b`)
types as `int`; use a fuel counter or an `int`-typed measure, not a combined
`(256-a)*257 + 256-b` (the `*` collides with tuple-`*` in a `list (nat*nat)` return).

**✅ PROGRESS: bilinearity LANDED 0-admit.**  The carry-less product's distributivity law (plan Lemma 3):
- `lemma_xor16_middle p q r s : (p.r).(q.s) = (p.q).(r.s)` — the middle-four
  xor16 interchange, a 5-step `lemma_xor_assoc`/`_comm` chain.  (The chain order
  matters: assoc p r (q.s); assoc r q s; comm r q; assoc q r s; assoc p q (r.s).)
- `lemma_xor16_double_gen a b : xor16 (2a)(2b) = 2·(xor16 a b)` for `a,b < 2^15`
  (`lemma_nat_xor_double a b 16` + `lemma_xor_pad a b 15 1`).
- `lemma_raw_mul_go_bilinear accA accB a b c : raw_mul_go (accA.accB) (a.b) c =
  raw_mul_go accA a c . raw_mul_go accB b c` — splits BOTH accumulator and
  multiplicand over xor16.  Precondition is the CLOSED product invariant
  `a*c < 2^15 ∧ b*c < 2^15` (NOT `a<256`, which the per-step `a→2a` doubling
  breaks; `(2a)·(c/2) = a·c` is preserved).  `a*c<2^15` gives `a<2^15` for the
  `_double_gen` call at each non-base step.

**⚠ NEXT (symmetry, still open):** `raw_mul a b = raw_mul b a` needs the bit
  decomposition + double-sum.  The Russian-peasant `raw_mul` DOUBLES `a` each
  step, so the shift identity `raw_mul (pow2 i) b = pow2 i·b` hits the "one past
the end" off-by-one (i reaches 8, then 9) AND the product bound
  `(2·2^8)·(b/2) < 2^16` fails.  PIVOT to the position-indexed `clmul` (a FIXED,
  never doubles) for symmetry: `clmul a b = XOR_{pos<8} (bit_pos b ? a·2^pos : 0)`,
  then expand `a = XOR_i bit_i a · 2^i` to get the symmetric double sum
  `XOR_{i,j} bit_i a · bit_j b · 2^{i+j}`.

**✅ GRID FOLD-SWAP LANDED 0-admit:** the double-XOR
  order-independence fact is proven (`grid_sum f n m = grid_sum_t f n m`), with
  helpers `lemma_grid_t_zero`, `lemma_row_append` and NO dead parameters on the
  folds.  **KEY GOTCHA:** a dead `width` param on `fold_row`/`grid_t` (an unused
  `m`/`n` that is redudantly passed) makes SMT REFUSE the one-step unfolds —
  `fold_row f i m (m-1)` vs `fold_row f i (m-1) (m-1)` look like different
  applications even though the dead param makes them equal.  DROP dead params
  from the fold definitions FIRST (`fold_row f i j` over `j<m`, `grid f m i`,
  `grid_t f n j`), then the `assert (row f i m = xor16 (f i (m-1)) (row f i (m-1)))`
  one-step unfolds discharge at `--fuel 2`.  Also: the base case `grid_sum_t f 0 m = 0`
  is NOT `= ()` — it needs `lemma_grid_t_zero` (induction on m, since `grid_t f 0 m`
  recurses to `grid_t f 0 0` through zero columns).

**⚠ REMAINING for symmetry:** the bit decomposition `a = XOR_{i<8} bit_i a · 2^i`
  (for `a<256`) and the bridge `clmul a b = dsum a b` (expand `a` via its bits,
  distribute over `_linear_a`), then `clmul a b = clmul b a` via `lemma_grid_swap`.
  Do NOT try to prove symmetry directly on `raw_mul`'s doubling recursion.

**Verified technique for the remaining bits (tested in isolation this session, to
land next):**
- `bits_xor a n = XOR_{i<n} bit_i(a)·2^i` recovers `a` for `a < 2^n`.  The bridge
  sum↔XOR is disjointness: `xor16 x (b·2^k) = x + b·2^k` for `x < 2^k, b ∈ {0,1}`,
  and the two fiddly helpers are `lemma_bit_low a k : bit a k = bit (a % 2^{k+1}) k`
  and `lemma_xor_disjoint_high x b k` (induction on k).  These are the bit-index
  lemmas where a session-fatigued `admit` was slipped in — prove each 0-admit in
  isolation, do NOT skip them.
- `clmul a b = dsum a b` chains `clmul`'s own set-bit form, the bit-decompose of
  `a`, and a reindex `(i,k)↔(i,j)`; `clmul`-sym then falls out of `lemma_grid_swap`.

**✅ SYMMETRY LANDED 0-admit.**  `lemma_clmul_sym a b : clmul a b = clmul b a` is proven at the
coeffcient level via index transposition.  The bit-decomposition tower and the
`clmul = dsum` bridge are all 0-admit under `fstar.exe --z3rlimit 500`.  Landed
lemmas (see the task list items 2a/2b/2c for the full list):
- **Bit decomposition (2a):** `bits_xor`/`bits_sum`, `lemma_bit_low`,
  `lemma_xor_disjoint`/`_high`, `lemma_bits_sum_mod`/`_recover`/`_bounded`,
  `lemma_bits_xor_eq_sum`/`lemma_bits_xor_recover`.
- **clmul = dsum (2b):** `lemma_pow2_pos_add`, `lemma_nat_xor_shl`/`lemma_xor16_shl`
  (shift-distributes-over-XOR), `shl_bits`, `lemma_shl_bits_eq_mul`/
  `lemma_mul_eq_shl_bits`, `fold_xor` + `lemma_fold_xor_scale`, `lemma_xor_scale2`,
  `clmul_grid`, `lemma_fold_col_clmul`/`lemma_col_g`, `lemma_pow2_eq_pow2_pos`,
  `lemma_xor_zero16`/`lemma_grid_t_clmul_bounded`, `lemma_clmul_go_grid_t`,
  then `lemma_clmul_dsum`.
- **Symmetry (2c):** `lemma_col_transpose`/`lemma_grid_t_transpose`/
  `lemma_grid_transpose`, `lemma_clmul_grid_swap`, `lemma_fold_row_ext`/
  `lemma_grid_ext` (fold extensionality), `lemma_dsum_sym`, then `lemma_clmul_sym`.

**⚠ GOTCHAS THAT COST A SESSION (record each, do NOT re-derive):**
1. **`pow2`/`pow2_pos` name duplication.**  Two structurally-identical
   `let rec pow2` / `let rec pow2_pos` are NOT unified by SMT (`pow2 5` and
   `pow2_pos 5` normalize to the same numeral, but symbolic `pow2 k` vs
   `pow2_pos k` are distinct).  Every mixed use needs a bridge
   `lemma_pow2_eq_pow2_pos k : pow2 k = pow2_pos k` (induction), and applies it
   before the SMT goal that mixes them.  Prefer ONE name in new code.
2. **Fold recursion ORDER mismatch.**  `fold_xor f n` recurses `f (n-1) ⊕ fold f (n-1)`,
   while `shl_bits` recurses `fold ⊕ term` — same result, different operand
   ORDER.  SMT will NOT match them; bridge with `lemma_xor_comm` (induction),
   don't `assert` the literal equality of two differently-ordered recursive folds.
3. **Scaling a bit out of an XOR-fold needs a BOOLEAN case-split.**
   `XOR_i (b · f i) = b · XOR_i f i` for `b ∈ {0,1}` is `lemma_xor_scale2` /
   `lemma_fold_xor_scale` (case on `b=0`/`b=1` via `lemma_xor_00`).  AND factor the
   bit FIRST + PARENTHESISE it in the grid definition
   (`clmul_grid a b i j = bit b j * (bit a i * pow2_pos (i+j))`, not
   `bit a i * bit b j * …`) or the pointwise lambda will NOT delta-reduce against
   the fold body — nat `*` is left-assoc and SMT won't reassociate `(bc·x)·y` to
   `bc·(x·y)` inside a lambda.
4. **Pointwise function equality across distinct lambdas does NOT delta-reduce.**
   `grid_sum (λ i j. f j i)` vs `grid_sum (λ i j. g i j)` are unequal to SMT even
   when `f j i = g i j` pointwise.  Use `FStar.Classical.forall_intro_2 (lemma_swap a b)`
   to forge the `forall i j. …` hypothesis, then a fold-EXTENSIONALITY lemma
   (`lemma_fold_row_ext` / `lemma_grid_ext` → `lemma_grid_transpose`) — NOT a bare
   `assert` of the lambda equality.  (`lemma_grid_sum_ext` naively deleted: it
   inducts on the WRONG axis of `grid_sum f n m = grid f m n` — `grid f m n` recurses
   on `n`, not `m`.)
5. **`lemma_xor_zero16 x : xor16 0 x = x` needs `x < 2^16`** — carry the bound via
   `lemma_xor_bounded`/`lemma_grid_t_clmul_bounded`; a bare `xor16 0 X = X` for
   symbolic `X` does not discharge (unlike `X ⊕ 0 = X`, which is `lemma_xor_zero X 16`).
   Watch the operand ORDER: the 0 is on the LEFT in `xor16 0 X`.

**NEXT (the only genuinely hard fact left): item 4 `lemma_reduce_hom` — see**
the polynomial-substitution rewrite plan.  The bit-indexed
`reduce_from` fold is still the §83 wall (unfolding `reduce_from c 14` for
symbolic `c` spins); REWRITE `reduce` as a monomial-list substitution `x⁸ ↦
x⁴+x³+x²+1`, not a bit-position case-fold.

**✅ ITEM 4a LANDED 0-admit (2026-10-07, the package) — the ADDITIVITY
half of the reduce hom is CRACKED via polynomial substitution.**  The bit-indexed
`reduce_from` descending fold was the §83 wall because unfolding it for symbolic
`c = xor16 x y` spins SMT.  The fix is EXACTLY the plan: define `reduce` as a
BIT-LINEAR map, not a descending case-fold.

- **`subst c = xor16 (bits_xor c 8) (subst_hi c 8)`** — one round of the
  quotient substitution `x⁸ ↦ x⁴+x³+x²+1` (= `n_sub = 0x1D`, the non-leading
  part of 0x11D).  `bits_xor c 8` keeps the low byte; `subst_hi c 8 =
  XOR_{j<8} bit_{8+j}(c) · (2^j·0x1D)` substitutes the high half.  Each half
  is an XOR-fold of bit-scaled monomials, hence LINEAR.
- **`reduce_sub = subst ∘ subst`** (two rounds drop degree 15→11→7).
- **Additivity proofs** (all 0-admit, `--z3rlimit 500`):
  `lemma_bit_xor_scale` (two-term `xor16 (bit x k·cst)(bit y k·cst) = (bit x k + bit y k)%2·cst`,
  a Boolean case-split on the two bits — SAME select-atom trick as §83),
  then `lemma_subst_hi_xor` / `lemma_bits_xor_xor` (the fold distributes over
  XOR via `lemma_nat_xor_bit` + `lemma_bit_xor_scale` + `lemma_xor16_middle`),
  then `lemma_subst_xor`, then **`lemma_reduce_sub_xor : reduce_sub (xor16 x y) =
  xor16 (reduce_sub x)(reduce_sub y)`** — THE additivity of the reduction.
- **Bounds/correctness** (0-admit): `lemma_subst_hi_bound(_tight)` /
  `lemma_subst_bound` (subst c < 2^12) / `lemma_subst_lt256` (c<2^12 ⟹ subst c < 2^8)
  / `lemma_reduce_sub_bounded` (reduce_sub c < 256) / `lemma_subst_id` +
  `lemma_subst_hi_zero` + `lemma_reduce_sub_id` (reduce_sub c = c for c < 256).

**KEY GOTCHAS (each cost real time, do NOT re-derive):**
1. **`M` (single uppercase) and `by` are RESERVED identifiers in F*.**
   `(x y k M: nat)` → syntax error; `let by = ...` → syntax error (tactic `by`).
   Use `cst`/`bxv`/`byv`. (Uppercase single letters are effect/meta identifiers.)
2. **`FStar.Math.Lemmas.pow2` is `Prims.pow2`, a THIRD power-of-2** distinct from
   GF256's `let rec pow2` and `pow2_pos`.  `lemma_div_lt c k k`'s precondition
   `c < pow2 k` does NOT unify with `c < pow2_pos k`; instead use
   `FStar.Math.Lemmas.small_div c (pow2_pos k)` (gives `c/2^k = 0` directly).
3. **XOR fold operand-order** still bites (`subst_hi` recurses `fold XOR term`);
   bridge with `lemma_xor16_middle` not a bare `assert` (same as §83 fold order).
4. **The `pow2`/`pow2_pos` names still collide throughout the bounds** — use
   `lemma_pow2_eq_pow2_pos k` + `assert_norm (pow2 8 = 256)` to bridge, and
   keep `ensures` on the SAME one (`pow2 8` vs `pow2_pos 8`) that the next
   lemma's `requires` uses, else the IH won't thread.
5. **`lemma_xor_zero a bits` needs `a < pow2 bits` — and for a LITERAL `a` like
   `29`, `29 < pow2 16` does NOT discharge unless you `assert_norm (pow2 16 =
   65536)` first.**  Hit while landing `lemma_subst_hi_double`/`lemma_reduce_sub_double`:
   calling `lemma_xor_zero 29 16`: failed with `Failed to prove: 29 <
   pow2 16` because `pow2 16` was not normalized.  Add the `assert_norm` in the
   lemma body before the call.  (Same applies to `n_sub < pow2 16` via
   `assert_norm (n_sub = 29)`.)

**NEXT (item 4b + field assembly):** the MULTIPLICATIVE half
`reduce_sub (clmul x y) = reduce_sub (clmul x (reduce_sub y))` + the bridge
`gf_mul_go p a b = xor8 p (reduce_sub (clmul a b))` (= the reduction-commutes-
with-accumulation fact: `red`-per-step == reduce-at-end) are the remaining hard
facts.  With additivity + clmul_sym + clmul bilinearity landed, comm and distrib
fall out of the bridge + `lemma_xor_16_eq_8`; assoc/inverse/exp-log need the
multiplicative hom.

**📋 NEXT-SESSION PLAN (locked after item 4a landed; revised after step 1):**
in EXACT order, each 0-admit under the dev-loop guard `fstar.exe --z3rlimit 500`
(NO `admit()` in scratch):

1. **✅ `lemma_reduce_sub_double a : reduce_sub (2*a) = red a`** for `a < 256` —
 **LANDED 0-admit (the package, 2026-10-08).** The `a < 128` branch
   is `lemma_subst_id (2a)` + `lemma_reduce_sub_id`; the `a >= 128` branch uses a
   new helper `lemma_subst_hi_double a m : subst_hi (2a) m = n_sub`
   (128 <= a < 256, 1 <= m <= 8).  PROOF SHAPE (verified): doubling a byte toggles
   bit 7 → bit 8 (so `2a` has bit 8 set, bits 9..15 clear), so the XOR-fold
   collapses to the sole `bit 8 = 1` term `1·(2^0·0x1D)`.  Induct on `m`; at each
   `j = m-1 >= 1` step use `lemma_bit_zero c (8+j)` (needs `c < pow2_pos (8+j)`,
   from `c < 512 = pow2_pos 9 <= pow2_pos (8+j)` via `lemma_pow2_pos_mono 9 (8+j)`);
   the `m = 1` base needs `assert_norm (pow2 16 = 65536)` to discharge the
   `lemma_xor_zero 29 16` width bound (`29 < pow2 16`).  Then `bits_xor (2a) 8 =
   (2a)%256` (via `lemma_bits_xor_eq_sum` + `lemma_bits_sum_mod`) → low byte `lo` →
   `xor16 lo 29 = xor8 lo 29` (`lemma_xor_16_eq_8`) → already-reduced byte; `red a =
   xor8 (2a) 0x11D = xor8 lo 29` via `lemma_xor_trunc_both 8 lo 29`.
2. **⛔ The bridge `gf_mul_go p a b = xor8 p (reduce_sub (raw_mul a b))` is NOT
   structurally free — it NEEDS the DOUBLING-COMMUTATION (a fragment of 4b).**
   The naive "identical bodies except `red a` vs `a*2`" induction stalls: its step
   obligation `reduce_sub (raw_mul_go p' (2a) (b/2)) = xor8 p' (reduce_sub (raw_mul_go 0
   (reduce_sub (2a)) (b/2)))` needs `reduce_sub (2x) = reduce_sub (2·reduce_sub x)`
   for `2x < 2^16`.  Since `clmul x 2 = 2x` and `reduce_sub 2 = 2`, that is EXACTLY
   the `y = 2` case of the multiplicative hom 4b
   `reduce_sub (clmul x y) = reduce_sub (clmul x (reduce_sub y))`.
   **ACTION: prove the doubling-commutation atom FIRST (it is both the bridge's
   unblocker and 4b's crux), then the bridge is a clean induction on `b` via
   `lemma_gf_mul_go_linear` + `lemma_reduce_sub_double`.**
3. **`raw_mul a b = clmul a b`** (or prove comm/distrib on whichever side is easier
   first) — the Russian-peasant vs position-indexed equivalence.
4. **Assembly — comm + distrib (NO multiplicativity needed):**
   `lemma_gf_mul_comm a b` = bridge + `lemma_clmul_sym`; `lemma_gf_mul_distrib`
   = bridge + clmul bilinearity (`lemma_raw_mul_go_bilinear`) + `lemma_reduce_sub_xor`
   + `lemma_xor_16_eq_8`.  Both are FREE once the bridge lands.
5. **Multiplicative hom (4b)** `reduce_sub (clmul x y) = reduce_sub (clmul x (reduce_sub y))`
   → `lemma_gf_mul_assoc` (the genuinely hard half, chains clmul associativity +
   the hom).  **Its collapsing sub-case `reduce_sub (2x) = reduce_sub (2·reduce_sub x)`
   is the atom from step 2 — land it there and reuse it here.**
6. **Inverse (6.5)** `FStar.Math.Fermat.fermat_alt` + order-255 cyclicity;
   **exp/log (6.6)** 255-element group consistency.  Then 6.8 (0-admit green) +
   Phase 12 (rewire the stale `default.nix`/`Makefile`).

**⭐ DOUBLING-COMMUTATION ATOM (the next unblocker, NOT YET TRIED — do not
overclaim):** `reduce_sub (2x) = reduce_sub (2·reduce_sub x)` for `2x < 2^16`
(i.e. `x < 2^15`).  Equivalently at the byte level, for the 8 doubling terms of
`raw_mul`/`gf_mul_go`: `red^k a = reduce_sub (2^k a)` for `k <= 7`, `a < 256`
(`2^k a < 2^16` throughout, so each term is in `reduce_sub`'s `<2^16` domain).
Candidate route: `reduce_sub (2x)` vs `reduce_sub (2·reduce_sub x)` — write
`2x = 2·(2^k a) = 2^{k+1} a` and use `lemma_reduce_sub_double` at the INNER level
plus `reduce_sub` idempotence (`lemma_reduce_sub_id`, since `reduce_sub x < 256`).
STOP-and-record if the `2x` (unreduced) vs `2·reduce_sub x` (reduced) argument
mismatch will not thread; do NOT leave an `admit()`.

**✅ CONFIRMED (2026-10-10): the `x < 256` half of the doubling-commutation is
already provable from landed lemmas — no new atom needed.**
`reduce_sub (2x) = reduce_sub (2·reduce_sub x)` for a BYTE `x` (`x < 256`) closes
with `lemma_reduce_sub_id x` (gives `reduce_sub x = x`, the RHS argument is `2x`)
+ `lemma_reduce_sub_double x` (gives `reduce_sub (2x) = red x`).  The genuinely
hard half remains `256 <= x < 2^15` (the general 16-bit operand): `2x` is a SHIFT
(not an XOR-fold), so `lemma_reduce_sub_xor` (additivity) alone does NOT reach it
— `2x` must be decomposed over `bits_xor`/`bits_sum` (the landed bit-decomposition
`lemma_bits_xor_recover`/`lemma_bits_sum_recover`), then `subst`/`subst_hi` commuted
with the shift via `lemma_xor16_double_gen` (doubling-distributes-over-XOR).
This is the second-session substantive proof, not a one-liner.

**✅ Bucket B DONE 2026-10-10 (0-admit,
the package):** all RFC-vector-independence lemmas, the
`select_best_mask` wiring, and the full scaffold — again, no field-law
lemmas.  The field laws (this §82/§83 tower) remain Bucket A and are UNCHANGED by
Bucket B: the next atom is still the doubling-commutation `reduce_sub (2x) =
reduce_sub (2·reduce_sub x)` (general `x < 2^15`), then the bridge, then comm/distrib
(free), then the multiplicative hom → assoc, then Fermat inverse + exp/log.

**✅ LANDED (2026-10-10, the package): field-doubling (`red`) is
GF(2)-linear — `lemma_red_xor a b : red (xor8 a b) = xor8 (red a) (red b)`** for
bytes, plus `lemma_xor16_double_of_xor8 a b : xor16 (2a) (2b) = 2 · xor8 a b` (via
`lemma_nat_xor_double a b 16` + `lemma_xor_pad a b 8 7`).  `red` = multiply by the
generator alpha = 0x02, so its linearity is the additivity of the generator; proved
by chaining `lemma_reduce_sub_double (xor8 a b)` (byte case) + `lemma_reduce_sub_xor
(2a) (2b)` (additivity) + `lemma_xor_16_eq_8 (red a) (red b)` through the widening
lemma.  This is the component that lets field-doubling commute through the
bit-decomposition XOR-fold.

**⭐ KEY REDUCTION (2026-10-10): the general doubling-commutation** `reduce_sub (2x)
= red (reduce_sub x)` for `x < 2^15` **reduces EXACTLY to monomial doubling.**  Both
sides become XOR-folds over the monomial basis: `x = bits_xor x 15` (recover) gives
`reduce_sub (2x) = XOR_i bit_i x · reduce_sub (2^{i+1})` (= `XOR_i bit_i x · mono (i+1)`)
via additivity + scalar-out (`reduce_sub (b·c) = b·reduce_sub c`, scratch-proven), and
`red (reduce_sub x) = XOR_i bit_i x · red (reduce_sub (2^i))` (= `XOR_i bit_i x · red (mono i)`)
via the just-landed `lemma_red_xor`.  So the whole thing is the single monomial fact
**`mono (j+1) = red (mono j)`** (`mono j = reduce_sub (2^j)`).  `j<8` = `lemma_reduce_sub_double`;
the hard `8 <= j <= 14` case needs `subst (2^j) = 2^{j-8}·n_sub`.

**✅ MONOMIAL ATOMS LANDED 0-admit (2026-10-10, the package):** the
`subst (2^j) = 2^{j-8}·n_sub` decomposition is now COMMITTED, not scratch —
- `lemma_bit_pow2` / `_self` / `_lt` / `_gt`: `bit (2^j) i = 1` iff `i = j`.  The
  `i < j` case (`2^j / 2^i = 2^{j-i}` even) needs **`FStar.Math.Lemmas.cancel_mul_div
  (pow2_pos (j-i)) (pow2_pos i)`** — NOT `division_multiplication_lemma` (that lemma is
  `(a, b, c) -> (a/b)/c`, three args, and calling it with two SPINS SMT).  Combine with
  `lemma_mod_mul_distr_l 2 (pow2_pos (j-i-1)) 2` to close `2^{j-i} % 2 = 0`.  The `i > j`
  case is `small_div` but needs `lemma_pow2_pos_mono (j+1) i` FIRST (SMT will not infer
  `pow2_pos j < pow2_pos i` from `i > j`).
- `lemma_bits_xor_powj_zero`: `bits_xor (2^j) 8 = 0` (induct on `n`, each term `bit (2^j) i = 0`).
- `lemma_subst_hi_powj` (+ lo/hi induction): `subst_hi (2^j) 8 = 2^{j-8}·n_sub` — the
  lone bit `8+j` folds to one term; the `m <= j-8` branch is all-zero (XOR of zeros),
  the `m > j-8` branch carries the single `2^{j-8}·n_sub` with `lemma_xor_zero16`/`_r`
  discharging the trailing zero terms.
- `lemma_subst_powj`: `subst (2^j) = 2^{j-8}·n_sub`.
- support: `lemma_xor_zero16_r x : xor16 x 0 = x`, `lemma_powj_nsub_bound`
  (`2^{j-8}·n_sub < 2^16`, max `2^6·29 = 1856`).

**✅ MONOMIAL-DOUBLING LANDED 0-admit (the package, 2026-10-10).**
`lemma_monomial_double j : mono (j+1) = red (mono j)` for `j <= 14`, where
`mono j = reduce_sub (pow2_pos j)`.  The hard band `8 <= j <= 14` collapses (exactly as
characterized above) to `subst (2v) = red (subst v)` for `v = 2^k·n_sub`, `k in [0,6]`,
and is discharged by a **7-way `assert_norm` band** (the plan's sanctioned
sound-finite-field fallback: 7 explicit GF(256) elements, NOT a 2^16 fold — sound
because GF(256) is finite).  The `j < 8` band is SYMBOLIC (`lemma_reduce_sub_double` +
`lemma_reduce_sub_id`).  Also landed: `lemma_subst_double_byte a : subst (2a) = red a`
(the single-round cousin of `lemma_reduce_sub_double` — subst (2a) is already reduced).

**⭐ KEY GOTCHA (cost a multi-minute spin, RECORD IT):** a finite-case band
`match j with 8 -> ... | _ -> assert_norm (...)` whose `requires` is the **RANGE**
`j >= 8 /\ j <= 14` makes SMT spin INDEFINITELY (it must reason about a symbolic `j`
in a range alongside the per-branch literal exclusions).  The `requires` must be the
**EXACT DISJUNCTION** `j = 8 \/ j = 9 \/ ... \/ j = 14` — then the whole 7-way band
discharges in <1s.  (The caller `j <= 14` discharges the disjunction for free.)

**⭐ SCALAR-OUT ATOMS LANDED:** `lemma_subst_scale`,
`lemma_reduce_sub_scale`, `lemma_red_scale` — a bit `b ∈ {0,1}` factors out of each
map: `subst (b·c) = b·subst c`, `reduce_sub (b·c) = b·reduce_sub c`, `red (b·m) = b·red m`.
Proof is a Boolean case split (`b=0`: `subst 0 = 0` via `lemma_subst_id 0`; `b=1`:
identity).  These are the Boolean-select facts the doubling-commutation needs to
commute the reduction through the bit-decomposition XOR-fold.

**⛔ DOUBLING-COMMUTATION (step 2, NOT yet landed) — fold-level WALLS found 2026-10-10
(scratch, do NOT re-grind):** all its ATOMS are now landed (`lemma_reduce_sub_xor`,
`lemma_red_xor`, `lemma_xor16_double_gen`, the scalar-outs, `lemma_monomial_double`);
the remaining work is the FOLD-LEVEL additivity `reduce_sub (fold_xor f n) = fold_xor
(fun i -> reduce_sub (f i)) n`.  Verified standalone (clean, <1s) WITH the 4 bound
preconditions `n<=15 /\ forall i<n. f i<2^16 /\ forall m<=n. fold_xor f m<2^16 /\
forall m<=n. fold_xor (fun i->reduce_sub (f i)) m<2^16`.  **BUT discharging those
`forall` bound preconditions SPINS** (both via nested-aux `FStar.Classical.forall_intro
+ move_requires`, AND via a specialized no-forall fold-additivity).  ⇒ The fix is to
AVOID `forall` preconditions: carry a CONCRETE accumulator invariant (mirror
`lemma_raw_mul_go_bilinear`, which carries the CLOSED `a*c<2^15`, NOT a forall) —
e.g. an accumulator fold with the invariant `acc < 2^16`.  Do NOT fall back to
`assert_norm` here (x ranges over 32768 values, infeasible — unlike the 7-band).
Also verified clean: `lemma_fold_xor_bounded` (fold of `<2^16` terms is `<2^16`),
`lemma_bits_xor_eq_fold` (`bits_xor a n = fold_xor (fun i->bit a i·2^i) n`).

## 84. Reversed-Accumulator Decoder Roundtrip — the `rev_involutive`/`append_l_cons`/`append_assoc`/`rev_rev'` Bridge

> **⚠ SCOPE-REVISED (2026-10-04): the "no generic codec roundtrip" framing is
> WRONG — see §60b and §60 "⚠ CRACKED".**  A 1D predicate-RUN (`satisfy_many1 f`)
> IS a generic 0-admit `codec` (§60b), AND the 2D delimiter-content
> (`take_until`) is ALSO now a generic 0-admit `codec (list byte)` (§60 "⚠ CRACKED",
> the package — the obstacle was a missing INVARIANT, delimiter-overlap-
> freedom `no_overlap_delim`, not an uncracked induction).  Neither is
> per-instantiation.  A hand-written list scanner is a **Mandate 22 violation** —
> use `satisfy_many1` (1D run) or `take_until` (delimiter-terminated run), do NOT
> bypass the codec layer.  The `rev`/`append_l_cons` bridge below is retained as
> an *internal* recipe (what a codec's `.dec` does internally), NOT as a license
> to hand-roll a scanner in a consumer package.

**Verified (0-admit, 2026-10-04).** A variable-length
*dotted-list* decoder (e.g. DNS `label ('.' label)*`, MIME `type "/" subtype`) that
scans a run of chars with a **reversed accumulator** (prepending each byte, the
natural `match bs with b::rest -> go rest (b::cur)` shape) produces `cur == rev run`.
Proving `decode (encode d) == d` then hits the §14 append-opacity wall twice:
once in the encoder (`lbl.label_bytes @ (dot :: …)`) and once in the decoder's
`rev`.  The bridge that closes it is a FOUR-LEMMA chain, in this order:

```fstar
(* claim: decode_domain_go (run @ more) cur [] == decode_domain_go more (rev run @ cur) [] *)
let rec lemma_decode_go_run (run more cur: list byte) : Lemma
  (requires List.Tot.for_all is_label_char run)
  (ensures decode_domain_go (run @ more) cur [] == decode_domain_go more (List.Tot.rev run @ cur) [])
  (decreases run)
  = match run with
    | [] -> ()
    | b :: rest ->
      lemma_decode_go_run rest more (b :: cur);
      FStar.List.Tot.Properties.rev_rev' (b :: rest);          (* rev == rev'  *)
      FStar.List.Tot.Properties.rev_rev' rest;                 (* rev rest == rev' rest *)
      FStar.List.Tot.Properties.append_assoc (List.Tot.rev rest) [b] cur;
      FStar.List.Tot.Properties.append_l_cons b cur (List.Tot.rev rest);
      ()
```

**The four facts, and WHY each is needed:**

1. `rev (b::rest) = rev rest @ [b]` is *definitional* via `rev'` (`rev' (hd::tl) =
   rev' tl @ [hd]`), but SMT does NOT unfold `rev` — so call `rev_rev' (b::rest)`
   to expose `rev == rev'`.
2. The IH fires on `(rest, more, b::cur)`, giving `… == decode_domain_go more
   (rev rest @ (b::cur)) []`.  Its RHS uses `rev rest`, but the goal (after
   exposing `rev'`) says `rev' rest` — so call `rev_rev' rest` to flip `rev' rest`
   back to `rev rest`.
3. The goal RHS is `rev (b::rest) @ cur` = `(rev' rest @ [b]) @ cur`; the IH RHS
   is `rev rest @ (b::cur)`.  `append_assoc (rev rest) [b] cur` regroups
   `(rev rest @ [b]) @ cur == rev rest @ ([b] @ cur)`.
4. `[b] @ cur == b :: cur` is definitional, but the *argument order* matters:
   `append_l_cons hd tl l : l @ (hd::tl) == (l @ [hd]) @ tl` — pass `append_l_cons
   b cur (rev rest)` (params are `hd tl l`, NOT `l hd tl`; getting this backwards
   is Error 189, "got byte, expected list").

Then the single-label case closes with `rev_involutive lbl.label_bytes` (to fold
`rev (rev …)` back to the label bytes) + `rev_length` (to discharge the `<= 63`
guard through `rev`) + `append_l_nil` (to drop `rev run @ []`).

**Key gotchas:**

- The IH *must* thread `cur` (generalize over the accumulator), or the `b::rest`
  case changes `cur` from `[]` to `[b]` and the IH on `cur=[]` won't match.  The
  general statement is `decode_domain_go (run @ more) cur [] == decode_domain_go
  more (rev run @ cur) []` — instantiate with `cur=[]` at the top-level lemma.
- This is the *only* clean route when the accumulator genuinely must be reversed
  (a dynamic delimiter split); §72 point (1)'s "prefer a forward accumulator" is
  the better choice when you control the transform (fixed-width look-backs), but
  a delimiter-boundary scan (a `.`, a `-->`) reverses its accumulator.  NOTE this
  recipe is the INTERNAL mechanism of a delimiter `codec`'s `.dec` (§60/§60b) —
  NOT a consumer-package scanner (Mandate 22).
- Concrete *multi-label* vectors (e.g. `example.com`, 11 bytes) still won't
  SMT-unfold; use `assert_norm` on the closed byte list ([fstar-lang §12](../fstar-lang/SKILL.md)),
  NOT a general induction over the label list.

## 85. `sep_by1` (variable-length separator interleave) — TWO walls, and neither is a dodge

**Session 2026-10-05.** Mandate 22 ("no bespoke parser outside [the facade module]")
exposed that DNS's dotted form `label ('.' label)*` and any `type "/" subtype`
interleave need a **separator-fold combinator** that the codec library lacked.
`count n c` writes `n` elements back-to-back with NO separator; `take_until`
(with §60's cracked invariant) is delimiter-*TERMINATED*.  Neither expresses
"elements separated BY a byte" (dot is a *separator*, not a terminator).

The correct fix is a new `sep_by1 (c: codec a) (sep: codec unit) (max: nat)
: codec (list a)` — `enc [x1..xn] = c.enc x1 ++ sep.enc () ++ … ++ c.enc xn`.
Two independent walls were hit writing it; both are real, and NEITHER was
solved by a consumer-package bypass.

### Wall 1 — recursive-decoder termination on `decreases (Seq.length s)` does NOT terminate

```fstar
let rec sep_by1_dec c sep (s) (decreases (Seq.length s)) =
  ... sep_by1_dec c sep (Seq.slice tail ns (Seq.length tail)) ...
```

F* rejects this: the recursive call's argument is `Seq.slice tail ns (|tail|)`
of length `|s| − n1 − ns`, and the termination checker cannot prove
`n1 + ns ≥ 1` for an *arbitrary* element `c` (a `pure`/`encode_empty` codec
consumes 0).  `count_dec_list` dodges it with `decreases m` (a nat counter), not
a Seq length.  **The fix is a fuel parameter** (`decreases fuel`, decrement by 1
each recursion) — the SAME recipe as `digits_to_int_decode_go` (§ … `k : nat`
fuel) and the XML element decoder (§47 path (b)): thread a `max : nat` through
`dec`, fold it into `wfcv` (`List.length vs ≤ max`), and use
`sep_by1_dec c sep (max−1) …` for the recursive separator-pair step.  Fuel makes
termination *syntactic*; correctness (fuel ≥ #elements) is a separate `wfcv`
obligation discharged at the call site (DNS labels are ≤ 127 by RFC 1035).

### Wall 2 — concrete vectors do NOT reduce through a `product`/`map_`-composed codec

For MIME `mime_bytes_codec = map_ … (product (product token (byte_val 0x2Fuy))
token)`, NEITHER `enc` nor `dec` reduces under SMT/`--fuel`/`assert_norm`:

- `dec` goes `map_.dec → product.dec → satisfy_run_dec → satisfy_run_scan`; the
  `Inr (v,n1) → Seq.slice → sep.dec → Seq.slice` chain is opaque.  `--fuel 4
  --ifuel 2` does NOT help (the opacity is the `product`/`map_` indirection, not
  fuel on `let rec`).
- `enc` reduces to `seq_to_list (seq_of_list [t] ++ Seq.create 1 0x2Fuy ++
  seq_of_list [s])`, but `assert_norm` will NOT finish `Seq.append`/`Seq.create`/
  `seq_to_list` back to a literal list — `Seq` is abstract, and the normalizer
  doesn't unfold its representation.

**The paying pattern (0-admit, nix-GREEN):**

1. Prove encode-correctness of the COMPOSED codec with `Seq.lemma_eq_intro
   (codec.enc mb) (seq_of_list [expected…])` — pointwise `Seq` equality reduces
   both sides WITHOUT unfolding `Seq.append`.
2. Prove decode-correctness via the GENERIC `sep_by1_roundtrip`/`.roundtrip`
   (induction over the list), stated at the **Seq level** (`codec.dec (enc v ++
   empty) == Inr (v, |enc v|)`) — mirroring `lemma_label_codec_roundtrip`'s
   `Seq.append … Seq.empty` form, NOT a bare `enc v` (avoid the append-nil bridge).
3. The reverse-inverse bridge `seq_of_list (seq_to_list s) == s` is
   `lemma_seq_list_bij`; list length == Seq length comes from
   `lemma_seq_of_list_length` applied to `seq_to_list (enc v)` combined with
   `lemma_seq_list_bij (enc v)` — assert `Seq.length enc == List.length (seq_to_list enc)`
   explicitly.
4. Decode reject-cases (empty type/subtype) are `wfcv`-falsity lemmas, NOT
   `dec == None` lemmas: `match codec.wfcv {…} with true -> False | false -> True`
   reduces (it is a `bool` conjunction), while `dec [bad bytes] == None` does not.

### The process lesson (write this down, stop repeating it)

The failure mode across §60 → §84 → §85 was: *land a combinator/consumer, claim
"done", hit a real wall, then silently work around it with a per-package bespoke
scanner instead of either (a) finishing the foundation or (b) recording the wall
as an explicit OPEN with the honest scope.*  The fix is enforced now:

- A `codec`-layer combinator is NOT "done" until it has a 0-admit generic
  `.roundtrip` under the nix build (`--z3rlimit 120`), not the LSP (`fstar.exe
  --lsp` is looser, §47/§52).
- A consumer package is NOT "done" until `grep` for the bespoke scanner names is
  EMPTY **and** its roundtrip goes through the codec's `.roundtrip`, not a
  re-proven list-level `let rec`.
- When a wall is hit, STOP; record it (fuel/termination, or Seq-reduction) HERE
  with the exact failing shape and the NEXT concrete experiment — do NOT emit a
  bypass.  The `sep_by1` fuel fix (Wall 1) + `Seq.lemma_eq_intro` (Wall 2) recipe
  above is the 0-admit route for `(element sep)* element` interleaves (DNS dotted
  names, MIME/was already closed via `product`+`map_`, PATH/CSV/etc.).

### ✅ LANDED 2026-10-07 (0-admit, `make check` GREEN) — two MORE bugs beyond the §85 walls

`sep_by1` is now a genuine `codec (list a)` in the package; DNS
was rewritten over it (`domain_codec = sep_by1 label_codec (byte_val 0x2Euy)
127`, bespoke scanners deleted).  Writing it surfaced TWO proof bugs NOT in the
original §85 recipe; both are real and now recorded:

1. **The separator's own `wfcv`/`wfcv_prop`/`rest_cond` MUST be carried into
   `sep_by1_wfcv`/`wfcv_prop`/`rest_cond`.**  The roundtrip's `v :: tl` branch
   calls `sep.roundtrip () (enc_tl ++ r)`, whose `requires` is `sep.wfcv () /\
   sep.wfcv_prop () /\ sep.rest_cond () (enc_tl ++ r)`.  If `sep_by1_wfcv` only
   requires `count_wfcv_list c vs` (the elements), the SMT cannot discharge
   `sep.wfcv ()` — Error 19 "Failed to prove: sep.wfcv ()".  FIX: fold
   `sep.wfcv () /\ sep.wfcv_prop ()` into `sep_by1_wfcv`/`sep_by1_wfcv_prop`,
   and `sep.rest_cond () (sep_by1_enc c sep tl ++ r) /\ sep.wfcv () /\
   sep.wfcv_prop ()` into the non-final branch of `sep_by1_rest_cond`.
2. **`sep.enc ()` must be NON-EMPTY, and the trailing suffix `r` must be EMPTY.**
   The greedy decoder's stop branch is `if Seq.length (slice s n1) = 0 then
   Inr ([v], n1)`.  For the single-element (`tl = []`) roundtrip to reduce, the
   suffix `r` must be empty (`slice (enc v ++ r) |enc v| = r` needs `r = []` to
   be `[]` and hit the stop); for the `v :: tl` case, `rest = sep.enc () ++ …`
   must be NON-empty (else the `if` wrongly stops before the separator).  FIX:
   add `Seq.length (sep.enc ()) > 0` to `sep_by1_wfcv` and `Seq.length r = 0` to
   the final-element branch of `sep_by1_rest_cond`.  (For DNS `byte_val 0x2Euy`
   both hold definitionally; for a `pure ()` separator, `sep.enc ()` is EMPTY and
   `sep_by1` is WRONG — callers must not pass a zero-width separator.)
3. **The roundtrip body needs `Seq.append_empty_r` + `lemma_seq_list_bij` to
   bridge the consumer wrapper** (`encode_domain d = seq_to_list (enc d.labels)`
   vs `decode_domain`'s `seq_of_list (… )`): `dec (seq_of_list (seq_to_list
   enc)) = dec enc = dec (enc ++ empty)` via `lemma_seq_list_bij enc` +
   `Seq.append_empty_r enc` + `lemma_seq_of_list_length`.

Also, the roundtrip's `requires` is cleanest stated as the codec's OWN fields
(`domain_codec.wfcv ls /\ .wfcv_prop ls /\ .rest_cond ls Seq.empty`) — make the
friendly `domain_wfcv` a DEFINITIONAL alias to `domain_codec.wfcv` (not an
independent mirror), so no bridge lemma is needed; concrete DECODE vectors must
be re-pointed at ENCODE (`Seq.lemma_eq_intro`) + reject (`wfcv`-falsity), never
`assert_norm` on `.dec` (Wall 2).

## 86. `sep_by1_opt_trailing` — the FQ/non-FQ form is ONE codec, not an `alt`

**Session 2026-10-08 (supersedes the earlier §86 draft that called this a
"wall").**  DNS's `fully_qualified` flag = "does the dotted text end in a dot?".
The non-FQ form is `label ('.' label)*` (separator BETWEEN only); the FQ form is
`label ('.' label)* '.'` (trailing dot after the last label).

### The wrong (dead-end) approach: `alt` between two codecs

Naïvely build TWO codecs (`sep_by1` = non-FQ, `sep_by1_trailing` = FQ) and have
one `decode_domain` try one then the other.  The roundtrip then needs a
CROSS-CODEC rejection fact ("codec A's decoder returns `Inl`/`n < |enc|` on
codec B's encoding"), which is an induction over two interacting recursive
decoders AND is not even generically TRUE (a `pure ()` separator accepts empty,
so the trailing decoder whole-consumes a non-trailing encoding).  Do NOT go
this route.

### The correct approach: ONE codec carrying the flag in its VALUE

`sep_by1_opt_trailing (c) (sep) (max) : codec (list a & bool)` — the decoder
greedily reads `(element sep)* element` and, at the terminal position, PEEKS
for a trailing separator: present → `([v], true)`, absent/end → `([v], false)`.
The `bool` is the `fully_qualified` flag, carried in the value so the roundtrip
is a SINGLE positive induction (no cross-codec reasoning).  `map_` it onto
`domain_name` (`(labels, trailing) ↦ { labels; fully_qualified = trailing }`).

Two things that made the roundtrip prove (both are REAL, neither a dodge):

1. **Case-split `trailing` at the TOP of the roundtrip body, then recurse on
   `vs`.**  The `ensures` references `sep_by1_opt_trailing_enc c sep (fst x)
   (snd x)` with SYMBOLIC `snd x`, so the encoder's `if trailing` does NOT
   reduce in the post-condition unless the body has concrete `if trailing`
   branches (each branch makes `snd x = true/false` and the encoder reduces to
   `sep_by1_trailing_enc`/`sep_by1_enc`).  In each branch the recursive step's
   `enc_tl` must be the CONCRETE tail encoder (`sep_by1_trailing_enc tl` or
   `sep_by1_enc tl`), not the `if`-wrapper.
2. **The optional-trailing decoder's terminal check needs elements to encode
   NON-EMPTY.**  Deciding "is there a trailing separator?" = checking whether
   the post-last-element remainder is empty vs. a separator.  An empty element
   encoding (`pure ()`) makes an absent trailing separator indistinguishable
   from an empty final element.  Fold `count_nonempty_enc c vs` into `wfcv` and
   prove `|sep_by1_enc c sep vs| > 0` via `lemma_sep_by1_enc_nonempty` (induction,
   `Seq.lemma_len_append`).  DNS labels are 1..63 octets, so this holds.

### Key gotchas

- `sep_by1_*_wfcv` is a `bool` — never fold `sep.wfcv_prop ()` (a `prop`) into it
  (Error 34 `Tot`/`GTot`); `wfcv_prop` goes only in the `_wfcv_prop` companion.
- The decoder reconstructs the list+flag via `Inr ((v :: tl_list, tl_trailing),
  …)` — pattern-match the recursion result as `Inr ((tl_list, tl_trailing), n2)`
  (NOT `fst tl`/`snd tl`) so the tuple reconstruction reduces.
- The root (`[]`) is OUTSIDE `sep_by1_opt_trailing`'s `wfcv` (`Cons?`): handle
  `decode_domain [] = Some root_domain` as a special case in the wrapper.

## 87. Making a `codec`-style record *bidirectional* — five refuted designs and the SMT/type traps they exposed

**Session 2026-10-31.**  Task: today's `codec` record states only
`dec (enc v ++ r) = Inr (v, |enc v|)` — i.e. `decode ∘ encode = id`, ONE
direction, under three guards (`wfcv`, `wfcv_prop`, `rest_cond`).  Nothing
states the converse.  Goal: constrain both directions.  This section records
what was **refuted**, so nobody re-derives it, and the type-level traps that
cost real turns.

### Finding: `option`-valued `unapply` CANNOT express a prefix codec

The Lean port (a sibling repo's README) has

```lean
structure Iso (α β : Type) where
  apply : α → Option β
  unapply : β → Option α
  law : ∀ a b, apply a = some b ↔ unapply b = some a
```

and it *works* there because its carrier is `Suffix n` — **the remainder is a
type index inside the value**.  Copying that shape into F\* with
`unapply : byte_seq -> option byte` fails for every prefix codec: `unapply [x]`
and `unapply [x;99]` both return `Some x`, so the law demands
`Some [x] = Some [x;99]`.  F\* returning `option` **throws away the exact
information the law needs**.

Honest statement (the first draft of this finding overclaimed "impossible" — it
is a *design tension*, not an impossibility): that shape can express a
**whole-document** codec, not a **prefix** codec.  Since `product`, `count`,
`take_until`, `sep_by1*` and every envelope format need prefix decoding, the
remainder must be returned.

### The refinement that substitutes for Lean's index

```fstar
let remainder (s: byte_seq) = r:byte_seq{ Seq.length r <= Seq.length s }
let dec_result (a: eqtype) (s: byte_seq) = option (a & remainder s)
```

`remainder s` is the closest F\* analogue of `Suffix n`: both make "the tail is
a suffix of the input" a **typing** fact rather than a lemma.  Two combinators
(`product`, `count`) **fail without it** — each inherits an undischargeable
`|r1| <= |s|` precondition.  Thread it through recursive decoders:
`count_dec : ... -> Tot (option (list a & remainder s))`, not
`option (list a & byte_seq)`.

### `eqtype`, not `Type`

`<==>` over `option a` needs `HasEq a`.  Every `iso`/`codec` must quantify
`(a: eqtype)`.  The knock-on is **signature churn**: `product #a #b : codec (a
& b)` becomes `#a #b:eqtype`, so every combinator signature and every downstream
call site changes.  Budget for it — it is not a one-line change.

### The record must be `noeq` — and that is exactly AUDIT §4's complaint

A `codec` with a `prop` field (`rest_cond`, `wfcv_prop`) cannot be an `eqtype`,
so `noeq` is forced.  But `noeq` records are **opaque to SMT**: the checker
cannot unfold them, which is precisely why every law must be a `Lemma` field
discharged by Z3 rather than structural.  Recognise this honestly: a
bidirectional-record redesign does **not** by itself make invertibility
structural.  A truly structural fix needs an **inductive** `Codec` with a
recursive `decode` (Lean's shape) — a different project.

### Five refuted designs (do not retry)

| # | Shape | Why it fails |
|---|---|---|
| 1 | `unapply : b -> option a` (Lean verbatim) | discards the remainder; law unstatable for prefix codecs |
| 2 | `law_fwd` unconditional over `r` | **false for greedy decoders**: `satisfy_many0` consumes *into* `r` |
| 3 | `law_bwd` without `rest_cond` | **false at the empty value**: `xs=[]`, `s=[1;1]`, greedy `dec [1;1]=([1;1],[])` demands `enc []=Some [1;1]` |
| 4 | `rest_cond : a -> seq -> prop` as a hypothesis of both laws | **circular through `product`**: hypothesis is about the *encoded* `v1`, `law_bwd` needs it about the *decoded* `v1'`, and relating them needs the very laws that need it |
| 5 | value-free `rest_cond : seq -> prop` in **both** laws | **not prefix-closed**: `c1.rest_cond ((e1++e2)++r)` cannot be derived from `c1.rest_cond e1`.  (Machine-checked counterexample.) |

### The shape that DID verify (the probe)

```fstar
noeq
type codec (a: eqtype) = {
  enc       : a -> Tot (option byte_seq);
  dec       : (s: byte_seq) -> Tot (dec_result a s);
  wfcv      : a -> Tot bool;                 (* SURVIVES — see below *)
  rest_cond : byte_seq -> Tot prop;          (* suffix-only *)
  law_fwd   : (x) -> (e) -> (r) -> Lemma
    (requires wfcv x = true /\ enc x = Some e /\ rest_cond r)
    (ensures dec (Seq.append e r) = Some (x, r));
  law_bwd   : (s) -> (v: a) -> (r: remainder s) -> Lemma
    (requires dec s = Some (v, r))
    (ensures (exists (e: byte_seq). enc v = Some e /\ s == Seq.append e r));
}
```

`token` + `product` + a real `satisfy_many0`-shaped codec all verify (0-admit;
rlimits 200×5, 300×1).  **The cost, which must be stated whenever this is
cited:** `wfcv` comes back (so "partiality collapses into `option`" is FALSE),
and `law_bwd` carries no `rest_cond` at all — it says only "the encoding is the
consumed prefix", so it is strictly **weaker** than designs 3–5.

### The general lesson: `rest_cond` was doing two incompatible jobs

(i) stop a greedy decoder at the right place, and (ii) be recoverable as a fact
about the *encoding* so the backward law can say something about the value.  A
suffix predicate ranges over the wrong operand for (ii).  Whenever a field in a
bidirectionality law feels both necessary and unprovable, look for this: **one
predicate, two operands**.  The fix is almost always to split it by operand,
not to move it between hypothesis and conclusion (design 4 proves moving it
changes nothing).

### ⚠ Tautology trap — "verified" ≠ "used"

A spike proving the laws for a codec with `rest_cond := (fun _ _ -> True)` is
worth **nothing**.  Check by **deleting the hypothesis**: if the module still
verifies, the hypothesis was unused (fstar-proofs §26).  A spike in this
session passed that way and was cited as evidence for two rounds before the
deletion test exposed it.  Also test *semantically*: exhibit inputs making the
conclusion **false** without the hypothesis, not merely unproved.

### Process rule (cost five rounds here)

**Amend the type in the spike source and re-run the spike BEFORE writing prose
about it.**  In every round of this session where the documents were updated
first, they claimed more than the machine had proved — including one round where
the prose asserted a fifth amendment while every spike file still carried the
fourth.  Prose that outruns the checker is worse than no prose: it is cited.

### Small F\* traps hit this session

- **`Seq.cons` is a `let`**, `cons x s = append (create 1 x) s` — so tag-byte
  facts follow from `append_assoc` + `lemma_eq_intro`.  There is **no**
  `Seq.lemma_index_cons` / `lemma_cons_append`; stop searching, hand-prove.
- **`Seq.append_assoc`**, not `lemma_append_assoc`.  `seq_of_list` already
  returns `s:seq a{List.length l == length s}` — no separate length lemma needed.
- **Never `let`-bind a scrutinee** before matching it (`let xa = i.apply x in
  match xa with`): SMT will not rewrite `match i.apply x` into `match xa`, and
  the proof silently becomes unprovable.
- **An uppercase identifier followed by a digit** (e.g. `LQ2`) is parsed as a
  **universe-variable binder** (`LQ` at level 2); the binding vanishes and you
  get a spurious "Identifier not found".  Same family as the known reserved `M`
  and `by`.
- To prove a biconditional field of a record is composable, extract
  **per-direction lemmas** (`apply_fwd`/`apply_bwd`) — a `Lemma`-typed field
  called in a proof puts the biconditional in context, and SMT will not choose
  a side through a `match`.

## 88. A law that "fails in both branches" is a missing antecedent, not a bad proof

Diagnostic heuristic, verified 2026-11-01 while making `alt` close under a
weakened bidirectional law (see §87).

### The signal

You are proving a `law_*` field whose conclusion is a `match` on the value:

```fstar
let alt_law_fwd ... (v: either a b) (e: byte_seq) (r: byte_seq) : Lemma
  (requires ...) (ensures alt_dec c1 c2 p1 (e ++ r) = Some (v, r))
  = match v with
    | Inl x -> c1.law_fwd x e r     (* Error 19 *)
    | Inr y -> c2.law_fwd y e r     (* Error 19 *)
```

**Both branches failing** is qualitatively different from one failing:

| Symptom | Meaning |
|---|---|
| one branch fails | that branch's proof step is wrong, or its sub-lemma is too weak for that case |
| **both** branches fail | a **hypothesis is missing** — something the *body* cannot supply regardless of which arm you take |
| the `*_bwd` direction fails | the law is genuinely too weak (the real design question) |

The third row is why this matters: a too-weak law fails asymmetrically — in the
backward direction, and usually in the interesting case (e.g. a greedy codec),
not uniformly in both arms of a `match`.  So "both arms fail" rules *out* the
"the law is too weak" hypothesis and points at a missing antecedent.

### The case

Tag-free alternation picks a branch by inspecting a byte:

```fstar
let alt_dec (#a #b) (c1: codec a) (c2: codec b) (p1: byte -> bool) (s: byte_seq)
  = if alt_pick p1 s then (match c1.dec s with ...) else (match c2.dec s with ...)
```

`c1.law_fwd`'s conclusion is `c1.dec (e ++ r) = Some (x, r)`, but the goal is
`alt_dec ... = Some (Inl x, r)` — which requires the `if` to take the *first*
branch, i.e. `alt_pick p1 (e ++ r) = true`.  Nothing supplies that.  Hence both
arms fail.

The missing antecedent is a **well-formedness condition of the combinator**,
tying the discriminator to each arm's *encoding*:

```fstar
alt_ok (Inl x) e = c1.wfcv x && Seq.length e > 0 &&     p1 (Seq.index e 0)
alt_ok (Inr y) e = c2.wfcv y && Seq.length e > 0 && not (p1 (Seq.index e 0))
```

This is not a weakening — `the core module:2417`'s existing `alt_wfcv` states
exactly it, and the existing `alt_roundtrip` already consumed it.  The lesson is
about *diagnosis*: I initially wrote a prose note claiming "the law is too weak
for `alt`", which was wrong, and the two-sided failure was the evidence against
it.

### Rules

1. **When both arms of a `match` on the decoded value fail, look for a missing
   antecedent before touching the law.**
2. **Check whether the antecedent already exists** in the library's own
   well-formedness predicate (`*_wfcv`).  If it does, the law is fine and the
   gap was in your statement of the combinator.
3. **Deletion-test every hypothesis you add.**  Remove it and re-verify: if the
   proof still goes through, it was decoration.  Do the same for the
   `rest_cond`-style side conditions (`alt_rest_cond := True` must break the
   proof).  A hypothesis you did not verify is load-bearing is a hypothesis you
   weakened the spec to accommodate.
4. **Watch for a discriminator keyed inconsistently on the two sides.**  An
   intermediate draft of this spike keyed the suffix condition on `p1 r` while
   `dec` keyed on `p1 (head s)`; a two-line probe proved those are *unrelated*
   (`alt_pick p1 (e ++ r) = alt_pick p1 r` is not provable for non-empty `e`,
   nor is its negation).  The draft was incoherent, and no amount of SMT would
   have fixed it.  When a `match`-keyed law misbehaves, probe the discriminating
   function itself in a throwaway module.

## 89. When a proof needs rlimit 250+ and still fails, suspect the DEFINITION, not the proof

Verified 2026-11-01 while making a tag-prefixed `sum` codec carry both laws
(continues §87/§88). **This one saved six failed attempts' worth of time on the
seventh, and the delta was rlimit 250 → 40.**

### The signal

Every fact SMT needs is already in the context — the length bound, the index
equality, the slice equality — and the goal *still* will not close. Repeatedly
raising `--z3rlimit` changes nothing (tried 200 → 250 → 1600). The failing goal
is an unfolding equation like

```fstar
sum_dec c1 c2 (Seq.append (Seq.cons 0x00uy e1) r) = Some (Inl v1, r)
```

where `sum_dec` is your own `if`-chain. **That is not a missing lemma. It is a
term you are asking SMT to reduce which it cannot normalise.**

### Why the if-chain never normalises

The decoder's own body contains a **nested `match` on a record field** under an
`if` arm, and that match's result carries a **dependent refinement**:

```fstar
let sum_dec c1 c2 s =
  if Seq.length s < 1 then None
  else if Seq.index s 0 = 0x00uy
  then (match c1.dec (Seq.slice s 1 (Seq.length s)) with   (* <-- here *)
        | None -> None
        | Some (v1, r1) -> Some (Inl v1, r1))              (* r1 : remainder (slice ...) *)
  ...
```

A reduced probe settled it: a decoder with **no** nested match unfolds fine; add
the nested `match c.dec (...)` back and it stops. The refinement is what blocks
the reduction.

### The fix: derive the codec from an already-proved one

Split the decode into two steps, where **step 1 is a law you already proved**:

```fstar
let sum_tag_dec c1 c2 (tag: byte) (r: byte_seq) =      (* match on a VALUE, not on index/slice *)
  if tag = 0x00uy then (match c1.dec r with None -> None | Some (v1,r1) -> Some (Inl v1, r1))
  else if tag = 0x01uy then (...)
  else None

let sum_dec c1 c2 s =
  match token.dec s with                               (* token's law_bwd gives  s == [tag] ++ r *)
  | None -> None
  | Some (tag, r) -> sum_tag_dec c1 c2 tag r
```

SMT now only normalises `sum_tag_dec` — a two-way match on a concrete byte.
`token.law_bwd` supplies the `s == [tag] ++ r` split, so the composite never
re-derives index/slice facts by hand.

**The general recipe.** Before writing a decoder that peels a fixed-width field
and branches on it, ask: *is there an already-proved codec whose decoder does
that peel?* If so, `match` on **its result** instead of re-indexing the input.
The first step becomes a discharged law and the hard normalisation disappears.
`token` here; `word16be`/`varint` in the same library's dispatcher.

### Corollary — this is NOT the same as "just raise the rlimit"

Some proofs genuinely need a high cap (`sep_by1_opt_trailing_roundtrip` needs
800 and raising it further does not help *either*, but the proof is real).
Distinguish by **what the failure looks like**:

| Failure | Diagnosis |
|---|---|
| goal contains an unfolding equation for *your own* non-recursive `let`, and all its ingredients are in context | term-shape problem → **redefine** (§89) |
| obligation is a genuine arithmetic/quantifier obligation with a sub-lemma missing | missing lemma → add it, then raise cap if needed |
| raises indefinitely with growing cap and no progress | the statement is wrong (§87/§88) |

## 90. Trying to REFUTE a hypothesis is a first-class proof activity

Verified 2026-11-01, same change. The question was: `map_` needed an extra
record-level hypothesis (`retract`: `f a_val = Some w ==> g w = Some a_val`);
**can it be derived instead**? The answer was *no*, and the *no* was worth more
than a stalled proof attempt would have been.

### The technique

To show hypothesis `H` is **not derivable** from the laws, build **a complete,
law-abiding instance** of the structure where `H` fails *and* the law's
`ensures` is **false**. Then no proof without `H` can exist, because your model
refutes it.

Concrete shape used (full source in the change's `NegCtl.fst`):

```fstar
(* A legal codec: empty encodings are permitted; dec consumes nothing. *)
let z_enc (x: int) : option byte_seq = if x = 0 then Some Seq.empty else None
let z_dec (s: byte_seq) : dec_result int s = Some (0, s)
(* ... laws proved, so the codec is legal ... *)

(* Then: map_dec Seq.empty = Some (0, Seq.empty)  but  map_enc 0 = None,
   so `exists e. map_enc 0 = Some e /\ ...` — the law's ensures — is FALSE. *)
```

This is **strictly stronger than "I could not prove it"**, and it ends the
question instead of leaving it open for another session to retry.

### Two things to get right

1. **Assert the failure in CI.** A refutation module must *fail* to verify; if
   it ever starts verifying, the refutation is wrong. Put it in a separate
   "expected-failure" list in the runner and fail the run if it passes.

2. **Classify by the TRUTH-VALUE of the module's claim, not by what the
   module argues for.**  This is the step that goes wrong, and it went wrong
   here: a module written to argue *against* a design choice proved a
   *positive* fact (`loose_dec s = Some x /\ strict_dec s = None` — "a
   disagreement witness exists").  That claim is TRUE, so it belonged in the
   passing list.  It was filed as a refutation; the CI assertion caught it.

   The two axes are independent:

   | What the module is *for* | What it *claims* | List |
   |---|---|---|
   | argues FOR a hypothesis | the hypothesis holds | passing |
   | argues AGAINST a hypothesis | **some claim is false** | expected-failure |
   | argues AGAINST a hypothesis | **a counterexample EXISTS** | **passing** |

   The third row is the trap: "here is a model refuting H" is usually stated
   *positively* as `exists m. P m /\ not (H m)`, which verifies.  Only a
   module whose **`ensures` is itself false** is a refutation module.

   **Mechanical pre-flight check** — ask of each new module, in this order:
   1. Does it end in `All verification conditions discharged successfully`?
      If yes it is a **passing** module; put it in the main list.  Stop.
   2. If it fails, is the failure because a lemma is missing (fixable) or
      because the stated claim is **false by construction**?  Only the latter
      is a refutation, and only then does it go in the expected-failure list.

   A module that argues against a design and *passes* is the strongest kind of
   evidence there is — it proves the counterexample.  Do not demote it by
   mislabelling it "refutation".

### The reusable question

When a hypothesis "feels necessary but unproven", the three outcomes are very
different in value:

| Outcome | Value |
|---|---|
| proved | best — the hypothesis can be dropped |
| **refuted by a model** | **equally good — it can never be dropped, and you now know why** |
| neither | worst — leaves the question open for the next session |

Aim for one of the first two. A counterexample is a *result*, not a setback.

### A contrast module that contradicts the stated CAUSE means the cause is WRONG

Added 2026-11-05, after a re-diagnosis that cost a session.  A note had
recorded: "with `enc` as a record **field**, SMT does not identify `e` with
`enc x`'s value", and cited as *support* a standalone module in which the
*same statement with a plain-function `enc` verifies*.  That contrast does not
support the field theory — it **refutes** it.  The real cause was different and
larger (§94: an `exists` is not introduced automatically **unless the witness
is a term already named in context** — which fails with no record and no
refinement at all).

The failure mode is subtle: the contrast module was written to show "it works
over here", and it was read as "so the difference is the field".  But the
conclusion only follows if the field is the *only* difference, and it was not.

**Rule.** When you write a contrast module, ask: *does the contrast isolate
the one variable my theory names?*  If the contrast is a **strictly simpler**
setting that still fails, your cause is not just narrower — it is a phantom,
and the mechanism is somewhere you have not probed.  Record the probe result,
not the story that motivated it.

## 91. A "control" that asserts the hypothesis under test is a TAUTOLOGY — three false-green traps

Verified 2026-11-02 while running per-site deletion tests on a codec's
well-formedness guard; **Trap 3 added 2026-11-07**. **Each mistake below produced
a GREEN build and looked like evidence. None was.** A deletion test is only
worth running if you actively defend against all three, because they fail in the
*safe* direction — they make you believe a hypothesis is redundant.

All three share one structure, which is the thing to watch for: **the experiment
leaves the fact under test in the context.**

### Trap 1 — the control asserts what it is supposed to prove

Standard deletion-test structure: a **control** (hypothesis present, must
verify) and a **variant** (hypothesis removed, must fail). The failure mode is
writing, inside the control's proof body,

```fstar
law_fwd = (fun xs e r ->
  assert (FStar.List.Tot.for_all f0 xs);   (* <-- THE HYPOTHESIS ITSELF *)
  ...)
```

The control then verifies — because it was handed the very fact under test.
Every "the control passes, therefore the guard suffices" conclusion drawn this
way is vacuous.

**Rule:** the control's proof body must contain **no assertion of the
hypothesis**. Put the assertion in the *variant* only, where it is the thing
that must fail. If a control needs a helper lemma, that is fine; if it needs an
`assert` of the question being asked, the experiment is invalid.

### Trap 2 — a `let`-bound predicate does not unfold into SMT

The same control written as

```fstar
let wfcv_ = (fun xs -> for_all f0 xs) in
... f_wfcv = wfcv_ ...
```

leaves `wfcv_ xs` **opaque** to the solver: the context shows `wfcv_ xs = true`
and the goal needs `for_all f0 xs`, and nothing connects them. The identical
experiment with the guard **inlined** behaves differently.

This is the same root cause as [fstar-lang §12](../fstar-lang/SKILL.md) (`assert_norm` does not
reduce `let`-bound variables): a `let` binding is a free variable whose definition
is not substituted into the redex.

**Rule:** in a deletion test, inline the predicate into the record field. Do not
route it through a `let`. If you must share it, prove a `lemma_*_eq` accessor and
call it explicitly — never rely on SMT to unfold the binding.

### Trap 3 — blanking a lemma's BODY while keeping its STATEMENT is not a deletion test

Verified 2026-11-07 on the four fixed-width `law_bwd`s.  To ask "is this helper
lemma load-bearing?", the obvious edit is to replace its body with `()`, keeping
the signature:

```fstar
let lemma_recompose16_be (n: int) : Lemma
  (requires 0 <= n /\ n < 65536)
  (ensures U8.v (...) * 256 + U8.v (...) == n)
  = ()    (* <-- body "deleted", statement KEPT *)
```

Five of seven helpers "passed" this test — the module still verified — which
reads as *dead code*.  **It is not.**  A lemma whose statement is still in scope
still **guides SMT**: the fact is in the context whether or not its body proved
it.  The statement is the contribution.

Removing the lemma **and every call site** failed for all seven.  Every helper
was load-bearing.

**Rule:** a deletion test deletes the *declaration*, not the proof term.  If the
signature survives, you have measured nothing.  The tell that you are in this
trap: the "deleted" lemma still has an `ensures` that SMT can use.

(This is the third member of one family with Traps 1 and 2 — a green build that
looks like evidence and is not.  The common structure: the experiment leaves the
thing under test *in the context*.)

### The positive pattern, when you must distinguish two fields

A deletion test cannot register a difference between `wfcv` and a
`wfcv_prop = fun _ -> True` — they are the *same guard*. When you need to
measure whether a conjunct is load-bearing, split the record field-wise so the
conjunct is a **real field the law consumes**:

```fstar
noeq type codec_fwd (a: eqtype) = {
  ...
  f_wfcv      : a -> Tot bool;
  f_wfcv_prop : a -> Tot prop;        (* the conjunct a fold would hide *)
  f_law_fwd   : ... (requires f_wfcv x = true /\ f_wfcv_prop x /\ ...) ...
}
```

Then empty `f_wfcv_prop` alone and re-run. A `codec` whose `law_bwd` you do not
need can be built by **deleting the backward law field**, not by discharging it —
`law_bwd = (fun s v r -> ())` will *not* close for a codec with a real decoder.

### When the answer is "the fold is a no-op"

Before building any harness, read the predicate. If the legacy field you are
"deleting" is `fun _ -> True`, there is nothing to delete and the deletion test
cannot say anything. The measurement is a context dump (assert `False` and read
the antecedent), which shows whether the fact is already present.

## 92. A value-dependent law CANNOT be a record field — it is an elaboration error, not a proof failure

Verified 2026-11-02. This settles a whole class of "should this be a field or a
parameter?" design questions **without** any proof attempt.

A record type whose law field quantifies a value fixed and binds its witness
existentially:

```fstar
law_fwd : (x: a) -> (e: byte_seq) -> (r: byte_seq) -> Lemma
  (requires wfcv x = true /\ enc x = Some e /\ ...) (ensures ...)
```

can carry a law about `x` — but **cannot** carry a law whose `requires` mentions
a value that the same field binds internally, and cannot carry a proposition
parameterised by a value the *caller* supplies per term (e.g. `f a == Some v`
where `v` is the output of a conversion).

The failure is at **elaboration**:

```
* Error 189: Expected expression of type _: list byte -> bool, got expression f0
```

or

```
* Error 12: Expected type Type
  but dec_result (Prims.list byte) has type s: byte_seq -> Type0
```

— not `Error 19: Failed to prove`. That distinction is the diagnostic: if
defining the field errors *before* any VC is generated, it is a typing question
and no amount of proof engineering will help.

**Consequences.**

- A guard that mentions the *output* value must be **folded into the single
  boolean the record carries**, not kept as a parallel `prop` field.
- A property quantified over the decoder's image (e.g. "these two functions are
  inverse on values the base codec can emit") must be a **parameter of the
  combinator**, because it cannot inhabit a field of the same record it
  constrains.
- A record that quantifies `x: a` fixed cannot express a law relating `enc` and
  `dec` *schematically* over all values; doing so needs a structurally recursive
  (inductive) description instead.

**Rule:** before spending an hour proving, ask whether the statement fits in a
field's quantifier. If the `requires` clause would need a variable bound inside
that same clause, stop — the design is wrong, not the proof.

### Corollary: the fold is *forced* for value-dependent props, and that is NOT the same as *useful*

Verified 2026-11-02, by tabulating 27 `codec` literals.  Three distinct cases,
and a table must name which one it is per site — "the fold is necessary"
generalises to none of them:

| case | example | what the fold does | how you can tell |
|---|---|---|---|
| **forced AND load-bearing** | `map_`: `wfcv_prop = f a == Some v` **and** the proof needs `v' == v` | folding is what makes `law_fwd` closable | delete the conjunct ⇒ `Failed to prove: v' == v` |
| **forced but VACUOUS** | greedy `satisfy_many0`: `wfcv_prop = fun _ -> True` | adds `&& True` | a deletion test *cannot* register anything, because there is no difference (see §91) |
| **forced but a NO-OP PROJECTION** | `label`: `wfcv_prop = c.wfcv_prop` and `wfcv = c.wfcv` | folds to `c.wfcv && c.wfcv` | the legacy `wfcv` is already the conjunct's projection |

So: §92 tells you a value-dependent prop **cannot be a field**.  It does
**not** tell you that moving it into `wfcv` changes the guard in any way that
matters.  Decide the proof-side consequence separately, per site, and write the
verdict down — a per-site table, not a rule of thumb.

**Enumerating such a table:** for every record literal, list its `wfcv_prop` and
`rest_cond` and give each a written disposition.  Two counting traps, both of
which produce a table that looks complete and is not — see
[fstar-docs §10](../fstar-docs/SKILL.md): a literal that opens its record on a
*body* line (`let sum … = … in {`), and a literal whose fields arrive as
*parameters* (`custom`).  Assert `sites == 2 × literals` as the invariant.

---

## 93. Changing a decoder's RETURN TYPE breaks the induction at the IH — it is a dependency-width failure, not arithmetic

Verified 2026-11-05.  The tell is confusing because it looks like the proof is
*almost* right: every fact is in context, the arithmetic is trivial, and the
goal fails anyway (§89's signal).  It is **not** §89.  Redefining does not help
here; the return type has to be the thing you change.

### The situation

You have a library decoder that returns a **count**:

```fstar
val dec : (s: byte_seq) -> decode_result a       (* Inr (v, n) : n bytes consumed *)
```

and a new record whose field must return the **remainder** instead:

```fstar
dec : (s: byte_seq) -> Tot (option (a & remainder s))    (* r : |r| <= |s| *)
```

So you rewrite the decoder so its recursive call threads the slice
`Seq.slice s k (|s|)`.  Now the induction fails with:

```
Error 19: Expected type  dec_result unit s
          got type       dec_result unit (Seq.slice s 1 (Seq.length s))
          Failed to prove: |r| <= |slice s 1 (|s|)|  <==>  |r| <= |s|
```

**This is a dependency-width failure.**  The *type of the recursive call*
mentions a different sequence than the *declared return type* of the enclosing
function.  For the induction hypothesis to apply, the recursive call's type must
be literally `dec_result unit s` — the same `s`.  When the type depends on the
argument, `s ≠ slice s 1 (|s|)` **definitionally**, so the IH does not match and
no lemma about lengths can rescue it.

### Why the obvious cures do not work (all four tried, all failed)

| cure | why it fails |
|---|---|
| add `Seq.lemma_len_slice` before the call | closes `\|r\| <= \|slice\|` but leaves `dec_result … sq` vs `dec_result … (slice sq …)` — the error just moves to the *type* goal |
| add `lemma_split_head sq` (rewrite `sq` to `cons … ++ slice …`) | rewriting happens *after* the recursive call's type was already elaborated |
| thread a second parameter `sq` refined `\|sq\| = \|s\|` and recurse on `(slice s …) (slice sq …)` | same mismatch, now on `sq`; the refinement relates lengths, not the opaque `sq` and `slice sq …` |
| restate the lemma over a `match`s / `if`s that avoid `cons`-rebuilding | fixes the *goal* shape, not the *call type* |

**Rule.** If a callee's return type is indexed by an argument (`t s`), the
recursive call must be at the **same** `s`.  You cannot change return type
mid-recursion by supplying an equal-but-different argument.  Options, in order:

1. **Keep the recursion on `s` and return the count** (the library's shape),
   then convert count → remainder **once, outside** the recursion, where
   `Seq.lemma_split` applies.  This is the cheap route and it is why fixed-width
   leaves (`uint8`) are trivial: their count is a *literal*, so the remainder is
   `slice s 4 (|s|)` with no variable at all.
2. **Make the index a binder the type does not depend on** — e.g. return
   `(a & nat)` plus a *separate* proof that the count is in bounds, so the
   recursive type is stable.  This is the design that actually works when the
   caller needs the slice; it costs a companion lemma, not a redesign.
3. Do not try to thread it implicitly.  The four failures above are the search
   space; there is no fifth.

### The diagnostic, in one line

> If the goal is `dec_result _ s` vs `dec_result _ (slice s …)`, the problem is
> **the return type's dependency on the argument**, and no amount of length/slice
> arithmetic will close it.  Change the shape, not the proof.

### Corollary — do not conflate this with §89

§89 says a definition is wrong when the goal is your *own non-recursive `let`*
unfolding.  Here the definition is fine and non-recursive; what is wrong is that
**the new type is not inhabited by the old recursion**.  The symptom (facts in
context, goal will not close) is identical, so check which one you have before
picking a remedy: §89 fixes a definition, §93 fixes a *signature*.

### What this cost

An hour of probing on four leaves (`bytes`, `varint`, `digits_to_int`,
`word16*`) that all hit the same wall, each time re-derived from scratch because
the first diagnosis was written down as "SMT normalisation" rather than as a
*type mismatch*.  Read the error's `Expected type … got type …` line literally:
when the two types differ in the **index**, it is §93, full stop.

### Route 1, worked end-to-end (added 2026-11-05)

Option 1 above was claimed but not demonstrated when this entry was written.  It
is now proved on a real decoder (`bytes`, both laws, **default rlimit**, no
`#push-options`):

```fstar
(* the library's own recursion, unchanged — result type does NOT mention `s` *)
let rec bytes_count (bs: list byte) (s: byte_seq) : Tot (option (unit & nat)) = …

(* a REFINED ACCESSOR: the bound becomes a fact about a VALUE, so the
   conversion below is a plain `match`, never an `if` *)
let bytes_consumed (bs: list byte) (s: byte_seq) : Tot (n:nat{ n <= Seq.length s }) =
  lemma_bytes_consumed_le bs s;
  match bytes_count bs s with None -> 0 | Some (_, n) -> n

(* the conversion, once, outside the recursion *)
let bytes_rem (bs: list byte) (s: byte_seq) : Tot (dec_result unit s) =
  let n = bytes_consumed bs s in
  match bytes_count bs s with
  | None -> None
  | Some (v, _) -> Some (v, Seq.slice s n (Seq.length s))
```

Two things make it work, and neither is obvious from "return the count":

1. **The bound must be a refined accessor, not an `if`.**  Writing
   `if n <= |s| then Some (v, slice s n |s|) else None` leaves an `if` in the
   reduct, and SMT then will **not** invert the equation in `law_bwd` —
   measured: with the `if`, every sub-fact (`r == slice s n`,
   `s == append (slice s 0 n) r`, `count … = Some ((), n)`) closes, and the
   final goal still fails.  **An in-bounds check must be justified, not tested.**
2. **`law_bwd`'s `exists` needs a witness — but `exists_intro` is only
   mandatory when the witness is COMPUTED** (e.g. `slice s 0 n`).  If the
   proof has already NAMED it, SMT closes the `exists` itself; four
   fixed-width `word*` `law_bwd`s verify with no `exists_intro` at all.  See
   §94's sharpening.

Keep the recursion's result type *free of the argument*; carry every bound by
refinement on a returned **value**.  That is the whole of route 1.

---

## 94. An `exists` goal is not introduced automatically unless the witness is NAMED in context

Verified 2026-11-05 (continues §93; refutes a diagnosis recorded there).

### The signal

A `Lemma` whose `ensures` is an existential fails with a type goal, not an
arithmetic one:

```
Error 19: Subtyping check failed
  Expected type _: unit { exists (e: byte_seq). enc v = Some e /\ ... }
  got type Prims.unit
  Failed to prove: exists (e: byte_seq). enc v = Some e /\ ...
```

Every ingredient is in context — the `dec` equation, the split, the lengths —
and the goal still will not close.  Unlike §93 the failing type is not indexed
differently; the existential is simply **unwitnessed**.

This holds even with **no record, no refinement, and no dependency at all**:

```fstar
let e0 (u: unit) : Tot (option byte_seq) = Some s0
let a (v: unit) : Lemma (ensures (exists (e: byte_seq). e0 v = Some e)) = ()
(* Error 19: the exists is never witnessed *)
```

⚠ **But "never" is too strong — read the SHARPENING below before concluding you
need `exists_intro`.**  The trigger is whether the witness is *named*, and this
example's proof body is bare: it asserts nothing, so nothing names `s0` as the
witness.  Add one `assert (e0 v = Some s0)` and the same goal verifies.

### The cure

```fstar
open FStar.Classical
let a (v: unit) : Lemma (ensures (exists (e: byte_seq). e0 v = Some e))
  = exists_intro (fun (e: byte_seq) -> e0 v = Some e) s0
```

The predicate argument is required — `exists_intro s0 ...` gives
`Error 189: expected expression of type _: byte_seq -> prop`.

### What this refutes, and why it matters

A record field does **not** obstruct inversion of `enc x = Some e`.  Given the
encoding as a *named function* plus a companion lemma stating the equality,
`e` is identified normally:

```fstar
let bytes_enc (bs: list byte) (u: unit) : Tot (option byte_seq) = Some (seq_of_list bs)
let lemma_bytes_enc_eq (bs: list byte) (e: byte_seq) : Lemma
  (requires bytes_enc bs () = Some e) (ensures e == seq_of_list bs) = ()
```

So "with `enc` as a record field, SMT does not identify the hypothesised `e`"
is **wrong as a mechanism**.  The block was the missing witness all along.

**Rule.** If the goal is `exists …` and all non-existential facts are already
in context, the fix is an explicit witness.  Before inventing a
field/opacity/refinement theory, try `exists_intro` first — it is one line.

### ⚠ Sharpened (verified 2026-11-07): "never" is too strong — the trigger is whether the witness is NAMED

The section title says *never*, and the counterexample above is real, so this
was not wrong — but it is **not the whole rule**, and the difference is what
decides whether a `law_bwd`-shaped proof needs one line or none.  Measured on
the same shape:

```fstar
(* FAILS — the `exists` is unwitnessed (the original counterexample) *)
let a (v: unit) : Lemma (ensures (exists (e: byte_seq). e0 v = Some e)) = ()

(* VERIFIES — the same goal, but a fact NAMING the witness is in context *)
let b (v: unit) : Lemma (ensures (exists (e: byte_seq). e0 v = Some e))
  = assert (e0 v = Some s0)

(* VERIFIES — same thing through a NAMED LOCAL *)
let c (v: unit) : Lemma (ensures (exists (e: byte_seq). e0 v = Some e))
  = let e = s0 in assert (e0 v = Some e)
```

**F\* introduces the `exists` iff the witness is a term already present in the
goal's context.**  If the proof has *named* it (`s0`, or a local), SMT
instantiates; if the encoding is only reachable through lemmas about a
*computed* value, it cannot.

This is what distinguishes three measured cases, all `law_bwd`:

| leaf | witness | `exists_intro`? |
|---|---|---|
| fixed width (`word16*`/`word32*`) | `create s[0] ++ create s[1]` — mentioned by the conjuncts | **not needed** (four such laws verify without it) |
| `text` (2026-11-07) | `expected` — and `enc () = Some expected` **names** it outright | **not needed** |
| `bytes` | `Seq.slice s 0 n` for a **computed** `n` | **needed** |

The `text` row is the useful control, because it is **variable-width yet needs
no witness** — which kills the tempting generalisation "variable length ⇒
`exists_intro`" (that was the stated carry-forward for the next leaf, and it
was wrong).  What decides the question is *not* the width and *not* the shape;
it is whether a conjunct already names the encoding.  `text`'s `enc` is
`fun () -> string_to_bytes s`, so the hypothesis `enc () = Some e` immediately
gives `e := string_to_bytes s`.

The same leaf also shows the **two-step is not a variable-width requirement**:
it exists to protect an induction from the remainder-indexed return type
(§93), so a decoder that does not recurse (`text` is one slice comparison)
needs neither the count decoder nor the refined accessor.  Applying the
two-step wherever the length is variable is cargo cult.  Check the decoder for
recursion — that, not the width, is the trigger.

So the operational rule is: **state the conjuncts as separate `assert`s that
name the witness first; only if the witness is computed (and so unnamed) reach
for `exists_intro`.**  Trying it without costs nothing and is one compile;
adding it reflexively is noise that hides which case you are in.

### Corollary — the "justify, do not test" rule for a refined return

A conversion that must carry a refinement should obtain it from a **refined
accessor**, not from an `if`:

```fstar
let bytes_consumed (bs: list byte) (s: byte_seq) : Tot (n:nat{ n <= Seq.length s }) =
  lemma_bytes_consumed_le bs s;
  match bytes_count bs s with None -> 0 | Some (_, n) -> n
```

Writing `if n <= Seq.length s then … else None` instead leaves an `if` in the
reduct, and SMT will **not** invert the resulting equation in a `requires`.
Measured: with the `if`, `r == slice s n`, `s == append (slice s 0 n) r` and
`bytes_count bs s == Some ((), n)` *each* close, and the final `exists` still
fails; with the refined accessor, one `exists_intro` closes it.

---

## 95. Before declaring a solver/toolchain blocker, look for a COUNTEREXAMPLE to the obligation

An entire session was spent building a "Z3 numeric-literal incompleteness"
theory — a failing query, two Z3 versions, `arith.solver` variants, a
"workaround" — around this lemma:

```fstar
let f (x: int) : Lemma (requires x < 16400) (ensures x < 16384) = ()
```

It fails because **it is false** (`x = 16390`).  Nothing was broken.

The tell was available and ignored: the *reverse* direction
(`x < 100 ==> x < 10`) also "failed" — which is also correct.  Consistency
across both directions was read as confirming a bug instead of confirming a
bad test.

**Rule.** When an obligation will not close and you are about to blame the
solver, the toolchain, a literal, or the encoding, first spend two minutes
trying to make the statement **fail for a concrete reason**: instantiate every
variable with a value that should break it.  If you find one, you were proving
a false statement.  If you cannot, you now have evidence the statement is true
and can look at the proof.

This is §90 ("refuting a hypothesis is a first-class activity") applied to
*your own goal* rather than to a design hypothesis.  It also settles arguments
in minutes that a diffused "the solver is odd" theory can burn a session on:
in the same project, `lemma_lockstep`'s obvious form was refuted in minutes
because this check was run first, while 95's example cost a session because it
was not.

### Corollary — check the obligation against the DATA, not against intuition

The most useful counterexamples are concrete byte strings / inputs, not
abstract ones:

```
s = [0x80;0x80], t = [0x80;0x80;0x01], k = 2   ->  None vs Some (1, 3)
```

That two-line check showed a transfer lemma's natural form was false, before
any proof effort went into it.

---

## 96. A decoder that accepts NON-IMAGE input breaks `law_bwd` — check canonicality before proving

A `a codec record`-style backward law is

```fstar
law_bwd : dec s = Some (v, r) ==> exists e. enc v = Some e /\ s == e ++ r
```

This is **not** a property of the codec's fields; it is a property of the pair
`(enc, dec)`, and it fails whenever `dec` accepts an input that `enc` never
produces.

Concrete case (LEB128 `varint`): `dec [0x80; 0x00] = Some (0, [])` because
`0x80` is a continuation carrying group `0` and `0x00` terminates — but
`enc 0 = Some [0x00]`, length 1.  With `r = []` the law forces `|e| = |s| = 2`
against `|e| = 1`, so `law_bwd` is **false**.  Canonical encoding and a
permissive decoder are incompatible with a strict backward law.

**Two consequences for any per-field disposition table:**

1. It **cannot see this**.  A table that asks "does `wfcv` / `wfcv_prop` /
   `rest_cond` / `roundtrip` survive `a codec record`?" can answer every row
   correctly and still be wrong about the leaf, because the defect lives in the
   decoder's *acceptance language*.
2. So run an explicit sweep, per leaf: **is `dec`'s domain exactly `enc`'s
   image?**  Overlong forms, leading-zero forms, alternate encodings of the same
   value, and trailing-garbage acceptance are the usual culprits.

**If it is not canonical, there is no proof to write — there is a decision:**
canonicalise the decoder (a *behaviour change*, requiring a consumer audit) or
record the codec as an exception to the law (breaking composition).  Do not
start the proof.

### The sweep pays for itself: two witnesses in one library

Run on the seven leaf codecs of the package (2026-11-07), it found the
expected one (`varint`) **and a second nobody predicted** (`digits_to_int`):

```
"01"  ->  Some (1, 2)      while  enc 1 = [0x31], length 1
[0x80;0x00] -> Some (0, 2) while  enc 0 = [0x00], length 1
```

Both are the **same defect class: the decoder is permissive about NUMBER
REPRESENTATION** (leading zeros, overlong groups) while the encoder emits the
unique shortest form.  So on any numeric leaf, check that first.

**The cheap test, which needs no induction.**  Most decoders fall in one of two
shapes, and only the second can be defective:

| decoder shape | canonical? | why |
|---|---|---|
| consumes `k` bytes, `k` fixed or `= |enc v|` unconditionally, then compares/reconstructs | **yes** | a success *is* the image, by construction |
| consumed count depends on the input's **shape** (stops at a non-digit, continues while a continuation bit is set) | **must be checked** | the tail is chosen by the bytes, not by the value |

The clean leaves are clean for this reason (`text` consumes `|enc|` and
compares; `word16*`/`word32*`/`uint8` are fixed width).  State the sweep as two
positive lemmas per leaf — "what `dec` reads re-encodes to the consumed prefix"
and "any success has `n = |enc v|` and those bytes are `enc v`" — and let the
second one *fail* if the leaf is defective; a failing sweep lemma is a result,
not a proof obligation.

---

## 97. Cost findings for proofs over big-int encoders (4-fold speedups, no statement change)

Three independent changes each cut solver time by an order of magnitude with
**identical statements and identical steps**:

| change | before | after |
|---|---|---|
| port `lemma_nbytes_of_varint_correct` instead of stubbing it `= ()` | 218 s | 18 s |
| split `lemma_Xbyte_arithmetic` into `lemma_id_N` (identity) + range conjunct | 65 s | 6 s |
| state one-byte **peel lemmas** for the recursive decoder instead of unrolling | no convergence | cheap |

1. **An opaque stub is not free.**  `= ()` for a lemma whose statement
   characterises the *encoder's output bytes* forces SMT to re-derive that
   output inside every consumer.  Port the branches.
2. **Split identity from range.**  `n == Σ groups /\ n / 2^21 < 128` as one
   `ensures` is much harder than the identity alone; the range conjunct is
   normally discharged by the caller's own hypotheses anyway.
3. **Peel, do not unroll.**  For a decoder recursing over bytes with fuel,
   state `decode (p) = decode (p+1) …`-style step lemmas and chain them; asking
   Z3 to unroll four nested `if`s at once does not converge at any rlimit.

Diagnostic: if raising `--z3rlimit` does not help but the goal *looks* like
arithmetic, suspect a missing characterisation lemma (§89's spirit).

---

## 98. `FStar.Mul` does not exist — `*` is multiplication, and the LSP tool will not tell you

Verified 2026-11-07, and still true on F\* latest.  The module `FStar.Mul` is
**gone** from the ulib — the namespace has `FStar.Math`, `FStar.Math.Lemmas`,
`FStar.Int`, … and no `FStar.Mul`.  `a * b` on `int`/`nat` **is multiplication**
with no `open` at all (§35).

```
* Error 134: Namespace 'FStar.Mul' cannot be found.
* Warning 285: No modules in namespace FStar.Mul and no file with that name either
```

So the fix for old code is to **delete the `open FStar.Mul`** — not to
substitute `open FStar.Math.Lemmas`.  (The old "use `FStar.Math.Lemmas`"
advice came from a build where the `open` was load-bearing; it is not
any more, and keeping it is cargo-cult.)

### What the two tools actually measure today

`fstar.exe` on F\* latest, six-line module declaring `2 * f (n - 1)`:

| you write | `fstar.exe` |
|---|---|
| `open FStar.Mul` | **`Error 134`** |
| no `open` | **green** — `*` is multiplication |
| `open FStar.Math.Lemmas` | green (harmless, but not needed for `*`) |
| `Prims.op_Multiply a b` | `Error 72: Identifier not found: op_Multiply` |

**A `Prims.op_Multiply` in old source is dead** — `op_Multiply` is not a name
you can refer to; it was only ever what an `open` made `*` mean.

### ⚠⚠ The LSP tool and `fstar.exe` have DISAGREED about this construct — in BOTH directions

Measured 2026-11-07 on the *same* 6-line module, on a build where the `open`
was still load-bearing:

| idiom | `fstar_check` (LSP) | `fstar.exe` (runner) |
|---|---|---|
| `open FStar.Mul` + `2 * f (n-1)` | green | `Error 134` |
| **no `open`** + `2 * f (n-1)` | **green** | `Error 189` |
| `open FStar.Math.Lemmas` + `2 * f (n-1)` | **`Error 189`** (false negative!) | **green** |
| `Prims.op_Multiply` | green | `Error 72` |

Read that third row again: the **correct** code was the one the LSP tool
**rejected**, and the incorrect code was what it **accepted**.  The runner
column is what F\* latest now says (no `open`); the point of the table is the
**disagreement pattern**, not any one row — neither tool was a reliable oracle
for this construct, and "it's green in the LSP" means nothing here either way.

**Escalating cost, measured this session:** two modules were "verified" by
`fstar_check`, committed, and only failed when the runner swept the suite —
three separate rounds (Error 72 -> 71 -> 134 -> 189) were spent on this one
idiom.

**Rules.**
1. For anything involving `*` on `int`/`nat`, trust **`fstar.exe` only**.
2. Never report "N modules verify" from `fstar_check` runs.  Run the runner.
3. When the LSP and the runner disagree, the runner wins — always.

### Two smaller traps hit in the same session

1. **`let` inside an `ensures` blocks inversion.**  Writing
   `(ensures (let v = f s in enc v == slice s 0 2))` fails to prove, while the
   same claim with `f s` inlined proves.  The `let`-bound variable is opaque to
   SMT (§91 trap 2).  Inline the expression.
2. **`exists_intro` with a witness that is a `Seq.create`** forces SMT to
   compare the *element* rather than its normalised form
   (`create 1 (index s 0) == slice s 0 1` is trivial, but
   `create 1 (uint_to_t (nat_of_int (index s 0))) == create 1 (index s 0)`
   is not).  State the direct equality and close it with `Seq.lemma_eq_intro`;
   reach for `exists_intro` only when the `ensures` is genuinely existential.

---

## 99. "Weaken the law so the permissive decoder fits" is a DEAD END — the dichotomy

Verified 2026-11-07, immediately after §96.  Having found a non-canonical
decoder, the tempting third option is: *keep the decoder, weaken the law*.
It is refuted, and cheaply — do not re-open it.

### The two weakened laws people try, and what each does

Given `law_bwd : dec s = Some (v, r) ==> exists e. enc v = Some e /\ s == e ++ r`
and a decoder that accepts non-image input:

| attempt | scalar claim | composition |
|---|---|---|
| `exists e. dec e = Some (v, []) /\ s == e ++ r` (witness = the decoder's own answer) | **TRUE** | **fails** |
| `enc` as a relation `enc_r : a -> seq -> prop` | depends on `enc_r` | fails on both horns |

### Why composition kills the first

`product`'s `law_bwd`, at each component and after eliminating that
component's existential, consumes exactly one fact:

```
STEP : c.dec p = Some (v, [])  ==>  c.enc v = Some p
```

The weakened law hands you the **premise** of STEP at `r = []`, and nothing
else.  So the composition does not go through.  State STEP explicitly — it
makes the gap a one-line fact instead of a vague worry.

### Why the relation form is a dichotomy (both horns proved)

| `enc_r` | STEP provable? | `law_bwd` |
|---|---|---|
| `fun _ _ -> True` | yes, vacuously | provable for **any** decoder, including a permissive one — the law constrains nothing, so `law_fwd` must still be assumed per composite |
| a canonical encoder's relation | **no** — false for the permissive decoder | false with it |

There is no middle: a relation loose enough to admit non-image input also
admits everything, and one tight enough to mean something rejects the input
that motivated the weakening.  A third relation was searched for and not
found.

**Rule.** When §96 says "there is a decision, not a proof", the decision has
exactly **two** live branches — canonicalise the decoder, or record the codec
as an exception.  "Weaken the law" is not a third branch.  Refuting it takes
about 50 lines (a vacuous-relation model + a `product` STEP statement) and
saves a session of speculation.

### Also measured: the decoder fix is one `if`, but the *predicate* is the work

Canonicalising a decoder is a single conjunct.  Getting the conjunct **right**
is where the time goes, and a wrong one can look green:

- The obvious conjunct was placed on the wrong branch (the terminator) and was
  **dead**: with a digit budget of 10 the fuel is spent on digits, so the
  end-of-input branch fires first.  The pointwise step lemmas all closed; only
  the **whole-verdict** query (`dec "01" = None`) exposed it.
- The working invariant was not "the leading byte is `'0'`" but
  **"the value fits in one digit yet more than one digit was consumed"**
  (`a < 10 && i > 1`) — because at the accepting state the accumulator is the
  *value*, not the leading byte.

**Two rules.** (1) For any decoder change, state the whole-verdict input/output
lemma, never only the steps.  (2) Prefer an invariant over the *decoder state*
(accumulator + position), not over the raw input — the state is what the
branches actually test.


## 100. A documentation claim of "structural" is a claim about the SHIPPED type, not the planned one

Verified 2026-11-07 in an audit of a codec library.  A README entry said the
consumed-byte bound "becomes structural" via a refined remainder, and framed the
old record field as "dead weight that proved nothing".  Both halves were wrong
about `src/`:

- the field was **still there** (`dec_consumed_bound` in the record), and 22 of
  26 literals filled it with `(fun s -> ())`;
- the refined `remainder` type existed but was used **only** by a second,
  migration-only record that **no combinator instantiated**.

So a property of the *target* type was documented as a property of the *shipped*
one.  This has a specific, cheap check.

### The check

For any doc claim of the form "X is now structural / enforced / type-level":

1. `grep` the field the claim says is gone.  If it is still in the record, the
   claim is about a different type.
2. `grep` the new type's name in `src/` **minus its own declaration**.  If the
   only hits are the declaration and comments, nothing uses it, so nothing it
   provides has shipped.
3. Only then read the proof.

### Why this is a `fstar-proofs` entry and not a docs entry

Because the failure mode is tempting *precisely when the proof work is real*.
In this case every spike was proved, the laws were genuine, and the migration
was 60% done — which is exactly when "it's structural now" feels true.  The
proofs are not the problem; the **tense** is.  A reviewer who reads the spike
suite and then the README will confirm the README, because the README describes
the code they just read.

**Rule.** A Strengthening holds of `src/` or it is a target.  Mark it.  If a
second type exists for migration, the marker is mandatory, because "no
combinator uses it yet" is invisible from the proof.

### Corollary — a `()` lemma body is not evidence of a vacuous obligation

The same audit flagged `(fun s -> ())` bodies on 22 bound proofs as suspicious.
They were **legitimate**: `dec` returns a consumed count that SMT proves
`≤ |s|` from the decoder's own structure (a slice, a literal, a `create`).  To
tell "discharged by SMT" from "vacuous", compile a **deliberately false**
variant of the same obligation — e.g. `n < |s|` where the decoder consumes the
whole buffer — and confirm it **fails**.  It did, so the `()` bodies were
load-bearing.

Do not "fix" a `()` body because it looks empty.  Test it.

### The complement, verified 2026-11-08: a `()` body can hide an UNREACHABLE `requires`

The corollary above stops you deleting a legitimate empty body.  This is the
other horn, and it is the more dangerous one because the lemma looks *proved
and used*: a lemma whose empty body discharges its **statement** while its
`requires` can never be satisfied by any caller.

```fstar
(* VERIFIES.  Useless: `pow2` does not reduce for a symbolic `m`, so the
   hypothesis `v >= pow2 (7 * (m - 1))` is never derivable from the literal
   threshold the caller actually has. *)
let lemma_nbytes_ge (v: nat) (m: nat) : Lemma
  (requires m >= 1 /\ m <= 5 /\ v >= pow2 (7 * (m - 1)))
  (ensures nbytes_of_varint v >= m) = ()
```

The failure is **not** in the solver and not in the body — an empty body has
only the statement to discharge, and SMT does that.  The defect is that
`pow2 (7 * (m - 1))` is an expression SMT cannot unify with `2097152`, so the
lemma can never fire.  The tell is a **call site**:

```fstar
let test_call (v: nat) : Lemma (requires v >= 2097152) (ensures nbytes_of_varint v >= 4)
  = lemma_nbytes_ge v 4
(* Failed to prove: v >= pow2 21 *)
```

**Rule.** For every `() : Lemma` whose `requires` mentions a *computed*
expression (a `pow2`, a `%`, an arithmetic function) rather than a literal or a
variable, write one call site in the same file.  A lemma with no call site has
discharged its statement and nothing else.  Alternatively state thresholds
against literals and do the reduction inside the proof.


## 101. `grep '^let lemma_'` is not a lemma count, and not a coverage sweep — F* has THREE declaration forms

**Verified 2026-11-07** (same codec-library audit as §100).  A count and a
coverage sweep were both built on `grep '^let lemma_'`.  Both were wrong, and
**both were wrong in the direction that looks like success.**

The library had 102 lemmas in three forms:

| form | count | missed by `^let lemma_`? |
|---|---|---|
| `let lemma_*` | 62 | no |
| `let rec lemma_*` | **31** | **YES** |
| `fn lemma_*` (Pulse) | 9 | **YES** |

So `^let lemma_` reported **62**, and `^let lemma_` + `^fn lemma_` reported
**71** — each a perfectly plausible number, each wrong, and each written into
the README as fact in a separate pass.  The prose was corrected 76 → 71 → 102
across three commits, every step "verified".

### The one command that is right

```bash
grep -rhoE '^(let|let rec|fn) lemma_[A-Za-z0-9_]+' src/*.fst \
  | sed -E 's/^(let rec|let|fn) //' | sort -u | wc -l
```

`sort -u` is not decoration: mutual-rec lemmas and a `val`+`let` pair can repeat
a name, so a raw line count over-reports, which is the *other* silent error.

### The same blind spot in a coverage sweep is worse

The sweep `for l in $(grep '^let lemma_' src/*.fst …)` reported **"all lemmas
anchored"** while the 31 `let rec` lemmas had never been examined.  Re-running
with the three-form pattern immediately found **4 unanchored** lemmas
(`lemma_is_prefix_of_self_append`, `lemma_is_prefix_of_app_ignores_tail`,
`lemma_scan_until_split_general`, `lemma_sep_by1_enc_nonempty`) — all
`let rec`, all used 3–5× by `src/`, none referenced by the anchor module.

**Rule: a coverage sweep must enumerate with the same pattern a reader would use
to find a lemma, i.e. all three forms.** If a sweep reports "nothing missing",
re-run it with a pattern that matches a superset of what it should find, and
check it finds *more* than it did.  A sweep that reports everything missing is
broken (the `\b` trap below); a sweep that reports nothing missing may be
broken the same way.

> **BSD/macOS `grep` has no `\b`.**  `grep -c "\b$name\b"` returns **0** for
> every name, so a sweep written that way reports *everything* missing — a
> broken sweep that reads as a catastrophic finding.  Use
> `-E "(^|[^A-Za-z0-9_])$name([^A-Za-z0-9_]|$)"`.  Both halves of this trap were
> hit in one audit: first the over-report (all missing), then the under-report
> (`^let` only).

### "Used in `src/`" ≠ "anchored" — and the difference is the whole point

Deletion-testing the anchors split them cleanly in two:

| lemma | deleted ⇒ | what caught it |
|---|---|---|
| `lemma_scan_prefix`, `lemma_scan_cons_no_prefix`, `lemma_no_overlap_cons` | `Types` fails (`Error 72`) | an **existing consumer** |
| `lemma_split_head` | `Types` **verifies green**; only `Test.Integration` fails | the **anchor and nothing else** |

`lemma_split_head` is the important case: no `src/` proof calls it yet (its
consumers are laws that do not exist), so an anchor is the *only* mechanism that
notices its removal.  A lemma can be load-bearing for future work and have zero
present consumers — which is exactly the case a "it's used, so it's safe"
argument gets wrong.

**Do:** deletion-test each anchor and record *which module failed*.  "It breaks
the build" is not the finding; "it breaks `Types`" vs "it breaks only the anchor
module" is.

### Do not anchor dead code

Five accessor lemmas (`opt_prefixed_*_eq`) had exactly **one** reference in the
whole tree — their own definition — and none in `test/`.  Anchoring them would
make deleting dead code fail the build, which is backwards.  **Delete them**, and
leave a comment at the deletion site so the next reader does not re-add them
speculatively.  For each candidate, the decision procedure is:

1. references in `src/` excluding its own definition = 0, and in `test/` = 0
   ⇒ **dead, delete**;
2. otherwise ⇒ **anchor, then deletion-test**.

Never a third option ("anchor it to be safe"), because that converts dead code
into permanent maintenance with a build-failure price attached to its removal.

## 102. SMT PROVES an unfolded equation but will not DERIVE it from the call — state decoders one step at a time

Verified 2026-11-07 making the canonical `digits_to_int` decoder carry
`law_fwd` (continues §89/§93/§97). **The finding cost ~40 probes across four
sessions, and three of my own published claims in that time were wrong because
of it.** It is the sharpest statement of the §89 "definition" tell.

### The one sentence

> **SMT can prove a recursive decoder's UNFOLDED equation.  It will not DERIVE
> the unfolded form from a call to the decoder.**

Every failing goal was *depth-0*: it mentioned `dec s 10 0 0` and hoped SMT
would reduce.  Every succeeding goal was *already reduced*: it was an equation
between the call and the decoder's own one-step body.

### Measured table (digits decoder, identical side conditions throughout)

| statement | result |
|---|---|
| one concrete 2-digit decode (`Seq.create`, literals) | ✅ |
| arbitrary byte, ONE digit, no suffix | ✅ |
| arbitrary byte, ONE digit, **opaque suffix `r`**, at depth 0 | ❌ |
| the SAME, stated as the reduced one-step body | ✅ |
| generic unfold with index + length + guard facts ALL supplied | ❌ |
| fully opaque tail `t`, concrete fuel `11` at depth 0 | ❌ |

### The two lemmas that make it work

```fstar
(* 1. ONE step, in reduced form.  Arbitrary s, i, a, k -- no case split. *)
let step_gen (s: byte_seq) (k: nat) (a: int) (i: nat) : Lemma
  (requires k > 0 /\ i < Seq.length s)
  (ensures dec (fun _ -> true) s k a i
         == (let b = U8.v (Seq.index s i) in
             if 0x30 <= b && b <= 0x39
             then dec (fun _ -> true) s (k-1) (a*10 + (b - 0x30)) (i+1)
             else if i = 0 then None else Some (a, i)))
  = ()

(* 2. The peel: recurse with `s` FIXED, carrying a SLICE hypothesis.
      NEVER carry `s == seq_of_list ds ++ r` -- that asks for a substitution
      between two different `seq_of_list` forms, and fails.  The slice does not. *)
let rec lemma_peel (ds: list byte) (s: byte_seq) (a: int) (i: nat) (k: nat)
  : Lemma (requires all_digits ds = true /\ k == length ds + 10
                  /\ i + length ds <= Seq.length s
                  /\ Seq.slice s i (i + length ds) == seq_of_list ds
                  /\ rest_at s (i + length ds))   (* stop succeeds here *)
          (ensures dec (fun _ -> true) s k a i == Some (acc_digits ds a, i + length ds))
  = match ds with
    | [] -> ...
    | d :: tl -> step_gen s k a i; ...; lemma_peel tl s (...) (i+1) (k-1)
```

**`step_gen` beats a 5-way concrete split** (the library's own
`lemma_varint_enc_dec_{1..5}byte` pattern): one lemma, any width.

### Two hypothesis shapes that KILL a recursion (same family as §93)

1. **A fact about the START position** cannot be threaded: `from = p` becomes
   `from = p + 1` after one step.  Carry a fact about the *input*
   (`forall i > from. ...`) instead.
2. **An INITIAL condition** cannot be threaded: `i = 0` fails as soon as the
   recursion increments `i`.  State an *invariant* (`i < nbytes`).

### Side conditions: the base case carries the spec bug

A peel's **base case** is where a wrong side condition surfaces, not the
induction — the induction just inherits it silently.  Measured twice in one
change: `Seq.append s Seq.empty == s` is **not** automatic in this F\* (needs
`Seq.lemma_eq_intro`), and the decoder's `else if i = 0 then None` branch means
"the remainder does not start with a digit" is **too weak** — a non-empty
remainder is admissible only once something has been consumed.

**Check the base case against the decoder's own branch structure before
believing any side condition.**

### Process rules this earned

- **Reproduce a probe in a CLEAN module before recording it.**  One "passing"
  probe closed only because the file's *earlier failing lemmas* had seeded the
  SMT context; alone, it failed.  Two published claims fell to this.
- **Take a recommendation as a direction, never as a statement.**  The winning
  form was the recommendation *modified by a probe*.
- **A missing `lemma_*` name is not a missing lemma.**  `FStar.Seq.Properties`
  has `slice_slice` and `slice_length` **unprefixed** (they carry `SMTPat`);
  grepping `^val lemma_slice` returns a false negative.  Grep for the *concept*.


## 103. `forall_intro` does NOT discharge a `requires` clause — let SMT prove the `forall` instead

**Verified 2026-11-08** (proving that an encoder's output satisfies a
"terminating byte past the start has a non-zero group" predicate, so that a
canonical decoder could reuse a library roundtrip proved for the *unmodified*
decoder; continues §102).

### The signal, isolated in three lines

```fstar
let lemma_per (xs: list byte) (j: nat) : Lemma
  (requires length xs >= 1) (ensures good_at (Seq.seq_of_list xs) 0 j) = ()

let test (xs: list byte) : Lemma
  (requires length xs >= 1) (ensures good (Seq.seq_of_list xs) 0)
  = C.forall_intro #nat #(good_at (Seq.seq_of_list xs) 0)
      (fun (j: nat) -> lemma_per xs j)
(* Error 19 — the hypothesis is never delivered to the lambda *)
```

`FStar.Classical.forall_intro (#a) (#p) ($_: x:a -> Lemma (p x)) : Lemma
(forall x. p x)` has nowhere to put a hypothesis: the lambda is
`x:a -> Lemma (p x)`, and any `requires` on `lemma_per` must be discharged
**inside** it from the enclosing context. In F\* latest that does not
happen — the failure is a plain `Error 19`, not an unresolved implicit, so it
reads like a proof failure.

Measured, all in one session:

| hypothesis shape | `forall_intro` delivers it? |
|---|---|
| `prop` (a `q`-style predicate), as a `requires` | ❌ |
| `n:nat` with `n >= 1` as a `requires` | ❌ |
| the same, passed as an **ordinary argument** to a `requires`-free lemma | ❌ (a `prop`-typed argument is refused: `Expected type P got type Prims.unit`) |
| the same, but **SMT proves the `forall` directly** | ✅ |

### The resolution is not a workaround

Do not restructure the lemma into `move_requires`/`impl_to_arrow` chains.
**Delete the `forall_intro`.** If the per-index facts are lemmas with
conclusions of the right shape, SMT proves the `forall` goal on its own:

```fstar
let lemma_good (nb: nat) (i: nat) (v: nat) : Lemma
  (requires ends_inside nb i v /\ v > 0)
  (ensures good (Seq.seq_of_list (enc_fwd nb i v)) 0)
  = lemma_enc_fwd_q nb i v;      (* q: all but the last are continuations *)
    lemma_nonempty nb i v;
    lemma_last_is_terminal nb i v;   (* the last byte is the terminal value *)
    lemma_terminal_pos nb i v;       (* ... which is non-zero *)
    lemma_len (enc_fwd nb i v)       (* list length == seq length *)
```

Five calls, no quantifier tactic. `forall_intro` is for goals whose *lemma
handles* have trivially-true `requires`; reach for it only after SMT has
failed on the bare `forall`.

### Two companions, both measured in the same proof

- **A `let`-bound `prop` will not unfold** for this purpose either (§91's third
  trap, now seen at a `prop` *hypothesis*): `let facts l t : prop = q l /\
  length l >= 1 /\ ...` refuses to transfer as a `()` argument, while the same
  conjunction written out at both sites verifies. If a `prop`-valued helper has
  to cross into an argument position, inline it.
- **`U8.uint_to_t` (and its siblings) are `irreducible`.** SMT will not
  round-trip `U8.v (U8.uint_to_t k) == k`; call `U8.vu_inv k` (with
  `k < 256` in context). A goal that looks like arithmetic on an emitted byte
  can be an opacity barrier.

### Process note: this cost a long run of unexplained failures

Every probe failed with the same `Error 19` and nothing distinguished them,
because the probes were accumulating in one file. Two of this change's own
rules ended it: **reproduce in a clean minimal module** (the 3-line repro
above), and **a failure needs a mechanism before it is a finding** — the
distinguishing datum was that a *requires-free* lemma inside the same
`forall_intro` verified.


---

## 104. A proved hypothesis is not necessarily the hypothesis the consumer NEEDS — check the `requires`, not the statement

Verified 2026-11-08, on the codec library's `varint` leaf (continues §94/§95).

### The one sentence

> **"I proved X and the next lemma takes X" is a two-part claim.**  Prove the
> second part mechanically: instantiate the consumer at the caller's *actual
> argument* and check the `requires` is satisfied **by X**, not just
> satisfiable in principle.

### The case

`law_fwd` must show `dec (enc v ++ r) = Some (v, r)`.  A previous session
proved exactly the fact it seemed to need:

```fstar
let lemma_encode_good (v: nat) : Lemma
  (ensures good (seq_of_list (varint_encode_go … v [])) 0)     (* about `enc v` *)
```

and the consumer was already in the tree:

```fstar
let lemma_canon_agrees (s: byte_seq) (…) : Lemma
  (requires good s from /\ …)                                  (* about the WHOLE `s` *)
```

The next session was handed "compose them; all three pieces exist and verify".
**They cannot compose.**  The caller's `s` is `enc v ++ r`, so the consumer
demands `good (enc v ++ r) 0`, and that is **false** — `good` quantifies over
every terminating byte *past* `from`, and `r` is arbitrary.  Two lines refute
it, and they verify:

```fstar
let lemma_good_not_preserved_by_append () : Lemma
  (requires good (Seq.create 1 (U8.uint_to_t 1)) 0)
  (ensures ~ (good (Seq.append (Seq.create 1 (U8.uint_to_t 1))
                              (Seq.create 1 (U8.uint_to_t 0))) 0))
  = ()
```

### Why this is §95's family and worth its own entry

§95 says *an unproved obligation is not evidence that it is hard*.  This is the
mirror: **a proved obligation is not evidence that the next step is done.**
The proof was real; the *reuse* was never checked.  The error is a modelling
one — treating the lemma's statement as the interface, when the interface is
the consumer's `requires`.

**The check costs one prose line and one instantiation.**  Before recording
"unblocked", write the consumer's `requires` with the caller's arguments
substituted, and ask whether your new fact matches it *syntactically*.

### The repair that usually follows: window the predicate

The proved fact was about a *region*, and the consumer wanted it about the
*whole sequence*.  The fix is to give the consumer the region, not to prove a
stronger global fact (which is false):

```fstar
(* the window the decoder actually reads *)
let good_upto (e: byte_seq) (from: nat) (lim: nat) : prop =
  lim <= Seq.length e /\
  (forall (i: nat). from <= i /\ i < lim ==>
    U8.v (Seq.index e i) < 128 ==> U8.v (Seq.index e i) % 128 <> 0)
```

A decoder never looks past its own stopping point, so a predicate over
`[from, lim)` is exactly as strong as one over `[from, |s|)` **for the
decoder** — and unlike the global version it survives an arbitrary suffix.
Verify this shape, too: the windowed agreement lemma needs one extra
hypothesis (no continuation byte is the *last* one consumed), and that
hypothesis is an obligation, not a freebie — which is exactly why the repaired
lemma is recorded as "a verified shape with an open obligation", not as
progress.

### ⚠ Companion trap, re-confirmed here

**An `admit ()` body verifies silently.**  The draft of this session's probe
file contained two `admit ()`s and `fstar.exe` printed

```
Verified module: VARINT_LAWFWD
All verification conditions discharged successfully
```

A grep-based no-admit gate is the only thing that distinguishes this.  Never
read "All verification conditions discharged" as "proved" — read the
no-admit check.


---

## 105. Assembling a multi-lemma law: key every helper on the ARGUMENTS, never on a `let`-bound local

Verified 2026-11-08.  This is the *mechanics* companion to §104: §104 stops you
reusing the wrong hypothesis; this stops a correct chain from failing to
compile together.  Cost ~12 rounds on one `law_fwd`.

### The failure

```fstar
  = lemma_encode_good_any v;                       (* proves good (seq_of_list (enc v)) 0 *)
    let e = seq_of_list (varint_encode_go (nbytes_of_varint v) 0 v []) in
    lemma_good_to_upto e 0 (Seq.length e)          (* FAILS: cannot prove `good e 0` *)
```

The two forms are *definitionally equal* and the lemma has just been applied.
It fails because **`good` is a `let`-bound `prop`** (§103): it will not unfold
through a local binding into an argument position, so `good e 0` and
`good (seq_of_list …) 0` are not interchangeable when `e` is a local.

### The cure

Key the helper on what you have (`v`), not on what you named:

```fstar
let lemma_enc_window (v: nat) : Lemma
  (requires v < 34359738368)
  (ensures good_upto (seq_of_list (varint_encode_go (nbytes_of_varint v) 0 v [])) 0
                     (Seq.length (seq_of_list (varint_encode_go (nbytes_of_varint v) 0 v []))))
  = lemma_encode_good_any v
```

Same for decoders: `lemma_last_terminates` produced an answer about
`varint_decode_go e`, but the caller wanted `varint_decode_go (e ++ r)`.  The
fix was a **prefix lemma** — prove once that the decoder's answer on `e`
determines its answer on `e ++ r` when it stops inside `e` — rather than
re-deriving at each use site.

### State every lemma's `ensures` in ONE form

The chain stalled four times purely on

```
Some (v, length (varint_encode_go …))        vs        Some (v, Seq.length e)
```

Each mismatch needed a bridging `assert`, and once two are in flight SMT loses
the thread (the §89 signal, from bookkeeping rather than a bad definition).
Fix the roundtrip lemma's conclusion to `Seq.length (seq_of_list …)` at the
*source*; then every downstream `lim` matches with no bridge.

### Two cheap facts that are NOT automatic

- `Seq.append s Seq.empty == s` — needs `lemma_eq_intro` (measured;
  third independent confirmation).
- `U8.vu_inv` needs a `uint_t`-typed argument and `byte` is an abbreviation it
  does not unfold: write `U8.vu_inv (k <: FStar.UInt.uint_t 8)`.

### Deletion-testing a LAW (not a lemma)

When the result is the whole chain, deleting a step can leave it green because
SMT finds the step's *statement* in context and instantiates it.  So:

- delete the **call** — green means "SMT can find it", not "not needed";
- then **neutralise the statement** (rewrite the `ensures` to something
  weaker/reflexive) and re-verify — that is the real test.

Measured: `lemma_rt_general`'s call was removable, but neutralising its
conclusion failed the law.  Both tests are needed; conflating them lets a
tautology-looking step ship.


---

## 106. A roundtrip stated at a *convenient* budget may not be usable at the real one

Verified 2026-11-08, gluing a proved core into a law (continues §104/§105).
The core proof was correct; **its statement was unusable**, and the fix was to
restate it — not to add a hypothesis.

### The shape

A decoder with a fuel/budget parameter:

```fstar
let rec dec (f: int -> bool) (s: byte_seq) (k: nat) (a: int) (i: nat) : …
  = if k = 0            then (if f a then Some (a, i) else None)   (* BUDGET *)
    else if i >= |s|    then (if f a then Some (a, i) else None)   (* INPUT  *)
    else if is_digit s[i] then dec f s (k-1) (a*10 + …) (i+1)
    else if i = 0       then None
    else (if f a then Some (a, i) else None)                       (* NON-DIGIT *)
```

Three ways to stop.  The earlier proof chose `k = |digits| + 10` — budget to
spare — so it always stopped on **INPUT** or **NON-DIGIT** and carried a
side condition `rest_at s (i + |ds|)`.

The consumer's budget is `max_len`, and `wfcv` only guarantees
`|digits_encode n| <= max_len`.  When they are **equal**, the decoder stops on
**BUDGET**, and no condition on `s` holds or is needed.  So:

| budget | stops on | side condition |
|---|---|---|
| `= |ds|` | BUDGET | **none** |
| `> |ds|` | INPUT / NON-DIGIT | the `rest_at` disjunction |

One peel cannot serve both.  **Two peels, dispatched at the call site:**

```fstar
if length ds = max_len then lemma_peel_exact  f ds s 0 0
else                       lemma_peel_budget f ds s 0 0 (max_len - length ds)
```

`lemma_peel_exact` is *shorter* — it needs no hypothesis about the remainder at
all, because `f (acc_digits ds a)` is the only thing consulted when the budget
runs out.

### The rules

- **A roundtrip proved "with headroom" is not the roundtrip the law needs.**
  Before reusing a core, write out the consumer's parameters substituted in,
  and check *which branch* the decoder takes there.  (§104 for hypotheses,
  this section for budgets.)
- **A side condition that is sometimes vacuous should be split, not
  generalised.**  Generalising `rest_at` over budgets is impossible; splitting
  the peel gives one case that needs nothing.
- **Read the decoder's `if`-chain first.**  Three stop branches here; the
  first proof only ever reasoned about two.

### Also measured (digits, this session)

- `FStar.Seq.Properties.slice_slice s i1 j1 i2 j2` — **five** args; `i2, j2`
  are offsets *within* the slice, not absolute; and `i2 <= j2` is a refinement,
  so `tl = []` fails the call and must be split out.
- Put a bound **inside** a `prop` used as a lemma argument:
  `rest_at s i := i >= |s| \/ (i < |s| /\ i > 0 /\ …)`.  Without the inner
  `i < |s|`, the definition's own `Seq.index s i` has no refinement and the
  lemma cannot even be *stated*.


---

## 107. When the CORE lemma is green and the wrapper is not, the STATEMENT is wrong — stop rewriting the proof

Verified 2026-11-08, proving the lower bound on a decoded varint's value.  This
is §89's diagnostic narrowed: §89 says "suspect the *definition*" when rlimit
250+ fails with all facts in context; this says "suspect the *statement*" when
an auxiliary lemma is **already proved** and the wrapper that uses it will not
close.

### The one sentence

> If the arithmetic/structural lemma your wrapper calls verified **first
> try**, then the wrapper's failure is in how the wrapper *phrases* its goal —
> not in the maths it is doing.

### The case

The obligation was concrete and unambiguous:

```fstar
varint_dec s == Some (v, q) /\ q >= 2  ==>  v >= 2^(7 * (q - 1))
```

The arithmetic core — `lemma_acc_lower`, "a terminator with a non-zero group
reaches `2^shift`" — verified immediately.  Three successive wrappers failed,
and **each failure was a different off-by-one in the exponent of the
`ensures`**:

| draft's `ensures` | why it was wrong |
|---|---|
| `v >= pow2 shift` | `shift` is the *caller's* shift (0 at top level), not the terminator's |
| `v >= pow2 (7 * (q - 1))` | right at the top level, wrong once recursive — the recursive frame has a different `p` |
| `v >= pow2 (shift + 7 * (q - p - 1))` | right *shape*, off-by-one when composed across the recursive call |

None of the three failed because the bound was false or hard — the same three
facts (progress, non-negative value, the arithmetic core) closed the goal
every time once the statement said the right thing.

### The tell, and how to tell it apart from §89

| | §89 (definition wrong) | this (statement wrong) |
|---|---|---|
| goal shape | your own non-recursive `let` unfolding | a *wrapper* around a lemma you already proved |
| the core lemma | does not exist / is the thing you are patching | **exists, verified first try** |
| rlimit | raising it changes nothing | raising it changes nothing either — so rlimit is *not* the diagnostic |
| what to change | the definition | the **indexing of the invariant**: switch from a relative offset (`q - p - 1`) to the target quantity's **absolute** index, so every frame states the same expression |

### Rules

- **Write the arithmetic core as its own lemma and prove it first.**  If it is
  green, you now have a hard boundary: the remaining work is statement design,
  and further proof-writing is wasted effort.
- **Prefer absolute indices over relative offsets in an `ensures` that
  recurses.**  A relative offset must be re-derived at every frame
  (`q - p - 1` becomes `q - (p+1) - 1`), and each re-derivation is an
  off-by-one waiting to happen.  An absolute index (`q - 1`) is the same term
  in every frame.
- **The dependency-width signal (§93) is the interface:** if the *recursive
  call* cannot be *stated* with the wrapper's conclusion substituted, it is a
  statement problem before it is a proof problem.


### Follow-up (2026-11-17): absolute indices are necessary, NOT sufficient

Measured while retrying the same lemma.  Applying this section's rule
*literally* — state the exponent as `7 * (q - 1)` in every frame — made
`lemma_shift_is_7p` verify first try and **removed the off-by-one class
entirely**.  The lemma still did not close, and the failure moved one node
earlier.  Two things to take from that:

1. **Two different "index" problems hide under one name.**  Fixing the
   *exponent* is not fixing the *endpoint*.  Here the conclusion had to be
   stated at the **start frame** (`shift = 0`), while every reachable frame
   computes at `shift = 7 * p`; an absolute index in the exponent does not
   move the endpoint.
2. **When a recursive `let` returns a value built from an argument, SMT sees
   that argument opaquely.**  `pow2 (7 * (p+1))` and `pow2 (7*p + 7)` are
   **different application terms**; a lemma saying they are equal
   (`lemma_pow2_add`) never *rewrites* them.  The probe that isolates this: in
   a scratch copy, keep the two forms **syntactically identical** and the
   recursive CALL is accepted; rewrite either side to the other's form and
   `Error 19` appears at that node and nowhere else.  (Scope: the *call* was
   checked, not the whole lemma — the full walk still had other obligations
   open, so this is evidence about the node, not a proof of the lemma.)  This
   is the `Z3 5.3.x lost instantiation` family (§116) with a sharper tell —
   the differing subterms **look equal on the page**.

**So the diagnostic order becomes:** (a) is the invariant absolute?  (b) is the
*endpoint* the frame the recursion's conclusion lives in?  (c) do the two
frames' terms denote the same thing by an APPLICATION the solver can see, or
only by a lemma it will not rewrite?  (c) is not fixable by more statements;
it needs a substitution (state the fact at one end and transport, §93 route 1).


## 108. A `requires` you add to make a wrapper close can BE the counterexample's description

Verified 2026-11-08 while assembling `law_bwd` for a canonical decimal decoder
(continues §106, §100).  The sharpest form of the "green but wrong" family: the
lemmas all verify, the assembly verifies, **and the law it claims is false.**

### The one sentence

> If a hypothesis is needed to make your statement **true** but no consumer's
> proof **uses** it, suspect that hypothesis is describing the
> counterexample — not a proof convenience.

### The case

`law_bwd` for `digits_to_int` is

```fstar
dec s = Some (v, r)  ==>  exists e. enc v = Some e /\ s == e ++ r
```

Assembling it from CANON (`q = ndigits v`) and a re-encoding bridge
(`slice s 0 q == seq_of_list (digits_encode v)`) required "a success consumes
at least one byte".  That step would not close, so `|s| >= 1` went into the
lemma's `requires` — and then everything verified at rlimit 40, 0 admit.

The hypothesis is the defect:

```
dc f "" 10 0 0 == Some (0, 0)        (* the decoder accepts the EMPTY input *)
digits_encode 0 == "0"                (* one byte *)
```

So on the empty input `q = 0 != |enc 0| = 1` and `law_bwd` is **false**.  The
decoder had been accepting a number's *absence* as the number `0` — a third
instance of "decoder accepts input outside the encoder's image", and a shape
the earlier sweep could not see because a sweep tests wrong *spellings*, never
a string with no bytes.

### The tell

| looks like | actually |
|---|---|
| "the wrapper needs one more bound to close" | the wrapper's goal is **unprovable**; the bound is what makes a false statement true |
| every other lemma in the file is green | they are green **because** they carry the same hypothesis |
| the hypothesis is never consumed by any proof step | nothing discharges it; it only restricts the domain |

### Rules

- **State the law unconditionally first and let it fail.**  A failure there is
  a result; a `requires` that suppresses it is a lost one.
- **When a hypothesis restricts the input, test the excluded input by hand.**
  Here `""` cost one 6-line probe.  The empty/degenerate case is the cheapest
  counterexample candidate in any decoder law (§102's base-case rule, again).
- **A `() : Lemma` body and an empty-bodied assembly both prove the
  *statement*, never its usefulness** (§100's complement).
- Corollary for sweeps: a canonicality sweep must include **the empty input and
  the single-element input**, not only malformed spellings.


## 109. Two small measured facts: re-declaring `seq_of_list`, and `match` under a known scrutinee

Both measured 2026-11-08 in the same session, both cost a restart each.

### (a) The stdlib `seq_of_list` refinement is FREE; a local re-declaration loses it

`FStar.Seq.Base.fsti` declares

```fstar
val seq_of_list (#a:Type) (l:list a) : Tot (s:seq a{List.length l == length s})
```

so `Seq.length (Seq.seq_of_list l) == length l` is **automatic**.  A module that
re-declares its own `seq_of_list` (common in self-contained probes) drops that:
measured quartet, all with `i < length ds` in scope and the goal
`i < Seq.length (append (seq_of_list ds) a)`:

| form | proves? |
|---|---|
| local `let rec seq_of_list : Tot byte_seq` | ❌ |
| local, `Tot (s:byte_seq{ length l == Seq.length s })` | ✅ **free** |
| local + `lemma_len_seq_of_list` called at the use site | ✅ |
| the same length supplied as an explicit hypothesis | ✅ |

Three modules in the probes: ` carry a
`lemma_len_seq_of_list` purely because of row 1.  **Restating the refinement
deletes the lemma.**  Row 3 also explains why `Seq.lemma_len_append` alone is
sometimes not enough: it gives the append's length, but the *operand* lengths
still have to be known.

### (b) `match f a with ...` does not reduce under `f a = true` in context

A base-case lemma stated as

```fstar
ensures dc f s k a i == (if f a then Some (a, i) else None)
```

does **not** discharge, even with `f a = true` and
`dc f s k a i == Some (v, q)` both in the context.  The `match`/`if` on a
*symbolic but constrained* scrutinee stays opaque.  Fix: state the base case
**once per branch** —

```fstar
let base_end_t (...) : Lemma
  (requires ... /\ f a = true)  (ensures dc f s k a i == Some (a, i)) = ()
let base_end_f (...) : Lemma
  (requires ... /\ f a = false) (ensures dc f s k a i == None) = ()
```

— and call the matching one inside an `if f a then ... else ...`.  This is the
same family as §102 ("SMT proves the unfolded equation, will not derive it"),
narrowed to a scrutinee the context constrains but does not substitute.

## 110. Before offering a decision, grep the spec for the requirement it falls under

Verified 2026-11-08.  Not an F\* fact — a process fact about *verified
projects*, earned here because it cost a session.

### The one sentence

> If a requirement already answers the question unambiguously, the task is to
> **apply** it and record the application; presenting it as a menu is not
> neutrality, it is inviting a re-litigation the requirement exists to prevent.

### The case

A decoder accepted the empty input, making the backward law false there.  The
research record offered three resolutions: (a) tighten the decoder, (b) record
it as an accepted exception, (c) treat the input as in-domain.  The next
session was asked to choose.

But the spec already said, in a requirement written months earlier:

> A decoder that accepts non-image input SHALL be treated as **defective and
> fixed, not as a property to record.**  … the leaf's domain SHALL NOT be
> narrowed, to make the defect unobservable.

(b) is the first sentence's negation; (c) is the second's.  **Only (a) was ever
live.**  One session was spent choosing between two forbidden options and one
foregone conclusion.

### The tell

- **Two of the options can only be taken by weakening something.**  A
  requirement forbidding weakening does not leave a menu.
- The options differ in *whether the obligation holds*, not in *how to meet it*.
  Legitimate choices are between mechanisms (guard the decoder / refine the
  type / derive the fact); illegitimate ones are about whether to keep the law.
- You are about to write "the user owes the decision" about a property a
  `SHALL` covers.

### Rules

- **Grep the spec (and the README's `[D*]`/`[S*]`/`[W*]` table) before framing
  a decision.**  In this repo the requirement names are stable
 (`the requirement`), so this is one `grep`.
- If the spec is genuinely silent, then decide — and **say which requirement
  you are reading it into**, so the next session inherits a reason rather than
  a ruling.
- When recording a decision that a document already made, record **the
  application**, not a fresh argument.  A re-argued settled question reads as
  open and will be reopened.


## 111. A lemma can be TRUE only BECAUSE the defect is there — so fixing the defect falsifies a lemma two files away

Verified 2026-11-09, fixing the decoder whose empty-input defect §108 records.
Continues §108; this is its mirror image — there the hypothesis hid the defect,
here a **neighbouring lemma silently depended on it**.

### The one sentence

> Before changing a decoder's branch, ask which of its lemmas are stated about
> the *current behaviour* rather than about the *law*; those are the ones the
> fix falsifies, and they will not show up in a grep for the change.

The fix was one conjunct at two stop branches:

```fstar
-  if k = 0 then if f a then Inr (a, i) else ...
+  if k = 0 then if f a && i > 0 then Inr (a, i) else ...
```

Everything still verified except **one** lemma, two files away from the defect,
whose single equation was

```
dec s k a i == match dec (slice s i |s|) k a 0 with
               | Inl e    -> Inl (e + i)
               | Inr (v,n) -> Inr (v, n + i)
```

It went from true to **false**, and the countercase is two lines:

```
dc "11" 0 1 1 == Some (1,1)          (* i > 0 at the k=0 stop -> succeeds       *)
dc (slice "11" 1 2) 0 1 0 == None    (* the slice restarts at i = 0 -> fails     *)
```

The equation quantifies over an *offset*, and the offset is exactly what the
new guard reads.  **A lemma stated "decode from offset `i` = decode from 0 on
the slice" is stated about the offset, so any change to an offset-dependent
guard can falsify it.**

### The isolation method (cheap, and it localises the blame)

1. Re-prove the suspect lemma against the **old** definition.  If it verifies,
   the lemma is not stale for unrelated reasons.
2. Change **one branch** and re-run.
3. The failing goal names the branch.  Here it named the `Inl`/`None` side —
   "the full decode succeeds, the slice fails" — which is the guard speaking,
   not the induction.

Without step 1 there is no control, and you cannot tell a falsified statement
from a drifted proof.

### The symptom that it is a RESTATEMENT, not a patch

Every repair attempt failed on a **range invariant**, never on the maths:

| form | what broke |
|---|---|
| `Inr` branch only | the IH no longer applies at the next offset without unfolding first |
| carry the full count, prove `slice = full - i` | needs `n >= i` **and** `n >= i + 1` established per step |
| state `n - i` | `nat` subtraction drags the bound into the `requires` |
| `dec_nat k > 0` from `k > 0` | false at `k = 1`; needs its own `k > 1` lemma, changing every caller's guard |

Four different shapes, one cause: the lemma's **contract** is offset-indexed
and the guard made the offset observable.  When each fix fails on a different
precondition and none on the theorem, stop fixing and restate the contract —
§107 again, one level up: there the exponent was relative, here the **index**
is.

### Rules

- **State an offset lemma at the offsets actually used.**  Both call sites were
  `i = 1`.  A lemma generalised to symbolic `i` was costing a range invariant
  per frame for a generality nothing consumed.
- **Prefer "decode the tail" over "decode from offset i".**  If `slice s 1 ==
  t` is already asserted at the call site, the needed fact is
  `dec s k a 1 == dec t k a 0` — a statement with no arithmetic in it.
- **A decoder fix that passes every *behavioural* probe can still break
  `src/`.**  Six inputs probed clean (`""`, `"0"`, `"01"`, `"123"`, at
  several budgets) while one lemma in the same file was false.  Behaviour
  probes do not substitute for a full re-verify.
- **Revert and record rather than leave red.**  The fix is correct; the
  restatement is not done.  A red `src/` with a half-designed lemma is worse
  than a green `src/` plus an exact countercase and two named next steps.
- Corollary to §110: applying a decided requirement is still *work*, and the
  work can be larger than the decision record predicted.  Say so in the
  ledger instead of marking the task done.

### Three process rules, each of which cost real time this session

- **Build a standalone scratch copy before restating a library lemma.**  Every
  unsuccessful attempt here was run against a *hand-retyped* copy of the
  decoder in `/tmp`, which dropped a `requires` conjunct (`a >= 0`) and
  produced failures that did not exist in the real file.  A scratch module
  that is not byte-identical to the real definition tests a different theorem.
  Either copy the definitions **verbatim** with `sed` from the real file, or
  work in the real file and revert (see the last bullet).
- **`make check` reports "Nothing to be done" on a stale cache.**  It does not
  track dependencies, so a changed `Types.fst` can look green.  Force a real
  baseline with `make check OUT=/tmp/<fresh-dir>` before and after any `src/`
  edit — otherwise "green" is the previous session's result.
- **Isolate a falsified lemma against the OLD definition first** (the
  three-step method above).  Skipping the control is what makes a falsified
  *statement* look like a drifted *proof*, and sends you rewriting tactics for
  a defect that no tactic can fix.

A fifth, from §110's family: when a task turns out larger than its record predicted, **split it into a
new sub-task** (inserted *before* the original) rather than broadening the
existing one.  The
order of the sub-tasks is the finding.


## 112. A guard that READS AN INDEX makes every same-depth restatement false — the survivor is the one that does not identity the two sides

Verified 2026-11-09, the continuation of §111.  §111 says *which* lemmas a
decoder fix falsifies.  This says **why most restatements cannot work**, so you
stop writing them.

### The one sentence

> When the new guard reads an argument (`i > 0`), the decoder becomes
> **observable in that argument at the stop**, so no lemma *equating* the two
> sides at equal depth can hold — only a lemma whose conclusion is one-sided
> (an `Inr` implication) survives.

### The case

The fix (§111) added `i > 0` at the `k = 0` stop.  Three restatements of the
shift lemma, in the order tried:

| # | statement | verdict |
|---|---|---|
| 1 | `dec s k a 1 == dec t k a 0` for all `k` | **FALSE at `k = 0`.**  `dec s 0 a 1` returns a value when `f a` (since `i = 1 > 0`); `dec t 0 a 0` rejects at `i = 0`.  The offset *is* the discriminator. |
| 2 | that + `requires k > 0` | **cannot survive the recursion.**  `dec_nat 1 = 0`, so a child frame needs the statement at `k = 0`.  This is a *depth* invariant, and `decreases` forces the depth-0 frame to exist. |
| 3 | `Inr`-only: `dec t k a 0 == Inr (v,n) ==> dec s k a 1 == Inr (v,n+1)` | **survives** — the `k = 0` disagreement is out of scope *by construction*, because nothing is claimed about the rejection side. |

### Rules

- **Classify the fix before restating anything.**  Did the guard read an
  argument that the lemma's *statement* mentions?  If yes, ask which side is
  observable, and state the lemma **one-sidedly** from the start.  Skipping
  this is why shapes 1 and 2 get written: each looks like "the same lemma,
  tightened".
- **A hypothesis that must hold at every recursion frame is a depth
  invariant, and `k > 0` is not one** when the step is `k := k - 1` and
  `k = 1` is reachable.  If the statement is false at the floor, the floor must
  be *excluded from the statement's scope*, not excluded by `requires`.
- **A hypothesis the consumer can satisfy but the recursion cannot maintain is
  a statement bug, not a missing lemma.**  The consumer here reached `k >= 2`
  only at the *top* frame; the IH still had to live at `k = 0`.
- **Recognise the tell `slice s 1 (|s|) == s`.**  When the SMT context at the
  failure contains a plainly false sequence equation, the obligation is
  **under-constrained**, and adding more `assert`s will not close it — stop
  and check the facts are *stated*, not assumed to be synthesized.

### When the survivor still will not close: list the index facts first

Shape 3 was one lemma short, and the missing lemma was not arithmetic:
**nothing in the library related `Seq.index (slice s 1 (|s|)) j` to
`Seq.index s (j+1)`.**  Every shape that relates a tail's index to a whole's
index needs it.  Before writing a sequence restatement, **write the
`index`/`slice` bridge lemma, or confirm it exists, for every such pair the
statement mentions.**  Guessing which `Seq` facts SMT will synthesise is the
single largest cost in this family of proofs.

### ⚠ CORRECTION (2026-11-09): the index bridge was NOT missing — it was
### searched for by name, in one file

This section first said "nothing in the library related
`Seq.index (slice s 1 (|s|)) j` to `Seq.index s (j+1)`".  **That was false.**
`FStar.Seq.Base.lemma_index_slice` states exactly it, and is `SMTPat`-triggered
on the goal term:

```fstar
val lemma_index_slice: #a:Type -> s:seq a -> i:nat -> j:nat{i <= j /\ j <= length s}
  -> k:nat{k < j - i} -> Lemma
  (ensures (index (slice s i j) k == index s (k + i)))
  [SMTPat (index (slice s i j) k)]
```

The search that "proved" it missing was `grep 'index_slice\|slice_index'`
**inside this project's file**.  Two rules:

- **Before writing a bridge lemma, grep the stdlib `.fsti` for the
  CONCLUSION'S SHAPE, not for a name.**  `FStar.Seq.Base.fsti` and
  `FStar.Seq.Properties.fsti` are ~600 lines each and settle the question in
  seconds.  Names in the stdlib are not uniform (§109's lesson, one level up:
  a fact lives in `Seq.Base` precisely where everyone looks in
  `Seq.Properties`).
- **`slice_slice` is `slice s 0 (|s|) == s`** — `SMTPat`'d, fires constantly,
  and is useless for outer-endpoint rewriting.  It yields an *inner* endpoint
  (`slice (slice s 0 |s|) 1 (|s|-1) == slice s 1 (0 + (|s|-1))`), never
  `slice s 2 |s|`.  A slice equation you *do* need is pointwise:
  `Seq.lemma_eq_intro` with both lengths spelled out.

### What actually blocks the `Inr`-only restatement

The blocker is **not** a slice or index equation.  Stating it at `i = 1` and
unfolding both decoders (which is mandatory — SMT proves an unfolded equation
but never derives it from the call, §102), the induction reaches the child
frame and needs `is_digit (index s 1)`, then `(index s 2)`, … — i.e.
**an `Inr`-only shift lemma must carry the digit RUN as a hypothesis**
(`forall j. …`), because it claims nothing on the rejection side and so has no
`()` to discharge a digitless branch the way an *equation*-shaped lemma does.

Rule: when a one-sided (`Inr`-only) form of a previously two-sided lemma needs
more and more head facts, **the side you gave up was carrying the invariant**.
Re-add it as a run-`forall` hypothesis, or eliminate the lemma at the consumer
— do not add one more head fact.

### The decision procedure (verified 2026-11-09, so use it FIRST)

After six failed shapes of one lemma, the move that worked was mechanical and
cheap: **delete the lemma at its consumer and write the consumer's induction.**
The obligation that will not close is a *single* equation, and it names exactly
what the lemma must say — in minutes, where restating the lemma abstractly cost
one dead end per session.

Then, having isolated the equation, **find where it is false.**  Here it held at
no index at all:

> The equation `dec s k a 1 == dec (slice s 1) k a 0` is **FALSE at `k = 0`**:
the `k = 0` stop sees `i = 1 > 0` and succeeds, while the slice's stop sees
`i = 0` and rejects.  This holds at `i = 1` as well as symbolically — so **no
restatement that equates the two decodes can hold at any `i`.**

The generalisation, and the thing to test *before* writing a restatement:

> **Ask which argument the countercase varies.**  Every failed shape here
> varied the *index* and left the *budget* free — and the countercase lived at
> `k = 0`.  The surviving hypothesis was on the **budget** (`1 <= k`), which
> puts the floor out of scope *by construction* and needs no run-`forall`.
> An equality at `k >= 1` carries the invariant an `Inr`-only form had to give
> up; an `Inr`-only form does not need the budget hypothesis.  Pick the side
> whose hypothesis the *consumer* can actually supply, and check the consumer's
> `decreases` argument for whether it reaches the countercase's value.


## 113. A decoder that reports its CURSOR is not reporting a COUNT — cross-index count linkage is false at every stop

Verified 2026-11-09, refuting the statement form §112's predecessor had proposed.
Continues §111/§112; corrects the last line of §112's table.

### The one sentence

> A decoder that returns `Inr (v, i)` at its stops reports **where the frame
> stopped**, not **how many bytes it consumed**.  So a lemma relating two
> decodes at different indices can link their counts across a **step**, but
> never **at a stop** — and a recursion that decrements the budget lands on a
> stop at its floor.

### The case

The decoder (a digit reader, `decreases k`, cursor `i`):

```fstar
if k = 0 then if f a then Inr (a, i) else ...
else if i >= Seq.length s then if f a then Inr (a, i) else ...
else <digit> -> recurse with (k-1, a', i+1)
```

Every `Inr` returns `Inr (a, i)`.  It was inferred — plausibly — that "the
consumed count **is** the index", hence two decodes at indices `i` and `j` have
counts linked by their difference.  **That half is wrong.**  Measured:

| shape | counts |
|---|---|
| same decode, **one digit step apart** | differ by exactly the offset ✅ |
| two **stops** at different indices (different inputs) | each reports its own index ❌ |

Refuted **symbolically for every digit** (so not a one-point counterexample):

```fstar
(* s = [d], a one-digit input, budget 1, cursor 0 *)
dec (slice [d] 0 1) 1 0 0         == Inr (v d - 0x30) 1   (* the premise *)
dec (slice [d] 1 1) (dec_nat 1) (v d - 0x30) 0
                                  == Inr (v d - 0x30) 0   (* the tail: a STOP *)
(* the lemma demanded count 1; the value agrees, the COUNT does not *)
```

### Why this keeps happening in this family

The failing lemma's frame is always **after a step** and the hypothesis always
looks reasonable, so the stop is invisible until the budget reaches its floor.
Three sessions in a row proposed a statement whose countercase lived at that
floor: §112's `k = 0` equality, then a "budget hypothesis" `1 <= k`, now the
count linkage.  Each is a **different variable** (index, budget, count) with the
same obstruction.

### Rules

- **Classify what `n` MEANS before linking it.**  Ask: does the stop return a
  count, or the cursor it was handed?  Read the two stop branches.  If they
  return `i`, then `n` is a position and only a *normalised* count
  (`n - i_start`, with `i_start` carried) is a quantity you can add across
  decodes.
- **Test the linkage at the floor first**, not in the middle.  Instantiate the
  statement with the smallest budget that can reach it and *evaluate both sides
  by `()`*.  This is minutes of work and it caught a form that had been proposed
  with "nine tenths proved".
- **A refutation is a shippable module.**  Hold it **symbolic in the parameter**
  where possible (`d: byte` with `is_digit d`): it generalises, and it avoids
  the `U8.vu_inv` friction a literal index would need.
- **§112's table, last line, is corrected:** an `Inr`-only restatement does
  **not** automatically survive.  What survives is a **value-level**
  implication — `dec s k a 1 == Inr v n ⟹ dec (slice s 1) k a 0 == Inr v (n-1)`
  — not an equality of `decode_result`s, and not a count linkage.
- **When the prescription is followed and the obligation MOVES rather than
  closes, stop and evaluate the goal.**  Here the plumbing fix worked exactly as
  predicted, which is what made the statement's falsity visible.  "The obstacle
  is the tool's rewrite plumbing" was wrong for the fourth session running.


## 114. A session that starts from a summary will reconstruct the GOAL as a new one — grep the decision record for the goal's own words

Verified 2026-11-09.  Not an F\* fact.  Recorded because it is the failure mode
that costs the most across sessions, and because it now has a mechanical guard.

### The one sentence

> A goal that already appears in **the recorded basis of a decision** is not a
> new goal.  Restating it as one invites a "tension" between two halves of the
> same plan, and "open" in a ledger is not "abandoned".

### The case

A project had its delivery criterion written down verbatim, inside the record
of a decision it had driven:

> *"full correctness in code and speed extracted to C … No shortcuts.  Full
> proofs."*

That sentence was **why two of three candidate designs were eliminated**.  Six
sessions then went into one lemma.  The next session read those six sessions,
inferred *"the project is stuck"*, and — when the user restated the criterion —
wrote a whole section on how the new priority "pulled against a decision already
recorded".

**Wrong in both halves.**  The goal had not changed; it was the recorded premise
of an existing decision.  And there was no tension: the strict-law work *was*
the "correctness" half and the performance ledger rows were the "speed" half.
Same plan, different rows.  What was true was a **scheduling** observation (six
sessions on one lemma; the speed rows untouched) — a fact about where effort
went, misreported as a conflict of goals.

### The mechanism, stated plainly

A summary compresses *findings* and drops *premises*.  So a session that reads
summaries inherits the conclusions and loses the criteria those conclusions were
drawn against — and then, when the criterion is mentioned, it has nowhere to
place it except "new requirement".  The record said **open**; the summary read
like **de-scoped**.

### Rules

- **Before framing anything as a change of direction, grep the decision record
  for the goal's own words.**  In this repo the goal has a name
 (`the requirement`), so it is one grep. If it appears in the basis of a
  decision, it is not new.
- **Distinguish a scheduling fact from a goal conflict.**  "This is not being
  worked on while X is" is a fact about effort.  "This contradicts what we
  decided" requires naming the decision and quoting it.
- **Make the goal have a name and a single home.**  A goal that lives in a
  session header, a ledger row, and a commit message will be re-derived
  differently in each.  Give it one requirement, and make every other mention a
  **pointer**.
- **Write the anti-drift rule into the spec**, not just the skill: *"a goal
  appearing in a ledger, an AGENTS.md header, or a commit message is a pointer
  to this requirement, never an independent definition"*, and *"'open' in a
  ledger means 'not yet done', never 'no longer wanted'"*.
- Corollary: keep session-state files (AGENTS.md and the like) **thin** —
  pointers, conventions, commands.  Narrative state belongs in the change's
  the project's own versioned findings record.  When a header grows to
  hundreds of lines of findings, it has become a second, unverified source of
  truth.


## 115. A lemma you keep PATCHING was stated about the wrong object — generalize the CONSUMER, and the lemma stops being needed

Verified 2026-11-09. The cheapest fix for a lemma
that survives five sessions of restatement is often to **delete it**.

### The one sentence

> If a lemma relates `f x i` to `f y j` and keeps being false or unprovable,
> ask whether the *caller* should have been stated at the `i` the function
> actually walks.  Then the hypothesis applies to the recursive call **on the
> same argument** and no cross-argument lemma is needed at all.

### The case

`digits_to_int_decode_go f s k a i` walks ONE sequence `s`, incrementing `i`.
A downstream lemma needed "the decode from index 1 on `s` relates to the decode
from index 0 on `slice s 1`".  Sessions tried: an equality of the two results
(refuted at `k = 0`), a one-sided slice (true, not inductive on `k`), carrying
the consumed count (refuted — see §113), and stating it at the consumer's own
sequence (reduces to the same step).

All four were restatements of the *wrong* statement.  The fix was to generalize
the **consumer** over `i`:

```fstar
lemma_digits_walk f s i ds k a     (* hypothesis speaks about `s` at index `i` *)
  ... ensures dec f s k a i == Inr (acc_digits ds a) (i + |ds|)
  = ... lemma_digits_walk f s (i + 1) tl k' a'    (* SAME `s` — IH applies *)
```

The recursive call passes the **same** `s`, so the IH applies unchanged.  The
old lemma was then **deleted**, not restated.  Cost of the whole fix: one
generalization plus one slice lemma.

### Why it works

The induction hypothesis of a generalized statement is *reflexive* on the
argument that does not change.  A statement that mentions two different
sequences (or two different indices on one) forces you to prove a relation
between them at **every** step — the accumulating-bridge failure — which is
what made four designs fail.

### The diagnostic

When a lemma's proof keeps failing at the same *shape* rather than the same
*goal*: stop rewriting the lemma.  Print the recursive call it must relate and
ask "does my hypothesis mention this exact call?".  If not, generalize the
statement until it does.

### Companion: the premise must be the one the CODE tests

The first version of the generalized walk took a stop premise written from the
*caller's* disjunction, and was **false**: the decoder's stop test is
`i >= Seq.length s`, so "the block ended" is a legitimate stop that the caller's
phrasing omitted.  I wrote a lemma asserting the missing case implied `n = k`,
then refuted it with a concrete instance (`n = 1, k = 5, rlen = 0` satisfies the
premise; `1 ≠ 5`).

> **A premise that looks like the caller's is not necessarily the decoder's.**
> Read the `if`s in the function body and mirror *those*, not the caller's
> comment about them.

## 116. Z3 5.3.x silently stops deriving facts 4.13.3 gave for free — and misreports it as a timeout

Verified 2026-11-16 on F* latest (Z3 5.3.0), moving `fstar`, the package, and
a project from Z3 4.13.3 to Z3 5.3.0 (F* made it the default in
`v2026.10.25`).  Four proofs that had been green for months broke.  All four
were **toolchain** failures, not statement errors, and all four were fixed by
naming the missing fact — none by raising a limit.

### The failure mode, and why it misleads

Z3 5.3.x is markedly more conservative about quantifier instantiation and
nonlinear arithmetic.  A goal that 4.13.3 closed by *finding* the instantiation
now comes back `unknown`, and F* renders that as:

- `Failed to prove: <goal>` with no further detail, or
- **`The SMT query timed out, you might want to increase the rlimit`**

The second message is **routinely false**.  Two measured disproofs:

| case | what "increase the rlimit" did |
|---|---|
| `Pulse.Lib.PriorityQueue` `sift_down` | `--z3rlimit_factor 4 → 16`: identical failure, identical goal |
| `a GF(256) module` `lemma_reduce_step_xor` | `--z3rlimit 240 → 1200`: **hung** (Z3 100 % CPU, 25+ min), never passed |

So: **do not treat "timed out" as evidence about budget.**

### The four measured diagnostics, in order of cost

1. **Is it the sub-lemma or the composition?**  Capture with `--log_queries`,
   then read the `@query` blocks.  In the GF256 case the sub-lemma
   (`lemma_select_xor_bool`) was `unsat` while the *goal that is exactly its
   instantiation* was `unknown` — which located the problem at the call site,
   not in the lemma.
2. **Replay the query ALONE.**  Extract the failing `@query` and hand it to
   `z3 -smt2`.  GF256's failed goal was `unsat` standalone and `unknown`
   in-script.  **That difference is the finding**: the fact is provable but
   unrecoverable amid the accumulated context.  (Do not "fix" isolate-replay —
   a query that only passes alone is not proved.)
3. **Check the solver version is even the lever.**  Replayed the same F* script
   under 5.3.0 and 5.3.3: `367 unsat / 13 unknown` vs `368 / 12`.  Upgrading Z3
   did **not** close it.  Measure this before proposing a solver bump.
4. **Only then** look at the statement.

### The fixes that worked (all "name the missing fact")

- **`FStar.Int.ones_to_vec_lemma = ()`**: `Z3` would not discover that
  `to_vec (ones n)` reduces to `UInt.to_vec (UInt.ones n)` before the
  `[SMTPat]` on the UInt lemma could fire.  Fixed by asserting the bridge
  explicitly, then calling the UInt lemma.
- **`SizeT.add`/`mul` opacity**: their results are *Pure refinements*, not
  lemmas with `SMTPat`, so `v left = 2 * v idx + 1` is consumed where `left`
  is bound and cannot be re-derived later.  Fixed by asserting the equation
  **next to the binding** (upstream later shipped the same fix).
- **A recursive `% 65521` bound**: the step needed
  `(s2 + s1') % 65521 < 65521`, a nonlinear fact it spun on.  Fixed by
  asserting the two `%` bounds per step — 36 min hang → under 3 min.

### Rule

> On a Z3 bump, a proof that fails with `Failed to prove` or a `rlimit`
> message is **presumed a lost instantiation, not a lost budget**.  Locate the
> fact Z3 no longer finds and state it explicitly.  A higher rlimit will
> either change nothing or hang.

### Corollary: a fix that works on one solver version is a fix to keep

The `ulib` bridge assert and the `SizeT` binding asserts are plain `assert`s of
true equations — they cost nothing under 4.13.3 and they are what makes the
proofs survive 5.3.x.  Prefer that shape over any `--z3rlimit` bump: limits are
solver-specific tuning, asserts are statements.

### The sharpest instance: two constants with the SAME NAME

Measured 2026-11-16.  A module defined its own

```fstar
let rec seq_of_list (l: list byte) : Tot byte_seq = ...
```

while the stdlib has `FStar.Seq.Base.seq_of_list`.  They are **different
constants**.  They are equal, provably — but only by induction.

`lemma_len` was stated over the stdlib one:

```fstar
let lemma_len (l: list byte) : Lemma (length l = Seq.length (Seq.seq_of_list l))
```

and a downstream lemma whose goal was written over the **local** one failed
with `Failed to prove`.  Z3 4.13.3 crossed between them; 5.3.0 does not.

What made this expensive is that the error is **indistinguishable from a proof
gap**: the goal printed is the decoder equation, and the missing fact is an
equality of two constants that *look identical on the page*.

**The diagnostic.** When a `Failed to prove` shows two subterms that appear
syntactically equal, check whether they are the *same* constant — grep the
module for a local definition of the function name.  If you find one, add

```fstar
let rec lemma_seq_of_list_eq (l: list byte) : Lemma (Seq.seq_of_list l == seq_of_list l) (decreases l)
  = match l with
    | [] -> Seq.lemma_eq_intro (Seq.seq_of_list ([] <: list byte)) Seq.empty
    | h :: t -> lemma_seq_of_list_eq t;
                Seq.lemma_eq_intro (Seq.seq_of_list (h :: t)) (seq_of_list (h :: t))
```

and call it.  Note the `[]` case needs the explicit normalization: 5.3.0 will
not prove `Seq.seq_of_list [] == seq![]` across the notation.  A companion
`lemma_len_local` stated over the local function is usually wanted too, since
the length fact is what the consumer actually needs.

**Rule.** Two identically-named constants in different modules are never the
same fact.  If a proof that used to close now shows a goal that "should be
reflexive", suspect the name before the arithmetic.

## 117. The local-vs-stdlib `seq_of_list` trade is REAL and cuts both ways — do not cite §109 to settle it

Measured 2026-11-19 while porting a byte-sequence type into a package.  It
**qualifies §109(a)** and the
two-constants note at the end of §116.  Read all three before touching a
`seq_of_list` proof.

### The two effects, both measured

| what the proof needs | local `let rec seq_of_list` | stdlib `Seq.seq_of_list` |
|---|---|---|
| `length (seq_of_list l) == length l` | needs a lemma (§109(a)) | **free** (it is in the `val`) |
| **the cons equation unfolds during induction** | **free** | needs the lemma *named at every step*, and often still fails |

§109(a) measures the first row and concludes "use the stdlib".  That conclusion
is right for *length* goals and **wrong for induction goals**.  A backward
lemma of the shape

```fstar
ensures (match decode bs s with Some (_, n) -> Seq.slice s 0 n == seq_of_list bs | _ -> True)
```

recurses by cons and needs `seq_of_list (b::tl)` to *reduce* to
`create 1 b ++ seq_of_list tl` **inside the goal**, at the same position SMT is
comparing slices.  A named `lemma_seq_of_list_cons` call supplies the equation
as a *separate* fact; SMT will not reassemble the slice/append algebra from it
in the goal's shape.

### The bisection that isolated it

Six standalone reproductions of one identical proof body, varying only which
`seq_of_list` is in scope.  The constants: same module preamble, same decoder,
same `type byte = U8.t`, same `open FStar.List.Tot`.

| variant | `seq_of_list` in scope | result |
|---|---|---|
| A | stdlib, `type byte` | ⛔ |
| B | stdlib, `let byte` | ⛔ |
| C | stdlib, `open FStar.List.Tot` | ⛔ |
| **D** | **local `let rec`** | **✅** |
| E | stdlib + explicit `lemma_seq_of_list_cons` bridge | ⛔ |
| F | stdlib + named count + `Some?` requires | ⛔ |

Nothing but the local definition works.  **So the choice is not stylistic:**
- if the goal is a *length* fact, take the stdlib (§109(a) applies);
- if the goal is an *induction over a cons list* whose conclusion mentions
  `seq_of_list` at the same position, take a local definition **and** add the
  length lemma — or expect to lose.

### The portable fix, when you cannot choose the definition

You usually cannot: the module already uses the stdlib everywhere else (the
`bytes` encoder in `src/` emits `Seq.seq_of_list`).  Then the only reliable
route is to bring the **local function** in as a *separate* name and prove the
equality once — the recipe at the end of §116 — and base **only the induction
lemma** on the local one:

```fstar
let rec the local seq_of_list (l: list byte) : Tot byte_seq = ...      (* local *)
let lemma_seq_of_list_v_eq (l: list byte) : Lemma              (* bridge, once *)
  (ensures Seq.seq_of_list l == the local seq_of_list l) (decreases l) = ...
```

This is the first of two routes tried for that combinator.

### Rule

**A proof that closes in a spike module and fails after porting is a
*definition-scope* difference, not a proof-text difference.**  Before rewriting
the proof, list every function the spike defines **locally** that `src/`
imports, and check whether the failing goal mentions one.  §109(a) and §116's
cousin both concern the same name — and both can be read backwards.

> **⚠ SUPERSEDED IN PART (2026-11-21 — see §120).**  The "portable fix"
> above was recommended for the package's `bytes` and **does not work there**:
> the bridge `the local seq_of_list l == Seq.seq_of_list l` is unprovable from outside
> `FStar.Seq.Base` (the probe ⛔), so "prove the
> equality once" costs an `assume`.  `bytes` was instead done by a
> **different construction** that never mentions `seq_of_list` at all.  Read
> §120 before starting a local-definition port: the cheapest fix is often not
> to port the definition.

## 118. A decoder with an `if` chain in its body will not unfold — state the success BRANCH as a lemma

Measured 2026-11-19 on a conditional text decoder.  Cost: one extra lemma per
conditional decoder.
This is the *forward* direction of §102 (§102 says SMT proves the unfolded
equation but will not derive it from the call) and the sibling of §109(b)
(a `match` under a constrained scrutinee stays opaque).

### The failure

A decoder written as a chain of guards

```fstar
let the text decoder (expected input: byte_seq) : Tot (option (unit & remainder input)) =
  let n = Seq.length expected in
  if Seq.length input < n then None
  else if Seq.eq (Seq.slice input 0 n) expected
  then Some ((), Seq.slice input n (Seq.length input))
  else None
```

and the law stated the obvious way

```fstar
let lemma_text_v_fwd (e r: byte_seq) : Lemma
  (ensures the text decoder e (Seq.append e r) = Some ((), r))
  = Seq.lemma_len_append e r;
    lemma_slice_append_prefix e r;
    Seq.lemma_eq_intro (Seq.slice (Seq.append e r) (Seq.length e)
                          (Seq.length (Seq.append e r))) r
```

fails with a bare **`Could not prove post-condition`** — no useful subgoal, no
hint that the `if` is the problem.  All three needed facts are in context and
true; the decoder simply does not reduce far enough for SMT to see it.

### The fix that works

State the **successful branch alone**, as its own lemma whose `requires` are
exactly the guards, and call it:

```fstar
let lemma_text_v_ok (expected input: byte_seq) : Lemma
  (requires Seq.length input >= Seq.length expected /\
            Seq.eq (Seq.slice input 0 (Seq.length expected)) expected)
  (ensures the text decoder expected input
             = Some ((), Seq.slice input (Seq.length expected) (Seq.length input)))
  = ()
```

SMT then **inverts** the equation — from the value back to the guards — which
is what the law needs, instead of unfolding the chain forward.

### Why stating the whole decoder does not help

Writing `dec = Some ((), slice …)` in the `requires` of the *main* lemma makes
the main lemma circular: the goal is that same equation.  The branch lemma
breaks the circle because its own `ensures` is *definitional* (it holds by
reduction at concrete guards), so it costs nothing to prove.

### Rule

**A decoder with more than one guard gets a per-branch "this input takes this
branch" lemma before any law about it.**  One lemma per conditional decoder,
written once, reused by `law_fwd`, `law_bwd` and any test.  Do not classify the
bare `Could not prove post-condition` as an arithmetic problem until the
decoder's branch structure has been ruled out — check `--query_stats` for a
goal that already contains the decoder applied to concrete-looking arguments.

## 119. A law that must quantify over `enc`'s image, not a side condition — move the value guard INTO `enc`

Measured 2026-11-21.
This is the **constructive** counterpart to §92 (a value-dependent prop cannot
be a record field) and to §91 (a "control" that never exercises the hypothesis).
Cost: one guard per decoder that has a precondition, and one length/shape lemma
for the backward direction.

### The situation

You want the paper-faithful law (PAPER §3.1), which has **no side condition**:

```fstar
law_fwd : (x) (e) (r) -> Lemma
  (requires enc x = Some e)                       (* the domain IS enc's image *)
  (ensures dec (Seq.append e r) = Some (x, r));
```

A combinator's decoder has a **precondition** the law does not state — e.g.
`satisfy p` reads a byte and checks `p`; `pure x` always returns `x`;
`count m c` reads exactly `m` elements.  Written naively, the law is **FALSE**:
the decoder applies the check to a value `enc` was allowed to produce freely.

### The two wrong fixes (both measured to fail)

1. **Put the check back in the law** — `requires wfcv x = true /\ enc x = Some e
   /\ ...`.  This is what the old conditional record did.  It works for a leaf
   but a **composite cannot spend its own `wfcv`**: `a product combinator.wfcv (fst x)` is
   a record-field projection of a value the `requires` is checked *before*, and
   a recursive codec's `wfcv` field is opaque to SMT (no mutual `Lemma` can pin
   it — `Error 133`).  This is why the conditional ABI could not carry `bytes`.
2. **State the precondition as an extra hypothesis of the combinator's law
   lemma** — it reintroduces a condition the paper does not have, and it does
   not compose (the caller of the caller must supply it).

### The fix that works, and generalizes

**Fold the precondition into `enc`'s image.**  Make `enc` fail on values the
decoder would reject, so `enc x = Some e` *implies* the precondition:

```fstar
(* satisfy p *)
enc = (fun v -> if p v then Some (Seq.create 1 v) else None)
(* pure x *)
enc = (fun v -> if v = x then Some Seq.empty else None)
(* count m c *)
enc = (fun vs -> if List.length vs = m then count_enc c vs else None)   (* count_enc_m *)
```

Then `law_fwd` is true from `enc x = Some e` alone.  **Three independent
instances in one migration** (`a predicate leaf`, `a pure/constant codec`, `a count combinator`) — it is the
defining discipline, not a one-off.  It also matches `enc : a -> option byte_seq`
having been made partial by type (§92's `[W3]`).

### The backward direction pays once, per shape

`law_bwd` needs the *unfolding* of the guard: `count` must turn
`count_enc_m c m vs = Some e` back into `count_enc c vs = Some e`, which needs
"a decode of exactly `m` returns a length-`m` list":

```fstar
let rec a length lemma (c) (m) (s) (vs) (r)
  : Lemma (requires the count decoder c m s = Some (vs, r))
          (ensures List.length vs = m) (decreases m) = ...
```

One such length/shape lemma per guarded `enc`, and then `law_bwd` is the usual
witness (the consumed prefix), which is `encf` again.  Measured: `a count combinator`
0 admit with `a length lemma`; `a product combinator`/`a sum combinator`/`a map combinator`/`a label combinator`
need **no** guard at all (`a map combinator` supplies its retract as the `iso`'s own law,
`[W5]` closed).

### Rule

**When a law is false only because the decoder rejects values `enc` still
produces, do not add a hypothesis — make `enc` partial on exactly that set.**
The idiom is `enc v = if (precondition v) then (real encoding) else None`, with
one `lemma_<dec>_len`/`_shape` to unfold it in `law_bwd`.  Reserve side
conditions for facts about the *remainder/prefix* that no `enc` can carry
(§92); a precondition on the *value* belongs in `enc`'s image.

## 120. A spike proof that will not port: first ask whether a DIFFERENT construction avoids the local definition entirely

Measured 2026-11-21 on a `many`-style fixed-byte codec; complements §117 and
is the resolution of §117's own remedy.  Cost of ignoring this: two dead routes, ~13 spike modules and
two sessions (§117's local-definition port, and §117's route 1 as a *bridge*).

### What happened

`bytes`'s spike proof could not port because its backward lemma rested on a
local `seq_of_list` (§117).  §117's remedy — port the local function, prove it
equal to the stdlib's — was tried and **failed on its own terms**: the bridge
lemma `the local seq_of_list l == Seq.seq_of_list l` is not provable from outside
`FStar.Seq.Base`, so "one equality lemma" is really one `assume`:

```fstar
(* a probe  ->  Error 19 on the base case *)
let lemma_seq_of_list_v_eq (l: list byte) : Lemma
  (ensures Seq.seq_of_list l == the local seq_of_list l) = ...
```

The fix was structural, not local: build the combinator **the way the paper
builds it**, which turns out never to mention `seq_of_list`:

```fstar
let rec a byte-list combinator (bs: list byte) : Tot (a codec record unit) (decreases bs) =
  match bs with
  | [] -> a pure/constant codec ()
  | b :: tl -> (* a product combinator (a byte-value leaf b) (a byte-list combinator tl), pair collapsed *) ...
```

It verified **first try, 0 admit, with no new lemma** — the value handed to
`a product combinator` is `((), ())` on both sides, so both laws are `a product combinator`'s own
fields applied at that pair (`unit` has one inhabitant).

### The rule

**"A proof resting on a local definition will not port" is a property of the
*route*, not of the combinator.**  Before spending a lemma (or an `assume`) to
port a local definition, ask:

1. Does a **different construction of the same combinator** avoid the local
   definition altogether?  Check the paper: a combinator built as the paper
   builds it (here `text` as `many'` over a byte alphabet, PAPER §6.1) often
   decomposes onto combinators that are *already* ported.
2. Is the local definition needed at all, or only by the **one lemma** you
   chose to port?  A backward law usually has many equational statements; the
   one over a different decomposition needs nothing extra.

If neither holds, then read §117 (local definition + its length lemma; note the
bridge caveat above).

### Corollary — a first-try port is a signal, not a formality

`a byte-list combinator` verifying first try is exactly what a correct *construction* looks
like on a settled ABI.  If a transcription fights (§117/§118 style, six probes
of bisection), suspect the construction or the route, in that order, before
suspecting the solver's budget.

## 121. A "facet" of a combinator algebra: classify it (derivation / lens / definition) BEFORE porting — and check whether its fold is a bijection

Measured 2026-11-21 over six structural facets of one combinator algebra.
Cost of ignoring this: a plan that says "each
facet is one `map`-with-`iso` step" is wrong for five of six, and one facet is
then found *unprovable* after the transcription has been started.

### What happened

A task listed six derived combinators of a codec algebra and recorded the
expectation, honestly flagged as unmeasured, that "each is one `map`-with-`iso`
step over the product/sum combinators".  Spiked in one batch, the expectation
held for **one** of the six.  The six fell into three classes:

| facet | what it actually is |
|---|---|
| `then_drop`, `drop_then` | a **lens** — project the pair's component directly, `snd`/`fst`. A `map` step would also work but must push the hypothesis through the product's two-component law; the lens closes in one step. |
| `between` | the library's own **definition** — `drop_then (then_drop open c) close`. No new proof: two instances. |
| `take n` | a **definition** — `count n token`. So a *definition*, not a derivation — no obligation at all. |
| `optional` | genuinely the **`map`-with-`iso` step**: `either a unit -> option a` is a bijection, so the `iso`'s two laws are reflexivity. |
| `choice` | **not provable *as stated*** — the condition was wrong, not the combinator. See below, and **§122**: `choice` DOES close with `disjoint_all` as a parameter. |

### The rule for classifying

Before porting a derived combinator, ask in this order:

1. **Is it a definition?**  `grep` the legacy source for `let <name> … = ` with
   no proof obligations.  If yes, it is transcription, and re-proving its
   ingredients is scope creep.
2. **Is it a lens?**  If its value type is a projection of a product the
   library already encodes, write the two body matches and thread the
   component laws — usually one step per direction, no `iso`.
3. **Is it a fold over a sum?**  Then it is a `map` step **iff the collapsing
   map is a bijection.**  This is the checkable criterion, and it decides
   provability *before* any proof attempt:

   - `either a unit -> option a` (`Inl x <-> Some x`, `Inr () <-> None`) — a
     bijection, so the `iso` exists and `map` applies: **provable**.
   - `either a -> a` — no inverse: whichever way it collapses, one of
     `iso_fg`/`iso_gf` is false on the other injective side.  So it is **not**
     a `map` step, and writing it directly fails too (below).

### The `choice` obstruction, stated so it is recognised again

The obvious direct definition — "c1 dominates", i.e. branch on
`Some? (c1.enc x)` — has a **forward law that closes** and a **backward law
that does not**.  The backward law's second branch must derive
`c1.enc x = None` from the tagged decode `sum_dec c1 c2 s = Some (Inr x, r)`,
but the tag records only *which summand's decoder ran*, never what the *other*
codec encodes.  The failure is exactly

    Failed to prove: c1.enc x = FStar.Pervasives.Native.None

> **⚠ CORRECTED (2026-11-21, §122).**  The formula written here,
>
>     choice_ok c1 c2  =  forall x.  Some? (c1.enc x) \/ not (Some? (c2.enc x))
>
> is **the wrong condition**, and it is why this section says "not provable".
> It is *disjunctive*, and the left disjunct alone makes it true — so it holds
> when **both** codecs encode the same value, the one case `choice` cannot
> resolve.  `choice` DOES close, with **disjointness**
> (`forall y. ~(Some? (c1.enc y) /\ Some? (c2.enc y))`) as a **parameter** — measured
> 0-admit.  Read §122 before acting on the "design decision" below; the
> decision has since been made the other way from what this section implies.
>
> The transferable lesson from the mistake: **a `\/`-shaped condition whose
> left disjunct can be true on its own constrains nothing.**  When a
> "disjointness" fact is written with `\/`, check it against the pair
> `c1 = c2 = fun _ => Some []` — that pair must FALSIFY it, or it is not
> disjointness.

§119's discipline still applies: the missing fact must live in `enc`'s image
**or as a parameter** — never in the law.  Two shapes were on the table:

- caller-supplied tag (`choice_tagged (is_left: a -> bool) …`) — **rejected**
  (§122): it cannot populate a record, because its backward law needs a fact
  about the particular byte string being decoded;
- `choice (h: disjoint_all c1 c2) …` as a `squash` parameter — **this one works**.

### Corollary — a fact about `enc` is not a fact about `dec`

Reconfirmed here, and worth its own line because it is the wrong first guess.
The same helper lemma closes with the **decoder** fact in `requires`

    requires c1.dec (Seq.append e1 r) = Some (x, r) /\ e == Seq.cons 0x00uy e1

and FAILS with the **encoder** fact instead

    requires c1.enc x = Some e1 /\ e == Seq.cons 0x00uy e1

SMT needs the *decoder* to unfold; an `enc` fact leaves the goal opaque.  So
when §118's branch lemma is needed, put the **decoder's** result in the
hypothesis, not the encoder's.  (Same family as §109(b): a `match` under a
constrained scrutinee stays opaque.)

### Also measured here — two more instances of §118

The `the text codec` tax recurred twice in one module, in shapes §118 does not name:

- a decoder that matches on a **tuple pattern** (`Some (Inr (), r)`) does not
  unfold; collapse it to a single outer match and an inner match on the
  payload.
- a decoder whose scrutinee is a **refolded record** (`sum_dec c (a pure/constant codec ()) s`
  where `a pure/constant codec ()` is rebuilt) does not unfold; take the decoder's *result*
  as a hypothesis.


---

## 122. A proof that will not close may have a FALSE statement — refute the premise before strengthening the proof; and a `prop` naming a fact is opaque to SMT

Measured 2026-11-21.  Cost of missing it: a full session spent
strengthening a proof of a statement that is not a theorem.

### The shape of the failure

A combinator's backward law needed

    Failed to prove: c1.enc x = FStar.Pervasives.Native.None

from `choice_ok c1 c2 x` (a "disjointness" condition inherited from an earlier
finding) plus a tagged decode.  Every tactic failed: minimal probes, `squash`
arguments, `unfold let`, `forall_intro`, naming the member fact.  Each failure
looked like a fresh clue, so the session kept going.

It never closed because **the statement is false.**  The inherited condition was

    choice_ok c1 c2  =  forall x.  Some? (c1.enc x) \/ ~(Some? (c2.enc x))

The LEFT disjunct alone makes it true, so it is satisfied when **both** codecs
encode the same value — precisely the case the combinator cannot resolve.  It
therefore entails nothing about which arm ran.

**The model, and this is the whole diagnosis — prove it in four lines:**

    let c1 : c int = { enc = fun _ -> Some (Seq.empty #byte) }
    let c2 : c int = { enc = fun _ -> Some (Seq.empty #byte) }
    let premises_consistent : Lemma
      (choice_ok c1 c2 0 /\ Some? (c1.enc 0) /\ Some? (c2.enc 0)) = ()
    (* Verified module — all three premises hold at once, so "… => False" is
       not a theorem and no --z3rlimit will ever prove it. *)

The fix was to state the condition correctly — **disjointness**:

    disjoint     c1 c2 x = ~(Some? (c1.enc x) /\ Some? (c2.enc x))
    disjoint_all c1 c2   = forall y. disjoint c1 c2 y

With that as a **parameter**, both laws verify, 0 admit, **at the default
`--z3rlimit`**, with no side condition in either law (the parameter discipline
of §119/§92).

### The rule

**When a proof will not close and its statement came from an earlier finding,
refute the statement first.**  Concretely, before the third tactic:

1. **Construct a model** of the hypotheses under which the goal is false.
   Smallest interesting pair is usually `c1 = c2` and a constant encoder.
2. If a model exists, the statement is false — stop proving, fix the statement.
3. Only if no model exists is it a proof problem, and then §118/§105 apply.

A session that had been asked to *prove* failed; a subagent asked to **bisect**
(the same instruction as "find where it breaks") found it in one pass.  **A
bisect question is a cheaper first move than a proof question.**

### Companion: a `prop` that NAMES a fact is opaque to SMT at a hypothesis

Measured with six probes when the goal *was* true.  Same statement, six
deliveries:

| how the fact reaches SMT | delivered? |
|---|---|
| inline in `requires` | ✅ |
| a `prop` **definition** in `requires` | ❌ |
| the same, `unfold let` | ❌ |
| a `prop` **argument** (not in `requires`) | ❌ |
| instantiated from a function argument (`h x`) | ❌ |
| a **`squash` argument** | ✅ |

So a `prop`-valued helper that names a fact is useless at a hypothesis.
**`squash` it** (this is also why `iso`'s inverse laws in `a codec record` are
consumed as `squash`-ed parameters, §92) or write the fact inline.  It follows
that a combinator taking such a fact should take `pf: squash (P c1 c2 …)` in
its signature — the parameter discipline and the SMT discipline agree.


---

## 123. A failing form is not diagnosed until ONE thing varies — a differential that changed two things proves nothing

Measured 2026-11-21.

### The error

A goal failed.  A syntactic rewrite (binding a term to a `let` first) made it
pass, so "this shape must be let-bound" was recorded — **and it was false.**
The rewrite was not the cause: the two formulas differed in **two** ways at
once, the binding *and* a missing bridge lemma.  Supplying the bridge made
**both** forms pass, so the binding had never been load-bearing.

    (* A and B differ in TWO ways.  A-vs-B is not a differential. *)
    let form_a () : Lemma (g (f x) == expected) = ()             (* fails *)
    let form_b () : Lemma (let y = f x in g y == expected) = ()  (* fails *)
    (* pre-supplying the bridge makes BOTH pass -> `let` was incidental *)

### The rule

**When a form fails and you already believe you know why, change that one
thing and re-run the form that was PASSING too.**

- If the previously-passing form now passes *through the stated cause*, the
  diagnosis is supported.
- If a single fix makes **both** forms pass, the forms were never
  discriminating — you varied two things.
- A fix that makes only the form you predicted pass is **not** evidence; it is
  the observation you started from.

This is §122's discipline applied to *mechanism* rather than to *statements*:
§122 says refute the statement before strengthening the proof; this says fix
the differential before recording the cause.

### Making the differential single-variable

1. **Hold the vocabulary constant.**  Both forms must spell the expected value
   identically.  `Some e` versus a concrete seq literal is a second variable
   hiding in plain sight.
2. **Pre-supply every bridge lemma to both forms** before comparing.  If both
   pass at that point, there is no mechanism to explain.
3. **Vary the one thing and watch the passing form**, not just the failing one.
4. If a mechanism survives, **state it in the narrowest class measured.**  "A
   `rec` function that returns a record does not reduce its field on
   application, so bind it first" is a claim about that shape — not about
   "expressions", which is the wider claim that turned out false.

### Companion: testing a verified tier meets taxes the proofs never met

A tier whose laws are fully proved, 0 admit, can still have **no instance
applied to a concrete value**.  Laws constrain the *pair* of functions; a wrong
encoder with a matching wrong decoder satisfies them both.  "Both laws, 0
admits" is a claim about the type-checker, and the type-checker does not look
at the output format.

Writing concrete-output tests for such a tier meets its own, independent set:

| what | cure |
|---|---|
| `Seq.append e Seq.empty` is **not** `e` to SMT (folds end in an empty tail) | `Seq.append_empty_r` |
| a `rec` function returning a record will not reduce its field applied inline | bind it to a `let` first |
| a conditional decoder's `if`-chain does not unfold in a *test* either | call the proved law, not the definition |
| a seq-literal helper lives in `FStar.Seq.Base` | `open FStar.Seq`, not `FStar.Seq.Properties` |
| a decode through two nested match ladders with a non-empty remainder does not close | not an rlimit problem — add a projection lemma; do **not** raise `--z3rlimit` (§2) |

### Why this earns an entry

A wrong *reason* on a right *verdict* is the most expensive skill error: the
next session reads a confident sentence with a plausible mechanism,
generalises it, and either works around a non-problem or "fixes" correct code.
Recorded because it happened while writing this file, not in some far module.

## 124. SMT gets an implication's CONTRAPOSITIVE for free but NOT its CONVERSE — anything needing the converse must be handed over per value

Verified 2026-11-29.

### The asymmetry, in the smallest form

    let g (c: int -> Tot bool) (h: int -> Tot (option int)) (x: int) : Lemma
      (requires forall (y: int). c y = true ==> Some? (h y))
      (ensures  c x = true ==> Some? (h x))
      = ()                                                        (* VERIFIES *)

    let h1' (c: int -> Tot bool) (h: int -> Tot (option int)) (x: int) : Lemma
      (requires forall (y: int). c y = true ==> Some? (h y))
      (ensures  Some? (h x) ==> c x = true)
      = ()                                                        (* FAILS *)

A `forall y. P y ==> Q y` hypothesis instantiates **forward**: from `P x` you
get `Q x`.  It does **not** give the converse `Q x ==> P x`, and it does not
give the contrapositive *as a usable rewrite* into `P`.  So a design that
needs "the guard accepted it" from "the result succeeded" is asking for a fact
that is **not in the hypothesis**, no matter how it is spelled.

### Why this bites *designs*, not just proofs

The pattern that fails looks reasonable: put a boolean guard on a record
field, state `guard x = true ==> Some? (f x)` as the field's law, and expect a
composite to recover `guard x = false` from "the other component's decoder
returned `x`".  It cannot.  **A one-directional soundness law is not the
biconditional the composite needs.**

Measured over four shapes of the same idea — soundness as parameters, as a
record field, `guard := Some? ∘ f` by construction, and decoder-side
completeness — all four failed at *one* assertion.  That is the tell: when
several different spellings die at the same goal, the missing fact is not
provable from anything in the record, and you should stop rewriting the
proof.

### The two rules

1. **A one-way fact does not compose into a two-way need.**  Before adding a
   `guard`/`sound`/`exact` field, ask which direction the composite actually
   consumes.  If it needs `Q x` to recover `P x`, the field must state *that*
   direction, or take `P x` as a parameter.
2. **When N different formulations fail at the same assertion, the fact is
   absent, not mis-stated.**  Fix the hypothesis (usually: take the per-value
   forward implication as a parameter) rather than re-deriving.

### Companion: the consequence for law design

Sometimes the honest answer is that the composite must take the condition as
a **parameter** even though the components each carry a related law — because
"component `a` is self-consistent" and "components `a` and `b` do not both
accept the same input" are different propositions.  The second is a fact about
the *pair* and cannot be reconstructed from per-component facts.  Taking it as
a parameter also makes the cost visible at every call site, which is where it
belongs.

## 125. A NEGATIVE test that fails for the wrong reason passes every check — assert WHERE it failed, not that it did

Measured 2026-12.

### The setup that hides the bug

When a term is supposed to be **rejected by the typechecker** — an illegal
record construction, a missing proof argument, a constraint that cannot be
satisfied — the natural test is a module that must NOT verify:

```bash
# the usual(,) insufficient check
if fstar.exe Try_it.fst; then echo "BUG: accepted"; else echo "good: rejected"; fi
```

This check is satisfied by **any** failure.  A typo, a missing `open`, a wrong
arity, an unproved obligation three lines earlier — all produce "rejected", and
all mean the experiment measured nothing.

### What actually happened

A module whose whole point was "the constructor cannot be applied without the
witness" was written with `_` for the witness and two `()`-bodied law stubs
above it.  The module indeed failed — at the **two stub laws**, which
(`fstar-proofs` §25) cannot be discharged by `()` because their `ensures` is not
`True`.  The illegal construction at the bottom was never reached.  The harness
printed `FAILED` and was happy.

**The failure was real; the reason was wrong; the test was worthless.**  This is
the negative-test mirror of §123: there, a change that *seemed* to be the cause
was not; here, a failure that *seemed* to be the subject was not.

### Rule 1 — assert the LINE, not the exit code

F\* reports the source position of each error.  Compare the reported line with
the line of the construct under test:

```bash
want_line=$(grep -n 'illegal_construction' Try_it.fst | cut -d: -f1)
got_line=$(fstar.exe Try_it.fst 2>&1 | grep -o 'Try_it\.fst([0-9]*' | head -1 | grep -o '[0-9]*$')
[ "$got_line" = "$want_line" ] || fail "failed for the wrong reason: line $got_line"
```

Only informative if it is the FIRST error, so **everything above the subject must
be discharged** — which is rule 2.

### Rule 2 — make the negative module's context fully proved

The module that must fail should fail *only* at the construct under test.  Reuse
already-proved components (real leaves, real laws) instead of writing local
stubs.  A stub that is itself unprovable silently becomes the first error and
takes the test over.

### Rule 3 — the negative control needs a positive twin, and one variable

"Rejected" is evidence only if acceptance is reachable.  Write the same
construction on a legal input, with the obligation supplied, and require it to
VERIFY:

| module | expectation | varies |
|---|---|---|
| `Accept_legal` | **VERIFIES** | obligation supplied |
| `Refuse_illegal` | **FAILS at the subject's line** | obligation absent |

Exactly one thing differs.  Without the twin, `Refuse_illegal` also "passes" if
the constructor is unusable for any reason whatsoever.

### Why this earns an entry

The procedure already existed in this skill for **deletion tests** (a control
plus a variant, with three documented traps that all fail in the *safe*
direction).  It did not exist for **type-rejection tests**, which invert the
polarity — and inverting it also inverts which mistakes are comfortable.  A
deletion test that passes wrongly makes you believe a hypothesis is redundant;
a rejection test that fails wrongly makes you believe a constraint is enforced.
Both produce a green harness and no evidence.

### Addendum (measured 2026-12-09): in F\*, only `Error 19` is the signal

Rule 1 says "assert the line".  There is an F\*-specific trap even before that:
**most errors are malformed probes, not rejections.**  A harness of the form

```bash
fstar.exe P.fst 2>&1 | grep -q Error && echo FAILS || echo PROVES
```

cannot distinguish a rejected statement from a probe that never typechecked.
Measured collisions in one session, each of which a `grep -q Error` reports as
"FAILS" (i.e. as if it were evidence the statement is false):

| error | what it actually means |
|---|---|
| **`Error 19`** | an open proof obligation — **the only signal** |
| `Error 66` | ambiguous implicit; e.g. bare `Seq.empty` as a witness, needs `(Seq.empty <: byte_seq)` |
| `Error 12` | `assert_norm` written inside a `Lemma`'s own *statement* (it is a tactic, not a proposition) |
| `Error 141` | module name does not match the file name |

So assert the class, not the presence:

```bash
if fstar.exe P.fst 2>&1 | grep -qE '^\* Error 19'; then
  echo "rejected by an open goal (signal)"
else
  echo "probe is MALFORMED -- fix it before concluding anything"
fi
```

And pay attention to a proof that *vanishes* when you fix a probe: a statement
that "verified" only because the surrounding module was ill-typed is the
positive mirror of this section — it is how a `bidir` that proved a
**refutable** statement got committed to a working tree.  A witness is evidence
only if the SAME probe fails on the mutated definition; run both.

## 126. A decision task's STATED COST can be stale — re-measure the premise before answering the decision

Verified 2026-12-03 (two independent instances in one session).

### The mechanism

A work plan often carries boxes of the form *"decide whether to do X; it costs
N"*.  The cost was written when the box was filed.  By the time anyone decides,
code has shipped, and the figure can be **wrong in either direction**:

- the work is already **done**, so the honest answer is "nothing to decide", or
- the work is **cheaper** than recorded (a refactor or test that closes it),
  so refusing on cost is refusing a cost that no longer exists.

Both instances that session were the first kind: two boxes asked whether to
extend a scope that the shipped code **already** covered, and a third claimed a
line count with the wrong sign from a measurement nobody re-ran.

**A decision is not answered until its premise is re-measured against `HEAD`.**
Answering from the box's own prose is answering a stale question.

### The rule

Before you mark a decision box done, run the command that would *refute* the
box's stated cost:

```
# the box says "X costs N lines / is not covered / will collide"
# re-measure: line count, grep -c coverage, reference count, whether both
#             symbols are still declared
```

Three outcomes, each with a different recorded answer:

| measurement | the honest record |
|---|---|
| cheaper than stated | decide from the **new** figure, and say the old one was stale |
| already done | "no edit needed — the shipped state satisfies it", with the file:line that shows it |
| more expensive than stated | decide from the new figure, and say the box undersold it |

### Why it is not §122 or §110

§122 is about a **proof** whose statement may be false — refute before you
strengthen.  §110 is about re-arguing a **settled decision** — record the
application, not a fresh argument.  This is the third thing: the *cost* attached
to an **open** decision may be stale.  Re-arguing an open decision from old
numbers is the failure; re-measuring is the fix.

### The tell

You are about to write "this is out of scope / too big / already covered"
citing a number you did not compute this session.  Compute it.

> **A negative result counts.**  If the re-measurement confirms the box's cost,
> say so and cite the command — that is a *confirmed premise*, and it is worth
> more to the next session than a remembered one.

## 127. A spike proves a SHAPE, not a module — if the target type changed, re-spike; do not transcribe

Verified 2026-12-06 (hand-off prep for a long-paused change).

### The mechanism

A proving plan often says *"combinator X is spike-proven, transcribe it"*.  But
a spike is written against **a particular record/class/interface**, and that
interface can change after the spike while the plan's wording does not.  The
spike still verifies — it is a self-contained module — so nothing flags it, and
"spike-proven" reads as "copyable".

It may not be.  If the target record now has **fewer law hypotheses** (a
relaxation someone made deliberately), the spike's proofs rest on facts the
target no longer supplies:

```
spike:  law_fwd requires wfcv x /\ enc x = Some e /\ rest_cond r      (* old ABI *)
target: law_fwd requires enc x = Some e                              (* current ABI *)
```

Transcribing the spike then yields a law obligation with an extra hypothesis —
which "typechecks with a proof" but is **not the shipped law**, or fails to
elaborate against the target record, and the failure looks like a local
transcription bug rather than an interface drift.

### The rule

**Before transcribing a spike, diff the spike's interface against the target's.**
Concretely: does the spike's `law_*` / `requires` / field list match the
record you are instantiating *today*?  If not, the spike is still valuable — it
proves the *idea* (which witness is load-bearing, which lemma the proof needs)
— but the proof obligations must be re-run against the current interface.

Two things survive a re-spike, and they are the reason not to throw the spike
away:

- **which fact is load-bearing** — e.g. "deleting this field makes the forward
  law fail in *both* branches" — a measured claim that re-proves quickly; and
- **the lemma decomposition** — same lemmas, same order, new hypotheses.

### The tell

You are about to write "this is spike-proven, just transcribe" while the plan's
verification dates from before a **deliberate ABI relaxation**.  Diff the
interfaces first; then say "re-spike, here is what survives".

> **Negative result counts.**  If the diff shows the interfaces agree, that is a
> confirmed premise and the transcription is genuinely mechanical.  Say so, with
> the diff — it saves the next reader from re-checking.

### Companion: a test harness that invokes a bare tool name needs it on `PATH`

Same session, measured: a spike runner shelled out to a bare `fstar.exe` (not
`$FSTAR`), so setting only the env var made **every** module report failure and
the runner exit non-zero — which reads as a mass regression and is not one.
Before reporting a harness failure, check that the tool it invokes resolves:
`command -v fstar.exe`.  A harness that fails *in its own invocation* is a
different thing from a harness that reports a failing module.

## 128. A guard folded into `enc` can leave `law_bwd` owing a fact NO inner law can supply — parametrize it per codec, and say so in the constructor

Measured 2026-12-06.  Companion to §119 (which says the guard moves into `enc`
and that `law_bwd` "pays once, per shape" with a length/shape lemma).

### Where §119's recipe runs out

§119's shape lemma unfolds the guard *of the combinator itself*:
`count`'s "exactly m" becomes "a decode of m returns a length-m list", provable
from the combinator's own decoder.  That works whenever the guard is about the
combinator's **own** structure.

It fails for a combinator whose `enc` forwards to an arm and adds a guard about
that **arm's output**:

```fstar
(* a first-byte-discriminated sum; the arm's ENCODING must start with a byte *)
enc (Inl x) = match c1.enc x with
              | Some e -> if |e| >= 1 && p (e[0]) then Some e else None   (* guarded *)
              | None   -> None
```

`law_bwd` must now show the arm's `c1.enc x = Some e0` **passes the guard**
(`|e0| >= 1`, `p e0[0]`).  But that is a fact about `c1`'s encoding **image**,
and **no law of `c1` mentions its image** — `law_fwd` takes `enc x = Some e` as
a *hypothesis*, and `law_bwd` concludes a witness for some `e`.  Nothing in
either direction says "every `c1.enc` output is non-empty and `p`-positive".
The fact cannot be derived from inside `c1`, however many shape lemmas you add.

### The two wrong fixes, again

- **Put it in the law's `requires`** — impossible: `law_bwd` is a record field,
  and its `requires` is fixed for every instance.  A per-arm condition cannot
  live there.
- **Put it in a `prop` helper named in the `requires`** — measured to fail
  outright: `Failed to prove: <helper> c1 c2 p x e` **with the fact literally in
  context** (§122's opacity, third sighting).  A `match` written directly in a
  `requires` fails identically.

### The fix: a `squash` PARAMETER on the constructor, quantified over the arm

```fstar
let image_left (c: codec a) (p: byte -> bool) : prop =
  forall (x: a) (e: byte_seq). c.enc x = Some e ==> (|e| >= 1 /\ p (e[0]))

let alt (c1: codec a) (c2: codec b) (p: byte -> bool)
        (pf1: squash (image_left c1 p))
        (pf2: squash (image_right c2 p)) : codec (either a b)
```

Two properties make this the right shape, and both are load-bearing:

- **it is on the ARGUMENTS, not the value** — so it is a *constructor*
  obligation, discharged once per use, not a hypothesis a caller re-supplies per
  decode.  (Same class as a disjointness parameter for a dominance-based
  choice.)
- **it is `squash`ed** — otherwise SMT will not spend it (§122), and the field
  proof will not elaborate.

Then the per-arm bridge lemma is trivial and the composite's `law_bwd` is
`c1.law_bwd` plus that guard.  Measured: two arms, both laws, 0 admit; deleting
either parameter makes `law_fwd` fail in **both** arms, so the witness is
load-bearing, not cosmetic.

### The tell, and what it costs

You are porting a combinator from a **bare-encoder** record (one whose `enc` has
no guard) to one where `enc` **forwards to an arm and guards the arm's output**.
A spike may record "this combinator needs no disjointness / no side condition
for `law_bwd`" — true on the bare-encoder record, false after the guard.
The failure surfaces **only in `law_bwd`**, so a port that gets `law_fwd` green
first will read as "half done" rather than "ABI mismatch".

Cost: every caller owes one image proof per guarded arm.  For a **fixed-output**
arm (a literal byte, a fixed-width leaf) that is one `seq_index_create`-style
lemma.  For an arm whose first/last byte **varies with the value**, it is
**impossible** — and that arm belongs behind a tag or a dominance choice, not
under an untagged discriminator.  State that in the constructor's doc comment:
a combinator with a `squash`ed image parameter is not a drop-in replacement for
the unguarded one.

### Rule

**Before porting a discriminator-style combinator to a guard-carrying record,
ask of each arm: can a lemma inside that arm prove its own encoding image?**
If not, the composite needs a `squash`ed **image parameter per arm** — a
constructor obligation, not a law hypothesis — and the spike's "no side
condition" claim does not carry over.  Check it by deleting one parameter:
`law_fwd` must fail in **every** arm, or the parameter is decoration.

## 129. A `noeq` record projection does not elaborate in a `Lemma`'s TYPE position — name the function the record holds

Measured 2026-12-06, hit twice in one session (a spike and a test module).

### The symptom

```fstar
let ab : codec (either unit unit) = alt c1 c2 p () ()

let golden () : Lemma (ab.enc (Inl ()) == Some (Seq.create 1 0x41uy)) = ()
(* Error 187: Effect Lemma used at an unexpected position
   -- or Error 19, depending on context, at the projection `ab.enc` *)
```

The traceback does not mention records; it names the projection.  The *body*
side is fine — only the **type** position fails.

### Why

`ab` was built by a combinator, so `ab.enc` is not a syntactic projection of a
literal; the elaborator must reduce it to see the function type it is applying,
and a `noeq` record's fields are opaque enough that this lands in an effect
inference failure rather than a unification error.

### The fix

**Name the function the record holds, not the projection.**  Every combinator
in this style is written `enc = some_enc_fn c1 c2 p`, so:

```fstar
let golden () : Lemma (some_enc_fn c1 c2 p (Inl ()) == Some (Seq.create 1 0x41uy)) = ()
```

This pins *the same bytes* — `some_enc_fn` **is** the field's definition — and
it elaborates.  It also keeps the test readable: the lemma names the function
whose behaviour it asserts.

### The tell

A test or lemma asserts something about `x.field` where `x` is a **combinator
application** (not a literal), and the error is an *effect* error
(`Error 187`, or `Error 19` at the projection) rather than a `Failed to prove`.
Do not start adding `assert`/`#push-options`; change the term to the function.
If you must assert through the projection, do it in a **body** (`GTot` term,
`Some? (x.field …)`) rather than in the `Lemma`'s type.

## 130. A precondition folded into `enc`'s image only works if it is a function of the VALUE — a condition on the INPUT AFTER the value has nowhere to live, and that is a design fact, not a proof gap

Measured 2026-12-06.  Companion to §119 (which says the guard moves into `enc`'s
image and that `law_bwd` "pays once, per shape") and to §128 (a guard about an
ARM's output).  This is the third case, and it is the one that cannot be paid
at all.

### The situation

`§119`'s recipe: when a law is false only because the decoder rejects values
`enc` still produces, make `enc` partial on exactly that set —

```fstar
enc v = if precondition v then (real encoding) else None
```

so `law_fwd`'s hypothesis `enc x = Some e` *implies* the precondition, and the
law needs nothing else.  It works whenever the precondition is **a function of
the value `v`**.  It does not work otherwise, and the failure is silent until
you try to state the law.

### The shape that cannot be carried

A scanner combinator — "consume the maximal run of bytes satisfying a predicate
`f`" — needs its run to be *maximal*: every byte passes `f`, AND the byte
immediately AFTER the run fails `f`.  Write the guard and split it:

| half | a function of | carryable by `enc : a -> option byte_seq`? |
|---|---|---|
| every byte of the value passes `f` | the VALUE | yes |
| the byte after the value fails `f` | the INPUT that follows | **no** |

`enc` sees only the value.  So the second half cannot be folded in, and the
minimal law

```fstar
law_fwd : (x) (e) (r) -> Lemma
  (requires enc x = Some e)                       (* guarded on the value half only *)
  (ensures dec (Seq.append e r) = Some (x, r));
```

is **FALSE**.  Machine-checked witness: `f = fun _ -> true`, value `[]`,
suffix `[1uy]`.  `enc [] = Some []` holds, the law demands `Some ([], [1uy])`,
the scanner returns `Some ([1uy], [])`.  Both sides provable, so this is a true
statement being false — not a solver budget problem.

### The tempting escape, and why it does not exist

"Then build it the paper's way, as a recursion over `nil`/`cons` partial
isomorphisms rather than a scanner."  Measured: that **does** close for
**tagged** and **input-decided** shapes (both laws, no side condition).  It
**cannot** close for a value-*recursive* codec, and the reason is a type fact:

    `product c1 c2 : codec (a & b)`      (* a BINARY product *)

so `cons $ (p * many p)` can only build a record whose value has the **same
shape at every depth**.  Writing it with a fuel counter verifies — with the
value being the per-step pair at every level, and the list it should build
living in the counter instead.  The paper never hits this because its `cons` is
applied at a **type-changing** position (`α -> (α, [α])`), which a record field
cannot be.

So the choice is: a different WIRE (tag byte per element, or a length/terminator
prefix) — or a record whose forward law carries a condition on the suffix.

### Rule

**Before folding a decoder precondition into `enc`'s image, ask whether it is a
function of the VALUE.**  If it mentions bytes that lie outside the encoding —
anything after the value, or a property of the input the value does not contain —
it cannot be carried, and no amount of proof work changes that.

Diagnose it in one step: write the guard as `enc v = if pre v then …`, and check
`pre v`'s free variables.  Only `v` means §119 applies.  Anything else means
the condition belongs either to a conditional record's law (a suffix field like
`rest_cond`) or to a different wire.

### The tell, and what it costs

You are about to write "fold the guard into `enc`'s image, as §119 says" about a
combinator whose guard describes **where the value stops in its input**.  Stop:
that guard is not about the value.  The cost is a design decision, not a proof
effort — and the decision has a floor: the bounded forms (fixed count, explicit
terminator, tag) really do carry it, so the unbounded form is the ONLY one that
needs the conditional law.  Say that, with the witness, rather than opening a
menu of candidate resolutions to a reader who is not writing the code.

### Corollary: attempt the alternative before calling the question open

The menu above was avoidable.  One spike that actually *built* the paper's
constructor — rather than reasoning about whether it could be built — answered
it, and three of four candidates turned out to presuppose a construction that
cannot exist.  **A design question with a nameable alternative should be
answered by building that alternative, not by listing shapes it might take.**

---

## 131. `Verified module` can print in the SAME run as `Error` — the error count is the measurement, not the last line

F\* does not abort on the first error.  Measured on a 1200-line module:

```
* Error 19 at M.fst(1134,27-1134,28):
  - Failed to prove: FStar.Seq.Base.length s0 = consumed r
Verified module: M          <-- printed anyway
2 errors were reported (see above)
```

A run that reads `| tail -1` sees a line that says **"2 errors were reported"**;
a run that reads `| grep Verified` sees **"Verified module"**.  Both are true
and neither is the answer.  This is the same class as "0 admits is a grep"
but it bites at the *end of a run* rather than in a scan, so it is easy to miss
even by someone who already knows that.

**Rule.** Measure a module with a COUNT, never with a tail line:

```bash
fstar.exe -c --include "$(fstar.exe --locate_lib)/ulib" --include . M.fst 2>&1 | grep -cE "^\* Error"
# 0 = verified
```

And for anything you intend to report as green, delete `M.fst.checked` first —
a stale `.checked` lets a downstream module verify against the OLD definition
(measured: it turned every mutated probe green).

### Why a tail line is seductive here

`All verification conditions discharged successfully` is a real F\* line and it
really does mean success — *when it is the only output*.  On a module with
errors it appears nowhere, so a `grep` for it looks like a sound gate.  It is
not: it is absent from a run that had **warnings-only**, too, and the caller
cannot tell absent-because-broken from absent-because-quiet.  Count the errors.

---

## 132. Porting a length-indexed Lean type to F\*: the index becomes a FIELD + an equation, and that costs you a transport in exactly one place

Lean's `structure Suffix (n : Nat) where remaining : Nat; hle : remaining ≤ n;
bytes : Bytes remaining` is a **dependent family**: `Suffix.trans t₁ t₂` takes
`t₂ : Suffix t₁.remaining` and the checker unifies the index for free.

F\*'s `seq` is not an indexed family, so the faithful port is

```fstar
noeq type suffix (n: nat) = {
  remaining : nat;
  hle       : squash (remaining <= n);
  bytes     : byte_seq;
  hbytes    : squash (Seq.length bytes = remaining);   (* the index, as a field *)
}
```

Every accessor and lemma ports under the same name, and the port reads as a
transcription — until you compose two positions at **different** indices.  There
F\* needs an explicit transport Lean never writes:

```fstar
let suffix_at (#n: nat) (m: nat) (e: squash (n = m)) (t: suffix n) : suffix m =
  { remaining = t.remaining; hle = (); bytes = t.bytes; hbytes = () }
```

### The transport you think you need, and the one you actually write

**Measured on a full port: `suffix_at` is UNUSED.  Build a fresh record
instead.**  The one place the composition happens needed a position whose fields
came *partly* from one operand and *partly* from the other, so the direct
spelling was both simpler and the only one that typechecked:

```fstar
let r' : suffix r1.remaining = { remaining = r.remaining;
                                 hle = (); bytes = r.bytes; hbytes = () }
```

**The lesson generalises past this port: when a record's fields are already the
values you want, WRITE THE RECORD.**  An index-transport function takes ONE
record and moves its index; if the fields you need come from two different
records, the transport does not apply and you will burn time trying to make it
fit.  The tell is a helper of that shape which no call site can typecheck —
delete it rather than growing it.  (A dead helper also reads as evidence that
the port needed something; it did not.)

### The lemmas that exist only because the length is a field

Because SMT cannot read a length off a `byte_seq`, the port also needs
one-line projection lemmas that Lean does not have at all:

    suffix_hbytes          Seq.length t.bytes = t.remaining
    suffix_id_remaining    (suffix_id n s).remaining = n
    suffix_drop_remaining  (suffix_drop m s).remaining = n - m
    suffix_trans_remaining (suffix_trans t r).remaining = r.remaining
    suffix_trans_bytes     (suffix_trans t r).bytes = r.bytes

**These are not proof debt and not a sign the port is wrong** — they are what a
`squash`ed field costs.  Write them once at the top of the module, with a
docstring saying which Lean projection they replace, so a reader comparing the
two libraries does not mistake them for divergence.

### Do not "fix" it by making `n` implicit at call sites

The temptation is `decode d s` with `n` inferred from a refinement.  It works
until a *negative* context (an `assert` of `decode … == []`, an existential
under `~`) has no refinement to infer from, and then you get `Error 66`
(ambiguous implicit) at a site that looks unambiguous.  Pass `#n` explicitly at
those sites, or make the argument explicit throughout — measured, both, across
~30 sites.

---

### CONFIRMED 2026-12-12, the other direction of the same port

§132's prediction was re-tested when the *Lean* tree was brought up to parity
with this F\* one.  Every item above held, and one more thing is now recorded on
the Lean side rather than here:

- F\*'s `suffix_*` projection bundle (above) has **no Lean counterpart and needs
  none** — Lean's `bytes : Bytes remaining` carries the length in the type, so
  `suffix_hbytes` is what `rfl` gives Lean for free.  "F\* has five lemmas Lean
  lacks" is the carrier, not divergence; do not port them back.
- The **reverse** asymmetry is much larger: Lean needs ~800 lines of `Nat`/`Fin`
  `cast` lemmas before its first law closes, because `splice`/`prepend` carry a
  `Nat` equality in a `cast` while `Seq.append` carries none.  That cost lives in
  the `lean` skill (§9 there) — the point for an F\* reader is that **F\* is the
  cheap side of this transport, not the expensive one.**  A port from Lean to F\*
  deletes a lemma library; a port from F\* to Lean grows one.

---

## 133. Porting a Lean `WellFounded.fix` decoder: the well-foundedness witness must reach the fold lambda, and F\*'s `.attach` equivalent is a dependent pair — which buys termination and costs the law

Measured 2026-12-12, porting a `WellFounded.fix`-based repetition decoder from a
length-indexed Lean library to an unindexed F\* carrier.  Every line below was a
failed session first.

### The shape that works — and why each piece is load-bearing

```fstar
let rec many (#a: Type) (d: codec a) (h: consumes_byte d) (#n: nat)
             (s: byte_seq{Seq.length s = n}) (r: suffix n)
  : Tot (list (list a & suffix n)) (decreases n) =
  match n with
  | 0 -> ([], r) :: []
  | _ -> ([], r) ::
         (L.concatMap
            (fun (w: (z: (a & suffix n) & squash (List.Tot.memP z (decode d s)))) ->
               let z : a & suffix n = dfst w in
               L.map (fun (xs: list a & suffix (snd z).remaining) ->
                        ((fst z) :: (fst xs), suffix_trans (snd z) (snd xs)))
                     (many d h (snd z).bytes
                           (suffix_id (snd z).remaining (snd z).bytes)))
            (attach (decode d s)))          (* <-- Lean's `(decode p s).attach` *)
```

Three facts, each measured, each of which cost a session:

1. **`attach` is the whole trick.**  Lean's `.attach` gives the fold lambda
   `hmem : (x,t) ∈ decode p s`, which is the hypothesis its `h x s t hmem`
   needs.  F\* must spell that as a **dependent pair**
   `(z & squash (memP z (decode d s)))`.  Without it the termination
   obligation (`(snd z).remaining < n`) has no hypothesis and you get `Error 19`
   — and **nothing else fixes it**, because the fact is not in the lambda's
   context, only in `decode`'s image.
2. **`h` must be APPLIED, not named.**  `consumes_byte d` is `prop`-valued, and
   §122's companion applies: a `prop` at a hypothesis is opaque to SMT.  `h x n
   s t` is what fires.  Two corollaries measured: (i) wrapping it in `squash`
   at the binder does **not** help — the shape is the problem; (ii) a *bare*
   `h (…)` as a non-final `let` gets parsed as an application
   (`Error 71: Expected a function. Got Prims.unit`) — bind it
   `let _ = h … in` or as a `squash`-typed `let`.
3. **`decreases n` — the bare implicit — is Lean's `ns.1`.**  Measured
   unnecessary: `Seq.length s`, `%[fuel;0]`, `{:well-founded}`, `dtuple2`,
   lexicographic pairs, and refining `decode`'s return type.  Do not try them.

### `match n with | 0 -> … | _ -> …` is what makes the unfold provable

`assert` on the defining equation fails; `assert_norm` fails too, over a body
that starts `([], r) :: concatMap …`.  Spreading the body over
`match n with` (which elaborates to `if n = 0 then … else …`) makes
`assert_norm` succeed.  This is the known "SMT will not unfold a recursive
`Tot` at symbolic arguments" family, with a concrete fix: **a `match` on the
measure is reducible where a bare `concatMap` is not** — the same as
the working `if fuel = 0 then [] else …` shape, which unfolds with a bare `()`
lemma body.

### What the port COSTS: `attach` and the law pull against each other

`memP w (attach l) ⟺ memP (dfst w) l` is **false as an iff** (two witnesses of
one `squash` fact are not comparable), and the one-directional version needs
`hasEq (a & suffix n)` — which is **unprovable at abstract `a`**:

    Failed to prove: Prims.hasEq (a & <record> n)

So a membership lemma through `attach` is unavailable at the generality a
`decode : codec a -> …` needs.  `attach` cannot be removed (fact 1), and the
law needs `memP` through it.  **That is a statement-level tension, not a proof
gap** — see §134 for the third, independent blocker (which is the one to fix
first, because it is a defect in the statement).

### `exists` at `prop` cannot be inverted by a `Lemma`

Measured, and it matters for any port of a Lean `∃`-shaped law: F\*'s
`FStar.Classical.Exists` is a **definition**, not an inductive.  A
`Lemma (requires exists …) (ensures …)` leaves the witness's conjuncts out of
SMT's context (`Error 19` at the elimination).  The repair is an **indexed
`Type`** — `noeq type spec_R_ty (#a #d #n #s #r #xs) = | MkSpec_R : (s0) ->
… -> spec_R_ty` with `MkSpec_R?.s0` to project — which works and is what got
past this.  It is a real design choice, not a spelling: state it in the plan.

### The four hypotheses that were tested and REFUTED

Recorded so they are not re-run: `consumes_byte` must become `squash` (NO —
the `prop` is fine, applying it is not); the measure must be
`Seq.length s`/`%[fuel;0]`/`{:well-founded}`/`dtuple2` (NO — `decreases n`);
`decreases` must be on the return type's line (NOT here — both spellings work);
recursing on the **answer list** (`decreases ls`) (NO — measured: the head call
`decode d t.bytes` is not a subterm of `ls`, so replacing the *tail* call with
`[]` still leaves `Error 19`).

---

## 134. A ported law whose statement is FALSE at the target carrier — find it with a test value BEFORE spending a session on the proof

Measured 2026-12-12, the same port.  Lean states

    (xs, r) ∈ decodeRepeat p h n s  ↔  ∃ s₀, s = r.prepend s₀ ∧ relRepeat (Rel p) xs (n - r.remaining) s₀

and the F\* transcription looked mechanical.  It is **false for a step answer**:
`many d h s r` starts at position `r`, and only the `[]` answer ENDS at `r`; a
step answer ends at a composed `suffix_trans`.  An iff pinning `r' = r` is
therefore true for `[]` and false for anything else.

**Lean's statement is not wrong** — it works because `Bytes n` makes a run's
end the only inhabitant of its index, so `r` and "where the run ends" cannot
differ.  F\*'s `byte_seq` is not indexed, so they can, and the statement stops
being true.

### The rule

**When a Lean law is transcribed across a length-indexed ↔ unindexed carrier,
find a concrete value that refutes the transcription BEFORE proving it.**
Two answers is usually enough: one list (`xs = []`) and one cons
(`xs = [x]`).  Write the counter-model as a *lemma*, not a comment — it is the
evidence, and it stays checkable.  This is §122's discipline with a
carrier-shaped trigger:

| transcribed clause | refuted by |
|---|---|
| `r' = r` | a step answer (`xs = [x]`) |
| `len s0 = consumed r` | a step answer (the split is nested) |

### What it means for the plan

A false-at-target statement is **not** a proof task and **not** a worker's
decision: restating it is a departure, and departures live in the plan's
departure table, not in a session.  Stop, write the counter-lemma, and take the
statement question to the owner.  (Doing this first would have saved two
sessions on the port above.)

---

## 135. `--report_assumes error` catches `admit` and `magic` — but NOT `assume val`, and that is how a green file shipped two assumptions

Measured 2026-12-12 on F\* `v2026.12.06`.  Cost: a spike artifact was read as a
result because its gate printed `Verified module`.

### The matrix

| planted in a module | `-c --report_assumes error` |
|---|---|
| `let f () : Lemma (1 == 2) = admit ()` | **`Error 335`** — caught |
| `let f () : int = magic ()` | **`Error 335`** — caught |
| `assume val sneaky : int -> Lemma (1 == 2)` | **`Verified module`** — **NOT caught** |
| `assume val p : prop` then using `p` | `Error 19` at the *use* — caught by accident, not by the flag |

So a `Lemma`-returning `assume` is **silent**, and it composes: the module
verifies, the flag passes, and every downstream proof depends on an axiom the
gate never named.

### The rule

**"0 admits" and "the gate is green" say nothing about `assume val`.**  The
`assume` count is a **text scan**, exactly as the admit count was before the
gate existed:

    grep -n 'assume val' *.fst

and it has the same weakness a text scan always has (§10 of the build skill):
it finds only the spellings you thought of.  When a result matters, scan *and*
read the file.

### Why this is easy to get wrong

The flag's name suggests it covers assumptions.  It does not: in F\* an
`assume val` is a *declaration*, not a warning, so there is nothing for
`--report_assumes` to report — the same mechanism that let `axiom` slip past
Lean's `-DwarningAsError=true` (Lean needed a separate `NoEscape` module
asserting `allowedAxioms`).  **Both tiers have the same hole, for the same
reason.**  If a result depends on an unproved fact, the check is a scan, and the
scan is not a gate.

### The benign-looking variant that hides best

A `squash`-typed `assume` of a fact you "obviously" believe:

    assume val step_mem_eq : squash (memP (xs, r') (many d h s r))

This is the dangerous shape: it is *true*, it is *one lemma away from proved*,
and it makes the file verify.  A reader cannot tell it apart from a proof
without grepping.  **If you cannot prove it in this session, leave it as a
`sorry`-shaped comment naming the obligation, not as an `assume`** — a comment
fails nothing, and it cannot be mistaken for progress.

---

## 136. A recursive definition's `_unfold` lemma may return a shape the consumer cannot use — state a BRIDGE lemma, and measure which lemmas are actually load-bearing

Measured 2026-12-12 while closing a membership proof.  The lesson is really
about **what to trust when a multi-step proof finally closes**: most of the
steps were not doing anything.

### The shape

A library lemma proves a recursive `Tot` definition's equation at a variable
position:

    many_unfold d h s r
      : Lemma (many d h s r == (if n = 0 then … else ([], r) :: concatMap (fun w -> …) (attach (decode d s))))

The consumer needs `memP y (many d h s r)`, and the membership lemma it has is

    concatMap_memP f l y : Lemma (memP y (concatMap f l) <==> ∃ x. memP x l ∧ memP y (f x))

Citing `many_unfold` and then `concatMap_memP` **fails with `Error 19`** even
though every hypothesis is in the context dump.  The `_unfold` lemma's body is
a *literal* — the `fun w -> …` must be syntactically the `f` you pass to
`concatMap_memP`, and the outer `([], r) :: …` must line up with `memP`’s two
cases.  Definitional equality is not enough for SMT to orient it.

### What fixes it

A **bridge lemma** restating the unfold in the consumer's exact shape:

    val p46' : unit -> Lemma (many d h s r == ([], r) :: L.concatMap g (attach (decode d s)))

and then the membership goes through, with **`let l = attach (decode d s)` bound
to a name** so both sides mention the same term.

### The part that is the actual lesson: measure each step

The proof that closed had **six** steps.  Deleting them one at a time:

| step deleted | result |
|---|---|
| the bridge lemma `p46'` | **`Error 19`** — load-bearing |
| `exists_intro … v2` | `Verified` — **not** load-bearing |
| `v2_mem ()` | `Verified` — **not** load-bearing |

Three of the steps looked essential (and the session's own notes *claimed* the
`exists_intro` was the fix) and two were not.  **A proof that closes after you
add a step tells you nothing about whether that step did anything** — the same
trap §123 records for a differential that changed two things.

**The rule:** when a multi-step proof finally closes, delete each step and
re-run. Keep a step only if deleting it breaks the proof, and write the
surviving reason down. A "fix" that was actually incidental becomes a false
lesson in the next session's notes — this section was first written the wrong
way round and had to be corrected before it was committed.

### Companion, measured: `==` does not transport `memP` here

`l1 == l2` does **not** give `memP y l1 <==> memP y l2` when the element type
is a dependent pair with a `squash` field — equality there is target equality
and the proof field blocks the transport.  So "rewrite with the equality you
proved" is unavailable; carry the membership at the shape you need.

---

## 137. "I tried it and it failed" is not a refutation — the failure was a TYPE error you misread as TERMINATION, and the fix was naming the fold body

Measured 2026-12-12, the same port as §133/§134/§136, second session on it.
This one is about the *reporting*, not the proof: it is how a false negative
got written into a plan as "the lead is refuted".

### The false conclusion

Two spellings of a `concatMap`-based recursive decoder failed.  Both failures
were recorded as `Error 19` "Could not prove termination", and the plan was
updated with **"`attach` is load-bearing for termination; the replacement lead
is REFUTED."**

**It was not.**  A third spelling verifies with 0 admits — the same witness
record, the same `h`, the same `decreases n`, differing only in **the fold body
being named**.

### What actually happened

| spelling | error reported | error actually produced |
|---|---|---|
| inline anonymous lambda as the `concatMap` body | claimed `Error 19` | **`Error 54`** — a *type* error on the record argument |
| manual `h (fst z) n s (snd z) ()` | claimed `Error 173`, "the enrichment adds an argument" | `Error 173` — but the **`()` was the author's own bug**: it supplies the enrichment's extra argument by hand |

Naming the body fixes the first:

```fstar
let rec many2b #a d h #n s r : Tot (list (list a & suffix n)) (decreases n) =
  match n with
  | 0 -> ([], r) :: []
  | _ ->
    let k (w: step_ws_t #a d s) : Tot (list (list a & suffix n)) =
      step_mem w;                     (* makes memP an explicit fact in k's context *)
      L.map (fun (xs: list a & suffix (w.sw_t).remaining) ->
               (w.sw_x :: fst xs, suffix_trans w.sw_t (snd xs)))
            (many2b d h w.sw_t.bytes (suffix_id w.sw_t.remaining w.sw_t.bytes))
    in
    ([], r) :: L.concatMap k (step_ws #a d #n s)
```

`Verified module`, 0 `admit` / 0 `assume val`.

### The controlled experiment that should have been run FIRST

Each variant differs in ONE thing — this is what turns "it failed" into a
mechanism:

| variant | membership field | `h` applied | result |
|---|---|---|---|
| named body, both present | yes | yes | **Verified** |
| same, without an explicit `step_mem` | yes | yes | **Verified** |
| record **minus** its `memP` field | **no** | yes | **`Error 19`** termination |
| `h` **not** applied | yes | **no** | **`Error 19`** termination |

So the requirement is: **`h` applied AND a `memP` fact in the fold lambda's
context** (exactly §133 facts 1 and 2).  A dependent-pair `attach` supplies the
fact one way; a record with a `squash`ed membership field supplies it another
way, by **projection**, with no `hasEq` on the element type.  Both work.  The
claim "`attach` is load-bearing" is therefore false; "a membership fact is
load-bearing" is true.

**Why this matters beyond this port:** the false conclusion would have closed a
lead that is the only route around an unprovable `hasEq` obligation, and the
next session would have trusted it.  A refutation is a *positive* claim and it
needs a positive artifact.

### The rule

1. **Distinguish `Error 19` (the goal you meant) from every other code before
   calling a spelling refuted.**  §125 already says this for probes; it applies
   to `let rec` bodies too.  `Error 54` is a type mismatch; `Error 173` is an
   argument-count mismatch that may be *your* extra `()`; only `Error 19` at the
   goal you were attacking is the signal.
2. **Before declaring a spelling impossible, try the *named* form.** F\*'s
   elaboration of a higher-order argument differs materially from a named `let`
   with an explicit `Tot` return type.  Anonymous-lambda and named-`let` are not
   interchangeable, and the difference shows up as a *different error code*.
3. **A failed attempt must be recorded as an artifact, not as prose.**  Here the
   findings file described four decoder variants; the artifact contained none of
   them, and two cited probe files were never backed up.  Per §135/§136 the
   artifact is the evidence — **if the code is not in the file you kept, you
   have not measured it.**
4. **Write the negative controls.**  `Member field removed → Error 19` and
   `h not applied → Error 19` are what make the surviving spelling a mechanism
   rather than a lucky arrangement.  Without them, "it verifies now" is as
   uninformative as "it failed then".

## 138. An existential's WITNESS reaches the goal only through `forall_to_exists`, not `exists_elim`

**The problem.**  You have `h : squash (exists x. p x)` and the goal is
`exists x. q x` where `q` is about *the same witness* — you must use `x` twice,
once to get `p x` and once to exhibit it in the goal.

```fstar
(* Does NOT work: the continuation's goal cannot mention the witness *)
C.exists_elim goal #a #p h (fun (x: a{p x}) -> ...)   (* goal : prop, fixed *)
```

`C.exists_elim`'s continuation is `x:a{p x} -> GTot goal`, and `goal` is a
*closed* `prop` with no `x` in it.  So a later `C.exists_intro q t` has no `t`
to unify with — the witness was abstracted away the moment you entered the
continuation.  The symptom is an open existential goal that looks exactly like
the one you started with.

**The mechanism.**  State the whole rule instead:

```fstar
let elim_keeps (#a: Type) (p q: a -> prop)
               (h: squash (exists (x: a). p x))
               (f: (x: a) -> Lemma (requires p x) (ensures q x))
  : Lemma (ensures (exists (x: a). q x)) =
  C.forall_to_exists #a #p #(exists (x: a). q x)
    (fun (x: a) -> C.impl_intro #(p x) #(exists (x: a). q x)
                     (fun (hx: squash (p x)) -> (let _ = f x in C.exists_intro q x)));
  h
```

`C.forall_to_exists` is `(forall x. p x ==> r) ==> (exists x. p x) ==> r`, so with
`r := exists x. q x` the witness flows into the goal.  This is the same idiom
`memP_pdprod_go_intro` uses (`forall_intro` + `move_requires`).

**Measured, not argued:** with `exists_elim` the goal stayed open (`Error 19`);
with `elim_keeps` it closed.  Use this whenever a lemma's conclusion is
`exists` and the body needs the witness for a second fact.

## 139. Inside a `match` arm, the scrutinee equality is NOT a usable rewrite — state the goal over the DESCRIPTION

**The trap.**  Proving a lemma by `match d with | D1 a b -> ...`, the goal
mentions `d`, but every helper you have concludes about `D1 a b`:

```fstar
match d with
| S.Seq #ca #cb d1 d2 ->
    assert (S.Seq d1 d2 == d);   (* this PROVES *)
    helper ...                    (* still Error 19: the goal says `decode d` *)
```

`assert (S.Seq d1 d2 == d)` succeeds, and is still useless: the goal's
`decode d` does not get rewritten to `decode (S.Seq d1 d2)`.  Adding more
asserts does not help.

**The fix — parameterise the helper by the description, not its constructors:**

```fstar
(* not: let seq_goal (#ca #cb) (d1: codec ca) (d2: codec cb) ... *)
let seq_goal (#a: Type) (d: S.codec a) ... : prop = ... S.decode d ...
```

Then inside the arm you pass `d` — the goal's own description — so the helper's
conclusion is *literally* the goal.  No rewrite is needed because there is
nothing to rewrite.

**Why this is easy to miss:** the constructor-parameterised version is the
natural first spelling (it is how you think about the case), and it works fine
as a standalone lemma.  It only fails at the point of use, inside the `match`.

## 140. F*'s `==` needs no `deq`; `=` does — and that decides whether a lemma is polymorphic

**The fact.**  For `x : option (a & nat)` with `a` an abstract `Type`,
`x = Some (v, c)` requires `deq (option (a & nat))` and fails with
`Expected type Prims.eqtype got type Type0`.  `x == Some (v, c)` needs nothing.

**Where it bites.**  Porting a Lean lemma that spells its hypothesis
`decodeOne d a i = some (x, c)` — Lean's `=` is `Prop` equality and needs no
instance, so the statement is unconditionally polymorphic on the Lean side.  In
F* the faithful transliteration with `=` is *not* polymorphic, and adding a
`deq a` requirement narrows the lemma for no reason.  Write `==`.

This is the same class as the `pure` dictionary row: a spelling that compiles
for a concrete type and silently restricts a general one.

**Corollary, also measured:** a hypothesis that mentions `length s - i` needs
`i <= length s` stated explicitly — `nat` subtraction is truncated, so SMT
cannot derive the bound you meant, and the goal becomes ill-typed rather than
merely unproved.

## 141. A pointwise equality does NOT give a `seq` equality — prove the extensionality step as its own lemma

**The trap.**  You prove `forall (k: nat{k < n}). f k == g k` and expect
`f == g` to follow by SMT.  It does not (measured: `Error 19`).  `Seq.seq` is
abstract; equality of sequences is a separate proposition from pointwise
agreement, even at equal lengths.

**The step you need, spelled out:**

```fstar
Seq.Base.lemma_len_slice s m n;                       (* length of the slice *)
Seq.Base.lemma_eq_intro f g                            (* pointwise -> == *)
```

Have both the length fact and the pointwise fact in scope **before** calling
`lemma_eq_intro`, and mind which direction `lemma_index_slice` gives you: it
says *index of a slice* = index of the original, which is usually the wrong
direction for a goal written the other way round.  When the goal pushes the
`==` through a recursive function, prove the pointwise statement by induction on
that function and only then lift it.

**Lean comparison worth knowing:** if the carrier is a *function*
(`Bytes n = Fin n -> UInt8` as in Lean), `Bytes.ext` is pointwise and all of
this collapses to one `simp`.  An abstract `seq` pays the full price.  This is
the concrete cost behind "put the length in the type": it is not ergonomics,
it is which extensionality lemmas you get for free.

**And the non-vacuity discipline that caught a wrong lemma:** after proving
"every decode answer's bytes are the slice at its consumed count", mutate the
consumed count (`= c` to `= c + 1`) and confirm the module goes to `EXIT=1`.
An existential conclusion (`exists t, memP (x,t) … /\ consumed = c`) can stay
GREEN under that mutation if the `exists` is satisfied by a *different*
position — I hit exactly that, and the fix was an extra conjunct pinning the
witness (`r.bytes == arr_to_bytes s (i+1)`).  **An `exists` conclusion that
does not pin its witness to a unique object is a vacuous statement.**

## 142. A piped exit code is `tail`'s, not the compiler's — read `$?` directly

`fstar.exe … | tail -20` reports **tail's** exit status.  Every "EXIT=0/1"
measurement in this skill was read from `$?` immediately after the compiler,
with output redirected to a file — never through a pipe.  (For the related trap
that `Verified module` can share a run with `Error`, see §131; the two together
mean: **quote the exit code and the error count, and nothing else.**)

## 143. Pulse: a `fn` cannot recurse, but the DECODER does not have to be a `fn`

When a recursive interpreter is needed in a verified C tier, `Error 72`
("Identifier not found" — a `fn` is not in scope in its own body) reads like a
blocker on the design.  It is a constraint on **one artifact**, not on the
problem: write the recursion as a `Tot` function (which compiles to nothing in
the extracted C when the `fn` is pinned to it), and have the `fn` whose body is
a direct call to that function carry the postcondition
`r.ok == (step s i).ok /\ r.value == (step s i).value /\ r.next == (step s i).next`.

Measured benefits of that shape: the semantics exist once, so a mutation in the
`Tot` function breaks the `fn`'s proof by construction, and there is no second
"mirror" function to drift.  A polymorphic answer record
(`type ans (a: Type) = { ok; value: option a; next }`) **does verify inside a
`fn` and does extract to C**, so "polymorphic so it cannot extract" is not a
reason to duplicate a type per leaf.

## 144. An `exists` conclusion must pin its witness — `exists_intro` is needed only for a computed one

Two facts, both measured on existential goals:

- **F\* introduces an `exists` itself only iff the witness is already NAMED**
  in the context.  With the term in scope, no tactic; with a witness you have to
  construct (`Some`, a fresh position, a computed index) you need
  `FStar.Classical.exists_intro` (or `intro` at the right arity).
- **`Classical.exists_elim` cannot be used when the goal mentions the witness**:
  a later `exists_intro` then has nothing to unify against.  State the
  eliminator through a goal that keeps the witness reachable — a `forall`-shaped
  helper whose conclusion is `exists x, q x` — rather than eliminating into the
  goal directly.  (This was the whole difficulty in one composite proof; the
  fix was one helper, not a longer tactic block.)

**And the vacuity check that goes with it:** an `exists` whose witness is not
uniquely pinned survives a mutation.  Measured: `exists t, memP (x,t) ... /\
consumed = c` stayed GREEN when the law was mutated to `consumed = c + 1`,
because a *different* `t` satisfied it.  Pin the witness with an extra conjunct
(`t.bytes == the slice at i`) and re-run the mutation.

## 145. `Seq` extensionality is a lemma, not a tactic — and `match` hides your rewrite

- **A pointwise equality does not give a `seq` equality.**  You need
  `Seq.Base.lemma_eq_intro f g` for the `==`, and a length fact first
  (`lemma_len_slice`).  Have both in scope before calling it.  A
  `byte_seq`-shaped carrier pays this; a *function* carrier (`Fin n -> UInt8`)
  gets `funext`/`Bytes.ext` for free.  That is the concrete price of putting the
  length in the type.
- **Inside a `match` arm, `d == Seq d1 d2` is not usable as a rewrite** on the
  goal (measured).  State the arm's goal as a **named top-level predicate over
  the description** and let the equality be a hypothesis; then the existential
  target is literally the goal, and the rewrite lands.
- **`assert (fits2 s i && headroom i 2)`** is how a `step`'s success branch is
  exposed: unfold it with the guard stated in the goal rather than by `simp` on
  a conditionally-defined function.

## 146. Pulse/Custard: what actually extracts, measured

| shape | measured |
|---|---|
| flat tagged description, one node type | extracts to a **C enum** |
| **self-recursive** description (`X & X`) | `Error 368` — "A C struct cannot contain itself by value. Use an explicit pointer (a Pulse ref, array or box)" |
| arena description (children as indices) | extracts; struct of indices |
| **recursive `fn`** | `Error 72` — "Identifier not found": a `fn` is not in scope in its own body |
| function **field** in a C-visible struct | extracts |
| `ans a = { ok: bool; value: option a; next: U32.t }` | verifies inside a `fn` **and** extracts; polymorphic answer, no per-type duplication |

So a recursive decoder cannot be a `fn`, but it does not need to be: put the
recursion in a `Tot` function and **pin** the `fn`'s `ensures` to that function's
result.  One semantics, and a mutation in the `Tot` function breaks the `fn`'s
proof by construction rather than by a second copy drifting.


## 147. `Error 228` "Expected a term with a non-informative type" is Pulse's

Measured 2026-12-14: in a `#lang-pulse` `fn`, a `let`-bound expression that
reads an `erased` value (a `seq` ghost, `s0`) — even through a `Tot` function
that takes `seq U8.t` — is **`Error 228`** at the `let`.  The message names the
expected type, not the cause; the cause is that the RHS is not allowed to depend
on the ghost in a runtime bind.  Workaround: `GTot` spec function named only in
the `ensures`, `assert (pure (x == spec s0 i))` for the link, runtime value from
pulse reads.  (Not the typeclass `Error 228` from the Lean-port notes — same
number, different checker.)

## 148. Resolving `invariant` goals from pulse conditions

A Pulse `while` condition `let f = R.(!fuel); U32.gt f 0ul` reaches the body as
`true == (U32.gt fv 0ul)` — SMT has the equation, not the conjunct.  Goals that
need the conjunct (`fv > 0` for `U32.sub fv 1ul`'s bound, or `spv < n` for
`U32.add spv 1ul`) fail `Error 19` unless the fact is *derivable from a total
function*: write the update as a clamp (`inc_le v n` with `v < n` → `add v 1`
else `v`), or put the guard on the invariant as `v <= n` and the update as the
clamp.  Measured on a stack-pointer increment: `sp := U32.add spv 1ul` under
`spv <= n_nodes` → `Error 19`; `sp := inc_le spv n_nodes` → verifies.

## 149. A tie lemma that fails 4× is a FALSE STATEMENT, not a hard proof — tie to `decode_arena`, not `dec_st` (measured 2026-12-15/16)

A runtime "frame machine" (`FAlt`/`FIso` frames pushed on a ghost stack) was
stated as `dec_m k i st == S.dec_st k i (ghst st)` and failed `Error 19`
**four times**.  The statement is FALSE with an Alt/Iso frame on the stack:
`dec_st`'s Alt recurses on an EMPTY stack while `dec_m` carries `st` in
`fhist`; `dec_st`'s Iso clause calls `decode_arena` while `dec_m` walks the
child and checks `ap` on the answer byte.  **The fix is a different statement.**
`dec_st` is ALREADY tied to `decode_arena` (`dec_st_root`), and `decode_arena`
to the spec (`arena_ok`), so the chain `decode ⇐ arena_ok ⇒ decode_arena ⇐
dec_st_root ⇒ dec_st` is complete and a `decode_one_mem`-shaped law over the
arena is a 3-line composition.  The frame lemma is not needed.

**Rule:** after the 2nd `Error 19` on the SAME statement, stop proving it and
check the statement against the semantics — a wrong statement fails at every
rlimit and every tactic.

## 150. The runtime Alt/Iso shape is a UNIFORM entry record — no ghost frame (measured 2026-12-16)

The ghost step machine covers all seven by PEEKING the spec (`decode_arena`,
`dec_st`), which a `fn` cannot call.  The runtime shape that WORKS is a
3-word stack entry `{fk; fa; fi}`: seq → decode `fa` at the answer cursor;
**alt → on FAILURE backtrack to `fa` at the SAVED cursor `fi`; iso → POST-CHECK
`answer = fi + 1 && apply s[fi] <> None`.**  The frame's rule is applied to
the *outcome* (`option nat`) of the node above (`Some -> pass / None ->
backtrack`).  A uniform record (not two frame kinds) — the entry is runtime
data only, no ghost frame, so the tie is to the outcome, not a stack shape.

## 151. `decode_arena_genuine` — the genuine-bytes lemma, proved by splitting the halves (measured 2026-12-16)

`A.well_formed_from nodes k ∧ decode_arena nodes k () s i == Some (c, ci) ∧ i ≤ |s|
⟹ i ≤ ci ∧ ci ≤ |s| ∧ c == Seq.slice s i ci`.  Two things made it close after
two failed attempts (7 `Error 19`):

- **Prove the halves separately**: `decode_arena_ci` (cursor ≤ length, pure
  arithmetic induction) and `decode_arena_bytes` (the slice fact).  The Seq
  clause needs `slice s i j ++ slice s j l == slice s i l` proved by
  `Seq.lemma_eq_intro` (not by `==`-rewriting); the Byte/Pure clauses are
  `slice s i (i+1) == Seq.create 1 (index s i)` (`one_slice`).
- **State the per-tag answer as an EQUATION** (`decode_arena … == Some …`),
  not as a `match` premise — the `match` premise does not fire (see §145).

This is the arena analogue of the spec-tier `genuine_suffix` lemma in this
library (same statement).  It unblocks the Iso arm: the spec iso
clause succeeds only if `length c = 1`; with `c = slice s i ci` that gives
`ci = i + 1`, and the runtime's post-check `apply s[fi]` agrees with the
spec's `apply (index c 0)`.

## 152. A worker's "CLOSED" is a CLAIM — check the STATEMENT, not only rc=0 (measured 2026-12-16)

A worker reported "residual CLOSED" and the module did say `Verified module`,
rc=0.  But the `fn`'s `ensures` was still `pure True` and its return a
placeholder `mk_some 0uy` — the proof was of the SHAPE, not of the tie.  Check
that `ensures`/statement is the intended one before trusting a green rc.

## 153. Put `timeout 300` on every `fstar.exe` — one Z3 query ran 90 min (measured 2026-12-16)

A worker ran `fstar.exe -c` with no timeout on a big obligation; a single Z3
query ran **90 minutes**, eating the machine's RAM/CPU.  A normal module check
is ~1–3 s; a run over 5 minutes is a Z3 **divergence**, not "slow"
(`MANDATES.md` 12).  Wrap every `fstar.exe` in `timeout 300`, and on a timeout
report the module and the obligation and STOP — never re-run with a bigger
limit or add `z3rlimit`.

## 154. When `ent_ok_gs` stops auto-applying under an added invariant conjunct — `with gstq` + explicit call (measured 2026-12-17)

Adding a `forall`-shaped invariant conjunct (a stack-position predicate) to a
Pulse `while` made the recursive lemma `ent_ok_gs` (an induction on the ghost
list `es`) stop firing at the body-head `assert (pure (G.ent_ok sp0 (gs gstq)))`
(Error 19).  Adding `[SMTPat (G.ent_ok nodes (gs es))]` or an explicit
`ent_ok_gs sp0 gstq;` while `gstq` was a **`let gstq = st_list stg (U32.v spvv)`**
was `Error 228` ("Expected a term with a non-informative type. Got: `list entry`").
**The fix that works:** bind the ghost list by the `with` pattern
`with gstq. assert (pure (gstq == st_list stg (U32.v spvv)));` and then call
`ent_ok_gs sp0 gstq;` explicitly.  The same `with`-binding also cures the
`let t0 = G.sem sp0 s0 [] 0 (U32.v i0)` (an `option nat`, informative) being
Error 228 once a `GR.free gref` is added to the exit: **inline the term** in
the invariant and asserts instead of binding it.

Other measured points from the same proof:
- the descent invariant `descv == true ==> U32.v rcv >= U32.v spvv - U32.v popnv`
  is established by a stack-position `ent_pos` (for all `j < sp`, the non-ISO
  frame at position j has `fa > j`), with `ent_pos_push` (needs `fa > sp`),
  `ent_pos_at` (gives the frame's `fa > j` for the frame being descended) and
  `ent_pos_pop` (a `list_drop` argument; `list_drop (d+k) l k == index l (d+k)`).
  An ISO frame is excluded from the position predicate (`fa = curv` may equal
  `sp`), and its post-check only passes/fails, never descends.
- **A lemma statement `index (st_list st sp) (sp - j - 1) == stg[j]` fails
  bounds checks before SMT sees the hypotheses.**  State it as
  `let k = sp - j - 1 in length (st_list st sp) == sp ==> index … k == stg[j]`
  (a `let` in the postcondition) — the `let k` form makes the `k < length`
  bound derivable (worker-measured; `--z3rlimit 200`).
- `assert (pure (U32.v rcv >= U32.v spvv - U32.v popnv))` must use the
  invariant's spelling (`-` on nats), not `U32.v (U32.sub …)`.
- The exit unpacks `with donev okv nextv.` only (the other `exists*` witnesses,
  incl. `GR.pts_to gref`, need not be named), then `GR.free gref`, then return.
- `--custard_dump_ir` found the last extraction blocker: the ISO push had
  `mke f_iso (U32.uint_to_t (U32.v curv)) iv` which extracts as
  `(FStar.UInt32.v curv :> u32)` — write `mke f_iso curv iv`.

## 155. Cross-module unfolding: a definition SMT unfolded in one module does NOT unfold in another — add the unfolding lemma (measured 2026-12-17)

**Splitting one module into several breaks SMT obligations that were proved by
definitional unfolding.**  Measured on a `fn` split out of its `Tot` helpers:
`assert (pure (na_step … == …))` and the `0 << meas` / `dec_st … == Some i`
obligations pass when the `Tot` definitions live in the same module (SMT
unfolds them), and fail (`Error 19`) once they are in another module.

**The fix is an explicit per-clause unfolding lemma in the spec module**, called
from the `fn`:

```fstar
noextract
let na_step_empty (…) : Lemma
  (requires well_formed_from nodes k /\ k < length nodes /\ U8.eq (index nodes k).ntag tag_empty)
  (ensures na_step nodes s k i st == Done None) = ()
```
(each tag one lemma: `na_step_empty/_pure/_byte/_seq/…`), then `SP.na_step_seq …`
before the `assert`.  Do NOT paper over it with a bigger `rlimit` — the
`#set-options "--z3rlimit 60"` is needed too (the original module had it; a
split module without it fails on the same VC: `restore the z3rlimit`).

**Also measured on the split:**
- `0 << meas` (the Pulse `while` `decreases` check) failing is the SMT not
  being able to reduce `wmeasure` — a `z3rlimit` in the new module + the
  `meas_gt0` fact.  Restore both.
- After the split the `fn` must name the spec-module names qualified (`SP.x`);
  a blanket regex prefix over the body rewrote LOCAL names too (`SP.rem`,
  `SP.try`) — only prefix the declarations that actually moved.
- A `Tot` `let` and a `fn` of the same name in two different modules is legal
  (F\* qualified names); a bare-name dictionary checker is what collides, not
  F\*.

## 156. "Same name, same module path" is a CHECK of its own — a name-presence checker cannot see it (measured 2026-12-17)

The repository has a name-presence parity checker (DICTIONARY.md rows; grep each
listed name in both trees).  It is **blind to the module** a name is declared
in: after a split that put the same lemma in module A in one tree and module B in
the other (e.g. a slice lemma left in the `Lemmas.*` module of one tree while
the other tree's copy moved into a `Test.*` module) the name-presence checker
still exits 0.  A separate **module-path** comparison is needed:

- compare the DECLARING MODULE of each name that exists in both trees (not only
  the graded dictionary rows — a §5a-exempted name is still a name);
- the comparison must treat the legitimate splits explicitly: the F\*-only
  `Codec.Pulse.*` tier (§8a row 3), and a concept that is deliberately two
  declarations in two modules (`Codec.Pulse.Types`/`Codec.Pulse.Decode`);
- "the module sets intersect" is NOT parity: a name duplicated into an extra
  module passes it.  Compare exact set equality modulo the allowlist;
- a module-path mutation must make the checker RED (rename one module in a
  scratch copy of the tree) — the same non-vacuity rule as any other check;
- print the denominator (how many names were compared, how many skipped as
  F\*-only) — a green run that cannot say what it did not check is worse than a
  red one.

**Proof-side corollary:** moving `decode_one_mem` (the `sound_committed` bridge)
into a test module left its dependent lemmas (`decode_suffix_pointwise`,
`decode_suffix`, `decode_arr_to_bytes`, `decode_mem_abs`) where they were — in
the library module of one tree only.  Move a proof with the definitions it
depends on, and grep for the names across both trees after the move.

## 157. Strengthening the module-path parity check: set equality over EVERY common name, not row intersection (measured 2026-12-18)

§156 added the module-path check as a row-based intersection test: a graded
DICTIONARY row passed if its two module sets `L & F` were non-empty.  Two holes,
both fixed by measuring the trees:

- **an §5a-exempted name is invisible to a row-based check.**  `decode_suffix_pointwise`
  was in `Codec.Lemmas.Decode` in Lean and `Codec.Test.Golden` in F* after a
  move — the row-based check exited 0 because the name was not a graded row.
  Fix: compare every name declared in BOTH trees (`set(lean_names) & set(fstar_names)`),
  not only rows.  Measured in `codec`: 164 common names, 2 differing
  (`decode` legitimately split across `Codec.Pulse.Types`/`.Decode`; `refuse`
  a duplicated test fixture).
- **intersection is not equality: a name duplicated into an extra module
  passes.**  Compare the module SETS for equality after removing the
  F*-only `Codec.Pulse.*`/`Codec.Lemmas.Pulse` tier names from the F* set
  (`F_common = F - pulse_only(F)`), then `L == F_common`.
- **an allowlist must be printed with its hit count, never silent.**  The one
  legitimate non-equality (`refuse`, a duplicated test fixture) is an
  entry `{name: reason}` printed as `1 allowlisted (\`refuse\`: … (hit 1x))`.
- **print the denominator**: how many common names were compared, how many
  skipped (F*'s copy only in the C tier), constructors compared (7/7), and the
  F*-only declarations elsewhere (exclude the `_iN` Integration binders and
  the case-folded constructors, or the count is noise).
- **the constructors are a special case**: `iso`/`Iso` differ in case so they
  are not in `common`; compare the inductive's module (`Codec`/`codec` ->
  `Codec.Types`) as a 7-of-7 group.  `byte`/`pure`/`empty` are also names of
  test-module defs in Lean — compare the INDUCTIVE's module only, not the
  name's full module set (a set comparison there flagged `Codec.Test.Bench`).
- **the self-test gains two mutations**: an §5a name duplicated into another
  module -> RED (`MODULE PATH`), and a graded name duplicated into an extra
  module -> RED.  A planted decoy name that collides with a REAL F* name
  (`suffix_narrow` exists in `Codec.Lemmas.Types`) now fails the set
  comparison — use invented names (`paritySelfTestNarrow`) in the self-test.

## 158. A local `let` that "no one uses" can be an SMT hypothesis — deleting it
turns the proof RED (measured 2026-12-18)

An audit of `Codec.Test.Golden.fst` called two locals dead: `let h0 : squash
(...) = decode_prod_unfold d1 d2 #n s in` and `let b1 / b2 = decode_suffix d1
s x1 t1` inside the `Seq` branch of `decode_suffix`.  Each occurs exactly ONCE
in the tree (its own binding).  Deleting them made `Codec.Test.Golden.fst`
fail with `Error 19 at :1033` (an assertion) and a subtyping failure at
`:1041`.

**Why.** In F* a `let x = lemma … in` is not only a name: it **applies the
lemma and pushes its conclusion into the SMT context**.  The conclusion is what
makes the later assertions provable.  The name is never mentioned again because
`let _ = ...` was written as a named binding.  grep cannot see this: the
"unused" local is a `squash` fact the solver uses implicitly.

**Rule.** Before deleting a local `let` in a proof body, delete it, verify the
module and read the error: if the error is `Error 19` at a later assertion (or
a subtyping failure) the binding was load-bearing — restore it and record
"kept because it is an SMT hypothesis" in the task box.  Only a local that you
can remove AND still verify is dead.  Do not trust a reference-count list for
proof-body locals; measure it.

**Corollary (Integration `.fst` binding types).**  Deleting a name from a
module also breaks `Codec.Test.Integration.fst` lines whose *type* mentions the
deleted name: the `alt_arm_left` binding's type spells `Codec.Test.Alt.b0` in
its type, so after `Codec.Test.Alt` stopped declaring `b0` the binding failed
with `Error 72: Identifier b0 not found in module Codec.Test.Alt`.  When you
delete a declaration, re-generate the Integration bindings for the lemmas that
REFERENCED it: re-point the type spelling to the new module (`Codec.Test.Types.b0`)
and renumber the `_iN` — do not assume only the removed name's own `_iN` line
is affected.

## 159. A Lean `lake build` that is green does NOT elaborate `Codec.Test.*` — the Integration guard silently rots (measured 2026-12-18)

- **`lake build` builds only what the library root imports.**  `Codec.lean`
  imports the library modules only (the aggregator's own rule: no `Test.*`).
  `lake build` is green while `Codec.Test.Integration` has **never** elaborated
  since a move: measured, `lake build Codec.Test.Integration` failed with
  `Unknown identifier suffix_consumed_lt` / `decode_suffix_pointwise` — the two
  names had been moved into a `namespace Codec.Test.Golden` block in
  `Codec/Test/Golden.lean` (B5) and the `#check @name` lines in `Integration`
  sit at the module root: the namespace hides them.
- **The fix is a namespace boundary, not a rename.**  `Codec/Test/Golden.lean`
  had two `namespace Codec.Test.Golden` blocks (the second opened after the
  first `end`); the second block held the row lemmas and the one-answer decoder.
  The `#check`s for the row/theorem names resolve because the declaration is at
  the module root; the two suffix lemmas stayed inside the second namespace and
  their `#check`s need the qualified `@Codec.Test.Golden.decode_suffix_pointwise`.
  Closing the second namespace before the row names made every other `#check`
  resolve **and** left the two suffix lemmas in their namespace.
- **So the Integration gate needs `lake build Codec.Test.Integration` (and
  `lake build bench`) explicitly** after any test-module edit; a green `lake
  build` claims nothing about `Codec.Test.*`.  Add the explicit build to the
  gate set (the F\* side: `nix build .#codec-fstar` covers every `.fst` because
  its `order=` list names them; Lean's `lake build` does not).
- **A namespace that a moved declaration sits in is part of its name.**  A
  `#check @x` written at the top of `Integration` is resolved **unqualified**;
  a name inside `namespace N` must be `@N.x` unless `open N` is in scope.  After
  any move, compile `Integration` itself, not the moved module.
