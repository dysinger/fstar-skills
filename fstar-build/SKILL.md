---
name: fstar-build
description: F* build system — verification commands, Custard/Pulse C extraction, nix derivations, OCaml extraction, passthru variants, the F* pin.
---

# F\* Build System

> **Toolchain:** F\* latest — Custard/Pulse, Z3 5.3.0, no KaRaMeL/Low\*.
> Extracted from the full F* skill.  Cross-reference: [fstar index](../SKILL.md).

---

## 1. Verification Commands

```bash
# Single module
fstar.exe --cache_off --include ./src module.fst

# Multiple modules
fstar.exe --cache_off --include ./src --include ./base src/*.fst

# All modules in directory (loop)
for f in ./src/*.fst; do fstar.exe --cache_off --include ./src "$f"; done

# With Z3 resource limit increase
fstar.exe --z3rlimit 50 --cache_off --include ./src module.fst

# Interface file first, then implementation
fstar.exe --cache_off Module.fsti Module.fst
```

### Key Flags

| Flag | Purpose |
|---|---|
| `--cache_off` | Skip checked-file caching |
| `--cache_checked_modules` | Use checked files for already-verified modules |
| `--include DIR` | Add directory to include path |
| `--z3rlimit N` | Z3 resource limit (default 5, increase for proofs) |
| `--split_queries always` | Each branch = independent SMT query |
| `--admit_smt_queries true` | Admit SMT queries, keep type-checking |
| `--query_stats` | SMT query count per function |
| `--detail_errors` | Verbose error messages with context |
| `--detail_hint_replay` | Step-by-step hint replay log |

### `fstarArgs` vs `extractArgs`

- **fstarArgs** (verification): MUST include `--cache_checked_modules`
- **extractArgs** (code generation): MUST NOT include `--cache_checked_modules` (causes cross-module inlining error)

Both MUST include `${fstarUlib} --include ${fstarUlibChecked}`.

---

## 2. FSTAR_PATH Environment Variable

Custom F* supports colon-separated include paths via `FSTAR_PATH` (like `C_INCLUDE_PATH`):

```bash
export FSTAR_PATH="./src:../lib/src"
fstar.exe Module.fst  # no --include flags needed
```

---

## 3. Nix Derivation Pattern

```nix
{ stdenv, lib, fstar }:
let
  pname = "my-pkg";
  version = "0.1.0";
  sources = [ "My.Module.fst" ];
  fstarExe = "${fstar}/bin/fstar.exe";
  fstarUlib = "${fstar}/lib/fstar/ulib";
  fstarUlibChecked = "${fstar}/lib/fstar/ulib.checked";
  fstarLib = "${fstar}/lib/fstar/lib";
  fstarArgs = "--include . --include ${fstarUlib} --include ${fstarUlibChecked} --cache_checked_modules";
  extractArgs = "--include . --include ${fstarUlib} --include ${fstarUlibChecked}";
in stdenv.mkDerivation {
  name = "${pname}-${version}";
  src = ./.;
  nativeBuildInputs = [ fstar ];
  buildPhase = ''
    for f in ${lib.concatStringsSep " " sources}; do
      ${fstarExe} ${fstarArgs} "$f" || exit 1
    done
  '';
  installPhase = "mkdir -p $out";
}
```

### An extraction loop with a too-specific filter silently emits ZERO modules

**The defect class, still live.**  Any derivation that *derives its module list*
by filtering `grep '^module' src/*.fst` with a too-specific pattern silently
produces an empty artifact.  The canonical instance: filtering for leaf modules
with `grep '\.Low\.'` (match ".Low" followed by a literal dot) misses
`module Foo.Bar.Low`, which has no trailing dot — so the `for` loop iterates
zero times and the derivation **succeeds while producing nothing**.

```bash
# Deterministic: the trailing-dot form matches nothing for a leaf module
echo 'module Foo.Bar.Low' | grep '\.Low\.'   # exit 1 (no match)
echo 'module Foo.Bar.Low' | grep '\.Low'      # matches
```

**Why it is invisible in the dev loop**: the `Makefile` uses the correct
`grep '\.Low'`, so the extract target works; only the package's nix build
exposes the empty-artifact bug.  A `make check`-only workflow never catches it.

**Propagation risk**: this defect is COPY-PASTED across package `default.nix`
files, so one bad reference infects every downstream package that inherits the
pattern.  Use `\.Low$` (anchored), not `\.Low\.`.

**Audit check**: `grep -rn "\.Low\." */default.nix` — every hit is a silent-empty
artifact and must be changed to `\.Low$`.

**Generalisation (the durable rule):** grep-based gates and loops fail silently
in *both* directions — a filter that matches nothing and a filter that matches
too much both look like success.  Fix the **denominator first**, and assert it
(§10 Bug 1).

### `--cache_checked_modules` requires dependency-ordered verification (Warning 247)

**Critical lesson**: the auto-discovery `for f in src/*.fst` loop in
a `default.nix` iterates in **alphabetical** order.  When module `A` depends on
module `B` (via `open B` or `include B`) and `A` sorts before `B`, F* verifies `A`
first, cannot find `B.fst.checked` in `--cache_dir`, re-checks `B` *transitively*
(as a dependency — NOT written to `--odir`), and then emits **Warning 247** "checked
file `A.fst.checked` was not written" because a transitive dep's `.checked` was
missing.  The build still prints "All verification conditions discharged" and
succeeds, but the package's own `.checked` files are **silently incomplete** in
`$out` (e.g. a package ships only its `.Types` leaf, not the dependent module),
which then cascades to every downstream package that `open`s the missing module.

**Root cause**: with `--cache_checked_modules`, F* only writes the `.checked` for
the TOP-LEVEL target module, never for transitively-loaded dependencies.  The
closure must already be on disk in `--cache_dir`.  Pre-populating with
`cp ${fstar-checked}/*.checked $out/` covers the `ulib.checked` closure (files
incl. `.fsti.checked`), but NOT a package's own intra-package dependencies.

**The fix**: verify a package's modules in **dependency (topological) order** —
leaf modules (`.Types`, `.Chars`) first, dependent modules (those that `include`
a leaf) after:

```bash
# WRONG — alphabetical: the dependent module's .checked is never written
for f in src/*.fst; do fstar.exe $FLAGS --cache_checked_modules --cache_dir $out --odir $out "$f"; done

# RIGHT — leaf first, then dependents (Foo.Types before Foo)
$FSTAR $FLAGS --cache_checked_modules --cache_dir $out --odir $out src/Foo.Types.fst
$FSTAR $FLAGS --cache_checked_modules --cache_dir $out --odir $out src/Foo.fst
$FSTAR $FLAGS --cache_checked_modules --cache_dir $out --odir $out src/Foo.Low.fst
```

With `ulib.checked/*.checked` pre-populated, verifying the leaf then its dependent
writes both `.checked` files; the alphabetical loop writes only the first.  Each
package's `default.nix` must list its modules in dependency order.

**Reference shape** — an explicit dependency-ordered nix list (leaf modules FIRST,
keyed to `src/$mod.fst`):

```nix
# Nix list, leaf modules FIRST, keyed to src/$mod.fst
ordered-src-modules = [ "Foo.Types" "Foo" "Foo.Low" ];
# (in the derivation buildPhase)
for mod in ${builtins.concatStringsSep " " ordered-src-modules}; do
  ${fstar-exe} ${fstar-flags} --cache_checked_modules --cache_dir $out --odir $out \
    src/$mod.fst || exit 1
done
```

**Makefile trap — `$(sort ...)` is ALSO alphabetical**: a `Makefile` that builds
its `SRC_MODS`/`TST_MODS` with `| sort` has the exact same Warning-247 defect as
the nix glob (a dependent module sorts before its leaf and its `.checked` is never
written).  The `Makefile`'s per-module `out/checked/%.checked` pattern rule works
around it only by accident when GNU make resolves prerequisites in dependency
order; the explicit ordering fix (dependency-ordered lists) must be applied to
the `Makefile` too.

**Detection**: `ls <pkg>-checked` and confirm EVERY `module X` in `src/*.fst` has
`X.fst.checked` in `$out` (not just the alphabetically-first leaf).  A package with
`N` source modules shipping `< N` `.checked` files has this bug.

---

## 4. Passthru Variants (4 per Package)

| Passthru | Purpose | Output |
|---|---|---|
| `ocaml` | Source extraction | `.ml` files only |
| `opam` | Compiled OCaml | `.cmxa` + `META` in site-lib |
| `native` | C compilation (Custard) | `.so` + `.h` |
| `fsharp` | `.NET` compilation (Custard `FSharp`) | `.fsproj` + source |

There is **no `wasm` backend** — the Custard `--codegen` target list has no wasm
value (§15).

### opam Passthru — META + site-lib

```nix
installPhase = ''
  local site_lib="$out/lib/ocaml/${ocaml.version}/site-lib/${pname}"
  mkdir -p "$site_lib"
  cat > "$site_lib/META" <<EOF
  name = "${pname}"
  version = "${version}"
  description = "..."
  requires = "fstar-runtime"
  archive(byte) = "${pname}.cma"
  archive(native) = "${pname}.cmxa"
  plugin(byte) = "${pname}.cma"
  plugin(native) = "${pname}.cmxs"
  EOF
  cp opam/* "$site_lib/"
'';
```

### native Passthru — C11 from Custard

The native passthru extracts with `--codegen C` (no `--custard_backend` — see
ships the compiled library plus the header (§15 for the flags, and for the
"one root file + `--custard_entry`" pattern when a package has several Pulse
leaves):

```nix
installPhase = ''
  mkdir -p $out/lib $out/include
  cp $out/lib/lib*.so $out/lib/lib*.a 2>/dev/null || true
  cp $out/include/*.h 2>/dev/null || true
'';
```

---

## 5. Common Nix Errors

| Error | Cause | Fix |
|---|---|---|
| Error 134: Namespace not found | Missing `${fstarUlib}` in fstarArgs | Add both `ulib` and `ulib.checked` includes |
| Error 72: Identifier not found | Same as above | Same fix |
| Error 317: Cross-module inlining | `--cache_checked_modules` in extractArgs | Remove from extractArgs, keep in fstarArgs |
| drv.ocaml-src not parsed | `-` in attribute name | Use `drv."ocaml-src"` or rename to `ocaml`/`opam` |

---

## 6. OCaml Extraction & Demo Pipeline

### Two-Phase Extraction

```bash
# Phase 1: Check all modules (REQUIRED)
for f in Module1.fst Module2.fst Module3.fst; do
  fstar.exe $INC --cache_checked_modules "$f"
done

# Phase 2: Extract all modules to OCaml
for f in Module1.fst Module2.fst Module3.fst; do
  fstar.exe $INC --codegen OCaml --odir ocaml "$f"
done
```

### Compiling Extracted OCaml

```bash
FSTAR_LIB=/path/to/fstar/lib/fstar/lib
for f in *.ml; do
  ocamlopt -I . -I "$FSTAR_LIB" -c "$f"
done
```

### Linking Against F\* Runtime

```bash
FSTAR_PKG=/path/to/fstar/lib
export OCAMLPATH="$FSTAR_PKG:$OCAMLPATH"

ocamlfind ocamlopt -o demo \
  -I . -I "$FSTAR_LIB" \
  -package "fstar.lib" -linkpkg \
  Module1.cmx Module2.cmx driver.cmx
```

### F\* Runtime Transitive Dependencies

`fstar.lib` requires: `batteries`, `stdint`, `zarith`, `yojson`, `ppx_deriving_yojson.runtime`, `pprint`. All must be in `OCAMLPATH`.

### Build Order Matters

OCaml modules must be compiled in dependency order. Compile leaf modules before dependent modules. "Unbound module" errors mean reorder the compilation sequence.

---

---

### Multiple Pulse/Custard leaves — one root file + `--custard_entry` transitive close (verified the package 2026-10-10)

A package with **multiple INDEPENDENT Pulse leaves** (e.g. `the Pulse module`,
`the Pulse module`, `the Pulse module` — three enum-tag dispatchers
that do NOT `open`/`include` each other) cannot be extracted by listing all
three `.fst` files in ONE `--codegen C` invocation — `fstar.exe` fails with
**"Error 10: When using --ext fly_deps, only one file can be provided"**.  Nor can
you loop `for m in …; do … --odir $out src/$m.fst` — each iteration re-emits the
SAME `Custard.c`/`Custard.ml`/`Custard.fsproj` into `$out`, so only the LAST leaf
survives and the library silently drops the others (the `cc`/`dotnet build` still
succeeds on the partial `Custard.c` — a **silent-empty-artifact class bug**, same
family as the too-specific grep trap in §3).

**Correct pattern (single root file + entry flags, mirroring the package):**

```nix
# verify ALL leaves first (dependency order) so their .checked land in cache
for m in the Pulse module the Pulse module the Pulse module; do
  ${fstar-exe} $PULSE_INCS --already_cached … --z3rlimit 120 \
    --cache_checked_modules --cache_dir cache --odir cache src/$m.fst || exit 1
done
# THEN one custard invocation rooted at ONE file, with ALL entry flags;
# the other leaves resolve from cache via --include cache.
${fstar-exe} $PULSE_INCS --include cache --already_cached … \
  --codegen C --custard_monomorphize_types true \
  --custard_entry the Pulse encodeer \
  --custard_entry the Pulse decodeer \
  --custard_entry the Pulse encodeer \
  --custard_entry the Pulse decodeer \
  --custard_entry the Pulse encodeer \
  --custard_entry the Pulse decodeer \
  --odir $out src/the Pulse module.fst || exit 1
```

`--custard_entry M.f` pulls in the TRANSITIVE closure of `M` from the
`--include cache` `.checked` set, so the single root file links all three leaves
into one `Custard.c`.  The `#.checked`/`#.native`/`#.fsharp`/`#.ocaml` targets all
use this single-root form.

**OCaml `dune` module list must NOT include the Pulse leaves.**  Custard folds
all leaves into ONE `Custard` module (no per-leaf `Pkg_Leaf_Pulse.ml`), so:

```nix
ocaml-modules =
  (map (m: builtins.replaceStrings [ "." ] [ "_" ] m) pure-modules)  (* the --codegen OCaml leaves *)
  ++ [ "Core_Module_Types"; "Core_Module" ]  (* + the codec pure spec *);
# and the dune `(modules … Custard)` — Custard, NOT the pulse-modules.
```

Listing `Pkg_Leaf_Pulse`/`Pkg_Other_Pulse` in
`modules` fails dune with **"Module Pkg_Other_Pulse doesn't exist"**
(only `Custard` is emitted).

### `make check` (dev loop) ≠ `nix build .#ocaml` — cross-module inlining is STRICTER

A lemma that discharges 0-admit under `make check`'s `--z3rlimit 120` can FAIL in
the `.#ocaml` derivation's `--codegen OCaml` pass (which uses cross-module
inlining — `--include cache` makes F* unfold callees from other modules).  The
ocaml-src `buildPhase` in `default.nix` verifies pure modules WITHOUT `--z3rlimit`
by default; a scanline/roundtrip lemma that SMT proved at rlimit 120 then fails
at the default rlimit.  **Fix: mirror `make check`'s `--z3rlimit 120` in the
pure-module verify loop of the `ocaml-src` buildPhase** (the native/fsharp loops
already carry it).

### `--codegen OCaml` requires dependency-order verification (Error 317)

`--codegen OCaml` with cross-module inlining fails with **"Error 317: Cross-module
inlining expects all modules to be checked first"** if the `pure-modules` list is
NOT in topological order — `open`-ing a module whose `.checked` was not yet written
(e.g. `a render module` listed BEFORE `an image-format module`). `make check` may
pass with the mis-ordered list (F* auto-resolves transitively), but `--codegen
OCaml` is stricter.  Enumerate `pure-modules` (and `SRC_MODS` in the Makefile) in
EXACT dependency order, leaves first.

---

## 7. Profile-Guided Z3 Resource Limits
- Simple definitions: `--z3rlimit 40`
- Moderate proofs: `--z3rlimit 80-120`
- Complex proofs: `--z3rlimit 200-400`
- Very large GADT matches: `--z3rlimit 800` with `--split_queries always`

Start low and increase only when SMT fails. Use `--query_stats` to identify the function consuming the most resources.

---

## 8. File Path Conventions

### Flat Files

F* modules with dots in names use flat filenames, not directory trees:
```
src/Foo.Bar.Low.fst    # NOT src/Foo/Bar/Low.fst
```
Extraction commands must reference the flat path.

### out/ Directory

```
out/checked/  — .checked files
out/custard/  — .c, .h (Custard), and per-backend sources
```

All gitignored.

---

## 9. Single-module verification from the command line

`fstar.exe` checks one module directly.  No LSP, no temp file, no `make`.

```bash
fstar.exe -c \
  --include "$(fstar.exe --locate_lib)/ulib" \
  --include . \
  Module.Name.fst
```

Measured 2026-12-10 (`FStarLang/FStar v2026.12.06`, flat `codec/fstar/`
layout): **0.815s cold**, 0.17s with the `.checked` present.

- **`-c` is what writes `<Module>.fst.checked`.**  Without it every run is
  cold.  It is `--cache_checked_modules`; `--cache_dir DIR` relocates the cache.
- **`--include "$(fstar.exe --locate_lib)/ulib"`** is required when you do not
  take the default include path; `--locate_lib` prints the F* root.
- **`--no_default_includes` silently disables `.checked` writing**, even with
  `-c` (measured: with it, no `.checked` appears; without it, one does).  Do not
  add it if you want a cache.
- Errors to distinguish: `Error 19` = open goal.  `Error 317` = *cross-module
  inlining expects all modules to be checked first* — with `--codegen`, verify
  in one pass (`--cache_off`) or let a verification pass write the `.checked`
  first.

### `fstar.exe --lsp` (editor integration)

`--lsp` is a real LSP server, but it is **not** how you verify a module: it is
LOOSER than a plain `fstar.exe` run (fstar-proofs §47/§52), so an editor can
show green where the build is red.  There is no official F* VS Code extension;
use `--lsp` only if you are building one.  `--ide` is the older pre-LSP JSON
protocol — do not target it.

**A red run is not a measurement unless the failure MODE is the one you asked
about.**  `Error 19` is the signal (an open goal).  `Error 66` (ambiguous
implicit — e.g. a bare `Seq.empty` where a `seq byte` witness is needed),
`Error 12` (`assert_norm` in a `Lemma`'s own *statement* — it is a tactic, not a
proposition) and `Error 141` (module/file name mismatch) are **malformed
probes**, and a `grep -q Error` harness reports all four identically.

## 10. Grep-based gates in a spike/test runner: two ways they silently do nothing

Verified 2026-11-07 on a spike runner whose job is to prove "0 admits, no
resource-limit escape" across a directory of evidence modules.  **Both bugs
below made the gate report `clean` while checking the wrong files.**  A gate
that never fires is worse than no gate: it certifies.

### Bug 1 — the file glob does not match the files you check

The runner verified modules by an explicit list but gated with a glob:

```bash
fstar.exe ... ModuleA.fst ModuleB.fst   # verified: listed explicitly
grep -nE 'admit' "$here"/spike-*.fst    # gated:   only names starting "spike-"
```

Every evidence module not named `spike-*` (route probes, counterexample
modules, sweep modules, refutation modules) was **outside the gate**.  An
`admit` — or a `#push-options --z3rlimit 900` — added to any of them would
have passed.

**Rule:** derive the gate's file list from the SAME variable the verification
loop consumes, never from a second pattern:

```bash
verified_srcs=()
for entry in $mods $refutations; do verified_srcs+=("$here/${entry%%:*}"); done
grep -nE 'admit' "${verified_srcs[@]}"
```

Then the two cannot drift.  A grep glob is a *second* definition of "the set
of files", and two definitions drift.

### Bug 2 — a non-greedy comment stripper closes at an INNER `*)`

To avoid flagging the *word* `admit` in prose, the gate stripped comments
with `re.sub(r'\(\*.*?\*\)', '', src, flags=re.S)`.  F\* comments **nest**,
and an inline `(* ... *)` inside a header block:

```
(* ===========================================================================
   ... if b < 128 then Inr (v', p + 1)      (* terminate at a final group *)
   ...
   No admit, no assume val, no #push-options over 400.
   =========================================================================== *)
```

makes the non-greedy regex stop at the **inner** `*)`.  Everything after it in
the header is then scanned as **code**, and the prose line
`No admit, no assume val, ...` is reported as a finding.  The fix for the
comment stripper is a depth counter, not a cleverer regex:

```python
def strip_comments(s):
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if s.startswith('(*', i):        depth += 1; i += 2; continue
        if depth and s.startswith('*)', i): depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if s[i] == '\n' else ' '); i += 1; continue
        if s.startswith('//', i):
            k = s.find('\n', i)
            if k < 0: break
            i = k; continue
        out.append(s[i]); i += 1
    return ''.join(out)
```

Keep line structure (emit `\n` for comments' newlines) so reported line
numbers stay true.

### Bug 3 — evidence that is IN the repo but not in the LIST

A related, later failure (2026-11-07, one change later): a directory of
evidence modules was rescued from `/tmp` into the repository — and still never
added to the runner's `mods` list.  The file glob would have caught them; the
explicit list did not.  So the fix for Bug 1 (derive from the list) does
**not** protect against forgetting the list.

**Rule:** after adding evidence files, assert the *count*, not just exit 0:

```bash
ls evidence/*.fst | wc -l                   # 10
grep -c ':' <<< "$mods"                     # must match (+ refutations)
```

Forgetting to add a file is invisible to a green run — the run is green
*precisely because* it was never checked.  A count assertion is the only check
that notices an omission.

And name the runner entry by the file's **declared module name**.  The runner
copies each file to its declared name before verifying, so a convenient alias
(`DIGITS_PEEL.fst:F42_DigitsPeel`) leaves the copy named `F42_DigitsPeel.fst`
while the file says `module DIGITS_PEEL` — `Error 141, Interactive mode only
supports a single module at the top-level`.  The error reads like a harness
problem and is really a one-line mismatch; check the module header.

### Always prove the gate both ways

A gate is only evidence if you have watched it **fire**.  Test it directly:

```bash
printf 'module T\nlet f () : Tot int = admit ()\n'  > /tmp/p1.fst   # expect exit 1
printf 'module T\n(* nested (* admit *) *)\nlet f () : Tot int = 1\n' > /tmp/p2.fst  # expect exit 0
```

If the first exits 0 the regex is wrong; if the second exits 1 the stripper is
wrong.  Both directions, every time the checker is edited.

## 10b. `make check` says "Nothing to be done" and you believe it

Verified 2026-11-09.  A `make`-driven verify target is **stamp-based**, so an
edit that does not touch a rule's prerequisites — or any edit at all, once the
stamp exists — reports

```
make: Nothing to be done for 'check'.
```

and exits **0**.  Read as a green baseline, that is the previous session's
result.  It bites hardest exactly when you need the baseline most: *before*
editing a core module, to know what you are breaking.

A repo whose gate is `nix build .#<pkg>` has no such trap: nix builds a fresh
source path every time, so a green `nix build` always means a real run.  That is
one reason to prefer it over a stamp-based `make` target.

**Rule: force a real baseline by pointing the output dir somewhere fresh.**

```bash
make check OUT=/tmp/<unique-dir>       # first run: everything re-verifies
rm -rf /tmp/<unique-dir>               # if you want to re-run the same dir
```

Two traps around this:

- **The first `OUT=` run can pass while the second reports fully cached**, so
  read the `=== <Module> ===` lines of a *clean* run to know the real set, not
  the exit code of a cached one.  Grep for them:
  `make check OUT=/tmp/x | grep -E '^=== |Verified module|Error'`.
- **`make check` does not track dependencies.**  A changed `Types.fst` does not
  force `Pulse` or the test modules to re-verify, so "7 modules green" after a
  core edit can mean "one module green, six stamps reused".  A fresh `OUT=`
  removes the doubt.

This is the verify-side twin of §10's grep-side bug: both are gates that
*report clean without having looked*.

## 10c. A cold `nix develop` rebuilds F\* — check the store before waiting

Verified 2026-12-03.  A `nix develop -c make check` (or `nix develop -c
fstar.exe …`) in a package whose flake pins F\* from source will, if the exact
derivation is not realised, **build F\* itself** — a long build (hours on a
laptop), and it looks like a hang because the first line printed is

```
building '/nix/store/<hash>-ocaml…-fstar-<version>.drv'...
```

with nothing else for a long time.  It is not a hang.  It is a compile.

**Rule: before blaming F\*, check whether a usable F\* is already in the
store.**  An F\* that is *present* is not necessarily the F\* the flake
*wants*: the same source rev built with different arguments has a different
derivation hash, so both can exist and `nix develop` will still pick the
unbuilt one.

```bash
# what the flake wants
nix path-info --derivation .#checked | xargs strings \
  | grep -o '/nix/store/[a-z0-9]*-fstar-[^"]*\.drv' | head -1
# what is already built, and valid
ls -d /nix/store/*-fstar-* 2>/dev/null
nix-store --check-validity /nix/store/<that-path> && echo VALID
```

If a complete F\* **and** a matching Z3 exist, you can run the verify without
`nix develop` at all — set what the devShell would have set:

```bash
F=/nix/store/<fstar-out>
Z=/nix/store/<z3-out>
export PATH="$Z/bin:$PATH"
export FSTAR="$F/bin/fstar.exe"
export FSTAR_CHECKED="$F/lib/fstar/ulib.checked"   # seeds the stdlib cache
make check OUT=/tmp/cc-$$                            # no nix develop
```

Two checks before trusting that: `z3 --version` prints the version the package
pins, and `$FSTAR_CHECKED` is a **non-empty** directory (a `Makefile` that
requires it will error otherwise, and a wrong one yields Warning 247 and no
stamp).

**Do not treat this as the fix.**  It is a way to keep working.  The durable
fix is to realise the derivation the flake actually wants and root it so the
GC does not collect it:

```bash
nix build .#<some-target> --out-link result-<name>   # realises F\* as a dep
```

Rooting matters: an unrooted store path is garbage-collected, and the next
cold session rebuilds F\* again.  `--out-link` (or `nix build --no-link
--print-out-paths` piped into `nix-store --add-root`) is what keeps it.

Then **confirm the wanted derivation is now the realised one** — re-run the
`nix path-info --derivation` check above.  A package target may pull a
different F\* than the devShell does, in which case you have built a second,
still-unused compiler and the next `nix develop` rebuilds anyway.  Measure;
do not assume the two references agree.

**Why this is filed beside §10b.**  Both are gates that *look* like they did
their job: §10b exits 0 having verified nothing, and this one appears to hang
while it is actually rebuilding the compiler.  Neither is a correctness bug and
both cost a session.

### 10c-bis. Editing the overlay MOVES the hash — a "tidy" costs an hour (measured 2026-12-10)

§10c covers "the wanted drv was never built".  The variant that bites during a
*refactor* is: **you changed the flake, so the wanted drv is now a different
drv** — even though nothing about F\* changed.  The build then looks identical
to a hang (silent, `building '…fstar…drv'`, ~0% CPU).

Measured: trimming a flake to one package removed two overrides from the F\*
overlay that looked like unrelated tidying.  Consequences:

| dropped override | effect |
|---|---|
| `ocamlPackages_5_3.ocaml.checkPhase = "true"` | F\*'s build ran **OCaml's own testsuite** (`make -C testsuite all`) — 40+ min at ~0% CPU, before F\* even starts |
| `fstar.version = "unknown"` | relabelling to the real version changed the drv hash, forcing a full F\* rebuild instead of the cached one |

Both are **load-bearing**, and neither is obvious from reading them.

**Rule: before trimming a working overlay, diff the F\* derivation.**

```bash
nix eval --raw .#fstar              # after
nix eval --raw .#fstar --override-input … # or compare against the committed flake
```

If the store path changed and no F\* input changed, you dropped something
load-bearing.  Restoring the two overrides above put the path back to the
already-built one and the build became an instant cache hit.

**Corollary for a devShell-only change.**  `mkShell` is cheap and does not move
the compiler's hash; **overlay** edits do.  When trimming a multi-package flake
to a subset, keep the compiler overlay **byte-identical** and delete only the
per-package derivations and inputs.

### Verified end-to-end (2026-12-06)

The procedure above was carried out on a real flake, and the acceptance test
passed.  What was measured, so it can be recognised:

1. **No newer tag existed** — checked with `git ls-remote --tags --sort=-v:refname`
   on both the fork and upstream before deciding to build.  The pin was current.
2. `nix build .#<target> --out-link result-<name>` built **exactly 3**
   derivations, the compiler first.  The output path was the one
   `nix-store --query --outputs <want-drv>` named — the *wanted* drv, not a
   second one.
3. Rooted with `nix-store --add-root <path> --indirect -r <output>`, placed
   **outside the repo** (`~/.cache/nix-roots/…`) so no tracked file changes.
4. A **cold** `nix develop -c make check` then printed **no**
   `building '…-.drv'` line for the compiler — only the trivial devShell
   wrapper built — and verified the whole library in ~5 min wall.

**Build-time shape, for recognising progress rather than a hang:** the compiler
bootstraps in stages.  Peak CPU moves through `fstar.exe` (stage0→stage1→
stage2, Z3 active) and then to `ocamlopt` (compiling the bootstrap to native),
which is the longest single phase.  A build that visits stage2 and then
`ocamlopt` is progressing, not stuck — even though its log stays silent.

**What step 2's check buys:** if the build target pulls a *different* compiler
than the devShell wants, you build a second unused one and the next cold
`nix develop` rebuilds again.  Confirm the realised output is the `want-drv`'s
output **before** declaring success.  Measure; do not assume the two agree.

## 11. Counts in a proof library: four ways a lemma total is wrong

Verified 2026-11-07 while auditing a library whose README said "67 lemmas,
mechanically anchored".  All of these errors were present **at once**, and each
alone was enough to make the number unusable.  The same audit then repeated
error 1 **twice more** while "fixing" it — 67 → 76 → 71, all wrong; the true
total was **102**.  That progression is the lesson.

### Error 1 — counting `^let lemma_` misses BOTH `let rec` and Pulse's `fn`

F\* has three lemma-declaration forms, and the intuitive grep matches one:

| form | counted by `^let lemma_`? |
|---|---|
| `let lemma_*` | yes |
| `let rec lemma_*` | **no** |
| `fn lemma_*` (Pulse) | **no** |

In the audited library: 62 `let` + **31 `let rec`** + **9 `fn`** = **102**.  The
`^let` grep said 62; adding `^fn` said 71; both were published as fact.
The 9 omitted `fn` lemmas were exactly the C-path roundtrip theorems — the ones
whose *absence* would matter most — and the 31 recursive lemmas were the
induction results behind the hardest proofs.

**Rule.** Count all three forms, dedup names:

```bash
grep -rhoE '^(let|let rec|fn) lemma_[A-Za-z0-9_]+' src/*.fst \
  | sed -E 's/^(let rec|let|fn) //' | sort -u | wc -l
```

`sort -u` matters: a `val` + `let` pair or a mutual-rec group repeats a name, so
a raw line count over-reports — the *other* silent error.  State the per-form
split in the document, because the next reader will run the `let` grep, get a
smaller number, and "fix" the doc to the wrong value.  Full story:
`fstar-proofs` §101.

### Error 2 — "mechanically anchored" is a claim, not a vibe

The library had a `the integration test module` module described as binding
every lemma so deletion breaks the build.  It bound **58 of 67**.  The other
nine could be deleted with a green build — and five of those nine were
referenced *nowhere*, i.e. dead code the coverage claim was hiding.

**Rule.** To check an anchoring claim, extract every lemma name — **all three
forms, same blind spot as error 1** — and require it to appear in the
integration module:

```bash
grep -rhoE '^(let|let rec|fn) lemma_[A-Za-z0-9_]+' src/*.fst \
  | sed -E 's/^(let rec|let|fn) //' | sort -u \
  | while read l; do
      grep -qE "(^|[^A-Za-z0-9_])$l([^A-Za-z0-9_]|$)" test/*Integration.fst \
        || echo "MISSING $l"
    done
```

Any `missing` entry falsifies "every lemma is anchored".  A sweep built on
`^let` alone reported **full coverage** while 4 `let rec` lemmas were in fact
unanchored — so re-run with the three-form pattern before believing a
"nothing missing" result.

Then decide per lemma: **anchor it** (if `src/` uses it) or **delete it** (if
nothing does).  Do not anchor dead code — an anchor for an unused lemma makes
deletion harder, which is backwards.

> BSD/macOS `grep` has **no `\b`**.  `grep -c "\b$name\b"` silently returns 0
> for every name, so a sweep written that way reports *everything* missing — a
> broken sweep that looks like a disastrous finding.  Use
> `-E "(^|[^A-Za-z0-9_])$name([^A-Za-z0-9_]|$)"`.

### Error 3 — a count without its command drifts, and the drift is invisible

The same README had earlier said 93 lemmas (truth 67) and "93 `Seq` lemmas"
when `FStar.Seq.Base` + `FStar.Seq.Properties` export **145** `val`s.  Both
numbers were plausible; neither was reproducible.

**Rule.** A published count carries the command that produces it, or a rule
precise enough to be machine-checked.  "102 lemmas (62 `let` + 31 `let rec` + 9
`fn`)" survives a re-audit; "93 lemmas" does not — and neither did "67", "76"
or "71", each of which was written down as verified.

**Corollary: grep the whole repo for the old number when you change it.**  A
count typically lives in three places (a doc comment, a README table row, a
prose summary).  Fixing one and not the others is how a stale total outlives
its correction.

### The audit lesson under all three

A count is a **claim about the code**, not a fact about the document.  Every
one of these was a number that had been copied forward through edits without
being re-derived.  Re-derive from source before publishing, and show the
arithmetic.

---

## 12. A cross-repo parity gate must compare the SHARED parts, not demand equality

Verified 2026-11-08.  The failure mode is the mirror of §10: there the gate
checked the wrong *files*; here it checks the right files with a relation that
is too strong, so an **unrelated change in the sibling repo turns this repo's
build red**.

### The case

the README parity check` asserts that this repo's README and
a sibling repo's README` have the **same list** of `##` headings — it diffs
the two lists and fails on any difference.  That held for months.  Then
a sibling repo added a ninth section (`## The gate that keeps the gates honest`,
describing `Axioms.lean`/`lake build`) and this repo went red:

```
FAIL: the eight ## headings do not match a sibling repo README.md in name/order
  -## The gate that keeps the gates honest
```

**Nothing here was wrong.**  The local README still had exactly the eight
expected sections.  The check was asking "are these two documents identical in
structure?", which is not the property it documents ("the eight **shared**
sections agree in name and order").

### Why it matters more than a broken build

- **It misattributes blame.**  A red gate in the middle of unrelated work reads
  as "I broke something", and the cheap fix is to *edit the local README to
  appease the check* — which is the gate dictating content.
- **It cannot be satisfied.**  The Lean section describes an artifact with no
  F* analogue, so equality is unachievable, not merely inconvenient.
- **Stash-test before believing a red gate is yours.**  `git stash -u`, re-run,
  `git stash pop`.  Ten seconds, and it distinguishes "my regression" from
  "the sibling moved" — the same discipline as §95's "look for a
  counterexample to your own obligation" applied to build state.

### The rule

State the relation the check *claims* and implement exactly that:

```bash
# WRONG  — any sibling addition breaks us
diff <(headings ours) <(headings theirs)

# RIGHT  — we own these names and this order; additions elsewhere are theirs
for h in "${expected[@]}"; do check ours contains h, in order; done
```

and have the check **print what it skipped**, so a genuinely missing shared
section is still caught.  A parity check that cannot say "extra section in the
sibling, ignored" forces reviewers to guess.

**Not fixed at the time** — it needs its own change plus a mutation test, per
§10's rule 3 that a new check must be mutation-tested.  Recorded here so the
next session does not read it as a regression.


## 13. Verifying ONE module by hand: the four flags, and the three ways it silently misleads

Verified 2026-11-09 (the package). Needed whenever you verify a scratch
module or one file without `make check`.

### The command that works

```bash
work=$(mktemp -d); mkdir -p "$work/out"
cp "$FSTAR_CHECKED"/*.checked "$work/out/" 2>/dev/null        # (2) below
UIDIR="$(fstar.exe --locate_lib)/ulib"
fstar.exe --no_default_includes --include "$UIDIR" \
  --include "$REPO/src" --include "$REPO/test" \
  --already_cached 'Prims,FStar,Pulse.Nolib,Pulse.Lib,Pulse.Class,PulseCore' \
  --z3rlimit 120 --cache_checked_modules --cache_dir "$work/out" --odir "$work/out" \
  "$work/Mod.fst"
```

### The three traps

1. **`Error 141: Interactive mode only supports a single module. Expected
   module X`** — the *filename* must equal the module name.  Spike files whose
 names do not match (the probe declaring `module AltA5`) must be **copied
   into a scratch dir under the module name** first.  That is why spike runners
   carry a `file:Module` table.
2. **`Error 317: Expected Prims to be already checked`** — you must seed
   `--cache_dir` from `$FSTAR_CHECKED` (the devShell's pre-verified stdlib).
   Without the seed, `--already_cached` has nothing to find and every run
   re-checks `Prims`.
3. **`Warning 241: Unable to load ... does not exist; will recheck`** — expected
   on a fresh scratch dir; it is noise, not a failure.  Do not "fix" it by
   dropping `--already_cached`.

### F\* comment nesting bites the shell pipeline

`(\*` opens a comment, and a stray `*)` in prose **closes the file's header
early**.  In this session, writing an inline `(\* ... *)` inside an already-open
doc comment produced `Error 168: unexpected char` three times.  Rules:

- never write `(\*` inside a comment; use plain prose;
- if you edit comments with `python3`/`sed`, prefer removing the comment over
  escaping it;
- a `*)` in the *prose* of a header ends the doc comment, so every later
  declaration becomes "top-level code" and errors look unrelated.

### A file that verifies is the only evidence; a file that parses is not

Several iterations this session ended with "Verified module" printed *and* an
error, because the last declaration failed but earlier ones succeeded.  **Grep
for both `Verified module` and `Error` and read the exit code** — `=== exit=$? ===`
on its own line is the only reliable witness.

## 14. Moving the F* pin across releases: the three things that break downstream

Verified 2026-11-16 moving 13 consumer flakes `v2026.09.20+lsp` →
`v2026.10.25+lsp` → `v2026.11.15+lsp`.  The version bump itself is a one-line
edit; these are what actually fails.

### 1. The upstream tag may not build at all — check before blaming your fork

`v2026.10.25` and `v2026.11.15` **were unbuildable** as first pinned (the
current pin fixes this), for a reason unrelated to any local change:

```
building z3-5.3.0
  applying patch .../fix-pkg-config-paths.patch
  Hunk #1 FAILED at 1.
```

nixpkgs packages z3 **5.1.x**, and its `fix-pkg-config-paths.patch` rewrites
5.1.x's `z3.pc.cmake.in`.  `.nix/z3_5_3_0.nix` does `z3.overrideAttrs`, so it
inherits that patch and applies it to **5.3.0** source, where the hunk no longer
matches.  5.3.0 still has the *bug* the patch fixed (`${exec_prefix}/` prefixed
onto an absolute `@CMAKE_INSTALL_LIBDIR@` yields `${exec_prefix}//nix/store/…`,
which the pkg-config fixup rejects), so the correct repair is a **new patch
written against 5.3.0's template** and `patches = [ ./my.patch ];` — not
`patches = [ ]`, which fails later in `fixupPhase` with
`Broken paths found in a .pc file!`.

> **Diagnose bottom-up.** Build `.#z3` first, then `.#` — a z3 failure wears
> the same "Cannot build …/fstar-…drv" shape as an F* failure.

### 2. Every consumer must now pass the arguments `fstar.nix` gained

`v2026.11.15` added a required `mimalloc-src` (it copies the source into
`ulib/c/mimalloc` for the Cherry C backend) — *historical*, and stated as an
example.  The *current* argument list is whatever the pin's `fstar.nix` takes:
re-read it rather than copying this one.  Every flake that
`callPackage`s `.nix/fstar.nix` directly must supply it, or **evaluation**
aborts:

```
Function called without required argument "mimalloc-src" at .nix/fstar.nix:11
```

The fix pattern, per consumer flake:

```nix
mimalloc-src = { url = "github:microsoft/mimalloc/v3.6.1"; flake = false; };
# ...
fstar = (ocamlPackages.callPackage (inputs.fstar + "/.nix/fstar.nix") {
  inherit version z3;
  inherit (inputs) mimalloc-src;   # <-- required by the current fstar.nix
  ocamlLibraryPath = "";
});
```

Pin the **same tag the fstar flake itself pins**, so the two cannot drift.

The pin the fork carries is only the `+lsp` suffix — the *language and
toolchain* surface is upstream F\* latest, so the arguments `.nix/fstar.nix`
requires track upstream's own build.  When you move the pin, re-read the
argument list **once** and mirror it in every consumer; a missing argument is
an evaluation error, not a build error, so `nix flake metadata` will not see
it.

> **Do not replace the `buildPhase`.**  Patching a derivation's `buildPhase`
> with your own means every later upstream change to it is silently dropped.
> Pass the new argument and stop there.

### 3. A new default solver invalidates proofs, in the fork AND in the consumer

F* made Z3 5.3.0 the default in `v2026.10.25`, and it is stricter.  Two
consequences:

- **Upstream's own `ulib`/pulse may not verify.**  `ulib/FStar.Int.fst`'s
  `ones_to_vec_lemma = ()` had to be repaired by hand; see
  [fstar-proofs §116](../fstar-proofs/SKILL.md) for the mechanism and the
  "name the fact, don't raise the limit" rule.
- **Downstream repos break independently.** Moving the package needed two
  outer fixes (one rlimit, one 36-minute *hang* turned into <3 min by asserting
  two `%` bounds per step).

So a pin bump is **not done when the flake evaluates.** The gate is:

```bash
for d in <repos>; do (cd $d && nix build .#checked --no-link) ; done
```

and each `-checked` must actually run.  Expect to repair proofs in proportion
to the repo's size; do not report "migrated" from `nix flake metadata`.

### Corollary: the pin is a fork — it carries the LSP server, not a version

The `fstar` flake input points at the `dysinger/fstar` fork, whose only
difference from upstream is that it **carries the LSP server** (upstream does
not ship one).  The tag suffix says exactly that — `+lsp` — and the base is
whatever upstream release the fork currently tracks, i.e. **the latest**.  Read
the pin out of the flake (`inputs.fstar.url`) rather than hardcoding it.

When the upstream base moves, the fork must be rebuilt: cherry-pick the LSP
commit onto the new upstream tag and resolve the conflicts that upstream's own
progress creates (they recur in `FStarC.Errors.Codes` — upstream keeps claiming
new error codes; the LSP errors just move up), then re-tag and re-push.  Always
verify the new tag resolves before re-pinning consumers:

```bash
nix flake metadata "github:dysinger/fstar/<the pin's tag>"   # before touching consumers
```

---

## 15. Custard: the only C-extraction path, and Pulse: the only stateful language

F\* latest ships **Custard**, a whole-program, demand-driven, monomorphizing
extractor whose C backend emits direct C11 with **no runtime glue**, and
**Pulse** (`#lang-pulse`, `fn`, `pts_to`) as the stateful language that Custard
understands.  There is no other route to C.

```fstar
module Pulse.Module
#lang-pulse

open Pulse
open Pulse.Lib.Reference
module A = Pulse.Lib.Array
module US = FStar.SizeT
module U8 = FStar.UInt8
module U32 = FStar.UInt32
module Seq = FStar.Seq
open FStar.Seq
open FStar.Int.Cast
```

### The Pulse stdlib ships inside the install

Under `$(fstar.exe --locate_lib)/pulse` (~81 modules under
`ulib/pulse/lib/pulse/lib/`).  The include chain it needs (when the Makefile
uses `--no_default_includes`):

```
--include $lib/fstar/pulse/common          # Pulse.Lib.Core, Pulse.Main (fsti)
--include $lib/fstar/pulse/common.checked
--include $lib/fstar/pulse/pulse/lib       # Pulse.Lib.Array, Pulse.Lib.Vec, …
--include $lib/fstar/pulse/pulse.checked
```

- Skip re-verifying the Pulse stdlib with
  `--already_cached Prims,FStar,Pulse.Nolib,Pulse.Lib,Pulse.Class,PulseCore`.
- **Seed the `--cache_dir`** with pre-verified `*.checked` or Error 317
  ("Expected Prims to be already checked") fires.  The three sources are
  (a) `$FSTAR_CHECKED/*.checked` (the `fstar-checked` flake input, exported as
  `FSTAR_CHECKED` by the flake devShell), (b)
  `$(fstar.exe --locate_lib)/pulse/common.checked/*.checked`, and (c)
  `$(fstar.exe --locate_lib)/pulse/pulse.checked/*.checked`.  Copy all three
  into the cache dir — ~517 files.

  > **Corrected 2026-12-12 — the old parenthetical here said the
  > `$(FLIB)/ulib` dir "has **no** `.checked`" and gave that as the reason you
  > need (a).  It is literally true and it misled a whole session:** the cache
  > is a **sibling directory**, `$(FLIB)/ulib.checked/` — 377 files, present in
  > the F\* derivation (`stage3/Makefile` `install:`), and named in
  > `$(FLIB)/fstar.include` alongside `ulib` and `pulse`.  So an F\*
  > **without** `--no_default_includes` finds it automatically and re-verifies
  > nothing.  Measured: a ~1,500-line spec module verifies from cold in **2.3 s**.
  > You only need to seed a `--cache_dir` by hand when you pass
  > `--no_default_includes` **and** `--cache_checked_modules`.


### A Pulse module without `#lang-pulse` reports `Error 168`, which looks like "Pulse is not installed"

**Measured 2026-12-12, and it cost a whole day.** A module whose first lines are

```fstar
module T
open Pulse
fn my_id (x: U32.t) returns U32.t { x }
```

fails with:

```
* Error 168 at T.fst(4,2-4,2):
  - Syntax error
```

That message names a **syntax** error, so the natural reading is "the Pulse
extension did not load" or "this toolchain has no Pulse" — and a session that
reads it that way will go looking for a missing transpiler that does not
exist.  `fstar.exe` parses Pulse natively; there is no separate `pulse2fstar`
executable.

**The fix is one line, on the line after `module X`:**

```fstar
module T
#lang-pulse      (* <-- required; without it every `fn` is Error 168 *)
```

**How to tell it apart from the other `Error 168` causes** (a `total` keyword,
a `;` before `#pop-options`, a stray `(*`): this one always points at the `fn`
keyword, and only in a module that uses Pulse syntax.

**A second consequence, worth knowing:** the plain
`fstar.exe -c --include $(fstar.exe --locate_lib)/ulib` that a spec-tier
derivation runs **also verifies a Pulse module**, because
`lib/fstar/fstar.include` lists `ulib`, `ulib.checked` and `pulse`.  Measured:

```
fstar.exe -c --include "$ulib" --include . M.fst
  ->  Verified module: M
```

So a Pulse module needs **no extra flags to verify**.  The four `--include`
paths and `--already_cached` are needed only when you use
`--no_default_includes`, or when extracting with `--codegen C`.

### A record literal inside a Pulse `fn` body reports `Error 72` — build it via a top-level function

**Measured 2026-12-12 (`v2026.12.06`), cost ~30 min.**  A Pulse `fn` whose body
returns a `{ … }` struct literal fails:

```fstar
type r = { succeeded: bool; value: U8.t; next: U32.t }
fn f (…) returns r { { succeeded = true; value = y; next = i } }   (* Error 72: Identifier not found: succeeded *)
```

The fix is a **top-level** constructor (a plain F\* `let`, outside the `fn`),
which a `fn` body can call:

```fstar
let mk (ok: bool) (v: U8.t) (n: U32.t) : r = { succeeded = ok; value = v; next = n }
fn f (…) returns r { mk true y i }                    (* OK *)
```

The same top-level `let mk … = { … }` **verifies fine** — only a record literal
*inside a `fn` body* is Error 72.  This is the opposite of the Error 72 in §5's
nix table (a missing `ulib` include); the message is identical, the cause is not.

### Pulse `ensures` does NOT inherit the `requires` facts — re-state any bound the postcondition needs

**Measured 2026-12-12.**  A postcondition that reads the input (`Seq.index s0 i`,
`b.(j)`) needs the bound (`i < Seq.length s0`) **in scope**, but the `**` framing
of an `ensures` sees only the heap, not the pure `requires`.  Re-state the bound:

```fstar
requires  A.pts_to b s0 ** pure (A.length b == Seq.length s0 /\ U32.v i + 1 <= A.length b)
ensures   A.pts_to b s0 ** pure (A.length b == Seq.length s0 /\ U32.v i + 1 <= A.length b /\
                                 r.value == Seq.index s0 (U32.v i))
```

Without the repeated bound, `Seq.index s0 (U32.v i)` is `Error 19` — *"expected
type `i: nat{i < length s0}`, got `uint_t UInt32.n`"*.  Also: `U32.add i 1ul`
needs `U32.v i < 4294967295` in scope (else `FStar.UInt.size (U32.v i + 1) 32`),
so carry that bound too when the postcondition mentions the successor cursor.
### Backend enum (authoritative)

> ⚠ **`--codegen` takes `C`, NOT `Custard`.**  The option's own help prints
> `<OCaml|FSharp|KrmlC|KrmlRust|C|Cherry|Plugin>`, so `--codegen Custard` fails
> with `error: wrong argument given to option 'codegen'`.

> ⚠ **`--custard_backend` DOES NOT EXIST at `v2026.11.29+lsp` — corrected
> 2026-12-09.**  Measured: `fstar.exe --custard_backend C` →
> `error: unrecognized option '--custard_backend'`.  It was a real flag at
> `v2026.11.15+lsp` (this section's older text) but was **removed**; the target
> language is now selected by the `--codegen` value alone.  So the correct C
> invocation is **`--codegen C --custard_monomorphize_types true …`** with **no**
> `--custard_backend`.  Every `--custard_backend C` in this file's examples was
> written for `v2026.11.15`; drop it on `v2026.11.29+lsp`.  (Run `fstar.exe
> --help` and confirm the option is listed before using any extractor flag — the
> extractor surface has moved between releases.)

`--codegen` accepts **`OCaml` (default here) | `FSharp` | `KrmlC` | `KrmlRust` |
`C` | `Cherry` | `Plugin`**.  There is **no wasm**.  `Cherry` = C +
reference-counted heap cells (experimental).

| Backend | Notes |
|---|---|
| `OCaml` | legacy ML; monomorphic-only for C-like layout |
| `C` | direct C11; requires `--custard_monomorphize_types true` |
| `KrmlC` / `KrmlRust` | legacy re-ingest path (named after the retired extractor); `KrmlRust` broken upstream (431 rustc errors) |
| `FSharp` | `.NET 10`; separate follow-up |

Custard's C backend emits only `<stdint.h>`, `<stdlib.h>`, `<stdbool.h>`,
`<string.h>` (plus `typedef uint8_t custard_unit;`) and compiles with
`-Wall -Wextra -Werror`.

### Required flags for direct C

```bash
# v2026.11.29+lsp — NO --custard_backend (that flag was removed; see above).
fstar.exe --codegen C \
  --custard_monomorphize_types true \
  --custard_entry_module <Mod> \     # library mode (no main)
  --odir out <Mod>.fst
```

- **`--custard_monomorphize_types true` is mandatory for `--codegen C`**
  (C has no type variables → no `Obj.t` fallback).
- **`--custard_entry_module`** roots *every top-level definition* of a module —
  this is library mode (the other backends call it `--extract_module`).
  `--custard_main` names a `main : unit -> Int32.t` to *invoke* on startup;
  `--custard_entry` names a *single* root.

  **Export-surface gotcha (don't re-claim "N fns exported").** With
 `--custard_entry the Pulse encoder --custard_entry
 the Pulse decoder`, the emitted `fstar_codec.h`/C file exports
  **only those two named roots** — the individual leaf functions are **not**
  independently callable, and the roundtrip `Lemma`s are erased in any case.
  A claim like "18 API fns + 9 roundtrip lemmas exported" is **false** for a
  single-root build; the only exported surface is the dispatch pair (plus
  whatever `type`s the roots need).  If the *full* surface must be exported,
  use `--custard_entry_module`, and then `noextract`-guard every spec-only def
  you don't want rooted (see "the three rules", item 1).

- A **library has no `main`** — use `--custard_entry_module`, not
  `--custard_main`.  For **several independent leaves in one package**, see the
  "one root file + `--custard_entry`" recipe in §6 — looping the extractor is
  the silent-empty-artifact trap.

### C layout choices

- record → `struct`; all-nullary constructor variant → `enum`;
  single-constructor variant → plain `struct` (no tag/union; keeps tuples/1-ctor
  records free); anything else → tagged union (`enum tag` + `union`).
- matching → **if/else-if chain** (not `switch`) — so a tagged union return
  (e.g. `decode_result_c`) is fine: no struct-return trap.
- constructor applications → C99 compound literals with designated initializers.
- `decode_result_c` (tagged union) **returns by value cleanly** — no out-param
  refactor needed.

### Backend matrix (verified)

| Backend | Mechanism | Status |
|---|---|---|
| `ocaml` | `--codegen OCaml` (legacy ML) | ✅ pure spec extracts (no Pulse needed) |
| `native` (C) | `--codegen C` (direct C11; no `--custard_backend`) | ✅ Pulse leaf extracts + compiles |
| `fsharp` | `--codegen FSharp` | 🟡 `.NET 10`, separate follow-up |
| `rust` | `--codegen KrmlRust` | ❌ dead upstream |
| `wasm` | — | ❌ gone (no backend) |

### `Tot` does NOT block extraction — *pure types* do

"What gates a backend?" is answered by the *types in runtime bodies*, not by
the effect:

| Module kind | Traits | Extracts to |
|---|---|---|
| pure spec (`Seq`/`list`/`nat`/`int`, `Tot`, `Lemma`) | no C repr | **OCaml only** (`--codegen OCaml`) |
| Pulse leaf (`fn`, `U32.t`/`U8.t`, `A.array`, `Int.Cast`) | C-safe | **C + OCaml + F#** (Custard) |

The Pulse leaf's *spec* (in `ensures`/`noextract` helpers) may mention `Seq`/
`find_candidate` (erased), but its *runtime body* must stay in `U32.t` + `A.array`
+ Pulse primitives. This is the reference split: `the core module`/
`the facade module` → OCaml; `the Pulse module` → C/OCaml/F#.

---

## 16. The Pulse idiom that costs the most time (0-admit, extracted to clean C11)

- **Buffer type**: `A.array U8.t` (prefer `Array` over `Vec` — simpler, same
  `SizeT.t` indices).  Heap view is `A.pts_to b s` where `s : Seq.seq U8.t`
  (erased).  `A.pts_to_len b` (ghost) recovers `A.length b == Seq.length s`.
- **Read/write**: `b.(j)` / `b.(j) <- x` — `j : SizeT.t`.  Convert a `U32.t`
  offset with `US.uint32_to_sizet i`.
- **Public API stays `U32.t`** for offsets/`pos`/`n`/`value` (matches the pure
  spec + OCaml extraction); only the buffer read/write boundary uses `SizeT`.

### The three rules that cost the most time

1. **Bounds live in TYPES (refinements), not `pure` preconditions.**  A
   `pure (...)` fact in `requires` is **NOT** available while typechecking the
   `ensures` clause or a body `Seq.index`/`Seq.slice` term.  For a
   self-contained `ensures`, use `A.length b` (a pure `Ghost nat`, always in
   scope) for bounds, and re-assert `A.length b == Seq.length s` inside the
   `pure`.  The canonical pattern is
   `Pulse.Lib.Array.PtsToRange.pts_to_range_index` (bounds as `Ghost.erased
   nat` implicit args).
2. **Never use `U32.v` / `U8.v` / nat `%` in extracted bodies** — `Prims.int`
   has no C representation (Error 368).  Use `FStar.Int.Cast` narrow/widen
   casts: `uint32_to_uint8`, `uint8_to_uint32`.  `U32.v` is fine in specs/`pure`
   (erased).
3. **`U32.add i k` needs an overflow precondition** `U32.v i + k < 4294967296`
   in `requires`.

### Spec functions must be `noextract`

Pure spec helpers (`varint_encode_pred`, `varint_decode_expected`) reference
`Seq`/`Prims.int` and are rooted by `--custard_entry_module`.  Mark them
`noextract` so Custard skips them (it "passes over silently" `noextract` roots)
— otherwise Error 368 (`Prims.int` has no C representation).

### Making the post-multibyte cases prove

`word32be`/`word32le` encoders must use **`U32.div`/`U32.rem`** (not
`U32.shift_right`) so the byte extraction *syntactically* matches the pure
`*.enc` division structure (`v / 16777216`, `(v / 65536) % 256`, …).  Shifts
would require a shift→bytes bridge lemma that no longer exists.

### Roundtrip lemmas are *easy* (unexpectedly) — **EXCEPT varint**

Because the pure `codec` record's `.enc`/`.dec` are **computable projections**,
`dec (enc x)` reduces to `Inr (x, n)` and SMT discharges the roundtrip lemma
automatically — no heap threading at all.  The `token`/`byteval`/`uint8`/
`word16*`/`word32*` roundtrip lemmas verify with zero manual frame reasoning.
`word32be`/`word32le` are *rlimit-sensitive* but terminate (slow, ~90s each at
`--z3rlimit 120`).

**`varint` is the exception — it is a NON-TERMINATING SMT query, not "easy".**

`encode_varint`/`decode_varint` are **hand-inlined** (not `varint.enc`/`.dec`
projections).  `lemma_pulse_roundtrip_varint` composes the two, and the single
(per-`fn`) SMT query must discharge the 5-way threshold split (`<128`, `<16384`,
`<2097152`, `<268435456`, else) through the nested `% 128` / `/ 128` byte
extraction **plus** U32 `U32.add`/`U32.mul` reconstruction.  Z3 spins at 100%
CPU forever — it does **not** time out cleanly, and raising `--z3rlimit` (tested
up to 800) does **not** help: the query is undecided by the solver, not merely
under-budgeted.

### Fix: SMTPat structural lemma for the varint roundtrip

Lift the per-length div/mod decomposition out of the hot query with a pure
`noextract` `Lemma` carrying an `[SMTPat …]` trigger.  The pure module already
exports `lemma_varint_2byte_arithmetic` … `lemma_varint_5byte_arithmetic`
proving `n = 128*(n/128) + n%128` and the multi-byte analogues.  The Pulse
module adds:

```fstar
noextract
let lemma_varint_roundtrip_smtpat (v: U32.t) (s: Seq.seq U8.t) (i: U32.t)
  : Lemma
    (requires varint_encode_pred (U32.v v) s (U32.v i) /\
              U32.v i + nbytes_of_varint (U32.v v) <= Seq.length s)
    (ensures varint_decode_expected i (U32.uint_to_t (nbytes_of_varint (U32.v v))) s
             == DR_Inr ({ n = U32.uint_to_t (nbytes_of_varint (U32.v v)); value = v }))
    [SMTPat (varint_decode_expected i (U32.uint_to_t (nbytes_of_varint (U32.v v))) s)]
  =
  let n = U32.v v in
  if n < 128 then ()
  else if n < 16384 then DC.lemma_varint_2byte_arithmetic n
  else if n < 2097152 then DC.lemma_varint_3byte_arithmetic n
  else if n < 268435456 then DC.lemma_varint_4byte_arithmetic n
  else DC.lemma_varint_5byte_arithmetic n
```

Rules learned:

1. **`--custard_entry_module` roots every top-level def** (reachable **or not**).
   "Only what's in the execution path extracts" is only true for
   `--custard_entry`/`--custard_main` (single-root demand).  For library mode
   (`--custard_entry_module`) the only shield is **`noextract`** — mark every
   spec-only `Lemma`/helper `noextract` or Custard roots it and Error 368 fires.
   A pure `Lemma` body is *also* erased (proofs are `unit`-valued), so it is
   doubly shielded, but `noextract` is what actually stops the rooting.
2. **A pure `Lemma` does NOT fire inside a Pulse `fn` unless SMTPat-triggered.**
   Merely defining the lemma (or even `let _ = lemma …` on the *wrong* buffer)
   leaves the `fn`'s post unproven.  The trigger must match the *exact* term
   SMT sees: here `varint_decode_expected i m s1` where `m` unifies to
   `U32.uint_to_t (nbytes_of_varint (U32.v v))` via `encode_varint`'s post
   `U32.v m == nbytes_of_varint (U32.v v)`.
3. **The hang is z3 at 100% CPU, not 0%.**  The "0% CPU / `stopped`" heuristic
   is only *one* hang signature.  This varint query blazes at ~100% CPU for
   minutes (`ps -o pcpu=,time=` accumulates 1s CPU per 1s wall) and never
   returns; treat *both* 0%-stopped and 100%-spinning-anomalously-long as hangs;
   bisect rather than wait.
4. **Bisecting a `#lang-pulse` module by truncation is off-by-one prone.**
   A `fn`'s body-closing `}` is NOT its last `}` — the `match c { … }` and the
   body `{ … }` are two separate depths, so `head -N` at the wrong `N` leaves
   `brace depth == 1` and F\* reports a bare `Syntax error` at EOF.  Count
   `{}`/`()` balance (a 10-line Python scanner that skips `(* … *)`) before
   each truncation; the green cut points for one module were
   (encoders+decoders) `head -719`, (+dispatchers) `head -863`,
   (+through word16le) `head -974`, etc. — **never** `head -862`.
5. **`varint_decode_expected`/`varint_encode_pred` remain `noextract`** even
   with the SMTPat lemma added; the lemma itself is `noextract` and references
   `Seq`/`Prims.int`, so it must not be rooted.

### `Pulse.Lib.Array.alloc` / `.free` are deprecated but functional

`A.alloc x n` / `A.free a` carry `[@@deprecated "…unsound; only use for model
implementations"]` (Warning 288) but **verify green and extract**.  The
non-deprecated scoped form is `A.with_local init len (fun arr -> body)`, but its
signature (universe-polymorphic `ret_t` + `pre`/`post` slprops) is finicky to
call directly; `alloc`+`free` is the pragmatic choice for a scoped buffer test
(the deprecation is a warning, not an error, and does not gate the build).

### `label` is a **reserved Pulse keyword**

A `#lang-pulse` module cannot use `label` as a combinator name OR a record
field name (`{ …; label = … }` or `{ r with label = … }`) — the parser rejects
it with a bare `Syntax error`.  Concretely: a codebase whose pure spec defines
`label : string -> codec a -> codec a` and a `decode_error` record with a
`label` field **cannot** mix those pure definitions into a `#lang-pulse` module.

**Fix:** split pure tests/definitions (that use `label`) into a plain module,
and put only the buffer-based code into a dedicated `#lang-pulse` module.  Do
not try to `open` the `label`-bearing module from `#lang-pulse`.

---

## 17. Common errors in the Custard/Pulse surface

| Error | Meaning | Fix |
|---|---|---|
| 19 (timeout, word32 roundtrip) | low z3 rlimit | `--z3rlimit 120` |
| 317 | `--already_cached X` but cache lacks `X.fst.checked` | seed cache with stdlib `.checked` (§15) |
| 368 | `Prims.int` reached extraction | `noextract` the spec fn; `FStar.Int.Cast` in bodies |
| 134 / 285 | `Pulse` namespace not found | add the four `pulse/*` `--include` paths (or drop `--no_default_includes`) |
| 180 (`Unexpected operator **`) | `#lang-pulse` not active | load the Pulse lib (`open Pulse`); ensure `#lang-pulse` + Pulse includes |
| 10 | OCaml codegen batch of many files | one file per `--codegen OCaml` run |
| 66 (implicit `p` only in pre/post) | `FStar.Classical.forall_intro_2/3/4` predicate not inferable | annotate `#a`/`#b`/`#p` explicitly (§20) |
| — (hang, varint roundtrip) | 100% CPU z3, non-terminating roundtrip `fn` | SMTPat structural lemma (§16) |

---

## 18. Carry-over facts: `decreases` arithmetic, `forall_intro_2`, `assert_norm`

Three measured facts that every new module runs into.  (For the fourth —
`U8.t` is opaque, so wrapping byte arithmetic goes through `v`/`v_inj` — see
[fstar-stdlib §14](../fstar-stdlib/SKILL.md).)

### Arithmetic `decreases` clauses are BROKEN — use a bare variable or a list subterm

Writing a subtraction of two **bare variables** in a `decreases` clause fails
to parse:

```fstar
let rec go (i: nat) ... : nat (decreases (n - i)) = ...  -- ERROR 208
  (* Unexpected term: ((decreases (-(n, i)))) *)
```

The `-` between two nats inside `decreases (…)` is parsed as a *negated
tuple*, not subtraction.  (`decreases n` and `decreases (n + 1 - k)` written
*bare* also error the same way.)  The working forms:

```fstar
let rec pow2 (n: nat) : Tot int (decreases n) = ...           -- bare nat
let rec bytes_decode (bs: list byte) ... (decreases bs) = ... -- bare list/subterm
```

**Rule:** recurse on a *bare* `nat` or on the *subterm of a list/tuple* (F\*'s
structural order), and return `Tot` — `: Tot (option elem) (decreases ls)`.  Do
NOT use `Seq.length s - i` or any arithmetic in `decreases`.

**REFINEMENT (verified on `a filter module`):** the parse error fires on a
*bare-variable* `n - i` only.  `decreases (length l - i)` where `length l` is a
**function application** (`List.Tot.length l`, not a bare `n`) parses and
verifies fine — used 4× in `lemma_sub_rt`/`lemma_up_rt`/`lemma_average_rt`/
`lemma_paeth_rt` (each `(decreases (length row - i))`, recursing on `i+1`
guarded by `i < length row`).  So: bare `n - i` = ERROR 208; `f l - i` (a call
minus a var) = OK.  Prefer list-subterm recursion anyway.

### `FStar.Classical.forall_intro_2` (and `_3`/`_4`) needs explicit implicit args (Error 66)

A bare `FStar.Classical.forall_intro_2 f` where `f` returns a `Lemma` fails to
resolve its implicit predicate `#p` (and dependent `#b`):

```fstar
(* FAILS — Error 66: Failed to resolve implicit argument ?52 of type
   x: char -> _: list byte -> prop, introduced for Instantiating implicit
   argument 'p'.  "This implicit argument only occurs in a pre- or
   postcondition, so it cannot be inferred." *)
FStar.Classical.forall_intro_2 (fun c rest -> lemma_utf8_decode_prefix c rest)
```

Fix: annotate all three implicits explicitly:

```fstar
FStar.Classical.forall_intro_2
  #FStar.Char.char
  #(fun (_: FStar.Char.char) -> list byte)          (* the dependent b *)
  #(fun (c: FStar.Char.char) (rest: list byte) ->
       utf8_decode_one (char_to_utf8 c @ rest) == Some (c, rest))
  (fun c rest -> lemma_utf8_decode_prefix c rest)
```

`forall_intro_3`/`forall_intro_4` are the same shape (one more `#b` per
quantifier).

### `assert_norm` does **not** reduce `let`-bound variables

`assert_norm (x == E)` reduces the *term* on each side, but a `let x = … in`
binding is a free variable whose definition is not substituted into the
`assert_norm` redex.  So

```fstar
let expected = string_to_bytes "ABC" in
assert_norm (expected == seq_of_list [0x41uy; 0x42uy; 0x43uy])  -- FAILS
```

but the inlined form succeeds:

```fstar
assert_norm (string_to_bytes "ABC" == seq_of_list [0x41uy; 0x42uy; 0x43uy])
```

`string_to_bytes` ultimately calls `FStar.String.list_of_string`, which only
reduces on a *literal* string, and `assert_norm` only normalizes closed terms.
When a `Lemma`'s body fails at rlimit 40 with an `assert_norm` on a `let`-bound
var, inline the `let`.  (Same mechanism on the proof side:
`fstar-proofs` §91 trap 2.)

---

## 19. Reordering or splitting a proof-heavy module

### Extract units by balanced `#push`/`#pop`, never by walking comments backward

To reorganize a large `.fst` (e.g. 163 defs, 80 lemmas) into "layers, each
sorted", do **NOT** write one line-based splitter that walks backward over
`(** *)`/`(* *)` comments to find each def's verbatim block.  A handful of defs
have *inconsistent* doc-comment placement (a duplicated doc comment, a `(* *)`
block and `#push-options` sandwiched between a section header and its def,
`codec` as a `type` wrapped in its own `#push`/`#pop`), so
backward-comment-walking silently mis-splits units and gives a
`#push`/`#pop` imbalance (which corrupts the module).

The reliable unit boundary is the **balanced `#push-options`/`#pop-options`
pairing** — a def's block ends at its `#pop-options`, full stop.  Then reorder
**incrementally, layer by layer**:

1. Extract all units; assert 0 `#push`/`#pop` imbalance per unit, 0 overlap, 0 gap.
2. Classify each def into a semantic layer (core types → helpers → proof
   lemmas → combinators → expansion lemmas).
3. Sort **within** each layer by topological+alphabetical order — NOT pure
   alphabetical, because F\* requires definition-before-use and lemmas form a
 DAG (a single alphabetical lemma block is NOT feasible: `the core module`
   has 23 lemma→lemma edges + edges to non-lemma helpers).
4. Re-verify `make check` (0-admit) after **every** move.  F\* is the ordering
   oracle: an out-of-order reference surfaces as "not found in scope" (Error
   72/241) and is fixed by moving *that one* dependency earlier — don't re-sort
   the whole layer.

Distinguish **proof lemmas** (used *by* combinators) from **expansion lemmas**
(`lemma_{map_,product,byte_val,digits_to_int}_*_eq`) which document a
combinator's `.wfcv`/`.rest_cond`/`.enc`/`.dec` and therefore must come *after*
that combinator.

### Splitting a module: compute the tier closure before moving anything

Learned splitting `the core module` (4,133 lines) into core +
`the split module`. **All of the traps below produce a green build** — that is
the whole point of this section.  (The three build-system traps —
`make check` does not track deps, `include` ≠ `open`, unclosed `(** *` — are
[fstar-build §10b](SKILL.md), [fstar-lang §2](../fstar-lang/SKILL.md) and
[fstar-docs §12](../fstar-docs/SKILL.md).)

Before moving symbol `s` out of core, ask which other moved symbols (and which
*remaining* core symbols) reference `s`.  A dependency edge core → new-module
is a cycle and cannot be built.  Compute it mechanically:

```python
# for each candidate binary symbol, which core symbols reference it?
used = {n for n in candidates
        if re.search(r'(?<![A-Za-z0-9_.])'+re.escape(n)+r'(?![A-Za-z0-9_])', core_text)}
```

In one package this revealed that `varint` (a core leaf) calls
`varint_encode_go`, and `word32be/le` call `lemma_word32_enc_bytes`, and
`digits_to_int` is itself core — so **29 of 35** candidate symbols had to stay
in core.  Discovering that *after* writing the new module is how you get a
103-line module that does not deliver the split it advertises.

Also check the extraction layer: a `#lang-pulse` module that names leaves via
`module DC = the core module` pins those leaves to core, because retargeting
the alias is a source change and some changes freeze their downstream consumers.

### `pow2`-style helpers look like leaf material but are core vocabulary

A helper used by the very symbols you are *moving* must stay where the movers
are.  `pow2` was assigned to the text tier (its only "consumer" was
`string_is_ascii`) — but it had **23 uses inside core** in varint arithmetic
(`value + piece * pow2 shift`) and `assert_norm (pow2 32 = 4294967296)`.  A
text-tier `pow2` would have made core depend on the text module: an immediate
cycle.

Grep the *whole* core for each candidate, not just its nominal consumer:

```bash
grep -cE '\bpow2\b' src/Core.Module.fst   # 23 — it is core vocabulary
```

---

## 20. Extracted-repo uniformity (verified, all 7 repos + template)

When a package is extracted to a standalone `fstar-<pkg>` repo, the repo MUST be
on par with its siblings — not partially uniform, but fully.  Audit **every
file in every repo** against this checklist.

### Byte-identical across all repos (do not diverge)

- `.gitignore` — identical string every repo (covers `out/`, `result*`, `cache`).
- `treefmt.nix` — identical (formats **nix only**; `.fst`/`.md` are deliberately
  excluded because the F\* formatter is broken upstream, see
  [fstar-docs §11](../fstar-docs/SKILL.md)).
- `LICENSE.md` — the AGPL body after the name blurb is byte-identical.

### Uniform-with-per-package-name files

- `LICENSE.md` blurb — the exact pattern is `<name> — a formally verified
  <desc> written in F\*.`  Do NOT drift to "a verified … that extracts to
  C/OCaml/F# via Custard" — that was the template's phrasing and leaked into an
  extracted repo.
- `CHANGELOG.md` — MUST exist in **every** repo (library **and** the flake
  template).  Keep-a-Changelog + SemVer, with `## [Unreleased]` and
  `## [0.1.0] — initial extraction` (package-accurate `### Added` module
  lists).
- `flake.nix` `description` — `"<name> — verified <desc>"`; inputs
  `nixpkgs`/`flake-utils`/`treefmt-nix`/`fstar` uniform, plus per-package
  `fstar-*` dep inputs.
- `default.nix` — deliverable set is ALWAYS `{ checked; ocaml; native; fsharp; }`;
 `pname` drops the `fstar-` prefix; codec dep injected as `pkg-src`/`pkg-checked`.
- `Makefile`, `AGENTS.md`, `API.md`, `README.md` — header/structure uniform;
  README/API content is package-specific (architecture, RFC coverage, module tables).
- Copyright/SPDX header — `Copyright 2026 Department of Code LLC.` +
  `SPDX-License-Identifier: AGPL-3.0-or-later` on every `.fst`/`.nix` (and `.md`
  where used).

### Gotchas

- **No scratch dirs in a shipped repo.**  A `spike/` and `openspec/` dir that no
  other repo has is a uniformity violation (scratch `.fst`/`.c`/`.checked` and
  old change proposals).  Flag and confirm before deleting.
- **HTTPS remotes + `osxkeychain`.**  Set `origin` to
  `https://github.com/<owner>/<repo>.git` (not `git@github.com:…`) and
  `git config --global credential.helper osxkeychain` so pushes don't prompt for
  SSH passwords.  The first HTTPS push caches a PAT.

### Downstream-repo OCaml extraction: extract the dep's pure spec locally, not the wrapped library

A repo that *depends* on an extracted library and wants its own `ocaml` target
hits a cross-repo module-resolution trap.  The dependency's flake `ocaml`
package **wraps** its modules into a namespace (dune `(wrapped true)` default),
so the downstream's extracted `.ml` files — which reference the *bare* top-level
`Core_Module_Types` / `Core_Module` — fail with:

```
File "Pkg_Base32.ml", line 2: Error: Unbound module Core_Module_Types
```

Do **not** link the downstream into the wrapped package.  Instead, in the
downstream's `ocaml-src` derivation, **extract the dep's pure spec
(`the core module` + `the facade module`) locally** via `--codegen OCaml` from the
dep's flake input, compile those `Core_Module_Types.ml`/`Core_Module.ml` into the
downstream's own dune library (unwrapped), and drop the wrapped findlib dep:

```nix
# in ocaml-src buildPhase, before extracting your own pure modules:
for m in Core.Module Facade.Module; do
  ${fstar-exe} --no_default_includes --include "$ULIB" --include ${pkg-src}/src \
    --cache_checked_modules --cache_dir cache --odir cache ${pkg-src}/src/$m.fst || exit 1
  ${fstar-exe} … --codegen OCaml --odir $out ${pkg-src}/src/$m.fst || exit 1
done
# dune: (modules …your-modules… Core_Module_Types Core_Module Custard)
#        (libraries fstar.lib)   ← NO wrapped dep
```

No `Custard` collision: you only extract the codec *pure* spec, never its Pulse
leaf (the leaf is what emits `Custard.ml`).

### Local sibling flake deps: `git+file:///abs/path`, not `path:../`

When a new repo consumes a *local sibling* flake, `path:../sibling` resolves
fine as a URL but **fails during `nix flake lock`** (`error: '...' is too short
to be a valid store path` / pure-eval path restriction).  Use
`git+file:///absolute/path/to/sibling` instead — it locks to the sibling's HEAD
commit; switch to the published `github:<owner>/<repo>` input when the repo
ships.

## 21. A `nix build` that sits at 0% CPU is a HANG, not a slow build — bypass it and extract directly

Verified 2026-11-17 on the package (`v2026.11.15+lsp`, aarch64-darwin). The
`native` derivation re-verifies `the core module` from cold **inside its own
sandbox**, and that `fstar.exe` sat at **0% CPU for 15+ min** with no output —
twice, in two separate invocations.  The same freeze reproduces when the
derivation's verify loop is run by hand.  Per Mandate 3 the process is
*stuck*, not working; `sleep` and retry is the wrong response.

### The tell

| symptom | meaning |
|---|---|
| `fstar.exe` at **0% CPU**, no stdout for minutes | stuck (non-terminating SMT query, or a blocked sandbox step) |
| 100% CPU for many minutes | slow but working — a different problem |
| `nix build` prints `building '...drv'...` then nothing | it is inside the derivation; you cannot see which module |

### What to do instead

Do **not** fight the derivation.  Run the two stages it performs, in your own
shell, where you can see each module and put a hard timeout on each:

```bash
# 1. verify into a SHARED cache, one module at a time, timeout-guarded
nix develop -c fstar.exe --no_default_includes --include "$ULIB" $PULSE_INCS \
  --include ./src \
  --already_cached Prims,FStar,Pulse.Nolib,Pulse.Lib,Pulse.Class,PulseCore \
  --z3rlimit 120 --cache_checked_modules --cache_dir cache --odir cache \
  src/<Mod>.fst

# 2. extract from that cache, once, rooted
nix develop -c fstar.exe --no_default_includes --include "$ULIB" $PULSE_INCS \
  --include ./src --include cache \
  --already_cached Prims,FStar,Pulse.Nolib,Pulse.Lib,Pulse.Class,PulseCore \
  --cache_checked_modules --cache_dir cache \
  --codegen C --custard_monomorphize_types true \
  --custard_entry <Mod>.encode_bytes --custard_entry <Mod>.decode_bytes \
  --odir out src/<Mod>.fst
```

This produced `Custard.c` / `Custard.h` and compiled clean with
`-Wall -Wextra -Werror` **in the same session** where `nix build` never got
past module 1.  The manual path also tells you *which* module is slow, which
the derivation's silence hides.

### One measured detail that costs time

**`--codegen C`, not `--codegen Custard`** (§15).  The wrong value fails
instantly with `wrong argument given to option 'codegen'` — but inside a
derivation that failure surfaces only *after* the long verify stage, so it
reads as yet another hang.  Get the extraction command right and tested
outside the derivation first.

## 22. A two-language parity claim must be DATA, and the checker must read the data

Measured 2026-12-12, in a repo that keeps an F* and a Lean implementation of the
same library side by side.  The owner's instruction was *"the same concepts, the
same types, same combinators, same naming, and the same proofs in both"* — and
three sessions in a row reported "parity" while it was false.

### The failure, in three layers

**Layer 1 — a plan document contradicted itself about one name.**  A row in the
shared contract said both *"the target name is `many`"* and *"`many` = Lean
`decodeRepeat`"*.  A session read the second and shipped `many` in F* and
`decodeRepeat` in Lean.  **Prose cannot be diffed against two source trees.**

**Layer 2 — the fix looked right and was reported as such.**  The session then
put both names in one table, side by side, labelled "parity".  **The two names
in one row were the tell and nobody read it.**  An owner caught it by reading.

**Layer 3 — the check written to prevent it did not read its own input.**  The
table lived in one file; the checker carried a **hard-coded Python list** of the
same rows.  Two copies of the truth.  They drifted inside a single commit: the
table said Lean lacked a lemma that the same commit had added.

### The rules

1. **The dictionary is data and it is the checker's input.**  One markdown table
   of `concept | Lean name | F* name | grade`; the checker **parses it** and
   greps both trees.  A second copy of the rows is the bug.
2. **A row may say `\*(missing)\*`.**  A row that still says missing after the
   code arrives is **STALE** — and a stale row is a **false claim about the
   code**, so it is a **FAILURE, not a warning**.  Measured: a warning version
   exited 0 and the false row would have shipped twice.
3. **A recognised table row that names no declaration is a FAILURE.**  Measured:
   an invented row appended to a table was never parsed and never reported.
   Silence is not coverage.
4. **Fail a parser that matches nothing.**  `parsed 0 rows` → exit 1, never a
   vacuous pass.
5. **The only permitted naming difference is CASE**, plus a genuinely
   inexpressible signature, and each `CLOSE` row must cite the compiler error
   that forces it.  *"I did not get to it"* is not such a citation.
6. **A green build is not parity.**  `checks.<pkg>` runs each prover's own
   proofs plus formatting and never compares the trees.  The claim is the
   checker's `exit 0` **quoted with its count**.
7. **Mutation-test the checker before trusting it.**  Measured matrix that a
   good one should pass: baseline GREEN; a renamed decoder RED; a stale row RED;
   an invented row RED.  The `run.sh`-style linter rule in the same repo had
   drifted the other way — it **rejected correct code** (a new, legitimate
   `run.sh`) because the name it forbade became a live one.  Add a `--selftest`
   that runs every rule both ways: fires on the retired spelling, silent on the
   current one.

### Wiring

Make it a **derivation folded into the package check**
(`extraChecks = [ … parity … ]` in the flake's per-package table), so it runs
with the package and cannot be forgotten.  Measured: **renaming the decoder in
one tree failed the derivation**; restoring it built.  That is the only evidence
that the gate is doing anything.

## 23. Benchmarking extracted C: four ways the number is fiction

Measured 2026-12-12 while building a benchmark for an extracted-C byte codec.
Every one of these produced a **plausible, printable number that was wrong**,
and each was caught only by checking the artifact.

### 1. A local accumulator read after the loop

```c
uint64_t digest = 0;
for (int i = 0; i < N; i++) { digest += op(i); }
g_sink += digest;                 /* WRONG: every iteration but one is dead */
```
The optimiser deletes them and the row reports **0 ps**.  Accumulate into a
`volatile` **global inside the loop**.  Measured: every row read `0 ps` until
this changed.

### 2. A loop-invariant operation

`op` that does not depend on the loop counter is hoisted **out** of the loop
entirely.  Measured on the same file.  Pass the counter into the op:
`one_round(name, OP)` where `OP(bb)` uses `bb`.

### 3. A compile-time-constant input — the subtlest one

The row read the byte at a **literal** index, chosen because that index held
the value the predicate accepts.  Result: the extracted assembly contained
**zero byte loads** (`grep -c ldrb` → 0) and the comparison was between two
differently folded programs.  It reported **2.49×**; the honest figure was
**1.24×** after passing a varying cursor.  **This was an instrumentation
artifact reported as a property of the extracted code.**

**The check:** `cc -O2 -S`, then count the loads the source implies.  A row that
reads a byte whose assembly has no `ldrb` is measuring the optimiser.

### 4. A baseline that folds differently from the extracted side

A `static inline` baseline with a **known** predicate folds it away.  If the
extracted `fn` takes a function **pointer**, the two are not doing the same job
— so that row's ratio is not about the extractor.  State it, or make both sides
opaque.

### The method that survives

Ported from a sibling project's benchmark rather than invented: **alternate**
the two binaries so a load spike hits both; take the **minimum over runs** (noise
only ever *adds* time); check the two drivers' **sinks agree BEFORE believing any
ratio** (if they differ, they do different work); **refuse to print a ratio** for
a round under the clock resolution.  And: *"a benchmark that passes without
printing is not evidence."*

### What a leaf benchmark is not

Benchmarking four leaf `fn`s says nothing about composites.  Say so in the file,
or a reader will take the number as the whole library's.

---

## 24. A ratio is not a measurement until the two arms differ in the INSTRUCTION STREAM

Measured 2026-12-13, pricing the indirect-call cost of a function-valued
constructor (`iso`) in a codec.  §23's four traps are about the *op* being
deleted or hoisted.  This one is different and worse: **the op runs, the number
is plausible, and the comparison is between two copies of the same code.**

### The failure

The benchmark had three arms — DIRECT (call the function by name), INDIRECT (call
it through a function pointer stored in a struct), and FREE (no call).  It
reported

```
ratio indirect_over_direct 0.9940
ratio indirect_over_free   1.0020
```

i.e. "indirection is free", which was the expected answer.  **It had measured
nothing.**  Clang had inlined the DIRECT arm's call *and* devirtualised the
INDIRECT one, so all three arms compiled to one loop and the ratio was 1.0 against
itself.

Made honest with `-fno-inline` and an opaque read, the same code reports

```
ratio indirect_over_direct 1.01-1.02     (14 runs)
ratio indirect_over_free   1.42          (the control)
```

— one call per byte costs **~42%**, and the *indirection* is **~1%** of that.  The
conclusion survived, but the first number was worthless.

### Why it is dangerous, specifically

**The wrong answer agreed with the expected answer.**  Nothing in the result asks
to be checked: you got what you predicted, so you ship it.  Compare §23's traps,
which produce `0 ps` or an obviously absurd figure and therefore announce
themselves.  A collapsed comparison reports `1.00×`, which is a *believable*
number, and `1.00×` is also the honest answer in many real cases.

### The fix: assert the arms' code shapes, in the runner

Check the **disassembly** before printing a number, and **fail (non-zero) if the
shapes are not the ones the measurement needs**:

```bash
clang -O2 -std=c11 -fno-inline -S -o /tmp/x.s the_bench.c
# aarch64: bound call = `bl`, unbound = `blr`; x86-64: `call` vs `call *%r`
body() { sed -n "/^_$1:/,/\.cfi_endproc/p" /tmp/x.s; }
body run_direct   | grep -qE '\sbl\s+_apply_impl' || { echo "direct not bound"; exit 1; }
body run_indirect | grep -qE '\sblr\s'             || { echo "indirect not unbound"; exit 1; }
body run_free     | grep -qE '\s(bl|blr)\s'        && { echo "free has a call"; exit 1; }
```

**Prove the assertion bites, with two mutations** (both measured here, both
REFUSED with exit 1): drop `-fno-inline`; and make the INDIRECT arm call the
function directly.  Without that, the assertion is decoration.

### Three sub-traps found getting there

1. **`-fno-inline` is load-bearing and is not a style preference.**  A `static`
   function whose address is taken is *still inlined at a direct call*, and an
   indirect call through a struct whose single possible value the compiler can see
   is *still devirtualised*.
2. **`noipa` is a GCC attribute; clang ignores it** and prints
   `unknown attribute 'noipa' ignored` — then inlines anyway.  Use the compiler
   flag both honour, and assert the result rather than trusting the flag.
3. **Disassembly mnemonics are per-architecture.**  On `aarch64-darwin` a grep for
   `call` returns **zero** call sites — because ARM spells it `bl`.  "0 call
   sites in main" read as "it was inlined" and was simply the wrong mnemonic.
   Check `uname -m` before writing the grep, or accept both spellings.

### Generalised

**A performance claim is a claim about two program texts.  Print the evidence that
they differ in the way you claim, in the same run that prints the ratio** — the
same discipline §23's *sink agreement* applies to values, applied to code.

## 25. Conformance golden tables in F*: `assert_norm` on concrete projections, not on records

Measured 2026-12-14 (a two-tree codec conformance table; the Lean twin is the Lean skill §20).

- **A row is a `Lemma (decode d s == <literal>)` whose body is
  `assert_norm (decode d s == <literal>)`** — `decode` at a *concrete* `d` and a
  *concrete* `s` norm-reduces.  Keep the statement and the `assert_norm` the
  same term; the module then verifies in ~2 s.
- **Do not try to compare `suffix` records by `==` in `assert_norm`.**  Compare
  the *observable*: `suffix_consumed r` (a `nat`) for decode answers, `Seq.index
  e i` + `Seq.length e` for encode bytes.  A record equality with squash fields
  does not reduce.
- **`assert_norm` will not reduce a `let`-bound value, and inside a statement it
  is `Error 12`** — use it in the lemma body only, and spell the concrete
  literal, not a `let`.
- **An encoder can emit an explicit empty suffix** (`Seq.append … Seq.empty`)
  for a derived combinator, so the literal `Some s1` is NOT the `assert_norm`
  shape: state the raw `Some (Seq.append (Seq.append Seq.empty (Seq.create 1 7uy)) Seq.empty)`
  via `assert_norm`, then the clean `Some s1` via
  `Seq.append_empty_l`/`_r`.  Measured: the clean form alone is `Error 19`.
- **Per-row mutation** (a golden-table gate): one probe module per row, the
  mutation applied to a *definition-only* copy of the decoder module (split the
  file before its first lemma; the mutant then verifies alone and writes a fresh
  `.checked`), `rm -f <probe>.fst.checked` before each row (a stale `.checked`
  makes a probe green — measured: it silently reused the previous run's
  result).  A per-file red says nothing about the other rows.
- **A golden-file driver must print its denominator** (`rows read; tree A n/n;
  tree B n/n`) and a missing golden file must FAIL (`--self-test` exits 1):
  a row read by a regex/split that returns `[]` passes green.

## 26. Pulse `while` loops that EXTRACT: the invariant idioms (measured 2026-12-14)

Measured on a verified Pulse module (F* 2026.12.06, Custard `--codegen C`), a
whole-decode driver over an **index-addressed arena** (`inode = { ntag; left;
right; payload }`), a caller-owned stack array, and the general `ans a` answer.
Every probe here verified (`fstar.exe -c --report_assumes error`, 0 admits)
before extraction was attempted.

**The loop shape that works** (copy it):

```fstar
let inc_le (v n: U32.t) : U32.t =            (* TOTAL clamp — the invariant can unfold it *)
  if U32.lt v n then (if U32.lt v 4294967294ul then U32.add v 1ul else v) else v

fn run (nodes: A.array inode) (n_nodes: U32.t) ... : ans U8.t
{
  let mut pc: U32.t = 0ul;
  let mut fuel: U32.t = n_nodes;
  let mut acc: ans U8.t = mk_fail 0ul;
  while (let f = R.(!fuel); U32.gt f 0ul)          (* ref read in a `let` in the condition: OK *)
    invariant exists* (pcv fv: U32.t) (av: ans U8.t) (sn': Seq.seq inode).
      R.pts_to pc pcv ** R.pts_to fuel fv ** R.pts_to acc av ** A.pts_to nodes sn' **
      pure (U32.v pcv <= U32.v n_nodes /\ U32.v fv <= U32.v n_nodes /\
            A.length nodes == Seq.length sn' /\ U32.v pcv < A.length nodes)
    decreases (U32.v !fuel)                        (* the variant is ghost: 0 C cost *)
  {
    let fv = !fuel; let pcv = !pc;
    let jc = Sz.uint32_to_sizet pcv;
    let nd = nodes.(jc);                            (* array element read: okay *)
    acc := mk_ok nd.payload pcv;                    (* ref write of a record: okay *)
    pc := inc_le pcv n_nodes;                       (* increment via a TOTAL clamp *)
    fuel := U32.sub fv 1ul
  };
  !acc
}
```

Emits a plain `while (fuel > 0) { … nodes[jc] … }` with `nodes[jc]` a single
load and no call.

### What FAILS in the invariant, and why — all `Error 19`

1. **`sp := U32.add spv 1ul` under the invariant `U32.v spv <= U32.v n`** — the
   re-established goal is `U32.v (U32.add spv 1ul) <= U32.v n`, which needs
   `spv < n`, which `<=` does not give.  (An invariant `spv < n` with `add` is
   *false* at the last iteration.)
2. **The `if` branch that picks a new value**:
   `let ok = U32.lt spv n in if ok then { sp := U32.add spv 1ul } else { sp := spv }`
   yields a *ghost conditional* `_sp' == (if ok then add spv 1 else spv)` plus
   `cond == true`; SMT does **not** case-split `cond == true`, so it cannot
   derive the conjuncts about `_sp'`.  **Never let a loop-carried value come out
   of an `if` when the invariant must prove a fact about it** — write the update
   as a total function (a clamp), or keep `ref :=` inside the branches (the
   literal branch value then carries the `cond == true` fact).
3. **An array write inside an `if` branch** whose invariant mentions the array's
   ghost sequence: the branch's `pure (s' == upd s j v)` is conditional the same
   way.  **Write at a clamped index unconditionally** (`clamp_idx spv n_stack`,
   verified) or design the invariant so the goal does not need the conditional
   fact.
4. **`decreases (7 - U32.v kzv)` with a ref convention** — the variant is a
   `Pure` term over the refs; the working form is `decreases (U32.v !fuel)` with
   `fuel` a `U32.t` ref (not a `let mut k = 0ul` whose type binder gets confused
   with the ref name).

### A `Tot` step over the ghost `seq` is an `ensures`-only device

- **`let x = step s0 i` where `step : seq U8.t -> nat -> U32.t`** (a `Tot`
  function over the ghost sequence, with `length`/`index` inside) is
  **`Error 228`** ("Expected a term with a non-informative (e.g., erased)
  type") — the call reads the erased `s0`, so the bound `let` is rejected.  This
  happens outside loops too (a non-loop `fn` with `let x = Seq.index s0 0` is
  the same error).
- **If that call's result reaches the `ensures`** (the `fn`'s postcondition) the
  extractor fails **`Error 368`** — `Prims.int` in `FStar.Seq.Base.length` /
  `Prims.op_Less`, or `Prims.list@uint8` if the `seq` parameter is made
  non-erased.  So a `seq` parameter must stay `#s0 : erased (Seq.seq U8.t)`
  (a non-erased `(s: seq U8.t)` parameter is itself `Error 368`
  `Prims.list@uint8` at extraction).
- **The shape that works**: mark the spec function `GTot` (it never extracts),
  mention it **only in the `ensures`**, compute the runtime value from Pulse data
  (`b.(j)`, `nodes.(j)`, refs), and link them with `assert (pure (y == Seq.index
  s0 i))` inside the body.  Measured: a `fn` whose `ensures` is
  `pure (r == leaf_step nd s0 i)` (with `leaf_step : inode -> seq U8.t -> U32.t
  -> GTot (ans U8.t)`) and whose body does `let y = b.(j); assert (pure (y ==
  index s0 i)); mk_ok y (add i 1)` verifies and extracts to a 3-line function.
- **Function-valued fields of arena nodes work**: a `noeq type inode = { …;
  apply: (U8.t -> Tot (option U8.t)); pred: (U8.t -> Tot bool) }` extracts with
  `option__uint8 (*apply)(uint8_t)` and a `fn` that reads `nodes.(j)` and calls
  `nd.apply x` verifies and extracts (indirect call).  So an `iso` node does not
  need a caller-assisted halt; only the *polymorphic* spec AST does.
- **A `fn` may take a function parameter** (`ap: U8.t -> Tot (option U8.t)`) and
  its answer may be a polymorphic record `ans a = { ok: bool; value: option a;
  next: U32.t }` — both verify and extract (the answer struct is monomorphised
  `ans__uint8`, with Custard Warning 377: the generated specialization name is
  part of the interface).

---

## 27. A flat, C-extractable arena for a **polymorphic** description: the BYTES-carrier shape (measured 2026-12-15)

The problem: the spec `codec : Type -> Type` is polymorphic (`Seq : codec a ->
codec b -> codec (a & b)`).  A flat, monomorphic node array answering `U8.t`
cannot represent it (`codec (U8.t & U8.t)` ≠ `codec U8.t`), so a per-shape
soundness law ("tieslice") has to be restated for every shape (`ans2`, `ans1`,
…).  Three shapes were spiked; the clean answer is the **bytes carrier**.

| shape | general law? | extracts to C? |
|---|---|---|
| typed/`indexed` arena (`adesc : Type -> Type`, GADT with `Type` fields, or `cell = | C2 : a:Type -> icodec a -> cell` + index recovery) | yes (one law, all seven) | **NO** — `Error 368`: a GADT ctor that stores a `Type` is an existential package; also `Prims.int` in `List.index@cell` (`nat` child index) |
| **bytes carrier** `carrier = seq U8.t` | **yes** — one law `arena_ok` | **yes** |

### The bytes-carrier shape (verified)

    noeq type inode = {
      ntag : U8.t; left : U32.t; right : U32.t; payload : U8.t;
      apply : U8.t -> Tot (option U8.t);
      unapply : U8.t -> Tot (option U8.t);
      islaw : (x y: U8.t) -> Lemma (apply x == Some y <==> unapply y == Some x);
      pred : U8.t -> Tot bool }

    let rec decode_arena nodes k wf s i
      : Tot (option (seq U8.t & nat))
      (decreases (if well_formed_from nodes k then length nodes - k else 0)) = ...

    (* the description is DERIVED from the arena, a Type-valued GHOST: *)
    let rec arena_desc nodes k wf : Tot { gd:Type; g : codec gd } = ...
    (* Seq -> { gd = dl.gd & dr.gd; g = S.Seq dl.g dr.g } ;
       Iso -> { gd = U8.t; g = S.Iso i S.Byte } (returns the CHILD's bytes c) ;
       Alt -> { gd = dl.gd; g = S.Alt dl.g S.Empty } *)

    (* ONE law over all seven constructors and arbitrary nesting: *)
    let arena_ok nodes k wf s i : prop =
      forall c ci. decode_arena nodes k wf s i == Some (c, ci) ==>
        exists x. S.rel (arena_desc nodes k wf).g x c

- The `Seq` clause appends the two carriers (`Seq.append c1 c2`); the `Iso`
  clause returns the **child's own bytes** `c` (guarded `length c = 1`, with
  `nd.apply (index c 0) = Some b'`), NOT `create 1 b'` (the latter forces
  `apply b' = Some b'`, `Error 19` for a non-identity involution).
- `Alt` needs the two arms' descriptors equal (`dl == dr`) — a per-node `squash`
  parameter, NOT the reference's `alt_image_*` (that is an ENCODING fact and does
  not give the type agreement).
- **Mutation-sensitivity is the non-vacuity test**: change `decode_arena`'s
  `Byte` next `i+1 -> i+2` and the law goes RED (`Error 19`).
- The arena's invariant is `well_formed_from nodes k`: every child index is
  **strictly greater** than its parent (pre-order numbering), so the measure
  `length nodes - k` decreases.  A cycle is out of the semantics' domain.

### The driver: one `while` loop, ghost semantics + tie

- A `fn` cannot recurse (`Error 72`) and a self-recursive struct does not
  extract (`Error 368`), so the recursion lives in a **`Tot` ghost semantics**
  `dec_st nodes s k i st` (continuation stack of pending right children, `Alt`
  saves/restores the stack, `Iso` a frame) with the **tie**
  `dec_st nodes s 0 i0 [] == match decode_arena nodes 0 s i0 with None -> None |
   Some (_, ci) -> Some ci`.
- The `fn`'s loop invariant is the same equation at the current state; the
  runtime answer is `(ok, next)` and the bytes are the input prefix
  `slice s i0 next` (no `seq` in runtime data).
- Frames: `FSeq r`, `FAlt r`, `FIso c i0 ap`; a frame snapshots the stack.
  The Alt/Iso tie clauses need their own frame lemmas (the machine walks the
  child WITH the frame on the stack, and `dec_st`'s Alt/Iso are not recursions).

### Two Pulse `fn` idiom fixes (both measured)

- **`Sz.uint32_to_sizet iv` needs `Sz.fits (U32.v iv)`**; a ghost `Seq.length s0`
  carries no `Sz.fits`.  Get it from `A.pts_to_len sarr` **before the loop**
  (then `U32.v iv < A.length sarr` proves the fits).  `Sz.fits (U32.v x)` is
  provable from `Sz.fits n` and `U32.v x < n` (fit lemma).
- **Error 228 `"Got: 'list nat'"` at the ghost `with gstq. assert (GR.pts_to
  gref gstq)`**: adding `A.length sarr == Seq.length s0` to the invariant
  triggers it at `let gst = Ghost.reveal GR.(!gref)`.  Use the `with gstq`
  witness directly (drop the `reveal`); `let gst = gstq` alone does not help.
- Ghost helpers returning `Tot (list nat)` need `noextract` for `--codegen C`
  (Custard `Error 368` `Prims.int` via `List`).

## 28. The all-seven Pulse driver: the uniform entry record `{fk; fa; fi}` (measured 2026-12-16)

`fn decode_arena7` over the bytes-carrier arena, all seven constructors,
verified (0 admit).  What was needed:

- The **stack entry is one uniform 3-word record** `{fk; fa; fi}` (a plain
  record of `U32.t`s; `A.array entry` indexes and typechecks in a `fn`):
  seq → the saved node `fa` is decoded at the answer cursor; alt → on the
  child's FAILURE backtrack to `fa` at the SAVED cursor `fi`; iso → POST-CHECK
  `answer = fi + 1 && apply s[fi] <> None`.  NO separate frame kinds, NO ghost
  frame — the rule is applied to the outcome (`option nat`).
- The loop invariant: drop `simple`; carry `U32.v curv < Seq.length sp0`,
  `U32.v spvv < Seq.length st0`, `well_formed_from sp0 curv`, the ghost
  interpretation of the entry list (`ent_frames es`, the `fa` of every entry),
  and the answer relation as an EQUATION (`dec_st ... == gent ...`), nothing
  as a `match` premise.
- The `decreases` measure: `if !doner then 0 else (if U32.lt !spv st_len then
  1 + (Seq.length sp0 - U32.v !cur) else 0)` — a push moves to a child whose
  index is `> curv` (by `well_formed_from`), so `length sp0 - curv` strictly
  decreases.  A bare `decreases 1` is not well-founded.
- `US.uint32_to_sizet x` needs `fits (U32.v x)`: not derivable from
  `U32.v x < 4294967295`; derivable from `U32.v x < A.length a` (the array
  length has a `Sz.fits` postcondition — `A.pts_to_len a` before the loop).
  Keep `A.length sarr == Seq.length s0 /\ U32.v iv < A.length sarr` in the
  invariant.
- The `ensures` answer relation goes through the ghost `sem`/`gent` tie, whose
  missing piece was the arena genuine-bytes lemma (`decode_arena_genuine`,
  fstar-proofs §151) — the Iso arm needs `length c = 1 ⟹ ci = i + 1`.
- Extraction: a function-pointer field (`apply`) read from an arena node is
  fine; a `seq`/`nat` in runtime data is not (ghost interpretation helpers are
  `noextract`).

## 29. The all-seven tie: a failing SMT unfolding can be a FALSE statement; the fixed ghost machine (measured 2026-12-16)

- **A tie lemma that fails at 3+ `Error 19` sites after several proof shapes
  is a false STATEMENT — build a COUNTEREXAMPLE before trying the next
  tactic.**  `sem_ang` (`sem (es) k i == ang es (decode_arena's cursor)`) was
  false: with an ALT frame on the stack the machine's SEQ-frame `None` arm
  returned `None` and killed the alt's chance to try its right arm, while
  `decode_arena` (and the ghost `dec_st` in `Pulse.fst`) *peeks* the left arm on
  the EMPTY stack then tries right.  The refutation is ~25 lines (real
  `Arena.inode` values + one state): `sem nodes s es 0 0 == None` ∧
  `ang nodes s es None == Some 0` ∧ `decode_arena nodes 0 () s 0 == None` ⇒
  ¬(the tie).  Build the counterexample in its own module, verify it, and
  quote the state.
- **The faithful backtracking ghost** (what the fixed machine is): SEQ and ISO
  frames on `None` PASS IT DOWN (`ang (e::rest) None = ang rest None`); an ALT
  frame on `None` tries its right arm (`fa` at saved `fi`); a failed alt-right
  also passes `None` down.  And the ISO frame's `fa` must hold the **ISO NODE
  index** (not its child), so the post-check `(index nodes fa).apply (index s fi)`
  is the iso node's own `apply` — `decode_arena` post-checks `nd.apply (index c 0)`.
  With these, `sem_tie_ans` proves `sem nodes s [] k i == decode_arena`'s cursor
  (requires `wf`, `i < 2^32-1`, `i <= length s`) and `sem_gen` covers any `es`.
- **The all-seven `fn` loop needs a real termination measure.**  The descend
  arms `cur := nd.left` decrease `n_nodes - curv` (pre-order wf gives
  `left > curv`), but BACKTRACKING sets `cur := fa` which can be SMALLER than
  `cur` — `n_nodes - curv` grows.  So `decreases (if !doner then 0 else (n - !cur))`
  fails at the `doner := true` exit (`0 << meas`) once the pop/backtrack arms
  exist.  The candidate measure: `(cost k + Σ wcost frame)·size + stack-len`
  with `wcost = 0` for ISO frames; the ghost stack must be reachable from the
  `decreases` clause — an `exists*` invariant witness is NOT (move the stack to
  a Ghost ref `GR.alloc`, as the simple-arena fn's `gref` does).  `decreases 1`
  is not well-founded.
- **A Pulse `fn` body with only the descend arms VERIFIES but hangs** — the
  leaf path sets nothing (`doner` stays false, `cur` unchanged) and the
  `decreases` back-edge VC fails *exactly on that path* (`0 << meas`); read the
  context: if it ends with the three `tag_* == false` facts and no new cursor,
  the leaf arm is missing, not the solver.
- **`--report_assumes error` does not flag `admit ()` in a `fn` body the way
  you expect** — a `let`-bound `Lemma` with no argument (`let t : Lemma(...) = ()`)
  is `Effect Lemma used at an unexpected position` (`Error 187`); give it `()`.
- **Z3 does not reduce `U8.eq e.fk f_seq`** in a Pulse module's proof: fk facts
  need EXPLICIT lemmas in an `if`-chain shape (not `let`-bound `prop`s).  And in
  this toolchain a plain-nat obligation `y <= 4294967295 ==> y < 4294967295 \/ y = 4294967295`
  can come back `unknown (incomplete quantifiers)` — a Z3-5.3.0 encoding
  quirk; do not "fix" it by raising the rlimit.

## 30. Pulse `while` decreases via a Ghost ref, and the loop-invariant traps (measured 2026-12-17)

- **A `decreases` clause cannot name an `exists*` invariant witness.**  The
  working form is `decreases (if !doner then 0 else (wmeasure sp0 (U32.v !cur)
  (Ghost.reveal GR.(!gref)) (U32.v st_len + 1)))` with a Ghost reference
  (`let gref = GR.alloc #(list entry) []`), `GR.pts_to gref gst` in the
  invariant, and `gst == st_list stg (U32.v spvv)` a pure conjunct.  Every
  site that changes `spv` must ALSO update the ghost consistently
  (`GR.(gref := e :: gstq)` on push, `GR.(gref := st_list stg (spvv - popnv))`
  on descent) — the gref value is an invariant witness, and inconsistency shows
  up as a LATER branch's `US.v idx < length stg` assert failing (Error 19), not
  at the assignment.
- **`if !x { A } else { B }` gives SMT NO branch fact** for a `bool` ref `x`:
  the branch context has `rewrites_to_p anf0 x` and `rewrites_to_p anf0 true`
  (so `x` is not known false in A).  Workaround: `let v = !x; if not v { … }`
  (a named bool read carries the fact).  A small probe (one `if` over a `bool`
  ref with an `assert (pure (v == false))`) shows it in a few lines.
- **A recursive `let rec` lemma with NO `SMTPat` auto-applies to a `fn`'s
  `assert (pure (...))` only while the SMT context stays small.**  Adding one
  more invariant conjunct (an `ent_pos` stack-position predicate) made the
  auto-application of `ent_ok_gs` stop (Error 19 at the body-head
  `assert (pure (G.ent_ok sp0 (gs gstq)))`); an explicit `ent_ok_gs sp0 gstq;`
  in the body is `Error 228` (`Got: 'list entry'`), and an added
  `[SMTPat (G.ent_ok nodes (gs es))]` on the lemma does not help either.
  Re-derive the assert from the invariant conjunct (`G.ent_ok …` in the
  invariant) rather than from the lemma.
- **A "position" predicate on a top-at-head list is the wrong shape.**
  `st_list stg sp = stg[sp-1] :: … :: stg[0]`, so "frame at list position i has
  `fa > i`" is not what push maintains.  The right shape is over ARRAY indices:
  `ent_pos stg i` — for all `j < i`, non-ISO frame `stg[j]` has
  `U32.v fa > j` (`ent_pos_prefix`, `ent_pos_last` ISO-guarded, `ent_pos_upd`,
  `ent_pos_push` all verify standalone).  It is the invariant that proves the
  descent branch's `U32.v (spvv - popnv) <= U32.v rcv` (the current ONE
  remaining Error 19 in the all-seven candidate v2).
- **A `with popnv rcv …` unpack after the inner loop loses the assignment
  links**: the witnesses are fresh ghost names with no `rcv == e.fa` fact in
  context; the invariant conjuncts must state what the descent case needs
  (`descv == true ==> U32.v (spvv - popnv) <= U32.v rcv`, and the measure
  conjunct `wmeasure rcv (st_list (spvv-popnv)) < wmeasure curv (st_list spvv)`).
- **`assert (pure (…))` over a `list entry` value gives Error 228** when the
  pure term is a runtime `list` (`assert (pure (ent_ok_r sp0 gstq))` is fine
  only while it stays a `prop` with the right erased shape); put the
  `G.ent_ok sp0 (gs (st_list stg (U32.v spvv)))` form in the invariant conjunct
  instead.

## 31. Extracting a second Pulse unit: naming, roots, and the `U32.v` leak (measured 2026-12-17)

A package can hold a second C-extracting Pulse module beside the first; the
pitfalls, each measured on a verified all-seven arena driver:

- **`--custard_entry_module` roots EVERY top-level definition** of the module
  (and its imports are pulled in).  Any spec helper that mentions `U32.v` /
  `nat` / `list` then fails `Error 368 Prims.int`.  Mark every proof helper
  and every spec-only `let` `noextract` (this includes the record helpers and
  the `let f_seq : U8.t = 0uy` aliases if they root further helpers).
- **`U32.uint_to_t (U32.v x)` in a runtime expression leaks into the C** as
  `(FStar.UInt32.v curv :> u32)` and fails `Error 368` in `FStar.UInt32.v`.
  Write `x` (or `U32.uint_to_t k` with `k : nat`) — never round-trip through
  `.v` in a `fn` body.
- **A `let v : nat = U32.v x;` anywhere in the body** is the same leak (a
  runtime binding of `Prims.int`).  `assert (pure (…))` is erased; a `let` is
  not.
- **`--custard_entry <F* long name>`** (e.g. `Pkg.Driver.decode_fn`)
  extracts one root into its own `--odir`; two units can then be installed
  side by side (`include/Custard.h`, `include/arena/Custard.h`) without
  `Custard.h` collisions.  Harnesses that include both must compile in
  separate translation units (the headers re-declare the same struct types).
- **`--custard_dump_ir`** prints the IR; grep it for `UInt32.v` to locate the
  leak (the error message only names the root).
- The emitted `fn` parameter for a record-array stack is `entry *st` (not `uint32_t *`) —
  the harness declares `Data_Codec_…_entry st[N];`.
- Verify the C with `cc -std=c11 -Wall -Wextra -Werror -c Custard.c` before wiring nix.

## 32. Module naming & layout: the owner's parity law, and the measured Lean `srcDir` finding (measured 2026-12-17)

**The law (`MANDATES.md` 33):** parity is not just functionality — **module names,
types, and proofs/tests too**, the SAME module path in BOTH trees.  No `Data.`
prefix, no tier word in the subject slot, no spike words (`Arena`, `AllSeven`,
`Ghost`), no proof adjectives (`Genuine`, `Sound`), no activity words
(`Conformance`, `Wire`, `NonVacuity`, `Handoff`, `Parity`).  An unnamed subject
is a **finding for the owner**, never a session pick.

**The measured facts:**

- **F\* module names are flat files**: `Codec.Decode.fst` → module
  `Codec.Decode` (no `src/`, no `test/` — the owner made the tree FLAT,
  `CODE_GUIDELINES.md` §"Directory layout").  F\* does NOT namespace
  declarations by module path; the qualified name IS the module path.
- **`noextract` is the extraction switch, not a directory** — a top-level
  decl marked `noextract` is skipped by Custard.  Measured: `Spec.Pulse.AllSeven.fst`
  97 marks, `Spec.Pulse.AllSeven.Ghost.fst` 64, `Spec.Pulse.fst` 39 — the ghost
  module is a `Tot` module that is NOT an extraction root (it carries marks
  only because it sits in the `Pulse.` namespace).
- **A bare-name dictionary checker collides where the language does not**:
  `Codec.Decode.decode` and `Codec.Pulse.Decode.decode` are distinct qualified
  names in F\*, but a dict row matched by *bare last name* with 3+ declarations
  is `OVERBROAD`.  Do not rename a function to dodge a checker limitation — the
  checker is wrong if the language is not.
- **`decode_arena` is two declarations** (a `Tot` `let` in `Spec.Arena`, a Pulse
  `fn` in `Spec.Pulse`) — two modules, ONE concept (the checker matched by bare
  name).  When a concept is legitimately split across two modules the
  module-path rule must exempt the pair.
- **`--custard_entry_module` roots every top-level def** (reachable or not), so a
  module that mixes spec helpers must `noextract`-guard them; a module that is
  only `fn`s (+ record types) needs a handful.  (See §31.)
- **The F\* translator's copy of a Lean module is not free**: Lean's 333-line
  `DecodeOne.lean` became 1546 lines / 115 decls in F\* — and had **no consumer**
  (the C tier's runtime is the Pulse `fn`s; the spec tier is `decode`).  A
  module that exists only to mirror the other tree is a finding: delete it.
  *Owner: "That's not parity respecting language differences."*
- **`Codec.Normal` is the missing quotient** — `PAPER.md:268` says the inverse
  law is *modulo equivalence classes*; the old F\* tree named it
  (the reference tree's normalisation module, 181 lines/11 decls + its bytes
  companion 225/22; the Lean side 463).  Its identifiers differ across trees: F\*
  `normal`/`normalizer`/`fill`/`lemma_fill_surj`/`dec_normal`; Lean
  `Normal`/`Normalizer`/`fill_surj`/`decodeNormal`.  Owner: **a departure and a
  strengthening**, recorded in the README.
- **The guideline's `test/` directory is gone**: tests are `Codec.Test.<Component>`
  (flat), and **`Codec.Test.Integration`** binds every test + lemma by name
  (`let _i0 = Mod.lemma`) so deleting one fails verification.  `codec` had none;
  seven other packages in this repo do.  No `src/`, no `test/` — the tree is flat.

## 33. Splitting one F\* module into many: the measured mechanics (2026-12-17)

Splitting a 2200-line `X.fst` into `X.Types` / `X.Decode` / `X.Lemmas.*` (the
one-module-past-a-single-`open` shape) and re-homing the rest measured
these facts — none is obvious from the source:

- **`Warning 247`: F\* does NOT write `<Module>.fst.checked` when a dependency's
  `.checked` is absent** ("Checked file … was not written. Reason: … does not
  exist") — it re-checks the dependency instead.  Consequence: a build loop over
  `*.fst` in *alphabetical* order leaves most `.checked` files unwritten
  (measured: 18 modules verified, **1** `.checked` on disk).  Iterate in
  **dependency order** and assert `#(.fst) == #(.fst.checked)` after the loop.
- **`Warning 274` "implicitly opening namespace `codec.` shadows module
  `pulse`"**: a module whose name starts with `Codec.` makes F\* implicitly open
  namespace `codec`, which shadows the stdlib `Pulse` module (case-insensitive).
  It is a warning only; `--report_assumes error` does not make it an error.
- **`assert_norm` unfolds only definitions of the module it is written in**: a
  lemma `decode_prod_unfold` (`assert_norm (decode (Seq d1 d2) s == pdprod_go …)`)
  that verified beside `decode` fails with `Error 19` after `decode` moves to
  another module (the `assert_norm` does not see across modules).  Keep an
  `assert_norm` beside the definition it unfolds, or re-state it with a
  lower-level lemma.
- **Opening two modules that both declare `rel`**: the LAST `open` wins (measured);
  no ambiguity error.  So a split works without qualifying every name.
- **Record fields are not top-level declarations**: a source-text checker that
  greps `union (let|val|type|fn)` never sees `raw`/`fixed`/`idem` of a record
  type.  A record type in constructor form (`| MkIso : (apply: …) -> …`) *is*
  visible to a `\(\s*apply\s*:` pattern; a `{ raw : … }` record's fields are not.
- **`module M = Mod` alias + `open M` does not work** ("No modules in namespace
  M") — an alias is only usable qualified (`M.name`), and the alias name is
  what a checker sees in type texts.
- **Renaming an identifier with a bare `sed` collides silently**: a
  `decode_arena` → `decode` sweep renamed BOTH the `Tot` model and the `fn` of
  the same final name in ONE module (two `fn decode`s — F\* reported it only
  when the second definition was compiled, as a duplicate name).  Rename longest
  first (`decode_arena_slice` before `decode_arena`), and after a rename grep
  the *count* of declarations per name.
- **The `.checked` file is a cache keyed by module name**: after a rename the
  old `.checked` (stale name) is harmless but new modules need fresh `.checked`;
  delete them (`rm -f *.checked`) before a cold check.
- **`Warning 168` at `module X` when a doc comment precedes `module`** — the doc
  block must be `(** … *)` comment, not bare text.
- **A `noextract` on a top-level decl is legal in any module** (not only in a
  `#lang-pulse` one); it is the extraction switch.  A module that is a test
  module is not an extraction root, but marking the moved decls `noextract`
  documents the intent and is harmless.
- **An `#lang-pulse` module can `open` a pure module, and a pure module can
  `open` a `#lang-pulse` module** (measured: `Codec.Lemmas.Pulse` opens
  `Codec.Pulse` to share the `ans` record; both verify).  Sharing one record
  type this way avoids a third copy of it.
- **`--custard_entry` accepts several entries in one invocation** (repeat the
  flag) — both whole-decode `fn`s extract into one `Custard.{c,h}`; the
  `--custard_c_no_prefix` applies to all.  `--custard_entry_module M` instead
  roots **every** top-level definition of M (so ghost helpers in M must be
  `noextract` or extraction fails, `Error 368` "recursive datatype
  `Prims.list` has no C representation").

## 34. Deleting dead F\* declarations: the measured mechanics (measured 2026-12-18)

When you delete a block of dead declarations from an F\* module, three things
break that a compile alone does not tell you about:

- **`Codec.Test.Integration.fst` binds every declaration by name** — its `_iN`
  lines name the deleted declarations and the module fails with `Error 72`
  (Identifier not found).  Delete the `_iN` lines whose RHS is the deleted
  name and **renumber the rest contiguously** (`let _i1 …`).  A quick way to
  find them: parse the module's top-level `let`/`let rec`/`noeq type`/`type`/
  `val` names, then drop every Integration line whose RHS
  `= Codec.<Mod>.<name>` is not in that set.  Measured: 29 bindings removed
  after one block deletion (397 -> 368); 7 after the next (368 -> 361).
- **DICTIONARY.md §5a rows for the deleted names become `DEAD EXEMPTION`**
  in `check-parity.py` — the checker prints every one (`DEAD EXEMPTION: §5a's
  name row \`x\``).  Delete those rows in the same commit; do not rewrite the
  exemption to a prefix.  (The checker is the source of the list: pipe its
  `DEAD EXEMPTION` lines, extract the backticked names, drop the `name | \`x\``
  rows.)
- **A name defined TWICE in the F\* tree is a trap for the "is it dead?" grep.**
  `Codec.Pulse.Decode.fst` defines its own `driver_ok`, `st_list`, `cost`
  (its own `entry`-typed copies) while `Codec.Lemmas.Pulse.fst` also has
  `driver_ok`, `st_list*` (about `seq U32.t`).  `grep -w` across the tree
  reports the OTHER module's copy as a "use" — `grep -rnw x codec/fstar/*.fst`
  showing a hit outside the defining module does NOT prove the `Lemmas.Pulse`
  one is used.  Check the qualified use (`G.x`) in the consumer
  (`grep -n 'G\.x' codec/fstar/Codec.Pulse.Decode.fst`) before calling a
  declaration live.  When in doubt: do not delete, and record the note in the
  task box.
- **Deleting one block can orphan other candidates; re-verify the box's
  "keep" list.**  A box may say "keep `wf_iso/wf_seq/wf_alt` because
  `Pulse.Decode` uses them" — true — but also "keep `cost`, `st_list*`,
  `driver_ok`" when those are in fact the other module's copies.  Re-run the
  `grep -w` + qualified-use check in the main transcript before assuming.

**Rule (from T12):** re-verify in the transcript, back up to
a backup directory under `$HOME/.cache/` in the same command (and `ls` it),
justify the deletion in the commit message, delete in the smallest group that
compiles, then re-run `fstar.exe -c` on the module, `check-parity.py` exit 0,
and `nix build .#checks.<sys>.codec`.

## 35. Delete / dedupe a declaration and the build-order + extraction-name
consequences (measured 2026-12-18)

Following §34 (delete dead decls), three consequences are not visible in the
single-module check:

- **`src/` `default.nix` keeps a DEPENDENCY ORDER list, not a `*.fst` glob.**
  After deleting a block, if a module now cites a name from a module that
  comes LATER in `order=`, the build fails with
  `FAIL: 19 .fst but 17 .fst.checked -- a module is not in the order list`
  (the cited module's `.checked` did not exist when its dependent was
  checked -> Warning 247, no checked file).  Measured: `Codec.Test.Alt` began
  citing `Codec.Test.Types.b0`, so `Codec.Test.Types.fst` had to move before
  `Codec.Test.Alt.fst` in the list.  Fix: reorder the dependency list, then
  `nix build .#codec-fstar`.
- **De-duplicating a repeated type via `open` changes the extracted C type
  name.**  `ans`/`mk_some`/`mk_none` were declared in BOTH `Codec.Pulse` and
  `Codec.Pulse.Decode`; dropping the `Pulse.Decode` copy and `open Codec.Pulse`
  made the extractor emit `Codec_Pulse_ans__uint8` (the defining module's
  prefix) instead of `Codec_Pulse_Decode_ans__uint8` — and the C harness in
  `pairing.nix` that spelled the old type name failed to compile
  (`unknown type name`).  Re-point the harness's type name in the same commit;
  re-run `nix build .#codec-pulse` and `.#codec-pairing`.
- **A `noextract` is a separate line and is deleted WITH its block.**  When
  the block you delete starts with a `noextract` line, remove that line too
  (a dangling `noextract` before the next declaration is accepted but wrong);
  and a block that is `noextract let x = ...` on two lines needs both lines
  removed.  The same is true for a `(** ... *)` doc block above the `let` —
  walk back over doc comment, `noextract` and the trailing blank when computing
  the block's extent; a plain "delete the `let` line" leaves the doc orphaned.
- **A `let b2 = ...` inside a proof body can be an SMT hypothesis, not dead**
  — see `fstar-proofs` §158.  "grep says 1 hit" does NOT mean delete it; if
  deleting turns the proof RED, restore it and note it in the box.

## 36. Renaming a family across both trees: the measured mechanics (measured 2026-12-18)

Phase 11 renamed five families in one commit (F\* + Lean + Integration + DICTIONARY).

- **A family rename is a word-boundary regex over every file that names it**, not a
  hand edit: `re.sub(r'\b'+old+r'\b', new, s)` over `*.fst`, `*.nix`, `*.sh`,
  `*.lean`, `*.md`.  `slice1` → `tail1` hit `Codec.Types.fst`, `Codec.Lemmas.Decode.fst`
  and `Codec.Test.Integration.fst` — a grep for the declaration alone misses the
  two proof uses in another module and the Integration `_iN` binding.  Check the
  count printed per word (the script prints `old N -> new`).
- **Do NOT rename a prefix that is also part of a longer identifier.**  `wire_b0`
  → `b0` is fine with `\b`; `decode_one` → `decode_at` must NOT also hit
  `decode_one_mem` (rename `decode_one_mem` first, longest key first), and
  `slice1` must not hit `slice10`.  Sort the pairs by descending length.
- **A rename of a `val` + `let` pair renames both lines** (the regex catches
  `val x` and `let x`), and the `.fst.checked` cache must be rebuilt: F\* reads
  the `.checked` of a dependency, so re-verify the **changed** modules in
  dependency order (a `.checked` with the old name is stale).
- **An Integration binding whose TYPE spells a renamed name must be rewritten
  in the same pass** (`Codec.Test.Alt.wire_b0` → `b0`, and the qualified
  spelling `Codec.Test.Types.b0` if that module has the word) — the generator
  is not in the tree; the `_iN` lines are hand-maintained, so re-run the regex
  over `Codec.Test.Integration.fst` and verify it.
- **A renamed name that then collides in the module's `open` scope** (two
  modules `open`ed, both declaring `b0`) breaks `assert_norm` resolution: the
  last `open` wins.  `Codec.Test.Alt` deliberately does NOT `open Codec.Test.Types`
  (its SMT context is isolated) — so its own `b0` stays local, while lemmas that
  cite `Codec.Test.Types.b0` qualified do not collide.
- **The dictionary is the second half of the rename.**  `check-parity.py` fails
  `DEAD EXEMPTION` for every §5a row of an old name and `UNROWED API` for every
  new name; rewrite the §5a `name | old` rows to `name | new`, and the §4
  graded rows' cells.  A row for an absent name is a failure — do not add new
  rows, edit the existing ones.
- **A rename that moves a word into both `Codec.Test.Types` and `Codec.Test.Alt`
  needs an allowlist row** in `check-parity.py`'s `MODULE_PATH_ALLOW` (printed
  with its count), with the reason.  Adding one is honest; hiding one is not.
- **The gate after a family rename** is the full set, not the single module:
  `fstar.exe -c --report_assumes error` on every touched module, `nix build
  .#codec-fstar` (all `.fst.checked` written), `lake build` + `lake build bench`,
  `check-parity.py` exit 0, `check-parity.py --self-test`, `lint-tasks.py`.

## 37. Naming parity across the two trees: F* `let` cannot start uppercase, and the one-word rule is measured by a two-directional gate (measured 2026-12-18)

- **F* `let`/`val` names MUST start lowercase — `let Rel_iso ...` is `Error 168`
  (syntax error).**  A Lean family written in the other tree's word
  (`Rel_iso`, `Suffix.consumed`) is spelled lowercase in F*: `rel_iso`,
  `suffix_consumed`.  That case difference is the permitted one
  (MANDATES 33: "capitalisation does not").  Probe the spelling before you
  plan a rename: `fstar.exe -c` a one-line `let Rel_x ...` gives `Error 168`,
  and `let rel_x ...` verifies.
- **A parity gate that you WIDEN to pass is not parity.**  The honest measure
  is the one-sided list the gate prints before any exemption: 298 F* names
  with no Lean same-word twin (199 C tier, legit; 99 outside), and the reverse
  82 Lean-only names.  A "fix" that made the gate accept §5a rows / paired
  rows / snaked-camel by script looked green and was reverted.
  Close a box by a twin or a rename; never by adding an exemption path.
- **"Same word" is a two-sided mapping, and both sides must be read with the
  namespace in the name.**  The Lean scanner that takes only the last
  component (`m.group(1).split('.')[-1]`) loses `Iso.nil` (stored as `nil`),
  and a `namespace Codec` around `def Iso.nil` makes the full name
  `Codec.Iso.nil`.  Normalise `flat(x) = x.replace('_','').replace('.','').lower()`
  and compare against the full name, its last component, and its
  `Codec.`-stripped form.  Then the real residue is 75 F*-only and 82
  Lean-only — not 99 / 82.
- **A "same concept under two words" pair is the defect, not a caveat.**
  Measured: F* `rel_prod_unfold` / `rel_iso_pack` state what Lean calls
  `Rel_seq` / `Rel_iso`; `seq_rel_unfold` is a duplicate of `rel_prod_unfold`
  in another module.  Rename F* to the Lean word (lowercase) and merge, or
  add the missing `rel_alt`/`rel_empty`/`rel_pure`/`rel_byte`/`rel_satisfy`
  to F* (the `rel` clauses, `assert_norm`, the `rel_prod_unfold` shape).
- **The carrier is the only language-forced asymmetry.**  Lean's
  `cast_*`/`concat_*`/`splice_*`/`bdrop_*`/`btake_*`/`prepend_*`/`sub_sub_*`
  (82 names) exist because its `Bytes n` is a length index (`§8a` row 1);
  F*'s `byte_seq` needs none.  Put that set in ONE dictionary list (printed
  with its count), not 80 §5a name rows.
- **A §5b "reading" of a coined stem is not a citation** (`MANDATES` 34).  The
  C tier's names (`ang*`, `ent_*`, `dec_*`, `gst_*`, `sem_*`, ...) are
  citable only by the §5b table; the rename task is to take the
  `SHARED.md` §5.2 / `README` word (`answer`, `leaf`, `stack`, `remaining`,
  `measure`, `node`, `well-formed`, `decode`'s tie) and rename the whole
  tier — C symbol names (`pulse.nix`, `pairing.nix`, `bench`) in the same
  commit.

## 38. Giving a family its same-word twin in F*: the `rel_*` clause lemmas, the `Iso.*` twins, and the measured count (measured 2026-12-18)

- **The F* twin of a Lean `Iff.rfl` clause lemma is `assert_norm`.**  Lean's
  `Rel_iso`/`Rel_seq`/`Rel_alt`/`Rel_empty`/`Rel_pure`/`Rel_byte`/`Rel_satisfy`
  are all `Iff.rfl` because `Rel` is a `def`.  F*'s `rel` is a recursive `let`,
  so the same clauses are proved with the `assert_norm` shape:
  ```fstar
  let rel_alt (#a: Type) (d1 d2: codec a) (x: a) (s: byte_seq) : Lemma
    (rel (Alt d1 d2) x s <==> (rel d1 x s \/ rel d2 x s)) =
    assert_norm (rel (Alt d1 d2) x s <==> (rel d1 x s \/ rel d2 x s))
  ```
  All seven verified at `--report_assumes error`, rc=0, in `Codec.Lemmas.Types`.
  This is the same shape `rel_prod_unfold` already had — so `rel_seq` REPLACES
  `rel_prod_unfold` and `rel_iso` replaces `rel_iso_pack` (same statement,
  same call sites: redirect them and delete the old `let`; a duplicate `let`
  in another module must go too — `seq_rel_unfold` was `rel_prod_unfold`'s
  twin at the same statement).
- **A `let` with a `Lemma` body can be named without a `val`, and the
  statement's `by`-style casts must be `show`n from the hypothesis that is in
  scope.**  `Iso.*` twins: `iso_unapply_eq_some_of_apply i x y : Lemma (requires
  iso_apply i x == Some y) (ensures iso_unapply i y == Some x) = iso_law i x y`
  — the `iso_law` projection is a `Lemma`, so the proof is the call, not `()`.
  `iso_refl a : iso a a` is an `MkIso` literal.
- **`rel_iso_pack`/`seq_rel_unfold`/`rel_prod_unfold` were the SAME concept
  under three words: removing them is part of the rename, not a slip.**
  `rel_prod_intro` stays (it is F*'s intro lemma, no Lean word).
- **After a rename, `Codec.Test.Integration` is the module that breaks and the
  one that pins the rename.**  Every F* lemma has a `_iN` binding whose TYPE
  restates the lemma; when you replace a name, re-point `_iN`'s `= Old.name`
  to the new module (e.g. `Codec.Lemmas.Types.rel_seq`) and ADD a fresh
  binding for each new lemma (`_i357`–`_i367` here).  Bind every new name:
  the Integration is the by-name guard (`MANDATES.md` 30).
- **What a rename of this kind closes, counted (the honest measurement):** an
  initial 99 raw F*-only names dropped to 75 after the namespace/camel
  convention, then to 56 by: 7 rel_* + 4 iso_* clause/lemma twins, 13 names via
  removing three old-word duplicates, 11 suffix_* Lean twins, the
  `rel_between_fwd`/`_bwd` pair, and the dotted-def scanner fix (6 `iso_*`).
  **The rest (56) are F* proof-internal SMT steps (`memP_*`, `many_*`,
  `optional_*`, `pdprod_go`, `pmap`, `lemma_*`) — the next step of the same
  pass, not a loss.**  A count that disagrees with its own table has shipped
  repeatedly: quote the checker's printed line, not memory.
- **The reverse direction (Lean→F*) needs the carrier list in ONE place.**
  `check-names.py --reverse` reads the `carrier` fenced block of
  `DICTIONARY.md` §3.2 — a `| carrier | name |` line per Lean-only
  length-index lemma; 98 names, printed with its count.  The first write of
  that block did not match the reader (`read_carrier` looked for a backticked
  name; the block had plain names) → count 0 parsed.  Make the format and the
  reader agree, then plant a name and watch the number move.

## 39. The name-parity gate after the twins: dictionary rows, the table parser, and the carrier list (measured 2026-12-18)

- **After a twin the §5a row is superseded**: a `name | X | F* | *Proof-internal
  step (class 2)* …` row for a name that now has a graded §3 row should be
  DELETED (the graded row covers it).  `check-parity.py` will not complain
  either way (it only prints "rows exempting nothing UNROWED today"), so this
  is a cleanup a session must do by reading.
- **A row's concept cell must not contain a `|`** — even inside backticks
  (`` `|s0| = 1` ``).  The markdown table split breaks and the row becomes a
  different column count: `check-parity.py` silently ignores it → "UNROWED
  API" for the name you just added.  Write the concept in words.
- **Rows inserted after a blank line start a NEW (headerless) table** — the
  parser resets `in_table` on a blank line, sees the first row as a `header`
  (not a recognised `Lean`/`F*` header) and drops the rest.  The row must be
  contiguous with the table: insert directly after the last existing row
  (no blank line between).
- **`check-parity.py`'s module-path check applies to EVERY common name**, so
  each new Lean twin must sit in the module the F* declaration lives in: e.g.
  `Codec.Decode` (`pmap`, `pdprod_go`, `decode_prod_unfold`), `Codec.Lemmas.Decode`
  (`unfold_go`, `memP_pdprod_go`, …), `Codec.Lemmas.Types` (`memP_append`, …),
  `Codec.Types` (`tail1`, `lemma_len0`, …), `Codec.Lemmas.Encode`
  (`lemma_append_empty`), `Codec.Lemmas.Combinators` (all 18 `many_*`/`optional_*`).
- **The §3.2 `carrier` block is read in BOTH directions** (`carry` subtracts
  the name from the F* list too): adding `| carrier | byte_seq |` closes the
  F* carrier alias `byte_seq = Seq.seq UInt8.t` (Lean's carrier is `Bytes n`).
  The block is now 99 rows: 98 Lean lemmas + `byte_seq`.
- **The count that closes the pass**, quoted from the checker: `check-names.py
  --assert-empty` exit 0 prints "F* API names with no Lean same-word twin: 0
  (+ 199 C-tier §8a row 3, + 1 carrier §8a row 1)"; `check-names.py --reverse`
  prints "Lean API names with no F* same-word twin: 0"; `check-parity.py` exit 0
  (149 rows, 302 names; 341 §5a rows after the 52 deleted).
- **Do not add an exemption path to close a list** — the closure is a Lean twin
  in the same module (52 this session: 3 + 8 + 13 + 1 + 11 + 16 in the modules above),
  each a graded row (`SAME`, or `CLOSE` §8a row 1 when the statement carries a
  Lean `cast`/`concat`).

## 40. Renaming an entire tier's vocabulary and closing the name-parity gate: the measured mechanics (measured 2026-12-30)

- **A pure alpha-rename preserves verification; proof bodies do not change.**
  One pass renamed 114 of the 201 F*-only C-tier names as a whole-identifier
  regex over the four C-tier modules + `Codec.Test.Integration`:
  `re.sub(r'(?<![A-Za-z0-9_])(name1|name2|…)(?![A-Za-z0-9_])', lambda m: MAP[m],
  src)` with the names sorted **longest-first** and a lookaround (not `\b`: `\b`
  does not stop a `_`-joined identifier mid-word, and F* names are full of `_`).
  Proof bodies are untouched, so every module re-verifies with only the
  `--report_assumes error` check; a whole-tier rename is NOT a proof risk.
  Verify in dependency order (Types -> Lemmas.Pulse -> Pulse -> Pulse.Decode ->
  Integration) after deleting the old `.fst.checked`.
- **The C-visible surface (`fn` names, `ans`/`node`/`entry`/`decode`) is NOT the
  proof-internal vocabulary.**  Renaming proof-internal names leaves the
  extracted C symbol names, the extraction nix files' prefixes, the pairing
  harness and the bench untouched — no tool needs editing.  Check first:
  `grep` the tooling for each renamed name; if none appear, the tooling stays.
- **The C-tier count is a property of the checker's 2-char skip.**  It counts
  only names longer than 2 chars (`len(bare) <= 2: continue`).  Renaming
  `gk`/`gs` to `ghost_frame_kind`/`ghost_stack` moved the count 199 -> 201 with
  no declaration added — the same kind of "a count that disagrees with its
  table" trap.  When the count moves, say why in the commit and the banner.
- **The dictionary §5a/§5b repoint is a regex over the `covers` cell**, not a
  rewrite: the §5a rows are `name | \`old\` | F* | …`, so
  `re.sub(r'^(?:name|prefix) \| \`([A-Za-z0-9_.]+)\`', fix)` where the cell is
  in the map rewrites them in place, and the §5b table's "names that carry the
  word" cells get the new names.  After it the parity checker must show no
  `DEAD EXEMPTION` (old row) and no `UNROWED API` (new name) — the gate is the
  list, not a reading.
- **The carrier list is confirmed per name, not just counted.**  True
  carrier-forced set = Lean's `bdrop`/`btake`/`cast_*`/`concat_*`/`splice_*`/
  `prepend_*`/`drop_*`/`sub_sub_*`/`Rel_cast*`/`emptyBytes*`/`eq_irrel`/
  `rel_byte_cast`/`relRepeat_cast`/`decode_seq_mem`/`splice_read` (70) + `Bytes`
  + `byte_seq` (72).  **NOT carrier:** the seven `Rel_*` clauses (twins exist)
  and the `Iso.*`/`Codec.*` paper values (`nil`, `cons`, `inverse`, `unit`,
  `optionSome`, `betweenIso`, `law_iff`, `refl`,
  `apply_eq_some_of_unapply`, `unapply_eq_some_of_apply`) — their F* twins are
  `iso_*` under the namespace convention.  Read what the set is *for* (a
  cast/Fin/Nat length change), not what it currently lists.
- **Two scanner bugs in `check-names.py` produced 23 phantom carrier names:**
  1. `_lean_namespaces` turned `def Iso.nil` inside `namespace Codec` into
     `Codec.nil` (it took `m.group(1).split('.')[-1]`); it is `Codec.Iso.nil`
     — keep the declaration's own qualification: `ns + '.' + full`.
  2. `reverse()` compared only `word_key(n)` and `word_key(bare)`; a dotted
     Lean path under the namespace-prefix convention (`Iso.nil` <-> `iso_nil`)
     is matched by trying **every suffix** of the dotted path:
     `[word_key('.'.join(parts[i:])) for i in range(len(parts))]`.
  Non-vacuity after the fix: drop F* `iso_nil` -> `Iso.nil`/`nil`/`Codec.Iso.nil`
  come back.
- **`--citable` is the "every name is citable" gate**: for every API
  declaration (module in the API set, probes skipped) it prints the citation —
  graded row / §5a row / carrier list / C tier / builtin — and exits 1 on an
  uncited one.  `603 of 603 API declarations cited, 0 uncited`.  Make it
  non-vacuous by deleting one graded row in a scratch copy (`--root`); both the
  Lean and F* declaration of that name turn `UNCITED` and exit 1.  Its limit:
  it proves a citation exists, not that it is the right word or grade.
- **`--root` must reach the dictionary.**  `citable()` first read the
  dictionary from the script's own directory (`_P(here, 'DICTIONARY.md')`) and
  ignored `--root`; the scratch mutation then passed.  Point every path at
  `root` or the non-vacuity test tests nothing.
- **`__pycache__/*.pyc` is tracked in this repo.**  Importing the parity checker
  from the names checker (`--citable`) regenerates the tracked
  `check-parity.cpython-314.pyc`; restore it (`git checkout -- …pyc`) rather
  than committing binary noise.

## 41. A spike is an experiment, not a repo artifact; the record is the table, not the instrument (measured 2026-12-31)

Two files from a 2026-12-12 experiment (`bench/iso-spike.c`,
`run-iso-spike.sh`) sat in the tree for three weeks and were deleted by the
owner.  Three things were wrong with them, and each is a check a
session can run on its own leftovers:

- **Named for the activity.**  `iso-spike`, `run-iso-spike.sh`, `NOIPA`,
  `opaque8`, `apply_impl`, `run_direct` — none is in the dictionary or the
  paper (`MANDATES.md` 34).  `grep -rn <name>` over the tree finds only the
  file itself.  **A name is a deliverable too.**
- **Outside the build.**  The F* bench is a nix derivation
  (`bench/bench.nix`, an `extraChecks` entry folded into the package's composite
  check: builds `bench-ref` + `bench-pulse`, asserts the sinks agree, a ratio
  exists).  The spike was a hand-run `mktemp -d` script — a number no gate
  re-checks.  **A hand-run script is not a bench; the derivation is.**
- **Priced a thing the tree does not ship.**  It measured `apply` through a
  struct field ("the shape F*'s record and the emitted C give"), but the
  shipped driver (`Codec.Pulse.Decode.fst`) pushes `frame_iso` and descends to
  `nd.left` — it emits no `apply` call.  **Re-read the shipped code before
  citing a spike's premise**: the design it priced was since replaced
  and the file outlived its own premise.

**What to do instead.**  Put the measured table in the doc (`BENCH.md`, a
`SHARED.md` §), keep the backup path in the tasks box, and delete the
instrumentation.  When a spike's question is answered, the *number* is the
artifact; the `.c`/`.sh` that produced it is scaffolding.  One commit: `git rm`
the two files, edit the doc that cited them (and any comment that names them),
tick the box with the backup path + the reason.  The gates do not move: no
build consumed the files.
