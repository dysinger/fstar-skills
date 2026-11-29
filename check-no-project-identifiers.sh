#!/usr/bin/env bash
# check-no-project-identifiers.sh — keep this PUBLIC skill free of any private
# project's identifiers.
#
# This repo is public.  Skill files must teach F* to everyone; they must not
# name the author's own packages, modules, change directories, finding ids,
# commit hashes, or task ids.  That has leaked in three separate times, so it
# is checked mechanically rather than by memory.
#
# Usage:  ./check-no-project-identifiers.sh        # exit 0 = clean
#         ./check-no-project-identifiers.sh -v     # also print the whole file
#
# Exit:  0 clean · 1 leaks found · 2 usage error

set -uo pipefail
cd "$(dirname "$0")" || exit 2

files=(SKILL.md */SKILL.md)
leaks=0

# Each pattern is an ERE.  Keep this list in sync with the never-commit rules
# below it.  Order is irrelevant; grep -E applies them all at once.
PATTERNS=(
  # --- private package / repo names ---
  'fstar-(codec|image|uuid|mime|dns|basen|ip|stm|text|xml)'
  '\blean-codec\b'
  '\bxeno\b|\bXeno\b'
  # --- private F*/OCaml module namespaces ---
  'Data\.(Codec|Image|DNS|Mime|Uuid|XML|Stm|IP)\b'
  'Data_(Codec|Image|BaseN)_[A-Za-z]'
  '\bDataEncoding\b'
  # --- private change directories / spec files ---
  'codec-(strict-isomorphism|paper-fidelity|binary-tier-split)'
  'REQ-[A-Z][A-Z-]+'
  '\bopenspec/changes\b'
  # --- private spike/probe file names ---
  'spike-[A-Za-z0-9_.-]+\.fst'
  'probe-f[0-9]+'
  # --- private finding / task ids ---
  '\bF[0-9]{2,3}\b'
  '\bG[0-9]{1,2}\b'
  '\bT[0-9]+\.[0-9]+[a-z]?\b'
  # --- private nix vars tied to a package name ---
  'codec-(src|checked)|\bcodec_depth\b'
  # --- provenance tables pointing at private files ---
  '`?research\.md`?'
  '`?tasks\.md`?'
)

# Printed once, in the failure message, so the fix is obvious.
cat_rule() {
  cat <<'RULE'
A leak is any of:
  - a private package/repo name (fstar-codec, fstar-image, ...)
  - a private module namespace (Data.Codec.*, Data.Image.*, ...)
  - a private change directory or requirement id
  - a spike/probe file name from a private repo
  - a private finding (F94), task (T4.2b) or change (G8) id
  - a commit hash in `backticks`
  - a `research.md` / `tasks.md` provenance table
Rewrite the sentence so the lesson stands on its own.  Examples:
  Data.Codec.Types           -> the core module
  fstar-codec                -> the package
  (verified `a2460f1`)       -> (verified)
  `bytes_v`                  -> a byte-list combinator
RULE
}

for f in "${files[@]}"; do
  [[ -f "$f" ]] || continue
  while IFS= read -r hit; do
    echo "LEAK  $f:$hit"
    leaks=$((leaks + 1))
  done < <(grep -nE "$(IFS='|'; echo "${PATTERNS[*]}")" "$f" || true)

  # Bare 7-40 char hex in backticks is a private commit hash.  Require at
  # least one a-f letter so a plain decimal literal like `2097152` is not a
  # false positive.
  while IFS= read -r hit; do
    echo "LEAK  $f:$hit"
    leaks=$((leaks + 1))
  done < <(grep -nE '`[0-9a-f]{7,40}`' "$f" | grep -E '`[0-9]*[a-f][0-9a-f]*`' || true)
done

if (( leaks > 0 )); then
  echo
  echo "FAIL: $leaks line(s) name a private project.  This repo is PUBLIC."
  echo
  cat_rule
  exit 1
fi

echo "OK: no private project identifiers in ${#files[@]} skill files."
[[ "${1:-}" == "-v" ]] && cat "${files[@]}"
exit 0
