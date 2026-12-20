# This file is sourced by the scripts from the verification directory.
# Default to a single Lake installation shared by every subproject.
# SETUP is only for the authors' offline Lean + Mathlib directory layout.
if [[ -n "${SETUP:-}" ]]; then
  export PATH="$SETUP/lean-4.31.0-darwin_aarch64/bin:$PATH"
  LIB="$SETUP/mathlib4-4.31.0"
  test -d "$LIB/.lake/build/lib/lean" || { echo "Missing local Mathlib" >&2; return 1; }
  export LEAN_PATH="$PWD/build:$LIB/.lake/build/lib/lean"
  for dep_dir in "$LIB"/.lake/packages/*/.lake/build/lib/lean; do
    if [[ -d "$dep_dir" ]]; then export LEAN_PATH="$LEAN_PATH:$dep_dir"; fi
  done
else
  command -v lake >/dev/null || { echo "Install elan for the toolchain in lean-toolchain." >&2; return 1; }
  test -f lake-manifest.json || { echo "First run lake update and lake exe cache get in base/." >&2; return 1; }
  inherited_lean="$(lake env printenv LEAN_PATH)" || return 1
  inherited_path="$(lake env printenv PATH)" || return 1
  export LEAN_PATH="$PWD/build:$inherited_lean"
  export PATH="$inherited_path"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
