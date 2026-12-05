#!/bin/sh
set -eu
# Lake writes package checkouts and build products. Keep the mounted source read-only.
export LEAN_PROJECT=/dependencies/$(sha256sum /source/Lean/lake-manifest.json | cut -d' ' -f1)
mkdir -p "$LEAN_PROJECT"
(
    flock 9
    cd "$LEAN_PROJECT"
    cp /source/Lean/lean-toolchain /source/Lean/lakefile.toml /source/Lean/lake-manifest.json .
    if [ ! -f .prepared ]; then
        python3 /source/reproducibility/fetch_packages.py
        lake exe cache get
        cmp lake-manifest.json /source/Lean/lake-manifest.json
        touch .prepared
    fi
) 9>"$LEAN_PROJECT/.prepare.lock"
exec python3 /source/reproducibility/check.py /results
