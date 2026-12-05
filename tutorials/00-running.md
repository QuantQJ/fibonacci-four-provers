# 0. Run your first check

[Course index](README.md) · [Next: Binet](01-binet.md)

## Start with exact integer arithmetic

The fastest entry is the Pell suite. Its numerical example is

```text
17² − 2·12² = 289 − 288 = 1
```

The larger theorem explains how to manufacture that solution. No approximation to a square root is involved.

Use the tested versions: Python 3.9+, Lean 4.35.0, Rocq 9.1.1, and Isabelle2025-2. The repository pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. These are the versions used for the saved evidence, not a claim that they are the latest versions. The programs `lake`, `coqc`, and `isabelle` must be available on your PATH, or set `LAKE_BIN`, `COQC_BIN`, and `ISABELLE_BIN`.

From the cloned repository, prepare Lean once:

```sh
cd Lean
lake update
lake exe cache get
cd ..
```

Inspect the menu, then run one example:

```sh
python3 verify.py --list
python3 verify.py --example pell --output verification-output/pell
```

The default checks Lean, Rocq and Isabelle. If only Rocq is installed, start with:

```sh
python3 verify.py --example pell --systems coq --output verification-output/pell-coq
```

That run should report Rocq as verified and `triple_certified` as false: the other two have not run. A missing executable produces an error, not a successful check. The command exits nonzero if a requested check fails.

With an existing matching Lean project, avoid preparing another copy:

```sh
python3 verify.py --example pell --lean-project /path/to/matching-project --output verification-output/pell
```

## Read the evidence

Open `verification-output/pell/summary.json`. Each backend records its status, source hash, version, actual command and log path. The source SHA-256 identifies the exact bytes checked. Modifying a proof afterward requires another run.

The checker builds the selected source in a temporary directory. Old `.vo` files and the presence of a theory file cannot produce a pass. Lean prints the listed declarations' axiom dependencies. Rocq prints their assumptions. Isabelle builds a session with `quick_and_dirty=false`.

All library sources are trusted local code. The runner is not a sandbox for arbitrary downloaded metaprograms. Existing standard-library build artifacts may be reused; checking an example does not rebuild every dependency.

## Troubleshooting

| Symptom | What it means | Action |
|---|---|---|
| Executable not found | The prover is absent or not on PATH | Install/configure that tool or choose an available backend |
| Toolchain or Mathlib mismatch | The project differs from the tested dependency pins | Use the pinned `Lean/` project or a matching existing project |
| Axiom audit fails | A listed audit is absent or reports an unapproved dependency | Read the prover log; do not relabel the result as verified |
| Isabelle lexical error after copying symbols | Source text may contain display Unicode instead of Isabelle escapes | Use the downloadable `.thy` file, whose escapes render in Isabelle/jEdit |
| Timeout | The requested check did not finish within the limit | Inspect the log, then rerun with a suitable `--timeout` |

The HOL Light companion is optional:

```sh
LINE_EDITOR=env HOL_LIGHT_BIN=/path/to/hol-light/hol.sh \
  opam exec --switch=hol-light -- python3 verify.py \
  --example fibonacci --systems hol_light --output verification-output/hol
```

This command runs the original φ and Fibonacci/Lucas companion. Add `--example pell` to run the signed Pell classification and exponent recovery in HOL Light. Select `--example determinants --systems hol_light` for the six theorems about rational bounds from a Pell solution. The library index lists the HOL Light statements available for each collection. [Library index](../library/README.md)
