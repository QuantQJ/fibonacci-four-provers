# RH analytic translation: negative phase and combined contradiction

This entry proves the cosine phase-selection step and combines it with the independently checked exponential-decay estimate. It uses real cosine and exponential in Lean, Rocq and Isabelle. It does not assume RH.

## Four new statements

| Declaration | Statement |
|---|---|
| `cosine_odd` | For every natural k, cos((2k+1)π)=−1. |
| `phase_exists` | For every positive ω and real threshold S, some real s≥S satisfies cos(ωs)=−1. |
| `phase_contradiction` | A cosine upper bound with m≥1, positive multiplier E(s), and error q(s)<1 throughout s≥S is impossible. |
| `normalized_oscillation_impossible` | The specific exponentially normalized upper bound below is impossible for all s≥S. |

The final statement assumes ω>0, m≥1, A,C≥0 and M,eps>0. It rules out this inequality holding for every real s≥S:

```text
(−m cos(ωs)) exp(Ms) ≤ A exp((M−eps)s) + C exp(−(3/4)s).
```

The proof derives a threshold for the normalized error, then selects an odd cosine phase beyond both that threshold and S. At this phase the left coefficient is m, while the normalized right side is strictly less than one, yielding a contradiction.

These are actual analytic statements with their displayed hypotheses. The last inequality is an explicit premise: the entry does not independently derive it from the Gaussian zero trace or construct the dominant group of zeros.

## Dependency reuse and foundations

Each portable source includes the corresponding four decay lemmas from `rh-decay` unchanged, then adds the four phase lemmas. The copied lemmas are dependencies, not four additional new results. A single source file per backend keeps the existing runner self-contained.

Lean audits allow only its three standard axioms. Isabelle uses HOL and quick_and_dirty=false. Rocq's assembled theorem inherits the standard `Classical_Prop.classic` dependency from the exponential inequality, so this catalog entry explicitly enables the same classical-logic policy as `rh-decay`. Actual assumptions are recorded in the logs.

## Original proof integration

`reference/PatchedHeatCriterion.lean` copies the original `FleetHeatPositivityRH.lean`, adds the portable lemmas, changes the namespace to `RHPhasePatched`, and replaces the original final threshold/phase/normalization/contradiction block with `normalized_oscillation_impossible`.

The remaining original proof supplies the phase frequency, cardinality, positive rates, nonnegative constants, and the inequality from `re_key_estimate`. No new analytic assumption is inserted into the copied Lean theorem. Its concrete compile result, source hashes and dependency audits are saved alongside it. This integration imports other existing Lean dependencies; it is not an independent full rebuild or cross-prover translation of those dependencies.

## Run

```sh
python3 verify.py --example rh-phase --output verification-output/rh-phase
```

Local original-project integration:

```sh
cd ~/hp-wt/oai-exponent
lake env lean ~/rh-cross-prover-release/library/rh-phase/reference/PatchedHeatCriterion.lean
```

The key remaining task for the detection direction is to construct the dominant group and derive the Gaussian upper estimate in the target systems. The general interface continues to mark the full detection theorem as an open input until those steps are established.
