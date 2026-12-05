# RH analytic translation: explicit exponential decay

This entry proves a real-exponential estimate used near the end of the original heat-positivity detection argument. Its four statements are proved with the actual real exponential functions of Lean, Rocq and Isabelle. They do not take RH, heat positivity, or exponential decay itself as assumptions.

## Statements

For A ≥ 0, rate > 0, eta > 0:

```text
s ≥ (A/eta)/rate  ⇒  A exp(−rate·s) < eta.
```

`decay_after` proves this explicit threshold estimate. The proof uses exp(x) ≥ 1+x and exp(x)exp(−x)=1.

`two_term_decay` adds two such estimates. For A,C ≥ 0 and positive r,d,eta, it uses the witness

```text
T = max((A/(eta/2))/r, (C/(eta/2))/d)
```

and proves for every real s ≥ T:

```text
A exp(−r·s) + C exp(−d·s) < eta.
```

`rh_normalized_small` specializes r=eps, d=M+3/4 and eta=1, assuming M,eps>0. Thus a usable threshold is max(2A/eps, 2C/(M+3/4)).

`tail_contradiction` combines the resulting strict bound with m≥1, E>0 and an upper estimate mE ≤ (normalized tail)E to obtain False. The theorem explicitly assumes that upper estimate; it does not establish it for a Gaussian trace.

## Role in the original proof

The source `FleetHeatPositivityRH.ordinates_real_of_heat_positivity` previously used `OffLineDetection.tendsto_bound` with first coefficient zero, then obtained a threshold from eventual strict inequality. Here an explicit estimate supplies the threshold directly, for the nonnegative coefficients used at that call site.

This port covers that application, not the complete original `tendsto_bound` theorem: the original accepts arbitrary real coefficients and states a filter limit of a three-term expression. The present theorem is a two-term upper estimate for nonnegative coefficients, sufficient for the chosen heat-positivity argument.

`reference/PatchedHeatCriterion.lean` contains a copy of the original module with its namespace changed to `RHDecayPatched`, the portable decay lemmas included, and exactly that threshold step replaced. The original source project remains unchanged. This integration check still uses the original project's other analytic dependencies. Its status and source hashes are recorded in `reference/run-record.json` and its transcript in `reference/patched-heat.log`.

## Reproduce the portable proofs

```sh
python3 verify.py --example rh-decay --output verification-output/rh-decay
```

Use the repository's pinned tools. The corresponding declarations in all three sources are `decay_after`, `two_term_decay`, `rh_normalized_small` and `tail_contradiction`; the Lean namespace is `RHDecay`.

For the local integration check against the existing Lean project:

```sh
cd ~/hp-wt/oai-exponent
lake env lean ~/rh-cross-prover-release/library/rh-decay/reference/PatchedHeatCriterion.lean
```

This establishes one analytic step independently in three systems and tests its use in the original Lean argument. The Gaussian estimates, complete zero enumeration, dominant-group construction, oscillation argument and explicit formula have not thereby been translated into the other provers.

## Foundational dependency audit

Lean reports only propext, Classical.choice and Quot.sound. Isabelle uses HOL with quick_and_dirty=false. Rocq additionally reports standard excluded middle, `Classical_Prop.classic`, through `exp_ineq1_le`; the independent standard-library audit is in `reference/rocq-exp-assumptions.log`. The catalog enables this one named standard axiom for this example only with `classical_logic: true`. Other examples retain their prior allowlist. The runner records both the permitted set and the actual dependencies, and continues rejecting unknown axioms. No user-defined mathematical axiom was added.
