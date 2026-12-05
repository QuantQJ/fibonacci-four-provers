# RH heat-positivity translation: first checked layer

This entry ports the assembly of the RH heat-positivity equivalence and two elementary steps inside its analytic proof. It is **conditional** in Rocq and Isabelle. The analytic detection, positivity and explicit-formula inputs remain hypotheses there.

The reference target is `FleetHeatPositivityRH.RH_iff_heat_positivity`, with the arithmetic-side variant `RH_iff_rhs_positivity`, in the existing Lean project at `~/hp-wt/oai-exponent`.

## Precisely what is translated

The three portable files have corresponding definitions:

- `critical_line zero re`: every object satisfying the supplied zero predicate has real coordinate 1/2.
- `heat_positive T`: for every real b with 0 < b ≤ 1 and every real a, T(b,a) ≥ 0.

The zero type is abstract. `im` means the imaginary part of the **ordinate**, not the imaginary part of the zero itself. For a complex zero ρ, the original ordinate is −i(ρ−1/2), so its imaginary part is 1/2−Re(ρ).

| Portable declaration | Checked content | Inputs retained explicitly |
|---|---|---|
| `ordinate_reduction` | Real ordinates imply the critical-line condition | Coordinate identity and vanishing of ordinate imaginary parts |
| `heat_criterion` | Critical-line condition iff heat positivity | Coordinate identity, enumeration of all zeros, analytic detection, forward positivity |
| `arithmetic_transfer` | Replace the zero trace with an equal arithmetic expression | Equality on 0 < b ≤ 1, and the trace criterion |
| `dominant_contradiction` | m ≥ 1, E > 0, q < 1 and mE ≤ qE are incompatible | Only these four scalar inequalities |
| `shifted_height` | Exact change of β²−(γ−α)² when α is shifted | No analytic hypotheses; polynomial identity |

All quantifiers over b and a are retained. There is no finite sampling or replacement by a finite sum in the interface. Conversely, the portable real-valued function T is not independently constructed as the Gaussian infinite sum in Rocq or Isabelle. That construction and its analysis remain work to do.

## Connection to the actual Lean target

`reference/Instantiate.lean` repeats the shared Lean interface verbatim and instantiates it with the original project's nontrivial zeros, canonical enumeration, ordinate, Gaussian zero trace, and arithmetic functional. It proves:

- `RHInterfaceReference.heat_equivalence`, with the same conclusion as the original heat criterion;
- `RHInterfaceReference.arithmetic_equivalence`, with the same conclusion as the original arithmetic criterion.

Both applications compiled and their transitive axiom audits reported only `propext`, `Classical.choice`, `Quot.sound`. `reference/Audit.lean` also audits the original detection, forward positivity and both equivalences. These runs import existing compiled dependencies; they are not fresh rebuilds of all analytic source dependencies and are not independent cross-prover verification of those dependencies.

## Remaining analytic inputs

1. **Detection:** heat positivity forces every enumerated ordinate to be real. Original theorem: `ordinates_real_of_heat_positivity`. Its proof selects a dominant finite group, shifts the centre, controls the remaining terms, and chooses a negative cosine phase.
2. **Forward positivity:** RH makes the zero trace nonnegative. Original theorem: `heat_positivity_of_RH`, via `FleetSquareBank.rhs_re_of_RH`, the explicit formula and a nonnegative summable series.
3. **Explicit formula:** equality of the zero trace and arithmetic side. Original theorem: `FleetPrimePoleBoundRH.zero_trace_eq_rhs`.
4. **Concrete objects:** zeta, its nontrivial zeros, a complete enumeration, the Gaussian transform, infinite sums and the arithmetic functional must be defined and connected in each target prover.

No one of these inputs is labelled discharged by proving the interface. No RH proof is claimed.

The checked scalar steps `shifted_height` and `dominant_contradiction` belong to input 1. The normalized two-term tail estimate has now been ported with explicit thresholds in the [rh-decay entry](../rh-decay/README.md). It covers the nonnegative-coefficient application used here, rather than the full original three-term filter-limit theorem. The phase-selection and final exponential contradiction are now proved in the [rh-phase entry](../rh-phase/README.md). The argument still needs its concrete Gaussian estimates, dominant-group construction and summability in the other provers.

## Run

From the repository root with the pinned tools:

```sh
python3 verify.py --example rh-interface --output verification-output/rh-interface
```

For the application against the existing local Lean project:

```sh
cd ~/hp-wt/oai-exponent
lake env lean ~/rh-cross-prover/library/rh-interface/reference/Audit.lean
lake env lean ~/rh-cross-prover/library/rh-interface/reference/Instantiate.lean
```

Use Lean 4.35.0, Rocq 9.1.1 and Isabelle2025-2. The portable sources use standard libraries only. The reference commands require the separate source project and are not needed to run the three portable checks.

## Dependency record

`reference/dependencies.json` records source hashes and import edges for the reference target's 119 local modules, totalling 20,712 source lines, plus the external Mathlib import. This is an import-closure inventory; it is not a claim that every imported declaration is used by the target theorem. It also records the inspected repository commit. The source hashes identify the actual files even if the checkout contains uncommitted changes.
