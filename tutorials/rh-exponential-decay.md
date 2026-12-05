# An actual analytic step: make the normalized error small

[Previous RH layer](rh-interface.md) · [Source and evidence](../library/rh-decay/README.md)

The previous layer ended with a scalar contradiction: a nonempty dominant group cannot be bounded by a normalized error smaller than one. We now prove how the two decaying exponential terms become small.

## One term, with an explicit threshold

Suppose A≥0, rate>0 and eta>0. We want A exp(−rate·s)<eta.
Choose s≥(A/eta)/rate. Multiplying by the positive denominators gives

```text
A ≤ eta·rate·s.
```

The exponential inequality exp(x)≥1+x gives

```text
eta·exp(rate·s) ≥ eta·(1+rate·s) ≥ eta+A > A.
```

Multiply by the positive number exp(−rate·s). Since exp(x)exp(−x)=1, the result is

```text
A exp(−rate·s) < eta.
```

The strict inequality comes from eta>0. We did not assume that an exponential eventually decays: the proof derives the required estimate using elementary properties of exp.

## Two terms

Give each term half the permitted error. Take

```text
T = max((A/(eta/2))/r, (C/(eta/2))/d).
```

If s≥T, the first term is less than eta/2 and the second is less than eta/2. Their sum is less than eta. This is `two_term_decay`.

For the RH argument, the expression is

```text
q(s) = A exp(−eps·s) + C exp(−(M+3/4)·s).
```

Its coefficients are nonnegative and M,eps are positive. Setting eta=1 gives q(s)<1 beyond the explicit threshold. The source proof uses A equal to a finite set's cardinality and C equal to its nonnegative tail-bound constant.

## How the systems prove it

- [Lean](../library/rh-decay/Lean/Example.lean) uses `Real.add_one_le_exp`, positive-denominator inequality conversion, and `Real.exp_add` to establish the reciprocal identity.
- [Rocq](../library/rh-decay/Rocq/Example.v) uses `exp_ineq1_le`, `exp_pos`, `exp_plus`, and exact real arithmetic.
- [Isabelle](../library/rh-decay/Isabelle/Example.thy) uses `exp_ge_add_one_self`, its reciprocal exponential identity, and ordered-field reasoning.

All three quantify over real s. A finite grid of sample values would not prove this statement.

## Exercise: calculate a threshold

Take A=3, C=2, eps=1/2 and M=1/4. Find a threshold guaranteeing q(s)<1.

<details>
<summary>Worked solution</summary>

M+3/4=1. Therefore

```text
T = max(2·3/(1/2), 2·2/1) = max(12,4) = 12.
```

For every real s≥12, the theorem guarantees q(s)<1. This threshold is deliberately simple; it is not claimed to be the smallest possible one.

</details>

## Connect it to the contradiction

If a separate part of the argument supplies m≥1, E>0 and mE≤q(s)E at an s beyond this threshold, divide by E to get m≤q(s)<1, a contradiction. `tail_contradiction` proves the combined implication.

The integration file replaces the limit-to-threshold step in a copy of the original Lean heat-positivity module with this explicit theorem. The rest of that module retains its analytic dependencies. In Rocq and Isabelle, proving that the actual Gaussian trace satisfies the necessary upper estimate remains a separate obligation.
