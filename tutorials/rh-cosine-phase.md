# Why decay cannot hide the negative cosine phase

[Previous analytic step](rh-exponential-decay.md) · [Sources and scope](../library/rh-phase/README.md)

The decay lesson produced a threshold after which the normalized error is below one. We must still find a negative cosine phase beyond that threshold. Checking a fixed range of numerical cosine values would not suffice.

## Choose the phase explicitly

For any natural k,

```text
cos((2k+1)π) = −1.
```

If ω>0, choose

```text
s = (2k+1)π / ω.
```

Then ωs=(2k+1)π, so cos(ωs)=−1. We can make s as large as needed: the Archimedean property supplies a natural k with k≥Sω/(2π). This ensures (2k+1)π≥Sω and hence s≥S.

The declarations `cosine_odd` and `phase_exists` prove these statements in all three systems. The proof works for every real threshold, including a negative one.

## Combine the two pieces

Suppose for every s≥S:

```text
(−m cos(ωs)) exp(Ms) ≤ A exp((M−eps)s) + C exp(−(3/4)s),
```

where m≥1, A,C≥0 and ω,M,eps are positive.

Normalize the right side by the positive number exp(Ms). Exponential addition gives

```text
q(s) = A exp(−eps·s) + C exp(−(M+3/4)·s).
```

The decay theorem supplies T such that q(s)<1 whenever s≥T. The phase theorem supplies s≥max(S,T) with cos(ωs)=−1. At this s, dividing the assumed inequality by exp(Ms) gives

```text
m ≤ q(s) < 1,
```

contradicting m≥1. `normalized_oscillation_impossible` checks this assembled argument. Its proof never assumes that a negative phase happens to occur in a finite sampled interval.

## What each prover contributes

[Lean](../library/rh-phase/Lean/Example.lean), [Rocq](../library/rh-phase/Rocq/Example.v) and [Isabelle](../library/rh-phase/Isabelle/Example.thy) each use their own standard cosine periodicity, π positivity, Archimedean property and real exponential identities. The conclusions and assumptions match, even though their tactic scripts differ.

## Exercise: why zero frequency is excluded

What happens if ω=0?

<details>
<summary>Solution</summary>

Then cos(ωs)=cos(0)=1 for every s. There is no negative phase to select, and the left coefficient −m is negative. The contradiction argument no longer works. The original RH detection proof must therefore establish a nonzero frequency; that obligation is preserved in this translated theorem.

</details>

## Where it enters the RH proof

The integration copy of the original Lean module replaces the final block with one application of this combined theorem. The earlier part of the original module still supplies the dominant group and the bound involving its cosine phase. That is why completing this lemma does not by itself finish the entire detection theorem in Rocq or Isabelle.

```sh
python3 verify.py --example rh-phase --output verification-output/rh-phase
```
