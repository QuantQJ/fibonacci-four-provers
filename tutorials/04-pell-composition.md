# 4. Build new Pell solutions

[Course index](README.md) · [Previous](03-strip.md) · [Next](05-recurrences.md)

Pell's equation is a² − db² = 1, with integers a,b and a chosen d. Suppose we already have two solutions (a,b) and (c,e) for the same d. Define
```text
A = ac + dbe,  B = ae + bc
```
Then (A,B) is another solution. Why?

## The solution: multiply norms

Formally expand both sides of
```text
(ac + dbe)² − d(ae + bc)² = (a² − db²)(c² − de²)
```
The cross terms cancel, and the remaining terms match. If each factor on the right is 1, the result is 1.

You can remember this as multiplication of a + b√d and c + e√d, followed by multiplication with their conjugates. The checked theorem itself uses only integer polynomial arithmetic. It needs no square root and no positivity or nonsquare assumption on d. Those assumptions matter for other questions about Pell equations, not for this identity.

## Read the checked solutions

- [Lean](../library/pell/Lean/Example.lean): `norm_composition` is proved by `ring`; `pell_compose` rewrites with that identity and the two norm-one hypotheses.
- [Rocq](../library/pell/Rocq/Example.v): the same `ring` identity is followed by `rewrite norm_composition, h1, h2`.
- [Isabelle](../library/pell/Isabelle/Example.thy): expand squares with `power2_eq_square`, normalize with `algebra_simps`, then substitute the hypotheses.

A short proof is possible because polynomial normalization is already implemented by the systems. The tactic constructs/checks a justification; the theorem is not accepted because a language model said the expansion looked correct.

### Complete Rocq core

These declarations are copied from the checked file, after its imports and `Open Scope Z_scope`.

```coq
Theorem norm_composition (a b c e d : Z) :
 (a*c+d*b*e)^2-d*(a*e+b*c)^2 = (a^2-d*b^2)*(c^2-d*e^2).
Proof. ring. Qed.
Theorem pell_compose (a b c e d : Z)
 (h1 : a^2-d*b^2=1) (h2 : c^2-d*e^2=1) :
 (a*c+d*b*e)^2-d*(a*e+b*c)^2 = 1.
Proof. rewrite norm_composition, h1, h2; reflexivity. Qed.
```

`Z` is the integer type. `h1` and `h2` are the two solution hypotheses. `Qed` closes a completed proof.

## A concrete solution generator

For d=2, (3,2) is a solution because 9−8=1. Compose any solution (a,b) with (3,2):
```text
(a, b) ↦ (3a + 4b, 2a + 3b)
```
`pell_next` proves that this operation preserves a² − 2b² = 1.

Starting from (3,2), the next pair is (17,12). The checked `pell_example` confirms 289−288=1.

## Exercise: take another step

Compute the successor of (17,12), then check its equation.

<details>
<summary>Worked solution</summary>

3·17 + 4·12 = 99 and 2·17 + 3·12 = 70.
Then 99² − 2·70² = 9801 − 9800 = 1.
The general `pell_next` theorem already proves preservation for this input. The arithmetic here supplies its particular output coordinates.

</details>

## Why one positive unit gives infinitely many solutions

Write the integer coordinates of (a+b√d)ⁿ as (Xₙ,Yₙ), starting at (1,0). Assume d ≥ 0, a ≥ 1, b ≥ 1 and a²−db² = 1. Norm multiplication gives Xₙ²−dYₙ² = 1 for every n. The recurrence gives Yₙ₊₁ = bXₙ + aYₙ ≥ Yₙ+1 because Xₙ ≥ 1 and Yₙ ≥ 0. Thus different indices give different solutions. For any chosen bound B, exponent B+1 gives a solution with Y > B. For d=2 the seed (3,2) supplies all the hypotheses.

The same pair (3,2) also explains why 7/5 has the smallest denominator strictly between 4/3 and 3/2. Squaring the unit gives the next pair (17,12) and tightens both bounds on √2. [Rational bounds from a Pell solution](07-fibonacci-library.md#rational-bounds-from-a-pell-solution)

## All integer solutions for d=2

Take a nonnegative solution (x,y) of either x²−2y² = 1 or x²−2y² = −1. If y > 0, the norm equation implies y ≤ x < 2y. Multiplication by √2−1 sends the pair to (2y−x, x−y). Both coordinates remain nonnegative, the norm changes sign, and the second coordinate strictly decreases. At y=0 the equation forces x=1. Reversing these steps shows that every such pair is a power of 1+√2. Strict growth of its second coordinate makes the exponent unique.

| Equation | Exact description of (&#124;x&#124;, &#124;y&#124;) | First pairs |
|---|---|---|
| x²−2y² = 1 | Coefficients of (3+2√2)ᵏ for a unique k ≥ 0 | (1,0), (3,2), (17,12), (99,70) |
| x²−2y² = −1 | Coefficients of (1+√2)²ᵏ⁺¹ for a unique k ≥ 0 | (1,1), (7,5), (41,29), (239,169) |

The two rows follow from (1+√2)² = 3+2√2 and the norm −1 of 1+√2. Either coordinate can take either sign in the original integer equation. For example, (−41,29) has norm −1. Its absolute pair descends through (17,12), (7,5), (3,2), (1,1) and (1,0). Five steps recover the exponent 5, hence k=2 in the second row.

| Declarations | What they prove |
|---|---|
| `power_norm`, `power_positive` | The norm of a power is the power of the norm. Under the stated growth hypotheses Xₙ ≥ 1 and Yₙ ≥ 0. |
| `power_height_strict`, `power_height_bound`, `power_injective` | The second coordinate strictly increases, dominates n, and distinguishes powers. |
| `pell_unbounded`, `pell_two_unbounded` | From a supplied positive unit, produce a norm-one solution above every requested height. The d=2 result supplies its own unit. |
| `silver_descent`, `silver_classification` | The inverse step decreases height. Nonnegative solutions of either sign correspond to unique powers of 1+√2. |
| `silver_even_power`, `silver_odd_norm` | Even powers are powers of 3+2√2. Odd powers have norm −1. |
| `pell_two_classification`, `pell_two_signed`, `pell_two_negative` | Classify the norm-one solutions in the first quadrant and characterize all signed integer solutions of both equations by their absolute coordinates. |

## One above a square

For any integer t ≥ 1, put d = t²+1. Every integer solution of **x²−dy² = ±1** has a unique exponent n ≥ 0 such that

**|x| + |y|√d = (t + √d)ⁿ.**

The norm is +1 for even n and −1 for odd n. Squaring the generator gives (2t²+1) + 2t√d, so this single formula also gives all norm-one solutions directly. At t=1 it gives the preceding classification for d=2.

To recover n, start with the absolute coordinates. While y is positive, set v = x−ty and replace (x,y) by **(y−tv, v)**. This reverses multiplication by t+√d and flips the norm sign. The proof shows that 0 ≤ 2tv ≤ y. In particular the new height v is strictly smaller than y, and the new first coordinate is nonnegative. At height zero the unit condition forces x=1.

The bound follows from **v² + y(2tv−y) = x²−dy²**. The unit condition first gives x² ≥ t²y² because y² ≥ 1, hence v ≥ 0. If 2tv exceeded y then v and 2tv−y would both be positive integers. The left side of the identity would be at least 2. This rules out both unit norms.

For d=10 the signed solution (−117,37) has norm −1. Its absolute pair descends through (19,6), (3,1) and (1,0). The three steps give exponent 3. Conversely, the second coordinates of successive powers satisfy Y₀=0, Y₁=1 and Yₙ₊₂=2tYₙ₊₁+Yₙ. In particular Yₙ₊₁ ≥ (2t)ⁿ.

| Declarations | What they prove |
|---|---|
| `near_norm`, `near_even_power` | Compute the norm of every power and the generator of the even powers. |
| `near_descent`, `near_previous` | Bound both predecessor coordinates, flip the norm and undo a forward step. |
| `near_classification`, `near_parity`, `near_positive` | Classify all signed solutions, fix exponent parity for each sign and describe the norm-one generator. |
| `near_recurrence`, `near_growth` | Prove the coordinate recurrence and the exponential lower bound on height. |
| `near_steps_power`, `near_index_exact`, `near_index_spec` | Compute the exponent and prove that rebuilding its power recovers the absolute input exactly when the input has unit norm. |
| `near_ten_example` | Check the recovered index and both coordinates for (−117,37). |

## One below a square

Take an integer t ≥ 2 and put d = t²−1. Every integer solution of **x²−dy² = 1** has a unique exponent n ≥ 0 such that

**|x| + |y|√d = (t + √d)ⁿ.**

The equation **x²−dy² = −1 has no integer solutions** for any such t. The same descent proves both results. Start with the absolute coordinates of a putative solution of either equation. For y > 0, set v = ty−x and replace (x,y) by (y−tv,v). This is multiplication by t−√d, which has norm +1. The proof gives 0 ≤ v < y and (2t−1)v ≤ y, so the new coordinates are nonnegative and the height falls. At y=0 the unit equation forces x=1. Every step preserves norm, so the starting norm was +1. Reversing the steps constructs the exponent, and strict growth in the second coordinate makes it unique.

At d=15 we have t=4. The absolute coordinates of (−244,63) descend through (31,8), (4,1) and (1,0). The three steps give (4+√15)³ = 244+63√15. Indeed, 244²−15·63² = 1.

### Moving a solution between the two families

For t ≥ 1, set u=2t²+1. Squaring t+√(t²+1) gives u+2t√(t²+1). Since u²−1=(2t)²(t²+1), the coefficients of (t+√(t²+1))²ᵏ are (X,2tY) when the coefficients of (u+√(u²−1))ᵏ are (X,Y). The above-square classification says every norm-one solution has even exponent after taking absolute coordinates. It follows that **2t divides y for every signed norm-one solution at d=t²+1**. Keeping x and dividing y by 2t gives a solution at d=u²−1. Multiplication by 2t recovers the original signed coordinates.

For t=2 this pairs d=5 with d=80. The solution (161,−72) corresponds to (161,−18). Both norms are 1 since 5·72² = 80·18² = 25920 and 161² = 25921.

| Lean, Rocq and Isabelle declarations | What they prove |
|---|---|
| `below_norm`, `below_descent` | Every generated power has norm +1. The inverse step preserves norm and reduces a positive height. |
| `below_classification`, `below_negative_impossible` | The powers classify every signed norm-one solution up to coordinate signs. Norm −1 has no solutions. |
| `below_recurrence`, `below_fifteen_example` | Both coordinates satisfy Zₙ₊₂=2tZₙ₊₁−Zₙ. At t=4 the third power is (244,63). |
| `power_scale`, `below_lift` | Rescale the second coordinate when the radicand absorbs a square, then identify even powers with powers in the second family. |
| `near_height_multiple`, `near_below_correspondence` | Show that 2t divides the signed second coordinate and prove the exact correspondence with a unique integer quotient. |

## What HOL Light checks

For d=t²+1, HOL Light proves the classification by running the inverse step for at most |y| iterations. On a unit-norm input it proves that raising the generator to the returned exponent rebuilds the absolute coordinates. A second induction starts from an arbitrary generated power and proves that the algorithm returns its original exponent. Together these two directions certify existence and uniqueness.

| HOL Light declarations | Result |
|---|---|
| `PELL_INVERSES`, `PELL_NORM_STEP`, `PELL_NORM_POWER` | The forward and backward transformations cancel, and each step reverses the norm sign. |
| `PELL_DESCENT`, `PELL_RECONSTRUCT`, `PELL_INDEX_SPEC` | Prove the predecessor bounds and certify membership by reconstruction. |
| `PELL_HEIGHT`, `PELL_STEPS_POWER`, `PELL_INDEX_EXACT` | Bound the exponent by height and recover it from every generated pair. |
| `PELL_CLASSIFICATION`, `PELL_NORM_PARITY` | Prove unique representation and identify the sign of the norm by exponent parity. |
| `PELL_COORD_RECURRENCE`, `PELL_GEOMETRIC_HEIGHT`, `PELL_INDEX_TEN` | Derive the second-order recurrence and exponential bound, and check the example at d=10. |

For d=t²−1, HOL Light uses induction on an upper bound for the height. It descends from every nonnegative pair of unit norm and proves exponent uniqueness by cancelling forward steps. It also checks the signed correspondence directly.

| HOL Light declarations | Result |
|---|---|
| `BELOW_INVERSES`, `BELOW_NORM_STEP`, `BELOW_NORM_POWER` | The steps are inverses and preserve norm. Every generated power has norm +1. |
| `BELOW_DESCENT`, `BELOW_EXHAUSTION`, `BELOW_NEGATIVE_IMPOSSIBLE` | Descend through nonnegative coordinates, exhaust unit-norm pairs in that quadrant and rule out norm −1 for all integer coordinates. |
| `BELOW_HEIGHT`, `BELOW_POWER_INJECTIVE`, `BELOW_CLASSIFICATION` | Bound the exponent by height and give each absolute solution a unique exponent. |
| `BELOW_COORD_RECURRENCE`, `BELOW_FIFTEEN` | Prove the recurrence and check the third power at d=15. |
| `BELOW_LIFT_STEP`, `BELOW_LIFT` | Identify two steps at d=t²+1 with one scaled step at d=(2t²+1)²−1 and extend to all powers. |
| `BELOW_HEIGHT_MULTIPLE`, `BELOW_CORRESPONDENCE` | Prove divisibility and the equivalence of both norm-one equations with a unique signed quotient. |

[Lean source](../library/pell/Lean/Example.lean) · [Rocq source](../library/pell/Rocq/Example.v) · [Isabelle source](../library/pell/Isabelle/Example.thy) · [HOL Light source](../library/pell/HOLLight/Example.ml) · [Verification record](../library/evidence/2026-12-03/pell/summary.json)

```sh
python3 verify.py --example pell --systems lean4 coq isabelle hol_light --output verification-output/pell
```

## Pell powers in Chebyshev coordinates

Write $(a+b\sqrt d)^n=X_n+Y_n\sqrt d$ for the pair given by quadratic multiplication. If $a^2-db^2=1$, then for every natural exponent, including zero,
\[
   X_n=T_n(a),\qquad Y_n=b\,U_{n-1}(a).
\]
Here $T_0(t)=1$, $T_1(t)=t$, $U_{-1}(t)=0$ and $U_0(t)=1$. Both coordinate sequences satisfy $v_{n+2}=2tv_{n+1}-v_n$. The identity holds for signed integer $a,b,d$. Taking $a=t$, $b=1$, $d=t^2-1$ gives $T_n(t)^2-(t^2-1)U_{n-1}(t)^2=1$. For $t\ge2$, the earlier descent theorem now identifies every signed norm-one solution by a unique exponent after taking absolute values of both coordinates.

**Changing the base changes the index.** Taking the $n$th power of the $m$th power gives
\[
 T_{mn}(t)=T_n(T_m(t)),\qquad
 U_{mn-1}(t)=U_{m-1}(t)\,U_{n-1}(T_m(t)).
\]
For example, $T_2(2)=7$, so $T_9(7)=T_{18}(2)=9{,}863{,}382{,}151$. The coefficient of $\sqrt3$ in $(2+\sqrt3)^{18}$ is $5{,}694{,}626{,}340$. The library checks that 18 is the unique exponent producing this pair at base $2+\sqrt3$.

The same coordinates give the triple-index factorization used in James Kerr’s smooth-neighbor work. For $v=T_n(t)$,
\[
  T_{3n}(t)^2-1=(v^2-1)(4v^2-1)^2.
\]
If $T_{3n}(t)=2x+1$, the left side equals $4x(x+1)$, so the factorization constrains the possible odd primes in a pair of consecutive integers. [Kerr’s Pell-power research and checkers](https://doi.org/10.5281/zenodo.24786714)

### A consecutive pair with exact Pell index nine

For $d=33$, $23^2-33\cdot4^2=1$. The library proves that every solution with $x\ge0$ and $y>0$ has $y\ge4$. Thus $23+4\sqrt{33}$ is the fundamental positive norm-one unit. Its ninth power has coordinates $(459{,}136{,}680{,}917{,}399,\ 79{,}925{,}437{,}177{,}380)$, and 9 is the unique exponent giving these coordinates.

The first coordinate is $2x+1$ for $x=229{,}568{,}340{,}458{,}699$. The two consecutive integers $x$ and $x+1$ are both 181-smooth. In fact,
\[
  x(x+1)=2^2\,3^7\,5^2\,11\,37^4\,47^2\,71^2\,179^2\,181^2.
\]
The prime bound theorem certifies that 181 is prime, it divides the product, and every prime divisor of the product is at most 181. This witness gives an upper bound of 181 for the least achievable largest prime factor at exact index nine. The matching lower bound in Kerr’s research uses a separate exhaustion of smaller prime supports. [Research source](https://doi.org/10.5281/zenodo.24786714)

| Shared declarations | What they establish |
|---|---|
| `below_chebyshev`, `pell_chebyshev_coordinates`, `chebyshev_pell_identity` | Both integer coordinate evaluations and their norm identity |
| `chebyshev_pell_classification`, `near_even_chebyshev` | Unique exponents below a square and the Chebyshev coordinates of even powers above a square |
| `pell_power_add`, `pell_power_multiply_index`, `chebyshev_composition` | Addition and multiplication of exponents, and composition for both Chebyshev families |
| `chebyshev_triple_factor`, `chebyshev_index_eighteen` | The triple-index factorization and the exact exponent in the base-7 example |
| `pell_33_fundamental`, `smooth_index_nine_witness` | The fundamental unit at 33 and the exact exponent for the consecutive-pair witness |
| `smooth_index_nine_factorization`, `smooth_index_nine_prime_bound` | The integer product and its largest prime divisor |

Lean also proves `chebyshev_polynomial_eval`, which identifies both recurrence evaluations with Mathlib’s `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` evaluated at an integer. [Side-by-side proof sources](../library/THEOREMS.md#pell) · [Pell build records](../library/evidence/2026-12-03/pell/summary.json)

## Classifying consecutive products

Fix a positive integer $c$. Which nonnegative integers $u,v$ satisfy $u(u+1)=c(c+1)v^2$? For $c=1$, $u$ ranges over the indices of the square triangular numbers, since $u(u+1)/2=v^2$. For $c=11$ the equation includes the 181-smooth pair at index nine above.

Start at $(u_0,v_0)=(0,0)$ and advance both coordinates using the old values.
\[
\begin{aligned}
u_{n+1} &= (2c+1)u_n + 2c(c+1)v_n + c,\\
v_{n+1} &= 2u_n+1 +(2c+1)v_n.
\end{aligned}
\]
Every iterate solves the equation, and **every nonnegative solution occurs at exactly one index**. To see why, let $x=2u+1$ and $t=2c+1$. The product equation becomes $x^2-(t^2-1)v^2=1$. The Pell classification gives a unique exponent. The coordinate theorem identifies the power at that exponent as $(2u_n+1,v_n)$. The bound $cn\le u_n$ gives a finite search limit. For $u\le B$, only indices $0\le n\le\lfloor B/c\rfloor$ need checking.

| Index $n$ | $c=1$ gives $(u_n,v_n)$ | $c=2$ gives $(u_n,v_n)$ |
|---:|---:|---:|
| 0 | (0, 0) | (0, 0) |
| 1 | (1, 1) | (2, 1) |
| 2 | (8, 6) | (24, 10) |
| 3 | (49, 35) | (242, 99) |
| 4 | (288, 204) | (2400, 980) |

Multiplying the index gives an explicit square factor. Take $a=u_m$ and run the same recurrence with parameter $a$ for $n$ steps, obtaining $(w,z)$. Then $w=u_{mn}$, $v_{mn}=v_m z$, and $w(w+1)=a(a+1)z^2$. For instance, for $c=1$ and $m=n=2$, the new parameter is 8, the multiplier is $34^2$, and $288\cdot289=8\cdot9\cdot34^2$. For $c=11$ at index 9 the first coordinate is $229{,}568{,}340{,}458{,}699$ and the square multiplier of $11\cdot12$ is $19{,}981{,}359{,}294{,}345^2$.

| Declaration | What to use it for |
|---|---|
| `consecutive_product_coordinates` | Read off $2u_n+1=T_n(2c+1)$ and $v_n$ from the second Chebyshev recurrence. |
| `consecutive_product_norm`, `consecutive_product_classification` | Verify an iterate and characterize all nonnegative solutions with a unique index. |
| `consecutive_product_index_bound` | Bound the index using either $cn\le u_n$ or $n\le v_n$. |
| `consecutive_product_composition`, `consecutive_product_square_quotient` | Compose two indices and identify the exact square multiplier between products. |

[Compare the four proof files](../library/THEOREMS.md#pell) · [Pell verification ledger](../library/evidence/2026-12-03/pell/summary.json)

### A finite search for smooth neighbors in a Pell family

Fix $c\ge1$, a height $B\ge0$ and a finite set of allowed primes $S$. Search for all positive $u\le B$ with $u(u+1)=c(c+1)v^2$ and both $u$ and $u+1$ supported on $S$. The classification above supplies one index $n$ for each such solution with $v>0$.

Write $(u_n,v_n)$ for the consecutive-product recurrence. The two coordinates satisfy $cv_n\le u_n\le(c+1)v_n$. In fact, the recurrence gives $u_{n+1}-cv_{n+1}=u_n+cv_n$ and $(c+1)v_{n+1}-u_{n+1}=u_n+(c+1)v_n+1$. Those bounds imply

$$(4c+1)^n\ \le\ 4u_n+1\ \le\ (4c+3)^n.$$

For the lower estimate at one step, subtract $(4c+1)(4u_n+1)$ from $4u_{n+1}+1$. The difference is $8c((c+1)v_n-u_n)$. For the upper estimate, subtract $4u_{n+1}+1$ from $(4c+3)(4u_n+1)$. The difference is $8(c+1)(u_n-cv_n)+2$. Iteration gives the displayed inequalities. An inclusive index ceiling is therefore $\lfloor\log_{4c+1}(4B+1)\rfloor$. The calculator obtains this integer by repeated division, including at exact powers.

The norm identity gives an exact smoothness test: both neighbors are supported on $S$ precisely when $c$, $c+1$, and $v_n$ are supported on $S$. The square-quotient identity also shows that $u_m(u_m+1)$ divides $u_{mn}(u_{mn}+1)$. Once a forbidden prime appears at $m$, every multiple of $m$ can be skipped when testing smoothness. The proofs apply to any predicate $P$ satisfying $P(xy)\iff P(x)\land P(y)$. For smooth positive integers take $P(x)$ to mean that $x$ is nonzero and every prime divisor of $|x|$ belongs to $S$.

For the square-triangular family $c=1$ through $B=10^6$, the index ceiling is 9. With $S=\{2,3,5,7\}$ the complete list of pairs is $(1,2)$, $(8,9)$, and $(49,50)$. Index 4 gives $288\cdot289$ with $289=17^2$, so the support test can skip index 8. Each output row gives $n,u,u+1,v_n$.

```sh
python3 -m library.pell.smooth_neighbors 1 1000000 --primes 2 3 5 7
```

The five declarations are `consecutive_product_cone`, `consecutive_product_growth_step`, `consecutive_product_height_window`, `consecutive_product_support`, and `consecutive_product_support_multiple`. The tests compare the results with integer-square searches and independently generated smooth numbers. [Compare all four proofs](../library/THEOREMS.md#pell) · [Calculator](../library/pell/smooth_neighbors.py) · [Tests](../tests/test_smooth_neighbors.py)

### Recovering the index of a consecutive pair

Fix $c\ge1$. Given $H\ge0$, find the unique index $n$ with $u_n\le H<u_{n+1}$. If $H=u_n$, the pair $(H,H+1)$ belongs to this family and its square multiplier is $v_n^2$. Otherwise the two indices bound a gap in the sequence. Index zero corresponds to $(u_0,v_0)=(0,0)$.

To add indices, take $(u,v)$ at index $m$ and $(a,b)$ at index $n$. The pair at $m+n$ is
$$\big(u+a+2ua+2c(c+1)vb,\ (2u+1)b+(2a+1)v\big).$$
At a doubled index this simplifies to $(4u(u+1),\,2(2u+1)v)$. These identities let the calculator evaluate an index one binary digit at a time. For inverse lookup it first stores the pairs at indices $1,2,4,\ldots$ until the first coordinate exceeds $H$. It then tries the stored steps largest first. Strict increase of $u_n$ means that a step can be taken exactly when its candidate first coordinate is at most $H$. After the final step, $u_n\le H<u_{n+1}$ certifies that all indices up to $n$, and only those indices, lie within the height. Finding a floor index $n$ takes $O(\log(n+2))$ pair additions and doublings, with integer sizes growing with $H$.

Odd indices also give separate square factors for each neighbor. If $(u,v)$ is at index $m$ and $w=u_{2m+1}$, then
$$w=c\big(2u+1+2(c+1)v\big)^2,\qquad
w+1=(c+1)\big(2u+1+2cv\big)^2.$$
For $c=11$, index 4 has $(u,v)=(1117248,97244)$. Thus the two neighbors at index 9 are $11\cdot4568353^2$ and $12\cdot4373865^2$. The following commands recover the index, locate a value in the preceding gap, and reconstruct the neighbors and their multiplier coordinate.

```sh
python3 -m library.pell.neighbor_index 11 229568340458699
python3 -m library.pell.neighbor_index 11 229568340458698
python3 -m library.pell.neighbor_index 11 9 --at-index
```

The outputs are index 9, a gap between indices 8 and 9, and the row $(229568340458699,229568340458700,19981359294345)$. The five formal statements are `consecutive_product_add`, `consecutive_product_double`, `consecutive_product_odd_squares`, `consecutive_product_order`, and `consecutive_product_index_bracket`. [Compare the four proof files](../library/THEOREMS.md#pell) · [Calculator](../library/pell/neighbor_index.py) · [Independent checks](../tests/test_neighbor_index.py)

### Exact powers of two in a Pell neighbor pair

For a positive integer $x$, let $\nu_2(x)$ be the exponent of 2 in its factorization. In the family $u_n(u_n+1)=c(c+1)v_n^2$, take $c\ge1$ and $n>0$. Write $e=\nu_2(n)$. The three valuations are determined by the parameter and index alone.

| Index | $\nu_2(u_n)$ | $\nu_2(u_n+1)$ | $\nu_2(v_n)$ |
|---|---:|---:|---:|
| Odd | $\nu_2(c)$ | $\nu_2(c+1)$ | 0 |
| Even | $\nu_2(c)+\nu_2(c+1)+2e$ | 0 | $e$ |

At an odd index the two neighbors are $c$ and $c+1$ times odd squares, by the odd-index formulas above. The multiplier is odd there. Doubling the index sends $v$ to $2(2u+1)v$, adding exactly one factor of 2. In particular, writing $n=2^e(2t+1)$ gives $v_n=2^e(2z+1)$ for some integer $z$. At an even index $2h$, the lower neighbor is $4c(c+1)v_h^2$ and the upper neighbor is $(2u_h+1)^2$. These identities give each entry of the table.

**First return modulo $2^k$.** For every integer parameter $c$ and all $k,n\ge0$, the recurrence returns to its initial state $(0,0)$ modulo $2^k$ exactly when $2^k\mid n$. Consequently the least positive return index is $2^k$. At $k=0$ this is modulus 1 with first return 1. The return theorem includes the initial state at $n=0$.

For $c=11$ at index 8192, the lower neighbor has exactly 28 factors of 2, the upper neighbor is odd, and the multiplier has exactly 13 factors of 2. The command reports the three exponents in that order.

```sh
python3 -m library.pell.neighbor_index 11 8192 --twos
```

The cross-prover statements `consecutive_multiplier_twos`, `consecutive_even_dyadic_factors`, and `consecutive_odd_dyadic_factors` certify the odd factors behind the table. The statement `consecutive_dyadic_return_iff` gives the unrestricted return criterion. [Compare the proofs](../library/THEOREMS.md#pell) · [Calculator](../library/pell/neighbor_index.py) · [Tests against integer and modular recurrence iteration](../tests/test_neighbor_index.py)

## Recovering a Pell index from a multiplier modulo a power of two

Let $(u_n,v_n)$ be the consecutive-product sequence above, starting at $(0,0)$ and $(c,1)$. The multiplier $v_n$ alone determines the index modulo every power of two, for every integer $c$. For all $m,h,k\ge0$,

$$v_{m+h}\equiv v_m\pmod{2^k}\quad\Longleftrightarrow\quad 2^k\mid h.$$

To see how to invert it, write a positive shift as $h=2^e(2t+1)$. The addition formula and the coordinate divisibility at $h$ give $v_{m+h}-v_m=2^e(2z+1)$ for some integer $z$. Thus adding $2^e$ to the candidate index flips bit $e$ of its multiplier and preserves every lower bit. Starting at zero and correcting one bit at a time gives a phase $n$ with $0\le n<2^k$ for every target $y$. Two distinct indices in that interval have a positive difference smaller than $2^k$, so the displayed equivalence gives uniqueness. At $k=0$ the unique phase is zero.

There is also a direct membership test. For $k\ge1$, a residue pair $(x,y)$ occurs exactly when

$$x(x+1)\equiv c(c+1)y^2\pmod{2^k},\qquad x\equiv cy\pmod2.$$

The recurrence preserves the parity equation. If $a$ is the lower coordinate at the phase decoded from $y$, the norm congruence makes $(x-a)(x+a+1)$ divisible by $2^k$. With the prescribed parity the second factor is odd, so $x\equiv a\pmod{2^k}$. The reflected root $-1-a$ has the opposite parity. This gives exactly one orbit point per multiplier and exactly $2^k$ points per cycle.

For example, take $c=11$, $k=5$ and $y=2$. The norm congruence has the two roots 15 and 16 modulo 32. The even root 16 occurs at phase 14. The calculator prints the phase and the lower-coordinate residue in that order. It uses $k$ bit decisions and reduces the coordinates modulo $2^k$ after every composition.

```sh
python3 -m library.pell.dyadic_orbit 11 5 2
# 14    16
python3 -m library.pell.dyadic_orbit 11 5 2 --lower 15
# no
```

The six declarations run from `consecutive_multiplier_shift` through `consecutive_dyadic_orbit` in the [four-prover Pell index](../library/THEOREMS.md#pell).

## Recovering the lower coordinate by precision doubling

When the multiplier $y$ is known and only the lower coordinate is wanted, set $A=c(c+1)y^2$. The previous orbit theorem reduces the task to solving $x(x+1)=A$ modulo $2^k$ with $x\equiv cy\pmod 2$.

Start with the even root $x=0$ modulo 2 and the inverse derivative $b=1$ modulo 2. These initial values work for every even $A$, including zero. Each round uses the updated value $u$ in the second line:

$$u=x-b\bigl(x(x+1)-A\bigr),\qquad b'=b\bigl(2-b(2u+1)\bigr).$$

If $M$ divides both the residual $f=x(x+1)-A$ and the inverse error $i=1-b(2x+1)$, the new residual is $f(i+b^2 f)$ and the new inverse error is $(i+2b^2 f)^2$. Both are divisible by $M^2$. The update also preserves $x$ modulo $M$. Thus $r$ rounds determine the even root to $2^r$ bits. The calculator keeps only the bits required at each round. The same divisibility argument applies to these integer representatives. For odd $cy$, the desired root is the reflection $-1-x$. Modulo 1 the sole residue is zero.

For $c=11$ and $y=3$, the even root progresses through $0,0,4,20,19220$ at precisions of $1,2,4,8,16$ bits. Since $cy=33$ is odd, reflecting the last root gives $46315$ modulo $65536$.

```sh
python3 -m library.pell.dyadic_orbit 11 16 3 --root-only
# 46315
```

The four declarations are `quadratic_lift_double`, `quadratic_lift_precision`, `quadratic_lift_branch` and `consecutive_dyadic_root_recovery`. The first holds at any integer modulus $M$. The second and third apply to any even target $A$. The fourth specializes recovery to the consecutive-product Pell sequence. [Four-prover comparison](../library/THEOREMS.md#pell) · [Calculator](../library/pell/dyadic_orbit.py)

## Which multipliers give an observed lower coordinate?

Fix a parameter $c$ and a lower coordinate $x$ modulo $N=2^k$. The inverse calculator returns all matching multipliers $y$ as at most two disjoint residue classes. Each such multiplier has one phase modulo $N$, so the same count tells how many indices in one cycle give $x$. An unobserved lower coordinate has count zero.

For example, with $c=11$, $k=8$, and $x=16$, the norm condition is $132y^2\equiv272\pmod{256}$. Divide by four and invert 33 modulo 64 to get $y^2\equiv4\pmod{64}$. Writing $y=2z$ reduces this to $z^2\equiv1\pmod{16}$, so $z\equiv\pm1\pmod8$. Both resulting classes meet the orbit parity condition. There are 16 representatives of each class modulo 256.

```sh
python3 -m library.pell.dyadic_orbit 11 8 16 --fiber
# 32 multipliers modulo 256
# Residues modulo 16: 2, 14
```

For general inputs let $g=\gcd(c(c+1),N)$ and $M=N/g$. The norm condition requires $g\mid x(x+1)$. When $M>1$, the coefficient $d=c(c+1)/g$ is odd. Inverting $d$ modulo $M$ gives the ordinary square target $T\equiv d^{-1}\bigl(x(x+1)/g\bigr)\pmod M$. The final parity condition for $k>0$ is $x\equiv cy\pmod2$. If $M=1$ the norm imposes no further restriction. At $k=0$ the only multiplier residue is zero.

- For $T=0$ modulo $2^h$, the solutions are the multiples of $2^{\lceil h/2\rceil}$.
- For a nonzero reduced target with an odd exponent of two, there are no roots. For exponent $2e$, write $y=2^e z$ and solve the odd target $Q=T/4^e$ modulo $2^j$, where $j=h-2e$.
- At $j=1$ every odd target occurs. At $j=2$ it must be 1 modulo 4. All odd $z$ work in either admissible case.
- For $j\ge3$, an odd target occurs exactly when $Q\equiv1\pmod8$. The preceding precision-doubling algorithm solves $u(u+1)\equiv(Q-1)/4\pmod{2^{j-2}}$. Set $R=2u+1$. All roots are $z\equiv R$ or $-R\pmod{2^{j-1}}$. These classes are distinct because $R$ is odd.

After scaling back and applying parity, each surviving class modulo stride $s$ contributes $N/s$ multipliers. The seven four-prover declarations from `consecutive_lower_fiber` through `weighted_square_reduction` cover projection onto the lower coordinate, removal of square factors, the zero target, odd-target existence, and construction of the two classes. [Theorem matrix](../library/THEOREMS.md#pell) · [Calculator](../library/pell/dyadic_orbit.py) · [Tests against complete cycles](../tests/test_dyadic_orbit.py)

## Finding the indices and the next visit to a lower coordinate

Suppose the inverse calculation above gives multipliers $y\equiv\pm r\pmod S$, where the stride $S$ is a power of two dividing the cycle length. Decode $r$ at modulus $S$ to get phase $a$. The indices giving the observed coordinate are exactly $n\equiv\pm a\pmod S$. A single multiplier class likewise gives a single index class, and an empty fiber gives no visits. The algorithm calls the decoder once for every nonempty query, irrespective of the number of visits in a cycle.

The reason one decoding handles both signs is the pair of equivalences
$$S\mid v_n-v_m\ \Longleftrightarrow\ S\mid n-m,\qquad
  S\mid v_n+v_m\ \Longleftrightarrow\ S\mid n+m.$$
For the second equivalence, the subtraction formula reconstructs the point at $n$ from the points at $m$ and $m+n$. When $m+n$ is a multiple of $S$, the latter point has both coordinates zero modulo $S$, giving $u_n\equiv u_m$ and $v_n\equiv-v_m$. Conversely, choose an index $p$ complementary to $m$ modulo $S$. Then $v_p\equiv-v_m$, and the difference equivalence identifies any matching $n$ with $p$ modulo $S$.

The formal decoder begins at phase zero modulo 1. At each bit it keeps the current phase if its multiplier agrees at the new precision and otherwise adds the old modulus. The theorem `consecutive_phase_decode` proves that this recursion returns an in-range solution at every precision. The signed equivalences establish uniqueness and turn the solution into a description of every matching index. The Python decoder evaluates its candidate points by binary composition.

For example, with $c=2$ the lower coordinate 18 modulo 256 admits multiplier classes 21 and 43 modulo 64. Decoding 21 gives index 11. Its reflection gives 53. Each index class appears four times in the cycle. Starting at 255, the earliest visit is 267.

```sh
python3 -m library.pell.dyadic_orbit 2 8 18 --indices
# 8 indices modulo 256
# Residues modulo 64: 11, 53
python3 -m library.pell.dyadic_orbit 2 8 18 --next-from 255
# 267
```

For two index classes $a,b$ and starting index $t$, the first visit is
$$t+\min\bigl((a-t)\bmod S,\,(b-t)\bmod S\bigr).$$
The remainders are nonnegative. A start already in either class returns itself. The theorem `residue_pair_first_hit` proves that the formula reaches one class and is less than or equal to every later candidate. The one-class case takes $a=b$. [Seven formal results](../library/THEOREMS.md#pell) · [Index calculator](../library/pell/dyadic_orbit.py) · [Recurrence comparisons](../tests/test_dyadic_orbit.py)

## Recovering the phase from two consecutive lower coordinates

Suppose an instrument records only the lower coordinate $u_n$ of the consecutive-product Pell orbit, and you know the signed parameter $c$. Two successive readings $u_n$ and $u_{n+1}$ determine one index class. The size of that class depends only on $c$ and the precision of the instrument.

Write $N=2^k$ with $k\ge0$ and $D=c(c+1)$. The four-prover theorem `consecutive_lower_window_period` gives the following test at **every** starting index $m$. The two readings at $m+h$ agree with the readings at $m$ modulo $N$ exactly when

$$N\mid c \quad\text{or}\quad (2\mid h\ \text{and}\ N\mid 2Dh).$$

If $N\mid c$, every lower reading is zero and the least positive period is $P=1$. Otherwise write $h=2s$. The condition becomes $N\mid4Ds$, so the permissible shifts are exactly the multiples of

$$P=2\frac{N}{\gcd(N,4D)}.$$

Within one full Pell orbit of length $N$, each observed pair occurs at $N/P$ indices. Further consecutive readings cannot distinguish these indices. Indeed, the lower-coordinate recurrence $u_{n+2}=2(2c+1)u_{n+1}+2c-u_n$ determines every subsequent reading from the first two.

For $c=11$ modulo 256, the single reading 16 occurs at 32 indices. Following it with 235 leaves exactly eight, starting at 2 and repeating every 32 steps. The first such index at or after 100 is 130.

```sh
python3 -m library.pell.dyadic_orbit 11 8 16 --following 235
python3 -m library.pell.dyadic_orbit 11 8 16 --following 235 --next-from 100
```

The calculator finds the phase without walking the orbit. For $P>2$, the one-step recurrence gives $2Dv_n\equiv u_{n+1}-(2c+1)u_n-c\pmod N$. Dividing through by $\gcd(2D,N)$ either rules out the observations or determines $v_n$ modulo $P$. The multiplier decoder gives its phase at that precision. Checking the lower coordinate at full precision rejects incompatible observations. For $P=1$ or $2$ the calculator checks the initial windows directly. [Four proof sources](../library/THEOREMS.md#pell) · [Calculator](../library/pell/dyadic_orbit.py)

### Least period and the next bit of precision

Let $P_k$ denote the gcd formula above. Three properties are separately available for reuse in all four systems.

| Theorem | What the proof gives |
| --- | --- |
| `consecutive_lower_window_exact_period` | At every starting index $m$, the window repeats after $h$ steps exactly when $P_k$ divides $h$. |
| `consecutive_lower_window_least_return` | $P_k$ is positive, the window returns at $P_k$, and every positive return is at least $P_k$. |
| `consecutive_lower_period_lift` | $P_{k+1}$ is either $P_k$ or $2P_k$, for every signed $c$ and every $k$ including zero. |

The lift theorem follows from two facts about observed returns. A return modulo $2^{k+1}$ remains a return modulo $2^k$. Conversely, if $h$ returns modulo $2^k$, then $2h$ returns modulo $2^{k+1}$. Thus $P_k$ divides $P_{k+1}$, and the first positive return at the higher precision is at most $2P_k$. This leaves exactly two possible values. The underlying implications are available as `consecutive_lower_window_lift`.

For $c=16$, direct period queries give $1,2,2,4$ at moduli $16,32,64,128$. The equal periods at 32 and 64 show why the theorem allows a plateau. Query a period using just the signed parameter and the exponent of the modulus.

```sh
python3 -m library.pell.dyadic_orbit 16 6 --period
# 2
python3 -m library.pell.dyadic_orbit 16 7 --period
# 4
```

### Which precisions give a prescribed period?

Fix $c$ and let $P_k$ be the period of the lower-coordinate sequence modulo $2^k$. When $c$ is different from $0$ and $-1$, the possible values of $P_k$ are **exactly the powers of two**. Each target of 4 or greater that occurs has a unique precision. To find it, let $a=v_2(c)$ and $e=v_2(4c(c+1))$, where $v_2$ counts the factors of two in the absolute value of a nonzero integer.

| Target period | All matching exponents $k \ge 0$ |
| --- | --- |
| $1$ | $0\le k\le a$ |
| $2$ | $a<k\le e$ |
| $2^r$ with $r\ge2$ | $k=e+r-1$ |
| Any other positive integer | None |

For $c=0$ the period equals 1 at every precision. For $c=-1$ the period equals 1 at $k=0$ and 2 at every $k\ge1$.

The proof tests shifts of length $2^{j+1}$. Such a shift returns precisely when $2^k$ divides $4c(c+1)2^j$, equivalently when $k\le e+j$. The least period is itself a power of two, so a period of $2^r$ with $r\ge2$ requires a return at $2^r$ and failure at $2^{r-1}$. These two inequalities force $k=e+r-1$, and that precision satisfies both tests. The theorem `consecutive_lower_period_spectrum` eliminates the factorization hypotheses: callers supply only $c\ne0$ and $c\ne-1$. [Four proof sources](../library/THEOREMS.md#pell)

For $c=16$, the target period 2 occurs modulo 32 and 64, while the target period 4 occurs only modulo 128. The calculator returns the exponents directly. Its Python function `period_precisions(c, target)` returns inclusive endpoints, a missing upper endpoint for an unbounded interval, or `None` for an unattainable target.

```sh
python3 -m library.pell.dyadic_orbit 16 2 --precisions
# 5 <= k <= 6
python3 -m library.pell.dyadic_orbit 16 4 --precisions
# k = 7
python3 -m library.pell.dyadic_orbit -1 2 --precisions
# k >= 1
```

### Which parameters give a prescribed period?

Fix the modulus $N=2^k$ and allow the signed Pell parameter $c$ to vary. The table counts each residue $0\le c<N$ once. For $k\ge3$, it gives the entire distribution of least periods.

| Target period $p$ | Parameter classes | Number modulo $N$ |
| --- | --- | ---: |
| $1$ | $c=0$ | $1$ |
| $2$ | $c\equiv 0$ or $-1\pmod{N/4}$, excluding $c=0$ | $7$ |
| $p=2^r$, $4\le p\le N/4$ | $c\equiv H-1$ or $H\pmod{2H}$, where $H=N/(2p)$ | $2p$ |
| All other positive targets | Empty | $0$ |

For $N=1,2,4$, zero has period 1 and each other residue has period 2. For an arbitrary signed parameter, use its residue modulo $N$.

The proof uses the fact that a power of two divides $c(c+1)$ exactly when it divides $c$ or $c+1$. Testing two successive shifts that are powers of two distinguishes an exact period from its divisors. For a target of at least four, the test selects one adjacent pair in every block of length $2H$. The canonical parameters in block $i$ are $2Hi+H-1$ and $2Hi+H$, with $0\le i<p$. Integer division of either value by $2H$ recovers $i$, so the $p$ blocks give exactly $2p$ distinct residues. The four-prover theorem `consecutive_lower_parameter_enumeration` gives this classification using the recovered index. [Proof sources](../library/THEOREMS.md#pell)

Modulo 256, period 16 occurs for exactly 32 parameter residues. The first pair is 7 and 8, the next is 23 and 24, and the last is 247 and 248. The calculator returns the two classes without listing all 32 values.

```sh
python3 -m library.pell.dyadic_orbit --parameters 8 16
# 32 parameters modulo 256
# Residues modulo 16: 7, 8
```

The Python function `period_parameters(k, target)` returns the modulus, stride and residues. Its `.count` property gives the size of the parameter set, including zero for an unattainable target.
