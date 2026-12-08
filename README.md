# Golden ratio, Fibonacci and Lucas: reproducible prover examples

James C. Kerr's cross-prover project, prepared with AI assistance. This repository formalizes classical identities; it makes no claim of first formalization or mathematical priority.

The library has **865 four-prover theorem entries** across nine collections. The original Fibonacci collection contributes 21 entries and the eight extensions contribute 844. Each row links the corresponding proofs in Lean, Rocq, Isabelle and HOL Light. [Four-prover theorem matrix](library/THEOREMS.md) · [Original collection](COVERAGE.md)

## Worked tutorials and example library

The [library index](library/README.md) lists nine proof collections. The [Fibonacci and Lucas proof guide](tutorials/07-fibonacci-library.md) maps 633 named statements to their sources, covering sums, Fibonacci and Lucas convolutions, forced recurrences, gcds, ranks of apparition, Lucas divisors and possible indices of Fibonacci and Lucas primes, prime divisors at powers of two, exact ranks of apparition at prime powers, Fibonacci periods modulo Fibonacci and Lucas numbers, recurrence determinants, minimum denominators and Stern–Brocot paths for Fibonacci fractions, sharp denominator bounds for rational approximations to square roots, golden-ratio arithmetic, binary Fibonacci evaluation, the Fibonacci square test and the possible periods of all starting pairs modulo a prime. The [decimal period formula](tutorials/07-fibonacci-library.md#exact-periods-for-prime-powers-and-decimal-digits) gives the least repeat time of any number of trailing Fibonacci digits. At every positive width the [Lucas period](tutorials/07-fibonacci-library.md#exact-decimal-periods-of-the-lucas-sequence) is one fifth as long. The [three cycles modulo five](tutorials/07-fibonacci-library.md#all-three-cycles-modulo-five) are checked in all four provers, including the exact period and cycle position of every starting pair. The [Pell guide](tutorials/04-pell-composition.md#one-above-a-square) classifies integer solutions for d=t²+1 and d=t²−1. It recovers exponents in the first family, rules out norm −1 in the second for t≥2, and shows how to pass between their norm-one solutions. The [Zeckendorf guide](tutorials/08-zeckendorf.md) shows how to encode and compare unique Fibonacci representations, count them by number of summands, total the summands below any cutoff, find when even-length or odd-length representations outnumber the other, and select numbers by rank among those with exactly k summands. The [worked tutorials](tutorials/README.md) introduce the earlier examples and show how to run a checker. Use `python3 verify.py --list` to see the available systems for each collection. [Verification ledger](library/RESULTS.md)

The four provers determine exactly which integers begin with any prescribed nonempty Zeckendorf prefix. For example, the representations starting with indices [11, 6] belong to the five integers from 97 to 101. [Prefix formula and calculator](tutorials/08-zeckendorf.md#which-integers-begin-with-a-given-prefix)

All 43 statements on golden-ratio arithmetic have proofs in all four systems. The Lucas membership test uses at most one integer square root and recovers the corresponding Fibonacci number. The calculator recovers the unique index by reversing the recurrence. [Criterion and worked example](tutorials/07-fibonacci-library.md#recognizing-a-lucas-number-and-recovering-its-fibonacci-companion)

All four provers classify the possible Fibonacci periods as 1, 3, and every even integer from 6 onward. Lucas also realizes period 4, at modulus 5. The proofs construct explicit moduli and give the Lucas period modulo $5a$ directly from the Fibonacci period modulo $a$. [Fibonacci classification](tutorials/07-fibonacci-library.md#which-fibonacci-periods-can-occur) · [Lucas classification](tutorials/07-fibonacci-library.md#which-lucas-periods-can-occur)

The library computes the exponent of any prime in a positive-index Fibonacci or Lucas number and the first Fibonacci zero modulo every prime power. [Odd-prime valuations](tutorials/07-fibonacci-library.md#exact-odd-prime-valuations-of-fibonacci-and-lucas-numbers) · [Powers of two and prime-power ranks](tutorials/07-fibonacci-library.md#powers-of-two-and-the-first-fibonacci-zero-modulo-a-prime-power)

All 225 shared statements in the [sequence collection](library/THEOREMS.md#sequence) have four linked proofs. Every fixed-stride Fibonacci sequence has a complete classification of the positions at which a prime first appears. From stride 4 upward, every positive position introduces a prime. At a fixed target index, taking the lcm of two sample positions gives the gcd of their primitive parts. A separate [comparison test](tutorials/07-fibonacci-library.md#deciding-equality-and-divisibility-without-evaluating-a-fibonacci-term) decides equality and divisibility using the target and strides alone. The [complete rule](tutorials/07-fibonacci-library.md#which-prime-factors-of-a-sample-position-matter) handles the exceptional cofactors with divisibility tests by 2 and 3. The [fixed-index counting formula](tutorials/07-fibonacci-library.md#how-many-distinct-primitive-parts-occur-at-one-index) counts the distinct parts over every sampling stride from the prime factors of the target. The [stride class calculator](tutorials/07-fibonacci-library.md#which-strides-give-the-same-primitive-part) counts and indexes the individual strides that give any one part. The [matching-stride formula](tutorials/07-fibonacci-library.md#how-often-do-independently-chosen-strides-agree) counts matching tuples of any positive length and gives exact probabilities for two strides. [All-stride calculator and proof](tutorials/07-fibonacci-library.md#comparing-all-strides-through-one-fibonacci-term). [Exception table and proof](tutorials/07-fibonacci-library.md#primitive-primes-in-every-fixed-stride-fibonacci-sequence). The indices alone determine divisibility and equality of finite lcms of Fibonacci numbers. [Worked example and calculator](tutorials/07-fibonacci-library.md#least-common-multiples-of-fibonacci-numbers). All four systems independently prove Carmichael’s theorem for every Fibonacci index above 12. Across all positive indices, precisely 1, 2, 6 and 12 lack a prime divisor appearing for the first time. For Lucas numbers the positive exceptional indices are 1, 3 and 6 when earlier terms include $L_0=2$, and 1 and 6 when the list starts at $L_1$. [Lucas proofs and calculator](tutorials/07-fibonacci-library.md#primitive-prime-divisors-of-lucas-numbers). All four provers bracket the Binet correction term between explicit fractions and check a lower bound for products of rational correction factors. [Exact bounds and calculator](tutorials/07-fibonacci-library.md#rational-bounds-for-the-binet-correction). All four provers also verify the totient bounds used above index 256. [Totient growth proof](tutorials/07-fibonacci-library.md#the-totient-bound-in-four-provers). All four provers check the Fibonacci finite base through 256 and the infinite families with at most two distinct index primes. [Unrestricted proof and exact exceptions](tutorials/07-fibonacci-library.md#carmichaels-primitive-divisor-theorem). One calculator checks a proposed primitive divisor. A second computes the product of all primitive prime powers without factoring the Fibonacci number. All four systems prove the divisor specification of this sieve and recover every Fibonacci number as a product of lcm factors indexed by its divisors. All four systems recover each factor by signed Möbius inversion and prove the corresponding additive identity for Euler’s totient. [Divisor factorization and calculator](tutorials/07-fibonacci-library.md#factoring-a-fibonacci-number-by-its-index-divisors). [Primitive-divisor proofs and examples](tutorials/07-fibonacci-library.md#primitive-prime-divisors) · [Two-prime proof and cofactor certificate](tutorials/07-fibonacci-library.md#primitive-divisors-at-indices-with-two-distinct-primes)

Given a target index and a proposed primitive part, the inverse calculator finds the least stride that realizes it, or proves that no stride does. At index 60 the least stride giving 930249 is 15. A [simultaneous divisor test](tutorials/07-fibonacci-library.md#which-strides-satisfy-several-divisibility-conditions) finds the least stride requiring some factors and excluding others. A [counting formula](tutorials/07-fibonacci-library.md#how-many-strides-satisfy-the-divisor-conditions) gives the number of solutions, including overlapping exclusions. [Inverse theorem and calculator](tutorials/07-fibonacci-library.md#which-strides-realize-a-proposed-primitive-part)

The determinant collection proves Vajda’s and Catalan’s identities for every homogeneous second-order recurrence with constant integer coefficients and arbitrary integer seeds. [Formula, worked example and source comparison](tutorials/07-fibonacci-library.md#vajdas-identity-for-any-integer-recurrence)

The modular-period collection links all 312 shared statements across all four provers. For every positive modulus and target period, a gcd formula counts returning pairs and a verified exclusion calculation counts those with exactly that period. [Proof and calculator](tutorials/07-fibonacci-library.md#how-many-pairs-have-a-specified-least-period)

At a fixed positive step, the inverse calculator finds every modulus giving a prescribed count and the least modulus attaining the maximum. [Inverse classification](tutorials/07-fibonacci-library.md#which-moduli-have-a-prescribed-number-of-returning-pairs)

A lift from modulus $d$ to $dt$ has an explicit count multiplier even when the moduli share prime factors. [Formula and prime-power example](tutorials/07-fibonacci-library.md#how-do-return-counts-change-with-the-modulus)

For each positive odd period, a single coprime starting pair realizes it at every eligible modulus. [Theorem and executable example](tutorials/07-fibonacci-library.md#one-starting-pair-for-all-eligible-moduli). The four systems give the exact Fibonacci period throughout a prime-power tower, including the levels at which the base period persists. [Lifting formula and calculator](tutorials/07-fibonacci-library.md#when-a-prime-starts-multiplying-the-period). At an odd prime other than five, a nonzero seed has the full Fibonacci period or an odd period exactly half as long. [Proof and seed counts](tutorials/07-fibonacci-library.md#when-a-nonzero-seed-can-have-a-shorter-period). At a modulus $d>2$ coprime to 5, any root of $s^2=s+1$ modulo $d$ with multiplicative order $q$ gives the Fibonacci period $\operatorname{lcm}(2,q)$. [Proof and examples](tutorials/07-fibonacci-library.md#a-single-root-and-the-discriminant-five). The four-prover results also include the exact period of the last four Fibonacci digits (15,000 steps) and the rule for observing a recurrence at a fixed stride. From the first positive Fibonacci zero, the library computes the exact period and counts zeros in any interval. [Compare proofs](library/THEOREMS.md#periods) · [Zero-count calculator](tutorials/07-fibonacci-library.md#counting-fibonacci-zeros-in-any-interval) · [Sampling example](tutorials/07-fibonacci-library.md#observing-an-orbit-every-few-steps)

At every positive modulus $d$, the Lucas period equals a target divisible by eight exactly when the Fibonacci period at $d/\gcd(d,5)$ equals that target. This recovers the twenty Lucas moduli of period 24 from ten Fibonacci moduli. [Inverse rule and examples](tutorials/07-fibonacci-library.md#which-fibonacci-moduli-give-a-target-lucas-period)

For an odd prime $p$ of Fibonacci period $q$, the residue of $F_q$ modulo $p^2$ decides whether that period persists modulo $p^2$. All four provers check the criterion, and a command-line calculator checks the candidate period and computes the residue. [Wall–Sun–Sun test and worked example](tutorials/07-fibonacci-library.md#the-wall-sun-sun-prime-square-test)

The period stays at 24 as the modulus doubles from 12 to 24 to 48. A single gcd determines where the period starts growing and gives every later period. All four provers certify the ten moduli of Fibonacci period 24 and the twenty moduli of Lucas period 24. [Proof and worked example](tutorials/07-fibonacci-library.md#when-a-prime-starts-multiplying-the-period) · [Period 24 in four proof assistants](tutorials/07-fibonacci-library.md#period-24-in-four-proof-assistants) · [The largest period-24 modulus for any starting pair](tutorials/07-fibonacci-library.md#period-24-from-any-starting-pair)

For any pair with coprime starting coordinates, one congruence modulo 5 determines whether all its even-step returns follow Fibonacci or Lucas. All four provers show that reducing the common coordinate factor and testing at most one midpoint recovers the exact period of any nonzero pair. When a coprime pair has half its reference period, exactly the odd sampling strides can distinguish the two by their return times. [Exact period from a midpoint test](tutorials/07-fibonacci-library.md#recovering-the-exact-period-with-one-midpoint-test) · [Even return times for every starting pair](tutorials/07-fibonacci-library.md#even-return-times-for-every-starting-pair)

Allowing the starting coordinates to vary realizes every positive exact period except 2, even when the coordinates must be coprime. For each odd period, the proofs construct a pair at the largest modulus where that period can occur for coprime coordinates. [All attainable periods](tutorials/07-fibonacci-library.md#which-periods-can-any-starting-pair-have)

The even-step counting formulas give the number of returning residue pairs for every positive modulus. Modulo 24, all 576 pairs return at step 24 and 504 have their first return there. [Counting returning pairs](tutorials/07-fibonacci-library.md#how-many-starting-pairs-return-at-an-even-step)

[Two consecutive lower Pell readings](tutorials/04-pell-composition.md#recovering-the-phase-from-two-consecutive-lower-coordinates) determine exactly one index class modulo the lower-coordinate period. All four provers now verify its gcd formula and prove that one more bit of precision preserves or doubles the period. The [inverse period classification](tutorials/04-pell-composition.md#which-precisions-give-a-prescribed-period) gives every modulus exponent producing a prescribed return time. At fixed precision, the [parameter classification](tutorials/04-pell-composition.md#which-parameters-give-a-prescribed-period) gives disjoint residue classes for every target. All 132 shared Pell statements have proofs in four systems. The [dyadic phase and orbit theorem](tutorials/04-pell-composition.md#recovering-a-pell-index-from-a-multiplier-modulo-a-power-of-two) recovers the index from the multiplier modulo any power of two and identifies the lower coordinate by parity. The [precision-doubling formula](tutorials/04-pell-composition.md#recovering-the-lower-coordinate-by-precision-doubling) recovers that coordinate in four rounds at 16 bits and twelve rounds at 4,096 bits. The [inverse multiplier calculation](tutorials/04-pell-composition.md#which-multipliers-give-an-observed-lower-coordinate) counts all phases giving a specified lower coordinate and returns the matching multipliers in at most two classes. The [index classes and first-visit formula](tutorials/04-pell-composition.md#finding-the-indices-and-the-next-visit-to-a-lower-coordinate) locate every visit and the first one at or after a chosen index. The [power-of-two return theorem](tutorials/04-pell-composition.md#exact-powers-of-two-in-a-pell-neighbor-pair) gives the exact first return modulo every power of two and the valuations of both neighbors and their multiplier. A [binary index calculator](tutorials/04-pell-composition.md#recovering-the-index-of-a-consecutive-pair) recovers the index of a proposed consecutive pair or locates it between consecutive indices. A [smooth-neighbor calculator](tutorials/04-pell-composition.md#a-finite-search-for-smooth-neighbors-in-a-pell-family) enumerates supported solutions in a fixed family through a specified height. For each positive integer $c$, the [consecutive-product classification](tutorials/04-pell-composition.md#classifying-consecutive-products) enumerates every nonnegative solution of $u(u+1)=c(c+1)v^2$ exactly once. The [Pell–Chebyshev proof guide](tutorials/04-pell-composition.md#pell-powers-in-chebyshev-coordinates) gives both coordinates of every norm-one power and certifies a consecutive pair of exact Pell index nine with largest prime factor 181.

All four systems generate the moduli giving a fixed nonzero starting pair any prescribed positive period. If the list is nonempty, its largest member is the gcd of the two coordinate changes at the target step. [Exact-modulus algorithm](tutorials/07-fibonacci-library.md#which-moduli-give-a-fixed-starting-pair-exact-period-n) · [Theorem source comparison](library/THEOREMS.md) The [modulus counter](tutorials/07-fibonacci-library.md#counting-exact-period-moduli) computes how many qualify from the divisor counts of return gcds.

## What is checked

All four systems prove both Binet formulas, Cassini, the Pell–Lucas identity and the diagonalization of every nonnegative power of the Fibonacci matrix. Its characteristic polynomial at exponent $n$ is $X^2-L_nX+(-1)^n$, with discriminant $5F_n^2$. The eigenvalues coincide exactly at exponent zero. [Worked example](tutorials/01-binet.md#the-characteristic-polynomial-of-every-matrix-power) · [Coverage and assumptions](COVERAGE.md)

The checked sources are in `Lean/`, `Coq/`, `Isabelle/` and `HOLLight/`.

## Reproduce

From a checkout with Docker and Docker Compose, run:

```sh
docker compose run --build --rm verify
```

The command rebuilds all nine collections in Lean, Rocq, Isabelle and HOL Light, checks the theorem index, and runs the full regression suite against the archived and fresh ledgers. Each invocation creates a new directory under `verification-output/` with the source hashes, prover versions, build times and logs. A failed build returns a nonzero exit status and preserves its log.

The first run downloads the pinned prover distributions, builds HOL Light, and fetches the locked Mathlib dependencies and their upstream compiled cache. Subsequent runs reuse the Docker image and Mathlib volume. Every run recompiles the library proofs. The image targets Linux x86-64. Docker Desktop on Apple silicon uses emulation. [Image definition](reproducibility/Dockerfile) · [Catalog build runner](reproducibility/check.py)

### With locally installed provers

Use Python 3.9+, Lean 4.35.0, Rocq 9.1.1 and Isabelle2025-2. The Lean manifest pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Prepare Lean dependencies once:

```sh
cd Lean
lake exe cache get
cd ..
```

With all four prover executables on your path and the HOL Light environment active, the native equivalent is `LINE_EDITOR=env python3 reproducibility/check.py verification-output`. To build only the original Fibonacci collection in Lean, Rocq and Isabelle, run:

```sh
python3 verify.py --output verification-output
```

The checker runs each source afresh in a temporary directory, records its SHA-256, prover version, actual exit status and full output. Lean representative theorem dependencies are restricted to `propext`, `Classical.choice`, and `Quot.sound`; Rocq prints assumptions and rejects any outside the documented standard-real allowlist; Isabelle disables quick-and-dirty proofs. Prover failures, missing tools, timeouts and unfinished proofs are failures. An existing `.vo` or `.thy` file is never evidence of success.

If using an already prepared matching Lean project:

```sh
LAKE_BIN=/path/to/lean-4.35.0/bin/lake python3 verify.py \
  --lean-project /path/to/matching-project --output verification-output
```

`COQC_BIN` and `ISABELLE_BIN` override executable paths. `--systems coq isabelle` selects individual checks, but does not certify three systems. `--timeout` sets a finite per-build limit.

HOL Light is optional and separate. Tested with HOL Light commit `ff7ffc7342651e8d367e83fb3e6d8bf9ffdb4c10` and its configured OCaml/opam environment:

```sh
LINE_EDITOR=env HOL_LIGHT_BIN=/path/to/hol-light/hol.sh \
  opam exec --switch=hol-light -- python3 verify.py \
  --systems hol_light --output verification-output-hol
```

Its interactive process can exit zero after proof errors. The runner therefore also rejects error output and requires a marker reached only after checking the final certificate's conclusion.

These tools execute **trusted local source**. They are not a sandbox for arbitrary Lean metaprograms, Isabelle ML or OCaml. Official cached Mathlib dependency artifacts may be reused; this does not rebuild or independently validate every dependency.

License: MIT, as in the original Fibonacci-Formal project. Upstream proof-assistant and library dependencies retain their respective licenses and attribution.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/fibonacci-four-provers/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.
