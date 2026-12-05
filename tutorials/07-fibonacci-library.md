# Fibonacci and Lucas proof guide

Take ten consecutive Fibonacci numbers. Their sum is eleven times the seventh number in the block. Start at index 0 and you get 88 = 11 × 8. Start at index 1 and you get 143 = 11 × 13. The same rule applies to the Lucas numbers and to any natural-valued sequence satisfying the additive recurrence.

The four collections below develop this example in different directions. Declaration names in backticks identify the corresponding proofs in Lean, Rocq and Isabelle. The catalog links the exact sources and the ledger records the builds. [Catalog](../library/README.md) · [Ledger](../library/RESULTS.md)

## Sums, doubling and common divisors

Write the first two terms of a block as a and b. The recurrence gives a+b as the third term. Continue to the seventh and you get 5a+8b. Adding all ten terms gives 55a+88b, exactly eleven times the seventh. The formal proof also establishes a shortcut for a block of any length. The sum from index n through n+k−1, plus the term at n+1, is the term at n+k+1. The empty block works when k=0.

| Declarations | What to use them for |
|---|---|
| `window_sum`, `stride_sum`, `square_sum` | Sum a contiguous block, sum every second term, or sum squares using the boundary terms. |
| `ten_terms`, `fib_ten`, `lucas_ten` | Apply the ten-term rule to an arbitrary additive sequence, to Fibonacci, or to Lucas. HOL Light checks these three statements with the ten addends written out. |
| `addition`, `odd_double`, `even_double`, `lucas_from_fib` | Express a shifted term from its two starting values, double a Fibonacci index, or recover Lucas terms from Fibonacci numbers. |
| `gcd_shift`, `common_divisor`, `fib_coprime`, `lucas_coprime` | Transport the gcd of adjacent terms and characterize their shared divisors. Consecutive Fibonacci terms are coprime, as are consecutive Lucas terms. |

For example, take initial terms 6 and 9. Every adjacent pair has gcd 3 because replacing (a,b) with (b,a+b) preserves the gcd. This example explains why the theorem keeps the initial gcd as a parameter. [Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml)

## Fibonacci and Lucas convolutions

Suppose a sequence starts at z₀ and z₁, and an input fₙ is added at each step, so zₙ₊₂=zₙ+zₙ₊₁+fₙ. A single input of size a at time m contributes a, a, 2a, 3a, 5a, … to the terms starting at zₘ₊₂. Each input follows the same rule, and their contributions add.

For any natural-valued input f, set R(f,n)=∑ᵢ₌₀ⁿ⁻¹ fᵢFₙ₋ᵢ, with R(f,0)=0. Then

**zₙ₊₁ = Fₙz₀ + Fₙ₊₁z₁ + R(f,n).**

For example, start with z₀=2 and z₁=3, add 4 at step 0 and 1 at step 2, and use zero input elsewhere. The recurrence gives 2, 3, 9, 12, 22. The formula gives the same z₄ as F₃·2 + F₄·3 + 4F₃ + F₁ = 4+9+8+1 = 22.

A convolution multiplies terms whose indices add to the same n. Write (A∗B)ₙ=∑ᵢ₌₀ⁿ AᵢBₙ₋ᵢ. Since F₀=0, the i=n summand in (A∗F)ₙ vanishes, so R(A,n)=(A∗F)ₙ. For every n ≥ 0 the four provers give the following identities.

| Product sum | Closed form | Value at n=5 |
|---|---|---|
| (F∗F)ₙ | (nLₙ−Fₙ)/5 | 10 |
| (L∗F)ₙ | (n+1)Fₙ | 30 |
| (L∗L)ₙ | 2(n+2)Fₙ₊₁−(n+1)Fₙ | 82 |

For the first row, the checked equality is 5(F∗F)ₙ+Fₙ=nLₙ. This proves that the division is exact, including at n=0. The proof first derives the recurrence for R(f,n) by splitting the sum. Specializing f and using the identities between Lucas and Fibonacci numbers gives the three rows.

| Declarations | What they prove |
|---|---|
| `mixed_window_sum` | For two additive sequences with independent starting offsets, twice the sum of their pointwise products is a difference of endpoint expressions. |
| `response_step`, `forced_solution`, `forced_unique` | Derive the recurrence for the Fibonacci convolution, solve the forced recurrence for arbitrary initial values and prove uniqueness. |
| `impulse_response`, `response_superposition` | A single input contributes a shifted Fibonacci sequence. Weighted sums of inputs give the same weighted sums of responses. |
| `fib_convolution`, `lucas_convolution` | Evaluate the Fibonacci self-convolution and the mixed Lucas–Fibonacci convolution. |
| `lucas_kernel`, `lucas_self_convolution` | Express convolution with Lucas numbers using two adjacent Fibonacci convolutions, then evaluate the Lucas self-convolution. |

The mixed window theorem also handles products read in the same direction. For example, F₁L₁+F₂L₂+F₃L₃=1+3+8=12. Doubling that sum and adding the starting boundary term F₀L₁+F₁L₀=2 gives 26, exactly the ending boundary term F₃L₄+F₄L₃. The proof telescopes these boundary terms and allows the two sequences to start at different indices.

All four ports work over natural numbers. HOL Light uses uppercase versions of these declaration names. [Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/sequence/summary.json)

## Divisibility and the first zero modulo a divisor

With F(0)=0 and F(1)=1, the Euclidean algorithm can run on the indices:
gcd(F(m), F(n)) = F(gcd(m,n)). For example, gcd(F(12), F(18)) = gcd(144, 2584) = 8 = F(6).
Consequently F(m) divides F(n) exactly when m divides n for m ≥ 3. The lower bound matters because F(2)=1 divides F(3)=2 even though 2 does not divide 3.

For a positive divisor d, a **rank of apparition** is the first positive index r at which d divides F(r). Given such an r, suppose d also divides F(n). The gcd identity says d divides F(gcd(r,n)). That gcd is positive and at most r. Minimality of r forces gcd(r,n)=r, so r divides n. Conversely, r dividing n implies F(r) divides F(n).

| Declarations | What they establish |
|---|---|
| `fib_gcd_add`, `fib_gcd_remainder`, `fib_gcd` | Invariance under an index addition and a Euclidean remainder, followed by the full gcd formula. |
| `fib_dvd_of_index`, `fib_shared_divisor` | Divisibility transfers from indices to terms. The common divisors of two Fibonacci numbers are exactly the divisors of the term at the gcd index. |
| `fib_rank_test`, `simultaneous_ranks` | A known rank characterizes every hit, and two rank conditions combine by taking the least common multiple. |
| `fib_index_rank`, `fib_dvd_iff_index` | For m ≥ 3 the rank of F(m) is m, and Fibonacci divisibility recovers index divisibility in both directions. |
| `rank_certificate`, `rank_twelve`, `rank_seven`, `seven_and_twelve` | Certify the first hit by checking earlier indices. The ranks of 12 and 7 are 12 and 8, so both divide F(n) precisely when 24 divides n. |

The [four-prover sequence comparison](../library/THEOREMS.md#sequence) includes every statement in this table. The rank test takes a certified first hit as a hypothesis. The [period proofs](#periods-and-divisibility) establish existence of a first hit by index d² for every d > 0. The two concrete certificates check the first hit and every smaller positive index. [Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy)

### Exact odd-prime valuations of Fibonacci and Lucas numbers

Write $v_p(x)$ for the exponent of $p$ in a positive integer $x$. Let $p$ be an odd prime and let $r$ be the first positive index with $p\mid F_r$. For every $n>0$ the two sequences satisfy

$$
v_p(F_n)=
\begin{cases}
v_p(F_r)+v_p(n/r), & r\mid n,\\
0, & r\nmid n,
\end{cases}
\qquad
v_p(L_n)=
\begin{cases}
v_p(F_r)+v_p(2n/r), & r\mid 2n\text{ and }r\nmid n,\\
0, & \text{otherwise}.
\end{cases}
$$

For example, $7$ first divides $F_8=21$. Since $392=8\cdot 7^2$, the exponent of $7$ in $F_{392}$ is $1+2=3$. At index $196$, the Fibonacci number has exponent zero and the Lucas number has exponent three. The identity $F_{392}=F_{196}L_{196}$ explains where those three factors go. The rule includes $p=5$, whose rank is five. In that case $v_5(F_n)=v_5(n)$ and $v_5(L_n)=0$.

The proof starts at any positive index $m$ with $p\mid F_m$. The addition identities for $F$ and $L$ give a linear term in $F_{mk}$ with a remainder divisible by $F_m^3$ after scaling by $2^k$. This gives a test for every divisor $h$ of $p^2$: $h\mid F_{mk}/F_m$ exactly when $h\mid k$. Applying that test at successive multiples of $p$ gives the full lifting identity $v_p(F_{mk})=v_p(F_m)+v_p(k)$. For Lucas numbers, $F_{2n}=F_nL_n$ and $\gcd(F_n,L_n)\mid2$ determine which factor contains the odd prime.

Run the calculator from the repository root with the prime, its candidate rank, and the requested index.

```sh
python3 -m library.sequence.valuations 7 8 196
```

The output gives exponents zero for Fibonacci and three for Lucas. The calculator checks primality by trial division. It checks the rank by testing $F_r$ and each $F_{r/s}$ for prime divisors $s$ of $r$. Since the first zero index divides every zero index, these tests exclude all smaller candidates. Modular fast doubling then finds $v_p(F_r)$, including any extra powers at the first hit. [Calculator](../library/sequence/valuations.py)

The shared theorem IDs are `lucas_fib_add_coordinates`, `fib_multiple_expansion`, `fib_quotient_square_test`, `fib_odd_prime_lte`, `fib_valuation_from_rank`, and `lucas_valuation_from_rank`. See Lengyel for the classical valuation formulas. [Source comparison](../library/THEOREMS.md) · [Tamás Lengyel, *The Order of the Fibonacci and Lucas Numbers* (1995)](https://www.fq.math.ca/Scanned/33-3/lengyel.pdf)

### Powers of two and the first Fibonacci zero modulo a prime power

For positive $n$, the residue of the index modulo six determines the exponents of two in both sequences.

| Index condition | Exponent of 2 in $F_n$ | Exponent of 2 in $L_n$ |
|---|---:|---:|
| $3$ does not divide $n$ | 0 | 0 |
| $n$ is an odd multiple of 3 | 1 | 2 |
| $6$ divides $n$ | $v_2(n)+2$ | 1 |

The Lucas formula also gives $v_2(L_0)=1$. The proofs use $u_{n+6}=5u_n+8u_{n+1}$ for any sequence with the Fibonacci recurrence. Reducing modulo eight gives $F_{6k+3}≡2$, $L_{6k+3}≡4$, and $L_{6k}≡2$. Repeated use of $F_{2t}=F_tL_t$ then gives the Fibonacci exponent at every multiple of six. The classical valuation formulas appear in Lemma 2 of Lengyel. [Lengyel (1995)](https://www.fq.math.ca/Scanned/33-3/lengyel.pdf)

Let $z(m)$ be the first positive index $n$ such that $m$ divides $F_n$. For an odd prime $p$, put $r=z(p)$ and $h=v_p(F_r)$. The rank at every exponent $e≥1$ is

$$z(p^e)=r p^{\max(0,e-h)}.$$

At $p=2$, the first rank is $z(2)=3$. For $e≥2$, the rank is $6·2^{\max(0,e-3)}$. For example, $F_6=8$ gives the first hit for both 4 and 8. The first hits for 16 and 32 occur at indices 12 and 24. At $p=7$, the rank is 8 and $F_8=21$ contains one factor of 7, so $z(7^3)=392$.

```sh
python3 -m library.sequence.valuations 2 3 24
python3 -m library.sequence.valuations 2 3 --power 5
python3 -m library.sequence.valuations 7 8 --power 3
```

The first command reports exponents 5 and 1. The other two report first zero indices 24 and 392. The four proofs can be compared under `six_step_mod_eight`, `dyadic_seed_residues`, `lucas_two_valuation`, `fib_two_valuation`, `two_power_rank`, and `odd_prime_power_rank`. [Source comparison](../library/THEOREMS.md#sequence) · [Calculator](../library/sequence/valuations.py)

### Primitive prime divisors

A prime $p$ is a primitive divisor of $F_n$ when $n$ is the first positive index with $p$ dividing $F_n$. The rank certificate applies to any positive index. Check that $F_n$ vanishes modulo $p$, then check that $F_{n/q}$ is nonzero modulo $p$ for each distinct prime $q$ dividing **the index** $n$. This uses one earlier Fibonacci term per distinct prime factor of $n$.

For example, $F_{22}=17711=89·199$. To compare these two primes, run

```sh
python3 -m library.sequence.valuations 199 22 --certificate
python3 -m library.sequence.valuations 89 22 --certificate
```

The first command reports residues $0,89,1$ modulo 199 at indices 22, 11 and 2. These certify that 199 first appears at index 22. The second command exits with an error identifying $F_{11}=89$ as an earlier hit. The tests use modular fast doubling, so the calculator can check a proposed prime without factoring $F_n$. [Calculator](../library/sequence/valuations.py)

| Formal result | Consequence |
|---|---|
| `rank_prime_factor_test` | The prime-factor certificate characterizes the first positive Fibonacci zero for any divisor $d$, including composite divisors. |
| `semiprime_rank_iff` | For an index $ab$ with $a,b$ prime, the only earlier terms to check are $F_a$ and $F_b$. When $a=b$ these coincide. |
| `prime_index_divisor_rank`, `prime_index_primitive_exists` | Every divisor $d>1$ of $F_q$ first appears there if $q$ is prime. For each prime $q≥3$, at least one such divisor is prime. |
| `twice_prime_lucas_rank`, `twice_prime_primitive_exists` | For prime $q$, every divisor $d>2$ of $L_q$ first appears in the Fibonacci sequence at index $2q$. When $q>3$, $L_q$ has a prime divisor of this kind. |

The proof of the certificate uses strong divisibility. A divisor common to $F_n$ and an earlier $F_m$ divides $F_{\gcd(n,m)}$. Since $\gcd(n,m)$ is a proper divisor of $n$, it divides $n/q$ for some prime $q$ dividing $n$. For the doubled prime family, $F_{2q}=F_qL_q$ supplies the hit, while $F_2=1$ and $\gcd(F_q,L_q)$ dividing 2 exclude the two earlier terms. The prime and doubled-prime families are formalized cases of Carmichael’s primitive-divisor theorem. Yabuta’s Theorem 3 gives the general Fibonacci result. [Compare the four formal proofs](../library/THEOREMS.md#sequence) · [Minoru Yabuta, *A Simple Proof of Carmichael’s Theorem on Primitive Divisors* (2001)](https://www.fq.math.ca/Scanned/39-5/yabuta.pdf)

### Quotient gcd and primitive divisors at prime-power indices

For $m>0$ and $k≥0$, $F_m$ divides $F_{mk}$. Its quotient satisfies

$$\gcd\left(F_m,\frac{F_{mk}}{F_m}\right)=\gcd(F_m,k).$$

For example, $F_{25}/F_5=75025/5=15005$. The gcd with $F_5$ is 5. The quotient still contains a single factor of 5, and its other factor, 3001, first appears at index 25. The full theorem also applies to composite multipliers. At $m=12,k=6$, the gcd of 144 with $F_{72}/144$ is exactly 6.

The proof writes $F_{mk}/F_m$ as $kF_{m-1}^{k-1}$ plus a multiple of $F_m$ for $k>0$. Consecutive Fibonacci terms are coprime, so every divisor of $F_m$ divides the quotient exactly when it divides $k$. When the multiplier is an odd prime $q$ and $m≥3$, the quotient exceeds $q$. Its only possible prime factor shared with $F_m$ is $q$, and the quotient square test limits that shared prime to one copy. Hence the quotient has a prime divisor absent from $F_m$.

When the target index is a power of $q$, the preceding power supplies the only index needed by the first-zero test. This gives a primitive prime divisor for **every prime-power index of at least three**, using the earlier Lucas argument for powers of two. The six four-prover results are `fib_quotient_expansion`, `fib_quotient_divisor_test`, `fib_quotient_gcd`, `fib_block_growth`, `prime_multiplier_new_divisor`, and `prime_power_primitive_exists`. [Four-prover index](../library/THEOREMS.md#sequence)

To compute the **primitive part** of $F_n$ at any positive index, factor the index and remove from $F_n$ every prime power whose prime divides an earlier term. For each prime $q$ dividing $n$, the calculator takes a gcd with $F_{n/q}$ and repeatedly removes shared factors until the remaining integer is coprime to that earlier term. It retains the full multiplicity of each prime that first occurs at $n$. A result of 1 means there are no primitive prime divisors. A result greater than 1 can itself be composite.

```sh
python3 -m library.sequence.primitive_part 25
python3 -m library.sequence.primitive_part 27
python3 -m library.sequence.valuations 3001 25 --certificate
```

The first two outputs are 3001 and $5777=53·109$. The certificate command checks 3001 individually. Direct enumeration of earlier Fibonacci terms and independent trial factorization check the calculator through index 60. [Primitive-part calculator](../library/sequence/primitive_part.py) · [Regression tests](../tests/test_primitive_part.py)

### What the primitive-part sieve proves

Write $P_n$ for the result at index $n>0$. For every positive divisor candidate $d$, the four systems prove

$$d\mid P_n \quad\Longleftrightarrow\quad d\mid F_n\quad\text{and}\quad \gcd(d,F_j)=1\ \text{for every }1\le j<n.$$

Taking $d=P_n$ shows the result is itself an eligible divisor. Every other eligible divisor divides it. Equivalently, for a prime $p$ and any exponent $e≥1$, the sieve retains $p^e$ exactly when $p^e$ divides $F_n$ and $p$ first appears at index $n$. Consequently $P_n=1$ exactly when that index has no primitive prime divisor. The [proof of Carmichael’s theorem](#carmichaels-primitive-divisor-theorem) gives $P_n>1$ for every $n>12$.

At index 12 the two prime cofactors give earlier indices 6 and 4. Starting from $F_{12}=144$, the gcd with $F_6=8$ removes 8, then 2, leaving 9. The gcd with $F_4=3$ removes 3 twice and leaves 1. A single gcd division at each index would leave old prime factors behind.

The formal algorithm accepts a list containing exactly the indices $n/q$ for primes $q$ dividing $n$. The theorem allows the list in any order and permits duplicates. The Python calculator constructs the list by factoring $n$. The six declarations are `strip_common_step`, `strip_common_spec`, `fib_sieve_divisors`, `primitive_part_spec`, `primitive_part_prime_powers`, and `primitive_part_unit_iff`. [Compare the proofs](../library/THEOREMS.md#sequence) · [Python implementation](../library/sequence/primitive_part.py)

### Primitive divisors through index 256

Among the first 256 positive Fibonacci indices, exactly **1, 2, 6 and 12** have no primitive prime divisor. Thus 252 indices have a prime that appears for the first time there. Index 30 illustrates a case with three distinct prime factors. Its primitive part is 31. The earlier terms at indices 15, 10 and 6 are 610, 55 and 8, each coprime to 31, while $F_{30}=832040$ is divisible by 31.

There is also a second way to compute the primitive part for **any** positive index. Use every positive proper divisor of the index as a sieve cut. This requires no supplied prime factorization. If $d$ divides $F_n$, then

$$\gcd(d,F_j)=\gcd(d,F_{\gcd(n,j)}).$$

For $0<j<n$, the index $\gcd(n,j)$ is a positive proper divisor of $n$. Testing those divisors therefore detects every earlier prime. The proper-divisor implementation and the prime-cofactor implementation satisfy the same exact divisor specification. The Python calculator uses the shorter prime-cofactor list.

| Declaration | What it proves |
| --- | --- |
| `divisor_index_gcd` | Replacing an earlier index by its gcd with the target preserves the shared divisor test. |
| `proper_divisor_sieve_spec` | A divisor survives the proper-divisor sieve exactly when it divides $F_n$ and is coprime to every earlier positive-index term. |
| `proper_divisor_sieve_prime` | A prime divides the output exactly when its first Fibonacci zero is at index $n$. |
| `proper_divisor_sieve_detects` | An output different from 1 certifies that some primitive prime exists. |
| `proper_divisor_sieve_agrees` | The two algorithms return the same integer at every positive index for every complete list of prime cofactors. |
| `primitive_divisors_through_256` | The exception list is exhaustive for $1≤n≤256$. |

A regression test checks that the prime-cofactor Python calculator returns 1 at exactly these four indices through 256. The separate prime-power and doubled-prime existence theorems apply at unbounded indices. [Compare the four implementations](../library/THEOREMS.md#sequence) · [Compute a primitive part](../library/sequence/primitive_part.py)

### Primitive divisors at indices with two distinct primes

For distinct primes $p<q$ and positive exponents $a,b$, every $n=p^a q^b>12$ has a prime that divides $F_n$ for the first time. The exponents can be arbitrarily large. Together with the prime-power theorem this covers every index above 12 with at most two distinct prime factors.

The proof uses a test that also applies to indices with more prime factors. For $n>0$, let $D$ be any common multiple of the terms $F_{n/s}$ over the prime divisors $s$ of $n$. If every prime of $F_n$ has already appeared, then

$$F_n\mid 2nD.$$

Indeed, each such prime already divides a term at a prime cofactor index $k=n/s$. For an odd prime dividing $F_k$, lifting from $k$ to $ks$ adds its valuation in $s$. The formula at 2 allows one additional factor of 2. Thus every old prime power dividing $F_n$ divides $F_k(2s)$, which divides $2nD$.

For the two-prime theorem take $D=F_{n/p}F_{n/q}$. The cut indices use at most $n/2+n/3$ between them. For $n\ge96$, the remaining $\lfloor n/6\rfloor$ indices suffice to give $F_n>2nD$ by the Fibonacci addition law. The existing exception classification through 256 supplies the small cases.

For a numerical certificate, take $D$ to be the **least** common multiple of the cofactor terms. These terms divide $F_n$, so $Q=F_n/D$ is an integer. If $Q$ fails to divide $2n$, a primitive prime exists. When the divisibility test is inconclusive, the exact primitive-part sieve can still determine whether there is one.

```sh
python3 -m library.sequence.primitive_part 30 --growth-certificate
```

At $n=30$ the terms are $F_{15}=610$, $F_{10}=55$ and $F_6=8$. Their least common multiple is 26,840. Dividing $F_{30}=832040$ by 26,840 gives 31. Since 31 fails to divide 60, the certificate succeeds even though the quotient is smaller than 60. At $n=5$, the quotient is 5 and divides 10. The certificate is inconclusive there, and the exact sieve returns the primitive prime 5.

| Declarations | Result |
|---|---|
| `old_prime_power_lift` | Bounds each prime power already present at the lower index. |
| `primitive_cut_obstruction`, `primitive_cut_growth`, `primitive_quotient_certificate` | Give the common-multiple divisibility condition and the size and quotient tests for existence. |
| `two_cut_size_bound` | Bounds the product of two Fibonacci terms whose indices leave at least $\lfloor n/6\rfloor$ unused. |
| `two_prime_support_primitive`, `two_prime_power_product_primitive` | Prove the two-prime case from the possible prime divisors of the index or from its factorization. |

[Four-prover source comparison](../library/THEOREMS.md#sequence) · [Certificate implementation](../library/sequence/primitive_part.py)

## Factoring a Fibonacci number by its index divisors

Let $M_0=1$, let $M_n$ be the least common multiple of $F_1,\ldots,F_n$, and write $Q_n=M_n/M_{n-1}$. The library proves two ways to recover $Q_n$. The first divides $F_n$ by the least common multiple of $F_{n/p}$ over the prime divisors $p$ of $n$, with an empty lcm of one. The second uses the Möbius function $\mu$.

$$F_n=\prod_{d\mid n}Q_d,\qquad Q_n=\prod_{d\mid n}F_{n/d}^{\mu(d)}\quad(n\ge1).$$

All four systems prove both identities, including the signed product, for any sequence of positive integers satisfying $\gcd(u_i,u_j)=u_{\gcd(i,j)}$ at positive indices. Lean uses rational powers with integer exponents. HOL Light applies additive Möbius inversion to the logarithms of positive factors and exponentiates. Rocq and Isabelle put positive and negative signs into separate integer products. Each new prime doubles the list of terms, exchanges the signs in the new half, and removes precisely the divisor factors accounted for by that prime. The proofs establish that the denominator divides the numerator exactly.

At $n=30$, the three distinct prime divisors give eight squarefree divisors. Their signs give

$$Q_{30}=\frac{F_{30}F_5F_3F_2}{F_{15}F_{10}F_6F_1}=31.$$

The calculator factors the index and evaluates the corresponding Fibonacci terms by fast doubling. Run it from the repository root.

```sh
python3 -m library.sequence.primitive_part 30 --moebius-quotient
```

At $n=2310=2\cdot3\cdot5\cdot7\cdot11$, the signed product uses 32 terms. The calculator and the independent prime-cofactor lcm calculation give the same 101-digit integer. It exceeds $2n=4620$, so the primitive-divisor certificate succeeds.

A quotient may retain old prime factors. For instance $Q_{12}=6$, while both 2 and 3 occur before $F_{12}$. The primitive-part sieve returns 1 there. The proven sufficient test is $Q_n\nmid 2n$.

| Declarations | Result |
|---|---|
| `prefix_lcm_multiple`, `lcm_factor_step` | Every earlier term divides the prefix lcm, and adjoining one term multiplies that lcm by its factor. |
| `strong_divisibility_factor_step`, `strong_divisibility_prefix_product` | The gcd with a prefix accumulates precisely the factors whose indices divide the target index. |
| `strong_divisibility_factorization`, `fib_lcm_factorization` | Recover a general sequence term and then a Fibonacci term as a product over index divisors. |
| `fib_cofactor_lcm_spec`, `fib_lcm_factor_certificate` | Identify the denominator from the prime cofactors and certify a primitive prime whenever the quotient fails to divide $2n$. |
| `divisor_product_moebius`, `strong_divisibility_factor_moebius`, `fib_lcm_factor_moebius` | Recover a factor of any positive divisor product, then specialize to the lcm factors of a strong divisibility sequence and to Fibonacci numbers. |
| `totient_divisor_sum`, `divisor_sum_moebius`, `totient_moebius_sum` | Sum the totients of the divisors of $n$ to obtain $n$. Invert a general divisor sum and recover the totient as a signed sum of indices. |

[Compare the proofs](../library/THEOREMS.md#sequence) · [Calculator](../library/sequence/primitive_part.py) · [Nowicki’s general lcm-sequence theorem](https://arxiv.org/abs/1310.2416)

### Using the signed index list for sums and products

The same squarefree divisors that give $Q_{30}=31$ also give $\varphi(30)=30-15-10-6+5+3+2-1=8$. The identity
$\sum_{d\mid n}\varphi(d)=n$ counts fractions $i/n$, for $1\le i\le n$, by their denominator after reduction. Exactly $\varphi(d)$ have reduced denominator $d$. Inverting this sum gives the exponent of the golden ratio in the Binet product below.

The two Python functions take a positive index and a function returning the total at each divisor. For example, take $f(d)=d+1$. Its divisor products at 1, 2, 3 and 6 are 2, 6, 8 and 168. Inversion at index 6 recovers $168\cdot2/(6\cdot8)=7$.

```python
from library.periods.count_moduli import invert_divisor_product, invert_divisor_sum

totals = {1: 2, 2: 6, 3: 8, 6: 168}
assert invert_divisor_product(6, totals.__getitem__) == 7
assert invert_divisor_sum(30, lambda index: index) == 8
```

## Carmichael’s primitive-divisor theorem

For every $n>12$, some prime divides $F_n$ and divides no $F_j$ with $1\le j<n$. Across all positive indices the exceptions are exactly **1, 2, 6 and 12**. All four systems prove this classification using the library’s first-zero predicate. For a witness $p$ at index $n$, the rank theorem also gives $p\mid F_m$ exactly when $n\mid m$. The sieve that removes earlier prime factors returns 1 at precisely the four exceptions.

For example, $F_{14}=377=13\cdot29$. The factor 13 already occurs in $F_7$, while 29 first appears at index 14. Running `python3 -m library.sequence.primitive_part 14` returns 29. At index 12 it returns 1 because both prime divisors of 144 have appeared earlier.

At $n=270$, above the finite verification range, 271 and 811 both appear for the first time. The distinct prime divisors of 270 are 2, 3 and 5, so the certificate tests the three earlier indices 135, 90 and 54. These four modular evaluations per prime suffice to certify first appearance.

| Candidate prime | $F_{270}$ | $F_{135}$ | $F_{90}$ | $F_{54}$ |
|---:|---:|---:|---:|---:|
| 271 | 0 | 230 | 51 | 81 |
| 811 | 0 | 185 | 593 | 111 |

Each row gives residues modulo its candidate prime. Reproduce a row with `python3 -m library.sequence.valuations 271 270 --certificate` or substitute 811. [Rank certificate and calculator](#primitive-prime-divisors)

Write $\alpha=(1+\sqrt5)/2$, $\beta=(1-\sqrt5)/2$ and let $\varphi(n)$ be Euler’s totient. For $n>1$, the cofactor quotient from the preceding section has the factorization

$$Q_n=\alpha^{\varphi(n)}\prod_{k\mid n}\left(1-(\beta/\alpha)^k\right)^{\mu(n/k)}.$$

1. The signed product of the leading Binet terms is $\alpha^{\varphi(n)}$. This follows by multiplicative Möbius inversion and $\sum_{d\mid n}\varphi(d)=n$. The square-root normalization cancels at $n>1$.
2. Each correction factor is at least $1-(2/5)^k$, including when its exponent is $-1$. Multiplying the bounds costs at most the sum of the errors, which is at most $\sum_{k\ge1}(2/5)^k=2/3$. Thus $Q_n\ge\alpha^{\varphi(n)}/3$.
3. For all $n$, $n^2\le8\varphi(n)^3$. For prime powers the inequality without the constant holds when the prime is at least 5. A factor of 4 suffices at 2 and a factor of 2 at 3. Each enters at most once when combining coprime factors. All four provers verify this estimate.
4. When $n>256$, putting $k=\varphi(n)$ gives $k\ge20$ and $n\le k^2$. Induction from $k=20$ gives $2k^2<(3/2)^k/3$. Since $\alpha>3/2$, the quotient exceeds $2n$ and the primitive-divisor certificate applies. The existing sieve classification supplies every smaller case.

Rocq and Isabelle represent each contributing divisor by an index and a flag saying whether its factor is inverted. Both prove the indices are distinct. At the split for a prime $p$, the two branches differ in whether $p$ divides the cofactor $n/k$. Distinctness lets each proof sum the geometric error once per index. Combining the resulting lower bound on $Q_n$ with the totient threshold proves $Q_n>2n$ for every $n>256$. The finite sieve supplies the smaller cases.

Rocq and Isabelle use the same declaration names as Lean. HOL Light uses the uppercase names. The comparison index links all four proofs.

| Declaration | What it certifies |
|---|---|
| `fib_lcm_factor_binet`, `fib_lcm_factor_growth` | The exact Binet product and its uniform lower bound. |
| `totient_cubic_bound`, `fib_lcm_factor_gt_double` | The totient estimate and the strict integer inequality above index 256. |
| `fibonacci_carmichael`, `fibonacci_primitive_iff` | Primitive-divisor existence and the exhaustive classification for positive indices. |
| `primitive_sieve_exceptions` | Exact output-one criterion for every valid list of prime cofactors. |

[Declaration index](../library/THEOREMS.md#sequence) · [Lean audit](../library/evidence/2026-12-03/sequence/lean4.log) · [Isabelle build](../library/evidence/2026-12-03/sequence/isabelle.log) · [HOL Light audit](../library/evidence/2026-12-03/sequence/hol_light.log) · [Yabuta’s classical proof, Theorem 3](https://www.fq.math.ca/Scanned/39-5/yabuta.pdf)

### Primitive primes in every fixed-stride Fibonacci sequence

Fix a positive stride $s$ and number the samples $F_s,F_{2s},F_{3s},\ldots$ starting at position 1. A prime is new at position $n$ if it divides $F_{sn}$ and divides no earlier positive sample. The four provers give the complete exception list.

| Stride $s$ | Positions with no new prime |
|---|---|
| 1 | 1, 2, 6, 12 |
| 2 | 1, 6 |
| 3 | 2 |
| Every $s\ge4$ | None |

For a divisor $d$ with ordinary Fibonacci rank $r$, the positive indices of its hits are the multiples of $r$. Among the multiples of $s$, the first hit is therefore at ordinary index $\operatorname{lcm}(s,r)$. Its position in the sampled sequence is $t=\operatorname{lcm}(s,r)/s$. Every sampled hit occurs at a multiple of $t$. Conversely, Carmichael’s classification realizes every positive ordinary rank except 1, 2, 6 and 12 by a prime. Thus the possible ordinary ranks of the new primes at position $n$ are precisely those $1\le r\le sn$ outside those four exceptions with $\operatorname{lcm}(s,r)=sn$.

Whenever $sn>12$, taking $r=sn$ gives a witness. The same divisor test at the smaller products gives the table above. For example, at stride 6 the first two samples are 8 and 144. The prime 3 is new at the second sample. Its ordinary rank is 4, and $\operatorname{lcm}(6,4)=12$. Since $144=2^4\cdot3^2$, the primitive part at this sample is 9.

```sh
python3 -m library.sequence.primitive_part 2 --stride 6
```

The same term $F_{12}=144$ gives different answers depending on which earlier terms are sampled. A primitive part of 1 indicates that every prime factor appeared earlier.

| Stride | Position of $F_{12}$ | Primitive part |
|---:|---:|---:|
| 1 | 12 | 1 |
| 2 | 6 | 1 |
| 3 | 4 | 9 |
| 4 | 3 | 16 |
| 6 | 2 | 9 |
| 12 | 1 | 144 |

The calculator removes the prime powers already present at the earlier positions $n/q$ for primes $q$ dividing $n$. These positions suffice because any earlier sampled rank dividing $n$ divides at least one such cofactor. Compare `sampled_rank_hits`, `sampled_rank_lcm`, `sampled_primitive_ranks` and `sampled_primitive_iff`. [Theorem index](../library/THEOREMS.md#sequence) · [Calculator](../library/sequence/primitive_part.py) · [Independent tests](../tests/test_primitive_part.py)

### Comparing all strides through one Fibonacci term

Fix a positive target index $N$. For a positive divisor $n$ of $N$, write $P_N(n)$ for the primitive part of $F_N$ at **position** $n$, so the stride is $N/n$. The four provers characterize every divisor of this integer by a cofactor test.

$$
d\mid P_N(n)\quad\Longleftrightarrow\quad d\mid F_N
\ \text{ and }\ \gcd(d,F_{N/q})=1\ \text{for each prime }q\mid n.
$$

The earlier samples at positions $n/q$ suffice. A common divisor of $F_{sn}$ and an earlier sample $F_{sj}$ divides $F_{s\gcd(n,j)}$ by strong divisibility. For $0<j<n$, the index $\gcd(n,j)$ divides at least one of the prime cofactors $n/q$. This explains why checking those samples detects every old prime. For a new prime, the sieve retains its full exponent in $F_N$. At position 1 the conditions on $q$ are empty and $P_N(1)=F_N$.

For any two positions $n,m$ dividing $N$, the primitive parts satisfy the following identity.

$$P_N(\operatorname{lcm}(n,m))=\gcd(P_N(n),P_N(m)).$$

The prime divisors of the lcm are exactly the union of the prime divisors of its arguments. Its sieve therefore imposes both sets of coprimality conditions. Positions with the same distinct prime divisors give the same answer. Passing to a sparser sampling grid through the same term can only enlarge the primitive part in the divisibility order.

For $F_{24}=46368$, positions 2 and 3 have primitive parts 161 and 736. At position 6 the result is $\gcd(161,736)=23$. Positions 2, 4 and 8 all return 161 because their only prime cofactor test uses $F_{12}$. The calculator prints the complete table with one command.

```sh
python3 -m library.sequence.primitive_part 24 --stride-table
```

The calculator evaluates $F_N$ once and $F_{N/q}$ once for each distinct prime $q$ of $N$. It combines the single-prime results by gcd to construct every row. A regression compares all 971 rows through target 180 with the actual earlier samples and checks the gcd identity on all 7,185 pairs of positions. [Calculator](../library/sequence/primitive_part.py) · [Regression tests](../tests/test_primitive_part.py)

| Theorems | Statement |
|---|---|
| `sampled_shared_divisor`, `sampled_rank_cofactor` | Common divisors at two samples reduce to the gcd of their positions. Testing prime cofactors certifies the first hit for any divisor. |
| `sampled_sieve_divisors`, `sampled_sieve_prime_powers`, `sampled_sieve_unit_iff` | The sieve computes the greatest eligible divisor, retains full prime powers, and returns one at precisely the seven exceptional stride-position pairs. |
| `sampled_sieve_stride_multiple`, `sampled_sieve_cofactors` | Restricting the grid preserves divisibility of primitive parts. The test at a fixed target uses one earlier term per distinct prime dividing the position. |
| `sampled_sieve_same_support`, `sampled_sieve_gcd` | Equal prime supports give equal values, and taking the lcm of positions gives the gcd of values. |

[Compare the four proofs](../library/THEOREMS.md#sequence)

### Deciding equality and divisibility without evaluating a Fibonacci term

At a fixed index $N>0$, let $a$ and $b$ be strides dividing $N$. Write $n=N/a$ and $m=N/b$ for the respective sample positions. The question is whether the primitive part $P_N(n)$ divides $P_N(m)$, including multiplicities. The proof gives a decision rule using only integers dividing $N$.

For each distinct prime $q$ of $m$, set $h=N/q$. Take the ordinary Fibonacci ranks in the following row.

| Cofactor $h$ | Ranks to test |
|---|---|
| 1 or 2 | None |
| 6 | 3 |
| 12 | 3 and 4 |
| All other positive $h$ | $h$ |

**Divisibility holds exactly when $\operatorname{lcm}(a,r)\ne N$ for every rank $r$ tested.** Test both directions to decide equality. The implementation skips $q$ dividing $n$ because the left sieve already excludes primes in $F_{N/q}$.

To see why the regular case needs just one rank, suppose that $F_h$ has a prime whose first occurrence is at $h$. If $\operatorname{lcm}(a,h)=N$, that prime debuts on the left grid at $N$, and the right grid excludes it at $h$. If the lcm is smaller than $N$, it is an earlier multiple of $a$ and of $h$. Its Fibonacci term is divisible by $F_h$, so all primes of $F_h$ have already appeared on the left. At the four exceptional indices, $F_1=F_2=1$, $F_6=2^3$ and $F_{12}=2^4\,3^2$. The ordinary ranks of 2 and 3 are 3 and 4, respectively.

For every prime $q$ dividing $N$, the equality $\operatorname{lcm}(a,N/q)=N$ holds exactly when $q$ does not divide the sample position $n=N/a$. The cofactor $N/q$ is a maximal proper divisor of $N$. Its lcm with $a$ stays at $N/q$ if $q$ divides $n$ and rises to $N$ otherwise.

Consequently, if each $N/q$ for a prime $q$ dividing the right position $m$ lies outside $\{1,2,6,12\}$, then **$P_N(n)$ divides $P_N(m)$ exactly when every prime factor of $m$ divides $n$**. When all the prime cofactors of $N$ meet this condition, equality is equivalent to the two positions having the same prime factors. For example, at $N=105$, the three cofactors are 35, 21 and 15. The eight positions dividing 105 have eight distinct primitive parts. Positions 3 and 5 give incomparable parts, and the part at position 15 divides both. The declarations are `lcm_prime_cofactor_eq`, `sampled_sieve_regular_dvd`, and `sampled_sieve_regular_eq`.

At $N=30$, the primitive parts for strides 1 and 5 both equal 31. Their positions are 30 and 6, with different prime supports. The additional cofactor term $F_6=8$ removes only the prime 2, already removed by the common cut at $F_{15}=610$. At $N=24$, strides 12 and 8 give 161 and 736. Neither divides the other. The algorithm identifies rank 8 in the first direction, witnessed by 7, and rank 3 in the reverse direction, witnessed by 2.

```sh
python3 -m library.sequence.primitive_part 30 --compare-strides 1 5
python3 -m library.sequence.primitive_part 24 --compare-strides 12 8
```

Each reported obstruction gives the right-hand cut prime and an ordinary rank guaranteed to carry a prime on the left. The regression compares all 7,185 directed comparisons through $N=180$ with directly computed values and checks the reported ranks. It also checks a comparison at $N=6\cdot10^{100}$. The cost of factoring the sample positions depends on their size and prime factors. [Calculator](../library/sequence/primitive_part.py) · [Regression tests](../tests/test_primitive_part.py)

The declarations `fib_rank_basis_witnesses` and `fib_rank_basis_coprime` justify the four-row table. The declarations `sampled_sieve_rank_cut` and `sampled_sieve_coprime_test` relate its lcm tests to coprimality. The two comparison theorems are `sampled_sieve_dvd_test` and `sampled_sieve_eq_test`. [Compare the four proofs](../library/THEOREMS.md#sequence)

### Which prime factors of a sample position matter?

Write $N=an=bm$, where $a,b$ are strides and $n,m$ are their sample positions. To decide whether $P_N(n)$ divides $P_N(m)$, consider each prime $q$ dividing $m$. A prime already dividing $n$ passes. For each remaining prime, compute $h=N/q$ and use the table. Divisibility holds when every prime passes. Applying the test in both directions decides equality.

| Cofactor $h$ | When a prime $q$ missing from $n$ passes | Ordinary rank witnessing failure |
|---|---|---|
| 1 or 2 | Always | No failure possible |
| 6 | $2\mid n$ | 3 |
| 12 | $2\mid n$ and $3\mid n$ | 3 if $n$ is odd, otherwise 4 |
| Any other value | Never | $h$ |

For example, $60/5=12$. Positions 6 and 30 both give primitive part 2521. Adding the prime 5 to position 6 leaves the part unchanged because 6 is divisible by both 2 and 3. Position 2 misses the factor 3. At that position the prime of ordinary rank 4, namely 3, survives. Position 5 excludes it. The calculator takes strides as input, so positions 2 and 5 at index 60 correspond to strides 30 and 12.

```sh
python3 -m library.sequence.primitive_part 60 --compare-strides 10 2
python3 -m library.sequence.primitive_part 60 --compare-strides 30 12
```

The proof uses a complementary divisor identity. If $N=an=rt>0$, then $\operatorname{lcm}(a,r)\gcd(t,n)=N$. Thus an ordinary rank $r$ survives at position $n$ precisely when its complementary divisor $t=N/r$ is coprime to $n$. At $h=12$, ranks 3 and 4 have complementary divisors $4q$ and $3q$. For an unmatched $q$ these two ranks are both excluded precisely when 2 and 3 divide $n$. The four formalizations name the identity `lcm_complement_product` and the two decision theorems `sampled_sieve_complete_dvd` and `sampled_sieve_complete_eq`. [Four-prover source comparison](../library/THEOREMS.md#sequence)

### How many distinct primitive parts occur at one index?

Fix $N>0$ and let $k$ be its number of distinct prime factors. As the stride runs through the divisors of $N$, its sample position $n=N/\text{stride}$ does too. Every subset $S$ of the prime divisors of $N$ occurs as the prime support of a position: take $n$ to be the product of that subset, with empty product 1.

For each prime $q\mid N$, mark $q$ when the preceding comparison table says its cut passes at $n$. The resulting set of marked primes determines the primitive part exactly. Indeed, the mark tests whether the part is coprime to $F_{N/q}$, so equal parts always have the same marks. Conversely, if the marks agree, the divisibility rule applies in both directions. The four formalizations give these implications in `sampled_cut_coprime` and `sampled_sieve_signature_eq`.

Usually the marked set is just $S$, giving **$2^k$ distinct parts**. There is at most one prime $q$ with $h=N/q$ in $\{1,2,6,12\}$. These four cofactors form a divisibility chain, so two such prime divisors of the same target would have to divide one another and hence be equal. This is `exceptional_cut_unique`.

| Exceptional cofactor $h$ | Set $R$ of factors required to mark an absent $q$ |
|---|---|
| 1 or 2 | Empty set |
| 6 | $\{2\}$ |
| 12 | $\{2,3\}$ |

If there is no exceptional prime, or $q\in R$, the count is $2^k$. Otherwise, $q$ is marked precisely when $q\in S$ or $R\subseteq S$. For each choice of the $k-1-|R|$ primes outside $R\cup\{q\}$, two supports merge: one contains all of $R$ and omits $q$, and the other adds $q$. Every other support gives a distinct part. The count is therefore

$$2^k-2^{k-1-|R|}.$$

The theorem `sampled_signature_count` counts the bit patterns in this last argument. The enumerator visits each ordinary prime once and records whether a required prime has been missed. If all required primes were chosen, the final bit is forced on. Otherwise both values of the final bit occur. Each word has a unique path through the enumeration. [Four formal proofs](../library/THEOREMS.md#sequence)

At $N=60=2^2\cdot3\cdot5$, the exceptional prime is 5 and $R=\{2,3\}$. The only merger is between $\{2,3\}$ and $\{2,3,5\}$, leaving seven distinct parts among twelve strides. At $N=30$, the same prime has $R=\{2\}$, so two pairs merge and six parts remain. At $N=24$, the exceptional prime 2 belongs to its own requirement set and all four supports remain distinct.

```sh
python3 -m library.sequence.primitive_part 60 --count-stride-parts
```

This prints `7`. The calculator factors the target and uses the formula directly. [Calculator](../library/sequence/primitive_part.py) · [Regression against direct values](../tests/test_primitive_part.py)

### Which strides give the same primitive part?

Fix a target index $N$ and a reference stride $s\mid N$. Write $n=N/s$. To find all the strides having the same primitive part as $s$, factor $N=\prod_p p^{e_p}$. For each prime choose the exponent of $p$ in the **sample position**. The stride is $N$ divided by the resulting position.

| Condition at $p$ | Allowed position exponents | Number of choices |
|---|---|---:|
| $p$ is the exceptional prime and its requirements are met independently of $p$ | $0,\ldots,e_p$ | $e_p+1$ |
| Otherwise, $p\mid n$ | $1,\ldots,e_p$ | $e_p$ |
| Otherwise, $p\nmid n$ | $0$ | 1 |

The requirements are given in the preceding table. Independence means that $p$ itself is absent from the requirement set. For instance, at $N=24$ the exceptional prime is 2 and its requirements include 2. Its presence therefore stays fixed. The theorem `sampled_sieve_one_cut_eq` identifies the ordinary prime factors that must agree. The theorem `cut_class_flexible` identifies exactly when the exceptional prime can be added or removed while preserving the part.

The product of the numbers in the last column is the size of the class. Unique prime factorization identifies each selection with one divisor of $N$. The four versions of `stride_box_count` compute the size of this product of exponent intervals. To address its members by rank, subtract the lower endpoint of each interval. The resulting digits have radices equal to the interval widths, in increasing order of prime, with the smallest prime varying fastest. The two inverse theorems `stride_rank_unrank` and `stride_unrank_rank` verify the correspondence between legal digit vectors and ranks from zero up to the class size minus one. [Compare the formal proofs](../library/THEOREMS.md#sequence)

At $N=60=2^2\cdot3\cdot5$ and reference stride 10, the position is 6. The exponent of 2 can be 1 or 2, the exponent of 3 must be 1, and the exponent of 5 can be 0 or 1. The four positions in rank order are 6, 12, 30, 60. The corresponding strides are **10, 5, 2, 1**. Each gives primitive part 2521.

```sh
python3 -m library.sequence.primitive_part 60 --stride-class-size 10
python3 -m library.sequence.primitive_part 60 --stride-at-rank 10 1
python3 -m library.sequence.primitive_part 60 --stride-class-rank 10 5
```

The commands return 4, 5, and 1. At $N=1$ the product is empty and the single stride is 1 at rank zero. All three operations use only the factorization of the target and the exponents in the relevant positions. [Calculator](../library/sequence/primitive_part.py) · [Executable checks](../tests/test_primitive_part.py)

### How often do independently chosen strides agree?

Fix $N>0$ and choose each stride uniformly from the positive divisors of $N$. Group the strides by their primitive part at $F_N$. If a class contains $w$ strides, it gives $w^k$ ordered choices of $k$ strides with replacement. For $k\geq 1$, the number of matching tuples is therefore $M_k=\sum w^k$, summed over classes. At order zero this same sum counts classes. $M_1$ is the number of divisor strides, $\tau(N)$.

Write $N=\prod p^{e_p}$. If different prime supports give different parts, then $M_k=B_k=\prod_{p\mid N}(1+e_p^k)$. Indeed, an absent prime contributes one choice for its exponents in the tuple. A present prime contributes $e_p$ choices at each of the $k$ positions.

When an exceptional prime $q$ can be marked without being present, let $R$ be its required primes from the preceding classification. The supports merge only when all of $R$ are present. Put

$$W_k=\prod_{p\in R}e_p^k\;\prod_{p\mid N,\ p\notin R\cup\{q\}}(1+e_p^k).$$

The two separate classes contribute the factor $1+e_q^k$ on those supports. Their union contributes $(1+e_q)^k$. Thus

$$M_k=B_k+\big((1+e_q)^k-1-e_q^k\big)W_k.$$

Use $M_k=B_k$ when there is no exceptional prime or $q\in R$. The correction is negative at order zero, zero at order one, and $2e_q W_2$ at order two. `stride_weights_box_sizes` identifies the class sizes with the numbers of exponent vectors in the stride intervals. `stride_moment_join` and `stride_class_moments` prove the formula, and `stride_pair_collisions` gives its order-two specialization. [All four source proofs](../library/THEOREMS.md#sequence)

At $N=60$, the seven class sizes are $4,2,2,1,1,1,1$. They give 28 matching ordered pairs out of $12^2=144$, for probability $7/36$. If the two strides must differ, remove the twelve identical-stride pairs from numerator and denominator. The probability becomes $16/132=4/33$. In general the two probabilities are $M_2/\tau(N)^2$ and $(M_2-\tau(N))/(\tau(N)(\tau(N)-1))$. The second requires $N>1$. The theorem `stride_distinct_pairs` accounts for the diagonal by summing $w(w-1)$ over classes.

```sh
python3 -m library.sequence.primitive_part 60 --stride-match-probability
python3 -m library.sequence.primitive_part 60 --stride-match-probability without-replacement
python3 -m library.sequence.primitive_part 60 --stride-moment 3
```

The commands return `7/36`, `4/33`, and `84`. The last value counts ordered triples, including repeated strides. [Calculator](../library/sequence/primitive_part.py) · [Regression against directly computed primitive parts](../tests/test_primitive_part.py)

### Which strides realize a proposed primitive part?

Fix a positive index $N$. For each divisor stride $s$ of $N$, let $P_N(s)$ be the product of the prime powers in $F_N$ whose primes have not appeared in any earlier positive sample $F_s,F_{2s},\ldots,F_{N-s}$. Given a positive integer $d$, we can find every stride for which $d\mid P_N(s)$ and decide whether any stride gives $P_N(s)=d$.

First check $d\mid F_N$. If it fails, neither condition can hold. Otherwise factor the target $N$. For each prime $q\mid N$, mark $q$ when $\gcd(d,F_{N/q})>1$. Form the product

$$b=\prod_{q\ \mathrm{marked}} q^{\nu_q(N)}.$$

Use 1 for the empty product. Then **$d\mid P_N(s)$ exactly when $b\mid s$**, among strides dividing $N$. Indeed, the sampled sieve tests the cofactor $F_{N/q}$ for every prime $q$ dividing the sample position $N/s$. For $d$ to survive, none of the marked primes may divide $N/s$. This puts the entire power of each marked prime into $s$. The calculator evaluates the needed Fibonacci residues by fast doubling modulo $d$.

The least qualifying stride is $b$. Also, $P_N(b)$ divides every other qualifying part, because increasing a stride by divisibility removes earlier samples. Consequently **some stride gives exactly $d$ if and only if $P_N(b)=d$**. A single part evaluation settles equality. The theorems `sampled_sieve_inverse_stride`, `sampled_sieve_stride_monotone` and `sampled_sieve_inverse_image` give the three steps. [Four-prover source comparison](../library/THEOREMS.md#sequence)

At $N=60$ and $d=3$, the marked primes are 3 and 5, giving $b=15$. Among divisors of 60, exactly 15, 30 and 60 qualify. At strides 15 and 30 the part is 930249. At stride 60 it is $F_{60}=1548008755920$. Thus 930249 occurs as a part and 3 occurs only as a divisor.

```sh
python3 -m library.sequence.primitive_part 60 --stride-containing 3
python3 -m library.sequence.primitive_part 60 --stride-giving 3
python3 -m library.sequence.primitive_part 60 --stride-giving 930249
```

The commands return `15`, `No stride has this primitive part.`, and `15`. Once an exact witness is known, the [stride class calculator](#which-strides-give-the-same-primitive-part) recovers every exact witness. For 930249, `--stride-class-size 15` returns 2, and ranks 0 and 1 give strides 30 and 15. [Calculator](../library/sequence/primitive_part.py) · [Direct checks](../tests/test_primitive_part.py)

### Which strides satisfy several divisibility conditions?

Take positive integers in two lists. Every required integer must divide the primitive part. Each forbidden integer must fail to divide it. In particular, forbidding 6 allows a part divisible by 2 or by 3 individually.

For a divisor $d$ of $F_N$, write $b_d$ for its least stride from the preceding theorem. A required value outside the divisors of $F_N$ makes the query impossible. A forbidden value outside those divisors imposes no restriction. Form $B=\operatorname{lcm}_{d\ \mathrm{required}} b_d$, with $B=1$ for an empty list. A stride $s\mid N$ qualifies exactly when $B\mid s$ and no $b_f$ for a forbidden divisor $f\mid F_N$ divides $s$. In particular:

- If any such $b_f$ divides $B$, **no stride works**. Every stride meeting the requirements is a multiple of $B$, so it also admits $f$.
- Otherwise **$B$ is the least qualifying stride**. It divides every other solution.

The proof applies to lists of any finite length, including empty lists and repeated values. The calculator uses modular Fibonacci evaluations for the individual requirements and exclusions. It can answer even when the full Fibonacci number is too large to construct. [Four proofs of each theorem](../library/THEOREMS.md#sequence)

At $N=60$, the least strides for 2, 3, and 5 are 20, 15, and 12. Either 2 or 3 can occur while 5 is excluded. Requiring both forces a multiple of $\operatorname{lcm}(20,15)=60$. Since $12\mid60$, that forces 5 as well. In the calculator a positive argument requires a divisor and a negative argument excludes its magnitude.

```sh
python3 -m library.sequence.primitive_part 60 --stride-filter 2 -5
python3 -m library.sequence.primitive_part 60 --stride-filter 3 -5
python3 -m library.sequence.primitive_part 60 --stride-filter 2 3 -5
```

The first two return 20 and 15. The third returns `No stride satisfies all divisor conditions.` [Calculator](../library/sequence/primitive_part.py) · [Independent earlier-term checks](../tests/test_primitive_part.py)

### How many strides satisfy the divisor conditions?

Fix $N>0$. Let $B$ be the least common multiple of the required strides, and let $G$ list the least strides for forbidden divisors that actually divide $F_N$. A required integer outside the divisors of $F_N$ gives count zero. Otherwise count divisors $s$ of $N$ for which $B\mid s$ and no member of $G$ divides $s$.

Write $C(b,G)$ for this count with required stride $b$. For $b\mid N$,

$$C(b,[]) = \tau(N/b),\qquad
C(b,g::G) = C(b,G)-C(\operatorname{lcm}(b,g),G).$$

Here $\tau(m)$ counts the positive divisors of $m$. The first formula pairs each qualifying stride $s=bk$ with the unique divisor $k$ of $N/b$. For the second, start with the strides that already avoid $G$. The ones also divisible by $g$ are exactly those divisible by $\operatorname{lcm}(b,g)$. Both terms use the same remaining exclusions, so a stride violating two conditions is subtracted exactly once overall. The proof allows repeated exclusions. The calculator combines equal lcm terms by adding their signed coefficients.

At $N=60$ there are 12 divisor strides. To exclude both 2 and 3 from the primitive part, remove the two multiples of 20 and the three multiples of 15. Their overlap consists of stride 60 alone, giving $12-2-3+1=8$. Excluding 6 as well gives the same eight strides. The two commands below each return 8.

```sh
python3 -m library.sequence.primitive_part 60 --count-stride-filter -2 -3
python3 -m library.sequence.primitive_part 60 --count-stride-filter -2 -3 -6
```

At $N=60(7\cdot11\cdot13\cdot17\cdot19)^{100}$ there are $12\cdot101^5=126121206012$ divisor strides. The first ordinary Fibonacci indices hit by 2, 3 and 5 are 3, 4 and 5. Their least strides at this target are $N/3,N/4,N/5$, so exactly five strides admit at least one of those primes: $N,N/2,N/3,N/4,N/5$. The calculator returns **126121206007** for the number avoiding all three.

The four proofs of `mixed_stride_exclusions` translate the original divisibility conditions into forbidden strides. `stride_tally_split` proves the disjoint partition for an arbitrary list of candidates, `stride_exclusion_count` derives the counting recurrence, and `stride_divisor_quotient` proves the unique-quotient correspondence for its initial value. [Four-prover index](../library/THEOREMS.md#sequence) · [Calculator](../library/sequence/primitive_part.py) · [Regression against earlier Fibonacci samples](../tests/test_primitive_part.py)

### Rational bounds for the Binet correction

Let $\alpha=(1+\sqrt5)/2$. The small positive quantity in the $k$th Binet correction is $r_k=\alpha^{-2k}$. It is the smaller root of $P_k(X)=X^2-L_{2k}X+1$, since $L_{2k}=\alpha^{2k}+\alpha^{-2k}$. Two Fibonacci numbers suffice to bracket this root using integers. Put $f=F_{2k}$, $g=F_{2k+1}$, $B=f+2g$, and $C=2f+3g$. The four proofs of `binet_root_bracket` establish

\[
 C^2 P_k(3/C)= f^2,\qquad B^2 P_k(2/B)=-f^2,\qquad 2C-3B=f.
\]

For $k>0$ the endpoints are positive and ordered, and the polynomial changes from positive to negative between them. This puts the smaller root strictly between $3/C$ and $2/B$. At $k=1$ the polynomial is $X^2-3X+1$. It takes the values $1/64$ at $3/8$ and $-1/25$ at $2/5$.

Writing $B_k$ for $B$, the identity $2B_{k+1}=5B_k+F_{2k}$ gives $2/B_k\le(2/5)^k$. Suppose positive rational factors $c_k$ satisfy $|c_k-1|\le2/B_k$. For each $1\le k\le n$, choose $c_k$ or its reciprocal. Factors can be omitted by setting $c_k=1$. All four provers establish the following lower bound by clearing denominators in the natural numbers.

\[
 \prod_{k=1}^n c_k^{\,\pm1}\ \ge\ \frac{5^n+2\cdot 2^n}{3\cdot 5^n}.
\]

| Shared declaration | Result |
|---|---|
| `binet_root_bracket` | Both polynomial residuals and the exact difference of the cross-multiplied endpoints. |
| `binet_denominator_step`, `binet_denominator_growth` | The recurrence for $B_k$ and the geometric bound for its reciprocal. |
| `geometric_product_floor`, `signed_correction_product_floor` | The finite product estimate from one-sided bounds and from two-sided bounds with arbitrary reciprocals. |
| `binet_correction_product_floor` | The finite product estimate using the Fibonacci denominator $B_k$ at each index. |

The calculator applies the root brackets to the signed cofactor list for $n>1$. At odd $k$ it brackets $1+r_k$, and at even $k$ it brackets $1-r_k$. When Möbius inversion calls for a reciprocal, it swaps the endpoints before dividing. The result encloses the lcm factor $Q_n$ divided by $\alpha^{\varphi(n)}$. At $n=2$, this quantity is $1/\alpha$.

```console
$ python3 -m library.sequence.primitive_part 2 --binet-bounds
55/91 <= Q_n / phi^totient(n) <= 48/77
```

The calculator uses exact fractions. Its tests compare both endpoints with the independently computed lcm factor and golden power for $2\le n\le384$, using integer sign checks and squaring. The formal identification of the full signed product with $Q_n/\alpha^{\varphi(n)}$ is available in all four provers. [Four-prover declarations](../library/THEOREMS.md#sequence)

### The totient bound in four provers

Euler’s totient $\varphi(m)$ counts integers from 1 through $m$ that are coprime to $m$. For any prime $p$, multiplying $m$ by $p$ multiplies its totient by $p$ if $p\mid m$ and by $p-1$ otherwise. For example, $\varphi(54)=18$. Introducing the prime 5 gives $\varphi(270)=4\cdot18=72$. Multiplying by 5 again gives $\varphi(1350)=5\cdot72=360$.

The Rocq and Isabelle proofs count $p$ consecutive blocks of length $m$. If $p$ already divides $m$, each block contributes $\varphi(m)$ units. If $p$ is new, the excluded multiples of $p$ correspond exactly to the $\varphi(m)$ units in a single block. This gives the prime multiplication rule directly from the definition.

For $n>256$, put $k=\varphi(n)$. All four provers certify $n^2\le8k^3$, $20\le k$, $n\le k^2$, and the integer inequality $6n\,2^k<3^k$. Dividing gives $2n<(3/2)^k/3$. In all four unrestricted proofs, the Binet estimate for the cofactor quotient then puts that quotient above $2n$, which forces a primitive prime.

| Declaration | Domain and result |
|---|---|
| `totient_prime_step` | The prime multiplication rule for all $m\ge0$, with $\varphi(0)=0$. |
| `totient_cubic_bound` | The cubic inequality for every natural $n$. |
| `totient_growth_cutoff` | Both lower bounds on $k$ for $n>256$. |
| `totient_exponential_threshold` | The strict exponential inequality over integers for $n>256$. |

[Four-prover source comparison](../library/THEOREMS.md#sequence)

## Primitive prime divisors of Lucas numbers

At a positive index $n$, a prime is primitive if it divides $L_n$ and no earlier Lucas term in the chosen list. Both common choices of starting index give a complete exception list.

| Earlier terms considered | Positive indices with no primitive prime | Primitive part of $L_3=4$ |
|---|---|---|
| $L_0,L_1,\ldots,L_{n-1}$, starting with 2 | 1, 3, 6 | 1 |
| $L_1,\ldots,L_{n-1}$, starting with 1 | 1, 6 | 4 |

To see why the Fibonacci theorem applies, write $r$ for the first positive index with $p\mid F_r$. For an odd prime, $p\mid L_m$ exactly when $r\mid 2m$ and $r\nmid m$. This follows from $F_{2m}=F_mL_m$ and $\gcd(F_m,L_m)\mid 2$. When a Lucas hit exists, $r$ must be even and its first Lucas hit is at $r/2$. With $L_0$ included, this gives an equivalence for every prime and every positive $n$. With $L_0$ omitted, the prime 2 first appears at $L_3$. The Fibonacci exceptions at even indices 2, 6 and 12 therefore determine the Lucas exceptions in the table.

The same transfer preserves multiplicities. To compute the product of all primitive prime powers in $L_n$, run the Fibonacci primitive-part algorithm at $2n$. The only adjustment for the positive-index convention is the value 4 at index 3. For example, $L_{12}=322=2\cdot7\cdot23$. The primes 2 and 7 already divide $L_3$ and $L_4$, respectively. The primitive part is 23.

```sh
python3 -m library.sequence.primitive_part 12 --lucas
python3 -m library.sequence.primitive_part 3 --lucas-positive
```

Lean, Rocq, Isabelle and HOL Light prove `lucas_hit_from_rank`, `lucas_primitive_rank`, `lucas_positive_primitive_rank`, `lucas_primitive_part_divides` and `lucas_primitive_prime_powers`. All four systems also derive the two unrestricted exception lists in `lucas_primitive_iff` and `lucas_positive_primitive_iff`. [Sources by prover](../library/THEOREMS.md#sequence) · [Calculator](../library/sequence/primitive_part.py)

## Which terms does a Lucas number divide?

The index gives a complete test for divisibility by Lₙ. For example, L₄=7 divides F₈=21, F₁₆=987 and every Fibonacci number whose index is a multiple of 8. Among Lucas numbers it divides L₄=7, L₁₂=322 and L₂₀=15127. It misses L₈=47 and L₁₆=2207. The same two patterns hold for every n ≥ 2.

| Divisor | When it divides Fₘ | When it divides Lₘ |
|---|---|---|
| L₀=2 | 3 divides m | 3 divides m |
| L₁=1 | Every m | Every m |
| Lₙ for n ≥ 2 | 2n divides m | m is an odd multiple of n |

The table includes m=0. Every Lucas number divides F₀=0. The only Lucas numbers dividing L₀=2 are L₀ and L₁.

**Why the first Fibonacci hit is exactly 2n.** Doubling gives F₂ₙ=FₙLₙ. If Lₙ also divided an earlier Fₖ with 0<k<2n, then it would divide gcd(F₂ₙ,Fₖ)=F(g), where g=gcd(2n,k). This g is a proper positive divisor of 2n, so g≤n. That makes 0<F(g)≤Fₙ<Lₙ, an impossibility. The library’s rank theorem now gives all Fibonacci hits.

**Why the Lucas hits have odd quotients.** The addition formula advances a Lucas hit by 2n, starting from Lₙ itself. Conversely, if Lₙ divides Lₘ, it divides F₂ₘ=FₘLₘ, so n divides m. An even quotient would put Lₙ in both Fₘ and Lₘ. Their gcd is exactly 2 when 3 divides m and 1 otherwise, while Lₙ≥3 for n≥2.

| Declarations | What they prove |
|---|---|
| `fib_double_lucas`, `lucas_index_rank`, `lucas_dvd_fib_iff` | Factor the doubled Fibonacci term, prove the least positive hit and characterize every hit for n≥2. |
| `divisor_shift`, `lucas_odd_multiple`, `lucas_dvd_lucas_iff` | Propagate zeros in an additive sequence and identify exactly the Lucas indices hit by Lₙ for n≥2. |
| `fib_lucas_gcd`, `lucas_even_iff`, `fib_lucas_gcd_exact` | Reduce gcd(Fₘ,Lₘ) to gcd(Fₘ,2), identify even Lucas terms and evaluate the gcd. |
| `two_lucas_hits` | For a,b≥2, Lₐ and Lᵦ both divide Fₘ exactly when lcm(2a,2b) divides m. |
| `lucas_dvd_fib_all`, `lucas_dvd_lucas_all` | Prove the complete tests in the table, including both exceptional divisor indices. |

All four provers check these declarations. HOL Light proves the index-gcd identity it uses by reducing pairs of indices with the addition formula. [Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/sequence/summary.json)

## Which indices can give prime terms?

| If the term is prime | Its index must satisfy | Examples |
|---|---|---|
| Fibonacci Fₙ | n is prime or n=4. | F₄=3 accounts for the exception. The prime index 19 gives F₁₉=4181=37·113. |
| Lucas Lₙ | n=0, n is prime, or n is a power of two. | L₀=2 and L₈=47 are prime. The prime index 23 gives L₂₃=64079=139·461. |

These are necessary conditions. The composite examples explain why a surviving index still needs a primality test.

**Fibonacci factors.** If n=ab with a≥3 and b≥2, then Fₐ divides Fₙ. Growth gives 2≤Fₐ<Fₙ, so the quotient is also at least 2. For example, 12=3·4 gives F₁₂=F₃·72=144. Every composite index is a product of two factors at least 2. Unless both factors are 2, one is at least 3 and supplies this factorization.

**Lucas factors.** If n=a(2k+1) with a≥2 and k≥1, then Lₐ divides Lₙ and 2≤Lₐ<Lₙ. For example, 12=4·3 gives L₁₂=L₄·46=322. To find an odd cofactor, write a positive index as a power of two times its odd part. An even index with odd part larger than 1 has the required factorization. At an odd composite index both factors in any nontrivial factorization are odd. This accounts for the three cases in the Lucas row.

| Declarations | What they prove |
|---|---|
| `fib_factor_witness`, `lucas_factor_witness` | Give a sequence term that divides the target and prove the existence of an integer cofactor at least 2. |
| `fib_prime_index`, `lucas_prime_index` | Restrict the index whenever the term itself is prime. Both statements include index zero. |
| `odd_cofactor_sieve` | An integer n≥2 with no factorization n=a(2k+1) for a≥2 and k≥1 is prime or a power of two. |
| `prime_index_examples` | Check the two prime terms and both composite factorizations in the table. |

Lean and HOL Light use their natural-number primality predicates. Rocq and Isabelle express primality as being greater than 1 with no positive divisors besides 1 and the number itself. [Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/sequence/summary.json)

## Prime divisors at powers of two

Start with F₁=1 and double the index. Each doubling contributes one Lucas factor because F₂ₙ=FₙLₙ. For every k≥0 this gives the product formula $F_{2^k}=\prod_{j=0}^{k-1}L_{2^j}$, with empty product 1. For example, F₁₆=L₁·L₂·L₄·L₈=1·3·7·47=987.

Why can no prime occur in two of these factors? For i<j, the product identity puts L(2ⁱ) inside F(2ʲ) as a divisor. The earlier gcd formula gives gcd(F(2ʲ),L(2ʲ))=1 because 3 never divides 2ʲ. Hence L(2ⁱ) and L(2ʲ) are coprime. For j≥1 the Lucas term exceeds 1, so each such index contributes a prime divisor absent at every earlier power of two.

| Declaration | Result |
|---|---|
| `fib_dyadic_product` | Factors F(2ᵏ) into all k preceding Lucas terms at power-of-two indices. |
| `lucas_dyadic_coprime` | Proves gcd(L(2ⁱ),L(2ʲ))=1 for i<j, including i=0. |
| `lucas_dyadic_new_prime` | For each j≥1 supplies a prime dividing L(2ʲ) that divides no L(2ⁱ) with i<j. |
| `lucas_dyadic_primes_unbounded` | For every bound B there is a prime p>B dividing some L(2ʲ). |

The unboundedness statement concerns prime **divisors**. A single term can supply several. For instance, L₃₂=4,870,847=1,087·4,481. The Rocq proof builds a list of distinct divisors and compares its length with the proposed bound. [Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/sequence/summary.json)

## Where a divisor first appears

The **rank of apparition** of d is the least positive index r such that d divides Fᵣ. For a prime p and k≥0, two Fibonacci terms suffice to certify the rank pᵏ⁺¹. Check that d divides F(pᵏ⁺¹) and that d does not divide F(pᵏ). For example, 25 divides F₂₅=75,025 and does not divide F₅=5. This proves that the first Fibonacci multiple of 25 is F₂₅. The same test gives rank 9 for 17 because F₉=34 and F₃=2.

The proof uses strong divisibility. If d also divides Fₘ, then it divides the Fibonacci term at gcd(m,pᵏ⁺¹). Every proper divisor of pᵏ⁺¹ divides pᵏ. At such an index, d would already divide F(pᵏ), contradicting the second check. Therefore pᵏ⁺¹ divides m. The test applies to any natural d satisfying the two checks, including composite d.

Take n=2ʲ and any divisor d>1 of Lₙ. The doubling identity puts d in F₂ₙ, while gcd(Fₙ,Lₙ)=1 excludes it from Fₙ. Its rank is exactly 2n. This also determines the shared factors at every Fibonacci and Lucas index.

| Sequence | Exactly when d divides the term | gcd with Lₙ at other indices |
|---|---|---|
| Fₘ | m is a multiple of 2n. | 1 |
| Lₘ | m is an odd multiple of n. | 1 |

At the indices in the middle column, the gcd is the full Lₙ. To see the Lucas criterion, suppose d divides Lₘ. Doubling gives d dividing F₂ₘ, so 2n divides 2m and n divides m. If 2n also divided m, then d would divide both Fₘ and Lₘ. Their gcd divides 2, but Lₙ is odd, so this is impossible for d>1. Conversely, Lₙ divides Lₘ at every odd multiple of n.

For example, L₃₂=4,870,847=1,087·4,481. Both displayed factors and their product occur in the Fibonacci sequence exactly at indices 0,64,128,… and in the Lucas sequence exactly at 32,96,160,… . Index 0 is included in the Fibonacci divisibility test because F₀=0. The first **positive** Fibonacci hit is at 64.

| Declarations | What they prove |
|---|---|
| `prime_power_rank_iff` | Characterizes rank pᵏ⁺¹ by the two divisibility checks for any prime p. |
| `dyadic_divisor_rank`, `dyadic_divisor_hits` | Give the first positive Fibonacci hit and all Fibonacci hits for each d>1 dividing L(2ʲ). |
| `dyadic_prime_rank_exists` | At every j≥1, at least one prime divisor has rank 2ʲ⁺¹. |
| `dyadic_lucas_hits` | Gives every Lucas hit for the same divisor d. |
| `dyadic_fib_gcd`, `dyadic_lucas_gcd` | Compute both gcds, including j=0 and m=0. |

[Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/sequence/summary.json)

## Fibonacci periods modulo Lucas numbers

The Fibonacci period modulo d is the least positive t for which the consecutive residues of Fₜ and Fₜ₊₁ return to the starting pair (0 mod d, 1 mod d). The second entry matters. Modulo 7, for example, the pair at index 8 is (0,6). This reverses the signs of the starting pair. At index 16 it returns to (0,1).

| Modulus | Least Fibonacci period | Example |
|---|---:|---|
| L₀=2 | 3 | The residues repeat as 0,1,1. |
| L₁=1 | 1 | The only residue is 0. |
| Lₙ with odd n≥3 | 2n | L₅=11 gives period 10. |
| Lₙ with even n≥2 | 4n | L₄=7 gives period 16. |
| Any d>1 dividing Lₙ with n=2ʲ and j≥1 | 4n | 1,087 and 4,481 both give period 128, as does their product L₃₂. |

**Why parity decides the period.** For n≥2 the first positive Fibonacci multiple of Lₙ occurs at r=2n. Signed doubling gives the integer identity $L_n F_{n+1}=F_{2n+1}+(-1)^n$. At an odd index this makes the residue of Fᵣ₊₁ equal to 1. At an even index it makes the residue equal to −1. In the latter case the recurrence gives $F_{r+s}\equiv -F_s\pmod{L_n}$ for every s. Two such shifts restore the starting pair. Every return index must be a multiple of r, and −1 differs from 1 modulo Lₙ≥3, so the first return is exactly 2r.

For d>1 dividing L(2ʲ), the previous section gives the same first zero r=2ʲ⁺¹ for each divisor. The signed doubling identity also holds modulo d. These divisors are odd, so d≥3 and the sign reversal again forces a second shift. This explains why the two factors of L₃₂ have the same period.

| Declarations | Result |
|---|---|
| `lucas_signed_double`, `dyadic_negative_multiplier` | Give both signs of the integer identity and its divisibility consequence for power-of-two indices. |
| `fib_sign_reversal` | Extends a return to (0,−1) to a sign reversal at every subsequent index. |
| `positive_rank_period`, `negative_rank_period` | A first zero followed by 1 gives period r. A first zero followed by −1 modulo d>2 gives period 2r. |
| `lucas_modulus_period`, `lucas_modulus_period_all` | Give the period for n≥2 and the complete formula including n=0 and n=1. |
| `dyadic_divisor_period` | Computes the exact period for every nontrivial divisor at a power-of-two index. |
| `fib_return_shift`, `fib_period_test` | A return reproduces every subsequent residue. A pair returns exactly at the multiples of its least period. |

[Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/sequence/summary.json)

## Fibonacci periods modulo Fibonacci numbers

For a positive Fibonacci modulus Fₙ, the index n determines how long the pair of consecutive residues takes to repeat.

| Index | Modulus | Least period | Example |
|---|---|---:|---|
| n=1 or 2 | 1 | 1 | The starting pair modulo 1 is (0,0). |
| n=3 | 2 | 3 | The pairs are (0,1), (1,1), (1,0), then (0,1). |
| Even n≥4 | Fₙ | 2n | F₆=8 gives period 12. |
| Odd n≥5 | Fₙ | 4n | F₇=13 gives period 28. |

At n=0 the library’s divisibility definition requires 0 to divide Fₜ at a positive return time t. Every positive-index Fibonacci number is positive, so this case has no return.

**Why 28 for modulus 13?** The first positive zero occurs at index 7. The pair there is (0,8). At index 14 the pair is (0,12), so shifting by 14 negates every residue modulo 13. Shifting twice gives (0,1) at index 28. The least period divides 28 and must be a multiple of 7. The pairs at 7 and 14 rule out both smaller candidates.

The same calculation works symbolically. At index n≥4 the second residue is Fₙ₋₁, which lies strictly between 1 and Fₙ. At index 2n the signed doubling identity gives second residue 1 for even n and −1 for odd n. This determines which row of the table applies.

| Declaration | What it proves |
|---|---|
| `period_from_return` | Any positive return at time t yields a least period dividing t. |
| `prime_power_period_certificate` | Given first positive zero r and prime p, the least period is r·pᵏ⁺¹ exactly when the pair returns at r·pᵏ⁺¹ and misses at r·pᵏ, for k≥0. |
| `fib_signed_double` | Gives the two natural-number forms of the signed identity F₂ₙ₊₁ = FₙLₙ₊₁ + (−1)ⁿ. |
| `fib_first_hit_successor` | Computes Fₙ₊₁ modulo Fₙ for n≥4 and proves the bounds on its residue. |
| `double_sign_return` | For modulus d>2, a pair (0,−1) at time t gives a return at 2t and rules out a return at t. |
| `fib_modulus_period`, `fib_modulus_period_all` | Give the parity formula from index 4 and the full classification for arbitrary indices and proposed periods. |

The certificate applies to other moduli too. If the pair returns at r·pᵏ⁺¹, its least period is a multiple of r and a divisor of r·pᵏ⁺¹. It therefore has the form r·pʲ. Any smaller choice divides r·pᵏ and would force a return there. This is why one failed return suffices.

[Lean](../library/sequence/Lean/Example.lean) · [Rocq](../library/sequence/Rocq/Example.v) · [Isabelle](../library/sequence/Isabelle/Example.thy) · [HOL Light](../library/sequence/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/sequence/summary.json)

## Determinants and Cassini’s identity

Suppose integer sequences u and v both satisfy u(n+2) = p·u(n+1) + q·u(n), with the same p and q. Define D(n) = u(n)v(n+1) − u(n+1)v(n). Substitute the recurrence into D(n+1). The two terms containing p cancel, leaving −q·D(n). Thus D(n+k) = (−q)ᵏD(n), including q=0 and k=0.

| Declarations | What to use them for |
|---|---|
| `det_step`, `det_shift`, `det_initial`, `det_zero_persists` | Compute a determinant anywhere from a known value. A zero determinant stays zero at later indices. |
| `cassini_general`, `quadratic_invariant` | Take v to be u shifted by one, then express the result using two consecutive terms and the recurrence coefficients. |
| `seq_follows`, `fib_cassini`, `lucas_cassini` | Specialize to Fibonacci and Lucas seeds. Their initial Cassini determinants are −1 and 5, respectively. |
| `fib_lucas_det`, `docagne` | Compare Fibonacci with Lucas or compare two shifts of Fibonacci. The latter gives F(m+n)F(n+1) − F(m+n+1)F(n) = (−1)ⁿF(m). |
| `det_gap`, `vajda`, `catalan` | Widen the determinant gap from one step to r steps. Vajda gives F(n+i)F(n+j) − F(n)F(n+i+j) = (−1)ⁿF(i)F(j). Setting i=j gives Catalan. |

With m=3 and n=4, d’Ocagne’s identity reads 13×5 − 21×3 = 2. Catalan at n=4 and r=3 gives 13² − 3×55 = 2². [Lean](../library/determinants/Lean/Example.lean) · [Rocq](../library/determinants/Rocq/Example.v) · [Isabelle](../library/determinants/Isabelle/Example.thy) · [HOL Light](../library/determinants/HOLLight/Example.ml)

### Vajda’s identity for any integer recurrence

Let $u_{n+2}=p u_{n+1}+q u_n$, where both coefficients and both starting values are integers. Let $U$ follow the same recurrence from $U_0=0$ and $U_1=1$. For all nonnegative $n,i,j$, the theorem `recurrence_vajda` gives

$$
u_{n+i}u_{n+j}-u_nu_{n+i+j}
= (-q)^n U_i U_j (u_1^2-u_0u_2).
$$

The initial factor is $1$ for Fibonacci and $-5$ for Lucas. For a different recurrence, take $p=2$, $q=3$, and start at $2,1$. The next three terms are $8,19,62$. With $n=i=1$ and $j=2$, the left side is $8\cdot19-1\cdot62=90$. The right side is $(-3)\cdot1\cdot2\cdot(1-2\cdot8)=90$.

The proof of `general_gap` shows that widening the gap to $j$ multiplies an adjacent determinant by $U_j$. The theorem `shifted_minor` applies this rule to two independently seeded sequences with a relative shift. Applying it to two copies of $u$ gives the displayed identity. Setting $i=j$ gives `recurrence_catalan`. [Four-prover source comparison](../library/THEOREMS.md#determinants)

## Minimum denominators between Fibonacci fractions

What is the smallest positive denominator of a fraction strictly between 8/5 and 13/8? If 8/5 < p/q < 13/8, the integers u = 13q − 8p and v = 5p − 8q are both positive. Since 5×13 − 8×8 = 1, expanding gives q = 5u + 8v and p = 8u + 13v. Thus q ≥ 13. Equality forces u = v = 1, giving **21/13**. This argument includes fractions written in unreduced form.

For consecutive Fibonacci ratios F(n+2)/F(n+1) and F(n+3)/F(n+2), Cassini gives the signed determinant (−1)ⁿ. The endpoints alternate order. In either order, a fraction with positive denominator at most C lies strictly between them exactly when C ≥ F(n+3). At that first denominator the numerator must be F(n+4). Adding the two numerators and the two denominators produces that fraction, called the *mediant*.

| Declarations | What they establish |
|---|---|
| `neighbor_coordinates`, `neighbor_inverse`, `interval_parameterization` | With determinant +1, recover the unique integer coordinates u and v from cross-products. Both coordinates are positive exactly in the open interval. |
| `mediant_children`, `mediant_compare` | Splitting at the mediant preserves the signed determinant on each side. Subtracting the two coordinates compares a fraction with the mediant. |
| `neighbor_minimum`, `unsigned_minimum` | For neighbors a/b and c/d with positive denominators and unit determinant, every interior fraction has denominator at least b+d. Equality forces numerator a+c. |
| `fib_fraction_unit`, `fib_mediant_inside` | Compute the signed determinant of the Fibonacci endpoints and place the next Fibonacci ratio strictly between them. |
| `fib_fraction_minimum`, `fib_fraction_threshold` | Identify the unique numerator at the first denominator and decide existence under any integer denominator cap. |

For ordered neighbors a/b < c/d with bc−ad=1 and positive denominators, the full set of possible interior denominators is b+d+bi+dj with i,j nonnegative integers. Increasing the smaller of the two contributions once gives the **second distinct denominator**, b+d+min(b,d). Between 8/5 and 13/8 the spectrum is 13+5i+8j. Its first two values are 13 and 18, and the second is attained by (2×8+13)/(2×5+8) = 29/18. For any interior pair, the common divisors of p and q are exactly those of its coordinates u=i+1 and v=j+1. This identifies which representations are in lowest terms. See `denominator_spectrum`, `second_denominator` and `coordinate_divisors`.

[Lean proofs](../library/determinants/Lean/Example.lean) · [Rocq proofs](../library/determinants/Rocq/Example.v) · [Isabelle proofs](../library/determinants/Isabelle/Example.thy) · [HOL Light proofs](../library/determinants/HOLLight/Example.ml)

## Rational bounds from a Pell solution

Suppose d, x and y are positive integers with x²−dy²=1. Then **dy/x < √d < x/y**. Squaring the endpoints verifies both inequalities. Their cross-product difference is x²−dy²=1, so their distance is exactly 1/(xy).

**The unique fraction of smallest positive denominator in this open interval is (dy+x)/(x+y).** To see why, write any interior fraction p/q in integer coordinates. Set u=xq−yp and v=xp−dyq. Both are positive, and expanding with the norm identity gives p=dyu+xv and q=xu+yv. Hence q ≥ x+y, with equality only when u=v=1. Every positive u,v gives an interior pair. Its norm is p²−dq²=v²−du², so these coordinates also identify the pairs satisfying any prescribed norm equation.

For √2, the solution (3,2) gives the interval (4/3, 3/2). Its first interior fraction is **7/5**. Squaring 3+2√2 gives 17+12√2. Both new endpoints lie strictly inside the old interval, and this time the least denominator is 29.

| Pell solution (x,y) | Lower bound | Upper bound | Fraction at the least denominator |
|---|---|---|---|
| (3,2) | 4/3 | 3/2 | 7/5 |
| (17,12) | 24/17 | 17/12 | 41/29 |

| Declarations | What they prove |
|---|---|
| `pell_bracket_errors`, `pell_bracket_norm` | Compute the endpoint determinant and lower endpoint’s squared error after clearing denominators. Changing coordinates preserves the value of the quadratic norm. |
| `pell_bracket_parameterization` | Characterize every integer pair in the interval with any prescribed norm by positive integer coordinates. |
| `pell_bracket_minimum`, `pell_bracket_spectrum` | Prove attainment and uniqueness at denominator x+y. The full set of represented denominators is x+y+xi+yj for nonnegative i,j, allowing unreduced pairs. |
| `pell_bracket_refine` | Squaring the unit gives X=x²+dy² and Y=2xy, again of norm one. Both new endpoints dY/X and X/Y lie strictly inside the original interval. |

Lean, Rocq and Isabelle apply their existing Farey-neighbor results. HOL Light derives the coordinate equations and the denominator bound directly over the integers. The six Pell bracket declarations use the uppercase versions of the names in the table. [Lean](../library/determinants/Lean/Example.lean) · [Rocq](../library/determinants/Rocq/Example.v) · [Isabelle](../library/determinants/Isabelle/Example.thy) · [HOL Light](../library/determinants/HOLLight/Example.ml) · [Four-prover run](../library/evidence/2026-12-03/determinants/summary.json)

## Finding a fraction by its Stern–Brocot path

Start with 1/1 and 2/1. Their mediant is 3/2. Choose the right interval to reach 5/3, then the left to reach 8/5, then the right to reach 13/8. That **right, left, right** sequence is the unique path to 13/8 from those endpoints. Continuing to alternate produces F(n+4)/F(n+3) after n choices, starting at n=0.

The formal search works for any ordered pair of neighbors a/b < c/d with bc−ad=1 and positive denominators. For a reduced interior fraction p/q, compute u=cq−dp and v=bp−aq. When u>v, take the left interval and subtract v from u. When v>u, take the right interval and subtract u from v. Each subtraction reduces the sum of the two positive coordinates. Equality occurs at (1,1), the current mediant. For 13/8 in the interval above, the coordinates go from (3,5) to (3,2), (1,2), and finally (1,1).

| Declarations | What they establish |
|---|---|
| `weights_positive`, `weights_primitive` | Each path gives two positive integer coordinates with greatest common divisor one. |
| `search_weights`, `weights_injective` | Searching the coordinates of a path returns that path with sufficient fuel. Distinct paths have distinct coordinates. |
| `search_reconstruct`, `walk_coordinates` | Search reconstructs any positive primitive pair with at least u+v−1 units of fuel. Walking a path combines the endpoint numerators and denominators using its two coordinates. |
| `fraction_search`, `walk_injective`, `walk_range` | The executable search finds the specified pair. Its path is unique, and the image of all finite paths is exactly the primitive interior pairs. |
| `zigzag_weights`, `zigzag_fractions` | Compute the consecutive Fibonacci coordinates of an alternating path from either direction and its exact fraction when starting to the right between 1/1 and 2/1. |

How large can the denominator get after exactly n choices? With endpoint denominators b and d, the largest is **min(b,d)·F(n+1) + max(b,d)·F(n+2)**. At depth n, each coordinate is at most F(n+2) and their sum is at most F(n+3). An alternating path attains both bounds, assigning the larger coordinate to the larger endpoint denominator. For 8/5 and 13/8, three choices give a maximum of 5×3 + 8×5 = 55. The path right, left, right reaches 89/55. The four declarations are `zigzag_length`, `weights_envelope`, `walk_denominator_bound` and `walk_denominator_maximum`.

[Lean proofs](../library/determinants/Lean/Example.lean) · [Rocq proofs](../library/determinants/Rocq/Example.v) · [Isabelle proofs](../library/determinants/Isabelle/Example.thy) · [HOL Light proofs](../library/determinants/HOLLight/Example.ml)

## Compute with the golden ratio using integer pairs

Represent a+bφ by (a,b). Since φ²=φ+1, the product of (a,b) and (c,d) has coordinates (ac+bd, ad+bc+bd). Conjugation sends (a,b) to (a+b,−b). Multiplying by the conjugate yields the integer norm a²+ab−b². These formulas use exact integer arithmetic for all coefficients, including negative ones.

| Declarations | What to use them for |
|---|---|
| `mul_one`, `mul_comm`, `mul_assoc` | Reorder products and regroup powers. |
| `conj_involution`, `conj_product`, `norm_conjugate`, `norm_product` | Conjugate products, recover an integer norm, and multiply norms. |
| `discriminant`, `trace_square`, `trace_cube` | Obtain trace identities from the two coordinates, including trace(x)² − 4·norm(x) = 5b². |
| `power_add`, `power_double`, `power_odd`, `norm_power` | Combine powers, use even and odd exponent formulas, and compute the norm of a power. |
| `phi_power` | Read off the coordinates of φⁿ⁺¹ as (F(n), F(n+1)). |

For instance, φ³ has coordinates (1,2). Squaring gives (5,8), the coordinates of φ⁶. Its norm is 25+40−64=1. [Lean](../library/golden/Lean/Example.lean) · [Rocq](../library/golden/Rocq/Example.v) · [Isabelle](../library/golden/Isabelle/Example.thy) · [HOL Light](../library/golden/HOLLight/Example.ml)

## Computing Fibonacci numbers from binary digits

To compute F(n) and F(n+1) together, raise φ to the power n. Store each power as two integers. For each binary digit of n, square the preceding power and multiply by φ if the digit is 1. When the result is (a,b), multiplying once more by φ gives (b,a+b), the requested pair. The empty digit list at n=0 yields (0,1).

| Declarations | What they prove |
|---|---|
| `digit_value_bound`, `decode_bits` | A list of k binary digits represents a number below 2ᵏ. Encoding and then decoding a natural number returns the original index. |
| `binary_width` | For a positive index n with k digits, n < 2ᵏ ≤ 2n. This pins down the number of squaring steps. |
| `binary_power_correct`, `fast_power_correct` | Binary powering agrees with ordinary powering for every integer pair (a,b), both on explicit digits and on a natural-number exponent. |
| `fast_fib_pair_correct` | For every index n the executable evaluator returns (F(n), F(n+1)). |
| `fib_hundred` | Evaluating the binary algorithm proves the exact values at indices 100 and 101. |

For n=100, the binary digits are 1100100. The successive exponents are 1, 3, 6, 12, 25, 50 and 100. The seven squarings and three extra multiplications give **F(100) = 354224848179261915075** and **F(101) = 573147844013817084101** after the final coordinate addition. This counts arithmetic operations on pairs whose integer entries grow with the index. [Lean](../library/golden/Lean/Example.lean) · [Rocq](../library/golden/Rocq/Example.v) · [Isabelle](../library/golden/Isabelle/Example.thy) · [HOL Light](../library/golden/HOLLight/Example.ml)

HOL Light names the seven results `GOLD_DIGIT_VALUE_BOUND`, `GOLD_DECODE_BITS`, `GOLD_BINARY_WIDTH`, `GOLD_BINARY_POWER_CORRECT`, `GOLD_FAST_POWER_CORRECT`, `GOLD_FAST_FIB_PAIR_CORRECT` and `GOLD_FIB_HUNDRED`. It also exposes `GOLD_FIB_FROM_BITS` for callers who supply their own digit lists.

## Recognizing a Fibonacci number

For a nonnegative integer x, compute **5x²+4** and **5x²−4**. At least one is an integer square exactly when x is a Fibonacci number. This also recovers the Lucas number at the same index. Every nonnegative solution of y²−5x² = ±4 is a pair (Fₙ,Lₙ), taking x first. The input 1 is the only one that passes both tests. Its witnesses 1 and 3 correspond to F₁ = F₂ = 1 and to the two different Lucas values L₁ and L₂.

| Input | Square evidence | Result |
|---:|---|---|
| 0 | 5·0²+4 = 2² | F₀ = 0 |
| 144 | 5·144²+4 = 103684 = 322² | F₁₂ = 144, L₁₂ = 322 |
| 145 | Both 105121 and 105129 lie strictly between 324² and 325² | 145 is outside the Fibonacci sequence |

**Why the converse works.** Take a nonnegative square witness y. The equation gives y and x the same parity and y ≥ x, so a = (y−x)/2 is a nonnegative integer. The coordinates (a,x) represent a+xφ and have norm 1 or −1. For any such pair (a,b) with b > 0, division by φ gives (b−a,a). Both coordinates stay nonnegative and the integer a+2b drops by b. Thus the descent reaches (1,0), and reversing it shows the starting pair is a power of φ. Its second coordinate is Fₙ and its trace is Lₙ.

| Declarations | What they prove |
|---|---|
| `phi_coefficient`, `phi_norm_sign`, `phi_trace_identity`, `trace_lucas` | The second coordinate of φⁿ is Fₙ, the norm is (−1)ⁿ, and the trace is Lₙ. The discriminant gives Lₙ²−5Fₙ² = 4(−1)ⁿ. |
| `phi_coordinates`, `phi_height_strict`, `golden_descent`, `golden_units` | Nonnegative integer pairs of norm ±1 are exactly the powers of φ, each with a unique exponent. |
| `trace_lift`, `square_witness_classification`, `lucas_fib_classification` | Convert a nonnegative square witness to integer coordinates, recover a power of φ, and identify its Fibonacci and Lucas numbers. |
| `fibonacci_square_test`, `square_tests_overlap` | Characterize Fibonacci membership by the two integer squares and identify precisely when both tests pass. |
| `square_check_spec`, `fibonacci_check_spec`, `square_check_example` | The executable predicates decide integer squares and Fibonacci membership. The checked example accepts 144 and rejects 145. |

The executable Fibonacci predicate accepts integer inputs and returns false on negative numbers. Squares and subtraction use integer arithmetic, so the second candidate at x=0 evaluates to −4. [Lean](../library/golden/Lean/Example.lean) · [Rocq](../library/golden/Rocq/Example.v) · [Isabelle](../library/golden/Isabelle/Example.thy) · [HOL Light](../library/golden/HOLLight/Example.ml)

## Recognizing a Lucas number and recovering its Fibonacci companion

Given an integer $y$, we can decide whether $y=L_n$ for some $n$ and recover $F_n$ using at most one integer square root. Negative inputs are outside the sequence. For $y\ge 0$, divide $y^2$ by five to obtain quotient $q$ and remainder $r$.

| Remainder $r$ | Test | Fibonacci companion on success |
|---|---|---|
| 1 | $q+1$ is a square | $F_n=\sqrt{q+1}$ |
| 4 | $q$ is a square | $F_n=\sqrt q$ |
| 0, 2 or 3 | No Lucas value has this remainder | |

The two cases follow from $L_n^2-5F_n^2=\pm4$. A square in the indicated branch supplies a nonnegative solution of that equation. The golden-unit classification then puts both numbers at the same index. The nonnegative square root determines $F_n$ uniquely. Together $L_n$ and $F_n$ determine the coordinates of $\varphi^n$ as $((L_n-F_n)/2,F_n)$, whose height strictly increases with $n$. Consequently the Lucas index is unique, including at the initial values $L_0=2$ and $L_1=1$.

For $y=123$, division gives $123^2=5\cdot3025+4$. Since $3025=55^2$, the Fibonacci companion is 55. The calculator starts at $((123-55)/2,55)=(34,55)$ and applies the inverse step $(a,b)\mapsto(b-a,a)$ ten times to reach $(1,0)$. It reports $L_{10}=123$ and $F_{10}=55$. For $124$, the remainder is 1 and the candidate $3076$ lies strictly between $55^2$ and $56^2$.

```sh
python3 -m library.golden.lucas_membership 123
```

All four provers check the division criterion (`lucas_companion_test`), uniqueness of the companion and index (`lucas_companion_unique`, `lucas_index_unique`), the executable membership predicate (`lucas_check_spec`), and the evaluations at 123 and 124 (`lucas_check_example`). The Python calculator applies the criterion and counts the descent steps. Its regression tests use direct Fibonacci and Lucas recurrence iteration. [Four-prover source comparison](../library/THEOREMS.md#golden) · [Calculator](../library/golden/lucas_membership.py) · [Regression tests](../tests/test_lucas_membership.py)

## Periods and divisibility

To prove repetition modulo d, track two consecutive residues. Once that pair returns to its initial value, the recurrence determines every later pair. The proof checks the finite return and then uses induction to cover all indices. The periods used below suffice for index reduction.

| Declarations | What to use them for |
|---|---|
| `orbit_add`, `return_shift`, `return_multiple`, `reduce_index` | Turn a return after p steps of any deterministic map into an index-reduction theorem. |
| `residue_orbit`, `fib_pair`, `fib_period` | Connect exact Fibonacci values to modular pair iteration and specialize the return theorem. |
| `fib_mod_two`, `fib_mod_five`, `fib_last_digit` | Reduce the index modulo 3, 20 and 60 for Fibonacci residues modulo 2, 5 and 10 respectively. |
| `fib_even_iff`, `fib_five_iff` | Prove that F(n) is even exactly when 3 divides n, and that 5 divides F(n) exactly when 5 divides n. |
| `bounded_pair_return`, `bounded_index_reduction` | For every positive modulus d and every initial pair, the reduced pair returns within d² steps. For Fibonacci, a return reduces every index to its remainder. |
| `positive_return`, `bounded_first_hit` | There is a positive index r ≤ d² with d dividing F(r), and there is a least such index. |
| `return_iff_multiple`, `bounded_exact_period` | Every return time is a multiple of the first positive return time. This gives an exact period at most d² for each initial pair. |

Why does every pair come back to its *starting* state? There are d² residue pairs, so the first d²+1 observations contain a repetition. The update (a,b) ↦ (b,a+b) is reversible modulo d. Running backwards from the two equal states yields a return to the initial pair. If p is the least positive return time, a return at n also gives a return at n mod p. Minimality forces that remainder to be zero.

The first zero of a single term and the first return of the whole pair can differ. Modulo 5, F(5)=5 is the first positive zero, but the state at index 5 is (0,3). The earlier `fib_mod_five` proof uses the pair return at index 20.


For example, 1,000,001 has remainder 41 modulo 60. Its Fibonacci number has the same last digit as F(41)=165,580,141, namely 1. [Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy)

## Combining exact periods

Fix an initial pair x. Write P(d) for its least positive return time modulo d. The theorem `exact_period_lcm` gives

**P(lcm(a,b)) = lcm(P(a),P(b)).**

To see why, look at a single index n. Both coordinates return to their initial residues modulo lcm(a,b) exactly when they return modulo a and modulo b. The first period therefore divides n and so does the second. Their least common multiple characterizes all such indices. The proof applies even when a and b share factors.

| Declarations | What they establish |
|---|---|
| `return_project`, `return_lcm` | A return projects to every divisor of the modulus. Returning modulo a least common multiple is equivalent to returning modulo both component moduli. |
| `exact_period_unique`, `exact_period_mono`, `exact_period_lcm` | The exact period is unique, respects divisibility between moduli, and preserves their least common multiple. |
| `exact_period_certificate` | Check that p is positive, the pair returns at p and all indices from 1 through p−1 fail to return. The resulting certificate describes all indices. |
| `pisano_two`, `pisano_three`, `pisano_four`, `pisano_five` | For the Fibonacci seed (0,1), finite certificates give exact periods 3, 8, 6 and 20 respectively. |
| `pisano_six`, `pisano_ten`, `pisano_twelve` | Combining certificates gives exact periods 24, 60 and 24 respectively. |

For example, the exact periods modulo 4 and 6 are 6 and 24. Since lcm(4,6)=12, the period modulo 12 is lcm(6,24)=24. For decimal digits, the result at modulus 10 shows that 60 is the *least* period. [Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml)

## Periods for arbitrary seeds

Start with any two natural numbers and form each new term by adding the preceding two. Modulo a positive integer d, a return of the Fibonacci pair (0,1) forces every starting pair to return at the same step. Each seed's least period therefore divides the least Fibonacci period at d.

| Theorem | What it proves |
|---|---|
| `orbit_commutes` | A map that commutes with one recurrence step commutes with any number of steps. |
| `return_advance_iff`, `exact_period_advance` | Advancing the starting pair once preserves all its return times and its exact period. |
| `seed_superposition`, `return_seed_action` | The linear map with columns (a,b) and (b,a+b) commutes with iteration and carries a returning pair to another returning pair. |
| `fib_return_universal`, `universal_return_times` | All seeds return at step n exactly when the Fibonacci seed returns, equivalently when its exact period divides n. |
| `seed_period_divides_pisano` | The exact period of any seed divides the Fibonacci pair's exact period at the same modulus. |
| `lucas_decimal_period` | The Lucas seed (2,1) has exact period 12 modulo 10. |

For example, the Lucas last digits run **2, 1, 3, 4, 7, 1, 8, 9, 7, 6, 3, 9** before the pair (2,1) returns. The finite certificate checks that pair at step 12 and excludes steps 1 through 11. At step 60 every seed is back at its own starting residues. The Lucas seed has completed five cycles. [Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml)

### How multiplying the starting pair changes its period

Multiply both entries of a seed (a,b) by s. Each subsequent term is multiplied by s too. At modulus d>0, two scaled entries agree exactly when the original entries agree modulo d/gcd(d,s). Applying this to both coordinates gives the same return times, including the first positive return.

For example, start with (0,s) and keep only the last digit. The reduced modulus explains every possible period.

| Last digit of s | Reduced modulus | Exact period |
|---|---:|---:|
| 0 | 1 | 1 |
| 5 | 2 | 3 |
| 2, 4, 6, 8 | 5 | 20 |
| 1, 3, 7, 9 | 10 | 60 |

For any d>0, every divisor m of d occurs as a reduced modulus. Choose s=d/m. The period of (0,s) modulo d is then exactly the ordinary Fibonacci period modulo m. Two different divisors can give the same period.

| Declaration | What it proves |
|---|---|
| `return_scaled_seed`, `exact_period_scaled_seed` | Scaling both coordinates gives an equivalence for every return time and every proposed exact period. |
| `exact_period_scaled_fibonacci` | The period of (0,s) modulo d is the Fibonacci period modulo d/gcd(d,s). |
| `exact_period_primitive_seed` | For a nonzero pair, divide both entries by their gcd and adjust the modulus to obtain a coprime pair with the same period. The formal equality also covers (0,0), which has period 1. |
| `scaled_fibonacci_period_spectrum` | As s varies, the periods of (0,s) modulo d are precisely the Fibonacci periods at the divisors of d. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### When the Lucas and Fibonacci pairs have the same period

The Lucas sequence starts at (2,1). For every positive modulus d coprime to 5, the Lucas and Fibonacci pairs return at exactly the same times. Thus their least periods agree. For example, modulo 7 both periods are 16. At modulus 5 the Lucas pair first returns after 4 steps and the Fibonacci pair after 20.

The factor 5 comes from the recurrence itself. The map that sends (u,v) to (2u+v,u+3v) commutes with each step. It sends (2,1) to (5,5), which is one step after (0,5). A Lucas return therefore forces (0,5) to return. Removing the scale 5 gives a Fibonacci return modulo d/gcd(d,5). In the other direction, every Fibonacci return modulo d brings every seed back, including the Lucas seed.

| Declaration | What it proves |
|---|---|
| `lucas_return_reduced` | A Lucas return modulo d gives a Fibonacci return modulo d/gcd(d,5). |
| `lucas_return_coprime_five`, `lucas_period_coprime_five` | Coprimality with 5 gives equality of all return times and of the least periods. |
| `lucas_period_bounds` | The Fibonacci period modulo d/gcd(d,5) divides the Lucas period modulo d, which divides the Fibonacci period modulo d. |
| `lucas_period_five` | The Lucas pair modulo 5 has least period 4. Its successive pairs are (2,1), (1,3), (3,4), (4,2), then (2,1). |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### A determinant test for the full Fibonacci period

Take a starting pair (a,b) and its successor (b,a+b). Their determinant has magnitude K=|a(a+b)−b²|. Each recurrence step changes the determinant’s sign, so K stays the same throughout the sequence.

If gcd(d,K)=1, the pair (a,b) returns at exactly the same times modulo d as the Fibonacci pair (0,1). For example, the seed (1,4) has K=11. At modulus 13 it has the full Fibonacci period 28. The same seed modulo 11 returns after 5 steps, while the Fibonacci pair takes 10. Coprimality is a sufficient test. The seed (1,8) also has determinant divisible by 11 and has the full period 10 there.

For any positive modulus d, let g=gcd(d,K). The Fibonacci period modulo d/g divides the seed’s period modulo d, which in turn divides the Fibonacci period modulo d. To see the lower bound, suppose (a,b) returns. Two linear images of that pair also return, with respective coordinates (a(a+b),b(a+b)) and (b²,b(a+b)). Their second coordinates agree, so subtracting the smaller first coordinate gives a returning seed (K,0). One step takes it to (0,K). The scaling theorem then gives a Fibonacci return modulo d/g.

| Declaration | What it proves |
|---|---|
| `seed_sum_orbit`, `return_seed_sum_cancel` | Adding two starting pairs adds their subsequent coordinates. If one summand returns, the sum returns exactly when the other summand does. |
| `seed_determinant_advance`, `seed_determinant_orbit` | The absolute determinant is unchanged after one step and after any number of steps. |
| `seed_return_reduced` | Every return of (a,b) gives a Fibonacci return modulo d/g. |
| `seed_return_coprime_determinant`, `seed_period_coprime_determinant` | When g=1, the two pairs have the same return times and the same exact period. |
| `seed_period_determinant_bounds` | Gives the two period divisibilities for every seed, including (0,0), and every d>0. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### When a Fibonacci recurrence follows powers

Start the recurrence at (1,s). If s² and 1+s agree modulo d, the recurrence becomes geometric. Its first update takes (1,s) to (s,1+s), which agrees with (s,s²). By induction, its pair at step n is (sⁿ,sⁿ⁺¹) modulo d. Its least period is therefore the smallest positive n for which sⁿ agrees with 1 modulo d.

At a prime modulus p this gives a complete test for seeds of the form (1,s). If s² agrees with 1+s, use the power test. Otherwise the seed determinant is coprime to p and the return times are precisely those of the Fibonacci pair. The power rule itself applies at composite moduli as well.

Modulo 11, both 4 and 8 satisfy s²≡1+s. Their powers show why the periods differ.

| Seed | Successive nonzero powers through the first 1, modulo 11 | Exact period |
|---|---|---:|
| (1,4) | 4, 5, 9, 3, 1 | 5 |
| (1,8) | 8, 9, 6, 4, 10, 3, 2, 5, 7, 1 | 10 |

The ordinary Fibonacci pair (0,1) has period 10 modulo 11. The formal example checks all three periods.

| Declaration | What it proves |
|---|---|
| `seed_root_determinant` | The modulus divides the determinant of (1,s) exactly when s²≡1+s. |
| `geometric_seed_orbit` | Gives both residues at every step from consecutive powers of s. |
| `geometric_seed_return`, `geometric_seed_period` | Gives the power test for a return and characterizes the exact period by its least positive exponent. |
| `prime_seed_return_test` | Decides which return test to use for any s at a prime modulus. |
| `mod_eleven_seed_periods` | Certifies the exact periods of (1,4), (1,8) and (0,1) modulo 11. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### Return times for every pair at a prime modulus

For a prime p and a starting pair (a,b), first reduce both coordinates modulo p. If both are zero, every step returns. If only the first is zero, the seed is a nonzero multiple of (0,1) and has the usual Fibonacci period. Otherwise there is a unique residue s with 0≤s<p and as≡b modulo p. Scaling by a gives (a,b) the same return times as (1,s).

| Starting pair modulo p | Return test at step n |
|---|---|
| a=0 and b=0 | Every n is a return. |
| a=0 and b≠0 | The Fibonacci pair returns at n. |
| a≠0 and s²≡1+s | sⁿ≡1 modulo p. |
| a≠0 and s² differs from 1+s | The Fibonacci pair returns at n. |

Modulo 11 the only slopes solving s²≡1+s are 4 and 8. This accounts for all 121 ordered residue pairs. The zero pair has period 1. The ten nonzero pairs on b≡4a have period 5. The remaining 110 pairs have period 10, including all ten nonzero pairs on b≡8a. For instance, (3,1) has slope 4 because 3·4≡1, while (3,2) has slope 8 because 3·8≡2.

| Declaration | What it proves |
|---|---|
| `seed_return_same_residues` | Two seeds with the same reduced coordinates have the same return times. |
| `seed_slope_unique` | If d>1 and gcd(d,a)=1, exactly one s in the range 0≤s<d solves as≡b. |
| `seed_slope_return` | For any positive modulus coprime to a, a solution of as≡b gives the same return times for (a,b) and (1,s). |
| `seed_return_zero_first` | If d divides a, reduce the return problem to the Fibonacci pair modulo d/gcd(d,b). |
| `prime_pair_return_test` | Combines the zero-coordinate and unique-slope cases for every prime modulus, starting pair and step. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### Which seed periods can occur at a prime modulus

At a prime modulus p, the possible least periods can be read from a list. Include 1 for the zero pair, the ordinary Fibonacci period for (0,1), and the multiplicative order of each residue s satisfying s²≡s+1 modulo p. Here the order is the smallest positive q for which sᵠ≡1. Every root on the list supplies an actual seed (1,s). Different entries can give the same period.

A nonzero pair with zero first coordinate has the Fibonacci period. For every other nonzero pair, normalization gives a unique slope s. If s is a root, its geometric sequence realizes the order of s. If it is not a root, the determinant test gives the Fibonacci period. For any modulus, a one-step return forces b≡a and a+b≡b, so only the zero residue pair has period 1.

| Prime modulus | Roots | Periods of nonzero pairs | All seed periods |
|---|---|---|---|
| 3 | None | 8 | 1, 8 |
| 11 | 4 and 8 | 5 and 10 | 1, 5, 10 |

At modulus 3, testing the three possible residues rules out a root, so all eight nonzero starting pairs have the same period. At modulus 11, the roots have orders 5 and 10. The Fibonacci period is also 10.

| Declaration | What it proves |
|---|---|
| `seed_period_one_iff` | A pair has exact period 1 precisely when both coordinates are divisible by the modulus. |
| `prime_seed_period_alternatives` | A nonzero seed’s exact period is the Fibonacci period or the order of a root. |
| `prime_nonzero_period_spectrum`, `prime_period_spectrum` | Give both directions of the classification for nonzero seeds and for all seeds, respectively. |
| `rootless_prime_period` | At a prime with no root, every nonzero seed has the full Fibonacci period. |
| `mod_eleven_period_spectrum` | A period is realized by a seed modulo 11 exactly when it is 1, 5 or 10. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### When a nonzero seed can have a shorter period

Let $p$ be an odd prime other than 5, and let $P$ be the exact period of the
Fibonacci pair $(0,1)$ modulo $p$. A seed with at least one nonzero coordinate
modulo $p$ has period $P$, or it has an odd period $q$ with $P=2q$.
A shorter period occurs exactly when a root of $s^2=s+1$ modulo $p$ has
that odd multiplicative order. The seed $(1,s)$ realizes it.

The reason is that every shorter period must come from a root, and the
single-root theorem then gives $P=\operatorname{lcm}(2,q)$. When $q$ is
even, that lcm equals $q$. When $q$ is odd, it equals $2q$. Thus if
$4$ divides $P$, every nonzero seed has period $P$. This also works for
primes with roots. Modulo 41, for instance, both 7 and 35 are roots, and all
1,680 nonzero pairs have period 40.

| Declaration | What it proves |
|---|---|
| `prime_nonzero_period_dichotomy` | The only possible shorter period of a nonzero seed is an odd half of the full period. |
| `prime_short_period_iff` | A proposed shorter period occurs exactly when it is that odd half and is the order of a reduced root. |
| `prime_period_four_rigidity` | If the full period is divisible by four, every nonzero seed has the full period. |
| `prime_odd_root_spectrum` | Given a root of odd order $q$, the complete set of seed periods is $\{1,q,2q\}$. |

The census starts with the zero seed, then counts the $p-1$ seeds on each
root slope whose order differs from $P$. All remaining seeds have the full
period. At $p=11$, the slope 4 has order 5, and the slope 8 has order 10.
Consequently one pair has period 1, ten pairs have period 5, and 110 pairs
have period 10. The census also accepts $p=2$ and $p=5$ using the general
prime-modulus classification. At 5, four pairs have period 4 even though the Fibonacci pair has period 20.

```sh
python3 -m library.periods.prime_seeds 11
```

[Four-prover comparison](../library/THEOREMS.md#periods) · [Census calculator](../library/periods/prime_seeds.py) · [Independent cycle enumeration](../tests/test_prime_seeds.py)

### Recovering the Fibonacci period from two starting pairs

For a positive modulus d, take two starting pairs x=(a,b) and y=(c,e). Compute the absolute determinant K=|ae−bc|. If gcd(d,K)=1, the Fibonacci pair returns at time n exactly when both x and y return at n. If the two seeds have least periods P and Q, the Fibonacci period is therefore lcm(P,Q).

To see how the determinant enters, scale x by c and y by a. When the original seeds return, both scaled seeds return. Their first coordinates agree, so cancelling leaves the returning pair (0,K). This gives a Fibonacci return modulo d/gcd(d,K). With a unit determinant the reduced modulus is d itself. Advancing the original pairs together preserves K, so the same test works at any common shift.

For roots s and t of s²≡s+1 modulo d, the seeds (1,s) and (1,t) have determinant magnitude |t−s|. If the gap is coprime to d, a Fibonacci return is exactly a simultaneous power return sⁿ≡tⁿ≡1. At a prime modulus, two distinct reduced roots always satisfy the gap condition. Modulo 11 their orders are 5 and 10, giving Fibonacci period lcm(5,10)=10.

At modulus 95, the two roots 43 and 53 have gap 10, which shares a factor of 5 with 95. At step 36 the two geometric seeds are back at (1,43) and (1,53). The Fibonacci pair is at (57,77). The final theorem in the table checks this example directly.

| Declaration | What it proves |
|---|---|
| `pair_determinant_advance`, `pair_determinant_orbit` | Two seeds preserve their absolute determinant after one update or after any number of common steps. |
| `pair_return_reduced` | Simultaneous returns force a Fibonacci return at modulus d/gcd(d,K). |
| `basis_return_test`, `basis_period_lcm` | Unit determinant gives the exact simultaneous-return test and the least common multiple formula. |
| `split_root_return`, `split_root_period_lcm` | Express Fibonacci return times and the exact period using two roots whose difference is a unit. |
| `prime_split_period_lcm` | Computes the Fibonacci period from the orders of two distinct roots at a prime modulus. |
| `nonunit_root_gap_example` | Checks the two root congruences, the common factor and the three return tests modulo 95. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### Recovering the period from the order of one root

Let d>2 and suppose s and t both solve x²≡x+1 modulo d. If their difference is coprime to d, pick either root s and let q be its multiplicative order. The Fibonacci period is lcm(2,q). The other root’s order is unnecessary for this calculation.

The two roots add to 1 modulo d. Indeed, subtracting the root equations gives (t−s)(s+t)≡t−s, and the gap is invertible. The root equation then gives st≡−1. At any step n when sⁿ≡1, it follows that tⁿ≡(−1)ⁿ. Since 1 and −1 have distinct residues when d>2, the two seeds return together exactly when n is even and sⁿ≡1.

Modulo 11, choosing s=4 gives q=5 and lcm(2,5)=10. Choosing s=8 gives q=10 and lcm(2,10)=10. Both calculations recover the same least Fibonacci period.

| Declaration | What it proves |
|---|---|
| `split_root_sum`, `conjugate_root_product` | Roots separated by a unit sum to 1. A root paired with its complement has product −1 modulo d. |
| `negative_unit_powers`, `negative_unit_power_test` | The even and odd powers of a residue congruent to −1 are 1 and −1. For d>2 it returns to 1 precisely at even exponents. |
| `split_one_root_return`, `split_one_root_period` | Both roots return exactly when the chosen root returns at an even exponent. The full period is lcm(2,q). |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### A single root and the discriminant five

Suppose d>2 is coprime to 5 and s solves s²≡s+1 modulo d. Write q for the least positive exponent with `s^q ≡ 1` modulo d. The Fibonacci pair (0,1) returns at step n exactly when n is even and sⁿ≡1. Its least positive return time is therefore lcm(2,q).

To see where 5 enters, take the companion root t≡1−s. The two roots satisfy s+t≡1 and st≡−1, so (s−t)²=(s+t)²−4st≡5 modulo d. Thus their difference is invertible exactly when d is coprime to 5. This supplies the hypothesis that allowed either root to determine the period in the preceding theorem.

For the composite modulus 209, the root 81 has order 45. The first positive even multiple of 45 is 90, the Fibonacci period. At modulus 5, the root 3 has order 4 and is its own companion. The Fibonacci period is 20. The last declaration below verifies this exceptional case directly.

| Declaration | What it proves |
|---|---|
| `companion_root_sum`, `companion_root_equation` | The computable companion adds to 1 modulo d and satisfies the same root equation. |
| `root_gap_discriminant`, `root_gap_unit_iff` | The square of the difference is 5 modulo d, so the difference is coprime to d exactly when 5 is. |
| `single_root_return`, `single_root_period` | One root determines every return time and the least positive period under the stated hypotheses. |
| `ramified_five_example` | Modulo 5 the root 3 has order 4 and the Fibonacci pair has period 20. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### All three cycles modulo five

To find the exact period of any Fibonacci recurrence starting at (a,b), reduce both coordinates modulo 5 and read the matching row. A step sends (a,b) to (b,a+b), with coordinates taken modulo 5.

| Reduced starting pair | Representative | Least positive period | Number of pairs |
|---|---|---:|---:|
| (0,0) | (0,0) | 1 | 1 |
| Any other pair with b≡3a modulo 5 | (1,3) | 4 | 4 |
| Any pair with b≢3a modulo 5 | (0,1) | 20 | 20 |

Each row is one complete cycle. On the short cycle the pairs are (1,3), (3,4), (4,2) and (2,1), in that order. This places the Lucas starting pair (2,1) three steps after (1,3). On the long cycle, starting at (0,1) reaches (2,3) after three steps. Every pair in a row is reached at exactly one step between zero and the row’s period minus one. A pair returns to itself after n steps precisely when its period divides n.

The phase results also hold at any modulus. If a pair has exact period p, the states at steps j and j+n agree exactly when p divides n. In particular, all p positions in one trip around the cycle are distinct.

| Declaration | What it proves |
|---|---|
| `exact_period_same_residues`, `exact_period_orbit`, `exact_period_cycle_member` | Reducing the coordinates or choosing another starting point on the same orbit preserves the exact period. |
| `cycle_phase_collision`, `cycle_phase_distinct`, `cycle_phase_unique` | Characterize repeated visits and give every state on one full cycle a unique position. |
| `mod_five_cycle_cover`, `mod_five_unique_phase` | Locate each reduced pair on the cycle of its representative and prove the position is unique. |
| `mod_five_seed_period`, `mod_five_seed_return` | Compute the exact period from the two coordinates and characterize every return time. |
| `mod_five_period_spectrum`, `mod_five_cycle_counts` | The possible periods are 1, 4 and 20, attained by 1, 4 and 20 residue pairs respectively. |

HOL Light checks the same period rule, unique positions and counts with `FIVE_SEED_PERIOD_IFF`, `FIVE_UNIQUE_PHASE` and `FIVE_CYCLE_COUNTS`. Its finite certificates evaluate the recurrence on each reduced pair.

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

## Lifting periods to prime powers

Suppose the Fibonacci pair (0,1) first returns modulo d at step p, with d ≥ 2. If a prime t divides d, then its first return modulo dt is **either p or pt**. A single computation decides between them. Check the old return time p against the new modulus. If the pair has moved, the new exact period is pt.

For example, the period modulo 5 is 20. After 20 steps the pair modulo 25 is (15,21), so the exact period modulo 25 is 100. At step 100 the pair modulo 125 is (75,101), so the period there is 500. The least-common-multiple rule then gives the exact periods for the last two and three decimal digits.

| Modulus | Derivation | Least period |
|---|---|---|
| 8 | Lift from 4. At step 6 the pair modulo 8 is (0,5). | 12 |
| 25 | Lift from 5. | 100 |
| 100 | Combine 4 and 25. | lcm(6,100) = 300 |
| 125 | Lift from 25. | 500 |
| 1000 | Combine 8 and 125. | lcm(12,500) = 1500 |

To see why the lift works, use the seed (1,0), whose next state is (0,1). After p steps its coordinates have the form (1+da,db). After k blocks of p steps the coordinates are (1+kda+d²r,kdb+d²s) for some nonnegative r and s. When k=t divides d, all four increments are multiples of dt. Thus pt is a return time modulo dt. The old least period divides the new one, and the new least period divides pt. For prime t the only possibilities are p and pt.

| Declarations | What they establish |
|---|---|
| `block_coefficients`, `block_expansion` | Recover the coefficients of one block of p updates and track the terms divisible by d² after k blocks. |
| `return_lift`, `return_lift_power` | A return lifts from d to dt whenever t divides d. Iterating gives a return modulo d·tʲ at p·tʲ for t>0. |
| `period_lift_bounds`, `prime_period_lift`, `prime_lift_test` | Bound the new least period by divisibility, classify the two possibilities for a prime factor, and certify the larger period by testing one index. |
| `period_retained_iff`, `prime_lift_decision` | For any seed and any multiple of the old modulus, its old period stays exact precisely when it still gives a return. For a prime lift of the Fibonacci seed, the Boolean return test selects the exact answer. |
| `pisano_eight`, `pisano_twenty_five`, `pisano_hundred`, `pisano_one_twenty_five`, `pisano_thousand` | Establish the five exact periods in the table. |
| `decimal_power_return`, `decimal_index_reduction` | For j ≥ 0 the last 3+j digits of F(n) can be computed after reducing n modulo 1500·10ʲ. The next section proves minimality for every width. |

[Lean proofs](../library/periods/Lean/Example.lean) · [Rocq proofs](../library/periods/Rocq/Example.v) · [Isabelle proofs](../library/periods/Isabelle/Example.thy)

### Exact periods for prime powers and decimal digits

How far can a Fibonacci sequence be shifted without changing any of its last six digits? The least positive shift is **1,500,000**. Every multiple of that shift works. For one digit the least shift is 60, for two digits it is 300, and from three digits onward each additional digit multiplies the least shift by ten.

| Modulus | Least period of the Fibonacci pair | Range |
|---|---|---|
| 2ᵏ | 3·2ᵏ⁻¹ | k ≥ 1 |
| 3ᵏ | 8·3ᵏ⁻¹ | k ≥ 1 |
| 5ᵏ | 20·5ᵏ⁻¹ | k ≥ 1 |
| 10ʷ | 1, 60, 300 | w = 0, 1, 2 respectively |
| 10ʷ | 1,500·10ʷ⁻³ | w ≥ 3 |

The lifting theorem explains why growth continues. Suppose d>1, t>0, and t² divides d. If the exact periods at d and dt are p and pt, then the exact period at d·tʲ is p·tʲ for every j≥0. The multiplier t can be composite. For decimal digits use d=1,000 and t=10. The period at 10,000 is lcm(24,2,500)=15,000, using the coprime factors 16 and 625. Together with the period 1,500 at 1,000 this establishes the whole decimal family.

The proof follows the seed (1,0), which advances to (0,1) in one step. At a return time n modulo d its unreduced coordinates have the form (1+da,db). Returning modulo dt means t divides both a and b. Write d=t²h. After nt steps the corresponding coefficients for the modulus dt are a+t·h·r and b+t·h·s for some r and s. These coefficients have the same residues modulo t as a and b, so a return at nt modulo dt² is equivalent to a return at n modulo dt. This equivalence rules out every shorter period at the next level.

The result for individual digits follows from the recurrence. A shift that preserves all terms preserves the first two residues. Conversely, once those two residues return, the recurrence forces every later term to agree. Thus the least shift of the full digit sequence agrees with the least period of the pair.

| Declarations | What they establish |
|---|---|
| `block_return_test`, `lift_return_equivalence` | Test a lifted return by its two coefficients and transport the test to the next modulus. |
| `full_lift_step`, `full_lift_tower` | Once the least period grows by the full multiplier under the stated hypotheses, it does so at every higher level. |
| `pisano_nine`, `pisano_twenty_seven` | Give finite certificates for the periods 24 and 72 at moduli 9 and 27. |
| `pisano_two_powers`, `pisano_three_powers`, `pisano_five_powers` | Give the least periods for all positive powers of the three primes. |
| `pisano_ten_thousand`, `decimal_power_exact`, `decimal_width_exact` | Establish the decimal lifting step and the least period for every digit width. |
| `fib_sequence_shift_iff`, `decimal_digit_shift` | Characterize shifts preserving every Fibonacci residue and specialize the result to any number of decimal digits. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### Exact decimal periods of the Lucas sequence

The Lucas numbers start at 2 and 1 and obey the Fibonacci recurrence. For every positive digit width, their least repeat time is exactly one fifth of the Fibonacci repeat time.

| Decimal digits | Fibonacci period | Lucas period |
|---|---:|---:|
| 1 | 60 | 12 |
| 2 | 300 | 60 |
| 3 | 1,500 | 300 |
| 4 | 15,000 | 3,000 |
| 5 | 150,000 | 30,000 |
| 6 | 1,500,000 | 300,000 |

For j≥0, the Lucas period modulo 5ʲ⁺¹ is 4·5ʲ. Modulo 10ʲ⁺³ it is 300·10ʲ. In either case, all multiples of the period preserve every term of the sequence. For example, shifting the Lucas sequence by 300 positions preserves the last three digits at every index.

The proof uses both directions of a period bound. Any Lucas return modulo 5d forces a Fibonacci return modulo d, so it must occur at a multiple of the Fibonacci period there. To show that this lower bound is attained at every higher power, the proof lifts a return of the Lucas pair through successive moduli. For the decimal family, returns modulo 8 and 125 combine to give a Lucas return modulo 1,000 at step 300. The Fibonacci pair has period 300 modulo 200 and 3,000 modulo 2,000. These facts propagate the upper and lower bounds together.

The same lifting argument works for any starting pair (u,v). Write the n-step image of (1,0) as (1+da,db). The two quantities to test for the pair (u,v) are ua+vb and va+(u+v)b. For d>1 and t>0 with t·m dividing d, after t blocks the corresponding quantities for the modulus dt have the same residues modulo m. This permits a different factor m for testing returns and multiplier t for increasing the modulus. The decimal proof uses m=5 and t=10.

| Declarations | What they establish |
|---|---|
| `seed_block_return_test`, `seed_lift_return_equivalence`, `seed_return_tower` | Test and propagate returns of any seed with independent factors m and t. |
| `lucas_fivefold_period`, `lucas_five_powers` | Certify the exact Lucas period modulo 5d from a Fibonacci period and a Lucas return, then apply the criterion to all positive powers of five. |
| `lucas_decimal_power_exact`, `lucas_decimal_width_exact` | Give the Lucas period for every positive decimal width and relate it to the Fibonacci period. |
| `seed_sequence_shift_iff`, `lucas_decimal_shift` | Identify the shifts preserving all terms of an arbitrary recurrence seed and all decimal digits of a specified width for Lucas numbers. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### When a prime starts multiplying the period

The Fibonacci pair first returns to its starting position after 24 steps modulo 12. Doubling the modulus gives 24 and then 48, and both still have period 24. At modulus 96 the period becomes 48. One gcd explains the delay and determines the period at every subsequent doubling.

Write $G_n=\gcd(F_n,F_{n+1}-1)$, with $F_0=0$ and $F_1=1$. A modulus divides $G_n$ precisely when the Fibonacci pair returns after $n$ steps. Suppose $d>1$, $p$ is its exact period, and $t$ is a prime with $t^2\mid d$. Divide the positive integer $G_p/d$ by $t$ repeatedly until the quotient is indivisible by $t$. If this takes $e$ divisions, then for every $j\ge 0$,

$$
\pi(d\,t^j)=p\,t^{\max(j-e,0)}.
$$

For the example, $F_{24}=46{,}368$ and $F_{25}-1=75{,}024$. Their gcd is 144, so $G_{24}/12=12=2^2\cdot3$ and $e=2$. In the proof, the return criterion identifies the last modulus where $p$ still works. The library's prime lifting theorem forces the first increase there, and its full lifting theorem propagates that increase at every higher level. Starting at $d=t^2$ gives a formula for every power from $t^2$ onward once its starting period is known.

The calculator finds the base period from the first Fibonacci zero modulo $d$.
It tests the base return at successive moduli with modular fast doubling,
then applies the formula at the requested level. It can therefore evaluate
a high level without iterating the recurrence at that modulus.

```sh
python3 -m library.periods.period_tower 12 2 5
# Base period = 24
# Last level with the base period = 2
# Exact period at level 5 = 192
```

[Calculator source](../library/periods/period_tower.py) · [Checks against direct recurrence orbits](../tests/test_period_tower.py)

| Theorem | What it establishes |
| --- | --- |
| `return_gcd_test` | A Fibonacci return at index $n$ is equivalent to divisibility of $G_n$ by the modulus. |
| `return_gcd_positive` | $G_n>0$ at every positive index. |
| `power_depth_test` | Repeated division counts the largest exponent of a power that divides a positive integer. |
| `tower_retention_test` | At exactly the levels $j\le e$, the starting period is still a return time. |
| `tower_period_from_cutoff` | A return at one level and a failure at the next determine all periods under the prime and square-divisibility hypotheses. |
| `prime_tower_period` | The computed cutoff gives the exact period at every level. |
| `retention_cutoff_unique` | Exactly one level is the last to retain the original return. |
| `prime_power_tail` | The exact period at $t^2$ and its return gcd determine the periods at all higher powers of $t$. |
| `delayed_doubling_certificate` | At index 24 the gcd is 144 and the cutoff for doubling modulus 12 is 2. |
| `delayed_doubling_example` | The period modulo $12\cdot2^j$ is $24\cdot2^{\max(j-2,0)}$. |
| `seed_return_gcd` | For any seed pair and positive modulus, returning at both indices is equivalent to returning at their gcd. |
| `return_gcd_index_divides` | If $m\mid n$, then $G_m\mid G_n$. |
| `return_gcd_strong` | $G_{\gcd(m,n)}=\gcd(G_m,G_n)$, including zero indices. |
| `odd_return_gcd` | For odd $n$, $G_n=2$ when $3\mid n$, and $G_n=1$ otherwise. |

The last result rules out every odd Fibonacci return modulo $d>2$. It follows from the existing Cassini argument and the exact period 3 modulo 2. The strong gcd law gives a different way to reuse evidence of two known returns, including returns from a seed other than the Fibonacci starting pair through `seed_return_gcd`.

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### The Wall-Sun-Sun prime-square test

Let $q=\pi(p)$ be the least positive return time of the Fibonacci pair $(0,1)$ modulo an odd prime $p$. All four provers check

$$\pi(p^2)=q \quad\Longleftrightarrow\quad p^2\mid F_q.$$

The right-hand side tests one Fibonacci number. When its residue is nonzero, the existing prime-lift dichotomy gives $\pi(p^2)=p q$. Elsenhans and Jahnel give the single-coordinate prime-power lemma and the exceptional-prime criterion in Lemma 2.2.4 and Proposition 2.2.5. [The Fibonacci sequence modulo p²](https://arxiv.org/pdf/1006.0824#page=3)

The formal result also covers odd composite bases. If $d>2$ is odd and the pair returns at index $n$ modulo $d$, then for every $j\geq 0$ it returns at $n$ modulo $d^j$ exactly when $d^j\mid F_n$. To see why the other coordinate follows, write $x=F_n$ and $c=F_{n+1}-1$. The old return makes both multiples of $d$. Cassini's identity gives $c(c+2)=xF_{n+2}$, since its other sign would force $d\mid 2$. As $c+2$ is coprime to $d$, any power of $d$ dividing $x$ must divide $c$ as well. At the old exact period, projection back to modulus $d$ rules out every earlier return.

The three theorem IDs are `odd_power_return_test`, `odd_power_period_retained`, and `wall_sun_sun_square_test`. HOL Light also checks `PERIOD_RETAINED_IFF` for arbitrary seeds and divisible moduli. [Compare the four sources](../library/THEOREMS.md)

Run the calculator from the repository root with an odd prime and a candidate period.

```sh
python3 -m library.periods.wall_lift 3 8
```

It reports $F_8\bmod 9=3$ and exact period $24$ modulo $9$. The calculator uses modular fast doubling and checks that the pair returns at $q$ and fails to return at $q/r$ for each prime divisor $r$ of $q$. This check matters even for a tiny example. At $p=3$, the candidate $q=24$ gives $F_{24}\equiv0\pmod 9$, but the pair already returned modulo $3$ at step $8$. The calculator rejects $24$ as a certificate for $\pi(3)$. It uses trial division for the primality and factor checks. [Calculator](../library/periods/wall_lift.py)

### Moduli with a given Fibonacci period

**Exactly ten positive moduli have Fibonacci period 24.** They are 6, 9, 12, 16, 18, 24, 36, 48, 72 and 144. Here the period counts the steps until the pair of consecutive Fibonacci numbers first returns to its initial residues.

The computation needs three gcds. Write $G_n=\gcd(F_n,F_{n+1}-1)$. A return at step 24 requires the modulus to divide $G_{24}=144$. The least return time must then divide 24. Every proper divisor of 24 divides either 12 or 8, so two failed returns certify that the period is exactly 24. Since $G_{12}=8$ and $G_8=3$, remove the divisors of 8 and the divisors of 3 from the divisors of 144. The remaining ten are the entire list.

The same method works for every positive candidate period $p$. Start with the divisors of $G_p$. For each distinct prime $t$ dividing $p$, remove the divisors of $G_{p/t}$. If the result is nonempty, $G_p$ itself has exact period $p$ and is the largest modulus with that period. Indeed, any modulus that retains a known exact period continues to have that period at each multiple that still divides $G_p$.

| Theorem | What it establishes |
| --- | --- |
| `divisor_cover_period_test` | For any seed pair, exclude returns at selected positive indices below $p$, provided every proper divisor of $p$ divides a selected index. |
| `prime_index_period_test` | Returning at $p$ and failing at $p/t$ for each prime factor $t$ is equivalent to exact period $p$ for any seed pair. |
| `inverse_period_sieve` | For Fibonacci numbers, all those return tests reduce to gcd divisibility tests. |
| `period_modulus_interval` | If $a$ has exact period $p$ and $a\mid b\mid G_p$, then $b$ has the same period. |
| `maximal_period_modulus` | Every modulus of exact period $p$ divides $G_p$, and any such modulus witnesses that $G_p$ has period $p$. |
| `realizable_period_test` | Some positive modulus has exact period $p$ precisely when $G_{p/t}\ne G_p$ for every prime factor $t$ of $p$. |
| `period_24_seed_test` | For arbitrary seeds, check for a return at 24 and failures at 12 and 8. |
| `period_24_divisors` | For Fibonacci numbers, a positive modulus has period 24 exactly when it divides 144 and divides neither 8 nor 3. |
| `period_24_classification` | The ten displayed moduli are exactly the positive moduli of Fibonacci period 24. |
| `odd_period_pairs` | The only positive moduli with an odd Fibonacci period are 1 with period 1 and 2 with period 3. |

For the odd-period result, the previous section gives $G_n\le 2$ at every odd index. A modulus with an odd period must therefore be 1 or 2. Their individual exact periods complete the classification.

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### Which Fibonacci periods can occur

**The possible exact Fibonacci periods over all positive moduli are 1, 3 and every even integer from 6 onward.** The Fibonacci sequence starts with $F_0=0$ and $F_1=1$. The Lucas sequence starts with $L_0=2$ and $L_1=1$. A candidate period gives an explicit modulus with exactly that period.

| Desired period | A modulus that realizes it | First examples |
| --- | --- | --- |
| 1 or 3 | 1 or 2, respectively | Modulus 2 has cycle $(0,1),(1,1),(1,0)$ before the pair returns. |
| $4k$ with $k\ge2$ | $F_{2k}$ | Moduli 3, 8 and 21 have periods 8, 12 and 16. |
| $4k+2$ with $k\ge1$ | $L_{2k+1}$ | Moduli 4, 11 and 29 have periods 6, 10 and 14. |

The construction also gives the largest modulus allowing a return after a specified positive number of steps, even if the first return was earlier. Write $G_n=\gcd(F_n,F_{n+1}-1)$. For any positive modulus $d$, the pair returns at step $n$ exactly when $d$ divides $G_n$.

| Step $n$ | Value of $G_n$ |
| --- | --- |
| $4k$ | $F_{2k}$ |
| $4k+2$ | $L_{2k+1}$ |
| Odd and divisible by 3 | 2 |
| Odd and indivisible by 3 | 1 |

The proof uses Fibonacci doubling and Cassini's identity at the half-index. For $n=2m$, the two entries defining $G_n$ have common factor $F_m$ when $m$ is even and $L_m$ when $m$ is odd. After division, the remaining entries are coprime. For example, at step 16 the common factor is $F_8=21$. Its divisors 1, 3, 7 and 21 all permit a return at step 16. Of these, 7 and 21 first return at step 16.

To establish the first-return claim for the constructed moduli, suppose a pair returns at step $2m$. Its exact period divides $2m$, so any shorter period is at most $m$. For the Lucas modulus $L_m$ with odd $m\ge3$, every positive-index Fibonacci value through step $m$ is smaller than the modulus. For the Fibonacci modulus $F_m$ with even $m\ge4$, the same argument excludes steps below $m$. At step $m$ the second coordinate has residue $F_{m-1}$, which lies strictly between 1 and $F_m$. These arguments also show exactly where the lower bounds on $m$ enter. The earlier odd-period classification and $G_2=G_4=1$ exclude every remaining candidate.

| Theorem | What it establishes |
| --- | --- |
| `lucas_half_trace` | $L_m=2F_{m+1}-F_m$ for the Lucas sequence defined by the pair $(2,1)$. |
| `doubling_coordinates` | $F_{2m}=F_m L_m$ and $F_{2m+1}=F_{m+1}^2+F_m^2$. |
| `return_gcd_four_mul` | $G_{4k}=F_{2k}$. |
| `return_gcd_four_plus_two` | $G_{4k+2}=L_{2k+1}$. |
| `return_gcd_closed_form` | The four rows of the return-gcd table give its value at every index, including $G_0=0$. |
| `half_index_return_test` | The pair returns modulo $d$ at step $n$ exactly when $d$ divides the table entry for $n$. |
| `first_half_period_test` | For any seed pair and positive modulus, a return at $2m>0$ is the first if there were no returns at steps 1 through $m$. |
| `fibonacci_half_exact_period` | The Fibonacci modulus in the $4k$ row has exact period $4k$. |
| `lucas_half_exact_period` | The Lucas modulus in the $4k+2$ row has exact period $4k+2$. |
| `fibonacci_period_spectrum` | A positive modulus with exact period $p$ exists precisely for the periods in the first table. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### Which Lucas periods can occur

**The exact periods of the Lucas pair over all positive moduli are 1, 3 and every even integer from 4 onward.** The Lucas pair starts at $(2,1)$ and advances by $(a,b)\mapsto(b,a+b)$. At modulus 5 it returns in four steps. Four is the only exact period present for Lucas and absent for Fibonacci.

Write $\pi_F(d)$ and $\pi_L(d)$ for the least positive return times of the Fibonacci and Lucas pairs. Two rules determine the Lucas period from Fibonacci periods at all positive moduli.

| Modulus | Exact Lucas period | Example |
| --- | --- | --- |
| $d$ coprime to 5 | $\pi_F(d)$ | Both pairs have period 24 modulo 12. |
| $5a$ with $a>0$ | $\operatorname{lcm}(4,\pi_F(a))$ | Since $\pi_F(7)=16$, the Lucas period modulo 35 is 16. Since $\pi_F(2)=3$, the Lucas period modulo 10 is 12. |

The first rule was already in the library. To see what forces the second, let $G_n=\gcd(F_n,F_{n+1}-1)$, the Fibonacci return gcd from the preceding sections. At step $4k$, put $a=F_{2k}$ and $b=F_{2k+1}$. The Lucas pair is then $(2+5a^2,1+5ab)$. Its displacements from the starting pair have gcd $5a$ because $a$ and $b$ are coprime. At all other steps, any returning modulus must be coprime to 5: projection to modulus 5 would otherwise force the step to be a multiple of 4. Thus the largest modulus permitting a return at a positive index $n$ is $5G_n$ when $4\mid n$, and $G_n$ otherwise. All its positive divisors permit a return at that step.

**Exactly twenty moduli have Lucas period 24.** They are 6, 9, 12, 16, 18, 24, 30, 36, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360 and 720. To obtain the list, start with the divisors of 720, the return factor at step 24. Remove every divisor of 40 and every divisor of 15, the return factors at steps 12 and 8. Those two exclusions cover all possible shorter periods. For comparison, the Fibonacci list has ten members and its largest modulus is 144.

| Theorem | What it establishes |
| --- | --- |
| `lucas_return_off_four` | Away from multiples of 4, the two starting pairs return at exactly the same moduli. |
| `lucas_four_step_coordinates` | Gives both Lucas coordinates at every multiple of 4. |
| `lucas_return_at_four` | A modulus returns at step $4k$ precisely when it divides $5F_{2k}$. |
| `lucas_return_factor_test` | A single divisibility test decides Lucas returns at every index for positive moduli. |
| `lucas_fivefold_return_iff` | A Lucas return modulo $5a$ is equivalent to a step divisible by 4 and a Fibonacci return modulo $a$. |
| `lucas_fivefold_period_formula` | Gives the exact Lucas period at $5a$ as a least common multiple. |
| `lucas_period_off_four` | The two sequences have the same moduli of exact period $p$ whenever $4\nmid p$. |
| `lucas_inverse_period_sieve` | Exact period $p$ requires a return at $p$ and a failure at $p/t$ for every prime divisor $t$ of $p$. All tests use Lucas return factors. |
| `lucas_fourfold_witness` | For $k\ge2$, modulus $5F_{2k}$ has exact Lucas period $4k$. |
| `lucas_period_spectrum` | Classifies every attainable Lucas period over positive moduli. |
| `lucas_period_24_divisors` | Gives the three divisor conditions for exact period 24. |
| `lucas_period_24_classification` | Proves that the twenty displayed moduli form the exhaustive list. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Run record](../library/evidence/2026-12-03/periods/summary.json)

### Which Fibonacci moduli give a target Lucas period?

Let $d$ be positive and let $\pi_F$ and $\pi_L$ denote the exact Fibonacci and Lucas pair periods. For a target divisible by eight, the following equivalence gives a single Fibonacci period test for every modulus.

$$
\pi_L(d)=8k \quad\Longleftrightarrow\quad \pi_F\!\left(\frac{d}{\gcd(d,5)}\right)=8k.
$$

This gives a second way to obtain the twenty Lucas moduli of period 24. Take the ten Fibonacci moduli of period 24. Keep the ones coprime to five, then also take five times every member of the original list. In this example all ten are coprime to five, so the two groups each have ten members. For instance, 144 and 720 both have Lucas period 24.

For targets $4t$ with $t$ odd, a Lucas modulus $5a$ qualifies exactly when the Fibonacci period at $a$ is $t$, $2t$, or $4t$. All three possibilities occur already at target 12.

| Fibonacci modulus $a$ | Fibonacci period | Lucas modulus $5a$ | Lucas period |
|---:|---:|---:|---:|
| 2 | 3 | 10 | 12 |
| 4 | 6 | 20 | 12 |
| 8 | 12 | 40 | 12 |

Both rules follow from $\pi_L(5a)=\operatorname{lcm}(4,\pi_F(a))$. Multiplication of the modulus by five leaves a Fibonacci period divisible by four unchanged, doubles a period congruent to two modulo four, and quadruples an odd period when passing to the Lucas pair. The four declarations are `lucas_fivefold_period_by_residue`, `lucas_eightfold_preimage`, `lucas_odd_quarter_preimage` and `lucas_eightfold_modulus_test`. [Four-prover comparison](../library/THEOREMS.md#periods)

### Period 24 in four proof assistants

Lean, Rocq, Isabelle and HOL Light certify the complete lists for both starting pairs. The HOL Light proof first establishes a divisibility test for an arbitrary pair. Start at $x=(a,b)$ and let $(u,v)$ be the pair after $n$ ordinary recurrence steps. Write $D_x(n)=\gcd(|u-a|,|v-b|)$. The pair returns modulo $d$ exactly when $d$ divides both displacements, equivalently when $d$ divides $D_x(n)$. The theorem is named `PERIOD_RETURN_GCD`.

| Starting pair | $D_x(8)$ | $D_x(12)$ | $D_x(24)$ | Moduli of exact period 24 |
| --- | ---: | ---: | ---: | ---: |
| Fibonacci $(0,1)$ | 3 | 8 | 144 | 10 |
| Lucas $(2,1)$ | 15 | 40 | 720 | 20 |

For a pair that returns at 24, every possible shorter period divides 8 or 12. Keep the divisors of the step-24 return factor and discard those dividing either earlier factor. For example, 30 divides 720 and divides neither 15 nor 40, so the Lucas pair has exact period 24 modulo 30. The Fibonacci pair does not return there at step 24 because 30 does not divide 144. The HOL Light declarations `FIB_EXACT_24_MODULI` and `LUCAS_EXACT_24_MODULI` identify the lists for every modulus.

The same return factor satisfies $D_x(\gcd(m,n))=\gcd(D_x(m),D_x(n))$ for **every starting pair**. Indeed, for each modulus the return times are multiples of one index, so returning at both $m$ and $n$ is equivalent to returning at their gcd. Thus both sides of the identity have exactly the same divisors. HOL Light proves this as `PERIOD_FACTOR_STRONG_DIVISIBILITY`. Its consequence `PERIOD_FACTOR_INDEX_DIVIDES` says that $m\mid n$ implies $D_x(m)\mid D_x(n)$.

[HOL Light source](../library/periods/HOLLight/Example.ml) · [Lean source](../library/periods/Lean/Example.lean) · [Rocq source](../library/periods/Rocq/Example.v) · [Isabelle source](../library/periods/Isabelle/Example.thy) · [Four-prover run record](../library/evidence/2026-12-03/periods/summary.json)

### Period 24 from any starting pair

For any nonnegative starting coordinates $(a,b)$, compute $w=\gcd(a+3b,5b)$. HOL Light proves that the pair has **exact period 24** modulo $d$ precisely when
\[
d\mid 144w,\qquad d\nmid 8w,\qquad d\nmid 3w.
\]
The HOL Light declaration is `PERIOD_EXACT_24_ALL`. Lean, Rocq and Isabelle prove the same test for positive moduli as `seed_period_24_divisors`. The three products are the return gcds at steps 24, 12 and 8. For example, $(3,3)$ gives $w=3$. Its largest modulus of exact period 24 is 432. At modulus 24 it has already returned by step 12.

For every pair except $(0,0)$, the largest modulus of exact period 24 is **exactly $144w$**. This value is positive, divides itself, and exceeds both excluded return factors. Every other qualifying modulus divides it. The zero pair stays fixed at every step. HOL Light proves the maximum in `PERIOD_LARGEST_24_MODULUS`.

When $\gcd(a,b)=1$, the period-24 list is decided by a single congruence. The factor $w$ divides $5\gcd(a,b)$, so its only possible values are 1 and 5. The proofs `PERIOD_PRIMITIVE_WEIGHT` and `PERIOD_PRIMITIVE_24_CLASS` give both cases.

| Coprime starting coordinates | Moduli of exact period 24 | Largest | Example |
| --- | --- | ---: | --- |
| $a\equiv 2b\pmod 5$ | The twenty Lucas moduli | 720 | $(1,3)$ |
| $a\not\equiv 2b\pmod 5$ | The ten Fibonacci moduli | 144 | $(3,1)$ |

[HOL Light source](../library/periods/HOLLight/Example.ml) · [Kernel audit](../library/evidence/2026-12-03/periods/hol_light.log)

### Even return times for every starting pair

Start with any pair of nonnegative integers $(a,b)$ and write $c=\gcd(a,b)$ and $w=\gcd(a+3b,5b)$. A **return at step $n$** means that both coordinates again equal their starting values modulo $d$. Write $F_j$ and $L_j$ for the Fibonacci and Lucas numbers, with $F_0=0$ and $L_0=2$. The following two tests cover every even step.

| Step $n$ | The pair returns modulo $d$ exactly when |
| --- | --- |
| $4k$ | $d$ divides $F_{2k}\,w$ |
| $4k+2$ | $d$ divides $L_{2k+1}\,c$ |

For example, $(3,3)$ has $c=w=3$. At step 10 its returning moduli are the divisors of $L_5\cdot 3=33$. At step 24 they are the divisors of $F_{12}\cdot3=432$. To obtain **exact period 24**, remove the divisors permitting a return at step 8 or 12. This gives 432 as the largest modulus for this pair.

**For coprime coordinates, the reference pair depends only on $a$ and $b$ modulo 5.** When $a\equiv2b\pmod5$, every even-step return agrees with the Lucas pair $(2,1)$. Otherwise every even-step return agrees with the Fibonacci pair $(0,1)$. This determines all moduli giving any exact period divisible by four. For instance, $(1,3)$ has the Lucas moduli for each of the periods 4, 8, 12, 16 and 24. At other periods it matters that the test uses even steps. Modulo 11, $(1,4)$ first returns at 5 and the Fibonacci pair first returns at 10. Both return at exactly the even multiples of 5.

The proof uses Cassini’s identity at the half-index. At an odd half-index $m$, the displacement after $2m$ steps is $L_m$ times the pair at $m$. At an even half-index $m$, advance the starting pair once. Its displacement after $2m$ steps is $F_m$ times the $m$-step orbit from $(2a+b,a+3b)$. Advancing preserves the gcd of the coordinates and preserves return times. Finally, $\gcd(2a+b,a+3b)=w$, since $2(a+3b)-(2a+b)=5b$.

| Declaration | Result |
| --- | --- |
| `seed_content_orbit` | Advancing any number of steps preserves the gcd of the two coordinates. |
| `seed_return_four_mul`, `seed_return_four_plus_two` | Give the two divisibility tests in the table. |
| `seed_weight_divides`, `seed_weight_five_iff` | The weight divides $5c$ and is divisible by 5 exactly when $a\equiv2b\pmod5$. |
| `primitive_seed_weight` | For coprime coordinates the weight is 5 or 1 according to that congruence. |
| `seed_period_24_divisors`, `seed_period_24_largest` | Give the complete divisor test and the largest modulus of exact period 24 for every nonzero starting pair. |
| `primitive_even_returns` | Transfers all even return times of a coprime pair to its Fibonacci or Lucas reference pair. |
| `fourfold_period_from_even_returns`, `primitive_fourfold_period` | Agreement at every even step transfers each exact period divisible by four. The second theorem applies this to every coprime pair. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [Verification records](../library/evidence/2026-12-03/periods/summary.json)

### Recovering the exact period with one midpoint test

Suppose you know the Fibonacci and Lucas periods at a modulus. You can use them to find the exact period of **any starting pair**. The only additional orbit calculation you might need is a return test at half the reference period.

For a nonzero pair $(a,b)$ and a positive modulus $d$, proceed as follows.

1. Set $g=\gcd(a,b)$, $(u,v)=(a/g,b/g)$, and $m=d/\gcd(d,g)$. The reduced pair has coprime coordinates and the same exact period modulo $m$ as the original pair modulo $d$.
2. If $u\equiv2v\pmod5$, take $q$ to be the **Lucas** period modulo $m$. Otherwise take the **Fibonacci** period modulo $m$.
3. If $q\equiv2\pmod4$, check whether $(a,b)$ returns modulo $d$ at step $q/2$. A return gives exact period $q/2$. In every other case the exact period is $q$.

The pair $(0,0)$ is fixed and has period 1. For a worked nonzero example, start from $(7,28)$ modulo 77. The reduced pair is $(1,4)$ modulo 11 and selects the Fibonacci reference period 10. At step 5 the pair $(1,4)$ has reached $(23,37)$, congruent to $(1,4)$ modulo 11, so the original period is 5. Starting from $(7,56)$ instead gives $(1,8)$ modulo 11 with the same reference period. After five steps it is $(43,69)$, congruent to $(10,3)$, so its period is 10. The theorem `midpoint_eleven_family` proves these two outcomes for $(s,4s)$ and $(s,8s)$ modulo $11s$ for every $s>0$.

Why can there be only one test? Write $p$ for the period of the reduced pair. Every return of the reference pair also returns the reduced pair, so $p\mid q$. The pairs agree at every even step, so the reference pair returns at $2p$ and $q\mid 2p$. Thus $q=p$ or $q=2p$. In the latter case $p$ must be odd, since an even return at $p$ would already return the reference pair.

For an **odd target period** $r$ and coprime coordinates there is also a test using only the Fibonacci reference. The seed has exact period $r$ if and only if it returns at $r$ and the Fibonacci period at the same modulus is either $r$ or $2r$. This is `primitive_odd_period_test`.

| Declaration | Result |
| --- | --- |
| `primitive_reference_return` | Every return of the chosen reference pair returns the coprime seed. |
| `primitive_period_bounds`, `primitive_period_dichotomy` | The divisibilities $p\mid q\mid 2p$ leave the full period and a possible odd half. |
| `primitive_midpoint_period`, `normalized_midpoint_period` | Recover the exact period for a coprime seed and for any nonzero seed, respectively. |
| `reference_period_off_four`, `primitive_period_candidates` | At a fixed modulus a coprime seed has the Fibonacci period, the Lucas period, or an odd half of the Fibonacci period. |
| `primitive_odd_period_test`, `midpoint_eleven_family` | Characterize odd first returns and exhibit the two outcomes at every positive multiple of 11 with the displayed scaled seeds. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Verification records](../library/evidence/2026-12-03/periods/summary.json)

### Observing an orbit every few steps

If an orbit has exact period $p$ and you record it at times $0,s,2s,\ldots$, the exact period **in observations** is $p/\gcd(p,s)$. Indeed, observation $j$ is a return precisely when $p\mid sj$. Cancelling the common factor turns this into $p/\gcd(p,s)\mid j$. For a period of 24 and an observation every 9 steps, the recorded orbit first repeats after 8 observations, at original step 72.

`orbit_stride` proves that iterating the $s$-step map produces those observation times for every deterministic map. `sampled_return_times` and `sampled_period_formula` give the divisibility test and the exact period for the modular recurrence. `sampled_period_spectrum` proves that varying the positive stride gives **every positive divisor of $p$**. To realize divisor $q$, choose stride $p/q$.

For the last three Fibonacci digits, the pair (0,1) first returns after 1,500 steps. Recording every 60th pair therefore gives a cycle of exactly 25 observations. At stride zero the observation stays fixed and its period is one. [Compare the four proofs](../library/THEOREMS.md#periods)

### Which observations distinguish a seed from its reference?

Take a coprime seed with least period $p$ and its Fibonacci or Lucas reference with least period $q$, both at the same positive modulus. Mark a return whenever a pair reaches its own initial residues. If $p=q$, their marks coincide. If the seed has the shorter period, then $q=2p$ and $p$ is odd. The extra marks for the seed occur exactly at $p,3p,5p,\ldots$. The theorem `reference_return_difference` gives this test at every step, including step zero.

If you observe every $s$ steps, you see an extra mark at some observation exactly when $p\ne q$ and $s$ is odd. Every even stride skips all the extra marks. The theorem `sampled_reference_difference` covers every natural stride, including zero. For an odd stride in the shortened case, `first_distinguishing_observation` gives the first such observation as $p/\gcd(p,s)$. This is the first positive sampled return of the seed. Its observation index divides the odd integer $p$, so both the index and the original step are odd.

For example, modulo 11 the seed $(1,4)$ has period 5 and its Fibonacci reference has period 10. At stride 3 the first extra mark occurs at observation 5 (step 15). At stride 15 the first observation after the start already distinguishes them. At stride 2 their return marks agree forever. [Compare the four proofs](../library/THEOREMS.md#periods)

### Which periods can any starting pair have?

**Period 1 and every integer from 3 onward occur. Period 2 is impossible.** This classification holds even if the two starting coordinates must be coprime. The Fibonacci and Lucas pairs already realize all the even periods from 4 onward. Other seeds realize the odd periods, including 5, 7 and 9.

For a positive odd step $r$, let $L_r$ be the Lucas number and put
\[
D_r=\begin{cases}L_r/2 & 3\mid r,\\ L_r & 3\nmid r.\end{cases}
\]
There are two distinct questions to ask about a positive modulus $d$.

| Question about coprime starting coordinates | Complete test |
| --- | --- |
| Can some pair return at step $r$? | Exactly when $d\mid D_r$. |
| Can some pair have its **first** return at step $r$? | Exactly when $d\mid D_r$ and the Fibonacci pair modulo $d$ has period $r$ or $2r$. |

The largest eligible modulus **always realizes exact period $r$**. Here are the first six maxima.

| Odd period $r$ | 1 | 3 | 5 | 7 | 9 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Largest modulus $D_r$ | 1 | 2 | 11 | 29 | 38 | 199 |

For period 9, for example, $L_9=76$ and $D_9=38$. The four divisors are 1, 2, 19 and 38. The Fibonacci periods at 1 and 2 are 1 and 3. At both 19 and 38 the Fibonacci period is 18. Consequently **19 and 38 are the only moduli admitting a coprime pair of exact period 9**. Small witnesses are $(1,5)$ modulo 19 and $(1,24)$ modulo 38.

To see where the bound comes from, set $f=F_r$, $c=F_{r+1}-1$ and $g=\gcd(f,c)$. Advancing the starting pair once preserves its return times and gives the two displacement forms $fa+cb$ and $ca+(f+c)b$. At an odd index, Cassini gives $f(f+c)-c^2=L_r$. Write $u=f/g$, $v=c/g$ and $h=u(u+v)-v^2$. Eliminating each coordinate from the two forms shows that a returning modulus divides both $gha$ and $ghb$. Coprimality therefore forces it to divide $gh=L_r/g$. Conversely, the proof constructs a coprime pair with $a=u+v$ and $b=(gh)a-v$ that returns modulo $gh$. The earlier odd-index return-gcd theorem gives $g=2$ if $3\mid r$ and $g=1$ otherwise.

The maxima $D_r$ increase strictly along odd indices. Any shorter first period of the constructed pair would be an odd divisor $j<r$. That would force $D_r$ to divide the smaller positive number $D_j$. This proves exact attainment at the maximum. At step 2 the displacement test reduces to $d\mid\gcd(a,b)$, which already fixes the pair after one step.

| Declaration | Result |
| --- | --- |
| `seed_return_displacements`, `odd_displacement_determinant` | Give the two displacement forms and their determinant at odd indices. |
| `odd_primitive_factor_product`, `odd_primitive_factor_closed` | Express the largest returning modulus using Lucas numbers and the Fibonacci return gcd. |
| `odd_primitive_return_moduli`, `odd_primitive_exact_moduli` | Classify the moduli admitting a return or an exact first return at a specified odd step. |
| `odd_primitive_factor_increasing`, `odd_maximum_exact_period` | Prove strict growth of the maxima and exact attainment at each one. |
| `no_seed_period_two`, `primitive_period_spectrum`, `all_seed_period_spectrum` | Classify all possible periods, both with and without the coprimality condition. |
| `primitive_period_nine_moduli`, `period_nine_witnesses` | Certify the complete two-modulus list for period 9 and give explicit starting coordinates for each modulus. |

[Lean](../library/periods/Lean/Example.lean) · [Rocq](../library/periods/Rocq/Example.v) · [Isabelle](../library/periods/Isabelle/Example.thy) · [HOL Light](../library/periods/HOLLight/Example.ml) · [Verification records](../library/evidence/2026-12-03/periods/summary.json)

### One starting pair for all eligible moduli

Fix a positive odd target $r$. The pair $(a,b)$ constructed at $D_r$ above has exact period $r$ at **every positive modulus where any coprime pair has exact period $r$**. To see this, take any such modulus $d$. The classification gives $d\mid D_r$, so the chosen pair returns at $r$ modulo $d$. The Fibonacci period at $d$ is either $r$ or $2r$. The odd-period test then makes this return exact. The argument works for every coprime pair returning at $D_r$. All four provers check `odd_maximum_seed_test` and its existence consequence `odd_universal_seed`. [Compare the four proofs](../library/THEOREMS.md#periods)

For $r=9$, take $f=34$, $c=54$, $g=2$, $u=17$ and $v=27$. With $D_9=38$, the construction gives $a=44$ and $b=38a-27=1645$. These coordinates are coprime. Reducing them modulo 19 gives $(6,11)$, and reducing them modulo 38 gives $(6,11)$ there as well. Both residue pairs first return after nine steps.

```sh
python3 -m library.periods.odd_seeds 9
```

The calculator prints the common seed and the complete list of moduli. It factors $D_r$ to enumerate candidates. For each prime $p$ dividing $r$, it excludes every modulus where the seed already returns at $r/p$. Trial division of a large $D_r$ can dominate the running time. [Calculator](../library/periods/odd_seeds.py) · [Checks against direct recurrence orbits](../tests/test_odd_seeds.py)

### How many starting pairs return at an even step?

Fix a positive modulus $d$. There are $d^2$ ordered residue pairs. Write $R_d(n)$ for the number that return to their starting pair after $n$ steps, and $E_d(n)$ for the number whose **first** positive return is at $n$. A pair with period 4, for example, contributes to both $R_d(4)$ and $R_d(24)$, and to $E_d(4)$ alone.

| Number of steps | Number of returning pairs |
| --- | --- |
| $n=4k+2$ | $R_d(n)=\gcd(d,L_{2k+1})^2$ |
| $n=4k$ | $R_d(n)=\gcd(d,F_{2k})\,\gcd(d,5F_{2k})$ |

These formulas include $k=0$. At step 0 every pair returns, and at step 2 only the zero residue pair returns. Both formulas count all pairs, including those whose coordinates share a factor with the modulus.

For the second formula, put $s=F_{2k}$. The return test is $d\mid s(a+3b)$ and $d\mid 5sb$. There are $\gcd(d,5s)$ possible second coordinates. For each one, the shift $a\mapsto a+3b$ runs through every residue once, so exactly $\gcd(d,s)$ first coordinates work. At step $4k+2$ the two tests are simply $d\mid L_{2k+1}a$ and $d\mid L_{2k+1}b$. The formal counting argument uses representatives $1,\ldots,d$, with $d$ representing residue zero.

At step 24, every shorter period dividing 24 divides 12 or 8. A pair returning at both 12 and 8 returns at their gcd, 4. Inclusion and exclusion therefore gives
\[
E_d(24)=R_d(24)-R_d(12)-R_d(8)+R_d(4).
\]
For modulus 24 the four return counts are 576, 64, 9 and 1. So **504 of the 576 starting pairs have exact period 24**. They form 21 cycles of length 24. The calculation works for every positive modulus by substituting the gcd products from the table.

| Declaration | Result |
| --- | --- |
| `shifted_multiple_count`, `shifted_grid_population` | Count solutions to a shifted multiple test and to two simultaneous divisibility conditions on a residue square. |
| `return_population_four_plus_two`, `return_population_four_mul` | Give the counts at every even step. |
| `return_population_twenty_four` | Gives the return count $\gcd(d,144)\gcd(d,720)$. |
| `exact_population_twenty_four_balance`, `exact_population_twenty_four` | Count the pairs of first period 24 by inclusion and exclusion and then by an explicit formula in gcds. |
| `population_mod_twenty_four` | Checks the return count 576 and exact-period count 504 at modulus 24. |

### How many starting pairs return at an odd step?

For odd $n$, let $g=2$ when $3$ divides $n$ and $g=1$ otherwise. Write $L_n$ for the $n$th Lucas number, starting with $L_0=2$ and $L_1=1$. For every positive modulus $d$, the number of ordered pairs returning at step $n$ is
\[
R_d(n)=\gcd(d,g)\,\gcd(d,L_n/g).
\]

The proof also tells us which pairs return. There is one shift $s$ depending only on $n$ such that $(a,b)$ returns modulo $d$ precisely when $d\mid g(a+s b)$ and $d\mid (L_n/g)b$. The second condition admits $\gcd(d,L_n/g)$ choices for $b$. For each such $b$, adding $s b$ permutes the residues for $a$, so the first condition admits $\gcd(d,g)$ choices. The four declarations are `coprime_row_coefficients`, `displacement_row_reduction`, `odd_return_grid_test`, and `return_population_odd`. [Compare the four proofs](../library/THEOREMS.md#periods)

Together with the two even-step formulas above, this determines $R_d(n)$ for every step. To count pairs with **least** period $n>0$, observe that a pair returns at $n$ exactly when its period divides $n$. The calculator inverts this divisor sum by inclusion and exclusion over the distinct prime factors of $n$. Computing a return count uses modular fast doubling. Asking for an exact period count also incurs the cost of factoring the step by trial division.

For example, $L_9=76$ and $g=2$. At modulus 38, exactly $\gcd(38,2)\gcd(38,38)=76$ pairs return at step 9. Of these, four already return at step 3. The remaining 72 pairs form eight cycles of length nine.

```sh
python3 -m library.periods.return_population 38 9         # 76
python3 -m library.periods.return_population 38 9 --exact # 72
```

[Calculator](../library/periods/return_population.py) · [Independent checks by enumerating orbits](../tests/test_return_population.py)

### How many pairs have a specified least period?

Suppose we want pairs that return after $n$ steps and miss every step in a list $K$. Write $S_d(n,K)$ for their number modulo $d$. With no exclusions the answer is $R_d(n)$, given by the three gcd formulas above. Adding step $k$ to the exclusion list gives
\[
S_d(n,k::K)=S_d(n,K)-S_d(\gcd(n,k),K).
\]
The subtracted pairs return at both $n$ and $k$. This is equivalent to returning at their gcd because the period of a given pair divides every step at which it returns. Both terms already enforce the same remaining exclusions. This argument allows repeated steps, steps in any order, and steps that do not divide $n$.

For the **least period** $n>0$, take the list of $n/p$ for the distinct primes $p$ dividing $n$. Every proper divisor of $n$ divides at least one such index. At $n=1$ the list is empty. The four provers certify the fixed-count formula, the subtraction identity, the recursive algorithm, and its equality to the exact-period population. Their declaration names are `return_population_formula`, `return_exclusion_balance`, `return_exclusion_count`, and `exact_population_sieve`. [Compare the proofs](../library/THEOREMS.md#periods)

At modulus 44, all 1,936 starting pairs return after 30 steps. The prime divisors of 30 give exclusions 15, 10, and 6. Expanding the recurrence gives
\[
E_{44}(30)=1936-44-121-16+11+4+1-1=1770.
\]
These pairs form 59 cycles of length 30. Excluding only steps 6 and 10 also keeps 30 pairs of least period 15.

```sh
python3 -m library.periods.return_population 44 30 --exact         # 1770
python3 -m library.periods.return_population 44 30 --exclude 6 10 # 1800
```

The Python implementation combines terms with equal gcd indices before evaluating the return counts. Its orbit tests compute every cycle directly for comparison. [Calculator](../library/periods/return_population.py) · [Tests](../tests/test_return_population.py)

### How do return counts change with the modulus?

Fix a step $n$. The preceding return formulas give two nonnegative integers $s,u$ depending only on $n$, with $R_d(n)=\gcd(d,s)\gcd(d,u)$ for every positive modulus $d$. This determines exactly how the population changes when $d$ is replaced by $dt$. Cancel the part of each factor already seen at $d$. The multiplier is
\[
\frac{R_{dt}(n)}{R_d(n)}
 = \gcd\!\left(t,\frac{s}{\gcd(d,s)}\right)
   \gcd\!\left(t,\frac{u}{\gcd(d,u)}\right).
\]
Indeed, writing $g=\gcd(d,s)$ leaves $d/g$ coprime to $s/g$. Hence $\gcd(dt,s)=g\gcd(t,s/g)$. The same argument applies to $u$. At step zero both factors are zero and the multiplier is $t^2$, as expected for the whole residue square.

For a prime lift $t=p$, each of the two gcds contributes $p$ precisely when $p$ divides the corresponding quotient. At $n=20$, the factors are $F_{10}=55$ and $5F_{10}=275$. Multiplying the modulus by five therefore gives all three possible multipliers along a single sequence.

| Modulus $d$ | Returning pairs at step 20 | Multiplier from $d$ to $5d$ |
|---:|---:|---:|
| 1 | 1 | 25 |
| 5 | 25 | 5 |
| 25 | 125 | 1 |

For **coprime** moduli $d,t$ the count factors as $R_{dt}(n)=R_d(n)R_t(n)$. Thus all 3,025 pairs modulo 55 return at step 20, since all 25 pairs modulo 5 and all 121 pairs modulo 11 do. For **least-period** counts, local periods can combine by least common multiple. For example, modulo 4 and 11 there are no pairs of least period 30, while modulo 44 there are 1,770.

```sh
python3 -m library.periods.return_population 5 20 --lift-factor 5    # 5
python3 -m library.periods.return_population 25 20 --lift-factor 5   # 1
```

The formal declarations are `return_population_factors`, `gcd_modulus_lift`, `return_population_lift`, `return_population_coprime_product`, and `return_population_prime_multiplier`. [Compare the four proofs](../library/THEOREMS.md#periods) · [Calculator](../library/periods/return_population.py) · [Direct orbit checks](../tests/test_return_population.py)

### Which moduli have a prescribed number of returning pairs?

Fix a positive step $n$, with displacement factors $s,u$ from the preceding formulas. Both are positive and $s\mid u$. Set $e=\gcd(d,u)$. The count at modulus $d$ is $e\gcd(e,s)$. Every divisor $e$ of $u$ occurs, beginning at modulus $d=e$, and distinct divisors give distinct counts. There are therefore exactly as many possible counts as positive divisors of $u$.

To recover $e$ from an observed count $H$, let $x=\gcd(d,s)=\gcd(e,s)$. Write $e=xa$ and $s=xb$. Then $a$ and $b$ are coprime, so
\[
\gcd(H,s^2)=\gcd(x^2a,x^2b^2)=x^2.
\]
For a proposed $H>0$, check that $\gcd(H,s^2)$ is a square, take its integer square root $x$, and put $e=H/x$. The count occurs exactly when $e\mid u$ and $e\gcd(e,s)=H$. All solutions then satisfy $\gcd(d,u)=e$. This calculation requires no factorization.

The **largest count is $su$**, attained precisely at the positive multiples of $u$. Also, $u$ is the **least positive period of the count as the modulus varies**. Adding $u$ preserves the gcd class. Conversely, if a shift $h$ preserves every count, then $u+h$ must attain the same maximum as $u$, forcing $u\mid h$.

At step 9, the factors are 2 and 38. The entire classification is small enough to write out.

| $\gcd(d,38)$ | Returning pairs | Moduli attaining that count |
|---:|---:|---|
| 1 | 1 | Odd and indivisible by 19 |
| 2 | 4 | Even and indivisible by 19 |
| 19 | 19 | Odd multiples of 19 |
| 38 | 76 | Multiples of 38 |

The class with 19 pairs includes moduli 19, 57, and 95. A request for 38 pairs has no solution. At step zero every seed returns, so the count is $d^2$, with no finite maximum.

```sh
python3 -m library.periods.population_inverse 9       # maximum 76 at multiples of 38
python3 -m library.periods.population_inverse 9 19    # gcd(d, 38) = 19
python3 -m library.periods.population_inverse 9 38    # no solution
```

The seven declarations are `population_factors_ordered`, `population_count_square`, `return_population_signature`, `return_population_equal_iff`, `return_population_maximum`, `return_population_modulus_period`, and `return_population_inverse_class`. [Compare proofs](../library/THEOREMS.md#periods) · [Inverse calculator](../library/periods/population_inverse.py) · [Independent recurrence tests](../tests/test_population_inverse.py)

### Which moduli give a fixed starting pair exact period N?

Fix nonnegative starting coordinates $(a,b)$ and a positive target $N$. Write
$(a_n,b_n)$ for the pair after $n$ additions, starting with $(a_0,b_0)=(a,b)$. Define
\[
G_n=\gcd(|a_n-a|,|b_n-b|).
\]
A positive modulus $d$ makes the pair return at step $n$ precisely when $d$ divides both coordinate changes, or equivalently when $d\mid G_n$.

For a nonzero pair, the complete list of moduli with **first** return at $N$ is
\[
\{d>0:d\mid G_N\text{ and }d\nmid G_{N/q}\text{ for every prime }q\mid N\}.
\]
To see why the prime tests suffice, suppose a shorter period $r$ divides $N$.
Then $N/r>1$ has a prime divisor $q$, so $r$ divides $N/q$. The pair would already have returned at that test index.

**Whenever the list is nonempty, its largest member is $G_N$.** Indeed, a qualifying $d$ divides $G_N$. If $G_N$ divided one of the excluded factors, $d$ would divide it too. This gives an existence test without enumerating divisors. For $N=1$ there are no exclusions, and $G_1=\gcd(a,b)$. The zero pair is fixed at every modulus, giving all positive moduli for target 1 and none for any other target.

| Seed and target | $G_N$ | Exclusions | Complete result |
| --- | ---: | --- | --- |
| $(1,4)$, $N=15$ | 22 | Remove divisors of $G_3=2$ and $G_5=11$ | Modulus 22 alone |
| $(1,5)$, $N=15$ | 2 | Remove divisors of $G_3=2$ and $G_5=1$ | Empty |

All four implementations can generate the ascending list. The default enumerator tests the proper divisors of $N$ and scans $1$ through $G_N$. If the prime divisors of $N$ are known, supply only the cut indices $N/q$ to the shorter sieve. The correctness theorem allows extra positive indices below $N$ and repeated cuts. Testing whether the list is empty or finding its maximum requires only the gcd and prime tests above.

HOL Light computes $G_n$ from the original coordinate changes. Lean, Rocq and Isabelle compute the same number after one extra recurrence step. The displacement vector $(u,v)$ becomes $(v,u+v)$, which preserves its common divisors. The [source comparison](../library/THEOREMS.md#periods) links the declarations in all four systems.

| Shared declaration | Result |
| --- | --- |
| `seed_return_factor_test`, `seed_return_factor_positive` | Characterize returns by divisibility and prove positivity of the bound. |
| `seed_prime_preimage`, `seed_maximum_preimage`, `seed_preimage_exists` | Characterize exact periods, attain the maximum when a modulus exists, and decide existence. |
| `seed_preimage_sieve`, `seed_period_moduli_complete` | Certify the configurable sieve and the default complete enumerator. |
| `seed_period_fifteen_examples`, `zero_seed_preimage` | Compute both period-15 lists and settle the exceptional zero pair. |

### Counting exact-period moduli

For a fixed nonzero seed, let $E(n)$ count the positive moduli with exact period $n$, and let $G_n$ be the gcd of the two displacements defined above. Write $\tau(m)$ for the number of positive divisors of $m$. Every modulus returning at step $n$ has a unique exact period dividing $n$. Conversely, each modulus of exact period $k$ returns at every multiple of $k$. The resulting disjoint partition gives
\[
  \tau(G_n)=\sum_{k\mid n}E(k).
\]
This already gives a counting algorithm. Visit the divisors of the target in increasing order. At each $k$, subtract the counts at its proper divisors from $\tau(G_k)$. The initial value is $E(1)=\tau(\gcd(a,b))$.

Möbius inversion gives the following signed sum.
\[
  E(n)=\sum_{q\mid n}\mu(q)\,\tau(G_{n/q}).
\]
Only square-free divisors $q$ contribute. A product of an even number of distinct primes contributes with sign $+1$, and a product of an odd number contributes with sign $-1$. This includes $q=1$ with sign $+1$.

For $n=24$, the contributing divisors are $1,2,3,6$. Thus $E(24)=\tau(G_{24})-\tau(G_{12})-\tau(G_8)+\tau(G_4)$. The earlier fourfold return formula gives $G_{24}=144w$, $G_{12}=8w$, $G_8=3w$ and $G_4=w$, where $w=\gcd(a+3b,5b)$.

| Starting pair | $w$ | Counts at steps 24, 12, 8, 4 | Moduli of exact period 24 |
|---|---:|---|---:|
| Fibonacci $(0,1)$ | 1 | $15-4-2+1$ | 10 |
| Lucas $(2,1)$ | 5 | $30-8-4+2$ | 20 |
| $(3,3)$ | 3 | $20-8-3+2$ | 11 |

The [Python counter](../library/periods/count_moduli.py) uses fast doubling for the Fibonacci pairs, trial division for factorization, and one divisor count per square-free divisor of $n$. Its running time can be dominated by factoring large return gcds. Run the counter from the repository root.

```sh
python3 library/periods/count_moduli.py 2 1 24
```

The result is `20`. At period 120 the counter gives **874** Fibonacci moduli and **1,306** Lucas moduli. An independent calculation checked both values by taking every divisor of the step-120 return gcd and iterating the recurrence until its first return. The zero seed returns `infinitely many` for period 1 and `0` for every larger period.

| Mathematical result | Formal declarations |
|---|---|
| Disjoint partition and divisor sum | `seed_return_moduli_partition`, `seed_modulus_count_sum` in Lean, Rocq and Isabelle. HOL Light checks `PERIOD_MODULI_PARTITION` and `PERIOD_MODULUS_COUNT_SUM`. |
| Signed Möbius sum for every positive target | Lean checks `seed_modulus_count_moebius` over the integers. HOL Light checks `PERIOD_MODULUS_COUNT_MOBIUS` with the finite counts embedded into the reals. |
| Period-24 formula and Fibonacci/Lucas counts | `seed_modulus_count_24_formula`, `seed_modulus_count_twenty_four` in Lean, Rocq and Isabelle. HOL Light checks `PERIOD_MODULUS_COUNT_24_FORMULA` and `PERIOD_MODULUS_COUNT_TWENTY_FOUR`. |

The [source comparison](../library/THEOREMS.md#periods) links the proof bodies. The executable is checked against direct recurrence iteration for all 24 nonzero seeds in $\{0,1,2,3,4\}^2$ through target period 24. The zero seed has separate tests.

## From the first zero to the exact period

For any positive modulus d, let r be the first positive index with F(r) divisible by d. This is the *rank of apparition*. Let p be the first positive index where the pair (F(p), F(p+1)) returns to (0,1) modulo d. This is the *Pisano period*. Knowing r leaves just three possibilities for p. Read the next Fibonacci residue s = F(r+1) mod d to pick the exact answer.

| Test, in order | Exact period | Example |
|---|---|---|
| s ≡ 1 (mod d) | r | Modulo 2 the first zero is F(3)=2, and F(4)=3 ≡ 1. The period is 3. |
| Otherwise, s² ≡ 1 (mod d) | 2r | Modulo 3 the first zero is F(4)=3. The next residue is 2, whose square is 1 modulo 3. The period is 8. |
| Otherwise | 4r | Modulo 5 the first zero is F(5)=5. The next residue is 3, whose square is 4 modulo 5. The period is 20. |

After r steps the pair is (0,s) modulo d. The recurrence is linear, so each further block of r steps multiplies the pair by s. At step kr the pair is (0,sᵏ). Cassini's identity gives s⁴ ≡ 1, so four blocks always give a return. To see why every return p is a multiple of r, suppose p falls strictly between two multiples of r. The next multiple is a zero less than r steps after p. Returning to the starting pair at p would put a positive zero at that same distance from the start, contradicting the definition of r.

Parity gives a shortcut. For even r, two blocks always suffice. For odd r, a two-block return forces d to divide 2. Thus an odd rank and d>2 force the exact period 4r. Modulus 2 in the table shows why the condition on d matters.

| Declarations | What they establish |
|---|---|
| `scale_orbit`, `zero_shift`, `zero_multiple_state` | Scaling commutes with every recurrence update. A zero shifts the subsequent sequence by a scalar and gives the full pair at each block boundary. |
| `cassini_even_odd`, `cassini_unit`, `zero_fourth_power` | Track the alternating sign of Cassini using natural numbers, then deduce s⁴ ≡ 1 at any zero. |
| `zero_block_return`, `four_blocks_return` | Return after k blocks is equivalent to sᵏ ≡ 1. Four blocks suffice even when the given zero is later than the first one. |
| `rank_divides_return`, `return_from_rank` | Every return index n is divisible by r. Among those multiples, exactly the indices with s⁽ⁿ⁄ʳ⁾ ≡ 1 give returns. |
| `rank_period_options`, `rank_period_decision`, `period_from_rank`, `period_from_multiplier` | Prove the three possibilities, certify the exact period from the first zero, and compute it from the next residue. |
| `even_hit_double_return`, `odd_hit_double_obstruction`, `odd_rank_period` | Determine when parity forces or rules out a two-block return and prove the odd-rank formula. |
| `bounded_rank_period` | For every d>0 there exist a first zero and an exact period, both at most d², satisfying the three-way classification. |

[Lean proofs](../library/periods/Lean/Example.lean) · [Rocq proofs](../library/periods/Rocq/Example.v) · [Isabelle proofs](../library/periods/Isabelle/Example.thy) · [HOL Light proofs](../library/periods/HOLLight/Example.ml)

### Counting Fibonacci zeros in any interval

For a positive modulus $d$, write $r$ for the first positive index with $d\mid F_r$. The Fibonacci numbers divisible by $d$ occur exactly at multiples of $r$. In a window of $h$ steps starting just after index $t$, their number is

$$
\#\{n:t<n\le t+h,\ d\mid F_n\}
=\left\lfloor\frac{t+h}{r}\right\rfloor-\left\lfloor\frac{t}{r}\right\rfloor.
$$

For example, modulo 8 the first zero occurs at index 6. The window $(6,24]$ contains zeros at indices 12, 18 and 24. An empty window has count zero. Modulo 1 every index is a zero and the formula gives $h$.

If $p$ is the Pisano period, any $p$ consecutive indices contain exactly $p/r$ zeros. This quotient is always 1, 2 or 4. Moduli 4, 3 and 5 realize the three counts, with $(r,p)$ equal to $(6,6)$, $(4,8)$ and $(5,20)$ respectively.

For $d>2$, knowing $r$ also gives a short algorithm for $p$. An odd $r$ gives $4r$ immediately. For even $r$, compute $F_{r+1}\bmod d$. A residue of 1 gives period $r$ and any other residue gives $2r$.

From the repository root, run the following example to obtain rank 6, period 12 and a count of 3.

```sh
python3 -m library.periods.zero_window 8 6 18
```

The calculator scans up to the first zero once. Supplying `--rank 6` replaces that scan with a certificate check using fast doubling at the candidate index and its prime cofactors. Both modes use two integer divisions to count the window, regardless of its length.

| Declaration | Result |
|---|---|
| `zero_shift_iff`, `first_hit_zero_iff` | Shifting by a zero index preserves divisibility in both directions. The first positive zero divides exactly the zero indices. |
| `zero_window_count` | Counts the zeros in $(t,t+h]$. |
| `zero_cycle_count`, `zero_cycle_multiplicity` | Gives the exact count over a full cycle at every offset and classifies its possible values. |
| `rank_single_test` | Recovers the exact period for $d>2$ from rank parity and at most one residue comparison. |

[Four-prover source comparison](../library/THEOREMS.md#periods)

## Least common multiples of Fibonacci numbers

Write $L(S)$ for the lcm of the Fibonacci numbers whose indices occur in a
finite list $S$. To decide whether $F_n$ divides $L(S)$, it suffices to check
the indices. The answer is yes exactly when $n=1$, $n=2$, or some member of
$S$ is a multiple of $n$. The empty list represents 1. Any list containing
zero represents 0, and $F_0$ divides that value exactly when the list contains
zero.

For every $n\ge3$, some prime power divides $F_n$ for the first time at
index $n$. Carmichael's theorem supplies a prime except at 6 and 12.
At 6, the power 8 works. At 12, the power 16 works. If this witness divides
an lcm, one of its terms contains the full prime power, so its index is a
multiple of $n$. Conversely, if $n$ divides $m$, then $F_n$ divides $F_m$.
In particular the lcm through $F_n$ grows at every new index from 3 onward.

For a canonical representation, discard indices 1 and 2, discard duplicates,
and keep only indices maximal under divisibility. For example, 3, 4, and 6
each divide 12. The list $[3,4,6,8,12]$ reduces to $[8,12]$, representing
$\operatorname{lcm}(21,144)=1008$. Two reduced lists represent the same
integer exactly when they have the same index set. To see why, start with
an index in the first list. It divides an index in the second, which divides
an index back in the first. Maximality forces all three indices to be equal.

From the repository root, the calculator uses only integer divisibility on
indices, even when the associated Fibonacci numbers are too large to construct.

```sh
python3 -m library.sequence.lcm_indices 3 4 6 8 12
# [8, 12]
python3 -m library.sequence.lcm_indices 8 12 --divides 16 36
# yes
```

| Declaration | What it proves |
|---|---|
| `fib_prime_power_rank_iff` | Exactly the indices from 3 onward are first positive zeros for some prime power. |
| `fib_dvd_list_lcm` | One Fibonacci number divides a finite Fibonacci lcm exactly by the index test. |
| `fib_list_lcm_dvd_iff` | An lcm divides another if every nonunit index on the left divides some index on the right. |
| `fib_list_lcm_redundant` | The same test decides whether adding one term preserves the lcm. |
| `fib_prefix_lcm_strict` | Extending a positive prefix by one term increases the lcm exactly when the new index is at least 3. |
| `fib_list_lcm_antichain_unique` | Reduced lists with equal lcms contain the same indices. |

[Four proofs of each declaration](../library/THEOREMS.md#sequence) · [Index calculator](../library/sequence/lcm_indices.py)
