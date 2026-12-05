# 8. Represent a number as a sum of Fibonacci numbers

Every natural number has exactly one representation as a sum of distinct, nonconsecutive Fibonacci numbers with indices at least 2. Use F₂ = 1, F₃ = 2, F₄ = 3 and write the indices in descending order. Starting at index 2 gives the weight 1 a single name. Zero has the empty list. [Lean](../library/zeckendorf/Lean/Example.lean) · [Rocq](../library/zeckendorf/Rocq/Example.v) · [Isabelle](../library/zeckendorf/Isabelle/Example.thy)

## How the encoder handles 100

The first Fibonacci weight above 100 is F₁₂ = 144. Scan downward from F₁₁, taking a term whenever it fits the remaining value.

| Remaining value | Largest weight that fits | Remainder |
|---:|---:|---:|
| 100 | F₁₁ = 89 | 11 |
| 11 | F₆ = 8 | 3 |
| 3 | F₄ = 3 | 0 |

The encoder returns **[11, 6, 4]**. The theorem `encode_hundred` checks this computation. The general proof explains why choosing a term always leaves room to skip its neighbor. If Fᵢ ≤ n < Fᵢ₊₁, the recurrence Fᵢ₊₁ = Fᵢ + Fᵢ₋₁ gives n − Fᵢ < Fᵢ₋₁.

## Why the answer is unique

A valid list beginning at index i represents a value in the interval from Fᵢ inclusive to Fᵢ₊₁ exclusive. Consequently, when two lists first differ, the one with the larger index at that position has the larger value. If one list ends after their common prefix, the remaining terms in the longer list have positive value. This proves that lexicographic order on valid descending index lists agrees with numerical order. In particular, two different valid lists cannot represent the same number.

The same bound gives an exact count. With w available indices, from 2 through w+1, valid lists represent precisely the integers from 0 through F(w+2)−1. For w=4 the eight lists in numerical order are **[], [2], [3], [4], [4,2], [5], [5,2], [5,3]**. For w=0 there is one list, representing zero.

## Which integers begin with a given prefix?

Take a nonempty list of decreasing indices with gaps of at least two, all at least 2. Write $B$ for the sum of its Fibonacci weights and $i$ for its last index. The integers whose representation begins with that entire list are precisely

$$B \le n < B + F_{i-1}.$$

To construct the representation of any integer in the interval, append the greedy representation of $n-B$ to the prefix. Indeed, the next allowed index is at most $i-2$, so the suffix can represent every integer from zero through $F_{i-1}-1$ exactly once. For an empty prefix every natural number qualifies.

For example, the prefix $[11,6]$ has weight $89+8=97$. Its five possible suffixes are $[]$, $[2]$, $[3]$, $[4]$, and $[4,2]$, giving 97 through 101 in order. At 102 the representation is $[11,7]$. Run the calculator from the repository root.

```sh
python3 -m library.zeckendorf.prefix_interval 11 6
# 97 <= n < 102 (5 representations)
```

Lean, Rocq, Isabelle and HOL Light prove the interval and the construction for arbitrary valid prefixes. [Theorem comparison](../library/THEOREMS.md#zeckendorf) · [Calculator](../library/zeckendorf/prefix_interval.py)

## How many numbers use exactly k summands?

With w available indices, the inputs are the integers 0 ≤ n < F(w+2). The number with exactly k summands is **C(w+1−k, k)**. Here C is the binomial coefficient, and a count outside 2k ≤ w+1 is zero. Zero itself is the unique input with no summands.

For example, with indices 2 through 7, there are 21 inputs from 0 through 20.

| Summands per input | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Number of inputs | 1 | 6 | 10 | 4 |
| Summands contributed | 0 | 6 | 20 | 12 |

The proof splits the list of representations at its largest available weight. If that weight is absent, the smaller indices remain available. If it is present, the adjacent index is skipped and the tail has one fewer summand. The two counts satisfy Pascal’s recurrence. At width 2m, exactly m+1 inputs attain the maximum of m summands. At width 2m+1, exactly one input attains the maximum of m+1.

## Counting all summands below a cutoff

Write T(w) for the number of summands across all inputs below F(w+2). The split at the largest weight gives T(w+2) = T(w+1) + T(w) + F(w+2). The last term counts the extra leading summand once for each possible tail. Solving the recurrence gives the exact identity

**5T(w) = (2w+2)F(w) + wF(w+1).**

At width 6, the table gives T(6) = 38. The formula gives the same total, (14×8 + 6×13)/5 = 38.

For any cutoff N, use its canonical indices in descending order. At index i, after h larger indices have been processed, add T(i−2) + hF(i). The first term counts summands in the block that omits i. The second counts the h fixed summands on each of the F(i) inputs in that block. Taking these blocks in order covers exactly the integers from 0 through N−1.

For N=100 the encoder returns [11,6,4]. The three contributions are T(9) = 235, T(4)+F(6) = 18 and T(2)+2F(4) = 8. Together they give **261 summands across the representations of 0 through 99**. The digit algorithm evaluates T by its closed formula.

## Count and select numbers with exactly k summands

Let C(N,k) count the integers from 0 through N−1 with exactly k summands. For a cutoff whose leading index is i, split its range at Fᵢ. The lower block contributes **binom(i−1−k, k)** from indices 2 through i−1. In the upper block each representation starts with i, so count tails with k−1 summands below the remainder N−Fᵢ. When k=0 the upper block contributes zero. An empty cutoff has count zero for every k. The implementation truncates negative upper binomial arguments to zero, which gives zero for the affected positive values of k.

For N=100 the digits are [11,6,4]. Counting three-summand representations gives binom(7,3) + binom(3,2) + binom(2,1) = 35 + 3 + 2 = **40**. All counts below 100 are shown here. Six summands would require at least indices 2, 4, 6, 8, 10 and 12, which already exceed this cutoff.

| Number of summands k | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| C(100,k) | 1 | 10 | 33 | 40 | 15 | 1 |

For a number with **exactly k summands**, C(N,k) is also its zero-based rank among all k-summand numbers in numerical order. Write its indices in increasing order as a₁,…,aₖ. The rank has the explicit formula **Σⱼ binom(aⱼ−j−1, j)**, with j running from 1 through k. For 100 the formula gives rank 40, so 100 itself is the 41st three-summand number.

To select a number by rank, first check that the requested rank r is below C(N,k). At each width, count the lower block with a binomial coefficient. If r falls there, omit the largest index. Otherwise take that index, subtract the lower-block count from r and skip its neighboring index. Each step reduces the remaining width. The correctness proof shows that every valid rank returns the unique number with that rank, and an out-of-range rank returns no number. Among three-summand numbers below 100, rank 0 returns 12, rank 39 returns 99 and rank 40 returns no number.

### Counting and selecting within a fixed prefix

Fix a canonical prefix with value $B$, length $h$ and last index $i$. Let $w=\max(0,i-3)$ be the number of indices available to the suffix. Exactly $\binom{w+1-k}{k}$ integers begin with this prefix and have $h+k$ summands, taking the count as zero when $2k>w+1$. For a partial interval of length $r \le F_{i-1}$, the corresponding count is $C(r,k)$. Thus the rank of a suffix increases by exactly $C(B,h+k)$ when the prefix is attached. The selection theorem uses this same shift to recover the integer at the requested global rank.

For $[11,6]$, the five completions have total summand counts 2, 3, 3, 3 and 4 in numerical order. The three-summand class contains 98, 99 and 100. Its local ranks are 0, 1 and 2. Run the same queries for any valid nonempty prefix.

```sh
python3 -m library.zeckendorf.prefix_interval 11 6 --summands 3
# 3
python3 -m library.zeckendorf.prefix_interval 11 6 --summands 3 --rank 1
# 99
```

## Even and odd summand counts

Below 21, the table above gives 11 inputs with an even number of summands (1 + 10) and 10 with an odd number (6 + 4). Write D(N) for the even count minus the odd count among 0 ≤ n < N. Zero contributes to the even count. At Fibonacci cutoffs, the difference repeats every six **indices**.

| w modulo 6 | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| D(F(w+2)) | +1 | 0 | −1 | −1 | 0 | +1 |

To see where the cycle comes from, give each representation with k summands the weight zᵏ. Let P(w) be the sum of these weights below F(w+2). Then P(0) = 1, P(1) = 1+z and P(w+2) = P(w+1) + zP(w). The factor z accounts for using the largest index. At z = −1 each even length contributes +1 and each odd length contributes −1. Applying the recurrence twice gives P(w+3) = −P(w), which explains the six-step cycle.

For an arbitrary cutoff N, the same split computes the weighted sum directly from its descending canonical indices. The empty list returns 0. At a leading index i, add P(i−2) to z times the result for the tail. For z = −1 this gives an alternating sum of table entries, each of absolute value at most 1. Hence **|D(N)| is at most the number of summands in N**.

Both signs attain this bound. For example, 26 = F₈ + F₅ gives D(26) = +2, while 6 = F₅ + F₂ gives D(6) = −2. To extend either example, prepend the previous leading pair with both indices increased by six. Every new pair adds two summands and increases the absolute discrepancy by two. For each m ≥ 0 there are cutoffs with exactly 2m summands giving D = +2m and D = −2m.

### Which differences occur at a fixed summand count?

As N ranges over cutoffs with exactly k summands, **D(N) takes every integer value from −k through +k**. For k = 2, the following five cutoffs exhibit the whole range.

| Cutoff N | 4 | 7 | 10 | 11 | 16 |
|---|---:|---:|---:|---:|---:|
| Indices of N | [4, 2] | [5, 3] | [6, 3] | [6, 4] | [7, 4] |
| D(N) | −2 | −1 | 0 | +1 | +2 |

To construct a list with k+1 summands and prescribed difference d, choose s = −1, 0 or +1 according to the sign of d. The target for the k-summand tail is s−d, which lies between −k and k. Choose a new leading index i large enough to leave a gap above that tail and with P(i−2) = s at z = −1. The six-step table supplies arbitrarily large indices for each choice of s. The digit formula then gives D = s−(s−d) = d. The empty list starts the induction at k = 0.

## Find a theorem

| Declarations | What they prove |
|---|---|
| `value_bound`, `head_interval` | Bound the sum from its allowed indices and locate a nonempty representation between consecutive Fibonacci weights. |
| `cutoff_spec`, `greedy_bounded` | The upward search finds the first excluded weight. The downward scan returns a valid list with the requested sum when the value fits its width. |
| `encode_canonical`, `value_encode` | For every natural number, encoding produces a valid list and summing its weights returns the input. |
| `lex_order`, `value_injective` | Comparing two valid lists compares their values. Equality of values forces equality of the entire list. |
| `encode_value`, `zeckendorf_unique`, `encode_hundred` | Encoding a valid list’s sum recovers the list. Every natural number has exactly one such list. The example at 100 computes the indices. |
| `bounded_iff`, `greedy_value` | A canonical representation fits an index bound exactly when its value fits the corresponding range. The greedy scan at any sufficient width recovers that representation. |
| `enumeration_spec`, `enumeration_count` | The finite enumeration covers exactly the valid lists of the given width and has exactly F(w+2) entries, with no duplicates. |
| `encode_prefix`, `enumeration_split` | Prepend a leading index to a sufficiently small encoded remainder and split the full enumeration into two ordered lists. |
| `weight_zero`, `weight_step`, `weight_binomial` | Count by summand number using the empty representation, the two-block recurrence and the binomial formula. |
| `weight_possible`, `maximal_weight_counts` | Determine the possible summand counts and how many inputs attain the maximum for even and odd widths. |
| `value_append`, `prefix_tail_bound`, `prefix_completion`, `prefix_interval`, `prefix_interval_example` | Determine the exact interval and recover the suffix for every valid nonempty prefix. |
| `prefix_count_shift`, `prefix_weight_count`, `prefix_select_shift` | Count completions with a prescribed summand count and translate suffix ranks into global ranks. |
| `total_weight_step`, `total_weight_formula` | Prove the recurrence and closed form for the total summand count below a Fibonacci cutoff. |
| `cumulative_block`, `digit_sum_correct`, `cumulative_from_digits`, `cumulative_hundred` | Sum across a partially filled block, prove the digit algorithm correct for any cutoff and evaluate it at 100. |
| `prefix_rows_block`, `count_block`, `count_fibonacci` | Split a partial interval at a Fibonacci number and derive its count from a full binomial block and a tail count. |
| `digit_count_correct`, `count_from_digits`, `count_hundred` | Compute exact counts by summand number from a cutoff’s digits and check the six counts below 100. |
| `count_next`, `count_mono`, `count_strict`, `rank_unique` | Prove the one-step increment and establish a unique represented number for every rank below the cutoff count. |
| `combinadic_sum`, `combinadic_rank` | Express the numerical rank as a sum of binomial coefficients over the occupied indices. |
| `unrank_inverse`, `select_spec`, `select_out_of_range`, `select_hundred` | Invert the rank by a block search, characterize successful and out-of-range queries, and check both ends of a three-summand example. |
| `eval_prepend`, `width_polynomial`, `prefix_polynomial_block` | Evaluate the weights of full and partial blocks by splitting at the largest index. |
| `digit_eval_correct`, `prefix_from_digits` | Compute the weighted prefix sum from any canonical list or the encoded cutoff. |
| `parity_difference`, `parity_shift_three`, `parity_period_six`, `parity_cycle`, `fibonacci_parity_balance` | Interpret the signed count and determine its exact value at every Fibonacci cutoff. |
| `parity_digit_bound`, `prefix_parity_bound` | Bound the absolute discrepancy by the cutoff’s summand count. |
| `parity_chain_valid`, `parity_chain_values`, `parity_bound_attained` | Construct canonical cutoffs attaining the upper and lower bounds for every even summand count. |
| `parity_extend`, `parity_digit_spectrum`, `prefix_parity_spectrum` | Choose a new leading index with any of the three contributions and characterize every possible discrepancy for exactly k summands. |

## What HOL Light checks

HOL Light proves that its greedy encoder and value function are mutual inverses on canonical lists. It also constructs the permitted lists directly. At width 0 its list contains just the empty representation. At width 1 it contains the empty representation and [2]. To reach width w+2 it first takes the width w+1 lists, then prepends index w+3 to each width w list. The proof checks that this construction includes every permitted list exactly once. Summing (−1)ᵏ over those lists gives the number of even-length lists minus the number of odd-length lists.

| HOL Light declarations | Result |
|---|---|
| `ZLEGAL_SMALL`, `ZLEGAL_SPLIT`, `ZROWS_BASE`, `ZROWS_SPEC` | Characterize the allowed lists at small widths, split them at the largest index and prove exact membership at every width. |
| `ZROWS_DISTINCT`, `ZROWS_SIZE` | Prove that each list appears once and that the counts start at 1 and 2 and satisfy the Fibonacci recurrence. |
| `ZWEIGHT_APPEND`, `ZWEIGHT_PREPEND`, `ZWIDTH_STEP` | Prove the recurrence for every integer weight. |
| `ZPARITY_COUNT`, `ZPARITY_THREE`, `ZPARITY_SIX`, `ZPARITY_SEEDS`, `ZPARITY_RESIDUE` | Identify the signed count, prove the period, check the six initial values and reduce every width to its residue. |
| `ZCLASS_MEM`, `ZCLASS_BASE`, `ZCLASS_SPLIT`, `ZCLASS_SIZE`, `ZCLASS_DISTINCT` | Identify the lists at a fixed width and summand count, prove their count recurrence and exclude repeated lists. |
| `ZPICK_INDEX`, `ZPICK_VALID`, `ZPICK_COVERS`, `ZPICK_INJECTIVE` | The selector returns the list at the given position in the filtered enumeration. Every permitted list has exactly one valid rank. |

HOL Light proves that its width selector retrieves the row at the numerical rank, then evaluates that row to select an integer below an arbitrary cutoff. All four systems also prove the cumulative summand formula and characterize the discrepancy between the even and odd counts at every summand count. [HOL Light source](../library/zeckendorf/HOLLight/Example.ml)

Run all four checks from the repository root with `python3 verify.py --example zeckendorf --systems lean4 coq isabelle hol_light --output verification-output/zeckendorf`. [Verification record](../library/evidence/2026-12-03/zeckendorf/summary.json) · [Course index](README.md)
