# Coverage and assumptions

`phi=(1+sqrt(5))/2`, `psi=(1-sqrt(5))/2`; Fibonacci starts 0,1 and Lucas starts 2,1.

The original collection has 21 entries in the generated four-prover comparison. Each entry links to the named declaration and the measured proof length for all four assistants. [Fibonacci source comparison](library/THEOREMS.md#fibonacci)

| Result | Scope and indexing |
|---|---|
| Golden-ratio roots | Both satisfy $r^2=r+1$. Their sum is one, their product is $-1$ and their difference is $\sqrt5$. The positive root exceeds one. |
| Fibonacci and Lucas Binet formulas | Hold for every natural index, including zero. The sequence values are cast from naturals into the reals. |
| Cassini and Pell–Lucas | The proof assistants use equivalent Cassini forms with an index shift. The Pell–Lucas identity uses the real casts of both sequences. |
| Positive matrix powers | For $n\ge1$, the four entries of $Q^n$ are $F_{n+1}, F_n, F_n, F_{n-1}$ in row-major order. Isabelle and HOL Light state the result at exponent $k+1$. |
| Diagonalization | Lean's original theorem uses matrix invertibility. The other three provide a matrix and a two-sided inverse. All four also check the entries of the same explicit basis and inverse, and prove the powered diagonal formula for every $n\ge0$. |
| Characteristic polynomial | Every real $x$ satisfies $\det(xI-Q^n)=(x-\varphi^n)(x-\psi^n)=x^2-L_nx+(-1)^n$. The discriminant is $5F_n^2$. The roots coincide exactly at $n=0$. |
| Worked values | The sum of the first ten Fibonacci numbers is 143, $L_7=29$, $L_8=47$ and the tenth matrix power has characteristic polynomial $x^2-123x+1$. |

Lean uses Mathlib's matrices and polynomial evaluation. Rocq uses its real two-by-two matrix record. Isabelle and HOL Light use ordered quadruples with matrix multiplication. In those three implementations, characteristic evaluation is $(x-a)(x-d)-bc$ for entries $(a,b,c,d)$. The proofs use exact real arithmetic. [Definitions and worked derivation](tutorials/01-binet.md#the-characteristic-polynomial-of-every-matrix-power)

Lean's Cassini form is $F_n^2-F_{n-1}F_{n+1}=(-1)^{n-1}$ for $n\ge1$. Rocq, Isabelle and HOL Light prove $F_{k+2}F_k-F_{k+1}^2=(-1)^{k+1}$ for $k\ge0$. Substituting $n=k+1$ in the first form and negating gives the second. The correspondence table records this mathematical translation.

## Logical dependencies

- Lean: representative theorem audits use only propext, Classical.choice and Quot.sound. These are standard Lean axioms; the project does not claim axiom-free mathematics.
- Rocq: the standard real-number implementation reports ClassicalDedekindReals.sig_not_dec, ClassicalDedekindReals.sig_forall_dec and dependent functional extensionality. See the actual Print Assumptions output. No user-defined square-root axioms are needed.
- Isabelle: HOL foundation, quick_and_dirty=false, no sorry/oops/oracle additions in the checked theory.
- HOL Light: the existing HOL Light kernel/foundation; no new_axiom or mk_thm introduced by this example.

Cross-checking matching statements reduces dependence on one implementation. It does not establish consistency of the foundations, eliminate shared specification mistakes, or prove claims about physics/RH from the names of algebraic constants.
