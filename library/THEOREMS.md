# Theorem source comparison

Open a cell to read its declaration. Each cell gives the source line and the physical length of the proof in lines. The count starts at the Lean assignment, the Rocq proof opener, the first Isabelle proof command, or the HOL Light tactic or theorem-producing expression. It includes intervening blank lines. Isabelle aliases link to the declaration that instantiates the result.

The catalog records Lean, Rocq and Isabelle declaration names, including aliases in the original Fibonacci collection. HOL Light links follow the explicit correspondence file. They identify the same mathematical result on the shared domain, sometimes with different hypotheses, encodings or indexing. **Unmapped** means that this index has no recorded correspondence for the row. **No port** means the collection has no HOL Light suite in the catalog.

The [coverage notes](../COVERAGE.md) explain the index shift in Cassini and how the original four implementations express matrix inversion.

## Collection build times

Elapsed seconds for the recorded prover command, including startup and dependencies loaded by that command. Runs can overlap and use preinstalled toolchains. Each value opens its verifier record. A dash indicates a system outside the collection.

| Collection | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| [fibonacci](#fibonacci) | [29.821 s](evidence/2026-12-03/fibonacci/lean4.json) | [4.374 s](evidence/2026-12-03/fibonacci/coq.json) | [4.881 s](evidence/2026-12-03/fibonacci/isabelle.json) | [42.393 s](evidence/2026-12-03/fibonacci/hol_light.json) |
| [strip](#strip) | [16.453 s](evidence/2026-12-03/strip/lean4.json) | [1.315 s](evidence/2026-12-03/strip/coq.json) | [4.990 s](evidence/2026-12-03/strip/isabelle.json) | [47.885 s](evidence/2026-12-03/strip/hol_light.json) |
| [recurrence](#recurrence) | [16.308 s](evidence/2026-12-03/recurrence/lean4.json) | [0.780 s](evidence/2026-12-03/recurrence/coq.json) | [4.421 s](evidence/2026-12-03/recurrence/isabelle.json) | [48.701 s](evidence/2026-12-03/recurrence/hol_light.json) |
| [pell](#pell) | [21.599 s](evidence/2026-12-03/pell/lean4.json) | [21.697 s](evidence/2026-12-03/pell/coq.json) | [8.784 s](evidence/2026-12-03/pell/isabelle.json) | [59.844 s](evidence/2026-12-03/pell/hol_light.json) |
| [sequence](#sequence) | [64.280 s](evidence/2026-12-03/sequence/lean4.json) | [53.550 s](evidence/2026-12-03/sequence/coq.json) | [125.224 s](evidence/2026-12-03/sequence/isabelle.json) | [129.401 s](evidence/2026-12-03/sequence/hol_light.json) |
| [determinants](#determinants) | [14.618 s](evidence/2026-12-03/determinants/lean4.json) | [4.520 s](evidence/2026-12-03/determinants/coq.json) | [5.512 s](evidence/2026-12-03/determinants/isabelle.json) | [42.117 s](evidence/2026-12-03/determinants/hol_light.json) |
| [golden](#golden) | [28.983 s](evidence/2026-12-03/golden/lean4.json) | [6.158 s](evidence/2026-12-03/golden/coq.json) | [6.104 s](evidence/2026-12-03/golden/isabelle.json) | [42.965 s](evidence/2026-12-03/golden/hol_light.json) |
| [periods](#periods) | [49.869 s](evidence/2026-12-03/periods/lean4.json) | [84.041 s](evidence/2026-12-03/periods/coq.json) | [40.161 s](evidence/2026-12-03/periods/isabelle.json) | [112.494 s](evidence/2026-12-03/periods/hol_light.json) |
| [zeckendorf](#zeckendorf) | [41.365 s](evidence/2026-12-03/zeckendorf/lean4.json) | [7.516 s](evidence/2026-12-03/zeckendorf/coq.json) | [23.481 s](evidence/2026-12-03/zeckendorf/isabelle.json) | [50.695 s](evidence/2026-12-03/zeckendorf/hol_light.json) |

## Four-prover coverage

Each row counts shared Lean, Rocq and Isabelle statements in one collection. A four-prover row also links to a corresponding audited HOL Light conclusion.

| Collection | Shared statements | Four linked proofs | Awaiting a HOL Light link |
|---|---|---|---|
| [fibonacci](#fibonacci) | 21 | 21 | 0 |
| [strip](#strip) | 6 | 6 | 0 |
| [recurrence](#recurrence) | 3 | 3 | 0 |
| [pell](#pell) | 132 | 132 | 0 |
| [sequence](#sequence) | 225 | 225 | 0 |
| [determinants](#determinants) | 53 | 53 | 0 |
| [golden](#golden) | 43 | 43 | 0 |
| [periods](#periods) | 312 | 312 | 0 |
| [zeckendorf](#zeckendorf) | 70 | 70 | 0 |
| **Total** | 865 | 865 | 0 |

## fibonacci

Golden ratio, Fibonacci and Lucas.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `phi_sq` | [L44 · 3](../Lean/Fibonacci_Diagonalization.lean#L44) | [L43 · 6](../Coq/Fibonacci_Diagonalization.v#L43) | [L28 · 2](../Isabelle/Certification.thy#L28) | [`PHI_SQ` · L143 · 1](../HOLLight/phi_spectral.ml#L143) |
| `binet_formula` | [L136 · 25](../Lean/Fibonacci_Diagonalization.lean#L136) | [L176 · 11](../Coq/Fibonacci_Diagonalization.v#L176) | [L121 · 10](../Isabelle/Certification.thy#L121) | [`FIB_BINET` · L170 · 1](../HOLLight/phi_spectral.ml#L170) |
| `lucas_binet` | [L173 · 21](../Lean/Fibonacci_Diagonalization.lean#L173) | [`lucas_binet_formula` · L229 · 11](../Coq/Fibonacci_Diagonalization.v#L229) | [L134 · 9](../Isabelle/Certification.thy#L134) | [`LUCAS_BINET` · L174 · 5](../HOLLight/phi_spectral.ml#L174) |
| `cassini` | [L231 · 12](../Lean/Fibonacci_Diagonalization.lean#L231) | [`cassini_identity` · L255 · 24](../Coq/Fibonacci_Diagonalization.v#L255) | [`cassini_identity` · L170 · 9](../Isabelle/Certification.thy#L170) | [`CORE_CASSINI` · L182 · 6](../HOLLight/phi_spectral.ml#L182) |
| `pell_lucas_fib` | [L252 · 8](../Lean/Fibonacci_Diagonalization.lean#L252) | [`pell_lucas_identity` · L312 · 18](../Coq/Fibonacci_Diagonalization.v#L312) | [`pell_lucas_identity` · L158 · 9](../Isabelle/Certification.thy#L158) | [`CORE_PELL_LUCAS` · L191 · 4](../HOLLight/phi_spectral.ml#L191) |
| `fib_matrix_diagonalization` | [L367 · 22](../Lean/Fibonacci_Diagonalization.lean#L367) | [`q_diagonalization` · L540 · 7](../Coq/Fibonacci_Diagonalization.v#L540) | [`q_diagonalization` · L298 · 4](../Isabelle/Certification.thy#L298) | [`CORE_DIAGONALIZATION` · L271 · 3](../HOLLight/phi_spectral.ml#L271) |
| `psi_sq` | [L49 · 3](../Lean/Fibonacci_Diagonalization.lean#L49) | [L51 · 6](../Coq/Fibonacci_Diagonalization.v#L51) | [L33 · 2](../Isabelle/Certification.thy#L33) | [`PSI_SQ` · L146 · 1](../HOLLight/phi_spectral.ml#L146) |
| `phi_add_psi` | [L54 · 3](../Lean/Fibonacci_Diagonalization.lean#L54) | [L59 · 4](../Coq/Fibonacci_Diagonalization.v#L59) | [L38 · 2](../Isabelle/Certification.thy#L38) | [`PHI_PLUS_PSI` · L49 · 2](../HOLLight/phi_spectral.ml#L49) |
| `phi_mul_psi` | [L59 · 3](../Lean/Fibonacci_Diagonalization.lean#L59) | [L65 · 6](../Coq/Fibonacci_Diagonalization.v#L65) | [L43 · 2](../Isabelle/Certification.thy#L43) | [`PHI_TIMES_PSI` · L149 · 1](../HOLLight/phi_spectral.ml#L149) |
| `phi_sub_psi` | [L64 · 3](../Lean/Fibonacci_Diagonalization.lean#L64) | [L73 · 4](../Coq/Fibonacci_Diagonalization.v#L73) | [L48 · 2](../Isabelle/Certification.thy#L48) | [`PHI_MINUS_PSI` · L55 · 2](../HOLLight/phi_spectral.ml#L55) |
| `fib_matrix_pow` | [L322 · 8](../Lean/Fibonacci_Diagonalization.lean#L322) | [`q_matrix_fibonacci` · L367 · 26](../Coq/Fibonacci_Diagonalization.v#L367) | [`q_matrix_fibonacci` · L204 · 1](../Isabelle/Certification.thy#L204) | [`CORE_MATRIX_FIBONACCI` · L218 · 6](../HOLLight/phi_spectral.ml#L218) |
| `spectral_basis_inverse` | [L445 · 4](../Lean/Fibonacci_Diagonalization.lean#L445) | [L478 · 5](../Coq/Fibonacci_Diagonalization.v#L478) | [L215 · 18](../Isabelle/Certification.thy#L215) | [`SPECTRAL_BASIS_INVERSE` · L227 · 3](../HOLLight/phi_spectral.ml#L227) |
| `spectral_power` | [L459 · 7](../Lean/Fibonacci_Diagonalization.lean#L459) | [L498 · 8](../Coq/Fibonacci_Diagonalization.v#L498) | [L248 · 9](../Isabelle/Certification.thy#L248) | [`SPECTRAL_POWER` · L238 · 6](../HOLLight/phi_spectral.ml#L238) |
| `spectral_root_bounds` | [L468 · 6](../Lean/Fibonacci_Diagonalization.lean#L468) | [L509 · 1](../Coq/Fibonacci_Diagonalization.v#L509) | [L260 · 5](../Isabelle/Certification.thy#L260) | [`CORE_ROOT_BOUNDS` · L278 · 1](../HOLLight/phi_spectral.ml#L278) |
| `spectral_numerals` | [L475 · 1](../Lean/Fibonacci_Diagonalization.lean#L475) | [L512 · 1](../Coq/Fibonacci_Diagonalization.v#L512) | [L267 · 1](../Isabelle/Certification.thy#L267) | [`CORE_NUMERALS` · L281 · 1](../HOLLight/phi_spectral.ml#L281) |
| `spectral_factors` | [L480 · 6](../Lean/Fibonacci_Diagonalization.lean#L480) | [L522 · 4](../Coq/Fibonacci_Diagonalization.v#L522) | [L282 · 5](../Isabelle/Certification.thy#L282) | [`CORE_SPECTRAL_FACTORS` · L255 · 4](../HOLLight/phi_spectral.ml#L255) |
| `spectral_polynomial` | [L488 · 3](../Lean/Fibonacci_Diagonalization.lean#L488) | [L528 · 4](../Coq/Fibonacci_Diagonalization.v#L528) | [L289 · 4](../Isabelle/Certification.thy#L289) | [`CORE_SPECTRAL_POLYNOMIAL` · L262 · 2](../HOLLight/phi_spectral.ml#L262) |
| `spectral_roots` | [L493 · 2](../Lean/Fibonacci_Diagonalization.lean#L493) | [L534 · 4](../Coq/Fibonacci_Diagonalization.v#L534) | [L295 · 1](../Isabelle/Certification.thy#L295) | [`CORE_SPECTRAL_ROOTS` · L267 · 1](../HOLLight/phi_spectral.ml#L267) |
| `spectral_discriminant` | [L497 · 2](../Lean/Fibonacci_Diagonalization.lean#L497) | [L550 · 1](../Coq/Fibonacci_Diagonalization.v#L550) | [L306 · 1](../Isabelle/Certification.thy#L306) | [`CORE_SPECTRAL_DISCRIMINANT` · L286 · 1](../HOLLight/phi_spectral.ml#L286) |
| `spectral_collision` | [L501 · 7](../Lean/Fibonacci_Diagonalization.lean#L501) | [L553 · 8](../Coq/Fibonacci_Diagonalization.v#L553) | [L309 · 5](../Isabelle/Certification.thy#L309) | [`CORE_SPECTRAL_COLLISION` · L290 · 7](../HOLLight/phi_spectral.ml#L290) |
| `spectral_ten` | [L509 · 3](../Lean/Fibonacci_Diagonalization.lean#L509) | [L563 · 4](../Coq/Fibonacci_Diagonalization.v#L563) | [L316 · 4](../Isabelle/Certification.thy#L316) | [`CORE_SPECTRAL_TEN` · L300 · 2](../HOLLight/phi_spectral.ml#L300) |

## strip

Reflection and quasi-RH strip geometry.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `reflected_strip` | [L4 · 4](strip/Lean/Example.lean#L4) | [L3 · 1](strip/Rocq/Example.v#L3) | [L4 · 1](strip/Isabelle/Example.thy#L4) | [`REFLECTED_STRIP` · L2 · 1](strip/HOLLight/Example.ml#L2) |
| `quasi_strip` | [L12 · 4](strip/Lean/Example.lean#L12) | [L8 · 6](strip/Rocq/Example.v#L8) | [L10 · 5](strip/Isabelle/Example.thy#L10) | [`QUASI_STRIP` · L7 · 3](strip/HOLLight/Example.ml#L7) |
| `decay_improvement` | [L20 · 1](strip/Lean/Example.lean#L20) | [L18 · 1](strip/Rocq/Example.v#L18) | [L20 · 1](strip/Isabelle/Example.thy#L20) | [`DECAY_IMPROVEMENT` · L14 · 1](strip/HOLLight/Example.ml#L14) |
| `off_line_example` | [L25 · 6](strip/Lean/Example.lean#L25) | [L21 · 5](strip/Rocq/Example.v#L21) | [L23 · 1](strip/Isabelle/Example.thy#L23) | [`OFF_LINE_EXAMPLE` · L20 · 1](strip/HOLLight/Example.ml#L20) |
| `centered_strip` | [L35 · 3](strip/Lean/Example.lean#L35) | [L29 · 4](strip/Rocq/Example.v#L29) | [L27 · 1](strip/Isabelle/Example.thy#L27) | [`CENTERED_STRIP` · L25 · 3](strip/HOLLight/Example.ml#L25) |
| `three_quarters_strip` | [L41 · 3](strip/Lean/Example.lean#L41) | [L36 · 1](strip/Rocq/Example.v#L36) | [L33 · 1](strip/Isabelle/Example.thy#L33) | [`THREE_QUARTERS_STRIP` · L32 · 3](strip/HOLLight/Example.ml#L32) |

## recurrence

Uniqueness of second-order recurrences.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `recurrence_unique` | [L4 · 11](recurrence/Lean/Example.lean#L4) | [L3 · 7](recurrence/Rocq/Example.v#L3) | [L2 · 5](recurrence/Isabelle/Example.thy#L2) | [`RECURRENCE_UNIQUE` · L2 · 6](recurrence/HOLLight/Example.ml#L2) |
| `zero_initial` | [L19 · 2](recurrence/Lean/Example.lean#L19) | [L14 · 4](recurrence/Rocq/Example.v#L14) | [L13 · 1](recurrence/Isabelle/Example.thy#L13) | [`ZERO_INITIAL` · L13 · 3](recurrence/HOLLight/Example.ml#L13) |
| `scaled_solution` | [L24 · 4](recurrence/Lean/Example.lean#L24) | [L21 · 1](recurrence/Rocq/Example.v#L21) | [L19 · 1](recurrence/Isabelle/Example.thy#L19) | [`SCALED_SOLUTION` · L20 · 1](recurrence/HOLLight/Example.ml#L20) |

## pell

Pell solutions one above and one below a square.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `norm_composition` | [L4 · 1](pell/Lean/Example.lean#L4) | [L3 · 1](pell/Rocq/Example.v#L3) | [L2 · 1](pell/Isabelle/Example.thy#L2) | [`PELL_NORM_COMPOSITION` · L524 · 1](pell/HOLLight/Example.ml#L524) |
| `pell_compose` | [L7 · 3](pell/Lean/Example.lean#L7) | [L6 · 1](pell/Rocq/Example.v#L6) | [L6 · 1](pell/Isabelle/Example.thy#L6) | [`PELL_COMPOSE` · L529 · 1](pell/HOLLight/Example.ml#L529) |
| `pell_next` | [L13 · 2](pell/Lean/Example.lean#L13) | [L10 · 1](pell/Rocq/Example.v#L10) | [L11 · 1](pell/Isabelle/Example.thy#L11) | [`PELL_NEXT` · L534 · 1](pell/HOLLight/Example.ml#L534) |
| `pell_example` | [L17 · 1](pell/Lean/Example.lean#L17) | [L13 · 1](pell/Rocq/Example.v#L13) | [L16 · 1](pell/Isabelle/Example.thy#L16) | [`PELL_EXAMPLE` · L539 · 1](pell/HOLLight/Example.ml#L539) |
| `power_norm` | [L26 · 6](pell/Lean/Example.lean#L26) | [L22 · 5](pell/Rocq/Example.v#L22) | [L23 · 1](pell/Isabelle/Example.thy#L23) | [`PELL_POWER_NORM` · L542 · 2](pell/HOLLight/Example.ml#L542) |
| `power_positive` | [L34 · 10](pell/Lean/Example.lean#L34) | [L30 · 5](pell/Rocq/Example.v#L30) | [L27 · 10](pell/Isabelle/Example.thy#L27) | [`PELL_POWER_POSITIVE` · L556 · 3](pell/HOLLight/Example.ml#L556) |
| `power_height_strict` | [L46 · 7](pell/Lean/Example.lean#L46) | [L45 · 4](pell/Rocq/Example.v#L45) | [L52 · 1](pell/Isabelle/Example.thy#L52) | [`PELL_POWER_HEIGHT_STRICT` · L562 · 3](pell/HOLLight/Example.ml#L562) |
| `power_height_bound` | [L55 · 7](pell/Lean/Example.lean#L55) | [L52 · 4](pell/Rocq/Example.v#L52) | [L54 · 5](pell/Isabelle/Example.thy#L54) | [`PELL_POWER_HEIGHT_BOUND` · L568 · 5](pell/HOLLight/Example.ml#L568) |
| `power_injective` | [L64 · 3](pell/Lean/Example.lean#L64) | [L59 · 5](pell/Rocq/Example.v#L59) | [L62 · 1](pell/Isabelle/Example.thy#L62) | [`PELL_POWER_INJECTIVE` · L576 · 3](pell/HOLLight/Example.ml#L576) |
| `pell_unbounded` | [L69 · 7](pell/Lean/Example.lean#L69) | [L67 · 6](pell/Rocq/Example.v#L67) | [L65 · 7](pell/Isabelle/Example.thy#L65) | [`PELL_UNBOUNDED` · L582 · 6](pell/HOLLight/Example.ml#L582) |
| `pell_two_unbounded` | [L79 · 2](pell/Lean/Example.lean#L79) | [L77 · 1](pell/Rocq/Example.v#L77) | [L75 · 1](pell/Isabelle/Example.thy#L75) | [`PELL_TWO_UNBOUNDED` · L592 · 2](pell/HOLLight/Example.ml#L592) |
| `silver_descent` | [L83 · 10](pell/Lean/Example.lean#L83) | [L81 · 9](pell/Rocq/Example.v#L81) | [L78 · 16](pell/Isabelle/Example.thy#L78) | [`PELL_SILVER_DESCENT` · L659 · 4](pell/HOLLight/Example.ml#L659) |
| `silver_classification` | [L115 · 16](pell/Lean/Example.lean#L115) | [L106 · 12](pell/Rocq/Example.v#L106) | [L125 · 12](pell/Isabelle/Example.thy#L125) | [`PELL_SILVER_CLASSIFICATION` · L706 · 5](pell/HOLLight/Example.ml#L706) |
| `silver_even_power` | [L134 · 7](pell/Lean/Example.lean#L134) | [L122 · 5](pell/Rocq/Example.v#L122) | [L140 · 1](pell/Isabelle/Example.thy#L140) | [`PELL_SILVER_EVEN_POWER` · L667 · 1](pell/HOLLight/Example.ml#L667) |
| `silver_odd_norm` | [L142 · 3](pell/Lean/Example.lean#L142) | [L129 · 7](pell/Rocq/Example.v#L129) | [L143 · 1](pell/Isabelle/Example.thy#L143) | [`PELL_SILVER_ODD_NORM` · L671 · 2](pell/HOLLight/Example.ml#L671) |
| `pell_two_classification` | [L147 · 18](pell/Lean/Example.lean#L147) | [L139 · 14](pell/Rocq/Example.v#L139) | [L147 · 19](pell/Isabelle/Example.thy#L147) | [`PELL_TWO_CLASSIFICATION` · L700 · 3](pell/HOLLight/Example.ml#L700) |
| `pell_two_signed` | [L167 · 2](pell/Lean/Example.lean#L167) | [L159 · 4](pell/Rocq/Example.v#L159) | [L169 · 1](pell/Isabelle/Example.thy#L169) | [`PELL_TWO_SIGNED` · L677 · 1](pell/HOLLight/Example.ml#L677) |
| `pell_two_negative` | [L171 · 20](pell/Lean/Example.lean#L171) | [L166 · 17](pell/Rocq/Example.v#L166) | [L173 · 26](pell/Isabelle/Example.thy#L173) | [`PELL_TWO_NEGATIVE` · L681 · 2](pell/HOLLight/Example.ml#L681) |
| `near_norm` | [L196 · 2](pell/Lean/Example.lean#L196) | [L187 · 1](pell/Rocq/Example.v#L187) | [L202 · 1](pell/Isabelle/Example.thy#L202) | [`PELL_NORM_POWER` · L20 · 2](pell/HOLLight/Example.ml#L20) |
| `near_descent` | [L200 · 17](pell/Lean/Example.lean#L200) | [L189 · 13](pell/Rocq/Example.v#L189) | [L204 · 26](pell/Isabelle/Example.thy#L204) | [`PELL_DESCENT` · L27 · 19](pell/HOLLight/Example.ml#L27) |
| `near_classification` | [L241 · 8](pell/Lean/Example.lean#L241) | [L219 · 8](pell/Rocq/Example.v#L219) | [L261 · 10](pell/Isabelle/Example.thy#L261) | [`PELL_CLASSIFICATION` · L142 · 4](pell/HOLLight/Example.ml#L142) |
| `near_even_power` | [L251 · 7](pell/Lean/Example.lean#L251) | [L229 · 4](pell/Rocq/Example.v#L229) | [L274 · 1](pell/Isabelle/Example.thy#L274) | [`PELL_NEAR_EVEN_POWER` · L612 · 5](pell/HOLLight/Example.ml#L612) |
| `near_parity` | [L264 · 17](pell/Lean/Example.lean#L264) | [L239 · 17](pell/Rocq/Example.v#L239) | [L278 · 23](pell/Isabelle/Example.thy#L278) | [`PELL_NEAR_PARITY` · L631 · 16](pell/HOLLight/Example.ml#L631) |
| `near_positive` | [L283 · 2](pell/Lean/Example.lean#L283) | [L259 · 10](pell/Rocq/Example.v#L259) | [L304 · 1](pell/Isabelle/Example.thy#L304) | [`PELL_NEAR_POSITIVE` · L651 · 2](pell/HOLLight/Example.ml#L651) |
| `near_recurrence` | [L287 · 2](pell/Lean/Example.lean#L287) | [L272 · 2](pell/Rocq/Example.v#L272) | [L307 · 1](pell/Isabelle/Example.thy#L307) | [`PELL_COORD_RECURRENCE` · L156 · 4](pell/HOLLight/Example.ml#L156) |
| `near_growth` | [L293 · 8](pell/Lean/Example.lean#L293) | [L277 · 7](pell/Rocq/Example.v#L277) | [L311 · 9](pell/Isabelle/Example.thy#L311) | [`PELL_GEOMETRIC_HEIGHT` · L165 · 8](pell/HOLLight/Example.ml#L165) |
| `near_previous` | [L307 · 2](pell/Lean/Example.lean#L307) | [L286 · 2](pell/Rocq/Example.v#L286) | [L323 · 1](pell/Isabelle/Example.thy#L323) | [`PELL_NEAR_PREVIOUS` · L620 · 1](pell/HOLLight/Example.ml#L620) |
| `near_steps_power` | [L314 · 10](pell/Lean/Example.lean#L314) | [L291 · 5](pell/Rocq/Example.v#L291) | [L327 · 11](pell/Isabelle/Example.thy#L327) | [`PELL_STEPS_POWER` · L120 · 10](pell/HOLLight/Example.ml#L120) |
| `near_index_exact` | [L328 · 5](pell/Lean/Example.lean#L328) | [L298 · 4](pell/Rocq/Example.v#L298) | [L341 · 5](pell/Isabelle/Example.thy#L341) | [`PELL_INDEX_EXACT` · L133 · 6](pell/HOLLight/Example.ml#L133) |
| `near_index_spec` | [L335 · 8](pell/Lean/Example.lean#L335) | [L303 · 6](pell/Rocq/Example.v#L303) | [L348 · 9](pell/Isabelle/Example.thy#L348) | [`PELL_INDEX_SPEC` · L94 · 6](pell/HOLLight/Example.ml#L94) |
| `near_ten_example` | [L345 · 1](pell/Lean/Example.lean#L345) | [L311 · 1](pell/Rocq/Example.v#L311) | [L359 · 1](pell/Isabelle/Example.thy#L359) | [`PELL_INDEX_TEN` · L176 · 5](pell/HOLLight/Example.ml#L176) |
| `below_norm` | [L350 · 2](pell/Lean/Example.lean#L350) | [L315 · 2](pell/Rocq/Example.v#L315) | [L362 · 1](pell/Isabelle/Example.thy#L362) | [`BELOW_NORM_POWER` · L202 · 1](pell/HOLLight/Example.ml#L202) |
| `below_descent` | [L354 · 25](pell/Lean/Example.lean#L354) | [L318 · 17](pell/Rocq/Example.v#L318) | [L364 · 33](pell/Isabelle/Example.thy#L364) | [`BELOW_DESCENT` · L206 · 22](pell/HOLLight/Example.ml#L206) |
| `below_classification` | [L403 · 6](pell/Lean/Example.lean#L403) | [L350 · 7](pell/Rocq/Example.v#L350) | [L427 · 11](pell/Isabelle/Example.thy#L427) | [`BELOW_CLASSIFICATION` · L299 · 7](pell/HOLLight/Example.ml#L299) |
| `below_negative_impossible` | [L411 · 6](pell/Lean/Example.lean#L411) | [L359 · 5](pell/Rocq/Example.v#L359) | [L441 · 5](pell/Isabelle/Example.thy#L441) | [`BELOW_NEGATIVE_IMPOSSIBLE` · L262 · 6](pell/HOLLight/Example.ml#L262) |
| `below_recurrence` | [L418 · 2](pell/Lean/Example.lean#L418) | [L365 · 2](pell/Rocq/Example.v#L365) | [L447 · 1](pell/Isabelle/Example.thy#L447) | [`BELOW_COORD_RECURRENCE` · L323 · 4](pell/HOLLight/Example.ml#L323) |
| `power_scale` | [L427 · 5](pell/Lean/Example.lean#L427) | [L372 · 4](pell/Rocq/Example.v#L372) | [L452 · 8](pell/Isabelle/Example.thy#L452) | [`PELL_POWER_SCALE` · L597 · 5](pell/HOLLight/Example.ml#L597) |
| `below_lift` | [L434 · 3](pell/Lean/Example.lean#L434) | [L377 · 3](pell/Rocq/Example.v#L377) | [L461 · 4](pell/Isabelle/Example.thy#L461) | [`BELOW_LIFT` · L317 · 3](pell/HOLLight/Example.ml#L317) |
| `near_height_multiple` | [L439 · 5](pell/Lean/Example.lean#L439) | [L381 · 6](pell/Rocq/Example.v#L381) | [L466 · 8](pell/Isabelle/Example.thy#L466) | [`BELOW_HEIGHT_MULTIPLE` · L339 · 14](pell/HOLLight/Example.ml#L339) |
| `near_below_correspondence` | [L445 · 9](pell/Lean/Example.lean#L445) | [L388 · 6](pell/Rocq/Example.v#L388) | [L478 · 17](pell/Isabelle/Example.thy#L478) | [`BELOW_CORRESPONDENCE` · L358 · 4](pell/HOLLight/Example.ml#L358) |
| `below_fifteen_example` | [L456 · 1](pell/Lean/Example.lean#L456) | [L396 · 1](pell/Rocq/Example.v#L396) | [L499 · 1](pell/Isabelle/Example.thy#L499) | [`BELOW_FIFTEEN` · L331 · 2](pell/HOLLight/Example.ml#L331) |
| `below_chebyshev` | [L467 · 5](pell/Lean/Example.lean#L467) | [L410 · 9](pell/Rocq/Example.v#L410) | [L509 · 10](pell/Isabelle/Example.thy#L509) | [`BELOW_CHEBYSHEV` · L376 · 7](pell/HOLLight/Example.ml#L376) |
| `pell_chebyshev_coordinates` | [L474 · 5](pell/Lean/Example.lean#L474) | [L421 · 5](pell/Rocq/Example.v#L421) | [L521 · 5](pell/Isabelle/Example.thy#L521) | [`PELL_CHEBYSHEV_COORDINATES` · L402 · 1](pell/HOLLight/Example.ml#L402) |
| `chebyshev_pell_identity` | [L481 · 2](pell/Lean/Example.lean#L481) | [L429 · 1](pell/Rocq/Example.v#L429) | [L530 · 1](pell/Isabelle/Example.thy#L530) | [`CHEBYSHEV_PELL_IDENTITY` · L407 · 2](pell/HOLLight/Example.ml#L407) |
| `chebyshev_pell_classification` | [L485 · 2](pell/Lean/Example.lean#L485) | [L432 · 3](pell/Rocq/Example.v#L432) | [L533 · 1](pell/Isabelle/Example.thy#L533) | [`CHEBYSHEV_PELL_CLASSIFICATION` · L412 · 1](pell/HOLLight/Example.ml#L412) |
| `near_even_chebyshev` | [L489 · 2](pell/Lean/Example.lean#L489) | [L438 · 1](pell/Rocq/Example.v#L438) | [L538 · 1](pell/Isabelle/Example.thy#L538) | [`NEAR_EVEN_CHEBYSHEV` · L417 · 1](pell/HOLLight/Example.ml#L417) |
| `pell_power_add` | [L493 · 6](pell/Lean/Example.lean#L493) | [L442 · 6](pell/Rocq/Example.v#L442) | [L542 · 1](pell/Isabelle/Example.thy#L542) | [`PELL_POWER_ADD` · L421 · 3](pell/HOLLight/Example.ml#L421) |
| `pell_power_multiply_index` | [L503 · 4](pell/Lean/Example.lean#L503) | [L453 · 6](pell/Rocq/Example.v#L453) | [L548 · 1](pell/Isabelle/Example.thy#L548) | [`PELL_POWER_MULTIPLY_INDEX` · L429 · 2](pell/HOLLight/Example.ml#L429) |
| `chebyshev_composition` | [L509 · 5](pell/Lean/Example.lean#L509) | [L462 · 6](pell/Rocq/Example.v#L462) | [L552 · 3](pell/Isabelle/Example.thy#L552) | [`CHEBYSHEV_COMPOSITION` · L434 · 4](pell/HOLLight/Example.ml#L434) |
| `chebyshev_triple_factor` | [L517 · 3](pell/Lean/Example.lean#L517) | [L471 · 1](pell/Rocq/Example.v#L471) | [L558 · 4](pell/Isabelle/Example.thy#L558) | [`CHEBYSHEV_TRIPLE_FACTOR` · L442 · 9](pell/HOLLight/Example.ml#L442) |
| `chebyshev_index_eighteen` | [L522 · 7](pell/Lean/Example.lean#L522) | [L475 · 4](pell/Rocq/Example.v#L475) | [L565 · 7](pell/Isabelle/Example.thy#L565) | [`CHEBYSHEV_INDEX_EIGHTEEN` · L463 · 9](pell/HOLLight/Example.ml#L463) |
| `pell_33_fundamental` | [L546 · 7](pell/Lean/Example.lean#L546) | [L482 · 6](pell/Rocq/Example.v#L482) | [L575 · 17](pell/Isabelle/Example.thy#L575) | [`PELL_33_FUNDAMENTAL` · L474 · 9](pell/HOLLight/Example.ml#L474) |
| `smooth_index_nine_witness` | [L555 · 6](pell/Lean/Example.lean#L555) | [L491 · 4](pell/Rocq/Example.v#L491) | [L595 · 6](pell/Isabelle/Example.thy#L595) | [`SMOOTH_INDEX_NINE_WITNESS` · L487 · 15](pell/HOLLight/Example.ml#L487) |
| `smooth_index_nine_factorization` | [L564 · 1](pell/Lean/Example.lean#L564) | [L499 · 1](pell/Rocq/Example.v#L499) | [L605 · 1](pell/Isabelle/Example.thy#L605) | [`SMOOTH_INDEX_NINE_FACTORIZATION` · L504 · 1](pell/HOLLight/Example.ml#L504) |
| `smooth_index_nine_prime_bound` | [L568 · 10](pell/Lean/Example.lean#L568) | [L503 · 24](pell/Rocq/Example.v#L503) | [L612 · 37](pell/Isabelle/Example.thy#L612) | [`SMOOTH_INDEX_NINE_PRIME_BOUND` · L511 · 8](pell/HOLLight/Example.ml#L511) |
| `consecutive_product_coordinates` | [L588 · 9](pell/Lean/Example.lean#L588) | [L538 · 5](pell/Rocq/Example.v#L538) | [L658 · 12](pell/Isabelle/Example.thy#L658) | [`PELL_CONSECUTIVE_PRODUCT_COORDINATES` · L724 · 5](pell/HOLLight/Example.ml#L724) |
| `consecutive_product_norm` | [L600 · 5](pell/Lean/Example.lean#L600) | [L547 · 4](pell/Rocq/Example.v#L547) | [L673 · 5](pell/Isabelle/Example.thy#L673) | [`PELL_CONSECUTIVE_PRODUCT_NORM` · L734 · 3](pell/HOLLight/Example.ml#L734) |
| `consecutive_product_classification` | [L607 · 10](pell/Lean/Example.lean#L607) | [L554 · 11](pell/Rocq/Example.v#L554) | [L681 · 13](pell/Isabelle/Example.thy#L681) | [`PELL_CONSECUTIVE_PRODUCT_CLASSIFICATION` · L740 · 11](pell/HOLLight/Example.ml#L740) |
| `consecutive_product_composition` | [L619 · 8](pell/Lean/Example.lean#L619) | [L568 · 8](pell/Rocq/Example.v#L568) | [L699 · 7](pell/Isabelle/Example.thy#L699) | [`PELL_CONSECUTIVE_PRODUCT_COMPOSITION` · L755 · 3](pell/HOLLight/Example.ml#L755) |
| `consecutive_product_index_bound` | [L631 · 14](pell/Lean/Example.lean#L631) | [L581 · 6](pell/Rocq/Example.v#L581) | [L710 · 12](pell/Isabelle/Example.thy#L710) | [`PELL_CONSECUTIVE_PRODUCT_INDEX_BOUND` · L763 · 11](pell/HOLLight/Example.ml#L763) |
| `consecutive_product_square_quotient` | [L647 · 3](pell/Lean/Example.lean#L647) | [L590 · 1](pell/Rocq/Example.v#L590) | [L726 · 1](pell/Isabelle/Example.thy#L726) | [`PELL_CONSECUTIVE_PRODUCT_SQUARE_QUOTIENT` · L777 · 2](pell/HOLLight/Example.ml#L777) |
| `consecutive_product_cone` | [L654 · 12](pell/Lean/Example.lean#L654) | [L595 · 5](pell/Rocq/Example.v#L595) | [L732 · 10](pell/Isabelle/Example.thy#L732) | [`PELL_CONSECUTIVE_PRODUCT_CONE` · L783 · 5](pell/HOLLight/Example.ml#L783) |
| `consecutive_product_growth_step` | [L669 · 9](pell/Lean/Example.lean#L669) | [L604 · 6](pell/Rocq/Example.v#L604) | [L747 · 7](pell/Isabelle/Example.thy#L747) | [`PELL_CONSECUTIVE_PRODUCT_GROWTH_STEP` · L792 · 5](pell/HOLLight/Example.ml#L792) |
| `consecutive_product_height_window` | [L681 · 8](pell/Lean/Example.lean#L681) | [L614 · 7](pell/Rocq/Example.v#L614) | [L759 · 10](pell/Isabelle/Example.thy#L759) | [`PELL_CONSECUTIVE_PRODUCT_HEIGHT_WINDOW` · L801 · 8](pell/HOLLight/Example.ml#L801) |
| `consecutive_product_support` | [L692 · 4](pell/Lean/Example.lean#L692) | [L625 · 5](pell/Rocq/Example.v#L625) | [L773 · 4](pell/Isabelle/Example.thy#L773) | [`PELL_CONSECUTIVE_PRODUCT_SUPPORT` · L813 · 2](pell/HOLLight/Example.ml#L813) |
| `consecutive_product_support_multiple` | [L700 · 4](pell/Lean/Example.lean#L700) | [L634 · 4](pell/Rocq/Example.v#L634) | [L783 · 5](pell/Isabelle/Example.thy#L783) | [`PELL_CONSECUTIVE_PRODUCT_SUPPORT_MULTIPLE` · L820 · 4](pell/HOLLight/Example.ml#L820) |
| `consecutive_product_add` | [L710 · 6](pell/Lean/Example.lean#L710) | [L646 · 8](pell/Rocq/Example.v#L646) | [L798 · 1](pell/Isabelle/Example.thy#L798) | [`PELL_CONSECUTIVE_PRODUCT_ADD` · L833 · 5](pell/HOLLight/Example.ml#L833) |
| `consecutive_product_double` | [L718 · 10](pell/Lean/Example.lean#L718) | [L657 · 4](pell/Rocq/Example.v#L657) | [L802 · 5](pell/Isabelle/Example.thy#L802) | [`PELL_CONSECUTIVE_PRODUCT_DOUBLE` · L841 · 3](pell/HOLLight/Example.ml#L841) |
| `consecutive_product_odd_squares` | [L731 · 12](pell/Lean/Example.lean#L731) | [L664 · 7](pell/Rocq/Example.v#L664) | [L811 · 6](pell/Isabelle/Example.thy#L811) | [`PELL_CONSECUTIVE_PRODUCT_ODD_SQUARES` · L849 · 3](pell/HOLLight/Example.ml#L849) |
| `consecutive_product_order` | [L747 · 9](pell/Lean/Example.lean#L747) | [L675 · 9](pell/Rocq/Example.v#L675) | [L823 · 11](pell/Isabelle/Example.thy#L823) | [`PELL_CONSECUTIVE_PRODUCT_ORDER` · L857 · 11](pell/HOLLight/Example.ml#L857) |
| `consecutive_product_index_bracket` | [L758 · 4](pell/Lean/Example.lean#L758) | [L687 · 4](pell/Rocq/Example.v#L687) | [L838 · 1](pell/Isabelle/Example.thy#L838) | [`PELL_CONSECUTIVE_PRODUCT_INDEX_BRACKET` · L871 · 4](pell/HOLLight/Example.ml#L871) |
| `consecutive_multiplier_odd` | [L772 · 10](pell/Lean/Example.lean#L772) | [L706 · 7](pell/Rocq/Example.v#L706) | [L844 · 6](pell/Isabelle/Example.thy#L844) | [`PELL_CONSECUTIVE_MULTIPLIER_ODD` · L885 · 2](pell/HOLLight/Example.ml#L885) |
| `consecutive_multiplier_twos` | [L784 · 11](pell/Lean/Example.lean#L784) | [L716 · 8](pell/Rocq/Example.v#L716) | [L853 · 10](pell/Isabelle/Example.thy#L853) | [`PELL_CONSECUTIVE_MULTIPLIER_TWOS` · L890 · 5](pell/HOLLight/Example.ml#L890) |
| `consecutive_odd_dyadic_factors` | [L797 · 8](pell/Lean/Example.lean#L797) | [L727 · 6](pell/Rocq/Example.v#L727) | [L866 · 8](pell/Isabelle/Example.thy#L866) | [`PELL_CONSECUTIVE_ODD_DYADIC_FACTORS` · L898 · 4](pell/HOLLight/Example.ml#L898) |
| `consecutive_even_dyadic_factors` | [L808 · 12](pell/Lean/Example.lean#L808) | [L737 · 7](pell/Rocq/Example.v#L737) | [L878 · 18](pell/Isabelle/Example.thy#L878) | [`PELL_CONSECUTIVE_EVEN_DYADIC_FACTORS` · L906 · 4](pell/HOLLight/Example.ml#L906) |
| `dyadic_odd_divisibility` | [L824 · 17](pell/Lean/Example.lean#L824) | [L749 · 11](pell/Rocq/Example.v#L749) | [L901 · 17](pell/Isabelle/Example.thy#L901) | [`PELL_DYADIC_ODD_DIVISIBILITY` · L915 · 10](pell/HOLLight/Example.ml#L915) |
| `consecutive_dyadic_return` | [L843 · 17](pell/Lean/Example.lean#L843) | [L763 · 10](pell/Rocq/Example.v#L763) | [L921 · 17](pell/Isabelle/Example.thy#L921) | [`PELL_CONSECUTIVE_DYADIC_RETURN` · L928 · 11](pell/HOLLight/Example.ml#L928) |
| `consecutive_dyadic_return_iff` | [L863 · 8](pell/Lean/Example.lean#L863) | [L788 · 7](pell/Rocq/Example.v#L788) | [L960 · 11](pell/Isabelle/Example.thy#L960) | [`PELL_CONSECUTIVE_DYADIC_RETURN_IFF` · L943 · 6](pell/HOLLight/Example.ml#L943) |
| `consecutive_multiplier_shift` | [L874 · 12](pell/Lean/Example.lean#L874) | [L799 · 6](pell/Rocq/Example.v#L799) | [L975 · 9](pell/Isabelle/Example.thy#L975) | [`PELL_CONSECUTIVE_MULTIPLIER_SHIFT` · L957 · 6](pell/HOLLight/Example.ml#L957) |
| `consecutive_multiplier_isometry` | [L889 · 8](pell/Lean/Example.lean#L889) | [L809 · 8](pell/Rocq/Example.v#L809) | [L988 · 10](pell/Isabelle/Example.thy#L988) | [`PELL_CONSECUTIVE_MULTIPLIER_ISOMETRY` · L967 · 6](pell/HOLLight/Example.ml#L967) |
| `consecutive_multiplier_phase` | [L899 · 14](pell/Lean/Example.lean#L899) | [L821 · 10](pell/Rocq/Example.v#L821) | [L1001 · 20](pell/Isabelle/Example.thy#L1001) | [`PELL_CONSECUTIVE_MULTIPLIER_PHASE` · L977 · 15](pell/HOLLight/Example.ml#L977) |
| `consecutive_branch_parity` | [L915 · 11](pell/Lean/Example.lean#L915) | [L834 · 5](pell/Rocq/Example.v#L834) | [L1024 · 8](pell/Isabelle/Example.thy#L1024) | [`PELL_CONSECUTIVE_BRANCH_PARITY` · L995 · 5](pell/HOLLight/Example.ml#L995) |
| `dyadic_root_separation` | [L928 · 6](pell/Lean/Example.lean#L928) | [L842 · 12](pell/Rocq/Example.v#L842) | [L1035 · 6](pell/Isabelle/Example.thy#L1035) | [`PELL_DYADIC_ROOT_SEPARATION` · L1005 · 5](pell/HOLLight/Example.ml#L1005) |
| `consecutive_dyadic_orbit` | [L936 · 28](pell/Lean/Example.lean#L936) | [L857 · 21](pell/Rocq/Example.v#L857) | [L1045 · 33](pell/Isabelle/Example.thy#L1045) | [`PELL_CONSECUTIVE_DYADIC_ORBIT` · L1026 · 9](pell/HOLLight/Example.ml#L1026) |
| `quadratic_lift_double` | [L977 · 11](pell/Lean/Example.lean#L977) | [L890 · 10](pell/Rocq/Example.v#L890) | [L1090 · 11](pell/Isabelle/Example.thy#L1090) | [`PELL_QUADRATIC_LIFT_DOUBLE` · L1048 · 12](pell/HOLLight/Example.ml#L1048) |
| `quadratic_lift_precision` | [L992 · 11](pell/Lean/Example.lean#L992) | [L910 · 18](pell/Rocq/Example.v#L910) | [L1107 · 15](pell/Isabelle/Example.thy#L1107) | [`PELL_QUADRATIC_LIFT_PRECISION` · L1065 · 12](pell/HOLLight/Example.ml#L1065) |
| `quadratic_lift_branch` | [L1006 · 12](pell/Lean/Example.lean#L1006) | [L932 · 12](pell/Rocq/Example.v#L932) | [L1127 · 19](pell/Isabelle/Example.thy#L1127) | [`PELL_QUADRATIC_LIFT_BRANCH` · L1081 · 13](pell/HOLLight/Example.ml#L1081) |
| `consecutive_dyadic_root_recovery` | [L1022 · 8](pell/Lean/Example.lean#L1022) | [L948 · 7](pell/Rocq/Example.v#L948) | [L1152 · 6](pell/Isabelle/Example.thy#L1152) | [`PELL_CONSECUTIVE_DYADIC_ROOT_RECOVERY` · L1098 · 5](pell/HOLLight/Example.ml#L1098) |
| `consecutive_lower_fiber` | [L1035 · 11](pell/Lean/Example.lean#L1035) | [L960 · 8](pell/Rocq/Example.v#L960) | [L1165 · 7](pell/Isabelle/Example.thy#L1165) | [`PELL_CONSECUTIVE_LOWER_FIBER` · L1108 · 5](pell/HOLLight/Example.ml#L1108) |
| `dyadic_square_descent` | [L1052 · 15](pell/Lean/Example.lean#L1052) | [L974 · 13](pell/Rocq/Example.v#L974) | [L1178 · 23](pell/Isabelle/Example.thy#L1178) | [`PELL_DYADIC_SQUARE_DESCENT` · L1133 · 8](pell/HOLLight/Example.ml#L1133) |
| `dyadic_odd_square_fiber` | [L1069 · 20](pell/Lean/Example.lean#L1069) | [L991 · 15](pell/Rocq/Example.v#L991) | [L1205 · 34](pell/Isabelle/Example.thy#L1205) | [`PELL_DYADIC_ODD_SQUARE_FIBER` · L1145 · 24](pell/HOLLight/Example.ml#L1145) |
| `dyadic_square_lift_fiber` | [L1092 · 10](pell/Lean/Example.lean#L1092) | [L1010 · 8](pell/Rocq/Example.v#L1010) | [L1243 · 11](pell/Isabelle/Example.thy#L1243) | [`PELL_DYADIC_SQUARE_LIFT_FIBER` · L1173 · 9](pell/HOLLight/Example.ml#L1173) |
| `dyadic_square_zero_fiber` | [L1105 · 12](pell/Lean/Example.lean#L1105) | [L1022 · 11](pell/Rocq/Example.v#L1022) | [L1259 · 14](pell/Isabelle/Example.thy#L1259) | [`PELL_DYADIC_SQUARE_ZERO_FIBER` · L1187 · 8](pell/HOLLight/Example.ml#L1187) |
| `dyadic_odd_square_existence` | [L1120 · 13](pell/Lean/Example.lean#L1120) | [L1036 · 12](pell/Rocq/Example.v#L1036) | [L1277 · 15](pell/Isabelle/Example.thy#L1277) | [`PELL_DYADIC_ODD_SQUARE_EXISTENCE` · L1199 · 15](pell/HOLLight/Example.ml#L1199) |
| `weighted_square_reduction` | [L1135 · 9](pell/Lean/Example.lean#L1135) | [L1051 · 8](pell/Rocq/Example.v#L1051) | [L1295 · 16](pell/Isabelle/Example.thy#L1295) | [`PELL_WEIGHTED_SQUARE_REDUCTION` · L1217 · 5](pell/HOLLight/Example.ml#L1217) |
| `consecutive_product_subtract` | [L1146 · 8](pell/Lean/Example.lean#L1146) | [L1062 · 6](pell/Rocq/Example.v#L1062) | [L1315 · 7](pell/Isabelle/Example.thy#L1315) | [`PELL_CONSECUTIVE_PRODUCT_SUBTRACT` · L1226 · 5](pell/HOLLight/Example.ml#L1226) |
| `consecutive_reflected_return` | [L1159 · 7](pell/Lean/Example.lean#L1159) | [L1073 · 7](pell/Rocq/Example.v#L1073) | [L1328 · 10](pell/Isabelle/Example.thy#L1328) | [`PELL_CONSECUTIVE_REFLECTED_RETURN` · L1236 · 7](pell/HOLLight/Example.ml#L1236) |
| `consecutive_multiplier_difference` | [L1169 · 8](pell/Lean/Example.lean#L1169) | [L1084 · 12](pell/Rocq/Example.v#L1084) | [L1343 · 13](pell/Isabelle/Example.thy#L1343) | [`PELL_CONSECUTIVE_MULTIPLIER_DIFFERENCE` · L1248 · 8](pell/HOLLight/Example.ml#L1248) |
| `consecutive_multiplier_reflection` | [L1179 · 16](pell/Lean/Example.lean#L1179) | [L1099 · 11](pell/Rocq/Example.v#L1099) | [L1359 · 15](pell/Isabelle/Example.thy#L1359) | [`PELL_CONSECUTIVE_MULTIPLIER_REFLECTION` · L1259 · 15](pell/HOLLight/Example.ml#L1259) |
| `consecutive_phase_decode` | [L1203 · 19](pell/Lean/Example.lean#L1203) | [L1118 · 13](pell/Rocq/Example.v#L1118) | [L1382 · 22](pell/Isabelle/Example.thy#L1382) | [`PELL_CONSECUTIVE_PHASE_DECODE` · L1281 · 17](pell/HOLLight/Example.ml#L1281) |
| `consecutive_signed_phase_class` | [L1224 · 9](pell/Lean/Example.lean#L1224) | [L1134 · 5](pell/Rocq/Example.v#L1134) | [L1407 · 10](pell/Isabelle/Example.thy#L1407) | [`PELL_CONSECUTIVE_SIGNED_PHASE_CLASS` · L1301 · 5](pell/HOLLight/Example.ml#L1301) |
| `residue_pair_first_hit` | [L1237 · 17](pell/Lean/Example.lean#L1237) | [L1144 · 11](pell/Rocq/Example.v#L1144) | [L1422 · 19](pell/Isabelle/Example.thy#L1422) | [`PELL_RESIDUE_PAIR_FIRST_HIT` · L1311 · 14](pell/HOLLight/Example.ml#L1311) |
| `consecutive_lower_recurrence` | [L1262 · 3](pell/Lean/Example.lean#L1262) | [L1164 · 1](pell/Rocq/Example.v#L1164) | [L1450 · 1](pell/Isabelle/Example.thy#L1450) | [`PELL_CONSECUTIVE_LOWER_RECURRENCE` · L1335 · 3](pell/HOLLight/Example.ml#L1335) |
| `consecutive_lower_window_shift` | [L1268 · 18](pell/Lean/Example.lean#L1268) | [L1169 · 12](pell/Rocq/Example.v#L1169) | [L1454 · 22](pell/Isabelle/Example.thy#L1454) | [`PELL_CONSECUTIVE_LOWER_WINDOW_SHIFT` · L1345 · 5](pell/HOLLight/Example.ml#L1345) |
| `consecutive_lower_window_origin` | [L1288 · 8](pell/Lean/Example.lean#L1288) | [L1183 · 6](pell/Rocq/Example.v#L1183) | [L1479 · 6](pell/Isabelle/Example.thy#L1479) | [`PELL_CONSECUTIVE_LOWER_WINDOW_ORIGIN` · L1353 · 3](pell/HOLLight/Example.ml#L1353) |
| `dyadic_odd_factor_cancel` | [L1298 · 3](pell/Lean/Example.lean#L1298) | [L1192 · 8](pell/Rocq/Example.v#L1192) | [L1488 · 1](pell/Isabelle/Example.thy#L1488) | [`PELL_DYADIC_ODD_FACTOR_CANCEL` · L1360 · 3](pell/HOLLight/Example.ml#L1360) |
| `consecutive_weighted_multiplier` | [L1303 · 7](pell/Lean/Example.lean#L1303) | [L1203 · 8](pell/Rocq/Example.v#L1203) | [L1492 · 9](pell/Isabelle/Example.thy#L1492) | [`PELL_CONSECUTIVE_WEIGHTED_MULTIPLIER` · L1366 · 5](pell/HOLLight/Example.ml#L1366) |
| `consecutive_lower_even_window` | [L1312 · 10](pell/Lean/Example.lean#L1312) | [L1214 · 7](pell/Rocq/Example.v#L1214) | [L1504 · 14](pell/Isabelle/Example.thy#L1504) | [`PELL_CONSECUTIVE_LOWER_EVEN_WINDOW` · L1374 · 8](pell/HOLLight/Example.ml#L1374) |
| `consecutive_lower_window_period` | [L1324 · 23](pell/Lean/Example.lean#L1324) | [L1224 · 14](pell/Rocq/Example.v#L1224) | [L1521 · 16](pell/Isabelle/Example.thy#L1521) | [`PELL_CONSECUTIVE_LOWER_WINDOW_PERIOD` · L1385 · 14](pell/HOLLight/Example.ml#L1385) |
| `consecutive_scaled_divisor` | [L1349 · 13](pell/Lean/Example.lean#L1349) | [L1242 · 20](pell/Rocq/Example.v#L1242) | [L1540 · 14](pell/Isabelle/Example.thy#L1540) | [`PELL_CONSECUTIVE_SCALED_DIVISOR` · L1403 · 13](pell/HOLLight/Example.ml#L1403) |
| `consecutive_lower_window_exact_period` | [L1369 · 19](pell/Lean/Example.lean#L1369) | [L1269 · 17](pell/Rocq/Example.v#L1269) | [L1561 · 20](pell/Isabelle/Example.thy#L1561) | [`PELL_CONSECUTIVE_LOWER_WINDOW_EXACT_PERIOD` · L1438 · 4](pell/HOLLight/Example.ml#L1438) |
| `consecutive_lower_window_least_return` | [L1390 · 11](pell/Lean/Example.lean#L1390) | [L1289 · 9](pell/Rocq/Example.v#L1289) | [L1584 · 7](pell/Isabelle/Example.thy#L1584) | [`PELL_CONSECUTIVE_LOWER_WINDOW_LEAST_RETURN` · L1445 · 7](pell/HOLLight/Example.ml#L1445) |
| `consecutive_lower_window_lift` | [L1404 · 13](pell/Lean/Example.lean#L1404) | [L1302 · 12](pell/Rocq/Example.v#L1302) | [L1595 · 18](pell/Isabelle/Example.thy#L1595) | [`PELL_CONSECUTIVE_LOWER_WINDOW_LIFT` · L1457 · 6](pell/HOLLight/Example.ml#L1457) |
| `consecutive_lower_period_lift` | [L1420 · 23](pell/Lean/Example.lean#L1420) | [L1318 · 11](pell/Rocq/Example.v#L1318) | [L1617 · 16](pell/Isabelle/Example.thy#L1617) | [`PELL_CONSECUTIVE_LOWER_PERIOD_LIFT` · L1475 · 12](pell/HOLLight/Example.ml#L1475) |
| `consecutive_lower_period_power` | [L1446 · 8](pell/Lean/Example.lean#L1446) | [L1332 · 8](pell/Rocq/Example.v#L1332) | [L1636 · 6](pell/Isabelle/Example.thy#L1636) | [`PELL_CONSECUTIVE_LOWER_PERIOD_POWER` · L1491 · 5](pell/HOLLight/Example.ml#L1491) |
| `consecutive_lower_power_return` | [L1456 · 5](pell/Lean/Example.lean#L1456) | [L1342 · 5](pell/Rocq/Example.v#L1342) | [L1645 · 5](pell/Isabelle/Example.thy#L1645) | [`PELL_CONSECUTIVE_LOWER_POWER_RETURN` · L1499 · 3](pell/HOLLight/Example.ml#L1499) |
| `consecutive_lower_period_one` | [L1463 · 4](pell/Lean/Example.lean#L1463) | [L1350 · 5](pell/Rocq/Example.v#L1350) | [L1653 · 4](pell/Isabelle/Example.thy#L1653) | [`PELL_CONSECUTIVE_LOWER_PERIOD_ONE` · L1506 · 1](pell/HOLLight/Example.ml#L1506) |
| `consecutive_lower_period_two` | [L1469 · 8](pell/Lean/Example.lean#L1469) | [L1357 · 8](pell/Rocq/Example.v#L1357) | [L1660 · 7](pell/Isabelle/Example.thy#L1660) | [`PELL_CONSECUTIVE_LOWER_PERIOD_TWO` · L1510 · 7](pell/HOLLight/Example.ml#L1510) |
| `consecutive_lower_precision_preimage` | [L1479 · 17](pell/Lean/Example.lean#L1479) | [L1368 · 16](pell/Rocq/Example.v#L1368) | [L1670 · 19](pell/Isabelle/Example.thy#L1670) | [`PELL_CONSECUTIVE_LOWER_PRECISION_PREIMAGE` · L1526 · 12](pell/HOLLight/Example.ml#L1526) |
| `consecutive_lower_precision_plateaus` | [L1499 · 4](pell/Lean/Example.lean#L1499) | [L1387 · 3](pell/Rocq/Example.v#L1387) | [L1693 · 5](pell/Isabelle/Example.thy#L1693) | [`PELL_CONSECUTIVE_LOWER_PRECISION_PLATEAUS` · L1542 · 3](pell/HOLLight/Example.ml#L1542) |
| `consecutive_lower_precision_degenerate` | [L1506 · 5](pell/Lean/Example.lean#L1506) | [L1394 · 6](pell/Rocq/Example.v#L1394) | [L1703 · 4](pell/Isabelle/Example.thy#L1703) | [`PELL_CONSECUTIVE_LOWER_PRECISION_DEGENERATE` · L1550 · 4](pell/HOLLight/Example.ml#L1550) |
| `signed_dyadic_factor` | [L1513 · 8](pell/Lean/Example.lean#L1513) | [L1403 · 11](pell/Rocq/Example.v#L1403) | [L1710 · 13](pell/Isabelle/Example.thy#L1710) | [`PELL_SIGNED_DYADIC_FACTOR` · L1557 · 10](pell/HOLLight/Example.ml#L1557) |
| `consecutive_lower_period_spectrum` | [L1523 · 17](pell/Lean/Example.lean#L1523) | [L1416 · 14](pell/Rocq/Example.v#L1416) | [L1727 · 24](pell/Isabelle/Example.thy#L1727) | [`PELL_CONSECUTIVE_LOWER_PERIOD_SPECTRUM` · L1570 · 15](pell/HOLLight/Example.ml#L1570) |
| `dyadic_neighbor_divides` | [L1542 · 15](pell/Lean/Example.lean#L1542) | [L1433 · 8](pell/Rocq/Example.v#L1433) | [L1755 · 15](pell/Isabelle/Example.thy#L1755) | [`PELL_DYADIC_NEIGHBOR_DIVIDES` · L1596 · 5](pell/HOLLight/Example.ml#L1596) |
| `consecutive_lower_parameter_cut` | [L1559 · 6](pell/Lean/Example.lean#L1559) | [L1444 · 9](pell/Rocq/Example.v#L1444) | [L1773 · 5](pell/Isabelle/Example.thy#L1773) | [`PELL_CONSECUTIVE_LOWER_PARAMETER_CUT` · L1604 · 6](pell/HOLLight/Example.ml#L1604) |
| `consecutive_lower_parameter_two` | [L1568 · 6](pell/Lean/Example.lean#L1568) | [L1457 · 5](pell/Rocq/Example.v#L1457) | [L1781 · 5](pell/Isabelle/Example.thy#L1781) | [`PELL_CONSECUTIVE_LOWER_PARAMETER_TWO` · L1614 · 2](pell/HOLLight/Example.ml#L1614) |
| `consecutive_lower_parameter_exact` | [L1577 · 17](pell/Lean/Example.lean#L1577) | [L1466 · 14](pell/Rocq/Example.v#L1466) | [L1789 · 15](pell/Isabelle/Example.thy#L1789) | [`PELL_CONSECUTIVE_LOWER_PARAMETER_EXACT` · L1620 · 11](pell/HOLLight/Example.ml#L1620) |
| `consecutive_lower_parameter_cap` | [L1598 · 4](pell/Lean/Example.lean#L1598) | [L1485 · 6](pell/Rocq/Example.v#L1485) | [L1808 · 5](pell/Isabelle/Example.thy#L1808) | [`PELL_CONSECUTIVE_LOWER_PARAMETER_CAP` · L1636 · 5](pell/HOLLight/Example.ml#L1636) |
| `dyadic_half_class` | [L1604 · 8](pell/Lean/Example.lean#L1604) | [L1493 · 8](pell/Rocq/Example.v#L1493) | [L1816 · 16](pell/Isabelle/Example.thy#L1816) | [`PELL_DYADIC_HALF_CLASS` · L1644 · 7](pell/HOLLight/Example.ml#L1644) |
| `consecutive_lower_parameter_blocks` | [L1614 · 10](pell/Lean/Example.lean#L1614) | [L1504 · 11](pell/Rocq/Example.v#L1504) | [L1835 · 14](pell/Isabelle/Example.thy#L1835) | [`PELL_CONSECUTIVE_LOWER_PARAMETER_BLOCKS` · L1655 · 9](pell/HOLLight/Example.ml#L1655) |
| `adjacent_block_index` | [L1627 · 14](pell/Lean/Example.lean#L1627) | [L1519 · 10](pell/Rocq/Example.v#L1519) | [L1853 · 22](pell/Isabelle/Example.thy#L1853) | [`PELL_ADJACENT_BLOCK_INDEX` · L1668 · 9](pell/HOLLight/Example.ml#L1668) |
| `consecutive_lower_parameter_enumeration` | [L1644 · 25](pell/Lean/Example.lean#L1644) | [L1532 · 18](pell/Rocq/Example.v#L1532) | [L1879 · 14](pell/Isabelle/Example.thy#L1879) | [`PELL_CONSECUTIVE_LOWER_PARAMETER_ENUMERATION` · L1682 · 14](pell/HOLLight/Example.ml#L1682) |

### Additional declarations

| Theorem | Lean | Isabelle | HOL Light |
|---|---|---|---|
| `chebyshev_polynomial_eval` | [L532 · 11](pell/Lean/Example.lean#L532) | Unmapped | Unmapped |

## sequence

Fibonacci and Lucas sums, divisibility and convolutions.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `window_sum` | [L16 · 8](sequence/Lean/Example.lean#L16) | [L16 · 4](sequence/Rocq/Example.v#L16) | [L16 · 1](sequence/Isabelle/Example.thy#L16) | [`WINDOW_SUM` · L1233 · 2](sequence/HOLLight/Example.ml#L1233) |
| `stride_sum` | [L26 · 7](sequence/Lean/Example.lean#L26) | [L23 · 6](sequence/Rocq/Example.v#L23) | [L19 · 7](sequence/Isabelle/Example.thy#L19) | [`STRIDE_SUM` · L1239 · 2](sequence/HOLLight/Example.ml#L1239) |
| `square_sum` | [L35 · 8](sequence/Lean/Example.lean#L35) | [L32 · 6](sequence/Rocq/Example.v#L32) | [L28 · 7](sequence/Isabelle/Example.thy#L28) | [`SQUARE_SUM` · L1245 · 4](sequence/HOLLight/Example.ml#L1245) |
| `ten_terms` | [L45 · 14](sequence/Lean/Example.lean#L45) | [L41 · 5](sequence/Rocq/Example.v#L41) | [L38 · 11](sequence/Isabelle/Example.thy#L38) | [`TEN_TERM_WINDOW` · L19 · 5](sequence/HOLLight/Example.ml#L19) |
| `fib_ten` | [L61 · 2](sequence/Lean/Example.lean#L61) | [L66 · 1](sequence/Rocq/Example.v#L66) | [L83 · alias](sequence/Isabelle/Example.thy#L83) | [`FIB_TEN_WINDOW` · L29 · 2](sequence/HOLLight/Example.ml#L29) |
| `lucas_ten` | [L64 · 2](sequence/Lean/Example.lean#L64) | [L68 · 1](sequence/Rocq/Example.v#L68) | [L84 · alias](sequence/Isabelle/Example.thy#L84) | [`LUCAS_TEN_WINDOW` · L31 · 2](sequence/HOLLight/Example.ml#L31) |
| `addition` | [L67 · 9](sequence/Lean/Example.lean#L67) | [L51 · 12](sequence/Rocq/Example.v#L51) | [L51 · 13](sequence/Isabelle/Example.thy#L51) | [`rank_addition` · L176 · 8](sequence/HOLLight/Example.ml#L176) |
| `odd_double` | [L78 · 2](sequence/Lean/Example.lean#L78) | [L72 · 1](sequence/Rocq/Example.v#L72) | [L85 · 1](sequence/Isabelle/Example.thy#L85) | [`lp_odd_double` · L647 · 1](sequence/HOLLight/Example.ml#L647) |
| `even_double` | [L81 · 5](sequence/Lean/Example.lean#L81) | [L74 · 1](sequence/Rocq/Example.v#L74) | [L87 · 1](sequence/Isabelle/Example.thy#L87) | [`EVEN_DOUBLE` · L1258 · 2](sequence/HOLLight/Example.ml#L1258) |
| `lucas_from_fib` | [L88 · 2](sequence/Lean/Example.lean#L88) | [L76 · 4](sequence/Rocq/Example.v#L76) | [L89 · 1](sequence/Isabelle/Example.thy#L89) | [`conv_lucas` · L99 · 4](sequence/HOLLight/Example.ml#L99) |
| `gcd_shift` | [L91 · 6](sequence/Lean/Example.lean#L91) | [L82 · 5](sequence/Rocq/Example.v#L82) | [L65 · 8](sequence/Isabelle/Example.thy#L65) | [`GCD_SHIFT` · L1263 · 2](sequence/HOLLight/Example.ml#L1263) |
| `common_divisor` | [L99 · 2](sequence/Lean/Example.lean#L99) | [L89 · 8](sequence/Rocq/Example.v#L89) | [L74 · 1](sequence/Isabelle/Example.thy#L74) | [`COMMON_DIVISOR` · L1269 · 1](sequence/HOLLight/Example.ml#L1269) |
| `fib_coprime` | [L103 · 2](sequence/Lean/Example.lean#L103) | [L100 · 1](sequence/Rocq/Example.v#L100) | [L91 · 1](sequence/Isabelle/Example.thy#L91) | [`rank_coprime` · L195 · 3](sequence/HOLLight/Example.ml#L195) |
| `lucas_coprime` | [L106 · 2](sequence/Lean/Example.lean#L106) | [L102 · 1](sequence/Rocq/Example.v#L102) | [L93 · 1](sequence/Isabelle/Example.thy#L93) | [`LUCAS_COPRIME` · L1274 · 2](sequence/HOLLight/Example.ml#L1274) |
| `fib_gcd_add` | [L109 · 2](sequence/Lean/Example.lean#L109) | [L118 · 9](sequence/Rocq/Example.v#L118) | [L95 · 9](sequence/Isabelle/Example.thy#L95) | [`rank_add_gcd` · L206 · 4](sequence/HOLLight/Example.ml#L206) |
| `fib_gcd_remainder` | [L116 · 3](sequence/Lean/Example.lean#L116) | [L129 · 11](sequence/Rocq/Example.v#L129) | [L106 · 11](sequence/Isabelle/Example.thy#L106) | [`FIB_GCD_REMAINDER` · L1279 · 3](sequence/HOLLight/Example.ml#L1279) |
| `fib_gcd` | [L113 · 1](sequence/Lean/Example.lean#L113) | [L143 · 7](sequence/Rocq/Example.v#L143) | [L119 · 10](sequence/Isabelle/Example.thy#L119) | [`rank_gcd_fib` · L213 · 11](sequence/HOLLight/Example.ml#L213) |
| `fib_dvd_of_index` | [L121 · 2](sequence/Lean/Example.lean#L121) | [L152 · 1](sequence/Rocq/Example.v#L152) | [L131 · 5](sequence/Isabelle/Example.thy#L131) | [`layer_fib_dvd` · L531 · 2](sequence/HOLLight/Example.ml#L531) |
| `fib_shared_divisor` | [L124 · 2](sequence/Lean/Example.lean#L124) | [L155 · 6](sequence/Rocq/Example.v#L155) | [L137 · 1](sequence/Isabelle/Example.thy#L137) | [`FIB_SHARED_DIVISOR` · L1285 · 1](sequence/HOLLight/Example.ml#L1285) |
| `fib_rank_test` | [L131 · 8](sequence/Lean/Example.lean#L131) | [L167 · 9](sequence/Rocq/Example.v#L167) | [L142 · 12](sequence/Isabelle/Example.thy#L142) | [`layer_index_hits` · L536 · 11](sequence/HOLLight/Example.ml#L536) |
| `simultaneous_ranks` | [L141 · 2](sequence/Lean/Example.lean#L141) | [L179 · 6](sequence/Rocq/Example.v#L179) | [L157 · 1](sequence/Isabelle/Example.thy#L157) | [`SIMULTANEOUS_RANKS` · L1289 · 2](sequence/HOLLight/Example.ml#L1289) |
| `fib_index_rank` | [L145 · 8](sequence/Lean/Example.lean#L145) | [L201 · 9](sequence/Rocq/Example.v#L201) | [L161 · 21](sequence/Isabelle/Example.thy#L161) | [`FIB_INDEX_RANK` · L1295 · 3](sequence/HOLLight/Example.ml#L1295) |
| `fib_dvd_iff_index` | [L154 · 2](sequence/Lean/Example.lean#L154) | [L212 · 1](sequence/Rocq/Example.v#L212) | [L185 · 1](sequence/Isabelle/Example.thy#L185) | [`FIB_DVD_IFF_INDEX` · L1301 · 1](sequence/HOLLight/Example.ml#L1301) |
| `rank_certificate` | [L157 · 10](sequence/Lean/Example.lean#L157) | [L216 · 6](sequence/Rocq/Example.v#L216) | [L187 · 22](sequence/Isabelle/Example.thy#L187) | [`RANK_CERTIFICATE` · L1305 · 1](sequence/HOLLight/Example.ml#L1305) |
| `rank_twelve` | [L169 · 1](sequence/Lean/Example.lean#L169) | [L226 · 6](sequence/Rocq/Example.v#L226) | [L211 · 1](sequence/Isabelle/Example.thy#L211) | [`RANK_TWELVE` · L1316 · 1](sequence/HOLLight/Example.ml#L1316) |
| `rank_seven` | [L170 · 1](sequence/Lean/Example.lean#L170) | [L233 · 6](sequence/Rocq/Example.v#L233) | [L213 · 1](sequence/Isabelle/Example.thy#L213) | [`RANK_SEVEN` · L1319 · 1](sequence/HOLLight/Example.ml#L1319) |
| `seven_and_twelve` | [L171 · 2](sequence/Lean/Example.lean#L171) | [L240 · 1](sequence/Rocq/Example.v#L240) | [L215 · 4](sequence/Isabelle/Example.thy#L215) | [`SEVEN_AND_TWELVE` · L1322 · 2](sequence/HOLLight/Example.ml#L1322) |
| `mixed_window_sum` | [L175 · 8](sequence/Lean/Example.lean#L175) | [L244 · 4](sequence/Rocq/Example.v#L244) | [L221 · 6](sequence/Isabelle/Example.thy#L221) | [`MIXED_WINDOW_SUM` · L51 · 3](sequence/HOLLight/Example.ml#L51) |
| `response_step` | [L189 · 11](sequence/Lean/Example.lean#L189) | [L254 · 14](sequence/Rocq/Example.v#L254) | [L236 · 12](sequence/Isabelle/Example.thy#L236) | [`RESPONSE_STEP` · L69 · 4](sequence/HOLLight/Example.ml#L69) |
| `forced_solution` | [L203 · 7](sequence/Lean/Example.lean#L203) | [L270 · 9](sequence/Rocq/Example.v#L270) | [L258 · 8](sequence/Isabelle/Example.thy#L258) | [`FORCED_SOLUTION` · L80 · 6](sequence/HOLLight/Example.ml#L80) |
| `forced_unique` | [L212 · 4](sequence/Lean/Example.lean#L212) | [L282 · 2](sequence/Rocq/Example.v#L282) | [L271 · 1](sequence/Isabelle/Example.thy#L271) | [`FORCED_UNIQUE` · L90 · 5](sequence/HOLLight/Example.ml#L90) |
| `lucas_convolution` | [L219 · 7](sequence/Lean/Example.lean#L219) | [L289 · 6](sequence/Rocq/Example.v#L289) | [L279 · 8](sequence/Isabelle/Example.thy#L279) | [`LUCAS_CONVOLUTION` · L106 · 4](sequence/HOLLight/Example.ml#L106) |
| `fib_convolution` | [L232 · 9](sequence/Lean/Example.lean#L232) | [L300 · 11](sequence/Rocq/Example.v#L300) | [L296 · 9](sequence/Isabelle/Example.thy#L296) | [`FIB_CONVOLUTION` · L117 · 6](sequence/HOLLight/Example.ml#L117) |
| `response_superposition` | [L242 · 2](sequence/Lean/Example.lean#L242) | [L313 · 2](sequence/Rocq/Example.v#L313) | [L307 · 1](sequence/Isabelle/Example.thy#L307) | [`RESPONSE_SUPERPOSITION` · L126 · 4](sequence/HOLLight/Example.ml#L126) |
| `impulse_response` | [L246 · 4](sequence/Lean/Example.lean#L246) | [L318 · 12](sequence/Rocq/Example.v#L318) | [L310 · 4](sequence/Isabelle/Example.thy#L310) | [`IMPULSE_RESPONSE` · L143 · 3](sequence/HOLLight/Example.ml#L143) |
| `lucas_kernel` | [L253 · 12](sequence/Lean/Example.lean#L253) | [L333 · 10](sequence/Rocq/Example.v#L333) | [L316 · 12](sequence/Isabelle/Example.thy#L316) | [`LUCAS_KERNEL` · L161 · 2](sequence/HOLLight/Example.ml#L161) |
| `lucas_self_convolution` | [L267 · 2](sequence/Lean/Example.lean#L267) | [L346 · 1](sequence/Rocq/Example.v#L346) | [L330 · 1](sequence/Isabelle/Example.thy#L330) | [`LUCAS_SELF_CONVOLUTION` · L166 · 2](sequence/HOLLight/Example.ml#L166) |
| `fib_double_lucas` | [L271 · 6](sequence/Lean/Example.lean#L271) | [L350 · 5](sequence/Rocq/Example.v#L350) | [L333 · 8](sequence/Isabelle/Example.thy#L333) | [`FIB_DOUBLE_LUCAS` · L190 · 2](sequence/HOLLight/Example.ml#L190) |
| `fib_lucas_gcd` | [L278 · 6](sequence/Lean/Example.lean#L278) | [L357 · 3](sequence/Rocq/Example.v#L357) | [L343 · 9](sequence/Isabelle/Example.thy#L343) | [`FIB_LUCAS_GCD` · L201 · 2](sequence/HOLLight/Example.ml#L201) |
| `lucas_index_rank` | [L291 · 16](sequence/Lean/Example.lean#L291) | [L366 · 15](sequence/Rocq/Example.v#L366) | [L363 · 29](sequence/Isabelle/Example.thy#L363) | [`LUCAS_INDEX_RANK` · L271 · 2](sequence/HOLLight/Example.ml#L271) |
| `lucas_dvd_fib_iff` | [L308 · 2](sequence/Lean/Example.lean#L308) | [L383 · 1](sequence/Rocq/Example.v#L383) | [L395 · 1](sequence/Isabelle/Example.thy#L395) | [`LUCAS_DVD_FIB_IFF` · L250 · 18](sequence/HOLLight/Example.ml#L250) |
| `divisor_shift` | [L312 · 3](sequence/Lean/Example.lean#L312) | [L386 · 3](sequence/Rocq/Example.v#L386) | [L398 · 4](sequence/Isabelle/Example.thy#L398) | [`DIVISOR_SHIFT` · L277 · 2](sequence/HOLLight/Example.ml#L277) |
| `lucas_odd_multiple` | [L317 · 12](sequence/Lean/Example.lean#L317) | [L392 · 8](sequence/Rocq/Example.v#L392) | [L406 · 17](sequence/Isabelle/Example.thy#L406) | [`LUCAS_ODD_MULTIPLE` · L283 · 6](sequence/HOLLight/Example.ml#L283) |
| `lucas_dvd_lucas_iff` | [L330 · 21](sequence/Lean/Example.lean#L330) | [L402 · 16](sequence/Rocq/Example.v#L402) | [L425 · 22](sequence/Isabelle/Example.thy#L425) | [`LUCAS_DVD_LUCAS_IFF` · L301 · 15](sequence/HOLLight/Example.ml#L301) |
| `two_lucas_hits` | [L353 · 2](sequence/Lean/Example.lean#L353) | [L421 · 1](sequence/Rocq/Example.v#L421) | [L450 · 1](sequence/Isabelle/Example.thy#L450) | [`TWO_LUCAS_HITS` · L319 · 1](sequence/HOLLight/Example.ml#L319) |
| `lucas_even_iff` | [L360 · 5](sequence/Lean/Example.lean#L360) | [L431 · 5](sequence/Rocq/Example.v#L431) | [L460 · 2](sequence/Isabelle/Example.thy#L460) | [`LUCAS_EVEN_IFF` · L338 · 2](sequence/HOLLight/Example.ml#L338) |
| `fib_lucas_gcd_exact` | [L366 · 7](sequence/Lean/Example.lean#L366) | [L438 · 9](sequence/Rocq/Example.v#L438) | [L464 · 11](sequence/Isabelle/Example.thy#L464) | [`FIB_LUCAS_GCD_EXACT` · L343 · 1](sequence/HOLLight/Example.ml#L343) |
| `lucas_dvd_fib_all` | [L375 · 5](sequence/Lean/Example.lean#L375) | [L449 · 5](sequence/Rocq/Example.v#L449) | [L477 · 6](sequence/Isabelle/Example.thy#L477) | [`LUCAS_DVD_FIB_ALL` · L347 · 3](sequence/HOLLight/Example.ml#L347) |
| `lucas_dvd_lucas_all` | [L382 · 5](sequence/Lean/Example.lean#L382) | [L457 · 5](sequence/Rocq/Example.v#L457) | [L486 · 8](sequence/Isabelle/Example.thy#L486) | [`LUCAS_DVD_LUCAS_ALL` · L354 · 3](sequence/HOLLight/Example.ml#L354) |
| `fib_factor_witness` | [L408 · 5](sequence/Lean/Example.lean#L408) | [L485 · 8](sequence/Rocq/Example.v#L485) | [L509 · 17](sequence/Isabelle/Example.thy#L509) | [`FIB_FACTOR_WITNESS` · L399 · 11](sequence/HOLLight/Example.ml#L399) |
| `lucas_factor_witness` | [L415 · 4](sequence/Lean/Example.lean#L415) | [L496 · 2](sequence/Rocq/Example.v#L496) | [L530 · 10](sequence/Isabelle/Example.thy#L530) | [`LUCAS_FACTOR_WITNESS` · L413 · 4](sequence/HOLLight/Example.ml#L413) |
| `fib_prime_index` | [L427 · 18](sequence/Lean/Example.lean#L427) | [L504 · 14](sequence/Rocq/Example.v#L504) | [L553 · 18](sequence/Isabelle/Example.thy#L553) | [`FIB_PRIME_INDEX` · L420 · 12](sequence/HOLLight/Example.ml#L420) |
| `odd_cofactor_sieve` | [L447 · 22](sequence/Lean/Example.lean#L447) | [L530 · 16](sequence/Rocq/Example.v#L530) | [L591 · 26](sequence/Isabelle/Example.thy#L591) | [`ODD_COFACTOR_SIEVE` · L435 · 19](sequence/HOLLight/Example.ml#L435) |
| `lucas_prime_index` | [L471 · 10](sequence/Lean/Example.lean#L471) | [L550 · 6](sequence/Rocq/Example.v#L550) | [L621 · 9](sequence/Isabelle/Example.thy#L621) | [`LUCAS_PRIME_INDEX` · L458 · 5](sequence/HOLLight/Example.ml#L458) |
| `prime_index_examples` | [L483 · 1](sequence/Lean/Example.lean#L483) | [L568 · 6](sequence/Rocq/Example.v#L568) | [L658 · 10](sequence/Isabelle/Example.thy#L658) | [`PRIME_INDEX_EXAMPLES` · L466 · 5](sequence/HOLLight/Example.ml#L466) |
| `fib_dyadic_product` | [L486 · 4](sequence/Lean/Example.lean#L486) | [L582 · 3](sequence/Rocq/Example.v#L582) | [L671 · 1](sequence/Isabelle/Example.thy#L671) | [`FIB_DYADIC_PRODUCT` · L479 · 1](sequence/HOLLight/Example.ml#L479) |
| `lucas_dyadic_coprime` | [L496 · 6](sequence/Lean/Example.lean#L496) | [L601 · 8](sequence/Rocq/Example.v#L601) | [L687 · 8](sequence/Isabelle/Example.thy#L687) | [`LUCAS_DYADIC_COPRIME` · L490 · 6](sequence/HOLLight/Example.ml#L490) |
| `lucas_dyadic_new_prime` | [L503 · 9](sequence/Lean/Example.lean#L503) | [L625 · 7](sequence/Rocq/Example.v#L625) | [L723 · 13](sequence/Isabelle/Example.thy#L723) | [`LUCAS_DYADIC_NEW_PRIME` · L499 · 10](sequence/HOLLight/Example.ml#L499) |
| `lucas_dyadic_primes_unbounded` | [L514 · 13](sequence/Lean/Example.lean#L514) | [L636 · 20](sequence/Rocq/Example.v#L636) | [L740 · 19](sequence/Isabelle/Example.thy#L740) | [`LUCAS_DYADIC_PRIMES_UNBOUNDED` · L513 · 12](sequence/HOLLight/Example.ml#L513) |
| `prime_power_rank_iff` | [L529 · 18](sequence/Lean/Example.lean#L529) | [L673 · 12](sequence/Rocq/Example.v#L673) | [L787 · 25](sequence/Isabelle/Example.thy#L787) | [`PRIME_POWER_RANK_IFF` · L550 · 17](sequence/HOLLight/Example.ml#L550) |
| `dyadic_divisor_rank` | [L549 · 9](sequence/Lean/Example.lean#L549) | [L688 · 8](sequence/Rocq/Example.v#L688) | [L816 · 12](sequence/Isabelle/Example.thy#L816) | [`DYADIC_DIVISOR_RANK` · L571 · 7](sequence/HOLLight/Example.ml#L571) |
| `dyadic_divisor_hits` | [L560 · 1](sequence/Lean/Example.lean#L560) | [L699 · 1](sequence/Rocq/Example.v#L699) | [L832 · 1](sequence/Isabelle/Example.thy#L832) | [`DYADIC_DIVISOR_HITS` · L581 · 1](sequence/HOLLight/Example.ml#L581) |
| `dyadic_fib_gcd` | [L563 · 11](sequence/Lean/Example.lean#L563) | [L703 · 13](sequence/Rocq/Example.v#L703) | [L837 · 20](sequence/Isabelle/Example.thy#L837) | [`DYADIC_FIB_GCD` · L585 · 7](sequence/HOLLight/Example.ml#L585) |
| `dyadic_prime_rank_exists` | [L576 · 3](sequence/Lean/Example.lean#L576) | [L719 · 3](sequence/Rocq/Example.v#L719) | [L859 · 1](sequence/Isabelle/Example.thy#L859) | [`DYADIC_PRIME_RANK_EXISTS` · L595 · 1](sequence/HOLLight/Example.ml#L595) |
| `dyadic_lucas_hits` | [L581 · 21](sequence/Lean/Example.lean#L581) | [L725 · 20](sequence/Rocq/Example.v#L725) | [L862 · 33](sequence/Isabelle/Example.thy#L862) | [`DYADIC_LUCAS_HITS` · L599 · 26](sequence/HOLLight/Example.ml#L599) |
| `dyadic_lucas_gcd` | [L604 · 11](sequence/Lean/Example.lean#L604) | [L748 · 14](sequence/Rocq/Example.v#L748) | [L899 · 25](sequence/Isabelle/Example.thy#L899) | [`DYADIC_LUCAS_GCD` · L629 · 8](sequence/HOLLight/Example.ml#L629) |
| `lucas_signed_double` | [L632 · 9](sequence/Lean/Example.lean#L632) | [L771 · 6](sequence/Rocq/Example.v#L771) | [L936 · 14](sequence/Isabelle/Example.thy#L936) | [`LUCAS_SIGNED_DOUBLE` · L651 · 5](sequence/HOLLight/Example.ml#L651) |
| `dyadic_negative_multiplier` | [L644 · 5](sequence/Lean/Example.lean#L644) | [L781 · 3](sequence/Rocq/Example.v#L781) | [L954 · 6](sequence/Isabelle/Example.thy#L954) | [`DYADIC_NEGATIVE_MULTIPLIER` · L660 · 2](sequence/HOLLight/Example.ml#L660) |
| `fib_sign_reversal` | [L656 · 7](sequence/Lean/Example.lean#L656) | [L790 · 11](sequence/Rocq/Example.v#L790) | [L969 · 9](sequence/Isabelle/Example.thy#L969) | [`FIB_SIGN_REVERSAL` · L670 · 4](sequence/HOLLight/Example.ml#L670) |
| `positive_rank_period` | [L665 · 2](sequence/Lean/Example.lean#L665) | [L804 · 2](sequence/Rocq/Example.v#L804) | [L982 · 1](sequence/Isabelle/Example.thy#L982) | [`POSITIVE_RANK_PERIOD` · L677 · 1](sequence/HOLLight/Example.ml#L677) |
| `negative_rank_period` | [L682 · 12](sequence/Lean/Example.lean#L682) | [L826 · 8](sequence/Rocq/Example.v#L826) | [L1007 · 13](sequence/Isabelle/Example.thy#L1007) | [`NEGATIVE_RANK_PERIOD` · L693 · 10](sequence/HOLLight/Example.ml#L693) |
| `lucas_modulus_period` | [L696 · 13](sequence/Lean/Example.lean#L696) | [L837 · 12](sequence/Rocq/Example.v#L837) | [L1024 · 13](sequence/Isabelle/Example.thy#L1024) | [`LUCAS_MODULUS_PERIOD` · L706 · 12](sequence/HOLLight/Example.ml#L706) |
| `dyadic_divisor_period` | [L711 · 6](sequence/Lean/Example.lean#L711) | [L852 · 7](sequence/Rocq/Example.v#L852) | [L1040 · 13](sequence/Isabelle/Example.thy#L1040) | [`DYADIC_DIVISOR_PERIOD` · L721 · 5](sequence/HOLLight/Example.ml#L721) |
| `fib_return_shift` | [L719 · 7](sequence/Lean/Example.lean#L719) | [L862 · 10](sequence/Rocq/Example.v#L862) | [L1057 · 10](sequence/Isabelle/Example.thy#L1057) | [`FIB_RETURN_SHIFT` · L729 · 5](sequence/HOLLight/Example.ml#L729) |
| `fib_period_test` | [L728 · 25](sequence/Lean/Example.lean#L728) | [L874 · 18](sequence/Rocq/Example.v#L874) | [L1071 · 31](sequence/Isabelle/Example.thy#L1071) | [`FIB_PERIOD_TEST` · L737 · 20](sequence/HOLLight/Example.ml#L737) |
| `lucas_modulus_period_all` | [L755 · 10](sequence/Lean/Example.lean#L755) | [L894 · 7](sequence/Rocq/Example.v#L894) | [L1106 · 19](sequence/Isabelle/Example.thy#L1106) | [`LUCAS_MODULUS_PERIOD_ALL` · L760 · 9](sequence/HOLLight/Example.ml#L760) |
| `period_from_return` | [L767 · 6](sequence/Lean/Example.lean#L767) | [L904 · 15](sequence/Rocq/Example.v#L904) | [L1129 · 10](sequence/Isabelle/Example.thy#L1129) | [`PERIOD_FROM_RETURN` · L772 · 7](sequence/HOLLight/Example.ml#L772) |
| `prime_power_period_certificate` | [L775 · 17](sequence/Lean/Example.lean#L775) | [L922 · 14](sequence/Rocq/Example.v#L922) | [L1143 · 26](sequence/Isabelle/Example.thy#L1143) | [`PRIME_POWER_PERIOD_CERTIFICATE` · L782 · 19](sequence/HOLLight/Example.ml#L782) |
| `fib_signed_double` | [L799 · 6](sequence/Lean/Example.lean#L799) | [L944 · 2](sequence/Rocq/Example.v#L944) | [L1180 · 1](sequence/Isabelle/Example.thy#L1180) | [`FIB_SIGNED_DOUBLE` · L811 · 2](sequence/HOLLight/Example.ml#L811) |
| `fib_first_hit_successor` | [L808 · 7](sequence/Lean/Example.lean#L808) | [L950 · 6](sequence/Rocq/Example.v#L950) | [L1185 · 11](sequence/Isabelle/Example.thy#L1185) | [`FIB_FIRST_HIT_SUCCESSOR` · L817 · 10](sequence/HOLLight/Example.ml#L817) |
| `double_sign_return` | [L669 · 11](sequence/Lean/Example.lean#L669) | [L809 · 14](sequence/Rocq/Example.v#L809) | [L987 · 16](sequence/Isabelle/Example.thy#L987) | [`DOUBLE_SIGN_RETURN` · L681 · 9](sequence/HOLLight/Example.ml#L681) |
| `fib_modulus_period` | [L817 · 22](sequence/Lean/Example.lean#L817) | [L959 · 19](sequence/Rocq/Example.v#L959) | [L1200 · 29](sequence/Isabelle/Example.thy#L1200) | [`FIB_MODULUS_PERIOD` · L840 · 17](sequence/HOLLight/Example.ml#L840) |
| `fib_modulus_period_all` | [L841 · 22](sequence/Lean/Example.lean#L841) | [L981 · 14](sequence/Rocq/Example.v#L981) | [L1233 · 28](sequence/Isabelle/Example.thy#L1233) | [`FIB_MODULUS_PERIOD_ALL` · L871 · 16](sequence/HOLLight/Example.ml#L871) |
| `lucas_fib_add_coordinates` | [L866 · 15](sequence/Lean/Example.lean#L866) | [L998 · 14](sequence/Rocq/Example.v#L998) | [L1264 · 8](sequence/Isabelle/Example.thy#L1264) | [`LUCAS_FIB_ADD_COORDINATES` · L891 · 5](sequence/HOLLight/Example.ml#L891) |
| `fib_multiple_expansion` | [L885 · 16](sequence/Lean/Example.lean#L885) | [L1016 · 17](sequence/Rocq/Example.v#L1016) | [L1276 · 17](sequence/Isabelle/Example.thy#L1276) | [`FIB_MULTIPLE_EXPANSION` · L900 · 13](sequence/HOLLight/Example.ml#L900) |
| `fib_quotient_square_test` | [L907 · 26](sequence/Lean/Example.lean#L907) | [L1056 · 30](sequence/Rocq/Example.v#L1056) | [L1297 · 47](sequence/Isabelle/Example.thy#L1297) | [`FIB_QUOTIENT_SQUARE_TEST` · L918 · 31](sequence/HOLLight/Example.ml#L918) |
| `fib_odd_prime_lte` | [L937 · 31](sequence/Lean/Example.lean#L937) | [L1146 · 28](sequence/Rocq/Example.v#L1146) | [L1435 · 50](sequence/Isabelle/Example.thy#L1435) | [`FIB_ODD_PRIME_LTE` · L977 · 23](sequence/HOLLight/Example.ml#L977) |
| `fib_valuation_from_rank` | [L971 · 7](sequence/Lean/Example.lean#L971) | [L1181 · 6](sequence/Rocq/Example.v#L1181) | [L1489 · 10](sequence/Isabelle/Example.thy#L1489) | [`FIB_VALUATION_FROM_RANK` · L1004 · 7](sequence/HOLLight/Example.ml#L1004) |
| `lucas_valuation_from_rank` | [L982 · 16](sequence/Lean/Example.lean#L982) | [L1191 · 14](sequence/Rocq/Example.v#L1191) | [L1503 · 27](sequence/Isabelle/Example.thy#L1503) | [`LUCAS_VALUATION_FROM_RANK` · L1015 · 11](sequence/HOLLight/Example.ml#L1015) |
| `six_step_mod_eight` | [L1003 · 4](sequence/Lean/Example.lean#L1003) | [L1210 · 5](sequence/Rocq/Example.v#L1210) | [L1534 · 7](sequence/Isabelle/Example.thy#L1534) | [`SIX_STEP_MOD_EIGHT` · L1036 · 4](sequence/HOLLight/Example.ml#L1036) |
| `dyadic_seed_residues` | [L1009 · 9](sequence/Lean/Example.lean#L1009) | [L1218 · 7](sequence/Rocq/Example.v#L1218) | [L1545 · 13](sequence/Isabelle/Example.thy#L1545) | [`DYADIC_SEED_RESIDUES` · L1043 · 6](sequence/HOLLight/Example.ml#L1043) |
| `lucas_two_valuation` | [L1028 · 10](sequence/Lean/Example.lean#L1028) | [L1242 · 9](sequence/Rocq/Example.v#L1242) | [L1576 · 22](sequence/Isabelle/Example.thy#L1576) | [`LUCAS_TWO_VALUATION` · L1072 · 7](sequence/HOLLight/Example.ml#L1072) |
| `fib_two_valuation` | [L1040 · 24](sequence/Lean/Example.lean#L1040) | [L1254 · 23](sequence/Rocq/Example.v#L1254) | [L1601 · 48](sequence/Isabelle/Example.thy#L1601) | [`FIB_TWO_VALUATION` · L1082 · 27](sequence/HOLLight/Example.ml#L1082) |
| `two_power_rank` | [L1071 · 19](sequence/Lean/Example.lean#L1071) | [L1287 · 19](sequence/Rocq/Example.v#L1287) | [L1664 · 30](sequence/Isabelle/Example.thy#L1664) | [`TWO_POWER_RANK` · L1117 · 16](sequence/HOLLight/Example.ml#L1117) |
| `odd_prime_power_rank` | [L1093 · 13](sequence/Lean/Example.lean#L1093) | [L1309 · 15](sequence/Rocq/Example.v#L1309) | [L1697 · 21](sequence/Isabelle/Example.thy#L1697) | [`ODD_PRIME_POWER_RANK` · L1136 · 16](sequence/HOLLight/Example.ml#L1136) |
| `rank_prime_factor_test` | [L1110 · 19](sequence/Lean/Example.lean#L1110) | [L1328 · 14](sequence/Rocq/Example.v#L1328) | [L1722 · 27](sequence/Isabelle/Example.thy#L1722) | [`RANK_PRIME_FACTOR_TEST` · L1169 · 16](sequence/HOLLight/Example.ml#L1169) |
| `semiprime_rank_iff` | [L1132 · 16](sequence/Lean/Example.lean#L1132) | [L1346 · 13](sequence/Rocq/Example.v#L1346) | [L1753 · 22](sequence/Isabelle/Example.thy#L1753) | [`SEMIPRIME_RANK_IFF` · L1189 · 9](sequence/HOLLight/Example.ml#L1189) |
| `prime_index_divisor_rank` | [L1150 · 3](sequence/Lean/Example.lean#L1150) | [L1362 · 4](sequence/Rocq/Example.v#L1362) | [L1779 · 1](sequence/Isabelle/Example.thy#L1779) | [`PRIME_INDEX_DIVISOR_RANK` · L1202 · 2](sequence/HOLLight/Example.ml#L1202) |
| `prime_index_primitive_exists` | [L1155 · 4](sequence/Lean/Example.lean#L1155) | [L1369 · 5](sequence/Rocq/Example.v#L1369) | [L1784 · 6](sequence/Isabelle/Example.thy#L1784) | [`PRIME_INDEX_PRIMITIVE_EXISTS` · L1207 · 3](sequence/HOLLight/Example.ml#L1207) |
| `twice_prime_lucas_rank` | [L1161 · 8](sequence/Lean/Example.lean#L1161) | [L1377 · 8](sequence/Rocq/Example.v#L1377) | [L1794 · 14](sequence/Isabelle/Example.thy#L1794) | [`TWICE_PRIME_LUCAS_RANK` · L1213 · 5](sequence/HOLLight/Example.ml#L1213) |
| `twice_prime_primitive_exists` | [L1171 · 9](sequence/Lean/Example.lean#L1171) | [L1388 · 7](sequence/Rocq/Example.v#L1388) | [L1812 · 8](sequence/Isabelle/Example.thy#L1812) | [`TWICE_PRIME_PRIMITIVE_EXISTS` · L1221 · 8](sequence/HOLLight/Example.ml#L1221) |
| `fib_quotient_expansion` | [L1183 · 20](sequence/Lean/Example.lean#L1183) | [L1398 · 13](sequence/Rocq/Example.v#L1398) | [L1824 · 15](sequence/Isabelle/Example.thy#L1824) | [`FIB_QUOTIENT_EXPANSION` · L1327 · 12](sequence/HOLLight/Example.ml#L1327) |
| `fib_quotient_divisor_test` | [L1207 · 10](sequence/Lean/Example.lean#L1207) | [L1415 · 15](sequence/Rocq/Example.v#L1415) | [L1843 · 18](sequence/Isabelle/Example.thy#L1843) | [`FIB_QUOTIENT_DIVISOR_TEST` · L1343 · 16](sequence/HOLLight/Example.ml#L1343) |
| `fib_quotient_gcd` | [L1219 · 6](sequence/Lean/Example.lean#L1219) | [L1433 · 5](sequence/Rocq/Example.v#L1433) | [L1865 · 1](sequence/Isabelle/Example.thy#L1865) | [`FIB_QUOTIENT_GCD` · L1362 · 2](sequence/HOLLight/Example.ml#L1362) |
| `fib_block_growth` | [L1227 · 11](sequence/Lean/Example.lean#L1227) | [L1441 · 7](sequence/Rocq/Example.v#L1441) | [L1870 · 13](sequence/Isabelle/Example.thy#L1870) | [`FIB_BLOCK_GROWTH` · L1367 · 8](sequence/HOLLight/Example.ml#L1367) |
| `prime_multiplier_new_divisor` | [L1240 · 24](sequence/Lean/Example.lean#L1240) | [L1450 · 25](sequence/Rocq/Example.v#L1450) | [L1887 · 33](sequence/Isabelle/Example.thy#L1887) | [`PRIME_MULTIPLIER_NEW_DIVISOR` · L1390 · 22](sequence/HOLLight/Example.ml#L1390) |
| `prime_power_primitive_exists` | [L1267 · 17](sequence/Lean/Example.lean#L1267) | [L1478 · 14](sequence/Rocq/Example.v#L1478) | [L1924 · 22](sequence/Isabelle/Example.thy#L1924) | [`PRIME_POWER_PRIMITIVE_EXISTS` · L1416 · 17](sequence/HOLLight/Example.ml#L1416) |
| `strip_common_step` | [L1300 · 11](sequence/Lean/Example.lean#L1300) | [L1509 · 11](sequence/Rocq/Example.v#L1509) | [L1961 · 9](sequence/Isabelle/Example.thy#L1961) | [`STRIP_COMMON_STEP` · L1448 · 8](sequence/HOLLight/Example.ml#L1448) |
| `strip_common_spec` | [L1313 · 15](sequence/Lean/Example.lean#L1313) | [L1524 · 13](sequence/Rocq/Example.v#L1524) | [L1974 · 23](sequence/Isabelle/Example.thy#L1974) | [`STRIP_COMMON_SPEC` · L1460 · 16](sequence/HOLLight/Example.ml#L1460) |
| `fib_sieve_divisors` | [L1330 · 13](sequence/Lean/Example.lean#L1330) | [L1540 · 14](sequence/Rocq/Example.v#L1540) | [L2001 · 11](sequence/Isabelle/Example.thy#L2001) | [`FIB_SIEVE_DIVISORS` · L1480 · 6](sequence/HOLLight/Example.ml#L1480) |
| `primitive_part_spec` | [L1351 · 16](sequence/Lean/Example.lean#L1351) | [L1557 · 19](sequence/Rocq/Example.v#L1557) | [L2016 · 39](sequence/Isabelle/Example.thy#L2016) | [`PRIMITIVE_PART_SPEC` · L1499 · 21](sequence/HOLLight/Example.ml#L1499) |
| `primitive_part_prime_powers` | [L1369 · 12](sequence/Lean/Example.lean#L1369) | [L1580 · 18](sequence/Rocq/Example.v#L1580) | [L2059 · 28](sequence/Isabelle/Example.thy#L2059) | [`PRIMITIVE_PART_PRIME_POWERS` · L1525 · 5](sequence/HOLLight/Example.ml#L1525) |
| `primitive_part_unit_iff` | [L1384 · 11](sequence/Lean/Example.lean#L1384) | [L1601 · 18](sequence/Rocq/Example.v#L1601) | [L2091 · 13](sequence/Isabelle/Example.thy#L2091) | [`PRIMITIVE_PART_UNIT_IFF` · L1535 · 6](sequence/HOLLight/Example.ml#L1535) |
| `divisor_index_gcd` | [L1401 · 2](sequence/Lean/Example.lean#L1401) | [L1634 · 4](sequence/Rocq/Example.v#L1634) | [L2111 · 1](sequence/Isabelle/Example.thy#L2111) | [`DIVISOR_INDEX_GCD` · L1559 · 1](sequence/HOLLight/Example.ml#L1559) |
| `proper_divisor_sieve_spec` | [L1405 · 11](sequence/Lean/Example.lean#L1405) | [L1641 · 11](sequence/Rocq/Example.v#L1641) | [L2116 · 14](sequence/Isabelle/Example.thy#L2116) | [`PROPER_DIVISOR_SIEVE_SPEC` · L1563 · 12](sequence/HOLLight/Example.ml#L1563) |
| `proper_divisor_sieve_prime` | [L1418 · 9](sequence/Lean/Example.lean#L1418) | [L1656 · 11](sequence/Rocq/Example.v#L1656) | [L2134 · 11](sequence/Isabelle/Example.thy#L2134) | [`PROPER_DIVISOR_SIEVE_PRIME` · L1579 · 2](sequence/HOLLight/Example.ml#L1579) |
| `proper_divisor_sieve_detects` | [L1429 · 7](sequence/Lean/Example.lean#L1429) | [L1670 · 12](sequence/Rocq/Example.v#L1670) | [L2149 · 13](sequence/Isabelle/Example.thy#L2149) | [`PROPER_DIVISOR_SIEVE_DETECTS` · L1584 · 3](sequence/HOLLight/Example.ml#L1584) |
| `primitive_divisors_through_256` | [L1440 · 8](sequence/Lean/Example.lean#L1440) | [L1748 · 15](sequence/Rocq/Example.v#L1748) | [L2277 · 10](sequence/Isabelle/Example.thy#L2277) | [`PRIMITIVE_DIVISORS_THROUGH_256` · L1621 · 5](sequence/HOLLight/Example.ml#L1621) |
| `proper_divisor_sieve_agrees` | [L1450 · 4](sequence/Lean/Example.lean#L1450) | [L1766 · 5](sequence/Rocq/Example.v#L1766) | [L2291 · 5](sequence/Isabelle/Example.thy#L2291) | [`PROPER_DIVISOR_SIEVE_AGREES` · L1630 · 4](sequence/HOLLight/Example.ml#L1630) |
| `old_prime_power_lift` | [L1457 · 29](sequence/Lean/Example.lean#L1457) | [L1777 · 25](sequence/Rocq/Example.v#L1777) | [L2300 · 40](sequence/Isabelle/Example.thy#L2300) | [`OLD_PRIME_POWER_LIFT` · L1637 · 18](sequence/HOLLight/Example.ml#L1637) |
| `primitive_cut_obstruction` | [L1490 · 14](sequence/Lean/Example.lean#L1490) | [L1825 · 11](sequence/Rocq/Example.v#L1825) | [L2372 · 18](sequence/Isabelle/Example.thy#L2372) | [`PRIMITIVE_CUT_OBSTRUCTION` · L1659 · 12](sequence/HOLLight/Example.ml#L1659) |
| `primitive_cut_growth` | [L1507 · 3](sequence/Lean/Example.lean#L1507) | [L1840 · 7](sequence/Rocq/Example.v#L1840) | [L2395 · 6](sequence/Isabelle/Example.thy#L2395) | [`PRIMITIVE_CUT_GROWTH` · L1675 · 4](sequence/HOLLight/Example.ml#L1675) |
| `two_cut_size_bound` | [L1530 · 9](sequence/Lean/Example.lean#L1530) | [L1866 · 8](sequence/Rocq/Example.v#L1866) | [L2436 · 10](sequence/Isabelle/Example.thy#L2436) | [`TWO_CUT_SIZE_BOUND` · L1700 · 10](sequence/HOLLight/Example.ml#L1700) |
| `two_prime_support_primitive` | [L1542 · 18](sequence/Lean/Example.lean#L1542) | [L1877 · 18](sequence/Rocq/Example.v#L1877) | [L2450 · 22](sequence/Isabelle/Example.thy#L2450) | [`TWO_PRIME_SUPPORT_PRIMITIVE` · L1713 · 18](sequence/HOLLight/Example.ml#L1713) |
| `two_prime_power_product_primitive` | [L1563 · 8](sequence/Lean/Example.lean#L1563) | [L1900 · 15](sequence/Rocq/Example.v#L1900) | [L2477 · 20](sequence/Isabelle/Example.thy#L2477) | [`TWO_PRIME_POWER_PRODUCT_PRIMITIVE` · L1735 · 6](sequence/HOLLight/Example.ml#L1735) |
| `primitive_quotient_certificate` | [L1575 · 5](sequence/Lean/Example.lean#L1575) | [L1919 · 7](sequence/Rocq/Example.v#L1919) | [L2501 · 7](sequence/Isabelle/Example.thy#L2501) | [`PRIMITIVE_QUOTIENT_CERTIFICATE` · L1745 · 4](sequence/HOLLight/Example.ml#L1745) |
| `prefix_lcm_multiple` | [L1601 · 7](sequence/Lean/Example.lean#L1601) | [L1945 · 5](sequence/Rocq/Example.v#L1945) | [L2529 · 1](sequence/Isabelle/Example.thy#L2529) | [`PREFIX_LCM_MULTIPLE` · L1765 · 4](sequence/HOLLight/Example.ml#L1765) |
| `lcm_factor_step` | [L1623 · 2](sequence/Lean/Example.lean#L1623) | [L1997 · 1](sequence/Rocq/Example.v#L1997) | [L2579 · 1](sequence/Isabelle/Example.thy#L2579) | [`LCM_FACTOR_STEP` · L1783 · 1](sequence/HOLLight/Example.ml#L1783) |
| `strong_divisibility_factor_step` | [L1628 · 18](sequence/Lean/Example.lean#L1628) | [L2000 · 16](sequence/Rocq/Example.v#L2000) | [L2582 · 24](sequence/Isabelle/Example.thy#L2582) | [`STRONG_DIVISIBILITY_FACTOR_STEP` · L1787 · 12](sequence/HOLLight/Example.ml#L1787) |
| `strong_divisibility_prefix_product` | [L1651 · 4](sequence/Lean/Example.lean#L1651) | [L2021 · 4](sequence/Rocq/Example.v#L2021) | [L2611 · 1](sequence/Isabelle/Example.thy#L2611) | [`STRONG_DIVISIBILITY_PREFIX_PRODUCT` · L1805 · 2](sequence/HOLLight/Example.ml#L1805) |
| `strong_divisibility_factorization` | [L1659 · 3](sequence/Lean/Example.lean#L1659) | [L2029 · 4](sequence/Rocq/Example.v#L2029) | [L2616 · 1](sequence/Isabelle/Example.thy#L2616) | [`STRONG_DIVISIBILITY_FACTORIZATION` · L1812 · 3](sequence/HOLLight/Example.ml#L1812) |
| `fib_lcm_factorization` | [L1665 · 2](sequence/Lean/Example.lean#L1665) | [L2037 · 1](sequence/Rocq/Example.v#L2037) | [L2621 · 4](sequence/Isabelle/Example.thy#L2621) | [`FIB_LCM_FACTORIZATION` · L1820 · 2](sequence/HOLLight/Example.ml#L1820) |
| `fib_cofactor_lcm_spec` | [L1669 · 22](sequence/Lean/Example.lean#L1669) | [L2040 · 21](sequence/Rocq/Example.v#L2040) | [L2628 · 36](sequence/Isabelle/Example.thy#L2628) | [`FIB_COFACTOR_LCM_SPEC` · L1825 · 20](sequence/HOLLight/Example.ml#L1825) |
| `fib_lcm_factor_certificate` | [L1694 · 5](sequence/Lean/Example.lean#L1694) | [L2065 · 7](sequence/Rocq/Example.v#L2065) | [L2668 · 8](sequence/Isabelle/Example.thy#L2668) | [`FIB_LCM_FACTOR_CERTIFICATE` · L1849 · 8](sequence/HOLLight/Example.ml#L1849) |
| `lucas_hit_from_rank` | [L2008 · 9](sequence/Lean/Example.lean#L2008) | [L2089 · 7](sequence/Rocq/Example.v#L2089) | [L2695 · 6](sequence/Isabelle/Example.thy#L2695) | [`LUCAS_HIT_FROM_RANK` · L2273 · 6](sequence/HOLLight/Example.ml#L2273) |
| `lucas_primitive_rank` | [L2020 · 35](sequence/Lean/Example.lean#L2020) | [L2100 · 39](sequence/Rocq/Example.v#L2100) | [L2705 · 49](sequence/Isabelle/Example.thy#L2705) | [`LUCAS_PRIMITIVE_RANK` · L2283 · 33](sequence/HOLLight/Example.ml#L2283) |
| `lucas_positive_primitive_rank` | [L2057 · 17](sequence/Lean/Example.lean#L2057) | [L2142 · 14](sequence/Rocq/Example.v#L2142) | [L2758 · 24](sequence/Isabelle/Example.thy#L2758) | [`LUCAS_POSITIVE_PRIMITIVE_RANK` · L2319 · 10](sequence/HOLLight/Example.ml#L2319) |
| `lucas_primitive_part_divides` | [L2076 · 4](sequence/Lean/Example.lean#L2076) | [L2159 · 4](sequence/Rocq/Example.v#L2159) | [L2786 · 9](sequence/Isabelle/Example.thy#L2786) | [`LUCAS_PRIMITIVE_PART_DIVIDES` · L2333 · 4](sequence/HOLLight/Example.ml#L2333) |
| `lucas_primitive_prime_powers` | [L2082 · 11](sequence/Lean/Example.lean#L2082) | [L2165 · 8](sequence/Rocq/Example.v#L2165) | [L2798 · 18](sequence/Isabelle/Example.thy#L2798) | [`LUCAS_PRIMITIVE_PRIME_POWERS` · L2340 · 6](sequence/HOLLight/Example.ml#L2340) |
| `totient_prime_step` | [L1917 · 4](sequence/Lean/Example.lean#L1917) | [L2230 · 30](sequence/Rocq/Example.v#L2230) | [L2884 · 29](sequence/Isabelle/Example.thy#L2884) | [`TOTIENT_PRIME_STEP` · L2188 · 10](sequence/HOLLight/Example.ml#L2188) |
| `totient_cubic_bound` | [L1877 · 39](sequence/Lean/Example.lean#L1877) | [L2273 · 43](sequence/Rocq/Example.v#L2273) | [L2924 · 61](sequence/Isabelle/Example.thy#L2924) | [`TOTIENT_CUBIC_BOUND` · L1900 · 13](sequence/HOLLight/Example.ml#L1900) |
| `totient_growth_cutoff` | [L1923 · 15](sequence/Lean/Example.lean#L1923) | [L2319 · 14](sequence/Rocq/Example.v#L2319) | [L2987 · 21](sequence/Isabelle/Example.thy#L2987) | [`TOTIENT_GROWTH_CUTOFF` · L2201 · 12](sequence/HOLLight/Example.ml#L2201) |
| `totient_exponential_threshold` | [L1940 · 17](sequence/Lean/Example.lean#L1940) | [L2351 · 5](sequence/Rocq/Example.v#L2351) | [L3031 · 7](sequence/Isabelle/Example.thy#L3031) | [`TOTIENT_EXPONENTIAL_THRESHOLD` · L2216 · 8](sequence/HOLLight/Example.ml#L2216) |
| `divisor_product_moebius` | [L1737 · 9](sequence/Lean/Example.lean#L1737) | [L2528 · 9](sequence/Rocq/Example.v#L2528) | [L3233 · 9](sequence/Isabelle/Example.thy#L3233) | [`DIVISOR_PRODUCT_MOEBIUS` · L1986 · 10](sequence/HOLLight/Example.ml#L1986) |
| `strong_divisibility_factor_moebius` | [L1750 · 5](sequence/Lean/Example.lean#L1750) | [L2541 · 5](sequence/Rocq/Example.v#L2541) | [L3246 · 5](sequence/Isabelle/Example.thy#L3246) | [`STRONG_DIVISIBILITY_FACTOR_MOEBIUS` · L2007 · 6](sequence/HOLLight/Example.ml#L2007) |
| `fib_lcm_factor_moebius` | [L1759 · 2](sequence/Lean/Example.lean#L1759) | [L2550 · 1](sequence/Rocq/Example.v#L2550) | [L3255 · 4](sequence/Isabelle/Example.thy#L3255) | [`FIB_LCM_FACTOR_MOEBIUS` · L2019 · 2](sequence/HOLLight/Example.ml#L2019) |
| `totient_divisor_sum` | [L1764 · 2](sequence/Lean/Example.lean#L1764) | [L2617 · 8](sequence/Rocq/Example.v#L2617) | [L3335 · 6](sequence/Isabelle/Example.thy#L3335) | [`TOTIENT_DIVISOR_SUM` · L2025 · 1](sequence/HOLLight/Example.ml#L2025) |
| `divisor_sum_moebius` | [L1767 · 4](sequence/Lean/Example.lean#L1767) | [L2653 · 10](sequence/Rocq/Example.v#L2653) | [L3358 · 10](sequence/Isabelle/Example.thy#L3358) | [`DIVISOR_SUM_MOEBIUS` · L2029 · 6](sequence/HOLLight/Example.ml#L2029) |
| `totient_moebius_sum` | [L1774 · 2](sequence/Lean/Example.lean#L1774) | [L2666 · 3](sequence/Rocq/Example.v#L2666) | [L3372 · 1](sequence/Isabelle/Example.thy#L3372) | [`TOTIENT_MOEBIUS_SUM` · L2039 · 2](sequence/HOLLight/Example.ml#L2039) |
| `geometric_product_floor` | [L2122 · 25](sequence/Lean/Example.lean#L2122) | [L2676 · 15](sequence/Rocq/Example.v#L2676) | [L3377 · 23](sequence/Isabelle/Example.thy#L3377) | [`GEOMETRIC_PRODUCT_FLOOR` · L2379 · 9](sequence/HOLLight/Example.ml#L2379) |
| `signed_correction_product_floor` | [L2150 · 15](sequence/Lean/Example.lean#L2150) | [L2707 · 6](sequence/Rocq/Example.v#L2707) | [L3405 · 13](sequence/Isabelle/Example.thy#L3405) | [`SIGNED_CORRECTION_PRODUCT_FLOOR` · L2403 · 4](sequence/HOLLight/Example.ml#L2403) |
| `binet_denominator_step` | [L2172 · 4](sequence/Lean/Example.lean#L2172) | [L2722 · 4](sequence/Rocq/Example.v#L2722) | [L3428 · 1](sequence/Isabelle/Example.thy#L3428) | [`BINET_DENOMINATOR_STEP` · L2416 · 1](sequence/HOLLight/Example.ml#L2416) |
| `binet_denominator_growth` | [L2178 · 8](sequence/Lean/Example.lean#L2178) | [L2729 · 5](sequence/Rocq/Example.v#L2729) | [L3431 · 9](sequence/Isabelle/Example.thy#L3431) | [`BINET_DENOMINATOR_GROWTH` · L2420 · 5](sequence/HOLLight/Example.ml#L2420) |
| `binet_correction_product_floor` | [L2187 · 16](sequence/Lean/Example.lean#L2187) | [L2736 · 12](sequence/Rocq/Example.v#L2736) | [L3442 · 15](sequence/Isabelle/Example.thy#L3442) | [`BINET_CORRECTION_PRODUCT_FLOOR` · L2440 · 5](sequence/HOLLight/Example.ml#L2440) |
| `binet_root_bracket` | [L2220 · 8](sequence/Lean/Example.lean#L2220) | [L2766 · 8](sequence/Rocq/Example.v#L2766) | [L3476 · 7](sequence/Isabelle/Example.thy#L3476) | [`BINET_ROOT_BRACKET` · L2460 · 4](sequence/HOLLight/Example.ml#L2460) |
| `fib_lcm_factor_binet` | [L1788 · 18](sequence/Lean/Example.lean#L1788) | [L2885 · 26](sequence/Rocq/Example.v#L2885) | [L3582 · 18](sequence/Isabelle/Example.thy#L3582) | [`FIB_LCM_FACTOR_BINET` · L2093 · 8](sequence/HOLLight/Example.ml#L2093) |
| `fib_lcm_factor_growth` | [L1842 · 20](sequence/Lean/Example.lean#L1842) | [L3031 · 17](sequence/Rocq/Example.v#L3031) | [L3711 · 21](sequence/Isabelle/Example.thy#L3711) | [`FIB_LCM_FACTOR_GROWTH` · L2156 · 19](sequence/HOLLight/Example.ml#L2156) |
| `fib_lcm_factor_gt_double` | [L1973 · 2](sequence/Lean/Example.lean#L1973) | [L3051 · 14](sequence/Rocq/Example.v#L3051) | [L3735 · 8](sequence/Isabelle/Example.thy#L3735) | [`FIB_LCM_FACTOR_GT_DOUBLE` · L2237 · 3](sequence/HOLLight/Example.ml#L2237) |
| `fibonacci_carmichael` | [L1978 · 6](sequence/Lean/Example.lean#L1978) | [L3068 · 7](sequence/Rocq/Example.v#L3068) | [L3746 · 7](sequence/Isabelle/Example.thy#L3746) | [`FIBONACCI_CARMICHAEL` · L2243 · 5](sequence/HOLLight/Example.ml#L2243) |
| `fibonacci_primitive_iff` | [L1987 · 4](sequence/Lean/Example.lean#L1987) | [L3077 · 4](sequence/Rocq/Example.v#L3077) | [L3756 · 1](sequence/Isabelle/Example.thy#L3756) | [`FIBONACCI_PRIMITIVE_IFF` · L2251 · 3](sequence/HOLLight/Example.ml#L2251) |
| `primitive_sieve_exceptions` | [L1994 · 4](sequence/Lean/Example.lean#L1994) | [L3084 · 5](sequence/Rocq/Example.v#L3084) | [L3761 · 1](sequence/Isabelle/Example.thy#L3761) | [`PRIMITIVE_SIEVE_EXCEPTIONS` · L2258 · 4](sequence/HOLLight/Example.ml#L2258) |
| `lucas_primitive_iff` | [L2096 · 9](sequence/Lean/Example.lean#L2096) | [L3092 · 9](sequence/Rocq/Example.v#L3092) | [L3766 · 1](sequence/Isabelle/Example.thy#L3766) | [`LUCAS_PRIMITIVE_IFF` · L2351 · 3](sequence/HOLLight/Example.ml#L2351) |
| `lucas_positive_primitive_iff` | [L2107 · 12](sequence/Lean/Example.lean#L2107) | [L3104 · 13](sequence/Rocq/Example.v#L3104) | [L3770 · 7](sequence/Isabelle/Example.thy#L3770) | [`LUCAS_POSITIVE_PRIMITIVE_IFF` · L2357 · 4](sequence/HOLLight/Example.ml#L2357) |
| `fib_prime_power_rank_iff` | [L2239 · 15](sequence/Lean/Example.lean#L2239) | [L3123 · 12](sequence/Rocq/Example.v#L3123) | [L3784 · 24](sequence/Isabelle/Example.thy#L3784) | [`FIB_PRIME_POWER_RANK_IFF` · L2476 · 16](sequence/HOLLight/Example.ml#L2476) |
| `fib_dvd_list_lcm` | [L2292 · 15](sequence/Lean/Example.lean#L2292) | [L3171 · 11](sequence/Rocq/Example.v#L3171) | [L3851 · 18](sequence/Isabelle/Example.thy#L3851) | [`FIB_DVD_LIST_LCM` · L2511 · 19](sequence/HOLLight/Example.ml#L2511) |
| `fib_list_lcm_dvd_iff` | [L2309 · 4](sequence/Lean/Example.lean#L2309) | [L3185 · 5](sequence/Rocq/Example.v#L3185) | [L3872 · 6](sequence/Isabelle/Example.thy#L3872) | [`FIB_LIST_LCM_DVD_IFF` · L2534 · 1](sequence/HOLLight/Example.ml#L2534) |
| `fib_list_lcm_redundant` | [L2315 · 5](sequence/Lean/Example.lean#L2315) | [L3194 · 5](sequence/Rocq/Example.v#L3194) | [L3881 · 1](sequence/Isabelle/Example.thy#L3881) | [`FIB_LIST_LCM_REDUNDANT` · L2539 · 2](sequence/HOLLight/Example.ml#L2539) |
| `fib_prefix_lcm_strict` | [L2331 · 22](sequence/Lean/Example.lean#L2331) | [L3210 · 12](sequence/Rocq/Example.v#L3210) | [L3892 · 9](sequence/Isabelle/Example.thy#L3892) | [`FIB_PREFIX_LCM_STRICT` · L2569 · 12](sequence/HOLLight/Example.ml#L2569) |
| `fib_list_lcm_antichain_unique` | [L2359 · 25](sequence/Lean/Example.lean#L2359) | [L3227 · 18](sequence/Rocq/Example.v#L3227) | [L3906 · 22](sequence/Isabelle/Example.thy#L3906) | [`FIB_LIST_LCM_ANTICHAIN_UNIQUE` · L2600 · 4](sequence/HOLLight/Example.ml#L2600) |
| `sampled_rank_hits` | [L2391 · 3](sequence/Lean/Example.lean#L2391) | [L3254 · 7](sequence/Rocq/Example.v#L3254) | [L3935 · 5](sequence/Isabelle/Example.thy#L3935) | [`SAMPLED_RANK_HITS` · L2612 · 4](sequence/HOLLight/Example.ml#L2612) |
| `sampled_rank_lcm` | [L2396 · 17](sequence/Lean/Example.lean#L2396) | [L3264 · 15](sequence/Rocq/Example.v#L3264) | [L3944 · 20](sequence/Isabelle/Example.thy#L3944) | [`SAMPLED_RANK_LCM` · L2629 · 10](sequence/HOLLight/Example.ml#L2629) |
| `sampled_primitive_ranks` | [L2415 · 13](sequence/Lean/Example.lean#L2415) | [L3282 · 20](sequence/Rocq/Example.v#L3282) | [L3968 · 19](sequence/Isabelle/Example.thy#L3968) | [`SAMPLED_PRIMITIVE_RANKS` · L2642 · 15](sequence/HOLLight/Example.ml#L2642) |
| `sampled_primitive_iff` | [L2431 · 17](sequence/Lean/Example.lean#L2431) | [L3320 · 11](sequence/Rocq/Example.v#L3320) | [L3992 · 21](sequence/Isabelle/Example.thy#L3992) | [`SAMPLED_PRIMITIVE_IFF` · L2671 · 15](sequence/HOLLight/Example.ml#L2671) |
| `sampled_shared_divisor` | [L2456 · 2](sequence/Lean/Example.lean#L2456) | [L3338 · 1](sequence/Rocq/Example.v#L3338) | [L4021 · 1](sequence/Isabelle/Example.thy#L4021) | [`SAMPLED_SHARED_DIVISOR` · L2694 · 1](sequence/HOLLight/Example.ml#L2694) |
| `sampled_rank_cofactor` | [L2460 · 19](sequence/Lean/Example.lean#L2460) | [L3342 · 14](sequence/Rocq/Example.v#L3342) | [L4025 · 27](sequence/Isabelle/Example.thy#L4025) | [`SAMPLED_RANK_COFACTOR` · L2698 · 18](sequence/HOLLight/Example.ml#L2698) |
| `sampled_sieve_divisors` | [L2482 · 18](sequence/Lean/Example.lean#L2482) | [L3360 · 19](sequence/Rocq/Example.v#L3360) | [L4056 · 44](sequence/Isabelle/Example.thy#L4056) | [`SAMPLED_SIEVE_DIVISORS` · L2726 · 21](sequence/HOLLight/Example.ml#L2726) |
| `sampled_sieve_prime_powers` | [L2504 · 12](sequence/Lean/Example.lean#L2504) | [L3383 · 18](sequence/Rocq/Example.v#L3383) | [L4104 · 28](sequence/Isabelle/Example.thy#L4104) | [`SAMPLED_SIEVE_PRIME_POWERS` · L2752 · 5](sequence/HOLLight/Example.ml#L2752) |
| `sampled_sieve_unit_iff` | [L2532 · 3](sequence/Lean/Example.lean#L2532) | [L3425 · 4](sequence/Rocq/Example.v#L3425) | [L4153 · 1](sequence/Isabelle/Example.thy#L4153) | [`SAMPLED_SIEVE_UNIT_IFF` · L2772 · 1](sequence/HOLLight/Example.ml#L2772) |
| `sampled_sieve_stride_multiple` | [L2539 · 6](sequence/Lean/Example.lean#L2539) | [L3433 · 8](sequence/Rocq/Example.v#L3433) | [L4159 · 9](sequence/Isabelle/Example.thy#L4159) | [`SAMPLED_SIEVE_STRIDE_MULTIPLE` · L2778 · 7](sequence/HOLLight/Example.ml#L2778) |
| `sampled_sieve_cofactors` | [L2547 · 18](sequence/Lean/Example.lean#L2547) | [L3444 · 12](sequence/Rocq/Example.v#L3444) | [L4172 · 10](sequence/Isabelle/Example.thy#L4172) | [`SAMPLED_SIEVE_COFACTORS` · L2788 · 21](sequence/HOLLight/Example.ml#L2788) |
| `sampled_sieve_same_support` | [L2569 · 6](sequence/Lean/Example.lean#L2569) | [L3460 · 8](sequence/Rocq/Example.v#L3460) | [L4187 · 5](sequence/Isabelle/Example.thy#L4187) | [`SAMPLED_SIEVE_SAME_SUPPORT` · L2814 · 4](sequence/HOLLight/Example.ml#L2814) |
| `sampled_sieve_gcd` | [L2580 · 13](sequence/Lean/Example.lean#L2580) | [L3473 · 19](sequence/Rocq/Example.v#L3473) | [L4198 · 9](sequence/Isabelle/Example.thy#L4198) | [`SAMPLED_SIEVE_GCD` · L2823 · 9](sequence/HOLLight/Example.ml#L2823) |
| `fib_rank_basis_witnesses` | [L2602 · 17](sequence/Lean/Example.lean#L2602) | [L3500 · 13](sequence/Rocq/Example.v#L3500) | [L4216 · 5](sequence/Isabelle/Example.thy#L4216) | [`FIB_RANK_BASIS_WITNESSES` · L2840 · 12](sequence/HOLLight/Example.ml#L2840) |
| `fib_rank_basis_coprime` | [L2621 · 12](sequence/Lean/Example.lean#L2621) | [L3534 · 19](sequence/Rocq/Example.v#L3534) | [L4225 · 9](sequence/Isabelle/Example.thy#L4225) | [`FIB_RANK_BASIS_COPRIME` · L2855 · 7](sequence/HOLLight/Example.ml#L2855) |
| `sampled_sieve_rank_cut` | [L2635 · 20](sequence/Lean/Example.lean#L2635) | [L3556 · 16](sequence/Rocq/Example.v#L3556) | [L4237 · 32](sequence/Isabelle/Example.thy#L4237) | [`SAMPLED_SIEVE_RANK_CUT` · L2865 · 24](sequence/HOLLight/Example.ml#L2865) |
| `sampled_sieve_coprime_test` | [L2658 · 6](sequence/Lean/Example.lean#L2658) | [L3576 · 5](sequence/Rocq/Example.v#L3576) | [L4274 · 5](sequence/Isabelle/Example.thy#L4274) | [`SAMPLED_SIEVE_COPRIME_TEST` · L2894 · 5](sequence/HOLLight/Example.ml#L2894) |
| `sampled_sieve_dvd_test` | [L2671 · 11](sequence/Lean/Example.lean#L2671) | [L3588 · 13](sequence/Rocq/Example.v#L3588) | [L4286 · 14](sequence/Isabelle/Example.thy#L4286) | [`SAMPLED_SIEVE_DVD_TEST` · L2915 · 19](sequence/HOLLight/Example.ml#L2915) |
| `sampled_sieve_eq_test` | [L2686 · 3](sequence/Lean/Example.lean#L2686) | [L3605 · 5](sequence/Rocq/Example.v#L3605) | [L4305 · 2](sequence/Isabelle/Example.thy#L4305) | [`SAMPLED_SIEVE_EQ_TEST` · L2938 · 4](sequence/HOLLight/Example.ml#L2938) |
| `lcm_prime_cofactor_eq` | [L2693 · 32](sequence/Lean/Example.lean#L2693) | [L3614 · 20](sequence/Rocq/Example.v#L3614) | [L4312 · 33](sequence/Isabelle/Example.thy#L4312) | [`LCM_PRIME_COFACTOR_EQ` · L2946 · 24](sequence/HOLLight/Example.ml#L2946) |
| `sampled_sieve_regular_dvd` | [L2729 · 9](sequence/Lean/Example.lean#L2729) | [L3637 · 20](sequence/Rocq/Example.v#L3637) | [L4350 · 9](sequence/Isabelle/Example.thy#L4350) | [`SAMPLED_SIEVE_REGULAR_DVD` · L2974 · 8](sequence/HOLLight/Example.ml#L2974) |
| `sampled_sieve_regular_eq` | [L2746 · 9](sequence/Lean/Example.lean#L2746) | [L3664 · 14](sequence/Rocq/Example.v#L3664) | [L4365 · 7](sequence/Isabelle/Example.thy#L4365) | [`SAMPLED_SIEVE_REGULAR_EQ` · L2987 · 10](sequence/HOLLight/Example.ml#L2987) |
| `lcm_complement_product` | [L2763 · 12](sequence/Lean/Example.lean#L2763) | [L3685 · 12](sequence/Rocq/Example.v#L3685) | [L4378 · 10](sequence/Isabelle/Example.thy#L4378) | [`LCM_COMPLEMENT_PRODUCT` · L3003 · 11](sequence/HOLLight/Example.ml#L3003) |
| `lcm_complement_full` | [L2777 · 9](sequence/Lean/Example.lean#L2777) | [L3700 · 4](sequence/Rocq/Example.v#L3700) | [L4393 · 9](sequence/Isabelle/Example.thy#L4393) | [`LCM_COMPLEMENT_FULL` · L3017 · 6](sequence/HOLLight/Example.ml#L3017) |
| `sampled_cut_covered_iff` | [L2791 · 23](sequence/Lean/Example.lean#L2791) | [L3717 · 33](sequence/Rocq/Example.v#L3717) | [L4411 · 28](sequence/Isabelle/Example.thy#L4411) | [`SAMPLED_CUT_COVERED_IFF` · L3030 · 18](sequence/HOLLight/Example.ml#L3030) |
| `sampled_sieve_complete_dvd` | [L2817 · 8](sequence/Lean/Example.lean#L2817) | [L3753 · 9](sequence/Rocq/Example.v#L3753) | [L4443 · 9](sequence/Isabelle/Example.thy#L4443) | [`SAMPLED_SIEVE_COMPLETE_DVD` · L3052 · 8](sequence/HOLLight/Example.ml#L3052) |
| `sampled_sieve_complete_eq` | [L2830 · 4](sequence/Lean/Example.lean#L2830) | [L3767 · 5](sequence/Rocq/Example.v#L3767) | [L4458 · 2](sequence/Isabelle/Example.thy#L4458) | [`SAMPLED_SIEVE_COMPLETE_EQ` · L3065 · 4](sequence/HOLLight/Example.ml#L3065) |
| `exceptional_cut_unique` | [L2841 · 6](sequence/Lean/Example.lean#L2841) | [L3778 · 8](sequence/Rocq/Example.v#L3778) | [L4467 · 16](sequence/Isabelle/Example.thy#L4467) | [`EXCEPTIONAL_CUT_UNIQUE` · L3075 · 6](sequence/HOLLight/Example.ml#L3075) |
| `sampled_cut_coprime` | [L2850 · 3](sequence/Lean/Example.lean#L2850) | [L3790 · 5](sequence/Rocq/Example.v#L3790) | [L4489 · 5](sequence/Isabelle/Example.thy#L4489) | [`SAMPLED_CUT_COPRIME` · L3085 · 6](sequence/HOLLight/Example.ml#L3085) |
| `sampled_sieve_signature_eq` | [L2857 · 13](sequence/Lean/Example.lean#L2857) | [L3798 · 11](sequence/Rocq/Example.v#L3798) | [L4498 · 18](sequence/Isabelle/Example.thy#L4498) | [`SAMPLED_SIEVE_SIGNATURE_EQ` · L3095 · 10](sequence/HOLLight/Example.ml#L3095) |
| `sampled_signature_count` | [L2882 · 5](sequence/Lean/Example.lean#L2882) | [L3821 · 4](sequence/Rocq/Example.v#L3821) | [L4526 · 1](sequence/Isabelle/Example.thy#L4526) | [`SAMPLED_SIGNATURE_COUNT` · L3116 · 2](sequence/HOLLight/Example.ml#L3116) |
| `sampled_sieve_one_cut_eq` | [L2891 · 21](sequence/Lean/Example.lean#L2891) | [L3829 · 16](sequence/Rocq/Example.v#L3829) | [L4531 · 15](sequence/Isabelle/Example.thy#L4531) | [`SAMPLED_SIEVE_ONE_CUT_EQ` · L3133 · 15](sequence/HOLLight/Example.ml#L3133) |
| `stride_rank_unrank` | [L2932 · 8](sequence/Lean/Example.lean#L2932) | [L3859 · 8](sequence/Rocq/Example.v#L3859) | [L4560 · 9](sequence/Isabelle/Example.thy#L4560) | [`STRIDE_RANK_UNRANK` · L3165 · 8](sequence/HOLLight/Example.ml#L3165) |
| `stride_unrank_rank` | [L2942 · 17](sequence/Lean/Example.lean#L2942) | [L3870 · 10](sequence/Rocq/Example.v#L3870) | [L4573 · 16](sequence/Isabelle/Example.thy#L4573) | [`STRIDE_UNRANK_RANK` · L3177 · 12](sequence/HOLLight/Example.ml#L3177) |
| `cut_class_flexible` | [L2963 · 3](sequence/Lean/Example.lean#L2963) | [L3892 · 8](sequence/Rocq/Example.v#L3892) | [L4593 · 1](sequence/Isabelle/Example.thy#L4593) | [`CUT_CLASS_FLEXIBLE` · L3193 · 1](sequence/HOLLight/Example.ml#L3193) |
| `stride_box_count` | [L2977 · 6](sequence/Lean/Example.lean#L2977) | [L3910 · 6](sequence/Rocq/Example.v#L3910) | [L4603 · 6](sequence/Isabelle/Example.thy#L4603) | [`STRIDE_BOX_COUNT` · L3207 · 3](sequence/HOLLight/Example.ml#L3207) |
| `stride_moment_join` | [L3000 · 6](sequence/Lean/Example.lean#L3000) | [L3930 · 5](sequence/Rocq/Example.v#L3930) | [L4621 · 5](sequence/Isabelle/Example.thy#L4621) | [`STRIDE_MOMENT_JOIN` · L3226 · 4](sequence/HOLLight/Example.ml#L3226) |
| `stride_class_moments` | [L3009 · 20](sequence/Lean/Example.lean#L3009) | [L3938 · 6](sequence/Rocq/Example.v#L3938) | [L4628 · 25](sequence/Isabelle/Example.thy#L4628) | [`STRIDE_CLASS_MOMENTS` · L3233 · 9](sequence/HOLLight/Example.ml#L3233) |
| `stride_pair_collisions` | [L3033 · 3](sequence/Lean/Example.lean#L3033) | [L3949 · 5](sequence/Rocq/Example.v#L3949) | [L4658 · 1](sequence/Isabelle/Example.thy#L4658) | [`STRIDE_PAIR_COLLISIONS` · L3247 · 2](sequence/HOLLight/Example.ml#L3247) |
| `stride_weights_box_sizes` | [L3045 · 7](sequence/Lean/Example.lean#L3045) | [L3964 · 10](sequence/Rocq/Example.v#L3964) | [L4666 · 6](sequence/Isabelle/Example.thy#L4666) | [`STRIDE_WEIGHTS_BOX_SIZES` · L3258 · 7](sequence/HOLLight/Example.ml#L3258) |
| `stride_distinct_pairs` | [L3054 · 7](sequence/Lean/Example.lean#L3054) | [L3977 · 5](sequence/Rocq/Example.v#L3977) | [L4675 · 7](sequence/Isabelle/Example.thy#L4675) | [`STRIDE_DISTINCT_PAIRS` · L3268 · 4](sequence/HOLLight/Example.ml#L3268) |
| `inverse_marker_prime` | [L3071 · 16](sequence/Lean/Example.lean#L3071) | [L3989 · 13](sequence/Rocq/Example.v#L3989) | [L4690 · 11](sequence/Isabelle/Example.thy#L4690) | [`INVERSE_MARKER_PRIME` · L3281 · 7](sequence/HOLLight/Example.ml#L3281) |
| `sampled_sieve_inverse_position` | [L3089 · 18](sequence/Lean/Example.lean#L3089) | [L4005 · 20](sequence/Rocq/Example.v#L4005) | [L4705 · 29](sequence/Isabelle/Example.thy#L4705) | [`SAMPLED_SIEVE_INVERSE_POSITION` · L3292 · 8](sequence/HOLLight/Example.ml#L3292) |
| `inverse_stride_factorization` | [L3110 · 5](sequence/Lean/Example.lean#L3110) | [L4029 · 5](sequence/Rocq/Example.v#L4029) | [L4738 · 6](sequence/Isabelle/Example.thy#L4738) | [`INVERSE_STRIDE_FACTORIZATION` · L3304 · 6](sequence/HOLLight/Example.ml#L3304) |
| `complementary_stride_dvd` | [L3117 · 6](sequence/Lean/Example.lean#L3117) | [L4037 · 1](sequence/Rocq/Example.v#L4037) | [L4748 · 11](sequence/Isabelle/Example.thy#L4748) | [`COMPLEMENTARY_STRIDE_DVD` · L3313 · 4](sequence/HOLLight/Example.ml#L3313) |
| `sampled_sieve_inverse_stride` | [L3125 · 3](sequence/Lean/Example.lean#L3125) | [L4040 · 4](sequence/Rocq/Example.v#L4040) | [L4763 · 5](sequence/Isabelle/Example.thy#L4763) | [`SAMPLED_SIEVE_INVERSE_STRIDE` · L3320 · 4](sequence/HOLLight/Example.ml#L3320) |
| `sampled_sieve_stride_monotone` | [L3131 · 6](sequence/Lean/Example.lean#L3131) | [L4048 · 6](sequence/Rocq/Example.v#L4048) | [L4772 · 2](sequence/Isabelle/Example.thy#L4772) | [`SAMPLED_SIEVE_STRIDE_MONOTONE` · L3328 · 5](sequence/HOLLight/Example.ml#L3328) |
| `sampled_sieve_inverse_image` | [L3140 · 14](sequence/Lean/Example.lean#L3140) | [L4058 · 13](sequence/Rocq/Example.v#L4058) | [L4779 · 14](sequence/Isabelle/Example.thy#L4779) | [`SAMPLED_SIEVE_INVERSE_IMAGE` · L3337 · 8](sequence/HOLLight/Example.ml#L3337) |
| `inverse_batch_dvd` | [L3167 · 4](sequence/Lean/Example.lean#L3167) | [L4083 · 9](sequence/Rocq/Example.v#L4083) | [L4807 · 1](sequence/Isabelle/Example.thy#L4807) | [`INVERSE_BATCH_DVD` · L3359 · 2](sequence/HOLLight/Example.ml#L3359) |
| `inverse_batch_target` | [L3173 · 4](sequence/Lean/Example.lean#L3173) | [L4095 · 5](sequence/Rocq/Example.v#L4095) | [L4811 · 5](sequence/Isabelle/Example.thy#L4811) | [`INVERSE_BATCH_TARGET` · L3364 · 3](sequence/HOLLight/Example.ml#L3364) |
| `sampled_sieve_mixed_test` | [L3179 · 3](sequence/Lean/Example.lean#L3179) | [L4102 · 13](sequence/Rocq/Example.v#L4102) | [L4820 · 1](sequence/Isabelle/Example.thy#L4820) | [`SAMPLED_SIEVE_MIXED_TEST` · L3370 · 4](sequence/HOLLight/Example.ml#L3370) |
| `inverse_batch_feasible` | [L3187 · 7](sequence/Lean/Example.lean#L3187) | [L4121 · 8](sequence/Rocq/Example.v#L4121) | [L4828 · 5](sequence/Isabelle/Example.thy#L4828) | [`INVERSE_BATCH_FEASIBLE` · L3379 · 8](sequence/HOLLight/Example.ml#L3379) |
| `mixed_stride_exclusions` | [L3203 · 7](sequence/Lean/Example.lean#L3203) | [L4147 · 15](sequence/Rocq/Example.v#L4147) | [L4844 · 1](sequence/Isabelle/Example.thy#L4844) | [`MIXED_STRIDE_EXCLUSIONS` · L3398 · 1](sequence/HOLLight/Example.ml#L3398) |
| `stride_tally_split` | [L3217 · 8](sequence/Lean/Example.lean#L3217) | [L4178 · 6](sequence/Rocq/Example.v#L4178) | [L4855 · 2](sequence/Isabelle/Example.thy#L4855) | [`STRIDE_TALLY_SPLIT` · L3410 · 6](sequence/HOLLight/Example.ml#L3410) |
| `stride_exclusion_count` | [L3227 · 7](sequence/Lean/Example.lean#L3227) | [L4187 · 4](sequence/Rocq/Example.v#L4187) | [L4860 · 5](sequence/Isabelle/Example.thy#L4860) | [`STRIDE_EXCLUSION_COUNT` · L3419 · 2](sequence/HOLLight/Example.ml#L3419) |
| `stride_divisor_quotient` | [L3237 · 7](sequence/Lean/Example.lean#L3237) | [L4194 · 5](sequence/Rocq/Example.v#L4194) | [L4869 · 11](sequence/Isabelle/Example.thy#L4869) | [`STRIDE_DIVISOR_QUOTIENT` · L3424 · 9](sequence/HOLLight/Example.ml#L3424) |

## determinants

Integer recurrence determinants and Cassini identities.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `det_step` | [L20 · 4](determinants/Lean/Example.lean#L20) | [L13 · 1](determinants/Rocq/Example.v#L13) | [L13 · 1](determinants/Isabelle/Example.thy#L13) | [`DET_STEP` · L95 · 2](determinants/HOLLight/Example.ml#L95) |
| `det_shift` | [L26 · 6](determinants/Lean/Example.lean#L26) | [L15 · 4](determinants/Rocq/Example.v#L15) | [L15 · 1](determinants/Isabelle/Example.thy#L15) | [`DET_SHIFT` · L101 · 5](determinants/HOLLight/Example.ml#L101) |
| `det_initial` | [L34 · 2](determinants/Lean/Example.lean#L34) | [L20 · 1](determinants/Rocq/Example.v#L20) | [L17 · 1](determinants/Isabelle/Example.thy#L17) | [`DET_INITIAL` · L110 · 3](determinants/HOLLight/Example.ml#L110) |
| `det_zero_persists` | [L38 · 2](determinants/Lean/Example.lean#L38) | [L22 · 1](determinants/Rocq/Example.v#L22) | [L19 · 1](determinants/Isabelle/Example.thy#L19) | [`DET_ZERO_PERSISTS` · L117 · 1](determinants/HOLLight/Example.ml#L117) |
| `cassini_general` | [L42 · 3](determinants/Lean/Example.lean#L42) | [L26 · 6](determinants/Rocq/Example.v#L26) | [L23 · 6](determinants/Isabelle/Example.thy#L23) | [`DET_CASSINI_GENERAL` · L121 · 4](determinants/HOLLight/Example.ml#L121) |
| `quadratic_invariant` | [L47 · 4](determinants/Lean/Example.lean#L47) | [L34 · 5](determinants/Rocq/Example.v#L34) | [L33 · 7](determinants/Isabelle/Example.thy#L33) | [`DET_QUADRATIC_INVARIANT` · L128 · 4](determinants/HOLLight/Example.ml#L128) |
| `seq_follows` | [L54 · 3](determinants/Lean/Example.lean#L54) | [L47 · 1](determinants/Rocq/Example.v#L47) | [L52 · 1](determinants/Isabelle/Example.thy#L52) | [`DET_SEQ_FOLLOWS` · L136 · 1](determinants/HOLLight/Example.ml#L136) |
| `fib_cassini` | [L58 · 2](determinants/Lean/Example.lean#L58) | [L50 · 3](determinants/Rocq/Example.v#L50) | [L53 · 1](determinants/Isabelle/Example.thy#L53) | [`DET_FIB_CASSINI` · L140 · 2](determinants/HOLLight/Example.ml#L140) |
| `lucas_cassini` | [L62 · 4](determinants/Lean/Example.lean#L62) | [L54 · 3](determinants/Rocq/Example.v#L54) | [L55 · 1](determinants/Isabelle/Example.thy#L55) | [`DET_LUCAS_CASSINI` · L147 · 2](determinants/HOLLight/Example.ml#L147) |
| `fib_lucas_det` | [L68 · 2](determinants/Lean/Example.lean#L68) | [L58 · 3](determinants/Rocq/Example.v#L58) | [L57 · 4](determinants/Isabelle/Example.thy#L57) | [`DET_FIB_LUCAS_DET` · L152 · 2](determinants/HOLLight/Example.ml#L152) |
| `docagne` | [L71 · 5](determinants/Lean/Example.lean#L71) | [L62 · 9](determinants/Rocq/Example.v#L62) | [L62 · 5](determinants/Isabelle/Example.thy#L62) | [`DET_DOCAGNE` · L215 · 4](determinants/HOLLight/Example.ml#L215) |
| `det_gap` | [L79 · 9](determinants/Lean/Example.lean#L79) | [L74 · 13](determinants/Rocq/Example.v#L74) | [L68 · 17](determinants/Isabelle/Example.thy#L68) | [`DET_DET_GAP` · L208 · 3](determinants/HOLLight/Example.ml#L208) |
| `vajda` | [L90 · 9](determinants/Lean/Example.lean#L90) | [L89 · 9](determinants/Rocq/Example.v#L89) | [L88 · 5](determinants/Isabelle/Example.thy#L88) | [`DET_VAJDA` · L223 · 3](determinants/HOLLight/Example.ml#L223) |
| `catalan` | [L101 · 4](determinants/Lean/Example.lean#L101) | [L100 · 3](determinants/Rocq/Example.v#L100) | [L94 · 1](determinants/Isabelle/Example.thy#L94) | [`DET_CATALAN` · L231 · 3](determinants/HOLLight/Example.ml#L231) |
| `neighbor_coordinates` | [L112 · 5](determinants/Lean/Example.lean#L112) | [L110 · 4](determinants/Rocq/Example.v#L110) | [L101 · 5](determinants/Isabelle/Example.thy#L101) | [`DET_NEIGHBOR_COORDINATES` · L245 · 1](determinants/HOLLight/Example.ml#L245) |
| `neighbor_inverse` | [L119 · 5](determinants/Lean/Example.lean#L119) | [L116 · 4](determinants/Rocq/Example.v#L116) | [L109 · 5](determinants/Isabelle/Example.thy#L109) | [`DET_NEIGHBOR_INVERSE` · L250 · 1](determinants/HOLLight/Example.ml#L250) |
| `interval_parameterization` | [L126 · 7](determinants/Lean/Example.lean#L126) | [L122 · 7](determinants/Rocq/Example.v#L122) | [L117 · 9](determinants/Isabelle/Example.thy#L117) | [`DET_INTERVAL_PARAMETERIZATION` · L255 · 5](determinants/HOLLight/Example.ml#L255) |
| `mediant_children` | [L135 · 3](determinants/Lean/Example.lean#L135) | [L131 · 1](determinants/Rocq/Example.v#L131) | [L129 · 1](determinants/Isabelle/Example.thy#L129) | [`DET_MEDIANT_CHILDREN` · L264 · 1](determinants/HOLLight/Example.ml#L264) |
| `mediant_compare` | [L140 · 1](determinants/Lean/Example.lean#L140) | [L134 · 1](determinants/Rocq/Example.v#L134) | [L132 · 1](determinants/Isabelle/Example.thy#L132) | [`DET_MEDIANT_COMPARE` · L268 · 1](determinants/HOLLight/Example.ml#L268) |
| `neighbor_minimum` | [L143 · 13](determinants/Lean/Example.lean#L143) | [L137 · 10](determinants/Rocq/Example.v#L137) | [L135 · 16](determinants/Isabelle/Example.thy#L135) | [`DET_NEIGHBOR_MINIMUM` · L272 · 7](determinants/HOLLight/Example.ml#L272) |
| `unsigned_minimum` | [L165 · 7](determinants/Lean/Example.lean#L165) | [L159 · 8](determinants/Rocq/Example.v#L159) | [L164 · 14](determinants/Isabelle/Example.thy#L164) | [`DET_UNSIGNED_MINIMUM` · L292 · 10](determinants/HOLLight/Example.ml#L292) |
| `fib_fraction_unit` | [L181 · 3](determinants/Lean/Example.lean#L181) | [L176 · 4](determinants/Rocq/Example.v#L176) | [L187 · 1](determinants/Isabelle/Example.thy#L187) | [`DET_FIB_FRACTION_UNIT` · L357 · 3](determinants/HOLLight/Example.ml#L357) |
| `fib_mediant_inside` | [L194 · 10](determinants/Lean/Example.lean#L194) | [L186 · 9](determinants/Rocq/Example.v#L186) | [L193 · 9](determinants/Isabelle/Example.thy#L193) | [`DET_FIB_MEDIANT_INSIDE` · L371 · 5](determinants/HOLLight/Example.ml#L371) |
| `fib_fraction_minimum` | [L205 · 3](determinants/Lean/Example.lean#L205) | [L196 · 4](determinants/Rocq/Example.v#L196) | [L203 · 7](determinants/Isabelle/Example.thy#L203) | [`DET_FIB_FRACTION_MINIMUM` · L379 · 5](determinants/HOLLight/Example.ml#L379) |
| `fib_fraction_threshold` | [L210 · 6](determinants/Lean/Example.lean#L210) | [L202 · 6](determinants/Rocq/Example.v#L202) | [L213 · 9](determinants/Isabelle/Example.thy#L213) | [`DET_FIB_FRACTION_THRESHOLD` · L387 · 3](determinants/HOLLight/Example.ml#L387) |
| `denominator_spectrum` | [L220 · 8](determinants/Lean/Example.lean#L220) | [L211 · 9](determinants/Rocq/Example.v#L211) | [L225 · 14](determinants/Isabelle/Example.thy#L225) | [`DET_DENOMINATOR_SPECTRUM` · L306 · 5](determinants/HOLLight/Example.ml#L306) |
| `coordinate_divisors` | [L231 · 13](determinants/Lean/Example.lean#L231) | [L222 · 7](determinants/Rocq/Example.v#L222) | [L242 · 10](determinants/Isabelle/Example.thy#L242) | [`DET_COORDINATE_DIVISORS` · L315 · 1](determinants/HOLLight/Example.ml#L315) |
| `second_denominator` | [L246 · 20](determinants/Lean/Example.lean#L246) | [L231 · 16](determinants/Rocq/Example.v#L231) | [L255 · 29](determinants/Isabelle/Example.thy#L255) | [`DET_SECOND_DENOMINATOR` · L320 · 15](determinants/HOLLight/Example.ml#L320) |
| `weights_positive` | [L290 · 5](determinants/Lean/Example.lean#L290) | [L273 · 4](determinants/Rocq/Example.v#L273) | [L302 · 1](determinants/Isabelle/Example.thy#L302) | [`DET_WEIGHTS_POSITIVE` · L417 · 2](determinants/HOLLight/Example.ml#L417) |
| `search_weights` | [L296 · 10](determinants/Lean/Example.lean#L296) | [L278 · 13](determinants/Rocq/Example.v#L278) | [L304 · 9](determinants/Isabelle/Example.thy#L304) | [`DET_SEARCH_WEIGHTS` · L422 · 9](determinants/HOLLight/Example.ml#L422) |
| `weights_injective` | [L308 · 6](determinants/Lean/Example.lean#L308) | [L293 · 5](determinants/Rocq/Example.v#L293) | [L316 · 7](determinants/Isabelle/Example.thy#L316) | [`DET_WEIGHTS_INJECTIVE` · L434 · 4](determinants/HOLLight/Example.ml#L434) |
| `search_reconstruct` | [L315 · 21](determinants/Lean/Example.lean#L315) | [L299 · 17](determinants/Rocq/Example.v#L299) | [L325 · 32](determinants/Isabelle/Example.thy#L325) | [`DET_SEARCH_RECONSTRUCT` · L446 · 15](determinants/HOLLight/Example.ml#L446) |
| `weights_primitive` | [L338 · 9](determinants/Lean/Example.lean#L338) | [L318 · 8](determinants/Rocq/Example.v#L318) | [L360 · 13](determinants/Isabelle/Example.thy#L360) | [`DET_WEIGHTS_PRIMITIVE` · L465 · 6](determinants/HOLLight/Example.ml#L465) |
| `walk_coordinates` | [L348 · 5](determinants/Lean/Example.lean#L348) | [L327 · 5](determinants/Rocq/Example.v#L327) | [L374 · 1](determinants/Isabelle/Example.thy#L374) | [`DET_WALK_COORDINATES` · L474 · 2](determinants/HOLLight/Example.ml#L474) |
| `fraction_search` | [L361 · 14](determinants/Lean/Example.lean#L361) | [L337 · 11](determinants/Rocq/Example.v#L337) | [L379 · 13](determinants/Isabelle/Example.thy#L379) | [`DET_FRACTION_SEARCH` · L484 · 15](determinants/HOLLight/Example.ml#L484) |
| `walk_injective` | [L378 · 7](determinants/Lean/Example.lean#L378) | [L350 · 8](determinants/Rocq/Example.v#L350) | [L395 · 7](determinants/Isabelle/Example.thy#L395) | [`DET_WALK_INJECTIVE` · L509 · 3](determinants/HOLLight/Example.ml#L509) |
| `walk_range` | [L387 · 12](determinants/Lean/Example.lean#L387) | [L360 · 11](determinants/Rocq/Example.v#L360) | [L405 · 14](determinants/Isabelle/Example.thy#L405) | [`DET_WALK_RANGE` · L515 · 5](determinants/HOLLight/Example.ml#L515) |
| `zigzag_weights` | [L406 · 10](determinants/Lean/Example.lean#L406) | [L376 · 7](determinants/Rocq/Example.v#L376) | [L425 · 1](determinants/Isabelle/Example.thy#L425) | [`DET_ZIGZAG_WEIGHTS` · L528 · 2](determinants/HOLLight/Example.ml#L528) |
| `zigzag_fractions` | [L419 · 5](determinants/Lean/Example.lean#L419) | [L386 · 6](determinants/Rocq/Example.v#L386) | [L429 · 1](determinants/Isabelle/Example.thy#L429) | [`DET_ZIGZAG_FRACTIONS` · L534 · 1](determinants/HOLLight/Example.ml#L534) |
| `zigzag_length` | [L426 · 4](determinants/Lean/Example.lean#L426) | [L395 · 1](determinants/Rocq/Example.v#L395) | [L433 · 1](determinants/Isabelle/Example.thy#L433) | [`DET_ZIGZAG_LENGTH` · L538 · 1](determinants/HOLLight/Example.ml#L538) |
| `weights_envelope` | [L431 · 17](determinants/Lean/Example.lean#L431) | [L398 · 7](determinants/Rocq/Example.v#L398) | [L434 · 7](determinants/Isabelle/Example.thy#L434) | [`DET_WEIGHTS_ENVELOPE` · L542 · 7](determinants/HOLLight/Example.ml#L542) |
| `walk_denominator_bound` | [L453 · 12](determinants/Lean/Example.lean#L453) | [L409 · 12](determinants/Rocq/Example.v#L409) | [L445 · 18](determinants/Isabelle/Example.thy#L445) | [`DET_WALK_DENOMINATOR_BOUND` · L564 · 5](determinants/HOLLight/Example.ml#L564) |
| `walk_denominator_maximum` | [L467 · 10](determinants/Lean/Example.lean#L467) | [L423 · 11](determinants/Rocq/Example.v#L423) | [L466 · 12](determinants/Isabelle/Example.thy#L466) | [`DET_WALK_DENOMINATOR_MAXIMUM` · L572 · 4](determinants/HOLLight/Example.ml#L572) |
| `pell_bracket_errors` | [L482 · 4](determinants/Lean/Example.lean#L482) | [L438 · 1](determinants/Rocq/Example.v#L438) | [L483 · 4](determinants/Isabelle/Example.thy#L483) | [`PELL_BRACKET_ERRORS` · L7 · 2](determinants/HOLLight/Example.ml#L7) |
| `pell_bracket_norm` | [L488 · 2](determinants/Lean/Example.lean#L488) | [L442 · 2](determinants/Rocq/Example.v#L442) | [L491 · 4](determinants/Isabelle/Example.thy#L491) | [`PELL_BRACKET_NORM` · L13 · 1](determinants/HOLLight/Example.ml#L13) |
| `pell_bracket_parameterization` | [L492 · 8](determinants/Lean/Example.lean#L492) | [L447 · 8](determinants/Rocq/Example.v#L447) | [L499 · 2](determinants/Isabelle/Example.thy#L499) | [`PELL_BRACKET_PARAMETERIZATION` · L37 · 6](determinants/HOLLight/Example.ml#L37) |
| `pell_bracket_minimum` | [L503 · 4](determinants/Lean/Example.lean#L503) | [L459 · 4](determinants/Rocq/Example.v#L459) | [L506 · 5](determinants/Isabelle/Example.thy#L506) | [`PELL_BRACKET_MINIMUM` · L48 · 7](determinants/HOLLight/Example.ml#L48) |
| `pell_bracket_spectrum` | [L510 · 2](determinants/Lean/Example.lean#L510) | [L467 · 1](determinants/Rocq/Example.v#L467) | [L516 · 1](determinants/Isabelle/Example.thy#L516) | [`PELL_BRACKET_SPECTRUM` · L60 · 5](determinants/HOLLight/Example.ml#L60) |
| `pell_bracket_refine` | [L515 · 9](determinants/Lean/Example.lean#L515) | [L471 · 6](determinants/Rocq/Example.v#L471) | [L521 · 12](determinants/Isabelle/Example.thy#L521) | [`PELL_BRACKET_REFINE` · L69 · 4](determinants/HOLLight/Example.ml#L69) |
| `general_gap` | [L534 · 8](determinants/Lean/Example.lean#L534) | [L485 · 11](determinants/Rocq/Example.v#L485) | [L542 · 17](determinants/Isabelle/Example.thy#L542) | [`DET_GENERAL_GAP` · L162 · 6](determinants/HOLLight/Example.ml#L162) |
| `shifted_minor` | [L544 · 7](determinants/Lean/Example.lean#L544) | [L499 · 6](determinants/Rocq/Example.v#L499) | [L563 · 6](determinants/Isabelle/Example.thy#L563) | [`DET_SHIFTED_MINOR` · L172 · 7](determinants/HOLLight/Example.ml#L172) |
| `recurrence_vajda` | [L554 · 7](determinants/Lean/Example.lean#L554) | [L509 · 9](determinants/Rocq/Example.v#L509) | [L574 · 7](determinants/Isabelle/Example.thy#L574) | [`DET_RECURRENCE_VAJDA` · L184 · 7](determinants/HOLLight/Example.ml#L184) |
| `recurrence_catalan` | [L564 · 3](determinants/Lean/Example.lean#L564) | [L522 · 4](determinants/Rocq/Example.v#L522) | [L586 · 1](determinants/Isabelle/Example.thy#L586) | [`DET_RECURRENCE_CATALAN` · L196 · 3](determinants/HOLLight/Example.ml#L196) |

## golden

Exact arithmetic in the golden-ratio basis.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `mul_one` | [L16 · 1](golden/Lean/Example.lean#L16) | [L16 · 1](golden/Rocq/Example.v#L16) | [L13 · 1](golden/Isabelle/Example.thy#L13) | [`GOLD_MUL_ONE` · L7 · 2](golden/HOLLight/Example.ml#L7) |
| `mul_comm` | [L17 · 2](golden/Lean/Example.lean#L17) | [L18 · 1](golden/Rocq/Example.v#L18) | [L14 · 1](golden/Isabelle/Example.thy#L14) | [`GOLD_MUL_COMM` · L150 · 1](golden/HOLLight/Example.ml#L150) |
| `mul_assoc` | [L19 · 2](golden/Lean/Example.lean#L19) | [L20 · 1](golden/Rocq/Example.v#L20) | [L15 · 1](golden/Isabelle/Example.thy#L15) | [`GOLD_MUL_ASSOC` · L12 · 2](golden/HOLLight/Example.ml#L12) |
| `conj_involution` | [L21 · 1](golden/Lean/Example.lean#L21) | [L22 · 1](golden/Rocq/Example.v#L22) | [L16 · 1](golden/Isabelle/Example.thy#L16) | [`GOLD_CONJ_INVOLUTION` · L153 · 1](golden/HOLLight/Example.ml#L153) |
| `conj_product` | [L22 · 2](golden/Lean/Example.lean#L22) | [L24 · 1](golden/Rocq/Example.v#L24) | [L17 · 1](golden/Isabelle/Example.thy#L17) | [`GOLD_CONJ_PRODUCT` · L156 · 1](golden/HOLLight/Example.ml#L156) |
| `norm_conjugate` | [L24 · 2](golden/Lean/Example.lean#L24) | [L26 · 1](golden/Rocq/Example.v#L26) | [L19 · 1](golden/Isabelle/Example.thy#L19) | [`GOLD_NORM_CONJUGATE` · L159 · 1](golden/HOLLight/Example.ml#L159) |
| `norm_product` | [L26 · 4](golden/Lean/Example.lean#L26) | [L28 · 1](golden/Rocq/Example.v#L28) | [L21 · 1](golden/Isabelle/Example.thy#L21) | [`GOLD_NORM_PRODUCT` · L162 · 1](golden/HOLLight/Example.ml#L162) |
| `discriminant` | [L30 · 3](golden/Lean/Example.lean#L30) | [L30 · 1](golden/Rocq/Example.v#L30) | [L23 · 1](golden/Isabelle/Example.thy#L23) | [`GOLD_DISCRIMINANT` · L165 · 1](golden/HOLLight/Example.ml#L165) |
| `trace_square` | [L33 · 3](golden/Lean/Example.lean#L33) | [L32 · 1](golden/Rocq/Example.v#L32) | [L25 · 1](golden/Isabelle/Example.thy#L25) | [`GOLD_TRACE_SQUARE` · L168 · 1](golden/HOLLight/Example.ml#L168) |
| `trace_cube` | [L36 · 3](golden/Lean/Example.lean#L36) | [L34 · 1](golden/Rocq/Example.v#L34) | [L27 · 1](golden/Isabelle/Example.thy#L27) | [`GOLD_TRACE_CUBE` · L171 · 1](golden/HOLLight/Example.ml#L171) |
| `power_add` | [L41 · 4](golden/Lean/Example.lean#L41) | [L37 · 5](golden/Rocq/Example.v#L37) | [L30 · 1](golden/Isabelle/Example.thy#L30) | [`GOLD_POWER_ADD` · L21 · 2](golden/HOLLight/Example.ml#L21) |
| `power_double` | [L45 · 2](golden/Lean/Example.lean#L45) | [L43 · 1](golden/Rocq/Example.v#L43) | [L32 · 1](golden/Isabelle/Example.thy#L32) | [`GOLD_POWER_DOUBLE` · L174 · 1](golden/HOLLight/Example.ml#L174) |
| `power_odd` | [L47 · 2](golden/Lean/Example.lean#L47) | [L45 · 1](golden/Rocq/Example.v#L45) | [L34 · 1](golden/Isabelle/Example.thy#L34) | [`GOLD_POWER_ODD` · L178 · 1](golden/HOLLight/Example.ml#L178) |
| `norm_power` | [L50 · 4](golden/Lean/Example.lean#L50) | [L47 · 4](golden/Rocq/Example.v#L47) | [L36 · 5](golden/Isabelle/Example.thy#L36) | [`GOLD_NORM_POWER` · L182 · 2](golden/HOLLight/Example.ml#L182) |
| `phi_power` | [L54 · 6](golden/Lean/Example.lean#L54) | [L55 · 5](golden/Rocq/Example.v#L55) | [L44 · 7](golden/Isabelle/Example.thy#L44) | [`GOLD_PHI_POWER` · L55 · 6](golden/HOLLight/Example.ml#L55) |
| `digit_value_bound` | [L67 · 4](golden/Lean/Example.lean#L67) | [L71 · 4](golden/Rocq/Example.v#L71) | [L57 · 1](golden/Isabelle/Example.thy#L57) | [`GOLD_DIGIT_VALUE_BOUND` · L36 · 2](golden/HOLLight/Example.ml#L36) |
| `decode_bits` | [L72 · 6](golden/Lean/Example.lean#L72) | [L92 · 3](golden/Rocq/Example.v#L92) | [L64 · 12](golden/Isabelle/Example.thy#L64) | [`GOLD_DECODE_BITS` · L99 · 6](golden/HOLLight/Example.ml#L99) |
| `binary_width` | [L79 · 13](golden/Lean/Example.lean#L79) | [L97 · 13](golden/Rocq/Example.v#L97) | [L78 · 18](golden/Isabelle/Example.thy#L78) | [`GOLD_BINARY_WIDTH` · L108 · 12](golden/HOLLight/Example.ml#L108) |
| `binary_power_correct` | [L102 · 4](golden/Lean/Example.lean#L102) | [L123 · 4](golden/Rocq/Example.v#L123) | [L105 · 1](golden/Isabelle/Example.thy#L105) | [`GOLD_BINARY_POWER_CORRECT` · L41 · 3](golden/HOLLight/Example.ml#L41) |
| `fast_power_correct` | [L110 · 2](golden/Lean/Example.lean#L110) | [L130 · 1](golden/Rocq/Example.v#L130) | [L109 · 1](golden/Isabelle/Example.thy#L109) | [`GOLD_FAST_POWER_CORRECT` · L124 · 1](golden/HOLLight/Example.ml#L124) |
| `fast_fib_pair_correct` | [L117 · 2](golden/Lean/Example.lean#L117) | [L135 · 4](golden/Rocq/Example.v#L135) | [L114 · 1](golden/Isabelle/Example.thy#L114) | [`GOLD_FAST_FIB_PAIR_CORRECT` · L129 · 1](golden/HOLLight/Example.ml#L129) |
| `fib_hundred` | [L121 · 3](golden/Lean/Example.lean#L121) | [L141 · 1](golden/Rocq/Example.v#L141) | [L117 · 5](golden/Isabelle/Example.thy#L117) | [`GOLD_FIB_HUNDRED` · L74 · 15](golden/HOLLight/Example.ml#L74) |
| `phi_coefficient` | [L126 · 4](golden/Lean/Example.lean#L126) | [L144 · 1](golden/Rocq/Example.v#L144) | [L124 · 1](golden/Isabelle/Example.thy#L124) | [`GOLD_PHI_COEFFICIENT` · L187 · 1](golden/HOLLight/Example.ml#L187) |
| `phi_norm_sign` | [L131 · 2](golden/Lean/Example.lean#L131) | [L146 · 1](golden/Rocq/Example.v#L146) | [L126 · 1](golden/Isabelle/Example.thy#L126) | [`GOLD_PHI_NORM_SIGN` · L192 · 1](golden/HOLLight/Example.ml#L192) |
| `phi_trace_identity` | [L134 · 4](golden/Lean/Example.lean#L134) | [L148 · 3](golden/Rocq/Example.v#L148) | [L128 · 1](golden/Isabelle/Example.thy#L128) | [`GOLD_PHI_TRACE_IDENTITY` · L196 · 2](golden/HOLLight/Example.ml#L196) |
| `phi_coordinates` | [L145 · 4](golden/Lean/Example.lean#L145) | [L157 · 3](golden/Rocq/Example.v#L157) | [L133 · 5](golden/Isabelle/Example.thy#L133) | [`GOLD_PHI_COORDINATES` · L204 · 1](golden/HOLLight/Example.ml#L204) |
| `phi_height_strict` | [L153 · 5](golden/Lean/Example.lean#L153) | [L166 · 1](golden/Rocq/Example.v#L166) | [L141 · 5](golden/Isabelle/Example.thy#L141) | [`GOLD_PHI_HEIGHT_STRICT` · L208 · 3](golden/HOLLight/Example.ml#L208) |
| `golden_descent` | [L159 · 9](golden/Lean/Example.lean#L159) | [L169 · 7](golden/Rocq/Example.v#L169) | [L148 · 10](golden/Isabelle/Example.thy#L148) | [`GOLD_UNIT_DESCENT` · L214 · 9](golden/HOLLight/Example.ml#L214) |
| `golden_units` | [L191 · 10](golden/Lean/Example.lean#L191) | [L191 · 9](golden/Rocq/Example.v#L191) | [L186 · 11](golden/Isabelle/Example.thy#L186) | [`GOLD_UNIT_CLASSIFICATION` · L250 · 9](golden/HOLLight/Example.ml#L250) |
| `trace_lift` | [L207 · 15](golden/Lean/Example.lean#L207) | [L210 · 14](golden/Rocq/Example.v#L210) | [L199 · 18](golden/Isabelle/Example.thy#L199) | [`GOLD_TRACE_LIFT` · L263 · 15](golden/HOLLight/Example.ml#L263) |
| `square_witness_classification` | [L225 · 9](golden/Lean/Example.lean#L225) | [L227 · 8](golden/Rocq/Example.v#L227) | [L222 · 12](golden/Isabelle/Example.thy#L222) | [`GOLD_SQUARE_WITNESS_CLASSIFICATION` · L282 · 7](golden/HOLLight/Example.ml#L282) |
| `fibonacci_square_test` | [L237 · 9](golden/Lean/Example.lean#L237) | [L240 · 7](golden/Rocq/Example.v#L240) | [L238 · 10](golden/Isabelle/Example.thy#L238) | [`GOLD_FIBONACCI_SQUARE_TEST` · L293 · 6](golden/HOLLight/Example.ml#L293) |
| `square_tests_overlap` | [L248 · 19](golden/Lean/Example.lean#L248) | [L250 · 14](golden/Rocq/Example.v#L250) | [L252 · 31](golden/Isabelle/Example.thy#L252) | [`GOLD_SQUARE_TESTS_OVERLAP` · L302 · 14](golden/HOLLight/Example.ml#L302) |
| `square_check_spec` | [L271 · 2](golden/Lean/Example.lean#L271) | [L268 · 7](golden/Rocq/Example.v#L268) | [L360 · 20](golden/Isabelle/Example.thy#L360) | [`GOLD_SQUARE_CHECK_SPEC` · L338 · 9](golden/HOLLight/Example.ml#L338) |
| `fibonacci_check_spec` | [L277 · 13](golden/Lean/Example.lean#L277) | [L277 · 9](golden/Rocq/Example.v#L277) | [L383 · 4](golden/Isabelle/Example.thy#L383) | [`GOLD_FIBONACCI_CHECK_SPEC` · L358 · 3](golden/HOLLight/Example.ml#L358) |
| `square_check_example` | [L291 · 2](golden/Lean/Example.lean#L291) | [L287 · 1](golden/Rocq/Example.v#L287) | [L388 · 1](golden/Isabelle/Example.thy#L388) | [`GOLD_SQUARE_CHECK_EXAMPLE` · L374 · 2](golden/HOLLight/Example.ml#L374) |
| `trace_lucas` | [L299 · 8](golden/Lean/Example.lean#L299) | [L292 · 8](golden/Rocq/Example.v#L292) | [L391 · 4](golden/Isabelle/Example.thy#L391) | [`GOLD_TRACE_LUCAS` · L383 · 7](golden/HOLLight/Example.ml#L383) |
| `lucas_fib_classification` | [L308 · 2](golden/Lean/Example.lean#L308) | [L301 · 4](golden/Rocq/Example.v#L301) | [L396 · 1](golden/Isabelle/Example.thy#L396) | [`GOLD_LUCAS_FIB_CLASSIFICATION` · L393 · 1](golden/HOLLight/Example.ml#L393) |
| `lucas_companion_test` | [L316 · 4](golden/Lean/Example.lean#L316) | [L309 · 6](golden/Rocq/Example.v#L309) | [L403 · 2](golden/Isabelle/Example.thy#L403) | [`GOLD_LUCAS_COMPANION_TEST` · L412 · 1](golden/HOLLight/Example.ml#L412) |
| `lucas_companion_unique` | [L323 · 11](golden/Lean/Example.lean#L323) | [L325 · 7](golden/Rocq/Example.v#L325) | [L412 · 7](golden/Isabelle/Example.thy#L412) | [`GOLD_LUCAS_COMPANION_UNIQUE` · L428 · 3](golden/HOLLight/Example.ml#L428) |
| `lucas_index_unique` | [L335 · 7](golden/Lean/Example.lean#L335) | [L334 · 8](golden/Rocq/Example.v#L334) | [L421 · 7](golden/Isabelle/Example.thy#L421) | [`GOLD_LUCAS_INDEX_UNIQUE` · L452 · 7](golden/HOLLight/Example.ml#L452) |
| `lucas_check_spec` | [L346 · 13](golden/Lean/Example.lean#L346) | [L346 · 10](golden/Rocq/Example.v#L346) | [L433 · 13](golden/Isabelle/Example.thy#L433) | [`GOLD_LUCAS_CHECK_SPEC` · L438 · 6](golden/HOLLight/Example.ml#L438) |
| `lucas_check_example` | [L360 · 1](golden/Lean/Example.lean#L360) | [L358 · 1](golden/Rocq/Example.v#L358) | [L447 · 1](golden/Isabelle/Example.thy#L447) | [`GOLD_LUCAS_CHECK_EXAMPLE` · L447 · 2](golden/HOLLight/Example.ml#L447) |

## periods

Modular Fibonacci periods, ranks and finite return bounds.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `orbit_add` | [L9 · 4](periods/Lean/Example.lean#L9) | [L7 · 1](periods/Rocq/Example.v#L7) | [L5 · 1](periods/Isabelle/Example.thy#L5) | [`PERIOD_ORBIT_ADD` · L770 · 1](periods/HOLLight/Example.ml#L770) |
| `return_shift` | [L15 · 2](periods/Lean/Example.lean#L15) | [L9 · 1](periods/Rocq/Example.v#L9) | [L7 · 1](periods/Isabelle/Example.thy#L7) | [`PERIOD_RETURN_SHIFT` · L774 · 1](periods/HOLLight/Example.ml#L774) |
| `return_multiple` | [L19 · 4](periods/Lean/Example.lean#L19) | [L11 · 1](periods/Rocq/Example.v#L11) | [L9 · 1](periods/Isabelle/Example.thy#L9) | [`PERIOD_RETURN_MULTIPLE` · L778 · 2](periods/HOLLight/Example.ml#L778) |
| `reduce_index` | [L25 · 3](periods/Lean/Example.lean#L25) | [L13 · 4](periods/Rocq/Example.v#L13) | [L11 · 6](periods/Isabelle/Example.thy#L11) | [`PERIOD_REDUCE_INDEX` · L783 · 2](periods/HOLLight/Example.ml#L783) |
| `residue_orbit` | [L35 · 7](periods/Lean/Example.lean#L35) | [L25 · 5](periods/Rocq/Example.v#L25) | [L25 · 9](periods/Isabelle/Example.thy#L25) | [`PERIOD_ITER_REDUCTION` · L145 · 3](periods/HOLLight/Example.ml#L145) |
| `fib_pair` | [L44 · 4](periods/Lean/Example.lean#L44) | [L34 · 6](periods/Rocq/Example.v#L34) | [L38 · 4](periods/Isabelle/Example.thy#L38) | [`PERIOD_FIB_PAIR` · L1252 · 2](periods/HOLLight/Example.ml#L1252) |
| `fib_period` | [L49 · 4](periods/Lean/Example.lean#L49) | [L41 · 3](periods/Rocq/Example.v#L41) | [L45 · 4](periods/Isabelle/Example.thy#L45) | [`PERIOD_FIB_PERIOD` · L1257 · 3](periods/HOLLight/Example.ml#L1257) |
| `fib_mod_two` | [L56 · 2](periods/Lean/Example.lean#L56) | [L46 · 1](periods/Rocq/Example.v#L46) | [L53 · 1](periods/Isabelle/Example.thy#L53) | [`PERIOD_FIB_MOD_TWO` · L1263 · 1](periods/HOLLight/Example.ml#L1263) |
| `fib_mod_five` | [L58 · 2](periods/Lean/Example.lean#L58) | [L48 · 1](periods/Rocq/Example.v#L48) | [L54 · 1](periods/Isabelle/Example.thy#L54) | [`PERIOD_FIB_MOD_FIVE` · L1267 · 1](periods/HOLLight/Example.ml#L1267) |
| `fib_last_digit` | [L60 · 2](periods/Lean/Example.lean#L60) | [L50 · 1](periods/Rocq/Example.v#L50) | [L55 · 1](periods/Isabelle/Example.thy#L55) | [`PERIOD_FIB_LAST_DIGIT` · L1271 · 1](periods/HOLLight/Example.ml#L1271) |
| `fib_even_iff` | [L62 · 5](periods/Lean/Example.lean#L62) | [L52 · 4](periods/Rocq/Example.v#L52) | [L56 · 8](periods/Isabelle/Example.thy#L56) | [`PERIOD_FIB_EVEN_IFF` · L1303 · 5](periods/HOLLight/Example.ml#L1303) |
| `fib_five_iff` | [L67 · 6](periods/Lean/Example.lean#L67) | [L57 · 9](periods/Rocq/Example.v#L57) | [L65 · 9](periods/Isabelle/Example.thy#L65) | [`PERIOD_FIB_FIVE_IFF` · L1311 · 7](periods/HOLLight/Example.ml#L1311) |
| `bounded_pair_return` | [L94 · 11](periods/Lean/Example.lean#L94) | [L131 · 13](periods/Rocq/Example.v#L131) | [L95 · 28](periods/Isabelle/Example.thy#L95) | [`PERIOD_BOUNDED_PAIR_RETURN` · L1219 · 14](periods/HOLLight/Example.ml#L1219) |
| `positive_return` | [L107 · 4](periods/Lean/Example.lean#L107) | [L147 · 6](periods/Rocq/Example.v#L147) | [L128 · 7](periods/Isabelle/Example.thy#L128) | [`PERIOD_POSITIVE_RETURN` · L1280 · 2](periods/HOLLight/Example.ml#L1280) |
| `bounded_index_reduction` | [L113 · 3](periods/Lean/Example.lean#L113) | [L156 · 4](periods/Rocq/Example.v#L156) | [L138 · 1](periods/Isabelle/Example.thy#L138) | [`PERIOD_BOUNDED_INDEX_REDUCTION` · L1275 · 2](periods/HOLLight/Example.ml#L1275) |
| `bounded_first_hit` | [L118 · 5](periods/Lean/Example.lean#L118) | [L183 · 6](periods/Rocq/Example.v#L183) | [L143 · 8](periods/Isabelle/Example.thy#L143) | [`PERIOD_BOUNDED_FIRST_HIT` · L1285 · 4](periods/HOLLight/Example.ml#L1285) |
| `return_iff_multiple` | [L125 · 9](periods/Lean/Example.lean#L125) | [L193 · 8](periods/Rocq/Example.v#L193) | [L155 · 10](periods/Isabelle/Example.thy#L155) | [`PERIOD_RETURN_IFF_MULTIPLE` · L788 · 4](periods/HOLLight/Example.ml#L788) |
| `bounded_exact_period` | [L138 · 6](periods/Lean/Example.lean#L138) | [L206 · 6](periods/Rocq/Example.v#L206) | [L170 · 11](periods/Isabelle/Example.thy#L170) | [`PERIOD_BOUNDED_EXACT` · L1236 · 10](periods/HOLLight/Example.ml#L1236) |
| `return_project` | [L163 · 3](periods/Lean/Example.lean#L163) | [L255 · 4](periods/Rocq/Example.v#L255) | [L193 · 6](periods/Isabelle/Example.thy#L193) | [`PERIOD_RETURN_PROJECT` · L796 · 1](periods/HOLLight/Example.ml#L796) |
| `return_lcm` | [L168 · 6](periods/Lean/Example.lean#L168) | [L261 · 7](periods/Rocq/Example.v#L261) | [L202 · 5](periods/Isabelle/Example.thy#L202) | [`PERIOD_RETURN_LCM` · L800 · 1](periods/HOLLight/Example.ml#L800) |
| `exact_period_unique` | [L176 · 3](periods/Lean/Example.lean#L176) | [L270 · 5](periods/Rocq/Example.v#L270) | [L208 · 1](periods/Isabelle/Example.thy#L208) | [`PERIOD_EXACT_UNIQUE` · L804 · 1](periods/HOLLight/Example.ml#L804) |
| `exact_period_mono` | [L181 · 2](periods/Lean/Example.lean#L181) | [L278 · 3](periods/Rocq/Example.v#L278) | [L210 · 1](periods/Isabelle/Example.thy#L210) | [`PERIOD_EXACT_MONO` · L808 · 1](periods/HOLLight/Example.ml#L808) |
| `exact_period_lcm` | [L185 · 3](periods/Lean/Example.lean#L185) | [L284 · 7](periods/Rocq/Example.v#L284) | [L212 · 5](periods/Isabelle/Example.thy#L212) | [`PERIOD_EXACT_LCM` · L812 · 1](periods/HOLLight/Example.ml#L812) |
| `exact_period_certificate` | [L191 · 12](periods/Lean/Example.lean#L191) | [L299 · 10](periods/Rocq/Example.v#L299) | [L221 · 23](periods/Isabelle/Example.thy#L221) | [`PERIOD_EXACT_CERTIFICATE` · L816 · 5](periods/HOLLight/Example.ml#L816) |
| `pisano_two` | [L205 · 1](periods/Lean/Example.lean#L205) | [L313 · 1](periods/Rocq/Example.v#L313) | [L247 · 1](periods/Isabelle/Example.thy#L247) | [`PERIOD_PISANO_TWO` · L1008 · 1](periods/HOLLight/Example.ml#L1008) |
| `pisano_three` | [L206 · 1](periods/Lean/Example.lean#L206) | [L315 · 1](periods/Rocq/Example.v#L315) | [L248 · 1](periods/Isabelle/Example.thy#L248) | [`PERIOD_PISANO_THREE` · L1011 · 1](periods/HOLLight/Example.ml#L1011) |
| `pisano_four` | [L207 · 1](periods/Lean/Example.lean#L207) | [L317 · 1](periods/Rocq/Example.v#L317) | [L249 · 1](periods/Isabelle/Example.thy#L249) | [`PERIOD_PISANO_FOUR` · L1072 · 1](periods/HOLLight/Example.ml#L1072) |
| `pisano_five` | [L208 · 1](periods/Lean/Example.lean#L208) | [L319 · 1](periods/Rocq/Example.v#L319) | [L250 · 1](periods/Isabelle/Example.thy#L250) | [`PERIOD_PISANO_FIVE` · L1014 · 1](periods/HOLLight/Example.ml#L1014) |
| `pisano_six` | [L209 · 1](periods/Lean/Example.lean#L209) | [L321 · 1](periods/Rocq/Example.v#L321) | [L251 · 4](periods/Isabelle/Example.thy#L251) | [`PERIOD_PISANO_SIX` · L1075 · 1](periods/HOLLight/Example.ml#L1075) |
| `pisano_ten` | [L210 · 1](periods/Lean/Example.lean#L210) | [L323 · 1](periods/Rocq/Example.v#L323) | [L256 · 4](periods/Isabelle/Example.thy#L256) | [`PERIOD_PISANO_TEN` · L1078 · 1](periods/HOLLight/Example.ml#L1078) |
| `pisano_twelve` | [L211 · 1](periods/Lean/Example.lean#L211) | [L325 · 1](periods/Rocq/Example.v#L325) | [L261 · 4](periods/Isabelle/Example.thy#L261) | [`PERIOD_PISANO_TWELVE` · L1081 · 1](periods/HOLLight/Example.ml#L1081) |
| `orbit_commutes` | [L213 · 4](periods/Lean/Example.lean#L213) | [L329 · 1](periods/Rocq/Example.v#L329) | [L267 · 1](periods/Isabelle/Example.thy#L267) | [`PERIOD_ORBIT_COMMUTES` · L825 · 1](periods/HOLLight/Example.ml#L825) |
| `return_advance_iff` | [L219 · 4](periods/Lean/Example.lean#L219) | [L334 · 10](periods/Rocq/Example.v#L334) | [L272 · 15](periods/Isabelle/Example.thy#L272) | [`PERIOD_RETURN_ADVANCE` · L843 · 2](periods/HOLLight/Example.ml#L843) |
| `exact_period_advance` | [L225 · 2](periods/Lean/Example.lean#L225) | [L346 · 4](periods/Rocq/Example.v#L346) | [L289 · 1](periods/Isabelle/Example.thy#L289) | [`PERIOD_EXACT_ADVANCE` · L848 · 1](periods/HOLLight/Example.ml#L848) |
| `seed_superposition` | [L233 · 4](periods/Lean/Example.lean#L233) | [L355 · 4](periods/Rocq/Example.v#L355) | [L294 · 1](periods/Isabelle/Example.thy#L294) | [`PERIOD_SEED_SUPERPOSITION` · L940 · 3](periods/HOLLight/Example.ml#L940) |
| `return_seed_action` | [L239 · 4](periods/Lean/Example.lean#L239) | [L376 · 1](periods/Rocq/Example.v#L376) | [L297 · 8](periods/Isabelle/Example.thy#L297) | [`PERIOD_RETURN_SEED_ACTION` · L951 · 2](periods/HOLLight/Example.ml#L951) |
| `fib_return_universal` | [L245 · 3](periods/Lean/Example.lean#L245) | [L379 · 7](periods/Rocq/Example.v#L379) | [L309 · 5](periods/Isabelle/Example.thy#L309) | [`PERIOD_FIB_RETURN_UNIVERSAL` · L956 · 6](periods/HOLLight/Example.ml#L956) |
| `seed_period_divides_pisano` | [L249 · 2](periods/Lean/Example.lean#L249) | [L388 · 4](periods/Rocq/Example.v#L388) | [L316 · 1](periods/Isabelle/Example.thy#L316) | [`PERIOD_SEED_DIVIDES_PISANO` · L965 · 1](periods/HOLLight/Example.ml#L965) |
| `universal_return_times` | [L253 · 1](periods/Lean/Example.lean#L253) | [L395 · 1](periods/Rocq/Example.v#L395) | [L319 · 1](periods/Isabelle/Example.thy#L319) | [`PERIOD_UNIVERSAL_RETURN_TIMES` · L969 · 1](periods/HOLLight/Example.ml#L969) |
| `lucas_decimal_period` | [L256 · 1](periods/Lean/Example.lean#L256) | [L399 · 1](periods/Rocq/Example.v#L399) | [L322 · 1](periods/Isabelle/Example.thy#L322) | [`PERIOD_LUCAS_DECIMAL` · L1017 · 1](periods/HOLLight/Example.ml#L1017) |
| `block_coefficients` | [L260 · 10](periods/Lean/Example.lean#L260) | [L402 · 8](periods/Rocq/Example.v#L402) | [L325 · 8](periods/Isabelle/Example.thy#L325) | [`PERIOD_BLOCK_COEFFICIENTS` · L2769 · 5](periods/HOLLight/Example.ml#L2769) |
| `block_expansion` | [L272 · 12](periods/Lean/Example.lean#L272) | [L413 · 10](periods/Rocq/Example.v#L413) | [L337 · 15](periods/Isabelle/Example.thy#L337) | [`PERIOD_BLOCK_EXPANSION` · L2778 · 7](periods/HOLLight/Example.ml#L2778) |
| `return_lift` | [L286 · 10](periods/Lean/Example.lean#L286) | [L425 · 9](periods/Rocq/Example.v#L425) | [L355 · 10](periods/Isabelle/Example.thy#L355) | [`PERIOD_RETURN_LIFT` · L2804 · 6](periods/HOLLight/Example.ml#L2804) |
| `return_lift_power` | [L298 · 6](periods/Lean/Example.lean#L298) | [L436 · 6](periods/Rocq/Example.v#L436) | [L368 · 10](periods/Isabelle/Example.thy#L368) | [`PERIOD_RETURN_LIFT_POWER` · L2819 · 4](periods/HOLLight/Example.ml#L2819) |
| `period_lift_bounds` | [L306 · 3](periods/Lean/Example.lean#L306) | [L444 · 5](periods/Rocq/Example.v#L444) | [L381 · 6](periods/Isabelle/Example.thy#L381) | [`PERIOD_PERIOD_LIFT_BOUNDS` · L2827 · 4](periods/HOLLight/Example.ml#L2827) |
| `prime_period_lift` | [L312 · 6](periods/Lean/Example.lean#L312) | [L453 · 6](periods/Rocq/Example.v#L453) | [L392 · 8](periods/Isabelle/Example.thy#L392) | [`PERIOD_PRIME_PERIOD_LIFT` · L2835 · 3](periods/HOLLight/Example.ml#L2835) |
| `prime_lift_test` | [L320 · 6](periods/Lean/Example.lean#L320) | [L461 · 6](periods/Rocq/Example.v#L461) | [L404 · 10](periods/Isabelle/Example.thy#L404) | [`PERIOD_PRIME_LIFT_TEST` · L2842 · 4](periods/HOLLight/Example.ml#L2842) |
| `pisano_eight` | [L329 · 2](periods/Lean/Example.lean#L329) | [L470 · 8](periods/Rocq/Example.v#L470) | [L434 · 4](periods/Isabelle/Example.thy#L434) | [`PERIOD_PISANO_EIGHT` · L1084 · 1](periods/HOLLight/Example.ml#L1084) |
| `pisano_twenty_five` | [L331 · 2](periods/Lean/Example.lean#L331) | [L484 · 7](periods/Rocq/Example.v#L484) | [L439 · 4](periods/Isabelle/Example.thy#L439) | [`PERIOD_PISANO_TWENTY_FIVE` · L1093 · 1](periods/HOLLight/Example.ml#L1093) |
| `pisano_hundred` | [L333 · 1](periods/Lean/Example.lean#L333) | [L492 · 1](periods/Rocq/Example.v#L492) | [L444 · 4](periods/Isabelle/Example.thy#L444) | [`PERIOD_PISANO_HUNDRED` · L1096 · 1](periods/HOLLight/Example.ml#L1096) |
| `pisano_one_twenty_five` | [L336 · 2](periods/Lean/Example.lean#L336) | [L495 · 6](periods/Rocq/Example.v#L495) | [L450 · 4](periods/Isabelle/Example.thy#L450) | [`PERIOD_PISANO_ONE_TWENTY_FIVE` · L1099 · 1](periods/HOLLight/Example.ml#L1099) |
| `pisano_thousand` | [L338 · 1](periods/Lean/Example.lean#L338) | [L502 · 1](periods/Rocq/Example.v#L502) | [L455 · 4](periods/Isabelle/Example.thy#L455) | [`PERIOD_PISANO_THOUSAND` · L1102 · 1](periods/HOLLight/Example.ml#L1102) |
| `decimal_power_return` | [L340 · 3](periods/Lean/Example.lean#L340) | [L504 · 5](periods/Rocq/Example.v#L504) | [L460 · 4](periods/Isabelle/Example.thy#L460) | [`PERIOD_DECIMAL_POWER_RETURN` · L2860 · 2](periods/HOLLight/Example.ml#L2860) |
| `decimal_index_reduction` | [L344 · 2](periods/Lean/Example.lean#L344) | [L510 · 1](periods/Rocq/Example.v#L510) | [L465 · 1](periods/Isabelle/Example.thy#L465) | [`PERIOD_DECIMAL_INDEX_REDUCTION` · L2865 · 1](periods/HOLLight/Example.ml#L2865) |
| `period_retained_iff` | [L348 · 8](periods/Lean/Example.lean#L348) | [L514 · 6](periods/Rocq/Example.v#L514) | [L468 · 14](periods/Isabelle/Example.thy#L468) | [`PERIOD_RETAINED_IFF` · L737 · 9](periods/HOLLight/Example.ml#L737) |
| `prime_lift_decision` | [L358 · 5](periods/Lean/Example.lean#L358) | [L522 · 5](periods/Rocq/Example.v#L522) | [L485 · 7](periods/Isabelle/Example.thy#L485) | [`PERIOD_PRIME_LIFT_DECISION` · L2850 · 3](periods/HOLLight/Example.ml#L2850) |
| `scale_orbit` | [L369 · 4](periods/Lean/Example.lean#L369) | [L532 · 1](periods/Rocq/Example.v#L532) | [L497 · 1](periods/Isabelle/Example.thy#L497) | [`PERIOD_SCALE_ORBIT` · L1117 · 2](periods/HOLLight/Example.ml#L1117) |
| `cassini_even_odd` | [L384 · 8](periods/Lean/Example.lean#L384) | [L545 · 7](periods/Rocq/Example.v#L545) | [L500 · 12](periods/Isabelle/Example.thy#L500) | [`PERIOD_CASSINI_EVEN_ODD` · L1883 · 6](periods/HOLLight/Example.ml#L1883) |
| `cassini_unit` | [L395 · 4](periods/Lean/Example.lean#L395) | [L555 · 5](periods/Rocq/Example.v#L555) | [L515 · 6](periods/Isabelle/Example.thy#L515) | [`PERIOD_CASSINI_UNIT` · L1868 · 2](periods/HOLLight/Example.ml#L1868) |
| `zero_fourth_power` | [L402 · 15](periods/Lean/Example.lean#L402) | [L562 · 13](periods/Rocq/Example.v#L562) | [L523 · 19](periods/Isabelle/Example.thy#L523) | [`PERIOD_ZERO_FOURTH_POWER` · L2111 · 3](periods/HOLLight/Example.ml#L2111) |
| `zero_shift` | [L419 · 4](periods/Lean/Example.lean#L419) | [L576 · 7](periods/Rocq/Example.v#L576) | [L544 · 5](periods/Isabelle/Example.thy#L544) | [`PERIOD_ZERO_SHIFT` · L2122 · 3](periods/HOLLight/Example.ml#L2122) |
| `zero_multiple_state` | [L425 · 13](periods/Lean/Example.lean#L425) | [L593 · 6](periods/Rocq/Example.v#L593) | [L552 · 13](periods/Isabelle/Example.thy#L552) | [`PERIOD_ZERO_MULTIPLE_STATE` · L2130 · 5](periods/HOLLight/Example.ml#L2130) |
| `zero_block_return` | [L440 · 4](periods/Lean/Example.lean#L440) | [L601 · 3](periods/Rocq/Example.v#L601) | [L568 · 1](periods/Isabelle/Example.thy#L568) | [`PERIOD_ZERO_BLOCK_RETURN` · L2139 · 1](periods/HOLLight/Example.ml#L2139) |
| `four_blocks_return` | [L446 · 2](periods/Lean/Example.lean#L446) | [L606 · 1](periods/Rocq/Example.v#L606) | [L571 · 1](periods/Isabelle/Example.thy#L571) | [`PERIOD_FOUR_BLOCKS_RETURN` · L2144 · 1](periods/HOLLight/Example.ml#L2144) |
| `rank_divides_return` | [L451 · 14](periods/Lean/Example.lean#L451) | [L610 · 10](periods/Rocq/Example.v#L610) | [L575 · 19](periods/Isabelle/Example.thy#L575) | [`PERIOD_RANK_DIVIDES_RETURN` · L2179 · 2](periods/HOLLight/Example.ml#L2179) |
| `rank_period_options` | [L466 · 11](periods/Lean/Example.lean#L466) | [L621 · 8](periods/Rocq/Example.v#L621) | [L596 · 10](periods/Isabelle/Example.thy#L596) | [`PERIOD_RANK_PERIOD_OPTIONS` · L2192 · 7](periods/HOLLight/Example.ml#L2192) |
| `rank_period_decision` | [L479 · 12](periods/Lean/Example.lean#L479) | [L631 · 10](periods/Rocq/Example.v#L631) | [L609 · 8](periods/Isabelle/Example.thy#L609) | [`PERIOD_RANK_PERIOD_DECISION` · L2202 · 7](periods/HOLLight/Example.ml#L2202) |
| `period_from_rank` | [L494 · 4](periods/Lean/Example.lean#L494) | [L644 · 5](periods/Rocq/Example.v#L644) | [L621 · 6](periods/Isabelle/Example.thy#L621) | [`PERIOD_PERIOD_FROM_RANK` · L2213 · 1](periods/HOLLight/Example.ml#L2213) |
| `return_from_rank` | [L500 · 11](periods/Lean/Example.lean#L500) | [L651 · 9](periods/Rocq/Example.v#L651) | [L630 · 14](periods/Isabelle/Example.thy#L630) | [`PERIOD_RETURN_FROM_RANK` · L2218 · 5](periods/HOLLight/Example.ml#L2218) |
| `even_hit_double_return` | [L513 · 5](periods/Lean/Example.lean#L513) | [L662 · 6](periods/Rocq/Example.v#L662) | [L647 · 6](periods/Isabelle/Example.thy#L647) | [`PERIOD_EVEN_HIT_DOUBLE_RETURN` · L2227 · 3](periods/HOLLight/Example.ml#L2227) |
| `odd_hit_double_obstruction` | [L519 · 5](periods/Lean/Example.lean#L519) | [L669 · 8](periods/Rocq/Example.v#L669) | [L655 · 9](periods/Isabelle/Example.thy#L655) | [`PERIOD_ODD_HIT_DOUBLE_OBSTRUCTION` · L2233 · 4](periods/HOLLight/Example.ml#L2233) |
| `odd_rank_period` | [L526 · 7](periods/Lean/Example.lean#L526) | [L679 · 7](periods/Rocq/Example.v#L679) | [L667 · 8](periods/Isabelle/Example.thy#L667) | [`PERIOD_ODD_RANK_PERIOD` · L2240 · 5](periods/HOLLight/Example.ml#L2240) |
| `period_from_multiplier` | [L536 · 6](periods/Lean/Example.lean#L536) | [L689 · 9](periods/Rocq/Example.v#L689) | [L679 · 6](periods/Isabelle/Example.thy#L679) | [`PERIOD_PERIOD_FROM_MULTIPLIER` · L2248 · 3](periods/HOLLight/Example.ml#L2248) |
| `bounded_rank_period` | [L545 · 6](periods/Lean/Example.lean#L545) | [L701 · 8](periods/Rocq/Example.v#L701) | [L689 · 9](periods/Isabelle/Example.thy#L689) | [`PERIOD_BOUNDED_RANK_PERIOD` · L2256 · 6](periods/HOLLight/Example.ml#L2256) |
| `return_scaled_seed` | [L562 · 3](periods/Lean/Example.lean#L562) | [L741 · 5](periods/Rocq/Example.v#L741) | [L731 · 1](periods/Isabelle/Example.thy#L731) | [`PERIOD_RETURN_SCALED_SEED` · L1122 · 3](periods/HOLLight/Example.ml#L1122) |
| `exact_period_scaled_seed` | [L567 · 2](periods/Lean/Example.lean#L567) | [L749 · 1](periods/Rocq/Example.v#L749) | [L735 · 1](periods/Isabelle/Example.thy#L735) | [`PERIOD_EXACT_SCALED_SEED` · L1128 · 1](periods/HOLLight/Example.ml#L1128) |
| `exact_period_scaled_fibonacci` | [L571 · 2](periods/Lean/Example.lean#L571) | [L753 · 2](periods/Rocq/Example.v#L753) | [L739 · 1](periods/Isabelle/Example.thy#L739) | [`PERIOD_EXACT_SCALED_FIBONACCI` · L1132 · 2](periods/HOLLight/Example.ml#L1132) |
| `exact_period_primitive_seed` | [L575 · 4](periods/Lean/Example.lean#L575) | [L758 · 5](periods/Rocq/Example.v#L758) | [L743 · 2](periods/Isabelle/Example.thy#L743) | [`PERIOD_EXACT_PRIMITIVE_SEED` · L1137 · 3](periods/HOLLight/Example.ml#L1137) |
| `scaled_fibonacci_period_spectrum` | [L582 · 8](periods/Lean/Example.lean#L582) | [L767 · 10](periods/Rocq/Example.v#L767) | [L749 · 14](periods/Isabelle/Example.thy#L749) | [`PERIOD_SCALED_FIBONACCI_SPECTRUM` · L1144 · 9](periods/HOLLight/Example.ml#L1144) |
| `lucas_return_reduced` | [L593 · 4](periods/Lean/Example.lean#L593) | [L782 · 4](periods/Rocq/Example.v#L782) | [L768 · 6](periods/Isabelle/Example.thy#L768) | [`PERIOD_LUCAS_RETURN_REDUCED` · L1157 · 6](periods/HOLLight/Example.ml#L1157) |
| `lucas_return_coprime_five` | [L599 · 6](periods/Lean/Example.lean#L599) | [L789 · 5](periods/Rocq/Example.v#L789) | [L778 · 7](periods/Isabelle/Example.thy#L778) | [`PERIOD_LUCAS_RETURN_COPRIME_FIVE` · L1166 · 3](periods/HOLLight/Example.ml#L1166) |
| `lucas_period_coprime_five` | [L607 · 2](periods/Lean/Example.lean#L607) | [L797 · 1](periods/Rocq/Example.v#L797) | [L789 · 1](periods/Isabelle/Example.thy#L789) | [`PERIOD_LUCAS_EXACT_COPRIME_FIVE` · L1172 · 1](periods/HOLLight/Example.ml#L1172) |
| `lucas_period_bounds` | [L611 · 3](periods/Lean/Example.lean#L611) | [L801 · 5](periods/Rocq/Example.v#L801) | [L793 · 5](periods/Isabelle/Example.thy#L793) | [`PERIOD_LUCAS_PERIOD_BOUNDS` · L1176 · 4](periods/HOLLight/Example.ml#L1176) |
| `lucas_period_five` | [L617 · 2](periods/Lean/Example.lean#L617) | [L811 · 1](periods/Rocq/Example.v#L811) | [L803 · 1](periods/Isabelle/Example.thy#L803) | [`PERIOD_LUCAS_FIVE` · L1184 · 1](periods/HOLLight/Example.ml#L1184) |
| `seed_sum_orbit` | [L622 · 7](periods/Lean/Example.lean#L622) | [L816 · 4](periods/Rocq/Example.v#L816) | [L809 · 1](periods/Isabelle/Example.thy#L809) | [`PERIOD_SEED_SUM_ORBIT` · L1190 · 1](periods/HOLLight/Example.ml#L1190) |
| `return_seed_sum_cancel` | [L631 · 4](periods/Lean/Example.lean#L631) | [L831 · 6](periods/Rocq/Example.v#L831) | [L823 · 6](periods/Isabelle/Example.thy#L823) | [`PERIOD_RETURN_SEED_SUM_CANCEL` · L1194 · 1](periods/HOLLight/Example.ml#L1194) |
| `seed_determinant_advance` | [L640 · 4](periods/Lean/Example.lean#L640) | [L842 · 3](periods/Rocq/Example.v#L842) | [L836 · 4](periods/Isabelle/Example.thy#L836) | [`PERIOD_SEED_DETERMINANT_ADVANCE` · L2370 · 3](periods/HOLLight/Example.ml#L2370) |
| `seed_determinant_orbit` | [L645 · 4](periods/Lean/Example.lean#L645) | [L847 · 4](periods/Rocq/Example.v#L847) | [L842 · 1](periods/Isabelle/Example.thy#L842) | [`PERIOD_SEED_DETERMINANT_ORBIT` · L2376 · 1](periods/HOLLight/Example.ml#L2376) |
| `seed_return_reduced` | [L656 · 12](periods/Lean/Example.lean#L656) | [L861 · 18](periods/Rocq/Example.v#L861) | [L851 · 16](periods/Isabelle/Example.thy#L851) | [`PERIOD_SEED_RETURN_REDUCED` · L2381 · 1](periods/HOLLight/Example.ml#L2381) |
| `seed_return_coprime_determinant` | [L670 · 3](periods/Lean/Example.lean#L670) | [L882 · 4](periods/Rocq/Example.v#L882) | [L871 · 6](periods/Isabelle/Example.thy#L871) | [`PERIOD_SEED_RETURN_COPRIME_DETERMINANT` · L2386 · 3](periods/HOLLight/Example.ml#L2386) |
| `seed_period_coprime_determinant` | [L675 · 2](periods/Lean/Example.lean#L675) | [L889 · 3](periods/Rocq/Example.v#L889) | [L881 · 1](periods/Isabelle/Example.thy#L881) | [`PERIOD_SEED_PERIOD_COPRIME_DETERMINANT` · L2393 · 1](periods/HOLLight/Example.ml#L2393) |
| `seed_period_determinant_bounds` | [L679 · 3](periods/Lean/Example.lean#L679) | [L895 · 4](periods/Rocq/Example.v#L895) | [L886 · 5](periods/Isabelle/Example.thy#L886) | [`PERIOD_SEED_PERIOD_DETERMINANT_BOUNDS` · L2398 · 4](periods/HOLLight/Example.ml#L2398) |
| `seed_root_determinant` | [L685 · 5](periods/Lean/Example.lean#L685) | [L904 · 7](periods/Rocq/Example.v#L904) | [L896 · 7](periods/Isabelle/Example.thy#L896) | [`PERIOD_SEED_ROOT_DETERMINANT` · L2406 · 2](periods/HOLLight/Example.ml#L2406) |
| `geometric_seed_orbit` | [L692 · 11](periods/Lean/Example.lean#L692) | [L918 · 8](periods/Rocq/Example.v#L918) | [L906 · 8](periods/Isabelle/Example.thy#L906) | [`PERIOD_GEOMETRIC_SEED_ORBIT` · L2412 · 4](periods/HOLLight/Example.ml#L2412) |
| `geometric_seed_return` | [L705 · 9](periods/Lean/Example.lean#L705) | [L929 · 5](periods/Rocq/Example.v#L929) | [L918 · 5](periods/Isabelle/Example.thy#L918) | [`PERIOD_GEOMETRIC_SEED_RETURN` · L2420 · 2](periods/HOLLight/Example.ml#L2420) |
| `geometric_seed_period` | [L716 · 8](periods/Lean/Example.lean#L716) | [L937 · 9](periods/Rocq/Example.v#L937) | [L927 · 11](periods/Isabelle/Example.thy#L927) | [`PERIOD_GEOMETRIC_SEED_PERIOD` · L2429 · 2](periods/HOLLight/Example.ml#L2429) |
| `prime_seed_return_test` | [L727 · 5](periods/Lean/Example.lean#L727) | [L950 · 7](periods/Rocq/Example.v#L950) | [L943 · 12](periods/Isabelle/Example.thy#L943) | [`PERIOD_PRIME_SEED_RETURN_TEST` · L2587 · 4](periods/HOLLight/Example.ml#L2587) |
| `mod_eleven_seed_periods` | [L734 · 3](periods/Lean/Example.lean#L734) | [L961 · 1](periods/Rocq/Example.v#L961) | [L959 · 1](periods/Isabelle/Example.thy#L959) | [`PERIOD_MOD_ELEVEN_SEED_PERIODS` · L1645 · 1](periods/HOLLight/Example.ml#L1645) |
| `seed_return_same_residues` | [L739 · 1](periods/Lean/Example.lean#L739) | [L965 · 1](periods/Rocq/Example.v#L965) | [L963 · 1](periods/Isabelle/Example.thy#L963) | [`PERIOD_SEED_SAME_RESIDUES` · L829 · 1](periods/HOLLight/Example.ml#L829) |
| `seed_slope_unique` | [L742 · 6](periods/Lean/Example.lean#L742) | [L969 · 15](periods/Rocq/Example.v#L969) | [L967 · 24](periods/Isabelle/Example.thy#L967) | [`PERIOD_SEED_SLOPE_UNIQUE` · L2595 · 2](periods/HOLLight/Example.ml#L2595) |
| `seed_slope_return` | [L750 · 5](periods/Lean/Example.lean#L750) | [L987 · 6](periods/Rocq/Example.v#L987) | [L996 · 5](periods/Isabelle/Example.thy#L996) | [`PERIOD_SEED_SLOPE_RETURN` · L2600 · 4](periods/HOLLight/Example.ml#L2600) |
| `seed_return_zero_first` | [L757 · 4](periods/Lean/Example.lean#L757) | [L996 · 6](periods/Rocq/Example.v#L996) | [L1005 · 4](periods/Isabelle/Example.thy#L1005) | [`PERIOD_SEED_RETURN_ZERO_FIRST` · L2608 · 4](periods/HOLLight/Example.ml#L2608) |
| `prime_pair_return_test` | [L763 · 10](periods/Lean/Example.lean#L763) | [L1005 · 12](periods/Rocq/Example.v#L1005) | [L1013 · 18](periods/Isabelle/Example.thy#L1013) | [`PERIOD_PRIME_PAIR_RETURN_TEST` · L2616 · 7](periods/HOLLight/Example.ml#L2616) |
| `seed_period_one_iff` | [L780 · 17](periods/Lean/Example.lean#L780) | [L1025 · 13](periods/Rocq/Example.v#L1025) | [L1041 · 12](periods/Isabelle/Example.thy#L1041) | [`PERIOD_SEED_ONE_IFF` · L1336 · 2](periods/HOLLight/Example.ml#L1336) |
| `prime_seed_period_alternatives` | [L798 · 13](periods/Lean/Example.lean#L798) | [L1050 · 17](periods/Rocq/Example.v#L1050) | [L1064 · 29](periods/Isabelle/Example.thy#L1064) | [`PERIOD_PRIME_SEED_PERIOD_ALTERNATIVES` · L2629 · 16](periods/HOLLight/Example.ml#L2629) |
| `prime_nonzero_period_spectrum` | [L814 · 7](periods/Lean/Example.lean#L814) | [L1071 · 8](periods/Rocq/Example.v#L1071) | [L1097 · 10](periods/Isabelle/Example.thy#L1097) | [`PERIOD_PRIME_NONZERO_PERIOD_SPECTRUM` · L2649 · 6](periods/HOLLight/Example.ml#L2649) |
| `prime_period_spectrum` | [L824 · 10](periods/Lean/Example.lean#L824) | [L1083 · 16](periods/Rocq/Example.v#L1083) | [L1112 · 4](periods/Isabelle/Example.thy#L1112) | [`PERIOD_PRIME_PERIOD_SPECTRUM` · L2659 · 11](periods/HOLLight/Example.ml#L2659) |
| `rootless_prime_period` | [L837 · 6](periods/Lean/Example.lean#L837) | [L1103 · 7](periods/Rocq/Example.v#L1103) | [L1121 · 7](periods/Isabelle/Example.thy#L1121) | [`PERIOD_ROOTLESS_PRIME_PERIOD` · L2674 · 8](periods/HOLLight/Example.ml#L2674) |
| `mod_eleven_period_spectrum` | [L846 · 16](periods/Lean/Example.lean#L846) | [L1114 · 18](periods/Rocq/Example.v#L1114) | [L1133 · 24](periods/Isabelle/Example.thy#L1133) | [`PERIOD_MOD_ELEVEN_PERIOD_SPECTRUM` · L2686 · 16](periods/HOLLight/Example.ml#L2686) |
| `pair_determinant_advance` | [L867 · 5](periods/Lean/Example.lean#L867) | [L1138 · 4](periods/Rocq/Example.v#L1138) | [L1163 · 4](periods/Isabelle/Example.thy#L1163) | [`PERIOD_PAIR_DETERMINANT_ADVANCE` · L2319 · 2](periods/HOLLight/Example.ml#L2319) |
| `pair_determinant_orbit` | [L873 · 4](periods/Lean/Example.lean#L873) | [L1144 · 1](periods/Rocq/Example.v#L1144) | [L1169 · 1](periods/Isabelle/Example.thy#L1169) | [`PERIOD_PAIR_DETERMINANT_ORBIT` · L2324 · 1](periods/HOLLight/Example.ml#L2324) |
| `pair_return_reduced` | [L888 · 10](periods/Lean/Example.lean#L888) | [L1161 · 12](periods/Rocq/Example.v#L1161) | [L1182 · 15](periods/Isabelle/Example.thy#L1182) | [`PERIOD_PAIR_RETURN_REDUCED` · L2342 · 8](periods/HOLLight/Example.ml#L2342) |
| `basis_return_test` | [L900 · 4](periods/Lean/Example.lean#L900) | [L1176 · 4](periods/Rocq/Example.v#L1176) | [L1201 · 7](periods/Isabelle/Example.thy#L1201) | [`PERIOD_BASIS_RETURN_TEST` · L2354 · 3](periods/HOLLight/Example.ml#L2354) |
| `basis_period_lcm` | [L906 · 3](periods/Lean/Example.lean#L906) | [L1183 · 7](periods/Rocq/Example.v#L1183) | [L1212 · 5](periods/Isabelle/Example.thy#L1212) | [`PERIOD_BASIS_PERIOD_LCM` · L2361 · 2](periods/HOLLight/Example.ml#L2361) |
| `split_root_return` | [L911 · 3](periods/Lean/Example.lean#L911) | [L1196 · 4](periods/Rocq/Example.v#L1196) | [L1221 · 4](periods/Isabelle/Example.thy#L1221) | [`PERIOD_SPLIT_ROOT_RETURN` · L2438 · 2](periods/HOLLight/Example.ml#L2438) |
| `split_root_period_lcm` | [L917 · 3](periods/Lean/Example.lean#L917) | [L1204 · 4](periods/Rocq/Example.v#L1204) | [L1230 · 6](periods/Isabelle/Example.thy#L1230) | [`PERIOD_SPLIT_ROOT_PERIOD_LCM` · L2444 · 2](periods/HOLLight/Example.ml#L2444) |
| `prime_split_period_lcm` | [L923 · 3](periods/Lean/Example.lean#L923) | [L1212 · 4](periods/Rocq/Example.v#L1212) | [L1242 · 5](periods/Isabelle/Example.thy#L1242) | [`PERIOD_PRIME_SPLIT_PERIOD_LCM` · L2450 · 4](periods/HOLLight/Example.ml#L2450) |
| `nonunit_root_gap_example` | [L929 · 1](periods/Lean/Example.lean#L929) | [L1220 · 1](periods/Rocq/Example.v#L1220) | [L1253 · 1](periods/Isabelle/Example.thy#L1253) | [`PERIOD_NONUNIT_ROOT_GAP_EXAMPLE` · L2458 · 2](periods/HOLLight/Example.ml#L2458) |
| `split_root_sum` | [L933 · 10](periods/Lean/Example.lean#L933) | [L1225 · 11](periods/Rocq/Example.v#L1225) | [L1258 · 16](periods/Isabelle/Example.thy#L1258) | [`PERIOD_SPLIT_ROOT_SUM` · L2464 · 5](periods/HOLLight/Example.ml#L2464) |
| `conjugate_root_product` | [L945 · 8](periods/Lean/Example.lean#L945) | [L1240 · 8](periods/Rocq/Example.v#L1240) | [L1279 · 7](periods/Isabelle/Example.thy#L1279) | [`PERIOD_CONJUGATE_ROOT_PRODUCT` · L2473 · 1](periods/HOLLight/Example.ml#L2473) |
| `negative_unit_powers` | [L955 · 9](periods/Lean/Example.lean#L955) | [L1254 · 9](periods/Rocq/Example.v#L1254) | [L1291 · 9](periods/Isabelle/Example.thy#L1291) | [`PERIOD_NEGATIVE_UNIT_POWERS` · L2477 · 5](periods/HOLLight/Example.ml#L2477) |
| `negative_unit_power_test` | [L966 · 11](periods/Lean/Example.lean#L966) | [L1266 · 10](periods/Rocq/Example.v#L1266) | [L1305 · 14](periods/Isabelle/Example.thy#L1305) | [`PERIOD_NEGATIVE_UNIT_POWER_TEST` · L2486 · 10](periods/HOLLight/Example.ml#L2486) |
| `split_one_root_return` | [L979 · 12](periods/Lean/Example.lean#L979) | [L1279 · 16](periods/Rocq/Example.v#L1279) | [L1324 · 18](periods/Isabelle/Example.thy#L1324) | [`PERIOD_SPLIT_ONE_ROOT_RETURN` · L2507 · 8](periods/HOLLight/Example.ml#L2507) |
| `split_one_root_period` | [L994 · 4](periods/Lean/Example.lean#L994) | [L1299 · 7](periods/Rocq/Example.v#L1299) | [L1347 · 7](periods/Isabelle/Example.thy#L1347) | [`PERIOD_SPLIT_ONE_ROOT_PERIOD` · L2520 · 7](periods/HOLLight/Example.ml#L2520) |
| `companion_root_sum` | [L1003 · 5](periods/Lean/Example.lean#L1003) | [L1312 · 6](periods/Rocq/Example.v#L1312) | [L1362 · 9](periods/Isabelle/Example.thy#L1362) | [`PERIOD_COMPANION_ROOT_SUM` · L2534 · 3](periods/HOLLight/Example.ml#L2534) |
| `companion_root_equation` | [L1010 · 8](periods/Lean/Example.lean#L1010) | [L1320 · 9](periods/Rocq/Example.v#L1320) | [L1375 · 10](periods/Isabelle/Example.thy#L1375) | [`PERIOD_COMPANION_ROOT_EQUATION` · L2540 · 2](periods/HOLLight/Example.ml#L2540) |
| `root_gap_discriminant` | [L1029 · 7](periods/Lean/Example.lean#L1029) | [L1342 · 9](periods/Rocq/Example.v#L1342) | [L1407 · 11](periods/Isabelle/Example.thy#L1407) | [`PERIOD_ROOT_GAP_DISCRIMINANT` · L2553 · 2](periods/HOLLight/Example.ml#L2553) |
| `root_gap_unit_iff` | [L1038 · 4](periods/Lean/Example.lean#L1038) | [L1368 · 4](periods/Rocq/Example.v#L1368) | [L1422 · 6](periods/Isabelle/Example.thy#L1422) | [`PERIOD_ROOT_GAP_UNIT_IFF` · L2559 · 2](periods/HOLLight/Example.ml#L2559) |
| `single_root_return` | [L1044 · 4](periods/Lean/Example.lean#L1044) | [L1375 · 4](periods/Rocq/Example.v#L1375) | [L1432 · 6](periods/Isabelle/Example.thy#L1432) | [`PERIOD_SINGLE_ROOT_RETURN` · L2565 · 3](periods/HOLLight/Example.ml#L2565) |
| `single_root_period` | [L1050 · 4](periods/Lean/Example.lean#L1050) | [L1382 · 4](periods/Rocq/Example.v#L1382) | [L1442 · 6](periods/Isabelle/Example.thy#L1442) | [`PERIOD_SINGLE_ROOT_PERIOD` · L2572 · 3](periods/HOLLight/Example.ml#L2572) |
| `ramified_five_example` | [L1056 · 3](periods/Lean/Example.lean#L1056) | [L1389 · 4](periods/Rocq/Example.v#L1389) | [L1452 · 5](periods/Isabelle/Example.thy#L1452) | [`PERIOD_RAMIFIED_FIVE_EXAMPLE` · L2579 · 4](periods/HOLLight/Example.ml#L2579) |
| `exact_period_same_residues` | [L1065 · 2](periods/Lean/Example.lean#L1065) | [L1398 · 1](periods/Rocq/Example.v#L1398) | [L1463 · 1](periods/Isabelle/Example.thy#L1463) | [`PERIOD_EXACT_SAME_RESIDUES` · L833 · 1](periods/HOLLight/Example.ml#L833) |
| `exact_period_orbit` | [L1069 · 4](periods/Lean/Example.lean#L1069) | [L1402 · 1](periods/Rocq/Example.v#L1402) | [L1467 · 1](periods/Isabelle/Example.thy#L1467) | [`PERIOD_EXACT_ORBIT` · L852 · 1](periods/HOLLight/Example.ml#L852) |
| `exact_period_cycle_member` | [L1075 · 4](periods/Lean/Example.lean#L1075) | [L1405 · 4](periods/Rocq/Example.v#L1405) | [L1470 · 6](periods/Isabelle/Example.thy#L1470) | [`PERIOD_EXACT_CYCLE_MEMBER` · L878 · 2](periods/HOLLight/Example.ml#L878) |
| `cycle_phase_collision` | [L1081 · 3](periods/Lean/Example.lean#L1081) | [L1412 · 5](periods/Rocq/Example.v#L1412) | [L1480 · 5](periods/Isabelle/Example.thy#L1480) | [`PERIOD_PHASE_COLLISION` · L856 · 4](periods/HOLLight/Example.ml#L856) |
| `cycle_phase_distinct` | [L1086 · 5](periods/Lean/Example.lean#L1086) | [L1420 · 5](periods/Rocq/Example.v#L1420) | [L1489 · 6](periods/Isabelle/Example.thy#L1489) | [`PERIOD_PHASE_DISTINCT` · L864 · 7](periods/HOLLight/Example.ml#L864) |
| `cycle_phase_unique` | [L1094 · 9](periods/Lean/Example.lean#L1094) | [L1428 · 7](periods/Rocq/Example.v#L1428) | [L1499 · 13](periods/Isabelle/Example.thy#L1499) | [`PERIOD_PHASE_UNIQUE` · L884 · 2](periods/HOLLight/Example.ml#L884) |
| `mod_five_cycle_cover` | [L1113 · 4](periods/Lean/Example.lean#L1113) | [L1443 · 8](periods/Rocq/Example.v#L1443) | [L1521 · 6](periods/Isabelle/Example.thy#L1521) | [`FIVE_CYCLE_COVER` · L104 · 2](periods/HOLLight/Example.ml#L104) |
| `mod_five_seed_period` | [L1120 · 8](periods/Lean/Example.lean#L1120) | [L1455 · 6](periods/Rocq/Example.v#L1455) | [L1531 · 8](periods/Isabelle/Example.thy#L1531) | [`FIVE_SEED_PERIOD` · L81 · 2](periods/HOLLight/Example.ml#L81) |
| `mod_five_unique_phase` | [L1129 · 6](periods/Lean/Example.lean#L1129) | [L1463 · 10](periods/Rocq/Example.v#L1463) | [L1542 · 9](periods/Isabelle/Example.thy#L1542) | [`FIVE_UNIQUE_PHASE` · L116 · 9](periods/HOLLight/Example.ml#L116) |
| `mod_five_seed_return` | [L1138 · 2](periods/Lean/Example.lean#L1138) | [L1477 · 1](periods/Rocq/Example.v#L1477) | [L1556 · 1](periods/Isabelle/Example.thy#L1556) | [`FIVE_SEED_RETURN` · L65 · 8](periods/HOLLight/Example.ml#L65) |
| `mod_five_period_spectrum` | [L1142 · 14](periods/Lean/Example.lean#L1142) | [L1481 · 10](periods/Rocq/Example.v#L1481) | [L1560 · 10](periods/Isabelle/Example.thy#L1560) | [`FIVE_PERIOD_SPECTRUM` · L93 · 8](periods/HOLLight/Example.ml#L93) |
| `mod_five_cycle_counts` | [L1161 · 1](periods/Lean/Example.lean#L1161) | [L1497 · 1](periods/Rocq/Example.v#L1497) | [L1576 · 1](periods/Isabelle/Example.thy#L1576) | [`FIVE_CYCLE_COUNTS` · L132 · 2](periods/HOLLight/Example.ml#L132) |
| `block_return_test` | [L1164 · 9](periods/Lean/Example.lean#L1164) | [L1500 · 12](periods/Rocq/Example.v#L1500) | [L1579 · 11](periods/Isabelle/Example.thy#L1579) | [`PERIOD_BLOCK_RETURN_TEST` · L2798 · 2](periods/HOLLight/Example.ml#L2798) |
| `lift_return_equivalence` | [L1176 · 9](periods/Lean/Example.lean#L1176) | [L1516 · 11](periods/Rocq/Example.v#L1516) | [L1594 · 13](periods/Isabelle/Example.thy#L1594) | [`PERIOD_LIFT_RETURN_EQUIVALENCE` · L2888 · 1](periods/HOLLight/Example.ml#L2888) |
| `full_lift_step` | [L1188 · 13](periods/Lean/Example.lean#L1188) | [L1531 · 12](periods/Rocq/Example.v#L1531) | [L1611 · 22](periods/Isabelle/Example.thy#L1611) | [`PERIOD_FULL_LIFT_STEP` · L2902 · 23](periods/HOLLight/Example.ml#L2902) |
| `full_lift_tower` | [L1204 · 10](periods/Lean/Example.lean#L1204) | [L1547 · 11](periods/Rocq/Example.v#L1547) | [L1638 · 13](periods/Isabelle/Example.thy#L1638) | [`PERIOD_FULL_LIFT_TOWER` · L2929 · 6](periods/HOLLight/Example.ml#L2929) |
| `pisano_nine` | [L1217 · 1](periods/Lean/Example.lean#L1217) | [L1562 · 1](periods/Rocq/Example.v#L1562) | [L1656 · 1](periods/Isabelle/Example.thy#L1656) | [`PERIOD_PISANO_NINE` · L1087 · 1](periods/HOLLight/Example.ml#L1087) |
| `pisano_twenty_seven` | [L1218 · 1](periods/Lean/Example.lean#L1218) | [L1564 · 1](periods/Rocq/Example.v#L1564) | [L1657 · 1](periods/Isabelle/Example.thy#L1657) | [`PERIOD_PISANO_TWENTY_SEVEN` · L1090 · 1](periods/HOLLight/Example.ml#L1090) |
| `pisano_two_powers` | [L1220 · 6](periods/Lean/Example.lean#L1220) | [L1567 · 7](periods/Rocq/Example.v#L1567) | [L1659 · 8](periods/Isabelle/Example.thy#L1659) | [`PERIOD_PISANO_TWO_POWERS` · L2952 · 1](periods/HOLLight/Example.ml#L2952) |
| `pisano_three_powers` | [L1227 · 6](periods/Lean/Example.lean#L1227) | [L1576 · 7](periods/Rocq/Example.v#L1576) | [L1669 · 8](periods/Isabelle/Example.thy#L1669) | [`PERIOD_PISANO_THREE_POWERS` · L2956 · 1](periods/HOLLight/Example.ml#L2956) |
| `pisano_five_powers` | [L1234 · 6](periods/Lean/Example.lean#L1234) | [L1585 · 7](periods/Rocq/Example.v#L1585) | [L1679 · 8](periods/Isabelle/Example.thy#L1679) | [`PERIOD_PISANO_FIVE_POWERS` · L2960 · 1](periods/HOLLight/Example.ml#L2960) |
| `pisano_ten_thousand` | [L1241 · 2](periods/Lean/Example.lean#L1241) | [L1594 · 1](periods/Rocq/Example.v#L1594) | [L1689 · 2](periods/Isabelle/Example.thy#L1689) | [`PERIOD_PISANO_TEN_THOUSAND` · L1105 · 5](periods/HOLLight/Example.ml#L1105) |
| `decimal_power_exact` | [L1244 · 4](periods/Lean/Example.lean#L1244) | [L1597 · 4](periods/Rocq/Example.v#L1597) | [L1693 · 5](periods/Isabelle/Example.thy#L1693) | [`PERIOD_DECIMAL_POWER_EXACT` · L2964 · 3](periods/HOLLight/Example.ml#L2964) |
| `fib_sequence_shift_iff` | [L1249 · 9](periods/Lean/Example.lean#L1249) | [L1603 · 9](periods/Rocq/Example.v#L1603) | [L1699 · 13](periods/Isabelle/Example.thy#L1699) | [`PERIOD_FIB_SEQUENCE_SHIFT_IFF` · L1331 · 2](periods/HOLLight/Example.ml#L1331) |
| `decimal_width_exact` | [L1266 · 6](periods/Lean/Example.lean#L1266) | [L1618 · 7](periods/Rocq/Example.v#L1618) | [L1719 · 9](periods/Isabelle/Example.thy#L1719) | [`PERIOD_DECIMAL_WIDTH_EXACT` · L2973 · 5](periods/HOLLight/Example.ml#L2973) |
| `decimal_digit_shift` | [L1273 · 2](periods/Lean/Example.lean#L1273) | [L1627 · 1](periods/Rocq/Example.v#L1627) | [L1730 · 1](periods/Isabelle/Example.thy#L1730) | [`PERIOD_DECIMAL_DIGIT_SHIFT` · L2981 · 1](periods/HOLLight/Example.ml#L2981) |
| `seed_block_return_test` | [L1278 · 11](periods/Lean/Example.lean#L1278) | [L1631 · 13](periods/Rocq/Example.v#L1631) | [L1734 · 9](periods/Isabelle/Example.thy#L1734) | [`PERIOD_SEED_BLOCK_RETURN_TEST` · L2789 · 5](periods/HOLLight/Example.ml#L2789) |
| `seed_lift_return_equivalence` | [L1292 · 11](periods/Lean/Example.lean#L1292) | [L1648 · 12](periods/Rocq/Example.v#L1648) | [L1747 · 18](periods/Isabelle/Example.thy#L1747) | [`PERIOD_SEED_LIFT_RETURN_EQUIVALENCE` · L2869 · 15](periods/HOLLight/Example.ml#L2869) |
| `seed_return_tower` | [L1306 · 9](periods/Lean/Example.lean#L1306) | [L1664 · 9](periods/Rocq/Example.v#L1664) | [L1769 · 11](periods/Isabelle/Example.thy#L1769) | [`PERIOD_SEED_RETURN_TOWER` · L2893 · 5](periods/HOLLight/Example.ml#L2893) |
| `lucas_fivefold_period` | [L1318 · 8](periods/Lean/Example.lean#L1318) | [L1677 · 7](periods/Rocq/Example.v#L1677) | [L1784 · 13](periods/Isabelle/Example.thy#L1784) | [`PERIOD_LUCAS_FIVEFOLD_PERIOD` · L1750 · 4](periods/HOLLight/Example.ml#L1750) |
| `lucas_five_powers` | [L1331 · 14](periods/Lean/Example.lean#L1331) | [L1687 · 15](periods/Rocq/Example.v#L1687) | [L1801 · 21](periods/Isabelle/Example.thy#L1801) | [`PERIOD_LUCAS_FIVE_POWERS` · L2990 · 4](periods/HOLLight/Example.ml#L2990) |
| `lucas_decimal_power_exact` | [L1347 · 13](periods/Lean/Example.lean#L1347) | [L1704 · 18](periods/Rocq/Example.v#L1704) | [L1824 · 19](periods/Isabelle/Example.thy#L1824) | [`PERIOD_LUCAS_DECIMAL_POWER_EXACT` · L2997 · 5](periods/HOLLight/Example.ml#L2997) |
| `seed_sequence_shift_iff` | [L1363 · 9](periods/Lean/Example.lean#L1363) | [L1726 · 8](periods/Rocq/Example.v#L1726) | [L1847 · 14](periods/Isabelle/Example.thy#L1847) | [`PERIOD_SEED_SEQUENCE_SHIFT_IFF` · L1321 · 6](periods/HOLLight/Example.ml#L1321) |
| `lucas_decimal_width_exact` | [L1374 · 10](periods/Lean/Example.lean#L1374) | [L1737 · 10](periods/Rocq/Example.v#L1737) | [L1864 · 16](periods/Isabelle/Example.thy#L1864) | [`PERIOD_LUCAS_DECIMAL_WIDTH_EXACT` · L3005 · 9](periods/HOLLight/Example.ml#L3005) |
| `lucas_decimal_shift` | [L1386 · 2](periods/Lean/Example.lean#L1386) | [L1749 · 1](periods/Rocq/Example.v#L1749) | [L1882 · 1](periods/Isabelle/Example.thy#L1882) | [`PERIOD_LUCAS_DECIMAL_SHIFT` · L3017 · 1](periods/HOLLight/Example.ml#L3017) |
| `return_gcd_test` | [L1395 · 9](periods/Lean/Example.lean#L1395) | [L1763 · 9](periods/Rocq/Example.v#L1763) | [L1894 · 6](periods/Isabelle/Example.thy#L1894) | [`PERIOD_FIB_RETURN_GCD` · L1355 · 1](periods/HOLLight/Example.ml#L1355) |
| `return_gcd_positive` | [L1405 · 2](periods/Lean/Example.lean#L1405) | [L1774 · 4](periods/Rocq/Example.v#L1774) | [L1902 · 1](periods/Isabelle/Example.thy#L1902) | [`PERIOD_FIB_GCD_POSITIVE` · L1359 · 2](periods/HOLLight/Example.ml#L1359) |
| `power_depth_test` | [L1412 · 26](periods/Lean/Example.lean#L1412) | [L1783 · 14](periods/Rocq/Example.v#L1783) | [L1909 · 28](periods/Isabelle/Example.thy#L1909) | [`PERIOD_POWER_DEPTH_TEST` · L3023 · 1](periods/HOLLight/Example.ml#L3023) |
| `tower_retention_test` | [L1444 · 8](periods/Lean/Example.lean#L1444) | [L1802 · 7](periods/Rocq/Example.v#L1802) | [L1943 · 13](periods/Isabelle/Example.thy#L1943) | [`PERIOD_TOWER_RETENTION_TEST` · L3030 · 7](periods/HOLLight/Example.ml#L3030) |
| `tower_period_from_cutoff` | [L1454 · 12](periods/Lean/Example.lean#L1454) | [L1812 · 16](periods/Rocq/Example.v#L1812) | [L1960 · 19](periods/Isabelle/Example.thy#L1960) | [`PERIOD_TOWER_PERIOD_FROM_CUTOFF` · L3041 · 18](periods/HOLLight/Example.ml#L3041) |
| `prime_tower_period` | [L1469 · 8](periods/Lean/Example.lean#L1469) | [L1832 · 8](periods/Rocq/Example.v#L1832) | [L1984 · 8](periods/Isabelle/Example.thy#L1984) | [`PERIOD_PRIME_TOWER_PERIOD` · L3070 · 5](periods/HOLLight/Example.ml#L3070) |
| `retention_cutoff_unique` | [L1480 · 2](periods/Lean/Example.lean#L1480) | [L1844 · 1](periods/Rocq/Example.v#L1844) | [L1996 · 1](periods/Isabelle/Example.thy#L1996) | [`PERIOD_RETENTION_CUTOFF_UNIQUE` · L3064 · 1](periods/HOLLight/Example.ml#L3064) |
| `prime_power_tail` | [L1484 · 4](periods/Lean/Example.lean#L1484) | [L1848 · 4](periods/Rocq/Example.v#L1848) | [L2001 · 5](periods/Isabelle/Example.thy#L2001) | [`PERIOD_PRIME_POWER_TAIL` · L3079 · 4](periods/HOLLight/Example.ml#L3079) |
| `delayed_doubling_certificate` | [L1490 · 1](periods/Lean/Example.lean#L1490) | [L1855 · 1](periods/Rocq/Example.v#L1855) | [L2010 · 17](periods/Isabelle/Example.thy#L2010) | [`PERIOD_DELAYED_DOUBLING_CERTIFICATE` · L3087 · 4](periods/HOLLight/Example.ml#L3087) |
| `delayed_doubling_example` | [L1492 · 3](periods/Lean/Example.lean#L1492) | [L1858 · 6](periods/Rocq/Example.v#L1858) | [L2029 · 5](periods/Isabelle/Example.thy#L2029) | [`PERIOD_DELAYED_DOUBLING_EXAMPLE` · L3094 · 2](periods/HOLLight/Example.ml#L3094) |
| `seed_return_gcd` | [L1496 · 5](periods/Lean/Example.lean#L1496) | [L1866 · 6](periods/Rocq/Example.v#L1866) | [L2036 · 4](periods/Isabelle/Example.thy#L2036) | [`PERIOD_RETURNS_GCD_INDEX` · L271 · 3](periods/HOLLight/Example.ml#L271) |
| `return_gcd_index_divides` | [L1503 · 4](periods/Lean/Example.lean#L1503) | [L1875 · 4](periods/Rocq/Example.v#L1875) | [L2044 · 6](periods/Isabelle/Example.thy#L2044) | [`PERIOD_FIB_GCD_INDEX_DIVIDES` · L1364 · 2](periods/HOLLight/Example.ml#L1364) |
| `return_gcd_strong` | [L1508 · 14](periods/Lean/Example.lean#L1508) | [L1881 · 12](periods/Rocq/Example.v#L1881) | [L2054 · 17](periods/Isabelle/Example.thy#L2054) | [`PERIOD_FIB_GCD_STRONG` · L1369 · 1](periods/HOLLight/Example.ml#L1369) |
| `odd_return_gcd` | [L1523 · 11](periods/Lean/Example.lean#L1523) | [L1895 · 15](periods/Rocq/Example.v#L1895) | [L2073 · 21](periods/Isabelle/Example.thy#L2073) | [`PERIOD_ODD_RETURN_GCD` · L1929 · 5](periods/HOLLight/Example.ml#L1929) |
| `divisor_cover_period_test` | [L1537 · 13](periods/Lean/Example.lean#L1537) | [L1912 · 12](periods/Rocq/Example.v#L1912) | [L2096 · 15](periods/Isabelle/Example.thy#L2096) | [`PERIOD_DIVISOR_COVER_PERIOD_TEST` · L3100 · 13](periods/HOLLight/Example.ml#L3100) |
| `prime_index_period_test` | [L1555 · 12](periods/Lean/Example.lean#L1555) | [L1948 · 9](periods/Rocq/Example.v#L1948) | [L2138 · 21](periods/Isabelle/Example.thy#L2138) | [`PERIOD_EXACT_PRIME_CUTS` · L415 · 19](periods/HOLLight/Example.ml#L415) |
| `inverse_period_sieve` | [L1569 · 2](periods/Lean/Example.lean#L1569) | [L1960 · 5](periods/Rocq/Example.v#L1960) | [L2163 · 1](periods/Isabelle/Example.thy#L2163) | [`PERIOD_FIB_INVERSE_SIEVE` · L1373 · 1](periods/HOLLight/Example.ml#L1373) |
| `period_modulus_interval` | [L1573 · 2](periods/Lean/Example.lean#L1573) | [L1969 · 1](periods/Rocq/Example.v#L1969) | [L2168 · 1](periods/Isabelle/Example.thy#L2168) | [`PERIOD_FIB_MODULUS_INTERVAL` · L1378 · 1](periods/HOLLight/Example.ml#L1378) |
| `maximal_period_modulus` | [L1577 · 3](periods/Lean/Example.lean#L1577) | [L1973 · 4](periods/Rocq/Example.v#L1973) | [L2173 · 5](periods/Isabelle/Example.thy#L2173) | [`PERIOD_FIB_MAXIMAL_MODULUS` · L1382 · 4](periods/HOLLight/Example.ml#L1382) |
| `realizable_period_test` | [L1582 · 9](periods/Lean/Example.lean#L1582) | [L1980 · 10](periods/Rocq/Example.v#L1980) | [L2182 · 23](periods/Isabelle/Example.thy#L2182) | [`PERIOD_FIB_REALIZABLE_TEST` · L1389 · 4](periods/HOLLight/Example.ml#L1389) |
| `period_24_seed_test` | [L1594 · 10](periods/Lean/Example.lean#L1594) | [L1994 · 16](periods/Rocq/Example.v#L1994) | [L2210 · 8](periods/Isabelle/Example.thy#L2210) | [`PERIOD_EXACT_24_SEED_TEST` · L1397 · 1](periods/HOLLight/Example.ml#L1397) |
| `period_24_divisors` | [L1606 · 3](periods/Lean/Example.lean#L1606) | [L2013 · 4](periods/Rocq/Example.v#L2013) | [L2222 · 5](periods/Isabelle/Example.thy#L2222) | [`FIB_EXACT_24_DIVISORS` · L237 · 2](periods/HOLLight/Example.ml#L237) |
| `period_24_classification` | [L1611 · 8](periods/Lean/Example.lean#L1611) | [L2020 · 8](periods/Rocq/Example.v#L2020) | [L2231 · 7](periods/Isabelle/Example.thy#L2231) | [`FIB_EXACT_24_MODULI` · L256 · 3](periods/HOLLight/Example.ml#L256) |
| `odd_period_pairs` | [L1621 · 16](periods/Lean/Example.lean#L1621) | [L2031 · 11](periods/Rocq/Example.v#L2031) | [L2242 · 24](periods/Isabelle/Example.thy#L2242) | [`PERIOD_ODD_PERIOD_PAIRS` · L1957 · 9](periods/HOLLight/Example.ml#L1957) |
| `lucas_half_trace` | [L1654 · 4](periods/Lean/Example.lean#L1654) | [L2058 · 1](periods/Rocq/Example.v#L2058) | [L2289 · 1](periods/Isabelle/Example.thy#L2289) | [`PERIOD_LUCAS_HALF_TRACE` · L1844 · 3](periods/HOLLight/Example.ml#L1844) |
| `doubling_coordinates` | [L1660 · 3](periods/Lean/Example.lean#L1660) | [L2061 · 10](periods/Rocq/Example.v#L2061) | [L2292 · 11](periods/Isabelle/Example.thy#L2292) | [`PERIOD_DOUBLING_COORDINATES` · L1850 · 5](periods/HOLLight/Example.ml#L1850) |
| `return_gcd_four_mul` | [L1678 · 14](periods/Lean/Example.lean#L1678) | [L2091 · 10](periods/Rocq/Example.v#L2091) | [L2332 · 8](periods/Isabelle/Example.thy#L2332) | [`PERIOD_RETURN_GCD_FOUR_MUL` · L1705 · 3](periods/HOLLight/Example.ml#L1705) |
| `return_gcd_four_plus_two` | [L1693 · 18](periods/Lean/Example.lean#L1693) | [L2103 · 11](periods/Rocq/Example.v#L2103) | [L2342 · 12](periods/Isabelle/Example.thy#L2342) | [`PERIOD_RETURN_GCD_FOUR_PLUS_TWO` · L1711 · 2](periods/HOLLight/Example.ml#L1711) |
| `return_gcd_closed_form` | [L1718 · 14](periods/Lean/Example.lean#L1718) | [L2121 · 12](periods/Rocq/Example.v#L2121) | [L2360 · 20](periods/Isabelle/Example.thy#L2360) | [`PERIOD_RETURN_GCD_CLOSED_FORM` · L1941 · 9](periods/HOLLight/Example.ml#L1941) |
| `half_index_return_test` | [L1733 · 2](periods/Lean/Example.lean#L1733) | [L2135 · 1](periods/Rocq/Example.v#L2135) | [L2382 · 1](periods/Isabelle/Example.thy#L2382) | [`PERIOD_HALF_INDEX_RETURN_TEST` · L1953 · 1](periods/HOLLight/Example.ml#L1953) |
| `first_half_period_test` | [L1736 · 8](periods/Lean/Example.lean#L1736) | [L2138 · 7](periods/Rocq/Example.v#L2138) | [L2385 · 18](periods/Isabelle/Example.thy#L2385) | [`PERIOD_FIRST_HALF_PERIOD_TEST` · L1978 · 4](periods/HOLLight/Example.ml#L1978) |
| `fibonacci_half_exact_period` | [L1760 · 25](periods/Lean/Example.lean#L1760) | [L2154 · 22](periods/Rocq/Example.v#L2154) | [L2414 · 31](periods/Isabelle/Example.thy#L2414) | [`PERIOD_FIBONACCI_HALF_EXACT_PERIOD` · L2028 · 12](periods/HOLLight/Example.ml#L2028) |
| `lucas_half_exact_period` | [L1787 · 16](periods/Lean/Example.lean#L1787) | [L2179 · 10](periods/Rocq/Example.v#L2179) | [L2449 · 16](periods/Isabelle/Example.thy#L2449) | [`PERIOD_LUCAS_HALF_EXACT_PERIOD` · L2004 · 7](periods/HOLLight/Example.ml#L2004) |
| `fibonacci_period_spectrum` | [L1805 · 28](periods/Lean/Example.lean#L1805) | [L2192 · 24](periods/Rocq/Example.v#L2192) | [L2469 · 54](periods/Isabelle/Example.thy#L2469) | [`PERIOD_FIBONACCI_PERIOD_SPECTRUM` · L2067 · 12](periods/HOLLight/Example.ml#L2067) |
| `lucas_return_off_four` | [L1834 · 8](periods/Lean/Example.lean#L1834) | [L2219 · 10](periods/Rocq/Example.v#L2219) | [L2526 · 14](periods/Isabelle/Example.thy#L2526) | [`PERIOD_LUCAS_RETURN_OFF_FOUR` · L1493 · 6](periods/HOLLight/Example.ml#L1493) |
| `lucas_four_step_coordinates` | [L1844 · 13](periods/Lean/Example.lean#L1844) | [L2232 · 8](periods/Rocq/Example.v#L2232) | [L2544 · 12](periods/Isabelle/Example.thy#L2544) | [`PERIOD_LUCAS_FOUR_STEP_COORDINATES` · L1859 · 5](periods/HOLLight/Example.ml#L1859) |
| `lucas_return_at_four` | [L1860 · 11](periods/Lean/Example.lean#L1860) | [L2243 · 12](periods/Rocq/Example.v#L2243) | [L2559 · 9](periods/Isabelle/Example.thy#L2559) | [`PERIOD_LUCAS_RETURN_AT_FOUR` · L1716 · 2](periods/HOLLight/Example.ml#L1716) |
| `lucas_return_factor_test` | [L1875 · 7](periods/Lean/Example.lean#L1875) | [L2259 · 6](periods/Rocq/Example.v#L2259) | [L2572 · 10](periods/Isabelle/Example.thy#L2572) | [`PERIOD_LUCAS_RETURN_FACTOR_TEST` · L1724 · 4](periods/HOLLight/Example.ml#L1724) |
| `lucas_fivefold_return_iff` | [L1884 · 6](periods/Lean/Example.lean#L1884) | [L2267 · 9](periods/Rocq/Example.v#L2267) | [L2586 · 14](periods/Isabelle/Example.thy#L2586) | [`PERIOD_LUCAS_FIVEFOLD_RETURN_IFF` · L1731 · 5](periods/HOLLight/Example.ml#L1731) |
| `lucas_fivefold_period_formula` | [L1892 · 3](periods/Lean/Example.lean#L1892) | [L2279 · 7](periods/Rocq/Example.v#L2279) | [L2604 · 6](periods/Isabelle/Example.thy#L2604) | [`PERIOD_LUCAS_FIVEFOLD_PERIOD_FORMULA` · L1739 · 3](periods/HOLLight/Example.ml#L1739) |
| `lucas_period_off_four` | [L1897 · 17](periods/Lean/Example.lean#L1897) | [L2289 · 14](periods/Rocq/Example.v#L2289) | [L2614 · 25](periods/Isabelle/Example.thy#L2614) | [`PERIOD_LUCAS_PERIOD_OFF_FOUR` · L1590 · 4](periods/HOLLight/Example.ml#L1590) |
| `lucas_inverse_period_sieve` | [L1916 · 2](periods/Lean/Example.lean#L1916) | [L2306 · 5](periods/Rocq/Example.v#L2306) | [L2643 · 1](periods/Isabelle/Example.thy#L2643) | [`PERIOD_LUCAS_INVERSE_PERIOD_SIEVE` · L1745 · 1](periods/HOLLight/Example.ml#L1745) |
| `lucas_fourfold_witness` | [L1921 · 6](periods/Lean/Example.lean#L1921) | [L2315 · 9](periods/Rocq/Example.v#L2315) | [L2648 · 7](periods/Isabelle/Example.thy#L2648) | [`PERIOD_LUCAS_FOURFOLD_WITNESS` · L2082 · 5](periods/HOLLight/Example.ml#L2082) |
| `lucas_period_spectrum` | [L1929 · 19](periods/Lean/Example.lean#L1929) | [L2326 · 17](periods/Rocq/Example.v#L2326) | [L2659 · 25](periods/Isabelle/Example.thy#L2659) | [`PERIOD_LUCAS_PERIOD_SPECTRUM` · L2090 · 17](periods/HOLLight/Example.ml#L2090) |
| `lucas_period_24_divisors` | [L1950 · 4](periods/Lean/Example.lean#L1950) | [L2346 · 5](periods/Rocq/Example.v#L2346) | [L2687 · 7](periods/Isabelle/Example.thy#L2687) | [`LUCAS_EXACT_24_DIVISORS` · L231 · 2](periods/HOLLight/Example.ml#L231) |
| `lucas_period_24_classification` | [L1957 · 6](periods/Lean/Example.lean#L1957) | [L2354 · 9](periods/Rocq/Example.v#L2354) | [L2698 · 31](periods/Isabelle/Example.thy#L2698) | [`LUCAS_EXACT_24_MODULI` · L263 · 3](periods/HOLLight/Example.ml#L263) |
| `seed_content_orbit` | [L1968 · 6](periods/Lean/Example.lean#L1968) | [L2367 · 5](periods/Rocq/Example.v#L2367) | [L2735 · 8](periods/Isabelle/Example.thy#L2735) | [`PERIOD_SEED_CONTENT_ORBIT` · L1198 · 1](periods/HOLLight/Example.ml#L1198) |
| `seed_return_four_plus_two` | [L2016 · 18](periods/Lean/Example.lean#L2016) | [L2414 · 11](periods/Rocq/Example.v#L2414) | [L2783 · 13](periods/Isabelle/Example.thy#L2783) | [`PERIOD_SEED_RETURN_FOUR_PLUS_TWO` · L1454 · 1](periods/HOLLight/Example.ml#L1454) |
| `seed_return_four_mul` | [L2036 · 17](periods/Lean/Example.lean#L2036) | [L2428 · 11](periods/Rocq/Example.v#L2428) | [L2799 · 15](periods/Isabelle/Example.thy#L2799) | [`PERIOD_SEED_RETURN_FOUR_MUL` · L1476 · 1](periods/HOLLight/Example.ml#L1476) |
| `seed_weight_divides` | [L2055 · 7](periods/Lean/Example.lean#L2055) | [L2442 · 6](periods/Rocq/Example.v#L2442) | [L2817 · 9](periods/Isabelle/Example.thy#L2817) | [`PERIOD_SEED_WEIGHT_BOUND` · L346 · 2](periods/HOLLight/Example.ml#L346) |
| `seed_weight_five_iff` | [L2063 · 5](periods/Lean/Example.lean#L2063) | [L2450 · 11](periods/Rocq/Example.v#L2450) | [L2828 · 7](periods/Isabelle/Example.thy#L2828) | [`PERIOD_SEED_WEIGHT_FIVE` · L351 · 4](periods/HOLLight/Example.ml#L351) |
| `primitive_seed_weight` | [L2069 · 6](periods/Lean/Example.lean#L2069) | [L2463 · 7](periods/Rocq/Example.v#L2463) | [L2837 · 5](periods/Isabelle/Example.thy#L2837) | [`PERIOD_PRIMITIVE_WEIGHT` · L358 · 12](periods/HOLLight/Example.ml#L358) |
| `seed_period_24_divisors` | [L2077 · 3](periods/Lean/Example.lean#L2077) | [L2473 · 5](periods/Rocq/Example.v#L2473) | [L2846 · 7](periods/Isabelle/Example.thy#L2846) | [`PERIOD_EXACT_24_ALL` · L337 · 3](periods/HOLLight/Example.ml#L337) |
| `seed_period_24_largest` | [L2082 · 6](periods/Lean/Example.lean#L2082) | [L2482 · 10](periods/Rocq/Example.v#L2482) | [L2857 · 8](periods/Isabelle/Example.thy#L2857) | [`PERIOD_LARGEST_24_MODULUS` · L390 · 6](periods/HOLLight/Example.ml#L390) |
| `primitive_even_returns` | [L2092 · 10](periods/Lean/Example.lean#L2092) | [L2496 · 7](periods/Rocq/Example.v#L2496) | [L2870 · 13](periods/Isabelle/Example.thy#L2870) | [`PERIOD_PRIMITIVE_EVEN_RETURNS` · L1483 · 7](periods/HOLLight/Example.ml#L1483) |
| `fourfold_period_from_even_returns` | [L2104 · 20](periods/Lean/Example.lean#L2104) | [L2506 · 17](periods/Rocq/Example.v#L2506) | [L2887 · 21](periods/Isabelle/Example.thy#L2887) | [`PERIOD_FOURFOLD_PERIOD_FROM_EVEN_RETURNS` · L1911 · 1](periods/HOLLight/Example.ml#L1911) |
| `primitive_fourfold_period` | [L2127 · 2](periods/Lean/Example.lean#L2127) | [L2527 · 1](periods/Rocq/Example.v#L2527) | [L2912 · 1](periods/Isabelle/Example.thy#L2912) | [`PERIOD_PRIMITIVE_FOURFOLD_PERIOD` · L1916 · 1](periods/HOLLight/Example.ml#L1916) |
| `orbit_stride` | [L2135 · 4](periods/Lean/Example.lean#L2135) | [L2534 · 4](periods/Rocq/Example.v#L2534) | [L2920 · 7](periods/Isabelle/Example.thy#L2920) | [`PERIOD_ORBIT_STRIDE` · L890 · 1](periods/HOLLight/Example.ml#L890) |
| `sampled_return_times` | [L2141 · 4](periods/Lean/Example.lean#L2141) | [L2541 · 1](periods/Rocq/Example.v#L2541) | [L2929 · 1](periods/Isabelle/Example.thy#L2929) | [`PERIOD_SAMPLED_RETURNS` · L909 · 1](periods/HOLLight/Example.ml#L909) |
| `sampled_period_formula` | [L2147 · 9](periods/Lean/Example.lean#L2147) | [L2551 · 7](periods/Rocq/Example.v#L2551) | [L2934 · 8](periods/Isabelle/Example.thy#L2934) | [`PERIOD_SAMPLED_FORMULA` · L916 · 6](periods/HOLLight/Example.ml#L916) |
| `sampled_period_spectrum` | [L2158 · 9](periods/Lean/Example.lean#L2158) | [L2561 · 10](periods/Rocq/Example.v#L2561) | [L2946 · 12](periods/Isabelle/Example.thy#L2946) | [`PERIOD_SAMPLED_SPECTRUM` · L925 · 8](periods/HOLLight/Example.ml#L925) |
| `primitive_reference_return` | [L2172 · 9](periods/Lean/Example.lean#L2172) | [L2577 · 9](periods/Rocq/Example.v#L2577) | [L2965 · 11](periods/Isabelle/Example.thy#L2965) | [`PERIOD_PRIMITIVE_REFERENCE_RETURN` · L1502 · 6](periods/HOLLight/Example.ml#L1502) |
| `primitive_period_bounds` | [L2183 · 3](periods/Lean/Example.lean#L2183) | [L2589 · 5](periods/Rocq/Example.v#L2589) | [L2980 · 8](periods/Isabelle/Example.thy#L2980) | [`PERIOD_PRIMITIVE_PERIOD_BOUNDS` · L1511 · 4](periods/HOLLight/Example.ml#L1511) |
| `primitive_period_dichotomy` | [L2189 · 16](periods/Lean/Example.lean#L2189) | [L2598 · 17](periods/Rocq/Example.v#L2598) | [L2993 · 25](periods/Isabelle/Example.thy#L2993) | [`PERIOD_PRIMITIVE_PERIOD_DICHOTOMY` · L1523 · 13](periods/HOLLight/Example.ml#L1523) |
| `primitive_midpoint_period` | [L2212 · 15](periods/Lean/Example.lean#L2212) | [L2622 · 14](periods/Rocq/Example.v#L2622) | [L3026 · 27](periods/Isabelle/Example.thy#L3026) | [`PERIOD_PRIMITIVE_MIDPOINT_PERIOD` · L1543 · 13](periods/HOLLight/Example.ml#L1543) |
| `normalized_midpoint_period` | [L2230 · 15](periods/Lean/Example.lean#L2230) | [L2640 · 16](periods/Rocq/Example.v#L2640) | [L3057 · 11](periods/Isabelle/Example.thy#L3057) | [`PERIOD_NORMALIZED_MIDPOINT_PERIOD` · L1567 · 13](periods/HOLLight/Example.ml#L1567) |
| `reference_period_off_four` | [L2248 · 5](periods/Lean/Example.lean#L2248) | [L2660 · 1](periods/Rocq/Example.v#L2660) | [L3073 · 1](periods/Isabelle/Example.thy#L3073) | [`PERIOD_REFERENCE_PERIOD_OFF_FOUR` · L1597 · 1](periods/HOLLight/Example.ml#L1597) |
| `primitive_period_candidates` | [L2255 · 10](periods/Lean/Example.lean#L2255) | [L2664 · 11](periods/Rocq/Example.v#L2664) | [L3078 · 18](periods/Isabelle/Example.thy#L3078) | [`PERIOD_PRIMITIVE_PERIOD_CANDIDATES` · L1612 · 9](periods/HOLLight/Example.ml#L1612) |
| `primitive_odd_period_test` | [L2268 · 16](periods/Lean/Example.lean#L2268) | [L2679 · 24](periods/Rocq/Example.v#L2679) | [L3101 · 30](periods/Isabelle/Example.thy#L3101) | [`PERIOD_PRIMITIVE_ODD_PERIOD_TEST` · L1625 · 16](periods/HOLLight/Example.ml#L1625) |
| `midpoint_eleven_family` | [L2287 · 6](periods/Lean/Example.lean#L2287) | [L2707 · 11](periods/Rocq/Example.v#L2707) | [L3136 · 6](periods/Isabelle/Example.thy#L3136) | [`PERIOD_MIDPOINT_ELEVEN_FAMILY` · L1649 · 5](periods/HOLLight/Example.ml#L1649) |
| `seed_return_displacements` | [L2298 · 12](periods/Lean/Example.lean#L2298) | [L2723 · 12](periods/Rocq/Example.v#L2723) | [L3149 · 13](periods/Isabelle/Example.thy#L3149) | [`PERIOD_SEED_RETURN_DISPLACEMENTS` · L3118 · 10](periods/HOLLight/Example.ml#L3118) |
| `odd_displacement_determinant` | [L2313 · 18](periods/Lean/Example.lean#L2313) | [L2739 · 8](periods/Rocq/Example.v#L2739) | [L3165 · 8](periods/Isabelle/Example.thy#L3165) | [`PERIOD_ODD_DISPLACEMENT_DETERMINANT` · L3136 · 10](periods/HOLLight/Example.ml#L3136) |
| `odd_primitive_return_moduli` | [L2406 · 17](periods/Lean/Example.lean#L2406) | [L2805 · 13](periods/Rocq/Example.v#L2805) | [L3250 · 19](periods/Isabelle/Example.thy#L3250) | [`PERIOD_ODD_PRIMITIVE_RETURN_MODULI` · L3228 · 8](periods/HOLLight/Example.ml#L3228) |
| `odd_primitive_factor_product` | [L2425 · 3](periods/Lean/Example.lean#L2425) | [L2821 · 1](periods/Rocq/Example.v#L2821) | [L3272 · 1](periods/Isabelle/Example.thy#L3272) | [`PERIOD_ODD_PRIMITIVE_FACTOR_PRODUCT` · L3194 · 2](periods/HOLLight/Example.ml#L3194) |
| `odd_primitive_factor_closed` | [L2430 · 4](periods/Lean/Example.lean#L2430) | [L2825 · 1](periods/Rocq/Example.v#L2825) | [L3276 · 1](periods/Isabelle/Example.thy#L3276) | [`PERIOD_ODD_PRIMITIVE_FACTOR_CLOSED` · L3150 · 2](periods/HOLLight/Example.ml#L3150) |
| `odd_primitive_exact_moduli` | [L2436 · 8](periods/Lean/Example.lean#L2436) | [L2829 · 9](periods/Rocq/Example.v#L2829) | [L3280 · 4](periods/Isabelle/Example.thy#L3280) | [`PERIOD_ODD_PRIMITIVE_EXACT_MODULI` · L3240 · 5](periods/HOLLight/Example.ml#L3240) |
| `odd_primitive_factor_increasing` | [L2463 · 8](periods/Lean/Example.lean#L2463) | [L2854 · 8](periods/Rocq/Example.v#L2854) | [L3305 · 7](periods/Isabelle/Example.thy#L3305) | [`PERIOD_ODD_PRIMITIVE_FACTOR_INCREASING` · L3261 · 5](periods/HOLLight/Example.ml#L3261) |
| `odd_maximum_exact_period` | [L2473 · 28](periods/Lean/Example.lean#L2473) | [L2865 · 24](periods/Rocq/Example.v#L2865) | [L3316 · 27](periods/Isabelle/Example.thy#L3316) | [`PERIOD_ODD_MAXIMUM_EXACT_PERIOD` · L3275 · 23](periods/HOLLight/Example.ml#L3275) |
| `no_seed_period_two` | [L2504 · 8](periods/Lean/Example.lean#L2504) | [L2893 · 7](periods/Rocq/Example.v#L2893) | [L3347 · 9](periods/Isabelle/Example.thy#L3347) | [`PERIOD_NO_SEED_PERIOD_TWO` · L1874 · 6](periods/HOLLight/Example.ml#L1874) |
| `primitive_period_spectrum` | [L2513 · 13](periods/Lean/Example.lean#L2513) | [L2902 · 11](periods/Rocq/Example.v#L2902) | [L3358 · 23](periods/Isabelle/Example.thy#L3358) | [`PERIOD_PRIMITIVE_PERIOD_SPECTRUM` · L3308 · 11](periods/HOLLight/Example.ml#L3308) |
| `all_seed_period_spectrum` | [L2528 · 9](periods/Lean/Example.lean#L2528) | [L2916 · 7](periods/Rocq/Example.v#L2916) | [L3384 · 10](periods/Isabelle/Example.thy#L3384) | [`PERIOD_ALL_SEED_PERIOD_SPECTRUM` · L3322 · 1](periods/HOLLight/Example.ml#L3322) |
| `primitive_period_nine_moduli` | [L2539 · 20](periods/Lean/Example.lean#L2539) | [L2926 · 18](periods/Rocq/Example.v#L2926) | [L3397 · 23](periods/Isabelle/Example.thy#L3397) | [`PERIOD_PRIMITIVE_PERIOD_NINE_MODULI` · L3326 · 17](periods/HOLLight/Example.ml#L3326) |
| `period_nine_witnesses` | [L2561 · 2](periods/Lean/Example.lean#L2561) | [L2947 · 1](periods/Rocq/Example.v#L2947) | [L3424 · 1](periods/Isabelle/Example.thy#L3424) | [`PERIOD_NINE_WITNESSES` · L3157 · 1](periods/HOLLight/Example.ml#L3157) |
| `shifted_multiple_count` | [L2582 · 16](periods/Lean/Example.lean#L2582) | [L2996 · 13](periods/Rocq/Example.v#L2996) | [L3445 · 10](periods/Isabelle/Example.thy#L3445) | [`PERIOD_SHIFTED_MULTIPLE_COUNT` · L3372 · 8](periods/HOLLight/Example.ml#L3372) |
| `shifted_grid_population` | [L2600 · 11](periods/Lean/Example.lean#L2600) | [L3012 · 9](periods/Rocq/Example.v#L3012) | [L3459 · 8](periods/Isabelle/Example.thy#L3459) | [`PERIOD_SHIFTED_GRID_POPULATION` · L3383 · 5](periods/HOLLight/Example.ml#L3383) |
| `return_population_four_plus_two` | [L2614 · 4](periods/Lean/Example.lean#L2614) | [L3036 · 10](periods/Rocq/Example.v#L3036) | [L3471 · 3](periods/Isabelle/Example.thy#L3471) | [`PERIOD_RETURN_POPULATION_FOUR_PLUS_TWO` · L3392 · 3](periods/HOLLight/Example.ml#L3392) |
| `return_population_four_mul` | [L2620 · 9](periods/Lean/Example.lean#L2620) | [L3049 · 9](periods/Rocq/Example.v#L3049) | [L3478 · 3](periods/Isabelle/Example.thy#L3478) | [`PERIOD_RETURN_POPULATION_FOUR_MUL` · L3398 · 3](periods/HOLLight/Example.ml#L3398) |
| `return_population_twenty_four` | [L2631 · 2](periods/Lean/Example.lean#L2631) | [L3061 · 1](periods/Rocq/Example.v#L3061) | [L3485 · 4](periods/Isabelle/Example.thy#L3485) | [`PERIOD_RETURN_POPULATION_TWENTY_FOUR` · L3404 · 2](periods/HOLLight/Example.ml#L3404) |
| `exact_population_twenty_four_balance` | [L2645 · 14](periods/Lean/Example.lean#L2645) | [L3079 · 15](periods/Rocq/Example.v#L3079) | [L3501 · 13](periods/Isabelle/Example.thy#L3501) | [`PERIOD_EXACT_POPULATION_TWENTY_FOUR_BALANCE` · L3413 · 10](periods/HOLLight/Example.ml#L3413) |
| `exact_population_twenty_four` | [L2662 · 7](periods/Lean/Example.lean#L2662) | [L3097 · 8](periods/Rocq/Example.v#L3097) | [L3519 · 7](periods/Isabelle/Example.thy#L3519) | [`PERIOD_EXACT_POPULATION_TWENTY_FOUR` · L3427 · 4](periods/HOLLight/Example.ml#L3427) |
| `population_mod_twenty_four` | [L2672 · 3](periods/Lean/Example.lean#L2672) | [L3109 · 1](periods/Rocq/Example.v#L3109) | [L3530 · 1](periods/Isabelle/Example.thy#L3530) | [`PERIOD_POPULATION_MOD_TWENTY_FOUR` · L3435 · 2](periods/HOLLight/Example.ml#L3435) |
| `seed_return_factor_test` | [L2683 · 2](periods/Lean/Example.lean#L2683) | [L3116 · 5](periods/Rocq/Example.v#L3116) | [L3538 · 1](periods/Isabelle/Example.thy#L3538) | [`PERIOD_RETURN_GCD` · L184 · 2](periods/HOLLight/Example.ml#L184) |
| `seed_return_factor_positive` | [L2687 · 8](periods/Lean/Example.lean#L2687) | [L3124 · 6](periods/Rocq/Example.v#L3124) | [L3541 · 5](periods/Isabelle/Example.thy#L3541) | [`PERIOD_FACTOR_POSITIVE` · L462 · 11](periods/HOLLight/Example.ml#L462) |
| `seed_prime_preimage` | [L2697 · 2](periods/Lean/Example.lean#L2697) | [L3133 · 1](periods/Rocq/Example.v#L3133) | [L3550 · 1](periods/Isabelle/Example.thy#L3550) | [`PERIOD_SEED_PRIME_PREIMAGE` · L438 · 3](periods/HOLLight/Example.ml#L438) |
| `seed_maximum_preimage` | [L2702 · 4](periods/Lean/Example.lean#L2702) | [L3138 · 7](periods/Rocq/Example.v#L3138) | [L3556 · 8](periods/Isabelle/Example.thy#L3556) | [`PERIOD_SEED_MAXIMUM_PREIMAGE` · L476 · 4](periods/HOLLight/Example.ml#L476) |
| `seed_preimage_exists` | [L2710 · 6](periods/Lean/Example.lean#L2710) | [L3149 · 7](periods/Rocq/Example.v#L3149) | [L3569 · 7](periods/Isabelle/Example.thy#L3569) | [`PERIOD_SEED_PREIMAGE_EXISTS` · L485 · 12](periods/HOLLight/Example.ml#L485) |
| `seed_preimage_sieve` | [L2724 · 13](periods/Lean/Example.lean#L2724) | [L3165 · 12](periods/Rocq/Example.v#L3165) | [L3586 · 22](periods/Isabelle/Example.thy#L3586) | [`PERIOD_SEED_PREIMAGE_SIEVE` · L511 · 12](periods/HOLLight/Example.ml#L511) |
| `seed_period_moduli_complete` | [L2744 · 9](periods/Lean/Example.lean#L2744) | [L3185 · 7](periods/Rocq/Example.v#L3185) | [L3617 · 10](periods/Isabelle/Example.thy#L3617) | [`PERIOD_SEED_MODULI_COMPLETE` · L534 · 9](periods/HOLLight/Example.ml#L534) |
| `seed_period_fifteen_examples` | [L2755 · 1](periods/Lean/Example.lean#L2755) | [L3195 · 1](periods/Rocq/Example.v#L3195) | [L3631 · 8](periods/Isabelle/Example.thy#L3631) | [`PERIOD_SEED_FIFTEEN_EXAMPLES` · L547 · 29](periods/HOLLight/Example.ml#L547) |
| `zero_seed_preimage` | [L2758 · 3](periods/Lean/Example.lean#L2758) | [L3199 · 4](periods/Rocq/Example.v#L3199) | [L3642 · 4](periods/Isabelle/Example.thy#L3642) | [`PERIOD_ZERO_SEED_PREIMAGE` · L577 · 6](periods/HOLLight/Example.ml#L577) |
| `seed_return_moduli_partition` | [L2763 · 15](periods/Lean/Example.lean#L2763) | [L3230 · 18](periods/Rocq/Example.v#L3230) | [L3656 · 23](periods/Isabelle/Example.thy#L3656) | [`PERIOD_MODULI_PARTITION` · L587 · 16](periods/HOLLight/Example.ml#L587) |
| `seed_modulus_count_sum` | [L2781 · 11](periods/Lean/Example.lean#L2781) | [L3252 · 1](periods/Rocq/Example.v#L3252) | [L3684 · 15](periods/Isabelle/Example.thy#L3684) | [`PERIOD_MODULUS_COUNT_SUM` · L608 · 11](periods/HOLLight/Example.ml#L608) |
| `seed_modulus_count_24_formula` | [L2804 · 11](periods/Lean/Example.lean#L2804) | [L3257 · 11](periods/Rocq/Example.v#L3257) | [L3704 · 7](periods/Isabelle/Example.thy#L3704) | [`PERIOD_MODULUS_COUNT_24_FORMULA` · L640 · 30](periods/HOLLight/Example.ml#L640) |
| `seed_modulus_count_twenty_four` | [L2820 · 9](periods/Lean/Example.lean#L2820) | [L3273 · 26](periods/Rocq/Example.v#L3273) | [L3717 · 18](periods/Isabelle/Example.thy#L3717) | [`PERIOD_MODULUS_COUNT_TWENTY_FOUR` · L672 · 22](periods/HOLLight/Example.ml#L672) |
| `odd_power_return_test` | [L2833 · 20](periods/Lean/Example.lean#L2833) | [L3315 · 21](periods/Rocq/Example.v#L3315) | [L3738 · 32](periods/Isabelle/Example.thy#L3738) | [`ODD_POWER_RETURN_TEST` · L704 · 25](periods/HOLLight/Example.ml#L704) |
| `odd_power_period_retained` | [L2856 · 3](periods/Lean/Example.lean#L2856) | [L3339 · 4](periods/Rocq/Example.v#L3339) | [L3774 · 5](periods/Isabelle/Example.thy#L3774) | [`ODD_POWER_PERIOD_RETAINED` · L750 · 6](periods/HOLLight/Example.ml#L750) |
| `wall_sun_sun_square_test` | [L2862 · 4](periods/Lean/Example.lean#L2862) | [L3347 · 6](periods/Rocq/Example.v#L3347) | [L3783 · 6](periods/Isabelle/Example.thy#L3783) | [`WALL_SUN_SUN_SQUARE_TEST` · L761 · 3](periods/HOLLight/Example.ml#L761) |
| `reference_return_difference` | [L2870 · 15](periods/Lean/Example.lean#L2870) | [L3356 · 14](periods/Rocq/Example.v#L3356) | [L3793 · 17](periods/Isabelle/Example.thy#L3793) | [`PERIOD_REFERENCE_RETURN_DIFFERENCE` · L1658 · 11](periods/HOLLight/Example.ml#L1658) |
| `sampled_reference_difference` | [L2889 · 12](periods/Lean/Example.lean#L2889) | [L3375 · 10](periods/Rocq/Example.v#L3375) | [L3816 · 6](periods/Isabelle/Example.thy#L3816) | [`PERIOD_SAMPLED_REFERENCE_DIFFERENCE` · L1674 · 3](periods/HOLLight/Example.ml#L1674) |
| `first_distinguishing_observation` | [L2904 · 13](periods/Lean/Example.lean#L2904) | [L3390 · 14](periods/Rocq/Example.v#L3390) | [L3828 · 11](periods/Isabelle/Example.thy#L3828) | [`PERIOD_FIRST_DISTINGUISHING_OBSERVATION` · L1682 · 12](periods/HOLLight/Example.ml#L1682) |
| `lucas_fivefold_period_by_residue` | [L2931 · 4](periods/Lean/Example.lean#L2931) | [L3426 · 4](periods/Rocq/Example.v#L3426) | [L3856 · 2](periods/Isabelle/Example.thy#L3856) | [`PERIOD_LUCAS_FIVEFOLD_PERIOD_BY_RESIDUE` · L1775 · 2](periods/HOLLight/Example.ml#L1775) |
| `lucas_eightfold_preimage` | [L2938 · 7](periods/Lean/Example.lean#L2938) | [L3437 · 7](periods/Rocq/Example.v#L3437) | [L3871 · 6](periods/Isabelle/Example.thy#L3871) | [`PERIOD_LUCAS_EIGHTFOLD_PREIMAGE` · L1797 · 9](periods/HOLLight/Example.ml#L1797) |
| `lucas_odd_quarter_preimage` | [L2947 · 8](periods/Lean/Example.lean#L2947) | [L3447 · 7](periods/Rocq/Example.v#L3447) | [L3881 · 6](periods/Isabelle/Example.thy#L3881) | [`PERIOD_LUCAS_ODD_QUARTER_PREIMAGE` · L1809 · 10](periods/HOLLight/Example.ml#L1809) |
| `lucas_eightfold_modulus_test` | [L2959 · 7](periods/Lean/Example.lean#L2959) | [L3458 · 7](periods/Rocq/Example.v#L3458) | [L3892 · 11](periods/Isabelle/Example.thy#L3892) | [`PERIOD_LUCAS_EIGHTFOLD_MODULUS_TEST` · L1823 · 7](periods/HOLLight/Example.ml#L1823) |
| `zero_shift_iff` | [L2968 · 11](periods/Lean/Example.lean#L2968) | [L3468 · 12](periods/Rocq/Example.v#L3468) | [L3907 · 19](periods/Isabelle/Example.thy#L3907) | [`PERIOD_ZERO_SHIFT_IFF` · L2152 · 5](periods/HOLLight/Example.ml#L2152) |
| `first_hit_zero_iff` | [L2981 · 14](periods/Lean/Example.lean#L2981) | [L3483 · 12](periods/Rocq/Example.v#L3483) | [L3930 · 17](periods/Isabelle/Example.thy#L3930) | [`PERIOD_FIRST_HIT_ZERO_IFF` · L2169 · 7](periods/HOLLight/Example.ml#L2169) |
| `zero_window_count` | [L3000 · 4](periods/Lean/Example.lean#L3000) | [L3500 · 7](periods/Rocq/Example.v#L3500) | [L3954 · 1](periods/Isabelle/Example.thy#L3954) | [`PERIOD_ZERO_WINDOW_COUNT` · L2270 · 8](periods/HOLLight/Example.ml#L2270) |
| `zero_cycle_count` | [L3006 · 3](periods/Lean/Example.lean#L3006) | [L3510 · 5](periods/Rocq/Example.v#L3510) | [L3959 · 6](periods/Isabelle/Example.thy#L3959) | [`PERIOD_ZERO_CYCLE_COUNT` · L2281 · 5](periods/HOLLight/Example.ml#L2281) |
| `zero_cycle_multiplicity` | [L3011 · 3](periods/Lean/Example.lean#L3011) | [L3518 · 7](periods/Rocq/Example.v#L3518) | [L3969 · 2](periods/Isabelle/Example.thy#L3969) | [`PERIOD_ZERO_CYCLE_MULTIPLICITY` · L2290 · 4](periods/HOLLight/Example.ml#L2290) |
| `rank_single_test` | [L3016 · 15](periods/Lean/Example.lean#L3016) | [L3528 · 14](periods/Rocq/Example.v#L3528) | [L3975 · 20](periods/Isabelle/Example.thy#L3975) | [`PERIOD_RANK_SINGLE_TEST` · L2298 · 11](periods/HOLLight/Example.ml#L2298) |
| `prime_nonzero_period_dichotomy` | [L3042 · 6](periods/Lean/Example.lean#L3042) | [L3554 · 6](periods/Rocq/Example.v#L3554) | [L4007 · 11](periods/Isabelle/Example.thy#L4007) | [`PERIOD_PRIME_NONZERO_PERIOD_DICHOTOMY` · L2710 · 6](periods/HOLLight/Example.ml#L2710) |
| `prime_short_period_iff` | [L3051 · 11](periods/Lean/Example.lean#L3051) | [L3565 · 9](periods/Rocq/Example.v#L3565) | [L4023 · 12](periods/Isabelle/Example.thy#L4023) | [`PERIOD_PRIME_SHORT_PERIOD_IFF` · L2720 · 8](periods/HOLLight/Example.ml#L2720) |
| `prime_period_four_rigidity` | [L3066 · 6](periods/Lean/Example.lean#L3066) | [L3579 · 6](periods/Rocq/Example.v#L3579) | [L4041 · 7](periods/Isabelle/Example.thy#L4041) | [`PERIOD_PRIME_PERIOD_FOUR_RIGIDITY` · L2733 · 8](periods/HOLLight/Example.ml#L2733) |
| `prime_odd_root_spectrum` | [L3075 · 12](periods/Lean/Example.lean#L3075) | [L3589 · 13](periods/Rocq/Example.v#L3589) | [L4053 · 20](periods/Isabelle/Example.thy#L4053) | [`PERIOD_PRIME_ODD_ROOT_SPECTRUM` · L2745 · 13](periods/HOLLight/Example.ml#L2745) |
| `odd_maximum_seed_test` | [L3092 · 7](periods/Lean/Example.lean#L3092) | [L3607 · 9](periods/Rocq/Example.v#L3607) | [L4078 · 5](periods/Isabelle/Example.thy#L4078) | [`PERIOD_ODD_MAXIMUM_SEED_TEST` · L3440 · 8](periods/HOLLight/Example.ml#L3440) |
| `odd_universal_seed` | [L3102 · 3](periods/Lean/Example.lean#L3102) | [L3621 · 4](periods/Rocq/Example.v#L3621) | [L4090 · 6](periods/Isabelle/Example.thy#L4090) | [`PERIOD_ODD_UNIVERSAL_SEED` · L3452 · 3](periods/HOLLight/Example.ml#L3452) |
| `coprime_row_coefficients` | [L3109 · 8](periods/Lean/Example.lean#L3109) | [L3630 · 4](periods/Rocq/Example.v#L3630) | [L4100 · 6](periods/Isabelle/Example.thy#L4100) | [`PERIOD_COPRIME_ROW_COEFFICIENTS` · L3459 · 5](periods/HOLLight/Example.ml#L3459) |
| `displacement_row_reduction` | [L3120 · 24](periods/Lean/Example.lean#L3120) | [L3637 · 22](periods/Rocq/Example.v#L3637) | [L4110 · 25](periods/Isabelle/Example.thy#L4110) | [`PERIOD_DISPLACEMENT_ROW_REDUCTION` · L3471 · 13](periods/HOLLight/Example.ml#L3471) |
| `odd_return_grid_test` | [L3148 · 17](periods/Lean/Example.lean#L3148) | [L3664 · 11](periods/Rocq/Example.v#L3664) | [L4141 · 16](periods/Isabelle/Example.thy#L4141) | [`PERIOD_ODD_RETURN_GRID_TEST` · L3489 · 10](periods/HOLLight/Example.ml#L3489) |
| `return_population_odd` | [L3168 · 4](periods/Lean/Example.lean#L3168) | [L3678 · 8](periods/Rocq/Example.v#L3678) | [L4161 · 7](periods/Isabelle/Example.thy#L4161) | [`PERIOD_RETURN_POPULATION_ODD` · L3503 · 3](periods/HOLLight/Example.ml#L3503) |
| `return_exclusion_balance` | [L3202 · 8](periods/Lean/Example.lean#L3202) | [L3723 · 7](periods/Rocq/Example.v#L3723) | [L4210 · 7](periods/Isabelle/Example.thy#L4210) | [`PERIOD_RETURN_EXCLUSION_BALANCE` · L3536 · 6](periods/HOLLight/Example.ml#L3536) |
| `return_exclusion_count` | [L3213 · 7](periods/Lean/Example.lean#L3213) | [L3734 · 7](periods/Rocq/Example.v#L3734) | [L4222 · 6](periods/Isabelle/Example.thy#L4222) | [`PERIOD_RETURN_EXCLUSION_COUNT` · L3546 · 5](periods/HOLLight/Example.ml#L3546) |
| `exact_population_sieve` | [L3222 · 14](periods/Lean/Example.lean#L3222) | [L3744 · 13](periods/Rocq/Example.v#L3744) | [L4232 · 5](periods/Isabelle/Example.thy#L4232) | [`PERIOD_EXACT_POPULATION_SIEVE` · L3554 · 4](periods/HOLLight/Example.ml#L3554) |
| `return_population_formula` | [L3180 · 11](periods/Lean/Example.lean#L3180) | [L3694 · 17](periods/Rocq/Example.v#L3694) | [L4177 · 21](periods/Isabelle/Example.thy#L4177) | [`PERIOD_RETURN_POPULATION_FORMULA` · L3515 · 9](periods/HOLLight/Example.ml#L3515) |
| `return_population_factors` | [L3247 · 4](periods/Lean/Example.lean#L3247) | [L3767 · 4](periods/Rocq/Example.v#L3767) | [L4247 · 2](periods/Isabelle/Example.thy#L4247) | [`PERIOD_RETURN_POPULATION_FACTORS` · L3569 · 2](periods/HOLLight/Example.ml#L3569) |
| `gcd_modulus_lift` | [L3253 · 8](periods/Lean/Example.lean#L3253) | [L3792 · 12](periods/Rocq/Example.v#L3792) | [L4253 · 10](periods/Isabelle/Example.thy#L4253) | [`PERIOD_GCD_MODULUS_LIFT` · L3575 · 10](periods/HOLLight/Example.ml#L3575) |
| `return_population_lift` | [L3263 · 4](periods/Lean/Example.lean#L3263) | [L3807 · 1](periods/Rocq/Example.v#L3807) | [L4267 · 2](periods/Isabelle/Example.thy#L4267) | [`PERIOD_RETURN_POPULATION_LIFT` · L3588 · 2](periods/HOLLight/Example.ml#L3588) |
| `return_population_coprime_product` | [L3271 · 4](periods/Lean/Example.lean#L3271) | [L3813 · 11](periods/Rocq/Example.v#L3813) | [L4275 · 13](periods/Isabelle/Example.thy#L4275) | [`PERIOD_RETURN_POPULATION_COPRIME_PRODUCT` · L3595 · 2](periods/HOLLight/Example.ml#L3595) |
| `return_population_prime_multiplier` | [L3278 · 7](periods/Lean/Example.lean#L3278) | [L3827 · 6](periods/Rocq/Example.v#L3827) | [L4292 · 7](periods/Isabelle/Example.thy#L4292) | [`PERIOD_RETURN_POPULATION_PRIME_MULTIPLIER` · L3601 · 8](periods/HOLLight/Example.ml#L3601) |
| `population_factors_ordered` | [L3289 · 13](periods/Lean/Example.lean#L3289) | [L3838 · 14](periods/Rocq/Example.v#L3838) | [L4305 · 15](periods/Isabelle/Example.thy#L4305) | [`PERIOD_POPULATION_FACTORS_ORDERED` · L3615 · 13](periods/HOLLight/Example.ml#L3615) |
| `population_count_square` | [L3306 · 11](periods/Lean/Example.lean#L3306) | [L3856 · 12](periods/Rocq/Example.v#L3856) | [L4325 · 9](periods/Isabelle/Example.thy#L4325) | [`PERIOD_POPULATION_COUNT_SQUARE` · L3632 · 7](periods/HOLLight/Example.ml#L3632) |
| `return_population_signature` | [L3319 · 9](periods/Lean/Example.lean#L3319) | [L3878 · 9](periods/Rocq/Example.v#L3878) | [L4338 · 8](periods/Isabelle/Example.thy#L4338) | [`PERIOD_RETURN_POPULATION_SIGNATURE` · L3645 · 4](periods/HOLLight/Example.ml#L3645) |
| `return_population_equal_iff` | [L3331 · 22](periods/Lean/Example.lean#L3331) | [L3891 · 13](periods/Rocq/Example.v#L3891) | [L4351 · 18](periods/Isabelle/Example.thy#L4351) | [`PERIOD_RETURN_POPULATION_EQUAL_IFF` · L3653 · 13](periods/HOLLight/Example.ml#L3653) |
| `return_population_maximum` | [L3355 · 8](periods/Lean/Example.lean#L3355) | [L3908 · 11](periods/Rocq/Example.v#L3908) | [L4374 · 8](periods/Isabelle/Example.thy#L4374) | [`PERIOD_RETURN_POPULATION_MAXIMUM` · L3670 · 7](periods/HOLLight/Example.ml#L3670) |
| `return_population_modulus_period` | [L3366 · 11](periods/Lean/Example.lean#L3366) | [L3924 · 12](periods/Rocq/Example.v#L3924) | [L4387 · 20](periods/Isabelle/Example.thy#L4387) | [`PERIOD_RETURN_POPULATION_MODULUS_PERIOD` · L3682 · 7](periods/HOLLight/Example.ml#L3682) |
| `return_population_inverse_class` | [L3379 · 4](periods/Lean/Example.lean#L3379) | [L3940 · 7](periods/Rocq/Example.v#L3940) | [L4411 · 5](periods/Isabelle/Example.thy#L4411) | [`PERIOD_RETURN_POPULATION_INVERSE_CLASS` · L3693 · 4](periods/HOLLight/Example.ml#L3693) |

### Additional declarations

| Theorem | Lean | Isabelle | HOL Light |
|---|---|---|---|
| `seed_modulus_count_moebius` | [L2795 · 6](periods/Lean/Example.lean#L2795) | Unmapped | [`PERIOD_MODULUS_COUNT_MOBIUS` · 9](periods/HOLLight/Example.ml#L626) |

## zeckendorf

Zeckendorf representations and lexicographic order.

| Theorem | Lean | Rocq | Isabelle | HOL Light |
|---|---|---|---|---|
| `value_bound` | [L32 · 10](zeckendorf/Lean/Example.lean#L32) | [L29 · 9](zeckendorf/Rocq/Example.v#L29) | [L24 · 10](zeckendorf/Isabelle/Example.thy#L24) | [`ZVALUE_BOUND` · L265 · 7](zeckendorf/HOLLight/Example.ml#L265) |
| `head_interval` | [L44 · 3](zeckendorf/Lean/Example.lean#L44) | [L39 · 4](zeckendorf/Rocq/Example.v#L39) | [L35 · 5](zeckendorf/Isabelle/Example.thy#L35) | [`ZHEAD_INTERVAL` · L275 · 3](zeckendorf/HOLLight/Example.ml#L275) |
| `greedy_bounded` | [L55 · 16](zeckendorf/Lean/Example.lean#L55) | [L50 · 11](zeckendorf/Rocq/Example.v#L50) | [L47 · 20](zeckendorf/Isabelle/Example.thy#L47) | [`ZGREEDY_BOUNDED` · L298 · 13](zeckendorf/HOLLight/Example.ml#L298) |
| `cutoff_spec` | [L98 · 2](zeckendorf/Lean/Example.lean#L98) | [L76 · 1](zeckendorf/Rocq/Example.v#L76) | [L97 · 6](zeckendorf/Isabelle/Example.thy#L97) | [`ZCUTOFF_SPEC` · L346 · 3](zeckendorf/HOLLight/Example.ml#L346) |
| `value_encode` | [L103 · 1](zeckendorf/Lean/Example.lean#L103) | [L80 · 1](zeckendorf/Rocq/Example.v#L80) | [L105 · 1](zeckendorf/Isabelle/Example.thy#L105) | [`ZVALUE_ENCODE` · L354 · 1](zeckendorf/HOLLight/Example.ml#L354) |
| `encode_canonical` | [L104 · 2](zeckendorf/Lean/Example.lean#L104) | [L82 · 1](zeckendorf/Rocq/Example.v#L82) | [L107 · 1](zeckendorf/Isabelle/Example.thy#L107) | [`ZENCODE_CANONICAL` · L358 · 1](zeckendorf/HOLLight/Example.ml#L358) |
| `lex_order` | [L119 · 21](zeckendorf/Lean/Example.lean#L119) | [L92 · 13](zeckendorf/Rocq/Example.v#L92) | [L117 · 16](zeckendorf/Isabelle/Example.thy#L117) | [`ZLEX_ORDER` · L392 · 1](zeckendorf/HOLLight/Example.ml#L392) |
| `value_injective` | [L154 · 5](zeckendorf/Lean/Example.lean#L154) | [L114 · 5](zeckendorf/Rocq/Example.v#L114) | [L139 · 1](zeckendorf/Isabelle/Example.thy#L139) | [`ZVALUE_INJECTIVE` · L395 · 1](zeckendorf/HOLLight/Example.ml#L395) |
| `encode_value` | [L161 · 2](zeckendorf/Lean/Example.lean#L161) | [L120 · 1](zeckendorf/Rocq/Example.v#L120) | [L141 · 1](zeckendorf/Isabelle/Example.thy#L141) | [`ZENCODE_VALUE` · L398 · 1](zeckendorf/HOLLight/Example.ml#L398) |
| `zeckendorf_unique` | [L164 · 3](zeckendorf/Lean/Example.lean#L164) | [L122 · 4](zeckendorf/Rocq/Example.v#L122) | [L143 · 1](zeckendorf/Isabelle/Example.thy#L143) | [`ZZECKENDORF_UNIQUE` · L401 · 1](zeckendorf/HOLLight/Example.ml#L401) |
| `encode_hundred` | [L168 · 1](zeckendorf/Lean/Example.lean#L168) | [L127 · 1](zeckendorf/Rocq/Example.v#L127) | [L145 · 1](zeckendorf/Isabelle/Example.thy#L145) | [`ZENCODE_HUNDRED` · L405 · 3](zeckendorf/HOLLight/Example.ml#L405) |
| `bounded_iff` | [L170 · 3](zeckendorf/Lean/Example.lean#L170) | [L130 · 1](zeckendorf/Rocq/Example.v#L130) | [L147 · 1](zeckendorf/Isabelle/Example.thy#L147) | [`ZBOUNDED_IFF` · L286 · 5](zeckendorf/HOLLight/Example.ml#L286) |
| `greedy_value` | [L175 · 3](zeckendorf/Lean/Example.lean#L175) | [L133 · 4](zeckendorf/Rocq/Example.v#L133) | [L149 · 2](zeckendorf/Isabelle/Example.thy#L149) | [`ZGREEDY_VALUE` · L411 · 2](zeckendorf/HOLLight/Example.ml#L411) |
| `enumeration_spec` | [L182 · 7](zeckendorf/Lean/Example.lean#L182) | [L140 · 7](zeckendorf/Rocq/Example.v#L140) | [L154 · 12](zeckendorf/Isabelle/Example.thy#L154) | [`ZROWS_SPEC` · L46 · 7](zeckendorf/HOLLight/Example.ml#L46) |
| `enumeration_count` | [L190 · 3](zeckendorf/Lean/Example.lean#L190) | [L148 · 7](zeckendorf/Rocq/Example.v#L148) | [L167 · 5](zeckendorf/Isabelle/Example.thy#L167) | [`ZENUMERATION_COUNT` · L426 · 5](zeckendorf/HOLLight/Example.ml#L426) |
| `encode_prefix` | [L196 · 4](zeckendorf/Lean/Example.lean#L196) | [L157 · 8](zeckendorf/Rocq/Example.v#L157) | [L174 · 8](zeckendorf/Isabelle/Example.thy#L174) | [`ZENCODE_PREFIX` · L416 · 3](zeckendorf/HOLLight/Example.ml#L416) |
| `enumeration_split` | [L202 · 8](zeckendorf/Lean/Example.lean#L202) | [L172 · 8](zeckendorf/Rocq/Example.v#L172) | [L185 · 9](zeckendorf/Isabelle/Example.thy#L185) | [`ZENUMERATION_SPLIT` · L422 · 1](zeckendorf/HOLLight/Example.ml#L422) |
| `weight_step` | [L214 · 2](zeckendorf/Lean/Example.lean#L214) | [L195 · 1](zeckendorf/Rocq/Example.v#L195) | [L197 · 1](zeckendorf/Isabelle/Example.thy#L197) | [`ZWEIGHT_STEP` · L465 · 1](zeckendorf/HOLLight/Example.ml#L465) |
| `weight_zero` | [L218 · 6](zeckendorf/Lean/Example.lean#L218) | [L201 · 2](zeckendorf/Rocq/Example.v#L201) | [L206 · 7](zeckendorf/Isabelle/Example.thy#L206) | [`ZWEIGHT_ZERO` · L469 · 2](zeckendorf/HOLLight/Example.ml#L469) |
| `weight_binomial` | [L225 · 24](zeckendorf/Lean/Example.lean#L225) | [L215 · 11](zeckendorf/Rocq/Example.v#L215) | [L214 · 28](zeckendorf/Isabelle/Example.thy#L214) | [`ZWEIGHT_BINOMIAL` · L476 · 9](zeckendorf/HOLLight/Example.ml#L476) |
| `weight_possible` | [L250 · 9](zeckendorf/Lean/Example.lean#L250) | [L227 · 1](zeckendorf/Rocq/Example.v#L227) | [L243 · 1](zeckendorf/Isabelle/Example.thy#L243) | [`ZWEIGHT_POSSIBLE` · L488 · 1](zeckendorf/HOLLight/Example.ml#L488) |
| `maximal_weight_counts` | [L331 · 3](zeckendorf/Lean/Example.lean#L331) | [L290 · 3](zeckendorf/Rocq/Example.v#L290) | [L307 · 5](zeckendorf/Isabelle/Example.thy#L307) | [`ZMAXIMAL_WEIGHT_COUNTS` · L492 · 2](zeckendorf/HOLLight/Example.ml#L492) |
| `total_weight_step` | [L267 · 7](zeckendorf/Lean/Example.lean#L267) | [L238 · 1](zeckendorf/Rocq/Example.v#L238) | [L247 · 6](zeckendorf/Isabelle/Example.thy#L247) | [`ZTOTAL_WEIGHT_STEP` · L751 · 1](zeckendorf/HOLLight/Example.ml#L751) |
| `total_weight_formula` | [L276 · 8](zeckendorf/Lean/Example.lean#L276) | [L241 · 5](zeckendorf/Rocq/Example.v#L241) | [L255 · 8](zeckendorf/Isabelle/Example.thy#L255) | [`ZTOTAL_WEIGHT_FORMULA` · L755 · 6](zeckendorf/HOLLight/Example.ml#L755) |
| `cumulative_block` | [L290 · 11](zeckendorf/Lean/Example.lean#L290) | [L250 · 9](zeckendorf/Rocq/Example.v#L250) | [L267 · 12](zeckendorf/Isabelle/Example.thy#L267) | [`ZCUMULATIVE_BLOCK` · L766 · 1](zeckendorf/HOLLight/Example.ml#L766) |
| `digit_sum_correct` | [L310 · 15](zeckendorf/Lean/Example.lean#L310) | [L267 · 11](zeckendorf/Rocq/Example.v#L267) | [L285 · 17](zeckendorf/Isabelle/Example.thy#L285) | [`ZDIGIT_SUM_CORRECT` · L776 · 5](zeckendorf/HOLLight/Example.ml#L776) |
| `cumulative_from_digits` | [L327 · 2](zeckendorf/Lean/Example.lean#L327) | [L280 · 1](zeckendorf/Rocq/Example.v#L280) | [L304 · 1](zeckendorf/Isabelle/Example.thy#L304) | [`ZCUMULATIVE_FROM_DIGITS` · L784 · 3](zeckendorf/HOLLight/Example.ml#L784) |
| `cumulative_hundred` | [L336 · 3](zeckendorf/Lean/Example.lean#L336) | [L294 · 1](zeckendorf/Rocq/Example.v#L294) | [L314 · 1](zeckendorf/Isabelle/Example.thy#L314) | [`ZCUMULATIVE_HUNDRED` · L790 · 2](zeckendorf/HOLLight/Example.ml#L790) |
| `eval_prepend` | [L348 · 6](zeckendorf/Lean/Example.lean#L348) | [L303 · 2](zeckendorf/Rocq/Example.v#L303) | [L321 · 1](zeckendorf/Isabelle/Example.thy#L321) | [`ZWEIGHT_PREPEND` · L84 · 3](zeckendorf/HOLLight/Example.ml#L84) |
| `width_polynomial` | [L361 · 5](zeckendorf/Lean/Example.lean#L361) | [L309 · 5](zeckendorf/Rocq/Example.v#L309) | [L326 · 9](zeckendorf/Isabelle/Example.thy#L326) | [`ZWIDTH_POLYNOMIAL` · L800 · 2](zeckendorf/HOLLight/Example.ml#L800) |
| `prefix_polynomial_block` | [L378 · 2](zeckendorf/Lean/Example.lean#L378) | [L325 · 4](zeckendorf/Rocq/Example.v#L325) | [L347 · 1](zeckendorf/Isabelle/Example.thy#L347) | [`ZPREFIX_POLYNOMIAL_BLOCK` · L807 · 1](zeckendorf/HOLLight/Example.ml#L807) |
| `digit_eval_correct` | [L386 · 11](zeckendorf/Lean/Example.lean#L386) | [L333 · 8](zeckendorf/Rocq/Example.v#L333) | [L353 · 11](zeckendorf/Isabelle/Example.thy#L353) | [`ZDIGIT_EVAL_CORRECT` · L815 · 4](zeckendorf/HOLLight/Example.ml#L815) |
| `prefix_from_digits` | [L399 · 2](zeckendorf/Lean/Example.lean#L399) | [L342 · 1](zeckendorf/Rocq/Example.v#L342) | [L365 · 1](zeckendorf/Isabelle/Example.thy#L365) | [`ZPREFIX_FROM_DIGITS` · L822 · 1](zeckendorf/HOLLight/Example.ml#L822) |
| `parity_difference` | [L414 · 2](zeckendorf/Lean/Example.lean#L414) | [L356 · 1](zeckendorf/Rocq/Example.v#L356) | [L371 · 1](zeckendorf/Isabelle/Example.thy#L371) | [`ZPARITY_DIFFERENCE` · L829 · 1](zeckendorf/HOLLight/Example.ml#L829) |
| `parity_shift_three` | [L417 · 4](zeckendorf/Lean/Example.lean#L417) | [L359 · 3](zeckendorf/Rocq/Example.v#L359) | [L372 · 1](zeckendorf/Isabelle/Example.thy#L372) | [`ZPARITY_THREE` · L95 · 4](zeckendorf/HOLLight/Example.ml#L95) |
| `parity_period_six` | [L422 · 2](zeckendorf/Lean/Example.lean#L422) | [L363 · 1](zeckendorf/Rocq/Example.v#L363) | [L374 · 4](zeckendorf/Isabelle/Example.thy#L374) | [`ZPARITY_SIX` · L102 · 2](zeckendorf/HOLLight/Example.ml#L102) |
| `parity_cycle` | [L430 · 11](zeckendorf/Lean/Example.lean#L430) | [L366 · 9](zeckendorf/Rocq/Example.v#L366) | [L381 · 16](zeckendorf/Isabelle/Example.thy#L381) | [`ZPARITY_CYCLE` · L837 · 7](zeckendorf/HOLLight/Example.ml#L837) |
| `fibonacci_parity_balance` | [L442 · 2](zeckendorf/Lean/Example.lean#L442) | [L376 · 1](zeckendorf/Rocq/Example.v#L376) | [L398 · 1](zeckendorf/Isabelle/Example.thy#L398) | [`ZFIBONACCI_PARITY_BALANCE` · L847 · 1](zeckendorf/HOLLight/Example.ml#L847) |
| `parity_digit_bound` | [L449 · 7](zeckendorf/Lean/Example.lean#L449) | [L380 · 6](zeckendorf/Rocq/Example.v#L380) | [L400 · 8](zeckendorf/Isabelle/Example.thy#L400) | [`ZPARITY_DIGIT_BOUND` · L855 · 2](zeckendorf/HOLLight/Example.ml#L855) |
| `prefix_parity_bound` | [L457 · 2](zeckendorf/Lean/Example.lean#L457) | [L387 · 1](zeckendorf/Rocq/Example.v#L387) | [L409 · 1](zeckendorf/Isabelle/Example.thy#L409) | [`ZPREFIX_PARITY_BOUND` · L860 · 1](zeckendorf/HOLLight/Example.ml#L860) |
| `parity_chain_valid` | [L465 · 7](zeckendorf/Lean/Example.lean#L465) | [L392 · 3](zeckendorf/Rocq/Example.v#L392) | [L414 · 9](zeckendorf/Isabelle/Example.thy#L414) | [`ZPARITY_CHAIN_VALID` · L867 · 1](zeckendorf/HOLLight/Example.ml#L867) |
| `parity_chain_values` | [L474 · 9](zeckendorf/Lean/Example.lean#L474) | [L397 · 10](zeckendorf/Rocq/Example.v#L397) | [L424 · 9](zeckendorf/Isabelle/Example.thy#L424) | [`ZPARITY_CHAIN_VALUES` · L871 · 5](zeckendorf/HOLLight/Example.ml#L871) |
| `parity_bound_attained` | [L485 · 9](zeckendorf/Lean/Example.lean#L485) | [L409 · 8](zeckendorf/Rocq/Example.v#L409) | [L435 · 8](zeckendorf/Isabelle/Example.thy#L435) | [`ZPARITY_BOUND_ATTAINED` · L880 · 4](zeckendorf/HOLLight/Example.ml#L880) |
| `parity_extend` | [L497 · 12](zeckendorf/Lean/Example.lean#L497) | [L420 · 17](zeckendorf/Rocq/Example.v#L420) | [L446 · 17](zeckendorf/Isabelle/Example.thy#L446) | [`ZPARITY_EXTEND` · L901 · 6](zeckendorf/HOLLight/Example.ml#L901) |
| `parity_digit_spectrum` | [L511 · 12](zeckendorf/Lean/Example.lean#L511) | [L440 · 10](zeckendorf/Rocq/Example.v#L440) | [L467 · 14](zeckendorf/Isabelle/Example.thy#L467) | [`ZPARITY_DIGIT_SPECTRUM` · L911 · 12](zeckendorf/HOLLight/Example.ml#L911) |
| `prefix_parity_spectrum` | [L525 · 8](zeckendorf/Lean/Example.lean#L525) | [L453 · 7](zeckendorf/Rocq/Example.v#L453) | [L484 · 12](zeckendorf/Isabelle/Example.thy#L484) | [`ZPREFIX_PARITY_SPECTRUM` · L927 · 6](zeckendorf/HOLLight/Example.ml#L927) |
| `prefix_rows_block` | [L367 · 8](zeckendorf/Lean/Example.lean#L367) | [L315 · 7](zeckendorf/Rocq/Example.v#L315) | [L336 · 8](zeckendorf/Isabelle/Example.thy#L336) | [`ZPREFIX_ROWS_BLOCK` · L460 · 1](zeckendorf/HOLLight/Example.ml#L460) |
| `count_block` | [L537 · 3](zeckendorf/Lean/Example.lean#L537) | [L465 · 4](zeckendorf/Rocq/Example.v#L465) | [L499 · 5](zeckendorf/Isabelle/Example.thy#L499) | [`ZCOUNT_BLOCK` · L559 · 5](zeckendorf/HOLLight/Example.ml#L559) |
| `digit_count_correct` | [L547 · 10](zeckendorf/Lean/Example.lean#L547) | [L476 · 9](zeckendorf/Rocq/Example.v#L476) | [L512 · 11](zeckendorf/Isabelle/Example.thy#L512) | [`ZDIGIT_COUNT_CORRECT` · L580 · 6](zeckendorf/HOLLight/Example.ml#L580) |
| `count_from_digits` | [L559 · 2](zeckendorf/Lean/Example.lean#L559) | [L487 · 1](zeckendorf/Rocq/Example.v#L487) | [L524 · 1](zeckendorf/Isabelle/Example.thy#L524) | [`ZCOUNT_FROM_DIGITS` · L589 · 1](zeckendorf/HOLLight/Example.ml#L589) |
| `count_hundred` | [L562 · 3](zeckendorf/Lean/Example.lean#L562) | [L489 · 5](zeckendorf/Rocq/Example.v#L489) | [L526 · 5](zeckendorf/Isabelle/Example.thy#L526) | [`ZCOUNT_HUNDRED` · L593 · 3](zeckendorf/HOLLight/Example.ml#L593) |
| `count_next` | [L567 · 2](zeckendorf/Lean/Example.lean#L567) | [L496 · 3](zeckendorf/Rocq/Example.v#L496) | [L533 · 1](zeckendorf/Isabelle/Example.thy#L533) | [`ZCOUNT_NEXT` · L599 · 2](zeckendorf/HOLLight/Example.ml#L599) |
| `count_mono` | [L571 · 4](zeckendorf/Lean/Example.lean#L571) | [L501 · 1](zeckendorf/Rocq/Example.v#L501) | [L535 · 1](zeckendorf/Isabelle/Example.thy#L535) | [`ZCOUNT_MONO` · L604 · 3](zeckendorf/HOLLight/Example.ml#L604) |
| `count_strict` | [L576 · 3](zeckendorf/Lean/Example.lean#L576) | [L503 · 1](zeckendorf/Rocq/Example.v#L503) | [L537 · 4](zeckendorf/Isabelle/Example.thy#L537) | [`ZCOUNT_STRICT` · L610 · 3](zeckendorf/HOLLight/Example.ml#L610) |
| `rank_unique` | [L594 · 12](zeckendorf/Lean/Example.lean#L594) | [L512 · 9](zeckendorf/Rocq/Example.v#L512) | [L559 · 14](zeckendorf/Isabelle/Example.thy#L559) | [`ZRANK_UNIQUE` · L626 · 8](zeckendorf/HOLLight/Example.ml#L626) |
| `count_fibonacci` | [L608 · 2](zeckendorf/Lean/Example.lean#L608) | [L524 · 1](zeckendorf/Rocq/Example.v#L524) | [L574 · 1](zeckendorf/Isabelle/Example.thy#L574) | [`ZCOUNT_FIBONACCI` · L555 · 1](zeckendorf/HOLLight/Example.ml#L555) |
| `combinadic_sum` | [L616 · 4](zeckendorf/Lean/Example.lean#L616) | [L529 · 1](zeckendorf/Rocq/Example.v#L529) | [L579 · 1](zeckendorf/Isabelle/Example.thy#L579) | [`ZCOMBINADIC_SUM` · L642 · 2](zeckendorf/HOLLight/Example.ml#L642) |
| `combinadic_rank` | [L621 · 2](zeckendorf/Lean/Example.lean#L621) | [L531 · 1](zeckendorf/Rocq/Example.v#L531) | [L580 · 1](zeckendorf/Isabelle/Example.thy#L580) | [`ZCOMBINADIC_RANK` · L647 · 1](zeckendorf/HOLLight/Example.ml#L647) |
| `unrank_inverse` | [L634 · 28](zeckendorf/Lean/Example.lean#L634) | [L546 · 26](zeckendorf/Rocq/Example.v#L546) | [L588 · 39](zeckendorf/Isabelle/Example.thy#L588) | [`ZUNRANK_INVERSE` · L663 · 9](zeckendorf/HOLLight/Example.ml#L663) |
| `select_spec` | [L667 · 13](zeckendorf/Lean/Example.lean#L667) | [L577 · 9](zeckendorf/Rocq/Example.v#L577) | [L632 · 16](zeckendorf/Isabelle/Example.thy#L632) | [`ZSELECT_SPEC` · L679 · 12](zeckendorf/HOLLight/Example.ml#L679) |
| `select_out_of_range` | [L682 · 2](zeckendorf/Lean/Example.lean#L682) | [L588 · 3](zeckendorf/Rocq/Example.v#L588) | [L650 · 1](zeckendorf/Isabelle/Example.thy#L650) | [`ZSELECT_OUT_OF_RANGE` · L695 · 2](zeckendorf/HOLLight/Example.ml#L695) |
| `select_hundred` | [L686 · 2](zeckendorf/Lean/Example.lean#L686) | [L592 · 1](zeckendorf/Rocq/Example.v#L592) | [L652 · 1](zeckendorf/Isabelle/Example.thy#L652) | [`ZSELECT_HUNDRED` · L700 · 6](zeckendorf/HOLLight/Example.ml#L700) |
| `value_append` | [L690 · 4](zeckendorf/Lean/Example.lean#L690) | [L596 · 1](zeckendorf/Rocq/Example.v#L596) | [L656 · 1](zeckendorf/Isabelle/Example.thy#L656) | [`ZVALUE_APPEND` · L498 · 1](zeckendorf/HOLLight/Example.ml#L498) |
| `prefix_tail_bound` | [L695 · 4](zeckendorf/Lean/Example.lean#L695) | [L599 · 1](zeckendorf/Rocq/Example.v#L599) | [L659 · 1](zeckendorf/Isabelle/Example.thy#L659) | [`ZPREFIX_TAIL_BOUND` · L502 · 1](zeckendorf/HOLLight/Example.ml#L502) |
| `prefix_completion` | [L706 · 6](zeckendorf/Lean/Example.lean#L706) | [L606 · 8](zeckendorf/Rocq/Example.v#L606) | [L664 · 8](zeckendorf/Isabelle/Example.thy#L664) | [`ZPREFIX_COMPLETION` · L516 · 7](zeckendorf/HOLLight/Example.ml#L516) |
| `prefix_interval` | [L715 · 15](zeckendorf/Lean/Example.lean#L715) | [L617 · 10](zeckendorf/Rocq/Example.v#L617) | [L676 · 15](zeckendorf/Isabelle/Example.thy#L676) | [`ZPREFIX_INTERVAL` · L527 · 13](zeckendorf/HOLLight/Example.ml#L527) |
| `prefix_interval_example` | [L733 · 2](zeckendorf/Lean/Example.lean#L733) | [L630 · 1](zeckendorf/Rocq/Example.v#L630) | [L695 · 7](zeckendorf/Isabelle/Example.thy#L695) | [`ZPREFIX_INTERVAL_EXAMPLE` · L545 · 3](zeckendorf/HOLLight/Example.ml#L545) |
| `prefix_count_shift` | [L737 · 7](zeckendorf/Lean/Example.lean#L737) | [L633 · 10](zeckendorf/Rocq/Example.v#L633) | [L704 · 9](zeckendorf/Isabelle/Example.thy#L704) | [`ZPREFIX_COUNT_SHIFT` · L710 · 5](zeckendorf/HOLLight/Example.ml#L710) |
| `prefix_weight_count` | [L748 · 9](zeckendorf/Lean/Example.lean#L748) | [L647 · 7](zeckendorf/Rocq/Example.v#L647) | [L718 · 12](zeckendorf/Isabelle/Example.thy#L718) | [`ZPREFIX_WEIGHT_COUNT` · L720 · 6](zeckendorf/HOLLight/Example.ml#L720) |
| `prefix_select_shift` | [L760 · 6](zeckendorf/Lean/Example.lean#L760) | [L658 · 6](zeckendorf/Rocq/Example.v#L658) | [L735 · 6](zeckendorf/Isabelle/Example.thy#L735) | [`ZPREFIX_SELECT_SHIFT` · L731 · 2](zeckendorf/HOLLight/Example.ml#L731) |

## HOL Light conclusion inventory

Every name below has a kernel record checking both the conclusion and the empty hypothesis list. The inventory includes helper theorems and results that can cover more than one shared statement.

### Golden ratio, Fibonacci and Lucas

| HOL Light declaration | Proof lines |
|---|---|
| [`PHI_PLUS_PSI`](../HOLLight/phi_spectral.ml#L49) | 2 |
| [`PHI_MINUS_PSI`](../HOLLight/phi_spectral.ml#L55) | 2 |
| [`PHI_POS`](../HOLLight/phi_spectral.ml#L61) | 8 |
| [`PHI_GT_ONE`](../HOLLight/phi_spectral.ml#L73) | 2 |
| [`LUCAS_11_THEOREM`](../HOLLight/phi_spectral.ml#L97) | 1 |
| [`FIB_SUM_143`](../HOLLight/phi_spectral.ml#L103) | 1 |
| [`LUCAS_7`](../HOLLight/phi_spectral.ml#L109) | 1 |
| [`LUCAS_8`](../HOLLight/phi_spectral.ml#L114) | 1 |
| [`CROSS_KERNEL_CERTIFIED`](../HOLLight/phi_spectral.ml#L130) | 1 |
| [`PHI_SQ`](../HOLLight/phi_spectral.ml#L143) | 1 |
| [`PSI_SQ`](../HOLLight/phi_spectral.ml#L146) | 1 |
| [`PHI_TIMES_PSI`](../HOLLight/phi_spectral.ml#L149) | 1 |
| [`FIB_BINET`](../HOLLight/phi_spectral.ml#L170) | 1 |
| [`LUCAS_BINET`](../HOLLight/phi_spectral.ml#L174) | 5 |
| [`CORE_CASSINI`](../HOLLight/phi_spectral.ml#L182) | 6 |
| [`CORE_PELL_LUCAS`](../HOLLight/phi_spectral.ml#L191) | 4 |
| [`CORE_MATRIX_FIBONACCI`](../HOLLight/phi_spectral.ml#L218) | 6 |
| [`SPECTRAL_BASIS_INVERSE`](../HOLLight/phi_spectral.ml#L227) | 3 |
| [`SPECTRAL_POWER`](../HOLLight/phi_spectral.ml#L238) | 6 |
| [`CORE_SPECTRAL_FACTORS`](../HOLLight/phi_spectral.ml#L255) | 4 |
| [`CORE_SPECTRAL_POLYNOMIAL`](../HOLLight/phi_spectral.ml#L262) | 2 |
| [`CORE_SPECTRAL_ROOTS`](../HOLLight/phi_spectral.ml#L267) | 1 |
| [`CORE_DIAGONALIZATION`](../HOLLight/phi_spectral.ml#L271) | 3 |
| [`CORE_ROOT_BOUNDS`](../HOLLight/phi_spectral.ml#L278) | 1 |
| [`CORE_NUMERALS`](../HOLLight/phi_spectral.ml#L281) | 1 |
| [`CORE_SPECTRAL_DISCRIMINANT`](../HOLLight/phi_spectral.ml#L286) | 1 |
| [`CORE_SPECTRAL_COLLISION`](../HOLLight/phi_spectral.ml#L290) | 7 |
| [`CORE_SPECTRAL_TEN`](../HOLLight/phi_spectral.ml#L300) | 2 |

### Reflection and quasi-RH strip geometry

| HOL Light declaration | Proof lines |
|---|---|
| [`REFLECTED_STRIP`](strip/HOLLight/Example.ml#L2) | 1 |
| [`QUASI_STRIP`](strip/HOLLight/Example.ml#L7) | 3 |
| [`DECAY_IMPROVEMENT`](strip/HOLLight/Example.ml#L14) | 1 |
| [`OFF_LINE_EXAMPLE`](strip/HOLLight/Example.ml#L20) | 1 |
| [`CENTERED_STRIP`](strip/HOLLight/Example.ml#L25) | 3 |
| [`THREE_QUARTERS_STRIP`](strip/HOLLight/Example.ml#L32) | 3 |

### Uniqueness of second-order recurrences

| HOL Light declaration | Proof lines |
|---|---|
| [`RECURRENCE_UNIQUE`](recurrence/HOLLight/Example.ml#L2) | 6 |
| [`ZERO_INITIAL`](recurrence/HOLLight/Example.ml#L13) | 3 |
| [`SCALED_SOLUTION`](recurrence/HOLLight/Example.ml#L20) | 1 |

### Pell solutions one above and one below a square

| HOL Light declaration | Proof lines |
|---|---|
| [`PELL_INVERSES`](pell/HOLLight/Example.ml#L12) | 2 |
| [`PELL_NORM_STEP`](pell/HOLLight/Example.ml#L16) | 2 |
| [`PELL_NORM_POWER`](pell/HOLLight/Example.ml#L20) | 2 |
| [`PELL_DESCENT`](pell/HOLLight/Example.ml#L27) | 19 |
| [`PELL_RECONSTRUCT`](pell/HOLLight/Example.ml#L64) | 18 |
| [`PELL_INDEX_SPEC`](pell/HOLLight/Example.ml#L94) | 6 |
| [`PELL_HEIGHT`](pell/HOLLight/Example.ml#L109) | 8 |
| [`PELL_STEPS_POWER`](pell/HOLLight/Example.ml#L120) | 10 |
| [`PELL_INDEX_EXACT`](pell/HOLLight/Example.ml#L133) | 6 |
| [`PELL_CLASSIFICATION`](pell/HOLLight/Example.ml#L142) | 4 |
| [`PELL_NORM_PARITY`](pell/HOLLight/Example.ml#L149) | 3 |
| [`PELL_COORD_RECURRENCE`](pell/HOLLight/Example.ml#L156) | 4 |
| [`PELL_GEOMETRIC_HEIGHT`](pell/HOLLight/Example.ml#L165) | 8 |
| [`PELL_INDEX_TEN`](pell/HOLLight/Example.ml#L176) | 5 |
| [`BELOW_INVERSES`](pell/HOLLight/Example.ml#L194) | 2 |
| [`BELOW_NORM_STEP`](pell/HOLLight/Example.ml#L198) | 2 |
| [`BELOW_NORM_POWER`](pell/HOLLight/Example.ml#L202) | 1 |
| [`BELOW_DESCENT`](pell/HOLLight/Example.ml#L206) | 22 |
| [`BELOW_EXHAUSTION`](pell/HOLLight/Example.ml#L237) | 17 |
| [`BELOW_NEGATIVE_IMPOSSIBLE`](pell/HOLLight/Example.ml#L262) | 6 |
| [`BELOW_HEIGHT`](pell/HOLLight/Example.ml#L274) | 8 |
| [`BELOW_POWER_INJECTIVE`](pell/HOLLight/Example.ml#L294) | 2 |
| [`BELOW_CLASSIFICATION`](pell/HOLLight/Example.ml#L299) | 7 |
| [`BELOW_LIFT_STEP`](pell/HOLLight/Example.ml#L312) | 2 |
| [`BELOW_LIFT`](pell/HOLLight/Example.ml#L317) | 3 |
| [`BELOW_COORD_RECURRENCE`](pell/HOLLight/Example.ml#L323) | 4 |
| [`BELOW_FIFTEEN`](pell/HOLLight/Example.ml#L331) | 2 |
| [`BELOW_HEIGHT_MULTIPLE`](pell/HOLLight/Example.ml#L339) | 14 |
| [`BELOW_CORRESPONDENCE`](pell/HOLLight/Example.ml#L358) | 4 |
| [`BELOW_CHEBYSHEV`](pell/HOLLight/Example.ml#L376) | 7 |
| [`PELL_CHEBYSHEV_COORDINATES`](pell/HOLLight/Example.ml#L402) | 1 |
| [`CHEBYSHEV_PELL_IDENTITY`](pell/HOLLight/Example.ml#L407) | 2 |
| [`CHEBYSHEV_PELL_CLASSIFICATION`](pell/HOLLight/Example.ml#L412) | 1 |
| [`NEAR_EVEN_CHEBYSHEV`](pell/HOLLight/Example.ml#L417) | 1 |
| [`PELL_POWER_ADD`](pell/HOLLight/Example.ml#L421) | 3 |
| [`PELL_POWER_MULTIPLY_INDEX`](pell/HOLLight/Example.ml#L429) | 2 |
| [`CHEBYSHEV_COMPOSITION`](pell/HOLLight/Example.ml#L434) | 4 |
| [`CHEBYSHEV_TRIPLE_FACTOR`](pell/HOLLight/Example.ml#L442) | 9 |
| [`CHEBYSHEV_INDEX_EIGHTEEN`](pell/HOLLight/Example.ml#L463) | 9 |
| [`PELL_33_FUNDAMENTAL`](pell/HOLLight/Example.ml#L474) | 9 |
| [`SMOOTH_INDEX_NINE_WITNESS`](pell/HOLLight/Example.ml#L487) | 15 |
| [`SMOOTH_INDEX_NINE_FACTORIZATION`](pell/HOLLight/Example.ml#L504) | 1 |
| [`SMOOTH_INDEX_NINE_PRIME_BOUND`](pell/HOLLight/Example.ml#L511) | 8 |
| [`PELL_NORM_COMPOSITION`](pell/HOLLight/Example.ml#L524) | 1 |
| [`PELL_COMPOSE`](pell/HOLLight/Example.ml#L529) | 1 |
| [`PELL_NEXT`](pell/HOLLight/Example.ml#L534) | 1 |
| [`PELL_EXAMPLE`](pell/HOLLight/Example.ml#L539) | 1 |
| [`PELL_POWER_NORM`](pell/HOLLight/Example.ml#L542) | 2 |
| [`PELL_POWER_POSITIVE`](pell/HOLLight/Example.ml#L556) | 3 |
| [`PELL_POWER_HEIGHT_STRICT`](pell/HOLLight/Example.ml#L562) | 3 |
| [`PELL_POWER_HEIGHT_BOUND`](pell/HOLLight/Example.ml#L568) | 5 |
| [`PELL_POWER_INJECTIVE`](pell/HOLLight/Example.ml#L576) | 3 |
| [`PELL_UNBOUNDED`](pell/HOLLight/Example.ml#L582) | 6 |
| [`PELL_TWO_UNBOUNDED`](pell/HOLLight/Example.ml#L592) | 2 |
| [`PELL_POWER_SCALE`](pell/HOLLight/Example.ml#L597) | 5 |
| [`PELL_NEAR_EVEN_POWER`](pell/HOLLight/Example.ml#L612) | 5 |
| [`PELL_NEAR_PREVIOUS`](pell/HOLLight/Example.ml#L620) | 1 |
| [`PELL_NEAR_PARITY`](pell/HOLLight/Example.ml#L631) | 16 |
| [`PELL_NEAR_POSITIVE`](pell/HOLLight/Example.ml#L651) | 2 |
| [`PELL_SILVER_DESCENT`](pell/HOLLight/Example.ml#L659) | 4 |
| [`PELL_SILVER_EVEN_POWER`](pell/HOLLight/Example.ml#L667) | 1 |
| [`PELL_SILVER_ODD_NORM`](pell/HOLLight/Example.ml#L671) | 2 |
| [`PELL_TWO_SIGNED`](pell/HOLLight/Example.ml#L677) | 1 |
| [`PELL_TWO_NEGATIVE`](pell/HOLLight/Example.ml#L681) | 2 |
| [`PELL_TWO_CLASSIFICATION`](pell/HOLLight/Example.ml#L700) | 3 |
| [`PELL_SILVER_CLASSIFICATION`](pell/HOLLight/Example.ml#L706) | 5 |
| [`PELL_CONSECUTIVE_PRODUCT_COORDINATES`](pell/HOLLight/Example.ml#L724) | 5 |
| [`PELL_CONSECUTIVE_PRODUCT_NORM`](pell/HOLLight/Example.ml#L734) | 3 |
| [`PELL_CONSECUTIVE_PRODUCT_CLASSIFICATION`](pell/HOLLight/Example.ml#L740) | 11 |
| [`PELL_CONSECUTIVE_PRODUCT_COMPOSITION`](pell/HOLLight/Example.ml#L755) | 3 |
| [`PELL_CONSECUTIVE_PRODUCT_INDEX_BOUND`](pell/HOLLight/Example.ml#L763) | 11 |
| [`PELL_CONSECUTIVE_PRODUCT_SQUARE_QUOTIENT`](pell/HOLLight/Example.ml#L777) | 2 |
| [`PELL_CONSECUTIVE_PRODUCT_CONE`](pell/HOLLight/Example.ml#L783) | 5 |
| [`PELL_CONSECUTIVE_PRODUCT_GROWTH_STEP`](pell/HOLLight/Example.ml#L792) | 5 |
| [`PELL_CONSECUTIVE_PRODUCT_HEIGHT_WINDOW`](pell/HOLLight/Example.ml#L801) | 8 |
| [`PELL_CONSECUTIVE_PRODUCT_SUPPORT`](pell/HOLLight/Example.ml#L813) | 2 |
| [`PELL_CONSECUTIVE_PRODUCT_SUPPORT_MULTIPLE`](pell/HOLLight/Example.ml#L820) | 4 |
| [`PELL_CONSECUTIVE_PRODUCT_ADD`](pell/HOLLight/Example.ml#L833) | 5 |
| [`PELL_CONSECUTIVE_PRODUCT_DOUBLE`](pell/HOLLight/Example.ml#L841) | 3 |
| [`PELL_CONSECUTIVE_PRODUCT_ODD_SQUARES`](pell/HOLLight/Example.ml#L849) | 3 |
| [`PELL_CONSECUTIVE_PRODUCT_ORDER`](pell/HOLLight/Example.ml#L857) | 11 |
| [`PELL_CONSECUTIVE_PRODUCT_INDEX_BRACKET`](pell/HOLLight/Example.ml#L871) | 4 |
| [`PELL_CONSECUTIVE_MULTIPLIER_ODD`](pell/HOLLight/Example.ml#L885) | 2 |
| [`PELL_CONSECUTIVE_MULTIPLIER_TWOS`](pell/HOLLight/Example.ml#L890) | 5 |
| [`PELL_CONSECUTIVE_ODD_DYADIC_FACTORS`](pell/HOLLight/Example.ml#L898) | 4 |
| [`PELL_CONSECUTIVE_EVEN_DYADIC_FACTORS`](pell/HOLLight/Example.ml#L906) | 4 |
| [`PELL_DYADIC_ODD_DIVISIBILITY`](pell/HOLLight/Example.ml#L915) | 10 |
| [`PELL_CONSECUTIVE_DYADIC_RETURN`](pell/HOLLight/Example.ml#L928) | 11 |
| [`PELL_CONSECUTIVE_DYADIC_RETURN_IFF`](pell/HOLLight/Example.ml#L943) | 6 |
| [`PELL_CONSECUTIVE_MULTIPLIER_SHIFT`](pell/HOLLight/Example.ml#L957) | 6 |
| [`PELL_CONSECUTIVE_MULTIPLIER_ISOMETRY`](pell/HOLLight/Example.ml#L967) | 6 |
| [`PELL_CONSECUTIVE_MULTIPLIER_PHASE`](pell/HOLLight/Example.ml#L977) | 15 |
| [`PELL_CONSECUTIVE_BRANCH_PARITY`](pell/HOLLight/Example.ml#L995) | 5 |
| [`PELL_DYADIC_ROOT_SEPARATION`](pell/HOLLight/Example.ml#L1005) | 5 |
| [`PELL_CONSECUTIVE_DYADIC_ORBIT`](pell/HOLLight/Example.ml#L1026) | 9 |
| [`PELL_QUADRATIC_LIFT_DOUBLE`](pell/HOLLight/Example.ml#L1048) | 12 |
| [`PELL_QUADRATIC_LIFT_PRECISION`](pell/HOLLight/Example.ml#L1065) | 12 |
| [`PELL_QUADRATIC_LIFT_BRANCH`](pell/HOLLight/Example.ml#L1081) | 13 |
| [`PELL_CONSECUTIVE_DYADIC_ROOT_RECOVERY`](pell/HOLLight/Example.ml#L1098) | 5 |
| [`PELL_CONSECUTIVE_LOWER_FIBER`](pell/HOLLight/Example.ml#L1108) | 5 |
| [`PELL_DYADIC_SQUARE_DESCENT`](pell/HOLLight/Example.ml#L1133) | 8 |
| [`PELL_DYADIC_ODD_SQUARE_FIBER`](pell/HOLLight/Example.ml#L1145) | 24 |
| [`PELL_DYADIC_SQUARE_LIFT_FIBER`](pell/HOLLight/Example.ml#L1173) | 9 |
| [`PELL_DYADIC_SQUARE_ZERO_FIBER`](pell/HOLLight/Example.ml#L1187) | 8 |
| [`PELL_DYADIC_ODD_SQUARE_EXISTENCE`](pell/HOLLight/Example.ml#L1199) | 15 |
| [`PELL_WEIGHTED_SQUARE_REDUCTION`](pell/HOLLight/Example.ml#L1217) | 5 |
| [`PELL_CONSECUTIVE_PRODUCT_SUBTRACT`](pell/HOLLight/Example.ml#L1226) | 5 |
| [`PELL_CONSECUTIVE_REFLECTED_RETURN`](pell/HOLLight/Example.ml#L1236) | 7 |
| [`PELL_CONSECUTIVE_MULTIPLIER_DIFFERENCE`](pell/HOLLight/Example.ml#L1248) | 8 |
| [`PELL_CONSECUTIVE_MULTIPLIER_REFLECTION`](pell/HOLLight/Example.ml#L1259) | 15 |
| [`PELL_CONSECUTIVE_PHASE_DECODE`](pell/HOLLight/Example.ml#L1281) | 17 |
| [`PELL_CONSECUTIVE_SIGNED_PHASE_CLASS`](pell/HOLLight/Example.ml#L1301) | 5 |
| [`PELL_RESIDUE_PAIR_FIRST_HIT`](pell/HOLLight/Example.ml#L1311) | 14 |
| [`PELL_CONSECUTIVE_LOWER_RECURRENCE`](pell/HOLLight/Example.ml#L1335) | 3 |
| [`PELL_CONSECUTIVE_LOWER_WINDOW_SHIFT`](pell/HOLLight/Example.ml#L1345) | 5 |
| [`PELL_CONSECUTIVE_LOWER_WINDOW_ORIGIN`](pell/HOLLight/Example.ml#L1353) | 3 |
| [`PELL_DYADIC_ODD_FACTOR_CANCEL`](pell/HOLLight/Example.ml#L1360) | 3 |
| [`PELL_CONSECUTIVE_WEIGHTED_MULTIPLIER`](pell/HOLLight/Example.ml#L1366) | 5 |
| [`PELL_CONSECUTIVE_LOWER_EVEN_WINDOW`](pell/HOLLight/Example.ml#L1374) | 8 |
| [`PELL_CONSECUTIVE_LOWER_WINDOW_PERIOD`](pell/HOLLight/Example.ml#L1385) | 14 |
| [`PELL_CONSECUTIVE_SCALED_DIVISOR`](pell/HOLLight/Example.ml#L1403) | 13 |
| [`PELL_CONSECUTIVE_LOWER_WINDOW_EXACT_PERIOD`](pell/HOLLight/Example.ml#L1438) | 4 |
| [`PELL_CONSECUTIVE_LOWER_WINDOW_LEAST_RETURN`](pell/HOLLight/Example.ml#L1445) | 7 |
| [`PELL_CONSECUTIVE_LOWER_WINDOW_LIFT`](pell/HOLLight/Example.ml#L1457) | 6 |
| [`PELL_CONSECUTIVE_LOWER_PERIOD_LIFT`](pell/HOLLight/Example.ml#L1475) | 12 |
| [`PELL_CONSECUTIVE_LOWER_PERIOD_POWER`](pell/HOLLight/Example.ml#L1491) | 5 |
| [`PELL_CONSECUTIVE_LOWER_POWER_RETURN`](pell/HOLLight/Example.ml#L1499) | 3 |
| [`PELL_CONSECUTIVE_LOWER_PERIOD_ONE`](pell/HOLLight/Example.ml#L1506) | 1 |
| [`PELL_CONSECUTIVE_LOWER_PERIOD_TWO`](pell/HOLLight/Example.ml#L1510) | 7 |
| [`PELL_CONSECUTIVE_LOWER_PRECISION_PREIMAGE`](pell/HOLLight/Example.ml#L1526) | 12 |
| [`PELL_CONSECUTIVE_LOWER_PRECISION_PLATEAUS`](pell/HOLLight/Example.ml#L1542) | 3 |
| [`PELL_CONSECUTIVE_LOWER_PRECISION_DEGENERATE`](pell/HOLLight/Example.ml#L1550) | 4 |
| [`PELL_SIGNED_DYADIC_FACTOR`](pell/HOLLight/Example.ml#L1557) | 10 |
| [`PELL_CONSECUTIVE_LOWER_PERIOD_SPECTRUM`](pell/HOLLight/Example.ml#L1570) | 15 |
| [`PELL_DYADIC_NEIGHBOR_DIVIDES`](pell/HOLLight/Example.ml#L1596) | 5 |
| [`PELL_CONSECUTIVE_LOWER_PARAMETER_CUT`](pell/HOLLight/Example.ml#L1604) | 6 |
| [`PELL_CONSECUTIVE_LOWER_PARAMETER_TWO`](pell/HOLLight/Example.ml#L1614) | 2 |
| [`PELL_CONSECUTIVE_LOWER_PARAMETER_EXACT`](pell/HOLLight/Example.ml#L1620) | 11 |
| [`PELL_CONSECUTIVE_LOWER_PARAMETER_CAP`](pell/HOLLight/Example.ml#L1636) | 5 |
| [`PELL_DYADIC_HALF_CLASS`](pell/HOLLight/Example.ml#L1644) | 7 |
| [`PELL_CONSECUTIVE_LOWER_PARAMETER_BLOCKS`](pell/HOLLight/Example.ml#L1655) | 9 |
| [`PELL_ADJACENT_BLOCK_INDEX`](pell/HOLLight/Example.ml#L1668) | 9 |
| [`PELL_CONSECUTIVE_LOWER_PARAMETER_ENUMERATION`](pell/HOLLight/Example.ml#L1682) | 14 |

### Fibonacci and Lucas sums, divisibility and convolutions

| HOL Light declaration | Proof lines |
|---|---|
| [`TEN_TERM_WINDOW`](sequence/HOLLight/Example.ml#L19) | 5 |
| [`FIB_TEN_WINDOW`](sequence/HOLLight/Example.ml#L29) | 2 |
| [`LUCAS_TEN_WINDOW`](sequence/HOLLight/Example.ml#L31) | 2 |
| [`MIXED_WINDOW_SUM`](sequence/HOLLight/Example.ml#L51) | 3 |
| [`RESPONSE_STEP`](sequence/HOLLight/Example.ml#L69) | 4 |
| [`FORCED_SOLUTION`](sequence/HOLLight/Example.ml#L80) | 6 |
| [`FORCED_UNIQUE`](sequence/HOLLight/Example.ml#L90) | 5 |
| [`conv_lucas`](sequence/HOLLight/Example.ml#L99) | 4 |
| [`LUCAS_CONVOLUTION`](sequence/HOLLight/Example.ml#L106) | 4 |
| [`FIB_CONVOLUTION`](sequence/HOLLight/Example.ml#L117) | 6 |
| [`RESPONSE_SUPERPOSITION`](sequence/HOLLight/Example.ml#L126) | 4 |
| [`IMPULSE_RESPONSE`](sequence/HOLLight/Example.ml#L143) | 3 |
| [`LUCAS_KERNEL`](sequence/HOLLight/Example.ml#L161) | 2 |
| [`LUCAS_SELF_CONVOLUTION`](sequence/HOLLight/Example.ml#L166) | 2 |
| [`rank_addition`](sequence/HOLLight/Example.ml#L176) | 8 |
| [`FIB_DOUBLE_LUCAS`](sequence/HOLLight/Example.ml#L190) | 2 |
| [`rank_coprime`](sequence/HOLLight/Example.ml#L195) | 3 |
| [`FIB_LUCAS_GCD`](sequence/HOLLight/Example.ml#L201) | 2 |
| [`rank_add_gcd`](sequence/HOLLight/Example.ml#L206) | 4 |
| [`rank_gcd_fib`](sequence/HOLLight/Example.ml#L213) | 11 |
| [`LUCAS_DVD_FIB_IFF`](sequence/HOLLight/Example.ml#L250) | 18 |
| [`LUCAS_INDEX_RANK`](sequence/HOLLight/Example.ml#L271) | 2 |
| [`DIVISOR_SHIFT`](sequence/HOLLight/Example.ml#L277) | 2 |
| [`LUCAS_ODD_MULTIPLE`](sequence/HOLLight/Example.ml#L283) | 6 |
| [`LUCAS_DVD_LUCAS_IFF`](sequence/HOLLight/Example.ml#L301) | 15 |
| [`TWO_LUCAS_HITS`](sequence/HOLLight/Example.ml#L319) | 1 |
| [`LUCAS_EVEN_IFF`](sequence/HOLLight/Example.ml#L338) | 2 |
| [`FIB_LUCAS_GCD_EXACT`](sequence/HOLLight/Example.ml#L343) | 1 |
| [`LUCAS_DVD_FIB_ALL`](sequence/HOLLight/Example.ml#L347) | 3 |
| [`LUCAS_DVD_LUCAS_ALL`](sequence/HOLLight/Example.ml#L354) | 3 |
| [`FIB_FACTOR_WITNESS`](sequence/HOLLight/Example.ml#L399) | 11 |
| [`LUCAS_FACTOR_WITNESS`](sequence/HOLLight/Example.ml#L413) | 4 |
| [`FIB_PRIME_INDEX`](sequence/HOLLight/Example.ml#L420) | 12 |
| [`ODD_COFACTOR_SIEVE`](sequence/HOLLight/Example.ml#L435) | 19 |
| [`LUCAS_PRIME_INDEX`](sequence/HOLLight/Example.ml#L458) | 5 |
| [`PRIME_INDEX_EXAMPLES`](sequence/HOLLight/Example.ml#L466) | 5 |
| [`FIB_DYADIC_PRODUCT`](sequence/HOLLight/Example.ml#L479) | 1 |
| [`LUCAS_DYADIC_COPRIME`](sequence/HOLLight/Example.ml#L490) | 6 |
| [`LUCAS_DYADIC_NEW_PRIME`](sequence/HOLLight/Example.ml#L499) | 10 |
| [`LUCAS_DYADIC_PRIMES_UNBOUNDED`](sequence/HOLLight/Example.ml#L513) | 12 |
| [`layer_fib_dvd`](sequence/HOLLight/Example.ml#L531) | 2 |
| [`layer_index_hits`](sequence/HOLLight/Example.ml#L536) | 11 |
| [`PRIME_POWER_RANK_IFF`](sequence/HOLLight/Example.ml#L550) | 17 |
| [`DYADIC_DIVISOR_RANK`](sequence/HOLLight/Example.ml#L571) | 7 |
| [`DYADIC_DIVISOR_HITS`](sequence/HOLLight/Example.ml#L581) | 1 |
| [`DYADIC_FIB_GCD`](sequence/HOLLight/Example.ml#L585) | 7 |
| [`DYADIC_PRIME_RANK_EXISTS`](sequence/HOLLight/Example.ml#L595) | 1 |
| [`DYADIC_LUCAS_HITS`](sequence/HOLLight/Example.ml#L599) | 26 |
| [`DYADIC_LUCAS_GCD`](sequence/HOLLight/Example.ml#L629) | 8 |
| [`lp_odd_double`](sequence/HOLLight/Example.ml#L647) | 1 |
| [`LUCAS_SIGNED_DOUBLE`](sequence/HOLLight/Example.ml#L651) | 5 |
| [`DYADIC_NEGATIVE_MULTIPLIER`](sequence/HOLLight/Example.ml#L660) | 2 |
| [`FIB_SIGN_REVERSAL`](sequence/HOLLight/Example.ml#L670) | 4 |
| [`POSITIVE_RANK_PERIOD`](sequence/HOLLight/Example.ml#L677) | 1 |
| [`DOUBLE_SIGN_RETURN`](sequence/HOLLight/Example.ml#L681) | 9 |
| [`NEGATIVE_RANK_PERIOD`](sequence/HOLLight/Example.ml#L693) | 10 |
| [`LUCAS_MODULUS_PERIOD`](sequence/HOLLight/Example.ml#L706) | 12 |
| [`DYADIC_DIVISOR_PERIOD`](sequence/HOLLight/Example.ml#L721) | 5 |
| [`FIB_RETURN_SHIFT`](sequence/HOLLight/Example.ml#L729) | 5 |
| [`FIB_PERIOD_TEST`](sequence/HOLLight/Example.ml#L737) | 20 |
| [`LUCAS_MODULUS_PERIOD_ALL`](sequence/HOLLight/Example.ml#L760) | 9 |
| [`PERIOD_FROM_RETURN`](sequence/HOLLight/Example.ml#L772) | 7 |
| [`PRIME_POWER_PERIOD_CERTIFICATE`](sequence/HOLLight/Example.ml#L782) | 19 |
| [`FIB_SIGNED_DOUBLE`](sequence/HOLLight/Example.ml#L811) | 2 |
| [`FIB_FIRST_HIT_SUCCESSOR`](sequence/HOLLight/Example.ml#L817) | 10 |
| [`FIB_MODULUS_PERIOD`](sequence/HOLLight/Example.ml#L840) | 17 |
| [`FIB_MODULUS_PERIOD_ALL`](sequence/HOLLight/Example.ml#L871) | 16 |
| [`LUCAS_FIB_ADD_COORDINATES`](sequence/HOLLight/Example.ml#L891) | 5 |
| [`FIB_MULTIPLE_EXPANSION`](sequence/HOLLight/Example.ml#L900) | 13 |
| [`FIB_QUOTIENT_SQUARE_TEST`](sequence/HOLLight/Example.ml#L918) | 31 |
| [`FIB_ODD_PRIME_LTE`](sequence/HOLLight/Example.ml#L977) | 23 |
| [`FIB_VALUATION_FROM_RANK`](sequence/HOLLight/Example.ml#L1004) | 7 |
| [`LUCAS_VALUATION_FROM_RANK`](sequence/HOLLight/Example.ml#L1015) | 11 |
| [`SIX_STEP_MOD_EIGHT`](sequence/HOLLight/Example.ml#L1036) | 4 |
| [`DYADIC_SEED_RESIDUES`](sequence/HOLLight/Example.ml#L1043) | 6 |
| [`LUCAS_TWO_VALUATION`](sequence/HOLLight/Example.ml#L1072) | 7 |
| [`FIB_TWO_VALUATION`](sequence/HOLLight/Example.ml#L1082) | 27 |
| [`TWO_POWER_RANK`](sequence/HOLLight/Example.ml#L1117) | 16 |
| [`ODD_PRIME_POWER_RANK`](sequence/HOLLight/Example.ml#L1136) | 16 |
| [`RANK_PRIME_FACTOR_TEST`](sequence/HOLLight/Example.ml#L1169) | 16 |
| [`SEMIPRIME_RANK_IFF`](sequence/HOLLight/Example.ml#L1189) | 9 |
| [`PRIME_INDEX_DIVISOR_RANK`](sequence/HOLLight/Example.ml#L1202) | 2 |
| [`PRIME_INDEX_PRIMITIVE_EXISTS`](sequence/HOLLight/Example.ml#L1207) | 3 |
| [`TWICE_PRIME_LUCAS_RANK`](sequence/HOLLight/Example.ml#L1213) | 5 |
| [`TWICE_PRIME_PRIMITIVE_EXISTS`](sequence/HOLLight/Example.ml#L1221) | 8 |
| [`WINDOW_SUM`](sequence/HOLLight/Example.ml#L1233) | 2 |
| [`STRIDE_SUM`](sequence/HOLLight/Example.ml#L1239) | 2 |
| [`SQUARE_SUM`](sequence/HOLLight/Example.ml#L1245) | 4 |
| [`EVEN_DOUBLE`](sequence/HOLLight/Example.ml#L1258) | 2 |
| [`GCD_SHIFT`](sequence/HOLLight/Example.ml#L1263) | 2 |
| [`COMMON_DIVISOR`](sequence/HOLLight/Example.ml#L1269) | 1 |
| [`LUCAS_COPRIME`](sequence/HOLLight/Example.ml#L1274) | 2 |
| [`FIB_GCD_REMAINDER`](sequence/HOLLight/Example.ml#L1279) | 3 |
| [`FIB_SHARED_DIVISOR`](sequence/HOLLight/Example.ml#L1285) | 1 |
| [`SIMULTANEOUS_RANKS`](sequence/HOLLight/Example.ml#L1289) | 2 |
| [`FIB_INDEX_RANK`](sequence/HOLLight/Example.ml#L1295) | 3 |
| [`FIB_DVD_IFF_INDEX`](sequence/HOLLight/Example.ml#L1301) | 1 |
| [`RANK_CERTIFICATE`](sequence/HOLLight/Example.ml#L1305) | 1 |
| [`RANK_TWELVE`](sequence/HOLLight/Example.ml#L1316) | 1 |
| [`RANK_SEVEN`](sequence/HOLLight/Example.ml#L1319) | 1 |
| [`SEVEN_AND_TWELVE`](sequence/HOLLight/Example.ml#L1322) | 2 |
| [`FIB_QUOTIENT_EXPANSION`](sequence/HOLLight/Example.ml#L1327) | 12 |
| [`FIB_QUOTIENT_DIVISOR_TEST`](sequence/HOLLight/Example.ml#L1343) | 16 |
| [`FIB_QUOTIENT_GCD`](sequence/HOLLight/Example.ml#L1362) | 2 |
| [`FIB_BLOCK_GROWTH`](sequence/HOLLight/Example.ml#L1367) | 8 |
| [`PRIME_MULTIPLIER_NEW_DIVISOR`](sequence/HOLLight/Example.ml#L1390) | 22 |
| [`PRIME_POWER_PRIMITIVE_EXISTS`](sequence/HOLLight/Example.ml#L1416) | 17 |
| [`STRIP_COMMON_STEP`](sequence/HOLLight/Example.ml#L1448) | 8 |
| [`STRIP_COMMON_SPEC`](sequence/HOLLight/Example.ml#L1460) | 16 |
| [`FIB_SIEVE_DIVISORS`](sequence/HOLLight/Example.ml#L1480) | 6 |
| [`PRIMITIVE_PART_SPEC`](sequence/HOLLight/Example.ml#L1499) | 21 |
| [`PRIMITIVE_PART_PRIME_POWERS`](sequence/HOLLight/Example.ml#L1525) | 5 |
| [`PRIMITIVE_PART_UNIT_IFF`](sequence/HOLLight/Example.ml#L1535) | 6 |
| [`DIVISOR_INDEX_GCD`](sequence/HOLLight/Example.ml#L1559) | 1 |
| [`PROPER_DIVISOR_SIEVE_SPEC`](sequence/HOLLight/Example.ml#L1563) | 12 |
| [`PROPER_DIVISOR_SIEVE_PRIME`](sequence/HOLLight/Example.ml#L1579) | 2 |
| [`PROPER_DIVISOR_SIEVE_DETECTS`](sequence/HOLLight/Example.ml#L1584) | 3 |
| [`PRIMITIVE_DIVISORS_THROUGH_256`](sequence/HOLLight/Example.ml#L1621) | 5 |
| [`PROPER_DIVISOR_SIEVE_AGREES`](sequence/HOLLight/Example.ml#L1630) | 4 |
| [`OLD_PRIME_POWER_LIFT`](sequence/HOLLight/Example.ml#L1637) | 18 |
| [`PRIMITIVE_CUT_OBSTRUCTION`](sequence/HOLLight/Example.ml#L1659) | 12 |
| [`PRIMITIVE_CUT_GROWTH`](sequence/HOLLight/Example.ml#L1675) | 4 |
| [`TWO_CUT_SIZE_BOUND`](sequence/HOLLight/Example.ml#L1700) | 10 |
| [`TWO_PRIME_SUPPORT_PRIMITIVE`](sequence/HOLLight/Example.ml#L1713) | 18 |
| [`TWO_PRIME_POWER_PRODUCT_PRIMITIVE`](sequence/HOLLight/Example.ml#L1735) | 6 |
| [`PRIMITIVE_QUOTIENT_CERTIFICATE`](sequence/HOLLight/Example.ml#L1745) | 4 |
| [`PREFIX_LCM_MULTIPLE`](sequence/HOLLight/Example.ml#L1765) | 4 |
| [`LCM_FACTOR_STEP`](sequence/HOLLight/Example.ml#L1783) | 1 |
| [`STRONG_DIVISIBILITY_FACTOR_STEP`](sequence/HOLLight/Example.ml#L1787) | 12 |
| [`STRONG_DIVISIBILITY_PREFIX_PRODUCT`](sequence/HOLLight/Example.ml#L1805) | 2 |
| [`STRONG_DIVISIBILITY_FACTORIZATION`](sequence/HOLLight/Example.ml#L1812) | 3 |
| [`FIB_LCM_FACTORIZATION`](sequence/HOLLight/Example.ml#L1820) | 2 |
| [`FIB_COFACTOR_LCM_SPEC`](sequence/HOLLight/Example.ml#L1825) | 20 |
| [`FIB_LCM_FACTOR_CERTIFICATE`](sequence/HOLLight/Example.ml#L1849) | 8 |
| [`TOTIENT_CUBIC_BOUND`](sequence/HOLLight/Example.ml#L1900) | 13 |
| [`DIVISOR_PRODUCT_MOEBIUS`](sequence/HOLLight/Example.ml#L1986) | 10 |
| [`STRONG_DIVISIBILITY_FACTOR_MOEBIUS`](sequence/HOLLight/Example.ml#L2007) | 6 |
| [`FIB_LCM_FACTOR_MOEBIUS`](sequence/HOLLight/Example.ml#L2019) | 2 |
| [`TOTIENT_DIVISOR_SUM`](sequence/HOLLight/Example.ml#L2025) | 1 |
| [`DIVISOR_SUM_MOEBIUS`](sequence/HOLLight/Example.ml#L2029) | 6 |
| [`TOTIENT_MOEBIUS_SUM`](sequence/HOLLight/Example.ml#L2039) | 2 |
| [`FIB_LCM_FACTOR_BINET`](sequence/HOLLight/Example.ml#L2093) | 8 |
| [`FIB_LCM_FACTOR_GROWTH`](sequence/HOLLight/Example.ml#L2156) | 19 |
| [`TOTIENT_PRIME_STEP`](sequence/HOLLight/Example.ml#L2188) | 10 |
| [`TOTIENT_GROWTH_CUTOFF`](sequence/HOLLight/Example.ml#L2201) | 12 |
| [`TOTIENT_EXPONENTIAL_THRESHOLD`](sequence/HOLLight/Example.ml#L2216) | 8 |
| [`FIB_LCM_FACTOR_GT_DOUBLE`](sequence/HOLLight/Example.ml#L2237) | 3 |
| [`FIBONACCI_CARMICHAEL`](sequence/HOLLight/Example.ml#L2243) | 5 |
| [`FIBONACCI_PRIMITIVE_IFF`](sequence/HOLLight/Example.ml#L2251) | 3 |
| [`PRIMITIVE_SIEVE_EXCEPTIONS`](sequence/HOLLight/Example.ml#L2258) | 4 |
| [`LUCAS_HIT_FROM_RANK`](sequence/HOLLight/Example.ml#L2273) | 6 |
| [`LUCAS_PRIMITIVE_RANK`](sequence/HOLLight/Example.ml#L2283) | 33 |
| [`LUCAS_POSITIVE_PRIMITIVE_RANK`](sequence/HOLLight/Example.ml#L2319) | 10 |
| [`LUCAS_PRIMITIVE_PART_DIVIDES`](sequence/HOLLight/Example.ml#L2333) | 4 |
| [`LUCAS_PRIMITIVE_PRIME_POWERS`](sequence/HOLLight/Example.ml#L2340) | 6 |
| [`LUCAS_PRIMITIVE_IFF`](sequence/HOLLight/Example.ml#L2351) | 3 |
| [`LUCAS_POSITIVE_PRIMITIVE_IFF`](sequence/HOLLight/Example.ml#L2357) | 4 |
| [`GEOMETRIC_PRODUCT_FLOOR`](sequence/HOLLight/Example.ml#L2379) | 9 |
| [`SIGNED_CORRECTION_PRODUCT_FLOOR`](sequence/HOLLight/Example.ml#L2403) | 4 |
| [`BINET_DENOMINATOR_STEP`](sequence/HOLLight/Example.ml#L2416) | 1 |
| [`BINET_DENOMINATOR_GROWTH`](sequence/HOLLight/Example.ml#L2420) | 5 |
| [`BINET_CORRECTION_PRODUCT_FLOOR`](sequence/HOLLight/Example.ml#L2440) | 5 |
| [`BINET_ROOT_BRACKET`](sequence/HOLLight/Example.ml#L2460) | 4 |
| [`FIB_PRIME_POWER_RANK_IFF`](sequence/HOLLight/Example.ml#L2476) | 16 |
| [`FIB_DVD_LIST_LCM`](sequence/HOLLight/Example.ml#L2511) | 19 |
| [`FIB_LIST_LCM_DVD_IFF`](sequence/HOLLight/Example.ml#L2534) | 1 |
| [`FIB_LIST_LCM_REDUNDANT`](sequence/HOLLight/Example.ml#L2539) | 2 |
| [`FIB_PREFIX_LCM_STRICT`](sequence/HOLLight/Example.ml#L2569) | 12 |
| [`FIB_LIST_LCM_ANTICHAIN_UNIQUE`](sequence/HOLLight/Example.ml#L2600) | 4 |
| [`SAMPLED_RANK_HITS`](sequence/HOLLight/Example.ml#L2612) | 4 |
| [`SAMPLED_RANK_LCM`](sequence/HOLLight/Example.ml#L2629) | 10 |
| [`SAMPLED_PRIMITIVE_RANKS`](sequence/HOLLight/Example.ml#L2642) | 15 |
| [`SAMPLED_PRIMITIVE_IFF`](sequence/HOLLight/Example.ml#L2671) | 15 |
| [`SAMPLED_SHARED_DIVISOR`](sequence/HOLLight/Example.ml#L2694) | 1 |
| [`SAMPLED_RANK_COFACTOR`](sequence/HOLLight/Example.ml#L2698) | 18 |
| [`SAMPLED_SIEVE_DIVISORS`](sequence/HOLLight/Example.ml#L2726) | 21 |
| [`SAMPLED_SIEVE_PRIME_POWERS`](sequence/HOLLight/Example.ml#L2752) | 5 |
| [`SAMPLED_SIEVE_UNIT_IFF`](sequence/HOLLight/Example.ml#L2772) | 1 |
| [`SAMPLED_SIEVE_STRIDE_MULTIPLE`](sequence/HOLLight/Example.ml#L2778) | 7 |
| [`SAMPLED_SIEVE_COFACTORS`](sequence/HOLLight/Example.ml#L2788) | 21 |
| [`SAMPLED_SIEVE_SAME_SUPPORT`](sequence/HOLLight/Example.ml#L2814) | 4 |
| [`SAMPLED_SIEVE_GCD`](sequence/HOLLight/Example.ml#L2823) | 9 |
| [`FIB_RANK_BASIS_WITNESSES`](sequence/HOLLight/Example.ml#L2840) | 12 |
| [`FIB_RANK_BASIS_COPRIME`](sequence/HOLLight/Example.ml#L2855) | 7 |
| [`SAMPLED_SIEVE_RANK_CUT`](sequence/HOLLight/Example.ml#L2865) | 24 |
| [`SAMPLED_SIEVE_COPRIME_TEST`](sequence/HOLLight/Example.ml#L2894) | 5 |
| [`SAMPLED_SIEVE_DVD_TEST`](sequence/HOLLight/Example.ml#L2915) | 19 |
| [`SAMPLED_SIEVE_EQ_TEST`](sequence/HOLLight/Example.ml#L2938) | 4 |
| [`LCM_PRIME_COFACTOR_EQ`](sequence/HOLLight/Example.ml#L2946) | 24 |
| [`SAMPLED_SIEVE_REGULAR_DVD`](sequence/HOLLight/Example.ml#L2974) | 8 |
| [`SAMPLED_SIEVE_REGULAR_EQ`](sequence/HOLLight/Example.ml#L2987) | 10 |
| [`LCM_COMPLEMENT_PRODUCT`](sequence/HOLLight/Example.ml#L3003) | 11 |
| [`LCM_COMPLEMENT_FULL`](sequence/HOLLight/Example.ml#L3017) | 6 |
| [`SAMPLED_CUT_COVERED_IFF`](sequence/HOLLight/Example.ml#L3030) | 18 |
| [`SAMPLED_SIEVE_COMPLETE_DVD`](sequence/HOLLight/Example.ml#L3052) | 8 |
| [`SAMPLED_SIEVE_COMPLETE_EQ`](sequence/HOLLight/Example.ml#L3065) | 4 |
| [`EXCEPTIONAL_CUT_UNIQUE`](sequence/HOLLight/Example.ml#L3075) | 6 |
| [`SAMPLED_CUT_COPRIME`](sequence/HOLLight/Example.ml#L3085) | 6 |
| [`SAMPLED_SIEVE_SIGNATURE_EQ`](sequence/HOLLight/Example.ml#L3095) | 10 |
| [`SAMPLED_SIGNATURE_COUNT`](sequence/HOLLight/Example.ml#L3116) | 2 |
| [`SAMPLED_SIEVE_ONE_CUT_EQ`](sequence/HOLLight/Example.ml#L3133) | 15 |
| [`STRIDE_RANK_UNRANK`](sequence/HOLLight/Example.ml#L3165) | 8 |
| [`STRIDE_UNRANK_RANK`](sequence/HOLLight/Example.ml#L3177) | 12 |
| [`CUT_CLASS_FLEXIBLE`](sequence/HOLLight/Example.ml#L3193) | 1 |
| [`STRIDE_BOX_COUNT`](sequence/HOLLight/Example.ml#L3207) | 3 |
| [`STRIDE_MOMENT_JOIN`](sequence/HOLLight/Example.ml#L3226) | 4 |
| [`STRIDE_CLASS_MOMENTS`](sequence/HOLLight/Example.ml#L3233) | 9 |
| [`STRIDE_PAIR_COLLISIONS`](sequence/HOLLight/Example.ml#L3247) | 2 |
| [`STRIDE_WEIGHTS_BOX_SIZES`](sequence/HOLLight/Example.ml#L3258) | 7 |
| [`STRIDE_DISTINCT_PAIRS`](sequence/HOLLight/Example.ml#L3268) | 4 |
| [`INVERSE_MARKER_PRIME`](sequence/HOLLight/Example.ml#L3281) | 7 |
| [`SAMPLED_SIEVE_INVERSE_POSITION`](sequence/HOLLight/Example.ml#L3292) | 8 |
| [`INVERSE_STRIDE_FACTORIZATION`](sequence/HOLLight/Example.ml#L3304) | 6 |
| [`COMPLEMENTARY_STRIDE_DVD`](sequence/HOLLight/Example.ml#L3313) | 4 |
| [`SAMPLED_SIEVE_INVERSE_STRIDE`](sequence/HOLLight/Example.ml#L3320) | 4 |
| [`SAMPLED_SIEVE_STRIDE_MONOTONE`](sequence/HOLLight/Example.ml#L3328) | 5 |
| [`SAMPLED_SIEVE_INVERSE_IMAGE`](sequence/HOLLight/Example.ml#L3337) | 8 |
| [`INVERSE_BATCH_DVD`](sequence/HOLLight/Example.ml#L3359) | 2 |
| [`INVERSE_BATCH_TARGET`](sequence/HOLLight/Example.ml#L3364) | 3 |
| [`SAMPLED_SIEVE_MIXED_TEST`](sequence/HOLLight/Example.ml#L3370) | 4 |
| [`INVERSE_BATCH_FEASIBLE`](sequence/HOLLight/Example.ml#L3379) | 8 |
| [`MIXED_STRIDE_EXCLUSIONS`](sequence/HOLLight/Example.ml#L3398) | 1 |
| [`STRIDE_TALLY_SPLIT`](sequence/HOLLight/Example.ml#L3410) | 6 |
| [`STRIDE_EXCLUSION_COUNT`](sequence/HOLLight/Example.ml#L3419) | 2 |
| [`STRIDE_DIVISOR_QUOTIENT`](sequence/HOLLight/Example.ml#L3424) | 9 |

### Integer recurrence determinants and Cassini identities

| HOL Light declaration | Proof lines |
|---|---|
| [`PELL_BRACKET_ERRORS`](determinants/HOLLight/Example.ml#L7) | 2 |
| [`PELL_BRACKET_NORM`](determinants/HOLLight/Example.ml#L13) | 1 |
| [`PELL_BRACKET_PARAMETERIZATION`](determinants/HOLLight/Example.ml#L37) | 6 |
| [`PELL_BRACKET_MINIMUM`](determinants/HOLLight/Example.ml#L48) | 7 |
| [`PELL_BRACKET_SPECTRUM`](determinants/HOLLight/Example.ml#L60) | 5 |
| [`PELL_BRACKET_REFINE`](determinants/HOLLight/Example.ml#L69) | 4 |
| [`DET_STEP`](determinants/HOLLight/Example.ml#L95) | 2 |
| [`DET_SHIFT`](determinants/HOLLight/Example.ml#L101) | 5 |
| [`DET_INITIAL`](determinants/HOLLight/Example.ml#L110) | 3 |
| [`DET_ZERO_PERSISTS`](determinants/HOLLight/Example.ml#L117) | 1 |
| [`DET_CASSINI_GENERAL`](determinants/HOLLight/Example.ml#L121) | 4 |
| [`DET_QUADRATIC_INVARIANT`](determinants/HOLLight/Example.ml#L128) | 4 |
| [`DET_SEQ_FOLLOWS`](determinants/HOLLight/Example.ml#L136) | 1 |
| [`DET_FIB_CASSINI`](determinants/HOLLight/Example.ml#L140) | 2 |
| [`DET_LUCAS_CASSINI`](determinants/HOLLight/Example.ml#L147) | 2 |
| [`DET_FIB_LUCAS_DET`](determinants/HOLLight/Example.ml#L152) | 2 |
| [`DET_GENERAL_GAP`](determinants/HOLLight/Example.ml#L162) | 6 |
| [`DET_SHIFTED_MINOR`](determinants/HOLLight/Example.ml#L172) | 7 |
| [`DET_RECURRENCE_VAJDA`](determinants/HOLLight/Example.ml#L184) | 7 |
| [`DET_RECURRENCE_CATALAN`](determinants/HOLLight/Example.ml#L196) | 3 |
| [`DET_DET_GAP`](determinants/HOLLight/Example.ml#L208) | 3 |
| [`DET_DOCAGNE`](determinants/HOLLight/Example.ml#L215) | 4 |
| [`DET_VAJDA`](determinants/HOLLight/Example.ml#L223) | 3 |
| [`DET_CATALAN`](determinants/HOLLight/Example.ml#L231) | 3 |
| [`DET_NEIGHBOR_COORDINATES`](determinants/HOLLight/Example.ml#L245) | 1 |
| [`DET_NEIGHBOR_INVERSE`](determinants/HOLLight/Example.ml#L250) | 1 |
| [`DET_INTERVAL_PARAMETERIZATION`](determinants/HOLLight/Example.ml#L255) | 5 |
| [`DET_MEDIANT_CHILDREN`](determinants/HOLLight/Example.ml#L264) | 1 |
| [`DET_MEDIANT_COMPARE`](determinants/HOLLight/Example.ml#L268) | 1 |
| [`DET_NEIGHBOR_MINIMUM`](determinants/HOLLight/Example.ml#L272) | 7 |
| [`DET_UNSIGNED_MINIMUM`](determinants/HOLLight/Example.ml#L292) | 10 |
| [`DET_DENOMINATOR_SPECTRUM`](determinants/HOLLight/Example.ml#L306) | 5 |
| [`DET_COORDINATE_DIVISORS`](determinants/HOLLight/Example.ml#L315) | 1 |
| [`DET_SECOND_DENOMINATOR`](determinants/HOLLight/Example.ml#L320) | 15 |
| [`DET_FIB_FRACTION_UNIT`](determinants/HOLLight/Example.ml#L357) | 3 |
| [`DET_FIB_MEDIANT_INSIDE`](determinants/HOLLight/Example.ml#L371) | 5 |
| [`DET_FIB_FRACTION_MINIMUM`](determinants/HOLLight/Example.ml#L379) | 5 |
| [`DET_FIB_FRACTION_THRESHOLD`](determinants/HOLLight/Example.ml#L387) | 3 |
| [`DET_WEIGHTS_POSITIVE`](determinants/HOLLight/Example.ml#L417) | 2 |
| [`DET_SEARCH_WEIGHTS`](determinants/HOLLight/Example.ml#L422) | 9 |
| [`DET_WEIGHTS_INJECTIVE`](determinants/HOLLight/Example.ml#L434) | 4 |
| [`DET_SEARCH_RECONSTRUCT`](determinants/HOLLight/Example.ml#L446) | 15 |
| [`DET_WEIGHTS_PRIMITIVE`](determinants/HOLLight/Example.ml#L465) | 6 |
| [`DET_WALK_COORDINATES`](determinants/HOLLight/Example.ml#L474) | 2 |
| [`DET_FRACTION_SEARCH`](determinants/HOLLight/Example.ml#L484) | 15 |
| [`DET_WALK_INJECTIVE`](determinants/HOLLight/Example.ml#L509) | 3 |
| [`DET_WALK_RANGE`](determinants/HOLLight/Example.ml#L515) | 5 |
| [`DET_ZIGZAG_WEIGHTS`](determinants/HOLLight/Example.ml#L528) | 2 |
| [`DET_ZIGZAG_FRACTIONS`](determinants/HOLLight/Example.ml#L534) | 1 |
| [`DET_ZIGZAG_LENGTH`](determinants/HOLLight/Example.ml#L538) | 1 |
| [`DET_WEIGHTS_ENVELOPE`](determinants/HOLLight/Example.ml#L542) | 7 |
| [`DET_WALK_DENOMINATOR_BOUND`](determinants/HOLLight/Example.ml#L564) | 5 |
| [`DET_WALK_DENOMINATOR_MAXIMUM`](determinants/HOLLight/Example.ml#L572) | 4 |

### Exact arithmetic in the golden-ratio basis

| HOL Light declaration | Proof lines |
|---|---|
| [`GOLD_MUL_ONE`](golden/HOLLight/Example.ml#L7) | 2 |
| [`GOLD_MUL_ASSOC`](golden/HOLLight/Example.ml#L12) | 2 |
| [`GOLD_POWER_ADD`](golden/HOLLight/Example.ml#L21) | 2 |
| [`GOLD_DIGIT_VALUE_BOUND`](golden/HOLLight/Example.ml#L36) | 2 |
| [`GOLD_BINARY_POWER_CORRECT`](golden/HOLLight/Example.ml#L41) | 3 |
| [`GOLD_PHI_POWER`](golden/HOLLight/Example.ml#L55) | 6 |
| [`GOLD_FIB_FROM_BITS`](golden/HOLLight/Example.ml#L67) | 3 |
| [`GOLD_FIB_HUNDRED`](golden/HOLLight/Example.ml#L74) | 15 |
| [`GOLD_DECODE_BITS`](golden/HOLLight/Example.ml#L99) | 6 |
| [`GOLD_BINARY_WIDTH`](golden/HOLLight/Example.ml#L108) | 12 |
| [`GOLD_FAST_POWER_CORRECT`](golden/HOLLight/Example.ml#L124) | 1 |
| [`GOLD_FAST_FIB_PAIR_CORRECT`](golden/HOLLight/Example.ml#L129) | 1 |
| [`GOLD_MUL_COMM`](golden/HOLLight/Example.ml#L150) | 1 |
| [`GOLD_CONJ_INVOLUTION`](golden/HOLLight/Example.ml#L153) | 1 |
| [`GOLD_CONJ_PRODUCT`](golden/HOLLight/Example.ml#L156) | 1 |
| [`GOLD_NORM_CONJUGATE`](golden/HOLLight/Example.ml#L159) | 1 |
| [`GOLD_NORM_PRODUCT`](golden/HOLLight/Example.ml#L162) | 1 |
| [`GOLD_DISCRIMINANT`](golden/HOLLight/Example.ml#L165) | 1 |
| [`GOLD_TRACE_SQUARE`](golden/HOLLight/Example.ml#L168) | 1 |
| [`GOLD_TRACE_CUBE`](golden/HOLLight/Example.ml#L171) | 1 |
| [`GOLD_POWER_DOUBLE`](golden/HOLLight/Example.ml#L174) | 1 |
| [`GOLD_POWER_ODD`](golden/HOLLight/Example.ml#L178) | 1 |
| [`GOLD_NORM_POWER`](golden/HOLLight/Example.ml#L182) | 2 |
| [`GOLD_PHI_COEFFICIENT`](golden/HOLLight/Example.ml#L187) | 1 |
| [`GOLD_PHI_NORM_SIGN`](golden/HOLLight/Example.ml#L192) | 1 |
| [`GOLD_PHI_TRACE_IDENTITY`](golden/HOLLight/Example.ml#L196) | 2 |
| [`GOLD_PHI_COORDINATES`](golden/HOLLight/Example.ml#L204) | 1 |
| [`GOLD_PHI_HEIGHT_STRICT`](golden/HOLLight/Example.ml#L208) | 3 |
| [`GOLD_UNIT_DESCENT`](golden/HOLLight/Example.ml#L214) | 9 |
| [`GOLD_UNIT_CLASSIFICATION`](golden/HOLLight/Example.ml#L250) | 9 |
| [`GOLD_TRACE_LIFT`](golden/HOLLight/Example.ml#L263) | 15 |
| [`GOLD_SQUARE_WITNESS_CLASSIFICATION`](golden/HOLLight/Example.ml#L282) | 7 |
| [`GOLD_FIBONACCI_SQUARE_TEST`](golden/HOLLight/Example.ml#L293) | 6 |
| [`GOLD_SQUARE_TESTS_OVERLAP`](golden/HOLLight/Example.ml#L302) | 14 |
| [`GOLD_SQUARE_CHECK_SPEC`](golden/HOLLight/Example.ml#L338) | 9 |
| [`GOLD_FIBONACCI_CHECK_SPEC`](golden/HOLLight/Example.ml#L358) | 3 |
| [`GOLD_SQUARE_CHECK_EXAMPLE`](golden/HOLLight/Example.ml#L374) | 2 |
| [`GOLD_TRACE_LUCAS`](golden/HOLLight/Example.ml#L383) | 7 |
| [`GOLD_LUCAS_FIB_CLASSIFICATION`](golden/HOLLight/Example.ml#L393) | 1 |
| [`GOLD_LUCAS_COMPANION_TEST`](golden/HOLLight/Example.ml#L412) | 1 |
| [`GOLD_LUCAS_COMPANION_UNIQUE`](golden/HOLLight/Example.ml#L428) | 3 |
| [`GOLD_LUCAS_CHECK_SPEC`](golden/HOLLight/Example.ml#L438) | 6 |
| [`GOLD_LUCAS_CHECK_EXAMPLE`](golden/HOLLight/Example.ml#L447) | 2 |
| [`GOLD_LUCAS_INDEX_UNIQUE`](golden/HOLLight/Example.ml#L452) | 7 |

### Modular Fibonacci periods, ranks and finite return bounds

| HOL Light declaration | Proof lines |
|---|---|
| [`CYCLE_INDEX_REDUCTION`](periods/HOLLight/Example.ml#L5) | 7 |
| [`CYCLE_RETURN_CERTIFICATE`](periods/HOLLight/Example.ml#L16) | 4 |
| [`FIVE_SEED_CERTIFICATES`](periods/HOLLight/Example.ml#L59) | 1 |
| [`FIVE_SEED_RETURN`](periods/HOLLight/Example.ml#L65) | 8 |
| [`FIVE_SEED_PERIOD`](periods/HOLLight/Example.ml#L81) | 2 |
| [`FIVE_SEED_PERIOD_IFF`](periods/HOLLight/Example.ml#L86) | 4 |
| [`FIVE_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L93) | 8 |
| [`FIVE_CYCLE_COVER`](periods/HOLLight/Example.ml#L104) | 2 |
| [`FIVE_CYCLE_POSITIONS`](periods/HOLLight/Example.ml#L110) | 1 |
| [`FIVE_UNIQUE_PHASE`](periods/HOLLight/Example.ml#L116) | 9 |
| [`FIVE_CYCLE_COUNTS`](periods/HOLLight/Example.ml#L132) | 2 |
| [`PERIOD_ITER_REDUCTION`](periods/HOLLight/Example.ml#L145) | 3 |
| [`PERIOD_GAP_CONG`](periods/HOLLight/Example.ml#L171) | 5 |
| [`PERIOD_RETURN_GCD`](periods/HOLLight/Example.ml#L184) | 2 |
| [`LUCAS_RETURN_8`](periods/HOLLight/Example.ml#L194) | 1 |
| [`LUCAS_RETURN_12`](periods/HOLLight/Example.ml#L196) | 1 |
| [`LUCAS_RETURN_24`](periods/HOLLight/Example.ml#L198) | 1 |
| [`FIB_RETURN_8`](periods/HOLLight/Example.ml#L200) | 1 |
| [`FIB_RETURN_12`](periods/HOLLight/Example.ml#L202) | 1 |
| [`FIB_RETURN_24`](periods/HOLLight/Example.ml#L204) | 1 |
| [`CYCLE_ORDER_EXISTS`](periods/HOLLight/Example.ml#L207) | 3 |
| [`DIVISOR_COVER_24`](periods/HOLLight/Example.ml#L213) | 8 |
| [`CYCLE_EXACT_24`](periods/HOLLight/Example.ml#L223) | 4 |
| [`LUCAS_EXACT_24_DIVISORS`](periods/HOLLight/Example.ml#L231) | 2 |
| [`FIB_EXACT_24_DIVISORS`](periods/HOLLight/Example.ml#L237) | 2 |
| [`FIB_EXACT_24_MODULI`](periods/HOLLight/Example.ml#L256) | 3 |
| [`LUCAS_EXACT_24_MODULI`](periods/HOLLight/Example.ml#L263) | 3 |
| [`PERIOD_RETURNS_GCD_INDEX`](periods/HOLLight/Example.ml#L271) | 3 |
| [`PERIOD_FACTOR_STRONG_DIVISIBILITY`](periods/HOLLight/Example.ml#L278) | 2 |
| [`PERIOD_FACTOR_INDEX_DIVIDES`](periods/HOLLight/Example.ml#L284) | 3 |
| [`PERIOD_LINEAR_8`](periods/HOLLight/Example.ml#L309) | 1 |
| [`PERIOD_LINEAR_12`](periods/HOLLight/Example.ml#L310) | 1 |
| [`PERIOD_LINEAR_24`](periods/HOLLight/Example.ml#L311) | 1 |
| [`PERIOD_FACTOR_8_ALL`](periods/HOLLight/Example.ml#L322) | 3 |
| [`PERIOD_FACTOR_12_ALL`](periods/HOLLight/Example.ml#L327) | 3 |
| [`PERIOD_FACTOR_24_ALL`](periods/HOLLight/Example.ml#L332) | 3 |
| [`PERIOD_EXACT_24_ALL`](periods/HOLLight/Example.ml#L337) | 3 |
| [`PERIOD_SEED_WEIGHT_BOUND`](periods/HOLLight/Example.ml#L346) | 2 |
| [`PERIOD_SEED_WEIGHT_FIVE`](periods/HOLLight/Example.ml#L351) | 4 |
| [`PERIOD_PRIMITIVE_WEIGHT`](periods/HOLLight/Example.ml#L358) | 12 |
| [`PERIOD_PRIMITIVE_24_CLASS`](periods/HOLLight/Example.ml#L374) | 5 |
| [`PERIOD_WEIGHT_ZERO`](periods/HOLLight/Example.ml#L386) | 1 |
| [`PERIOD_LARGEST_24_MODULUS`](periods/HOLLight/Example.ml#L390) | 6 |
| [`PERIOD_PRIME_COVER`](periods/HOLLight/Example.ml#L403) | 8 |
| [`PERIOD_EXACT_PRIME_CUTS`](periods/HOLLight/Example.ml#L415) | 19 |
| [`PERIOD_SEED_PRIME_PREIMAGE`](periods/HOLLight/Example.ml#L438) | 3 |
| [`PERIOD_FACTOR_POSITIVE`](periods/HOLLight/Example.ml#L462) | 11 |
| [`PERIOD_SEED_MAXIMUM_PREIMAGE`](periods/HOLLight/Example.ml#L476) | 4 |
| [`PERIOD_SEED_PREIMAGE_EXISTS`](periods/HOLLight/Example.ml#L485) | 12 |
| [`PERIOD_SEED_PREIMAGE_SIEVE`](periods/HOLLight/Example.ml#L511) | 12 |
| [`PERIOD_SEED_MODULI_COMPLETE`](periods/HOLLight/Example.ml#L534) | 9 |
| [`PERIOD_SEED_FIFTEEN_EXAMPLES`](periods/HOLLight/Example.ml#L547) | 29 |
| [`PERIOD_ZERO_SEED_PREIMAGE`](periods/HOLLight/Example.ml#L577) | 6 |
| [`PERIOD_MODULI_PARTITION`](periods/HOLLight/Example.ml#L587) | 16 |
| [`PERIOD_MODULUS_COUNT_SUM`](periods/HOLLight/Example.ml#L608) | 11 |
| [`PERIOD_MODULUS_COUNT_MOBIUS`](periods/HOLLight/Example.ml#L626) | 9 |
| [`PERIOD_MODULUS_COUNT_24_FORMULA`](periods/HOLLight/Example.ml#L640) | 30 |
| [`PERIOD_MODULUS_COUNT_TWENTY_FOUR`](periods/HOLLight/Example.ml#L672) | 22 |
| [`ODD_POWER_RETURN_TEST`](periods/HOLLight/Example.ml#L704) | 25 |
| [`PERIOD_RETAINED_IFF`](periods/HOLLight/Example.ml#L737) | 9 |
| [`ODD_POWER_PERIOD_RETAINED`](periods/HOLLight/Example.ml#L750) | 6 |
| [`WALL_SUN_SUN_SQUARE_TEST`](periods/HOLLight/Example.ml#L761) | 3 |
| [`PERIOD_ORBIT_ADD`](periods/HOLLight/Example.ml#L770) | 1 |
| [`PERIOD_RETURN_SHIFT`](periods/HOLLight/Example.ml#L774) | 1 |
| [`PERIOD_RETURN_MULTIPLE`](periods/HOLLight/Example.ml#L778) | 2 |
| [`PERIOD_REDUCE_INDEX`](periods/HOLLight/Example.ml#L783) | 2 |
| [`PERIOD_RETURN_IFF_MULTIPLE`](periods/HOLLight/Example.ml#L788) | 4 |
| [`PERIOD_RETURN_PROJECT`](periods/HOLLight/Example.ml#L796) | 1 |
| [`PERIOD_RETURN_LCM`](periods/HOLLight/Example.ml#L800) | 1 |
| [`PERIOD_EXACT_UNIQUE`](periods/HOLLight/Example.ml#L804) | 1 |
| [`PERIOD_EXACT_MONO`](periods/HOLLight/Example.ml#L808) | 1 |
| [`PERIOD_EXACT_LCM`](periods/HOLLight/Example.ml#L812) | 1 |
| [`PERIOD_EXACT_CERTIFICATE`](periods/HOLLight/Example.ml#L816) | 5 |
| [`PERIOD_ORBIT_COMMUTES`](periods/HOLLight/Example.ml#L825) | 1 |
| [`PERIOD_SEED_SAME_RESIDUES`](periods/HOLLight/Example.ml#L829) | 1 |
| [`PERIOD_EXACT_SAME_RESIDUES`](periods/HOLLight/Example.ml#L833) | 1 |
| [`PERIOD_RETURN_ADVANCE`](periods/HOLLight/Example.ml#L843) | 2 |
| [`PERIOD_EXACT_ADVANCE`](periods/HOLLight/Example.ml#L848) | 1 |
| [`PERIOD_EXACT_ORBIT`](periods/HOLLight/Example.ml#L852) | 1 |
| [`PERIOD_PHASE_COLLISION`](periods/HOLLight/Example.ml#L856) | 4 |
| [`PERIOD_PHASE_DISTINCT`](periods/HOLLight/Example.ml#L864) | 7 |
| [`PERIOD_EXACT_CYCLE_MEMBER`](periods/HOLLight/Example.ml#L878) | 2 |
| [`PERIOD_PHASE_UNIQUE`](periods/HOLLight/Example.ml#L884) | 2 |
| [`PERIOD_ORBIT_STRIDE`](periods/HOLLight/Example.ml#L890) | 1 |
| [`PERIOD_SAMPLED_RETURNS`](periods/HOLLight/Example.ml#L909) | 1 |
| [`PERIOD_SAMPLED_FORMULA`](periods/HOLLight/Example.ml#L916) | 6 |
| [`PERIOD_SAMPLED_SPECTRUM`](periods/HOLLight/Example.ml#L925) | 8 |
| [`PERIOD_SEED_SUPERPOSITION`](periods/HOLLight/Example.ml#L940) | 3 |
| [`PERIOD_RETURN_SEED_ACTION`](periods/HOLLight/Example.ml#L951) | 2 |
| [`PERIOD_FIB_RETURN_UNIVERSAL`](periods/HOLLight/Example.ml#L956) | 6 |
| [`PERIOD_SEED_DIVIDES_PISANO`](periods/HOLLight/Example.ml#L965) | 1 |
| [`PERIOD_UNIVERSAL_RETURN_TIMES`](periods/HOLLight/Example.ml#L969) | 1 |
| [`PERIOD_PISANO_TWO`](periods/HOLLight/Example.ml#L1008) | 1 |
| [`PERIOD_PISANO_THREE`](periods/HOLLight/Example.ml#L1011) | 1 |
| [`PERIOD_PISANO_FIVE`](periods/HOLLight/Example.ml#L1014) | 1 |
| [`PERIOD_LUCAS_DECIMAL`](periods/HOLLight/Example.ml#L1017) | 1 |
| [`PERIOD_PRIME_GROWTH_CERTIFICATE`](periods/HOLLight/Example.ml#L1036) | 11 |
| [`PERIOD_PISANO_FOUR`](periods/HOLLight/Example.ml#L1072) | 1 |
| [`PERIOD_PISANO_SIX`](periods/HOLLight/Example.ml#L1075) | 1 |
| [`PERIOD_PISANO_TEN`](periods/HOLLight/Example.ml#L1078) | 1 |
| [`PERIOD_PISANO_TWELVE`](periods/HOLLight/Example.ml#L1081) | 1 |
| [`PERIOD_PISANO_EIGHT`](periods/HOLLight/Example.ml#L1084) | 1 |
| [`PERIOD_PISANO_NINE`](periods/HOLLight/Example.ml#L1087) | 1 |
| [`PERIOD_PISANO_TWENTY_SEVEN`](periods/HOLLight/Example.ml#L1090) | 1 |
| [`PERIOD_PISANO_TWENTY_FIVE`](periods/HOLLight/Example.ml#L1093) | 1 |
| [`PERIOD_PISANO_HUNDRED`](periods/HOLLight/Example.ml#L1096) | 1 |
| [`PERIOD_PISANO_ONE_TWENTY_FIVE`](periods/HOLLight/Example.ml#L1099) | 1 |
| [`PERIOD_PISANO_THOUSAND`](periods/HOLLight/Example.ml#L1102) | 1 |
| [`PERIOD_PISANO_TEN_THOUSAND`](periods/HOLLight/Example.ml#L1105) | 5 |
| [`PERIOD_SCALE_ORBIT`](periods/HOLLight/Example.ml#L1117) | 2 |
| [`PERIOD_RETURN_SCALED_SEED`](periods/HOLLight/Example.ml#L1122) | 3 |
| [`PERIOD_EXACT_SCALED_SEED`](periods/HOLLight/Example.ml#L1128) | 1 |
| [`PERIOD_EXACT_SCALED_FIBONACCI`](periods/HOLLight/Example.ml#L1132) | 2 |
| [`PERIOD_EXACT_PRIMITIVE_SEED`](periods/HOLLight/Example.ml#L1137) | 3 |
| [`PERIOD_SCALED_FIBONACCI_SPECTRUM`](periods/HOLLight/Example.ml#L1144) | 9 |
| [`PERIOD_LUCAS_RETURN_REDUCED`](periods/HOLLight/Example.ml#L1157) | 6 |
| [`PERIOD_LUCAS_RETURN_COPRIME_FIVE`](periods/HOLLight/Example.ml#L1166) | 3 |
| [`PERIOD_LUCAS_EXACT_COPRIME_FIVE`](periods/HOLLight/Example.ml#L1172) | 1 |
| [`PERIOD_LUCAS_PERIOD_BOUNDS`](periods/HOLLight/Example.ml#L1176) | 4 |
| [`PERIOD_LUCAS_FIVE`](periods/HOLLight/Example.ml#L1184) | 1 |
| [`PERIOD_SEED_SUM_ORBIT`](periods/HOLLight/Example.ml#L1190) | 1 |
| [`PERIOD_RETURN_SEED_SUM_CANCEL`](periods/HOLLight/Example.ml#L1194) | 1 |
| [`PERIOD_SEED_CONTENT_ORBIT`](periods/HOLLight/Example.ml#L1198) | 1 |
| [`PERIOD_BOUNDED_PAIR_RETURN`](periods/HOLLight/Example.ml#L1219) | 14 |
| [`PERIOD_BOUNDED_EXACT`](periods/HOLLight/Example.ml#L1236) | 10 |
| [`PERIOD_FIB_PAIR`](periods/HOLLight/Example.ml#L1252) | 2 |
| [`PERIOD_FIB_PERIOD`](periods/HOLLight/Example.ml#L1257) | 3 |
| [`PERIOD_FIB_MOD_TWO`](periods/HOLLight/Example.ml#L1263) | 1 |
| [`PERIOD_FIB_MOD_FIVE`](periods/HOLLight/Example.ml#L1267) | 1 |
| [`PERIOD_FIB_LAST_DIGIT`](periods/HOLLight/Example.ml#L1271) | 1 |
| [`PERIOD_BOUNDED_INDEX_REDUCTION`](periods/HOLLight/Example.ml#L1275) | 2 |
| [`PERIOD_POSITIVE_RETURN`](periods/HOLLight/Example.ml#L1280) | 2 |
| [`PERIOD_BOUNDED_FIRST_HIT`](periods/HOLLight/Example.ml#L1285) | 4 |
| [`PERIOD_FIB_EVEN_IFF`](periods/HOLLight/Example.ml#L1303) | 5 |
| [`PERIOD_FIB_FIVE_IFF`](periods/HOLLight/Example.ml#L1311) | 7 |
| [`PERIOD_SEED_SEQUENCE_SHIFT_IFF`](periods/HOLLight/Example.ml#L1321) | 6 |
| [`PERIOD_FIB_SEQUENCE_SHIFT_IFF`](periods/HOLLight/Example.ml#L1331) | 2 |
| [`PERIOD_SEED_ONE_IFF`](periods/HOLLight/Example.ml#L1336) | 2 |
| [`PERIOD_FIB_RETURN_GCD`](periods/HOLLight/Example.ml#L1355) | 1 |
| [`PERIOD_FIB_GCD_POSITIVE`](periods/HOLLight/Example.ml#L1359) | 2 |
| [`PERIOD_FIB_GCD_INDEX_DIVIDES`](periods/HOLLight/Example.ml#L1364) | 2 |
| [`PERIOD_FIB_GCD_STRONG`](periods/HOLLight/Example.ml#L1369) | 1 |
| [`PERIOD_FIB_INVERSE_SIEVE`](periods/HOLLight/Example.ml#L1373) | 1 |
| [`PERIOD_FIB_MODULUS_INTERVAL`](periods/HOLLight/Example.ml#L1378) | 1 |
| [`PERIOD_FIB_MAXIMAL_MODULUS`](periods/HOLLight/Example.ml#L1382) | 4 |
| [`PERIOD_FIB_REALIZABLE_TEST`](periods/HOLLight/Example.ml#L1389) | 4 |
| [`PERIOD_EXACT_24_SEED_TEST`](periods/HOLLight/Example.ml#L1397) | 1 |
| [`PERIOD_SEED_RETURN_FOUR_PLUS_TWO`](periods/HOLLight/Example.ml#L1454) | 1 |
| [`PERIOD_SEED_RETURN_FOUR_MUL`](periods/HOLLight/Example.ml#L1476) | 1 |
| [`PERIOD_PRIMITIVE_EVEN_RETURNS`](periods/HOLLight/Example.ml#L1483) | 7 |
| [`PERIOD_LUCAS_RETURN_OFF_FOUR`](periods/HOLLight/Example.ml#L1493) | 6 |
| [`PERIOD_PRIMITIVE_REFERENCE_RETURN`](periods/HOLLight/Example.ml#L1502) | 6 |
| [`PERIOD_PRIMITIVE_PERIOD_BOUNDS`](periods/HOLLight/Example.ml#L1511) | 4 |
| [`PERIOD_PRIMITIVE_PERIOD_DICHOTOMY`](periods/HOLLight/Example.ml#L1523) | 13 |
| [`PERIOD_PRIMITIVE_MIDPOINT_PERIOD`](periods/HOLLight/Example.ml#L1543) | 13 |
| [`PERIOD_NORMALIZED_MIDPOINT_PERIOD`](periods/HOLLight/Example.ml#L1567) | 13 |
| [`PERIOD_LUCAS_PERIOD_OFF_FOUR`](periods/HOLLight/Example.ml#L1590) | 4 |
| [`PERIOD_REFERENCE_PERIOD_OFF_FOUR`](periods/HOLLight/Example.ml#L1597) | 1 |
| [`PERIOD_PRIMITIVE_PERIOD_CANDIDATES`](periods/HOLLight/Example.ml#L1612) | 9 |
| [`PERIOD_PRIMITIVE_ODD_PERIOD_TEST`](periods/HOLLight/Example.ml#L1625) | 16 |
| [`PERIOD_MOD_ELEVEN_SEED_PERIODS`](periods/HOLLight/Example.ml#L1645) | 1 |
| [`PERIOD_MIDPOINT_ELEVEN_FAMILY`](periods/HOLLight/Example.ml#L1649) | 5 |
| [`PERIOD_REFERENCE_RETURN_DIFFERENCE`](periods/HOLLight/Example.ml#L1658) | 11 |
| [`PERIOD_SAMPLED_REFERENCE_DIFFERENCE`](periods/HOLLight/Example.ml#L1674) | 3 |
| [`PERIOD_FIRST_DISTINGUISHING_OBSERVATION`](periods/HOLLight/Example.ml#L1682) | 12 |
| [`PERIOD_RETURN_GCD_FOUR_MUL`](periods/HOLLight/Example.ml#L1705) | 3 |
| [`PERIOD_RETURN_GCD_FOUR_PLUS_TWO`](periods/HOLLight/Example.ml#L1711) | 2 |
| [`PERIOD_LUCAS_RETURN_AT_FOUR`](periods/HOLLight/Example.ml#L1716) | 2 |
| [`PERIOD_LUCAS_RETURN_FACTOR_TEST`](periods/HOLLight/Example.ml#L1724) | 4 |
| [`PERIOD_LUCAS_FIVEFOLD_RETURN_IFF`](periods/HOLLight/Example.ml#L1731) | 5 |
| [`PERIOD_LUCAS_FIVEFOLD_PERIOD_FORMULA`](periods/HOLLight/Example.ml#L1739) | 3 |
| [`PERIOD_LUCAS_INVERSE_PERIOD_SIEVE`](periods/HOLLight/Example.ml#L1745) | 1 |
| [`PERIOD_LUCAS_FIVEFOLD_PERIOD`](periods/HOLLight/Example.ml#L1750) | 4 |
| [`PERIOD_LUCAS_FIVEFOLD_PERIOD_BY_RESIDUE`](periods/HOLLight/Example.ml#L1775) | 2 |
| [`PERIOD_LUCAS_EIGHTFOLD_PREIMAGE`](periods/HOLLight/Example.ml#L1797) | 9 |
| [`PERIOD_LUCAS_ODD_QUARTER_PREIMAGE`](periods/HOLLight/Example.ml#L1809) | 10 |
| [`PERIOD_LUCAS_EIGHTFOLD_MODULUS_TEST`](periods/HOLLight/Example.ml#L1823) | 7 |
| [`PERIOD_LUCAS_HALF_TRACE`](periods/HOLLight/Example.ml#L1844) | 3 |
| [`PERIOD_DOUBLING_COORDINATES`](periods/HOLLight/Example.ml#L1850) | 5 |
| [`PERIOD_LUCAS_FOUR_STEP_COORDINATES`](periods/HOLLight/Example.ml#L1859) | 5 |
| [`PERIOD_CASSINI_UNIT`](periods/HOLLight/Example.ml#L1868) | 2 |
| [`PERIOD_NO_SEED_PERIOD_TWO`](periods/HOLLight/Example.ml#L1874) | 6 |
| [`PERIOD_CASSINI_EVEN_ODD`](periods/HOLLight/Example.ml#L1883) | 6 |
| [`PERIOD_FOURFOLD_PERIOD_FROM_EVEN_RETURNS`](periods/HOLLight/Example.ml#L1911) | 1 |
| [`PERIOD_PRIMITIVE_FOURFOLD_PERIOD`](periods/HOLLight/Example.ml#L1916) | 1 |
| [`PERIOD_ODD_RETURN_GCD`](periods/HOLLight/Example.ml#L1929) | 5 |
| [`PERIOD_RETURN_GCD_CLOSED_FORM`](periods/HOLLight/Example.ml#L1941) | 9 |
| [`PERIOD_HALF_INDEX_RETURN_TEST`](periods/HOLLight/Example.ml#L1953) | 1 |
| [`PERIOD_ODD_PERIOD_PAIRS`](periods/HOLLight/Example.ml#L1957) | 9 |
| [`PERIOD_FIRST_HALF_PERIOD_TEST`](periods/HOLLight/Example.ml#L1978) | 4 |
| [`PERIOD_LUCAS_HALF_EXACT_PERIOD`](periods/HOLLight/Example.ml#L2004) | 7 |
| [`PERIOD_FIBONACCI_HALF_EXACT_PERIOD`](periods/HOLLight/Example.ml#L2028) | 12 |
| [`PERIOD_FIBONACCI_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L2067) | 12 |
| [`PERIOD_LUCAS_FOURFOLD_WITNESS`](periods/HOLLight/Example.ml#L2082) | 5 |
| [`PERIOD_LUCAS_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L2090) | 17 |
| [`PERIOD_ZERO_FOURTH_POWER`](periods/HOLLight/Example.ml#L2111) | 3 |
| [`PERIOD_ZERO_SHIFT`](periods/HOLLight/Example.ml#L2122) | 3 |
| [`PERIOD_ZERO_MULTIPLE_STATE`](periods/HOLLight/Example.ml#L2130) | 5 |
| [`PERIOD_ZERO_BLOCK_RETURN`](periods/HOLLight/Example.ml#L2139) | 1 |
| [`PERIOD_FOUR_BLOCKS_RETURN`](periods/HOLLight/Example.ml#L2144) | 1 |
| [`PERIOD_ZERO_SHIFT_IFF`](periods/HOLLight/Example.ml#L2152) | 5 |
| [`PERIOD_FIRST_HIT_ZERO_IFF`](periods/HOLLight/Example.ml#L2169) | 7 |
| [`PERIOD_RANK_DIVIDES_RETURN`](periods/HOLLight/Example.ml#L2179) | 2 |
| [`PERIOD_RANK_PERIOD_OPTIONS`](periods/HOLLight/Example.ml#L2192) | 7 |
| [`PERIOD_RANK_PERIOD_DECISION`](periods/HOLLight/Example.ml#L2202) | 7 |
| [`PERIOD_PERIOD_FROM_RANK`](periods/HOLLight/Example.ml#L2213) | 1 |
| [`PERIOD_RETURN_FROM_RANK`](periods/HOLLight/Example.ml#L2218) | 5 |
| [`PERIOD_EVEN_HIT_DOUBLE_RETURN`](periods/HOLLight/Example.ml#L2227) | 3 |
| [`PERIOD_ODD_HIT_DOUBLE_OBSTRUCTION`](periods/HOLLight/Example.ml#L2233) | 4 |
| [`PERIOD_ODD_RANK_PERIOD`](periods/HOLLight/Example.ml#L2240) | 5 |
| [`PERIOD_PERIOD_FROM_MULTIPLIER`](periods/HOLLight/Example.ml#L2248) | 3 |
| [`PERIOD_BOUNDED_RANK_PERIOD`](periods/HOLLight/Example.ml#L2256) | 6 |
| [`PERIOD_ZERO_WINDOW_COUNT`](periods/HOLLight/Example.ml#L2270) | 8 |
| [`PERIOD_ZERO_CYCLE_COUNT`](periods/HOLLight/Example.ml#L2281) | 5 |
| [`PERIOD_ZERO_CYCLE_MULTIPLICITY`](periods/HOLLight/Example.ml#L2290) | 4 |
| [`PERIOD_RANK_SINGLE_TEST`](periods/HOLLight/Example.ml#L2298) | 11 |
| [`PERIOD_PAIR_DETERMINANT_ADVANCE`](periods/HOLLight/Example.ml#L2319) | 2 |
| [`PERIOD_PAIR_DETERMINANT_ORBIT`](periods/HOLLight/Example.ml#L2324) | 1 |
| [`PERIOD_PAIR_RETURN_REDUCED`](periods/HOLLight/Example.ml#L2342) | 8 |
| [`PERIOD_BASIS_RETURN_TEST`](periods/HOLLight/Example.ml#L2354) | 3 |
| [`PERIOD_BASIS_PERIOD_LCM`](periods/HOLLight/Example.ml#L2361) | 2 |
| [`PERIOD_SEED_DETERMINANT_ADVANCE`](periods/HOLLight/Example.ml#L2370) | 3 |
| [`PERIOD_SEED_DETERMINANT_ORBIT`](periods/HOLLight/Example.ml#L2376) | 1 |
| [`PERIOD_SEED_RETURN_REDUCED`](periods/HOLLight/Example.ml#L2381) | 1 |
| [`PERIOD_SEED_RETURN_COPRIME_DETERMINANT`](periods/HOLLight/Example.ml#L2386) | 3 |
| [`PERIOD_SEED_PERIOD_COPRIME_DETERMINANT`](periods/HOLLight/Example.ml#L2393) | 1 |
| [`PERIOD_SEED_PERIOD_DETERMINANT_BOUNDS`](periods/HOLLight/Example.ml#L2398) | 4 |
| [`PERIOD_SEED_ROOT_DETERMINANT`](periods/HOLLight/Example.ml#L2406) | 2 |
| [`PERIOD_GEOMETRIC_SEED_ORBIT`](periods/HOLLight/Example.ml#L2412) | 4 |
| [`PERIOD_GEOMETRIC_SEED_RETURN`](periods/HOLLight/Example.ml#L2420) | 2 |
| [`PERIOD_GEOMETRIC_SEED_PERIOD`](periods/HOLLight/Example.ml#L2429) | 2 |
| [`PERIOD_SPLIT_ROOT_RETURN`](periods/HOLLight/Example.ml#L2438) | 2 |
| [`PERIOD_SPLIT_ROOT_PERIOD_LCM`](periods/HOLLight/Example.ml#L2444) | 2 |
| [`PERIOD_PRIME_SPLIT_PERIOD_LCM`](periods/HOLLight/Example.ml#L2450) | 4 |
| [`PERIOD_NONUNIT_ROOT_GAP_EXAMPLE`](periods/HOLLight/Example.ml#L2458) | 2 |
| [`PERIOD_SPLIT_ROOT_SUM`](periods/HOLLight/Example.ml#L2464) | 5 |
| [`PERIOD_CONJUGATE_ROOT_PRODUCT`](periods/HOLLight/Example.ml#L2473) | 1 |
| [`PERIOD_NEGATIVE_UNIT_POWERS`](periods/HOLLight/Example.ml#L2477) | 5 |
| [`PERIOD_NEGATIVE_UNIT_POWER_TEST`](periods/HOLLight/Example.ml#L2486) | 10 |
| [`PERIOD_SPLIT_ONE_ROOT_RETURN`](periods/HOLLight/Example.ml#L2507) | 8 |
| [`PERIOD_SPLIT_ONE_ROOT_PERIOD`](periods/HOLLight/Example.ml#L2520) | 7 |
| [`PERIOD_COMPANION_ROOT_SUM`](periods/HOLLight/Example.ml#L2534) | 3 |
| [`PERIOD_COMPANION_ROOT_EQUATION`](periods/HOLLight/Example.ml#L2540) | 2 |
| [`PERIOD_ROOT_GAP_DISCRIMINANT`](periods/HOLLight/Example.ml#L2553) | 2 |
| [`PERIOD_ROOT_GAP_UNIT_IFF`](periods/HOLLight/Example.ml#L2559) | 2 |
| [`PERIOD_SINGLE_ROOT_RETURN`](periods/HOLLight/Example.ml#L2565) | 3 |
| [`PERIOD_SINGLE_ROOT_PERIOD`](periods/HOLLight/Example.ml#L2572) | 3 |
| [`PERIOD_RAMIFIED_FIVE_EXAMPLE`](periods/HOLLight/Example.ml#L2579) | 4 |
| [`PERIOD_PRIME_SEED_RETURN_TEST`](periods/HOLLight/Example.ml#L2587) | 4 |
| [`PERIOD_SEED_SLOPE_UNIQUE`](periods/HOLLight/Example.ml#L2595) | 2 |
| [`PERIOD_SEED_SLOPE_RETURN`](periods/HOLLight/Example.ml#L2600) | 4 |
| [`PERIOD_SEED_RETURN_ZERO_FIRST`](periods/HOLLight/Example.ml#L2608) | 4 |
| [`PERIOD_PRIME_PAIR_RETURN_TEST`](periods/HOLLight/Example.ml#L2616) | 7 |
| [`PERIOD_PRIME_SEED_PERIOD_ALTERNATIVES`](periods/HOLLight/Example.ml#L2629) | 16 |
| [`PERIOD_PRIME_NONZERO_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L2649) | 6 |
| [`PERIOD_PRIME_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L2659) | 11 |
| [`PERIOD_ROOTLESS_PRIME_PERIOD`](periods/HOLLight/Example.ml#L2674) | 8 |
| [`PERIOD_MOD_ELEVEN_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L2686) | 16 |
| [`PERIOD_PRIME_NONZERO_PERIOD_DICHOTOMY`](periods/HOLLight/Example.ml#L2710) | 6 |
| [`PERIOD_PRIME_SHORT_PERIOD_IFF`](periods/HOLLight/Example.ml#L2720) | 8 |
| [`PERIOD_PRIME_PERIOD_FOUR_RIGIDITY`](periods/HOLLight/Example.ml#L2733) | 8 |
| [`PERIOD_PRIME_ODD_ROOT_SPECTRUM`](periods/HOLLight/Example.ml#L2745) | 13 |
| [`PERIOD_BLOCK_COEFFICIENTS`](periods/HOLLight/Example.ml#L2769) | 5 |
| [`PERIOD_BLOCK_EXPANSION`](periods/HOLLight/Example.ml#L2778) | 7 |
| [`PERIOD_SEED_BLOCK_RETURN_TEST`](periods/HOLLight/Example.ml#L2789) | 5 |
| [`PERIOD_BLOCK_RETURN_TEST`](periods/HOLLight/Example.ml#L2798) | 2 |
| [`PERIOD_RETURN_LIFT`](periods/HOLLight/Example.ml#L2804) | 6 |
| [`PERIOD_RETURN_LIFT_POWER`](periods/HOLLight/Example.ml#L2819) | 4 |
| [`PERIOD_PERIOD_LIFT_BOUNDS`](periods/HOLLight/Example.ml#L2827) | 4 |
| [`PERIOD_PRIME_PERIOD_LIFT`](periods/HOLLight/Example.ml#L2835) | 3 |
| [`PERIOD_PRIME_LIFT_TEST`](periods/HOLLight/Example.ml#L2842) | 4 |
| [`PERIOD_PRIME_LIFT_DECISION`](periods/HOLLight/Example.ml#L2850) | 3 |
| [`PERIOD_DECIMAL_POWER_RETURN`](periods/HOLLight/Example.ml#L2860) | 2 |
| [`PERIOD_DECIMAL_INDEX_REDUCTION`](periods/HOLLight/Example.ml#L2865) | 1 |
| [`PERIOD_SEED_LIFT_RETURN_EQUIVALENCE`](periods/HOLLight/Example.ml#L2869) | 15 |
| [`PERIOD_LIFT_RETURN_EQUIVALENCE`](periods/HOLLight/Example.ml#L2888) | 1 |
| [`PERIOD_SEED_RETURN_TOWER`](periods/HOLLight/Example.ml#L2893) | 5 |
| [`PERIOD_FULL_LIFT_STEP`](periods/HOLLight/Example.ml#L2902) | 23 |
| [`PERIOD_FULL_LIFT_TOWER`](periods/HOLLight/Example.ml#L2929) | 6 |
| [`PERIOD_PISANO_TWO_POWERS`](periods/HOLLight/Example.ml#L2952) | 1 |
| [`PERIOD_PISANO_THREE_POWERS`](periods/HOLLight/Example.ml#L2956) | 1 |
| [`PERIOD_PISANO_FIVE_POWERS`](periods/HOLLight/Example.ml#L2960) | 1 |
| [`PERIOD_DECIMAL_POWER_EXACT`](periods/HOLLight/Example.ml#L2964) | 3 |
| [`PERIOD_DECIMAL_WIDTH_EXACT`](periods/HOLLight/Example.ml#L2973) | 5 |
| [`PERIOD_DECIMAL_DIGIT_SHIFT`](periods/HOLLight/Example.ml#L2981) | 1 |
| [`PERIOD_LUCAS_FIVE_POWERS`](periods/HOLLight/Example.ml#L2990) | 4 |
| [`PERIOD_LUCAS_DECIMAL_POWER_EXACT`](periods/HOLLight/Example.ml#L2997) | 5 |
| [`PERIOD_LUCAS_DECIMAL_WIDTH_EXACT`](periods/HOLLight/Example.ml#L3005) | 9 |
| [`PERIOD_LUCAS_DECIMAL_SHIFT`](periods/HOLLight/Example.ml#L3017) | 1 |
| [`PERIOD_POWER_DEPTH_TEST`](periods/HOLLight/Example.ml#L3023) | 1 |
| [`PERIOD_TOWER_RETENTION_TEST`](periods/HOLLight/Example.ml#L3030) | 7 |
| [`PERIOD_TOWER_PERIOD_FROM_CUTOFF`](periods/HOLLight/Example.ml#L3041) | 18 |
| [`PERIOD_RETENTION_CUTOFF_UNIQUE`](periods/HOLLight/Example.ml#L3064) | 1 |
| [`PERIOD_PRIME_TOWER_PERIOD`](periods/HOLLight/Example.ml#L3070) | 5 |
| [`PERIOD_PRIME_POWER_TAIL`](periods/HOLLight/Example.ml#L3079) | 4 |
| [`PERIOD_DELAYED_DOUBLING_CERTIFICATE`](periods/HOLLight/Example.ml#L3087) | 4 |
| [`PERIOD_DELAYED_DOUBLING_EXAMPLE`](periods/HOLLight/Example.ml#L3094) | 2 |
| [`PERIOD_DIVISOR_COVER_PERIOD_TEST`](periods/HOLLight/Example.ml#L3100) | 13 |
| [`PERIOD_SEED_RETURN_DISPLACEMENTS`](periods/HOLLight/Example.ml#L3118) | 10 |
| [`PERIOD_ODD_DISPLACEMENT_DETERMINANT`](periods/HOLLight/Example.ml#L3136) | 10 |
| [`PERIOD_ODD_PRIMITIVE_FACTOR_CLOSED`](periods/HOLLight/Example.ml#L3150) | 2 |
| [`PERIOD_NINE_WITNESSES`](periods/HOLLight/Example.ml#L3157) | 1 |
| [`PERIOD_ODD_PRIMITIVE_FACTOR_PRODUCT`](periods/HOLLight/Example.ml#L3194) | 2 |
| [`PERIOD_ODD_PRIMITIVE_RETURN_MODULI`](periods/HOLLight/Example.ml#L3228) | 8 |
| [`PERIOD_ODD_PRIMITIVE_EXACT_MODULI`](periods/HOLLight/Example.ml#L3240) | 5 |
| [`PERIOD_ODD_PRIMITIVE_FACTOR_INCREASING`](periods/HOLLight/Example.ml#L3261) | 5 |
| [`PERIOD_ODD_MAXIMUM_EXACT_PERIOD`](periods/HOLLight/Example.ml#L3275) | 23 |
| [`PERIOD_PRIMITIVE_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L3308) | 11 |
| [`PERIOD_ALL_SEED_PERIOD_SPECTRUM`](periods/HOLLight/Example.ml#L3322) | 1 |
| [`PERIOD_PRIMITIVE_PERIOD_NINE_MODULI`](periods/HOLLight/Example.ml#L3326) | 17 |
| [`PERIOD_SHIFTED_MULTIPLE_COUNT`](periods/HOLLight/Example.ml#L3372) | 8 |
| [`PERIOD_SHIFTED_GRID_POPULATION`](periods/HOLLight/Example.ml#L3383) | 5 |
| [`PERIOD_RETURN_POPULATION_FOUR_PLUS_TWO`](periods/HOLLight/Example.ml#L3392) | 3 |
| [`PERIOD_RETURN_POPULATION_FOUR_MUL`](periods/HOLLight/Example.ml#L3398) | 3 |
| [`PERIOD_RETURN_POPULATION_TWENTY_FOUR`](periods/HOLLight/Example.ml#L3404) | 2 |
| [`PERIOD_EXACT_POPULATION_TWENTY_FOUR_BALANCE`](periods/HOLLight/Example.ml#L3413) | 10 |
| [`PERIOD_EXACT_POPULATION_TWENTY_FOUR`](periods/HOLLight/Example.ml#L3427) | 4 |
| [`PERIOD_POPULATION_MOD_TWENTY_FOUR`](periods/HOLLight/Example.ml#L3435) | 2 |
| [`PERIOD_ODD_MAXIMUM_SEED_TEST`](periods/HOLLight/Example.ml#L3440) | 8 |
| [`PERIOD_ODD_UNIVERSAL_SEED`](periods/HOLLight/Example.ml#L3452) | 3 |
| [`PERIOD_COPRIME_ROW_COEFFICIENTS`](periods/HOLLight/Example.ml#L3459) | 5 |
| [`PERIOD_DISPLACEMENT_ROW_REDUCTION`](periods/HOLLight/Example.ml#L3471) | 13 |
| [`PERIOD_ODD_RETURN_GRID_TEST`](periods/HOLLight/Example.ml#L3489) | 10 |
| [`PERIOD_RETURN_POPULATION_ODD`](periods/HOLLight/Example.ml#L3503) | 3 |
| [`PERIOD_RETURN_POPULATION_FORMULA`](periods/HOLLight/Example.ml#L3515) | 9 |
| [`PERIOD_RETURN_EXCLUSION_BALANCE`](periods/HOLLight/Example.ml#L3536) | 6 |
| [`PERIOD_RETURN_EXCLUSION_COUNT`](periods/HOLLight/Example.ml#L3546) | 5 |
| [`PERIOD_EXACT_POPULATION_SIEVE`](periods/HOLLight/Example.ml#L3554) | 4 |
| [`PERIOD_RETURN_POPULATION_FACTORS`](periods/HOLLight/Example.ml#L3569) | 2 |
| [`PERIOD_GCD_MODULUS_LIFT`](periods/HOLLight/Example.ml#L3575) | 10 |
| [`PERIOD_RETURN_POPULATION_LIFT`](periods/HOLLight/Example.ml#L3588) | 2 |
| [`PERIOD_RETURN_POPULATION_COPRIME_PRODUCT`](periods/HOLLight/Example.ml#L3595) | 2 |
| [`PERIOD_RETURN_POPULATION_PRIME_MULTIPLIER`](periods/HOLLight/Example.ml#L3601) | 8 |
| [`PERIOD_POPULATION_FACTORS_ORDERED`](periods/HOLLight/Example.ml#L3615) | 13 |
| [`PERIOD_POPULATION_COUNT_SQUARE`](periods/HOLLight/Example.ml#L3632) | 7 |
| [`PERIOD_RETURN_POPULATION_SIGNATURE`](periods/HOLLight/Example.ml#L3645) | 4 |
| [`PERIOD_RETURN_POPULATION_EQUAL_IFF`](periods/HOLLight/Example.ml#L3653) | 13 |
| [`PERIOD_RETURN_POPULATION_MAXIMUM`](periods/HOLLight/Example.ml#L3670) | 7 |
| [`PERIOD_RETURN_POPULATION_MODULUS_PERIOD`](periods/HOLLight/Example.ml#L3682) | 7 |
| [`PERIOD_RETURN_POPULATION_INVERSE_CLASS`](periods/HOLLight/Example.ml#L3693) | 4 |

### Zeckendorf representations and lexicographic order

| HOL Light declaration | Proof lines |
|---|---|
| [`ZLEGAL_SMALL`](zeckendorf/HOLLight/Example.ml#L14) | 1 |
| [`ZLEGAL_SPLIT`](zeckendorf/HOLLight/Example.ml#L18) | 6 |
| [`ZROWS_BASE`](zeckendorf/HOLLight/Example.ml#L28) | 6 |
| [`ZROWS_SPEC`](zeckendorf/HOLLight/Example.ml#L46) | 7 |
| [`ZROWS_DISTINCT`](zeckendorf/HOLLight/Example.ml#L56) | 8 |
| [`ZROWS_SIZE`](zeckendorf/HOLLight/Example.ml#L67) | 2 |
| [`ZWEIGHT_APPEND`](zeckendorf/HOLLight/Example.ml#L79) | 2 |
| [`ZWEIGHT_PREPEND`](zeckendorf/HOLLight/Example.ml#L84) | 3 |
| [`ZWIDTH_STEP`](zeckendorf/HOLLight/Example.ml#L90) | 1 |
| [`ZPARITY_THREE`](zeckendorf/HOLLight/Example.ml#L95) | 4 |
| [`ZPARITY_SIX`](zeckendorf/HOLLight/Example.ml#L102) | 2 |
| [`ZPARITY_COUNT`](zeckendorf/HOLLight/Example.ml#L107) | 4 |
| [`ZPARITY_SEEDS`](zeckendorf/HOLLight/Example.ml#L115) | 4 |
| [`ZPARITY_RESIDUE`](zeckendorf/HOLLight/Example.ml#L128) | 10 |
| [`ZCLASS_MEM`](zeckendorf/HOLLight/Example.ml#L145) | 1 |
| [`ZCLASS_SPLIT`](zeckendorf/HOLLight/Example.ml#L149) | 5 |
| [`ZCLASS_BASE`](zeckendorf/HOLLight/Example.ml#L164) | 4 |
| [`ZCLASS_SIZE`](zeckendorf/HOLLight/Example.ml#L172) | 8 |
| [`ZPICK_INDEX`](zeckendorf/HOLLight/Example.ml#L190) | 16 |
| [`ZPICK_VALID`](zeckendorf/HOLLight/Example.ml#L209) | 1 |
| [`ZPICK_COVERS`](zeckendorf/HOLLight/Example.ml#L213) | 1 |
| [`ZCLASS_DISTINCT`](zeckendorf/HOLLight/Example.ml#L218) | 7 |
| [`ZPICK_INJECTIVE`](zeckendorf/HOLLight/Example.ml#L236) | 3 |
| [`ZVALUE_BOUND`](zeckendorf/HOLLight/Example.ml#L265) | 7 |
| [`ZHEAD_INTERVAL`](zeckendorf/HOLLight/Example.ml#L275) | 3 |
| [`ZBOUNDED_IFF`](zeckendorf/HOLLight/Example.ml#L286) | 5 |
| [`ZGREEDY_BOUNDED`](zeckendorf/HOLLight/Example.ml#L298) | 13 |
| [`ZCUTOFF_SPEC`](zeckendorf/HOLLight/Example.ml#L346) | 3 |
| [`ZVALUE_ENCODE`](zeckendorf/HOLLight/Example.ml#L354) | 1 |
| [`ZENCODE_CANONICAL`](zeckendorf/HOLLight/Example.ml#L358) | 1 |
| [`ZLEX_ORDER`](zeckendorf/HOLLight/Example.ml#L392) | 1 |
| [`ZVALUE_INJECTIVE`](zeckendorf/HOLLight/Example.ml#L395) | 1 |
| [`ZENCODE_VALUE`](zeckendorf/HOLLight/Example.ml#L398) | 1 |
| [`ZZECKENDORF_UNIQUE`](zeckendorf/HOLLight/Example.ml#L401) | 1 |
| [`ZENCODE_HUNDRED`](zeckendorf/HOLLight/Example.ml#L405) | 3 |
| [`ZGREEDY_VALUE`](zeckendorf/HOLLight/Example.ml#L411) | 2 |
| [`ZENCODE_PREFIX`](zeckendorf/HOLLight/Example.ml#L416) | 3 |
| [`ZENUMERATION_SPLIT`](zeckendorf/HOLLight/Example.ml#L422) | 1 |
| [`ZENUMERATION_COUNT`](zeckendorf/HOLLight/Example.ml#L426) | 5 |
| [`ZPREFIX_ROWS_BLOCK`](zeckendorf/HOLLight/Example.ml#L460) | 1 |
| [`ZWEIGHT_STEP`](zeckendorf/HOLLight/Example.ml#L465) | 1 |
| [`ZWEIGHT_ZERO`](zeckendorf/HOLLight/Example.ml#L469) | 2 |
| [`ZWEIGHT_BINOMIAL`](zeckendorf/HOLLight/Example.ml#L476) | 9 |
| [`ZWEIGHT_POSSIBLE`](zeckendorf/HOLLight/Example.ml#L488) | 1 |
| [`ZMAXIMAL_WEIGHT_COUNTS`](zeckendorf/HOLLight/Example.ml#L492) | 2 |
| [`ZVALUE_APPEND`](zeckendorf/HOLLight/Example.ml#L498) | 1 |
| [`ZPREFIX_TAIL_BOUND`](zeckendorf/HOLLight/Example.ml#L502) | 1 |
| [`ZPREFIX_COMPLETION`](zeckendorf/HOLLight/Example.ml#L516) | 7 |
| [`ZPREFIX_INTERVAL`](zeckendorf/HOLLight/Example.ml#L527) | 13 |
| [`ZPREFIX_INTERVAL_EXAMPLE`](zeckendorf/HOLLight/Example.ml#L545) | 3 |
| [`ZCOUNT_FIBONACCI`](zeckendorf/HOLLight/Example.ml#L555) | 1 |
| [`ZCOUNT_BLOCK`](zeckendorf/HOLLight/Example.ml#L559) | 5 |
| [`ZDIGIT_COUNT_CORRECT`](zeckendorf/HOLLight/Example.ml#L580) | 6 |
| [`ZCOUNT_FROM_DIGITS`](zeckendorf/HOLLight/Example.ml#L589) | 1 |
| [`ZCOUNT_HUNDRED`](zeckendorf/HOLLight/Example.ml#L593) | 3 |
| [`ZCOUNT_NEXT`](zeckendorf/HOLLight/Example.ml#L599) | 2 |
| [`ZCOUNT_MONO`](zeckendorf/HOLLight/Example.ml#L604) | 3 |
| [`ZCOUNT_STRICT`](zeckendorf/HOLLight/Example.ml#L610) | 3 |
| [`ZRANK_UNIQUE`](zeckendorf/HOLLight/Example.ml#L626) | 8 |
| [`ZCOMBINADIC_SUM`](zeckendorf/HOLLight/Example.ml#L642) | 2 |
| [`ZCOMBINADIC_RANK`](zeckendorf/HOLLight/Example.ml#L647) | 1 |
| [`ZUNRANK_INVERSE`](zeckendorf/HOLLight/Example.ml#L663) | 9 |
| [`ZSELECT_SPEC`](zeckendorf/HOLLight/Example.ml#L679) | 12 |
| [`ZSELECT_OUT_OF_RANGE`](zeckendorf/HOLLight/Example.ml#L695) | 2 |
| [`ZSELECT_HUNDRED`](zeckendorf/HOLLight/Example.ml#L700) | 6 |
| [`ZPREFIX_COUNT_SHIFT`](zeckendorf/HOLLight/Example.ml#L710) | 5 |
| [`ZPREFIX_WEIGHT_COUNT`](zeckendorf/HOLLight/Example.ml#L720) | 6 |
| [`ZPREFIX_SELECT_SHIFT`](zeckendorf/HOLLight/Example.ml#L731) | 2 |
| [`ZTOTAL_WEIGHT_STEP`](zeckendorf/HOLLight/Example.ml#L751) | 1 |
| [`ZTOTAL_WEIGHT_FORMULA`](zeckendorf/HOLLight/Example.ml#L755) | 6 |
| [`ZCUMULATIVE_BLOCK`](zeckendorf/HOLLight/Example.ml#L766) | 1 |
| [`ZDIGIT_SUM_CORRECT`](zeckendorf/HOLLight/Example.ml#L776) | 5 |
| [`ZCUMULATIVE_FROM_DIGITS`](zeckendorf/HOLLight/Example.ml#L784) | 3 |
| [`ZCUMULATIVE_HUNDRED`](zeckendorf/HOLLight/Example.ml#L790) | 2 |
| [`ZWIDTH_POLYNOMIAL`](zeckendorf/HOLLight/Example.ml#L800) | 2 |
| [`ZPREFIX_POLYNOMIAL_BLOCK`](zeckendorf/HOLLight/Example.ml#L807) | 1 |
| [`ZDIGIT_EVAL_CORRECT`](zeckendorf/HOLLight/Example.ml#L815) | 4 |
| [`ZPREFIX_FROM_DIGITS`](zeckendorf/HOLLight/Example.ml#L822) | 1 |
| [`ZPARITY_DIFFERENCE`](zeckendorf/HOLLight/Example.ml#L829) | 1 |
| [`ZPARITY_CYCLE`](zeckendorf/HOLLight/Example.ml#L837) | 7 |
| [`ZFIBONACCI_PARITY_BALANCE`](zeckendorf/HOLLight/Example.ml#L847) | 1 |
| [`ZPARITY_DIGIT_BOUND`](zeckendorf/HOLLight/Example.ml#L855) | 2 |
| [`ZPREFIX_PARITY_BOUND`](zeckendorf/HOLLight/Example.ml#L860) | 1 |
| [`ZPARITY_CHAIN_VALID`](zeckendorf/HOLLight/Example.ml#L867) | 1 |
| [`ZPARITY_CHAIN_VALUES`](zeckendorf/HOLLight/Example.ml#L871) | 5 |
| [`ZPARITY_BOUND_ATTAINED`](zeckendorf/HOLLight/Example.ml#L880) | 4 |
| [`ZPARITY_EXTEND`](zeckendorf/HOLLight/Example.ml#L901) | 6 |
| [`ZPARITY_DIGIT_SPECTRUM`](zeckendorf/HOLLight/Example.ml#L911) | 12 |
| [`ZPREFIX_PARITY_SPECTRUM`](zeckendorf/HOLLight/Example.ml#L927) | 6 |

Regenerate with `python3 library/theorem_index.py`. Use `--check` to detect stale output.
