(* ======================================================================
   φ-SPECTRAL FRAMEWORK - HOL LIGHT VERIFICATION
   Golden-ratio identities, recurrence certificates and matrix powers
   ====================================================================== *)

(* Load HOL Light basics if running standalone *)
(* #use "hol.ml";; *)

(* ======================================================================
   CORE DEFINITIONS
   ====================================================================== *)

(* Golden Ratio φ = (1 + √5) / 2 *)
let phi_def = new_definition
  `phi = (&1 + sqrt(&5)) / &2`;;

(* Conjugate ψ = (1 - √5) / 2 *)
let psi_def = new_definition
  `psi = (&1 - sqrt(&5)) / &2`;;

(* Entropy Barrier E = 6φ⁴ *)
let entropy_barrier_def = new_definition
  `entropy_barrier = &6 * phi pow 4`;;

(* Double Barrier 2E *)
let double_barrier_def = new_definition
  `double_barrier = &2 * entropy_barrier`;;

(* ======================================================================
   FIBONACCI SEQUENCE
   ====================================================================== *)

let fib = define
  `(fib 0 = 0) /\
   (fib 1 = 1) /\
   (fib (n + 2) = fib n + fib (SUC n))`;;

(* Lucas Numbers *)
let lucas = define
  `(lucas 0 = 2) /\
   (lucas 1 = 1) /\
   (lucas (n + 2) = lucas n + lucas (SUC n))`;;

(* ======================================================================
   CORE THEOREMS
   ====================================================================== *)

(* φ + ψ = 1 *)
let PHI_PLUS_PSI = prove
  (`phi + psi = &1`,
   REWRITE_TAC[phi_def; psi_def] THEN
   CONV_TAC REAL_FIELD);;

(* φ - ψ = √5 *)
let PHI_MINUS_PSI = prove
  (`phi - psi = sqrt(&5)`,
   REWRITE_TAC[phi_def; psi_def] THEN
   CONV_TAC REAL_FIELD);;

(* φ > 0 *)
let PHI_POS = prove
  (`&0 < phi`,
   REWRITE_TAC[phi_def] THEN
   MATCH_MP_TAC REAL_LT_DIV THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LTE_ADD THEN
    REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN
    REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* φ > 1 *)
let PHI_GT_ONE = prove
  (`&1 < phi`,
   MP_TAC (SPECL [`&1`; `&5`] SQRT_MONO_LT) THEN
   REWRITE_TAC[SQRT_1; phi_def] THEN REAL_ARITH_TAC);;

(* ======================================================================
   LUCAS-11 THEOREM
   ====================================================================== *)

(* Explicit kernel-derived tables: normalize the recurrence index before rewriting. *)
let recurrence_values recurrence limit =
  let values = ref [CONJUNCT1 recurrence; CONJUNCT1 (CONJUNCT2 recurrence)] in
  let step = CONJUNCT2 (CONJUNCT2 recurrence) in
  for k = 0 to limit - 2 do
    let instantiated = INST [mk_small_numeral k, `n:num`] step in
    let normalized = CONV_RULE NUM_REDUCE_CONV instantiated in
    let value = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE (!values) normalized) in
    values := !values @ [value]
  done;
  !values;;
let fib_values = recurrence_values fib 10;;
let lucas_values = recurrence_values lucas 8;;

(* Sum of first 10 Fibonacci = 11 × F₇ *)
let LUCAS_11_THEOREM = prove
  (`fib 1 + fib 2 + fib 3 + fib 4 + fib 5 +
    fib 6 + fib 7 + fib 8 + fib 9 + fib 10 = 11 * fib 7`,
   REWRITE_TAC fib_values THEN CONV_TAC NUM_REDUCE_CONV);;

(* Sum = 143 *)
let FIB_SUM_143 = prove
  (`fib 1 + fib 2 + fib 3 + fib 4 + fib 5 +
    fib 6 + fib 7 + fib 8 + fib 9 + fib 10 = 143`,
   REWRITE_TAC fib_values THEN CONV_TAC NUM_REDUCE_CONV);;

(* L₇ = 29 *)
let LUCAS_7 = prove
  (`lucas 7 = 29`,
   REWRITE_TAC lucas_values THEN CONV_TAC NUM_REDUCE_CONV);;

(* L₈ = 47 *)  
let LUCAS_8 = prove
  (`lucas 8 = 47`,
   REWRITE_TAC lucas_values THEN CONV_TAC NUM_REDUCE_CONV);;

(* ======================================================================
   DOUBLE-BARRIER TUNNELING
   ====================================================================== *)

(* Tunnel predictor *)
let tunnel_predict = new_definition
  `tunnel_predict base jumps = base + &jumps * double_barrier`;;

(* ======================================================================
   CROSS-KERNEL CERTIFICATION SUMMARY
   ====================================================================== *)

let CROSS_KERNEL_CERTIFIED = prove
  (`phi + psi = &1 /\
    phi - psi = sqrt(&5) /\
    &0 < phi /\
    &1 < phi`,
   REWRITE_TAC[PHI_PLUS_PSI; PHI_MINUS_PSI; PHI_POS; PHI_GT_ONE]);;

(* Both conjugate roots solve the characteristic equation of the recurrence. *)
let core_sqrt = prove
 (`sqrt(&5) pow 2= &5 /\ &0<sqrt(&5)`,
  MP_TAC(SPEC `&5` SQRT_WORKS) THEN MP_TAC(SPECL [`&1`;`&5`] SQRT_MONO_LT) THEN
  REWRITE_TAC[SQRT_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let PHI_SQ = prove
 (`phi pow 2=phi+ &1`,REWRITE_TAC[phi_def] THEN MP_TAC core_sqrt THEN REAL_ARITH_TAC);;

let PSI_SQ = prove
 (`psi pow 2=psi+ &1`,REWRITE_TAC[psi_def] THEN MP_TAC core_sqrt THEN REAL_ARITH_TAC);;

let PHI_TIMES_PSI = prove
 (`phi*psi= -- &1`,REWRITE_TAC[phi_def;psi_def] THEN MP_TAC core_sqrt THEN REAL_ARITH_TAC);;

let core_induct2 = prove
 (`!p:num->bool. p 0 /\ p 1 /\ (!n. p n /\ p(SUC n) ==> p(n+2)) ==> !n. p n`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. p n /\ p(SUC n)` (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THEN ASM_MESON_TAC[ARITH_RULE `SUC 0=1 /\ SUC(SUC n)=n+2`]);;

let core_power_step = prove
 (`!x:real. x pow 2=x+ &1 ==> !n. x pow (n+2)=x pow n+x pow (SUC n)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW_ADD;real_pow] THEN CONV_TAC REAL_RING);;

let core_binet_scaled = prove
 (`!n. &(fib n)*sqrt(&5)=phi pow n-psi pow n`,
  MATCH_MP_TAC core_induct2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[fib;real_pow] THEN REAL_ARITH_TAC;
    REWRITE_TAC[fib;REAL_POW_1;PHI_MINUS_PSI] THEN REAL_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[fib;GSYM REAL_OF_NUM_ADD;REAL_ADD_RDISTRIB;
      MATCH_MP (SPEC `phi` core_power_step) PHI_SQ;MATCH_MP (SPEC `psi` core_power_step) PSI_SQ] THEN REAL_ARITH_TAC]);;

let FIB_BINET = prove
 (`!n. &(fib n)=(phi pow n-psi pow n)/sqrt(&5)`,
  GEN_TAC THEN SIMP_TAC[REAL_EQ_RDIV_EQ;CONJUNCT2 core_sqrt;core_binet_scaled]);;

let LUCAS_BINET = prove
 (`!n. &(lucas n)=phi pow n+psi pow n`,
  MATCH_MP_TAC core_induct2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[lucas;real_pow] THEN REAL_ARITH_TAC;
    REWRITE_TAC[lucas;REAL_POW_1;PHI_PLUS_PSI];
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[lucas;GSYM REAL_OF_NUM_ADD;
      MATCH_MP (SPEC `phi` core_power_step) PHI_SQ;MATCH_MP (SPEC `psi` core_power_step) PSI_SQ] THEN REAL_ARITH_TAC]);;

let CORE_CASSINI = prove
 (`!n. &(fib(n+2)) * &(fib n) - &(fib(SUC n)) pow 2 = (-- &1:real) pow (SUC n)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[fib;real_pow;REAL_MUL_RZERO;ARITH_RULE `SUC 0=1`] THEN REWRITE_TAC[fib] THEN REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT2 real_pow] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[fib;GSYM REAL_OF_NUM_ADD]) THEN
    REWRITE_TAC[fib;ARITH_RULE `SUC(SUC n)=n+2`;GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[fib;GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC]);;

let CORE_PELL_LUCAS = prove
 (`!n. &(lucas n) pow 2 - &5 * &(fib n) pow 2 = &4 * (-- &1:real) pow n`,
  GEN_TAC THEN
  MP_TAC(SPEC `n:num` core_binet_scaled) THEN MP_TAC(CONJUNCT1 core_sqrt) THEN
  MP_TAC(SPECL [`phi`;`psi`;`n:num`] REAL_POW_MUL) THEN
  REWRITE_TAC[PHI_TIMES_PSI;LUCAS_BINET] THEN CONV_TAC REAL_RING);;

(* A matrix is its four real entries in row-major order. *)
let core_mul = new_definition
 `core_mul (a,b,c,d) (e,f,g,h) =
   (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h):real#real#real#real`;;

let core_id = new_definition `core_id=(&1,&0,&0,&1):real#real#real#real`;;
let core_q = new_definition `core_q=(&1,&1,&1,&0):real#real#real#real`;;
let core_basis = new_definition `core_basis=(phi,psi,&1,&1):real#real#real#real`;;
let core_inverse = new_definition
 `core_inverse=(&1/(phi-psi),--psi/(phi-psi),-- &1/(phi-psi),phi/(phi-psi)):real#real#real#real`;;
let core_diagonal = new_definition
 `core_diagonal n=(phi pow n,&0,&0,psi pow n):real#real#real#real`;;

let core_pow = new_recursive_definition num_RECURSION
 `core_pow 0=core_id /\ (!n. core_pow (SUC n)=core_mul core_q (core_pow n))`;;

let core_assoc = prove
 (`!a b c. core_mul (core_mul a b) c=core_mul a (core_mul b c)`,
  REWRITE_TAC[FORALL_PAIR_THM;core_mul;PAIR_EQ] THEN CONV_TAC REAL_RING);;

let CORE_MATRIX_FIBONACCI = prove
 (`!n. core_pow(SUC n)=(&(fib(n+2)),&(fib(SUC n)),&(fib(SUC n)),&(fib n)):real#real#real#real`,
  INDUCT_TAC THENL
   [REWRITE_TAC[core_pow;core_id;core_q;core_mul;ARITH_RULE `0+2=2 /\ SUC 0=1`] THEN
    REWRITE_TAC(fib_values @ [PAIR_EQ]) THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 core_pow] THEN ASM_REWRITE_TAC[core_q;core_mul;PAIR_EQ;
      ARITH_RULE `SUC(SUC n)=n+2`;fib;GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[ARITH_RULE `SUC(SUC n)=n+2`;fib;GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC]);;

let SPECTRAL_BASIS_INVERSE = prove
 (`core_mul core_basis core_inverse=core_id /\ core_mul core_inverse core_basis=core_id`,
  SUBGOAL_THEN `~(phi-psi= &0)` MP_TAC THENL
   [REWRITE_TAC[PHI_MINUS_PSI] THEN MP_TAC core_sqrt THEN REAL_ARITH_TAC;
    REWRITE_TAC[core_mul;core_basis;core_inverse;core_id;PAIR_EQ] THEN CONV_TAC REAL_FIELD]);;

let core_action = prove
 (`!n. core_mul core_q (core_mul core_basis (core_diagonal n))=core_mul core_basis (core_diagonal(SUC n))`,
  GEN_TAC THEN REWRITE_TAC[core_mul;core_q;core_basis;core_diagonal;PAIR_EQ;real_pow] THEN
  MP_TAC PHI_SQ THEN MP_TAC PSI_SQ THEN CONV_TAC REAL_RING);;

let SPECTRAL_POWER = prove
 (`!n. core_pow n=core_mul (core_mul core_basis (core_diagonal n)) core_inverse`,
  INDUCT_TAC THENL
   [REWRITE_TAC[core_diagonal;real_pow;core_pow] THEN
    SUBGOAL_THEN `core_mul core_basis (&1,&0,&0,&1)=core_basis` SUBST1_TAC THENL
     [REWRITE_TAC[core_mul;core_basis;PAIR_EQ] THEN REAL_ARITH_TAC; REWRITE_TAC[SPECTRAL_BASIS_INVERSE]];
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 core_pow] THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM core_assoc] THEN REWRITE_TAC[core_action]]);;

(* Evaluate det(x I - A) directly in row-major coordinates. *)
let core_char = new_definition
 `core_char (a,b,c,d) (x:real)=(x-a)*(x-d)-b*c`;;

let core_char_swap = prove
 (`!a b x. core_char (core_mul a b) x=core_char (core_mul b a) x`,
  REWRITE_TAC[FORALL_PAIR_THM;core_char;core_mul] THEN CONV_TAC REAL_RING);;

let CORE_SPECTRAL_FACTORS = prove
 (`!n x. core_char (core_pow n) x=(x-phi pow n)*(x-psi pow n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SPECTRAL_POWER] THEN
  GEN_REWRITE_TAC LAND_CONV [core_char_swap] THEN
  REWRITE_TAC[GSYM core_assoc;SPECTRAL_BASIS_INVERSE;core_id;core_diagonal;core_mul;core_char] THEN
  CONV_TAC REAL_RING);;

let CORE_SPECTRAL_POLYNOMIAL = prove
 (`!n x. core_char (core_pow n) x=x pow 2 - &(lucas n)*x + (-- &1) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CORE_SPECTRAL_FACTORS;LUCAS_BINET] THEN
  MP_TAC(SPECL [`phi`;`psi`;`n:num`] REAL_POW_MUL) THEN REWRITE_TAC[PHI_TIMES_PSI] THEN CONV_TAC REAL_RING);;

let CORE_SPECTRAL_ROOTS = prove
 (`!n x. core_char (core_pow n) x= &0 <=> x=phi pow n \/ x=psi pow n`,
  REWRITE_TAC[CORE_SPECTRAL_FACTORS;REAL_ENTIRE;REAL_SUB_0]);;

let CORE_DIAGONALIZATION = prove
 (`?p r. core_mul p r=core_id /\ core_mul r p=core_id /\
    core_q=core_mul (core_mul p (core_diagonal 1)) r`,
  MAP_EVERY EXISTS_TAC [`core_basis`;`core_inverse`] THEN
  REWRITE_TAC[SPECTRAL_BASIS_INVERSE;GSYM SPECTRAL_POWER;num_CONV `1`;core_pow;core_q;core_id;core_mul;PAIR_EQ] THEN
  REWRITE_TAC[ARITH_RULE `SUC 0=1`] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let CORE_ROOT_BOUNDS = prove
 (`&0<phi /\ &1<phi`,REWRITE_TAC[PHI_POS;PHI_GT_ONE]);;

let CORE_NUMERALS = prove
 (`fib 1+fib 2+fib 3+fib 4+fib 5+fib 6+fib 7+fib 8+fib 9+fib 10=143 /\
    lucas 7=29 /\ lucas 8=47`,
  REWRITE_TAC[FIB_SUM_143;LUCAS_7;LUCAS_8]);;

let CORE_SPECTRAL_DISCRIMINANT = prove
 (`!n. &(lucas n) pow 2 - &4*(-- &1:real) pow n = &5 * &(fib n) pow 2`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` CORE_PELL_LUCAS) THEN REAL_ARITH_TAC);;

let CORE_SPECTRAL_COLLISION = prove
 (`!n. phi pow n=psi pow n <=> n=0`,
  SUBGOAL_THEN `!m. 0<fib(SUC m)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `SUC 0=1 /\ SUC(SUC m)=m+2`;fib] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[real_pow]; ALL_TAC] THEN
  SUBGOAL_THEN `&0:real < &(fib(SUC n))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
  MP_TAC(MATCH_MP REAL_LT_MUL (CONJ (ASSUME `&0:real < &(fib(SUC n))`) (CONJUNCT2 core_sqrt))) THEN
  REWRITE_TAC[core_binet_scaled;NOT_SUC] THEN REAL_ARITH_TAC);;

let CORE_SPECTRAL_TEN = prove
 (`!x:real. core_char (core_pow 10) x=x pow 2- &123*x+ &1`,
  REWRITE_TAC[CORE_SPECTRAL_POLYNOMIAL] THEN REWRITE_TAC(recurrence_values lucas 10) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]);;

(* Print verification status *)
print_string "=== HOL LIGHT VERIFICATION COMPLETE ===\n";;
print_string "Theorems verified:\n";;
print_string "  - phi + psi = 1\n";;
print_string "  - phi - psi = sqrt(5)\n";;
print_string "  - phi > 0\n";;
print_string "  - phi > 1\n";;
print_string "  - Lucas-11 theorem\n";;
print_string "  - Fib sum = 143\n";;
print_string "  - L7 = 29, L8 = 47\n";;
print_string "  - Binet formulas, Cassini and Pell-Lucas at every index\n";;
print_string "  - Companion matrix powers, characteristic polynomials and roots\n";;
print_string "========================================\n";;
