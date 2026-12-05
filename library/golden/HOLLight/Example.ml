(* Integer coordinates in the basis (1,phi), with phi^2 = 1+phi. *)
let gold_mul = new_definition
 `gold_mul (x:int#int) (y:int#int) =
    (FST x * FST y + SND x * SND y,
     FST x * SND y + SND x * FST y + SND x * SND y)`;;

let GOLD_MUL_ONE = prove
 (`!x:int#int. gold_mul x (&1,&0) = x`,
  REWRITE_TAC[FORALL_PAIR_THM; gold_mul; FST; SND; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let GOLD_MUL_ASSOC = prove
 (`!x y z:int#int. gold_mul (gold_mul x y) z = gold_mul x (gold_mul y z)`,
  REWRITE_TAC[gold_mul; FST; SND; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let gold_power = new_recursive_definition num_RECURSION
 `(gold_power (x:int#int) 0 = (&1,&0)) /\
  (gold_power x (SUC n) = gold_mul (gold_power x n) x)`;;

let GOLD_POWER_ADD = prove
 (`!x m n. gold_power x (m+n) = gold_mul (gold_power x m) (gold_power x n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; gold_power; GOLD_MUL_ONE; GOLD_MUL_ASSOC]);;

let gold_value = new_recursive_definition list_RECURSION
 `(gold_value [] = 0) /\
  (gold_value (CONS b bs) = if b then SUC (2 * gold_value bs) else 2 * gold_value bs)`;;

let gold_binary = new_recursive_definition list_RECURSION
 `(gold_binary (x:int#int) [] = (&1,&0)) /\
  (gold_binary x (CONS b bs) =
    let half = gold_binary x bs in
    let square = gold_mul half half in if b then gold_mul square x else square)`;;

let GOLD_DIGIT_VALUE_BOUND = prove
 (`!bs. gold_value bs < 2 EXP LENGTH bs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[gold_value; LENGTH; EXP] THEN
  TRY COND_CASES_TAC THEN ASM_ARITH_TAC);;

let GOLD_BINARY_POWER_CORRECT = prove
 (`!x bs. gold_binary x bs = gold_power x (gold_value bs)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[gold_binary; gold_power; gold_value; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[gold_power; ARITH_RULE `2*n = n+n`; GOLD_POWER_ADD]);;

let gold_fib = define
 `(gold_fib 0 = (&0:int)) /\ (gold_fib 1 = &1) /\
  (gold_fib (n+2) = gold_fib n + gold_fib (SUC n))`;;

let gold_fib_step = prove
 (`!n. gold_fib (SUC (SUC n)) = gold_fib n + gold_fib (SUC n)`,
  REWRITE_TAC[ARITH_RULE `SUC (SUC n) = n+2`; gold_fib]);;

let GOLD_PHI_POWER = prove
 (`!n. gold_power (&0,&1) (SUC n) = (gold_fib n,gold_fib (SUC n))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[gold_power; gold_mul; FST; SND; SYM (num_CONV `1`); gold_fib] THEN
    CONV_TAC INT_REDUCE_CONV;
    ONCE_REWRITE_TAC[gold_power] THEN
    ASM_REWRITE_TAC[gold_mul; FST; SND; gold_fib_step; INT_MUL_RID; INT_MUL_RZERO;
                    INT_ADD_LID; INT_ADD_RID]]);;

let gold_fib_pair = new_definition
 `gold_fib_pair bs = let z = gold_binary (&0,&1) bs in (SND z,FST z + SND z)`;;

let GOLD_FIB_FROM_BITS = prove
 (`!bs. gold_fib_pair bs = (gold_fib (gold_value bs), gold_fib (SUC (gold_value bs)))`,
  GEN_TAC THEN REWRITE_TAC[GSYM GOLD_PHI_POWER; gold_power; gold_fib_pair;
    LET_DEF; LET_END_DEF; GOLD_BINARY_POWER_CORRECT; gold_mul; FST; SND;
    INT_MUL_RID; INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID]);;

(* Reduce each binary suffix once, reusing its proved value in the next square. *)
let GOLD_FIB_HUNDRED = prove
 (`(gold_fib 100,gold_fib 101) = (&354224848179261915075,&573147844013817084101)`,
  let digits = `[F;F;T;F;F;T;T]` in
  let index = prove((mk_eq(mk_comb(`gold_value`,digits),`100`)),
    REWRITE_TAC[gold_value] THEN CONV_TAC NUM_REDUCE_CONV) in
  let rec evaluate bs =
    let term = mk_comb(`gold_binary (&0,&1)`,bs) in
    if is_comb bs then
      let tail = rand bs in
      let previous = evaluate tail in
      REWRITE_CONV[previous; gold_binary; LET_DEF; LET_END_DEF;
                   gold_mul; FST; SND] term |>
      CONV_RULE (RAND_CONV INT_REDUCE_CONV)
    else REWRITE_CONV[gold_binary] term in
  MP_TAC (SPEC digits GOLD_FIB_FROM_BITS) THEN
  REWRITE_TAC[index; gold_fib_pair; evaluate digits; LET_DEF; LET_END_DEF; FST; SND] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[]);;

let gold_digits = define
 `gold_digits n = if n = 0 then [] else CONS (ODD n) (gold_digits (n DIV 2))`;;

let gold_half_lt = prove
 (`!n. ~(n=0) ==> n DIV 2 < n`,
  SIMP_TAC[RDIV_LT_EQ; ARITH] THEN ARITH_TAC);;

let GOLD_DECODE_BITS = prove
 (`!n. gold_value (gold_digits n) = n`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[gold_digits] THEN ASM_CASES_TAC `n=0` THEN
  ASM_REWRITE_TAC[gold_value] THEN
  ASM_SIMP_TAC[gold_half_lt; ODD_MOD] THEN
  MP_TAC (SPECL [`n:num`; `2`] DIVISION) THEN REWRITE_TAC[ARITH] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let GOLD_BINARY_WIDTH = prove
 (`!n. 0<n ==> 2 EXP LENGTH (gold_digits n) <= 2*n /\ n < 2 EXP LENGTH (gold_digits n)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC `n DIV 2 = 0` THENL
     [SUBGOAL_THEN `n=1` SUBST1_TAC THENL
       [UNDISCH_TAC `n DIV 2 = 0` THEN SIMP_TAC[DIV_EQ_0; ARITH] THEN ASM_ARITH_TAC;
        ONCE_REWRITE_TAC[gold_digits] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ONCE_REWRITE_TAC[gold_digits] THEN REWRITE_TAC[LENGTH; EXP] THEN ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `n DIV 2`) THEN
      ASM_SIMP_TAC[gold_half_lt; ARITH_RULE `0<n <=> ~(n=0)`] THEN
      STRIP_TAC THEN ONCE_REWRITE_TAC[gold_digits] THEN
      ASM_SIMP_TAC[ARITH_RULE `0<n ==> ~(n=0)`; LENGTH; EXP] THEN
      MP_TAC (SPECL [`n:num`; `2`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC];
    MP_TAC (SPEC `gold_digits n` GOLD_DIGIT_VALUE_BOUND) THEN REWRITE_TAC[GOLD_DECODE_BITS]]);;

let gold_fast_power = new_definition `gold_fast_power x n = gold_binary x (gold_digits n)`;;
let GOLD_FAST_POWER_CORRECT = prove
 (`!x n. gold_fast_power x n = gold_power x n`,
  REWRITE_TAC[gold_fast_power; GOLD_BINARY_POWER_CORRECT; GOLD_DECODE_BITS]);;

let gold_fast_fib_pair = new_definition `gold_fast_fib_pair n = gold_fib_pair (gold_digits n)`;;
let GOLD_FAST_FIB_PAIR_CORRECT = prove
 (`!n. gold_fast_fib_pair n = (gold_fib n,gold_fib (SUC n))`,
  REWRITE_TAC[gold_fast_fib_pair; GOLD_FIB_FROM_BITS; GOLD_DECODE_BITS]);;

(* Trace, conjugation and the norm in the basis (1,phi). *)
let gold_conj = new_definition
 `gold_conj (x:int#int)=(FST x+SND x,--(SND x))`;;

let gold_norm = new_definition
 `gold_norm (x:int#int)=FST x pow 2+FST x*SND x-SND x pow 2`;;

let gold_trace = new_definition
 `gold_trace (x:int#int)= &2*FST x+SND x`;;

let gold_height = new_definition
 `gold_height (x:int#int)=FST x+ &2*SND x`;;

let gold_ring_tac =
  REWRITE_TAC[FORALL_PAIR_THM;gold_conj;gold_norm;gold_trace;gold_mul;FST;SND;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING;;

let GOLD_MUL_COMM = prove
 (`!x y. gold_mul x y=gold_mul y x`, gold_ring_tac);;

let GOLD_CONJ_INVOLUTION = prove
 (`!x. gold_conj(gold_conj x)=x`, gold_ring_tac);;

let GOLD_CONJ_PRODUCT = prove
 (`!x y. gold_conj(gold_mul x y)=gold_mul (gold_conj x) (gold_conj y)`, gold_ring_tac);;

let GOLD_NORM_CONJUGATE = prove
 (`!x. gold_mul x (gold_conj x)=(gold_norm x,&0)`, gold_ring_tac);;

let GOLD_NORM_PRODUCT = prove
 (`!x y. gold_norm(gold_mul x y)=gold_norm x*gold_norm y`, gold_ring_tac);;

let GOLD_DISCRIMINANT = prove
 (`!x. gold_trace x pow 2 - &4*gold_norm x= &5*SND x pow 2`, gold_ring_tac);;

let GOLD_TRACE_SQUARE = prove
 (`!x. gold_trace(gold_mul x x)=gold_trace x pow 2 - &2*gold_norm x`, gold_ring_tac);;

let GOLD_TRACE_CUBE = prove
 (`!x. gold_trace(gold_mul (gold_mul x x) x)=gold_trace x pow 3 - &3*gold_norm x*gold_trace x`, gold_ring_tac);;

let GOLD_POWER_DOUBLE = prove
 (`!x n. gold_power x (2*n)=gold_mul (gold_power x n) (gold_power x n)`,
  REWRITE_TAC[ARITH_RULE `2*n=n+n`;GOLD_POWER_ADD]);;

let GOLD_POWER_ODD = prove
 (`!x n. gold_power x (2*n+1)=gold_mul (gold_mul (gold_power x n) (gold_power x n)) x`,
  REWRITE_TAC[ARITH_RULE `2*n+1=SUC(2*n)`;gold_power;GOLD_POWER_DOUBLE]);;

let GOLD_NORM_POWER = prove
 (`!x n. gold_norm(gold_power x n)=gold_norm x pow n`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[gold_power;GOLD_NORM_PRODUCT;INT_POW] THENL
   [REWRITE_TAC[gold_norm;FST;SND] THEN CONV_TAC INT_REDUCE_CONV;REWRITE_TAC[INT_MUL_SYM]]);;

let GOLD_PHI_COEFFICIENT = prove
 (`!n. SND(gold_power (&0,&1) n)=gold_fib n`,
  INDUCT_TAC THENL [REWRITE_TAC[gold_power;gold_fib;SND]; REWRITE_TAC[GOLD_PHI_POWER;SND]]);;


let GOLD_PHI_NORM_SIGN = prove
 (`!n. gold_norm(gold_power (&0,&1) n)=(-- &1) pow n`,
  REWRITE_TAC[GOLD_NORM_POWER;gold_norm;FST;SND] THEN CONV_TAC INT_REDUCE_CONV);;

let GOLD_PHI_TRACE_IDENTITY = prove
 (`!n. gold_trace(gold_power (&0,&1) n) pow 2 - &5*gold_fib n pow 2= &4*(-- &1) pow n`,
  GEN_TAC THEN MP_TAC(SPEC `gold_power (&0,&1) n` GOLD_DISCRIMINANT) THEN
  REWRITE_TAC[GOLD_PHI_NORM_SIGN;GOLD_PHI_COEFFICIENT] THEN INT_ARITH_TAC);;

let gold_phi_step = prove
 (`!x. gold_mul x (&0,&1)=(SND x,FST x+SND x)`, gold_ring_tac);;

let GOLD_PHI_COORDINATES = prove
 (`!n. let x=gold_power (&0,&1) n in &0<=FST x /\ &0<=SND x /\ &0<FST x+SND x`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN INDUCT_TAC THEN REWRITE_TAC[gold_power;gold_phi_step;FST;SND] THEN ASM_INT_ARITH_TAC);;

let GOLD_PHI_HEIGHT_STRICT = prove
 (`!i j. i<j ==> gold_height(gold_power (&0,&1) i)<gold_height(gold_power (&0,&1) j)`,
  MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN CONJ_TAC THENL [MESON_TAC[INT_LT_TRANS]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN MP_TAC(SPEC `n:num` GOLD_PHI_COORDINATES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;gold_height;gold_power;gold_phi_step;FST;SND] THEN INT_ARITH_TAC);;

let GOLD_UNIT_DESCENT = prove
 (`!a b. &0<=a /\ &0<b /\ (gold_norm(a,b)= &1 \/ gold_norm(a,b)= -- &1) ==>
    &0<=b-a /\ gold_height(b-a,a)<gold_height(a,b) /\ gold_norm(b-a,a)= --gold_norm(a,b) /\
    gold_mul (b-a,a) (&0,&1)=(a,b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `a:int<=b` ASSUME_TAC THENL
   [ASM_CASES_TAC `a:int<=b` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:int) pow 2<a pow 2 /\ &0<a*b` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[GSYM INT_LT_SQUARE_ABS] THEN ASM_INT_ARITH_TAC;
       MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[gold_norm;FST;SND]) THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[gold_height;gold_norm;gold_phi_step;PAIR_EQ;FST;SND] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC INT_RING) THEN ASM_INT_ARITH_TAC]);;

let gold_unit_reach = prove
 (`!a b. &0<=a /\ &0<=b /\ (gold_norm(a,b)= &1 \/ gold_norm(a,b)= -- &1)
        ==> ?n. gold_power (&0,&1) n=(a,b)`,
  MATCH_MP_TAC WF_INT_MEASURE_2 THEN EXISTS_TAC `\a b:int. abs(gold_height(a,b))` THEN
  REWRITE_TAC[INT_ABS_POS] THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "lower") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unit"))) THEN
  ASM_CASES_TAC `b= &0:int` THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[gold_power;PAIR_EQ] THEN
    USE_THEN "unit" MP_TAC THEN REWRITE_TAC[ASSUME `b= &0:int`;gold_norm;FST;SND;INT_MUL_RZERO;INT_ADD_RID;INT_POW_ZERO;ARITH;INT_SUB_RZERO] THEN
    MP_TAC(SPEC `a:int` INT_LE_POW_2) THEN MP_TAC(SPECL [`a:int`;`&1:int`] INT_EQ_SQUARE_ABS) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`;`b:int`] GOLD_UNIT_DESCENT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  USE_THEN "lower" (MP_TAC o SPECL [`b-a:int`;`a:int`]) THEN
  ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[gold_height;FST;SND]) THEN REWRITE_TAC[gold_height;FST;SND] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN USE_THEN "unit" MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[gold_power]);;

let gold_power_signs = prove
 (`!n. (-- &1:int) pow n= &1 \/ (-- &1:int) pow n= -- &1`,
  GEN_TAC THEN REWRITE_TAC[INT_POW_NEG;INT_POW_ONE] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let GOLD_UNIT_CLASSIFICATION = prove
 (`!a b. (&0<=a /\ &0<=b /\ (gold_norm(a,b)= &1 \/ gold_norm(a,b)= -- &1))
        <=> ?!n. gold_power (&0,&1) n=(a,b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[gold_unit_reach]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`;`j:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`i:num`;`j:num`] GOLD_PHI_HEIGHT_STRICT) THEN
    MP_TAC(SPECL [`j:num`;`i:num`] GOLD_PHI_HEIGHT_STRICT) THEN
    ASM_REWRITE_TAC[INT_LT_REFL] THEN ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) (K ALL_TAC)) THEN
    MP_TAC(SPEC `n:num` GOLD_PHI_COORDINATES) THEN MP_TAC(SPEC `n:num` GOLD_PHI_NORM_SIGN) THEN
    MP_TAC(SPEC `n:num` gold_power_signs) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND] THEN MESON_TAC[]]);;

let GOLD_TRACE_LIFT = prove
 (`!x y:int. &0<=x /\ &0<=y /\ (y pow 2 - &5*x pow 2= &4 \/ y pow 2 - &5*x pow 2= -- &4) ==>
       ?a. &0<=a /\ y= &2*a+x /\ (gold_norm(a,x)= &1 \/ gold_norm(a,x)= -- &1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  SUBGOAL_THEN `(&2:int) divides (y pow 2 - &5*x pow 2)` MP_TAC THENL
   [USE_THEN "eq" DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[INT_2_DIVIDES_SUB;INT_2_DIVIDES_MUL;INT_2_DIVIDES_POW;ARITH;
      prove(`~((&2:int) divides &5)`,REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV)] THEN ONCE_REWRITE_TAC[GSYM INT_2_DIVIDES_SUB] THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN EXISTS_TAC `a:int` THEN
  SUBGOAL_THEN `x:int<=y` ASSUME_TAC THENL
   [ASM_CASES_TAC `x= &0:int` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`2`;`&1:int`;`x:int`] INT_POW_LE2) THEN
    MP_TAC(SPECL [`x:int`;`y:int`] INT_LE_SQUARE_ABS) THEN USE_THEN "eq" MP_TAC THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `y= &2*a+x:int` ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY ASM_INT_ARITH_TAC THEN
  MP_TAC(SPEC `a:int,x:int` GOLD_DISCRIMINANT) THEN REWRITE_TAC[gold_trace;FST;SND] THEN
  REWRITE_TAC[GSYM(ASSUME `y= &2*a+x:int`)] THEN USE_THEN "eq" MP_TAC THEN INT_ARITH_TAC);;

let GOLD_SQUARE_WITNESS_CLASSIFICATION = prove
 (`!x y:int. &0<=x /\ &0<=y ==> ((y pow 2 - &5*x pow 2= &4 \/ y pow 2 - &5*x pow 2= -- &4) <=>
    ?n. gold_fib n=x /\ gold_trace(gold_power (&0,&1) n)=y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MP_TAC(SPECL [`x:int`;`y:int`] GOLD_TRACE_LIFT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MP_TAC(SPECL [`a:int`;`x:int`] gold_unit_reach) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[GSYM GOLD_PHI_COEFFICIENT;gold_trace;FST;SND];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
    REWRITE_TAC[GOLD_PHI_TRACE_IDENTITY] THEN MP_TAC(SPEC `n:num` gold_power_signs) THEN INT_ARITH_TAC]);;

let GOLD_FIBONACCI_SQUARE_TEST = prove
 (`!x:int. &0<=x ==> ((?n. gold_fib n=x) <=> ?y:int. y pow 2= &5*x pow 2+ &4 \/ y pow 2= &5*x pow 2- &4)`,
  GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:num` (SUBST1_TAC o SYM)) THEN EXISTS_TAC `gold_trace(gold_power (&0,&1) n)` THEN
    MP_TAC(SPEC `n:num` GOLD_PHI_TRACE_IDENTITY) THEN MP_TAC(SPEC `n:num` gold_power_signs) THEN INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `y:int`) THEN MP_TAC(SPECL [`x:int`;`abs(y:int)`] GOLD_SQUARE_WITNESS_CLASSIFICATION) THEN
    ASM_REWRITE_TAC[INT_ABS_POS;INT_POW2_ABS] THEN
    SUBGOAL_THEN `y pow 2 - &5*x pow 2= &4 \/ y pow 2 - &5*x pow 2= -- &4:int` ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let GOLD_SQUARE_TESTS_OVERLAP = prove
 (`!x:int. &0<=x ==> (((?u:int. u pow 2= &5*x pow 2+ &4) /\ (?v:int. v pow 2= &5*x pow 2- &4)) <=> x= &1)`,
  GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:int`) (X_CHOOSE_TAC `v:int`)) THEN
    ASM_CASES_TAC `x= &1:int` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2<=x:int` ASSUME_TAC THENL
     [ASM_CASES_TAC `x= &0:int` THENL [MP_TAC(SPEC `v:int` INT_LE_POW_2) THEN
       UNDISCH_TAC `v pow 2= &5*x pow 2- &4:int` THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
       ASM_INT_ARITH_TAC]; ALL_TAC] THEN
    MP_TAC(SPECL [`2`;`&2:int`;`x:int`] INT_POW_LE2) THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN DISCH_TAC THEN
    SUBGOAL_THEN `&4<=abs(v:int) /\ abs v<abs u` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`&4:int`;`v:int`] INT_LE_SQUARE_ABS) THEN MP_TAC(SPECL [`v:int`;`u:int`] INT_LT_SQUARE_ABS) THEN
      CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`2`;`abs(v:int)+ &1`;`abs(u:int)`] INT_POW_LE2) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; REWRITE_TAC[INT_RING `!v:int. (v+ &1) pow 2=v pow 2+ &2*v+ &1`;INT_POW2_ABS] THEN ASM_INT_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL [EXISTS_TAC `&3:int`; EXISTS_TAC `&1:int`] THEN CONV_TAC INT_REDUCE_CONV]);;

(* Integer square root by base-four recursion. *)
let gold_sqrt = define
 `gold_sqrt n=if n=0 then 0 else let r=2*gold_sqrt(n DIV 4) in
      if (r+1) EXP 2<=n then r+1 else r`;;

let gold_sqrt_floor = prove
 (`!n. gold_sqrt n EXP 2<=n /\ n<(gold_sqrt n+1) EXP 2`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(MP_TAC o SPEC `n DIV 4`) THEN
  ASM_CASES_TAC `n=0` THENL
   [ASM_REWRITE_TAC[LT] THEN ONCE_REWRITE_TAC[gold_sqrt] THEN REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ANTS_TAC THENL [SIMP_TAC[RDIV_LT_EQ;ARITH] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n:num`;`4`] DIVISION) THEN REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (ONCE_DEPTH_CONV) [gold_sqrt] THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP_2]) THEN REWRITE_TAC[EXP_2] THEN ASM_ARITH_TAC);;

let gold_square_check = new_definition
 `gold_square_check (z:int) <=> &0<=z /\ &(gold_sqrt(num_of_int z) EXP 2)=z`;;

let GOLD_SQUARE_CHECK_SPEC = prove
 (`!z:int. gold_square_check z <=> ?y:int. y pow 2=z`,
  GEN_TAC THEN REWRITE_TAC[gold_square_check] THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `&(gold_sqrt(num_of_int z)):int` THEN ASM_REWRITE_TAC[INT_OF_NUM_POW] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y:int` (SUBST1_TAC o SYM)) THEN REWRITE_TAC[INT_LE_POW_2] THEN
    MP_TAC(SPEC `abs(y:int)` INT_OF_NUM_OF_INT) THEN REWRITE_TAC[INT_ABS_POS] THEN DISCH_TAC THEN
    SUBGOAL_THEN `y pow 2 = &(num_of_int(abs y) EXP 2):int` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM INT_OF_NUM_POW;INT_POW2_ABS]; ALL_TAC] THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM;INT_OF_NUM_EQ] THEN ABBREV_TAC `m=num_of_int(abs y)` THEN
    MP_TAC(SPEC `m EXP 2` gold_sqrt_floor) THEN REWRITE_TAC[EXP_MONO_LE;EXP_MONO_LT;ARITH] THEN
    MESON_TAC[ARITH_RULE `r<=m /\ m<r+1 ==> r=m`]]);;

let gold_fibonacci_check = new_definition
 `gold_fibonacci_check (x:int) <=> &0<=x /\
    (gold_square_check(&5*x pow 2+ &4) \/ gold_square_check(&5*x pow 2- &4))`;;

let gold_fib_nonneg = prove
 (`!n. &0<=gold_fib n`,
  MP_TAC GOLD_PHI_COORDINATES THEN REWRITE_TAC[LET_DEF;LET_END_DEF;GOLD_PHI_COEFFICIENT] THEN MESON_TAC[]);;

let GOLD_FIBONACCI_CHECK_SPEC = prove
 (`!x:int. gold_fibonacci_check x <=> ?n. gold_fib n=x`,
  GEN_TAC THEN REWRITE_TAC[gold_fibonacci_check;GOLD_SQUARE_CHECK_SPEC] THEN
  ASM_CASES_TAC `&0<=x:int` THEN ASM_SIMP_TAC[GOLD_FIBONACCI_SQUARE_TEST] THEN
  ASM_MESON_TAC[GOLD_FIBONACCI_SQUARE_TEST;gold_fib_nonneg]);;

let gold_sqrt_conv tm =
  let head,n=dest_comb tm in
  if head<>`gold_sqrt` || not(is_numeral n) then failwith "gold_sqrt_conv" else
  let rec root n =
    let th=CONV_RULE (RAND_CONV NUM_REDUCE_CONV) (SPEC n (GEN_ALL gold_sqrt)) in
    if n= `0` then th else
    let half=rand(concl(NUM_DIV_CONV (mk_comb(mk_comb(`(DIV)`,n),`4`)))) in
    CONV_RULE (RAND_CONV (REWRITE_CONV[root half;LET_DEF;LET_END_DEF] THENC NUM_REDUCE_CONV)) th in
  root n;;

let GOLD_SQUARE_CHECK_EXAMPLE = prove
 (`gold_fibonacci_check(&144) /\ ~gold_fibonacci_check(&145)`,
  REWRITE_TAC[gold_fibonacci_check;gold_square_check] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN CONV_TAC(DEPTH_CONV gold_sqrt_conv THENC NUM_REDUCE_CONV THENC INT_REDUCE_CONV));;

let gold_lucas = define
 `(gold_lucas 0=(&2:int)) /\ (gold_lucas 1= &1) /\
  (gold_lucas(n+2)=gold_lucas n+gold_lucas(SUC n))`;;

let GOLD_TRACE_LUCAS = prove
 (`!n. gold_trace(gold_power (&0,&1) n)=gold_lucas n`,
  SUBGOAL_THEN `!n. gold_trace(gold_power (&0,&1) n)=gold_lucas n /\
      gold_trace(gold_power (&0,&1) (SUC n))=gold_lucas(SUC n)` MP_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[gold_power;gold_phi_step;gold_trace;FST;SND;ARITH_RULE `SUC 0=1`;gold_lucas] THEN CONV_TAC INT_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARITH_RULE `SUC(SUC n)=n+2`;gold_lucas] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th);GSYM(CONJUNCT2 th)]) THEN
    REWRITE_TAC[ARITH_RULE `n+2=SUC(SUC n)`;gold_power;gold_phi_step;gold_trace;FST;SND] THEN INT_ARITH_TAC]);;

let GOLD_LUCAS_FIB_CLASSIFICATION = prove
 (`!x y:int. &0<=x /\ &0<=y ==> ((y pow 2 - &5*x pow 2= &4 \/ y pow 2 - &5*x pow 2= -- &4)
      <=> ?n. gold_fib n=x /\ gold_lucas n=y)`,
  REWRITE_TAC[GSYM GOLD_TRACE_LUCAS;GOLD_SQUARE_WITNESS_CLASSIFICATION]);;

let gold_companion_square = new_definition
 `gold_companion_square (y:int)=y pow 2 div &5+(if y pow 2 rem &5= &1 then &1 else &0)`;;

let gold_quotient_split = prove
 (`!s t:int. (t - &5*s= &4 \/ t - &5*s= -- &4) <=>
     (t rem &5= &1 \/ t rem &5= &4) /\ s=t div &5+(if t rem &5= &1 then &1 else &0)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [(let split q r = MP_TAC(SPECL [`t:int`;`&5:int`;q;r] INT_DIVMOD_UNIQ) THEN
      ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC] in
    DISCH_THEN DISJ_CASES_TAC THENL [split `s:int` `&4:int`; split `s - &1:int` `&1:int`]);
    MP_TAC(SPECL [`t:int`;`&5:int`] INT_DIVISION) THEN CONV_TAC INT_REDUCE_CONV THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let GOLD_LUCAS_COMPANION_TEST = prove
 (`!x y:int. &0<=x /\ &0<=y ==> ((?n. gold_fib n=x /\ gold_lucas n=y) <=>
    (y pow 2 rem &5= &1 \/ y pow 2 rem &5= &4) /\ x pow 2=gold_companion_square y)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GOLD_LUCAS_FIB_CLASSIFICATION;gold_companion_square;gold_quotient_split]);;

let gold_lucas_nonneg = prove
 (`!n. &0<=gold_lucas n`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` GOLD_PHI_COORDINATES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM GOLD_TRACE_LUCAS;gold_trace] THEN INT_ARITH_TAC);;

let gold_companion_at_index = prove
 (`!n. (gold_lucas n pow 2 rem &5= &1 \/ gold_lucas n pow 2 rem &5= &4) /\
       gold_fib n pow 2=gold_companion_square(gold_lucas n)`,
  GEN_TAC THEN MP_TAC(SPECL [`gold_fib n`;`gold_lucas n`] GOLD_LUCAS_COMPANION_TEST) THEN
  REWRITE_TAC[gold_fib_nonneg;gold_lucas_nonneg] THEN MESON_TAC[]);;

let GOLD_LUCAS_COMPANION_UNIQUE = prove
 (`!m n. gold_lucas m=gold_lucas n ==> gold_fib m=gold_fib n`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `gold_fib m pow 2=gold_fib n pow 2` MP_TAC THENL
   [ASM_MESON_TAC[gold_companion_at_index]; REWRITE_TAC[GSYM INT_EQ_SQUARE_ABS] THEN
    MP_TAC(SPEC `m:num` gold_fib_nonneg) THEN MP_TAC(SPEC `n:num` gold_fib_nonneg) THEN INT_ARITH_TAC]);;

let gold_lucas_check = new_definition
 `gold_lucas_check (y:int) <=> &0<=y /\ (y pow 2 rem &5= &1 \/ y pow 2 rem &5= &4) /\
       gold_square_check(gold_companion_square y)`;;

let GOLD_LUCAS_CHECK_SPEC = prove
 (`!y:int. gold_lucas_check y <=> ?n. gold_lucas n=y`,
  GEN_TAC THEN REWRITE_TAC[gold_lucas_check;GOLD_SQUARE_CHECK_SPEC] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `z:int`))) THEN
    MP_TAC(SPECL [`abs(z:int)`;`y:int`] GOLD_LUCAS_COMPANION_TEST) THEN
    ASM_REWRITE_TAC[INT_ABS_POS;INT_POW2_ABS] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (SUBST1_TAC o SYM)) THEN
    MP_TAC(SPEC `n:num` gold_companion_at_index) THEN REWRITE_TAC[gold_lucas_nonneg] THEN MESON_TAC[]]);;

let GOLD_LUCAS_CHECK_EXAMPLE = prove
 (`gold_lucas_check(&123) /\ gold_companion_square(&123)=(&55:int) pow 2 /\ ~gold_lucas_check(&124)`,
  REWRITE_TAC[gold_lucas_check;gold_companion_square;gold_square_check] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN CONV_TAC(DEPTH_CONV gold_sqrt_conv THENC NUM_REDUCE_CONV THENC INT_REDUCE_CONV));;

let GOLD_LUCAS_INDEX_UNIQUE = prove
 (`!m n. gold_lucas m=gold_lucas n ==> m=n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `gold_height(gold_power (&0,&1) m)=gold_height(gold_power (&0,&1) n)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP (SPECL [`m:num`;`n:num`] GOLD_LUCAS_COMPANION_UNIQUE) (ASSUME `gold_lucas m=gold_lucas n`)) THEN
    UNDISCH_TAC `gold_lucas m=gold_lucas n` THEN
    REWRITE_TAC[GSYM GOLD_TRACE_LUCAS;GSYM GOLD_PHI_COEFFICIENT;gold_trace;gold_height] THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`m:num`;`n:num`] GOLD_PHI_HEIGHT_STRICT) THEN
    MP_TAC(SPECL [`n:num`;`m:num`] GOLD_PHI_HEIGHT_STRICT) THEN ASM_REWRITE_TAC[INT_LT_REFL] THEN ARITH_TAC]);;
