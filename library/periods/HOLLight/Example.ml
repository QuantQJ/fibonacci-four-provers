needs "Library/iter.ml";;
needs "Library/prime.ml";;

(* An exact return certificate for any deterministic iteration. *)
let CYCLE_INDEX_REDUCTION = prove
 (`!f:A->A. !x p. 0<p /\ ITER p f x=x ==>
    !n. ITER n f x=ITER (n MOD p) f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `ITER (n DIV p * p) (f:A->A) x=x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ITER_MUL] THEN MATCH_MP_TAC ITER_FIXPOINT THEN
    ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS `ITER (n MOD p) f (ITER (n DIV p*p) (f:A->A) x)` THEN CONJ_TAC THENL
     [REWRITE_TAC[ITER_ADD; ONCE_REWRITE_RULE[ADD_SYM] (CONJUNCT1 DIVISION_SIMP)];
      ASM_REWRITE_TAC[]]]);;

let CYCLE_RETURN_CERTIFICATE = prove
 (`!f:A->A. !x p. 0<p /\ ITER p f x=x /\
    (!r. r<p ==> (ITER r f x=x <=> r=0)) ==>
    !n. ITER n f x=x <=> p divides n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`f:A->A`;`x:A`;`p:num`] CYCLE_INDEX_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[SPEC `n:num` th]) THEN
  ASM_SIMP_TAC[DIVIDES_MOD; MOD_LT_EQ_LT]);;

let five_step = new_definition
 `five_step (x:num#num)=(SND x,(FST x+SND x) MOD 5)`;;
let five_class = new_definition
 `five_class a b=if a=0 /\ b=0 then 1 else if b=(3*a) MOD 5 then 4 else 20`;;

(* Evaluate each finite trajectory one step at a time. Every entry is a HOL
   equality derived from ITER and five_step. *)
let five_trajectory =
  let zero = prove(`!x. ITER 0 five_step x=x`,REWRITE_TAC[ITER])
  and succ = prove(`!k x. ITER (SUC k) five_step x=five_step (ITER k five_step x)`,
                   REWRITE_TAC[ITER]) in
  fun x ->
    let rec walk k eq =
      if k=20 then [eq] else
      let step = REWRITE_RULE[eq] (SPECL [mk_small_numeral k;x] succ) in
      let next = CONV_RULE (DEPTH_CONV NUM_SUC_CONV) step in
      let value = (REWRITE_CONV[five_step; FST; SND] THENC NUM_REDUCE_CONV)
                  (rhs(concl next)) in
      eq :: walk (k+1) (TRANS next value) in
    walk 0 (SPEC x zero);;

let five_rep = new_definition
 `five_rep p:num#num=if p=1 then (0,0) else if p=4 then (1,3) else (0,1)`;;

let five_table_tac =
  let pairs = List.concat (List.init 5 (fun a -> List.init 5 (fun b ->
    mk_pair(mk_small_numeral a,mk_small_numeral b)))) in
  let table = List.concat (List.map five_trajectory pairs) in
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[five_class] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[five_rep] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC(table @ [PAIR_EQ]) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let FIVE_SEED_CERTIFICATES = prove
 (`!a. a<5 ==> !b. b<5 ==>
     0<five_class a b /\ ITER (five_class a b) five_step (a,b)=(a,b) /\
     (!r. r<five_class a b ==> (ITER r five_step (a,b)=(a,b) <=> r=0))`,
  five_table_tac);;

let FIVE_SEED_RETURN = prove
 (`!a b n. ITER n five_step (a MOD 5,b MOD 5)=(a MOD 5,b MOD 5) <=>
           five_class (a MOD 5) (b MOD 5) divides n`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`five_step`;`(a MOD 5,b MOD 5)`;`five_class (a MOD 5) (b MOD 5)`]
                CYCLE_RETURN_CERTIFICATE) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `a MOD 5` FIVE_SEED_CERTIFICATES) THEN
    SIMP_TAC[MOD_LT_EQ_LT; ARITH] THEN DISCH_THEN(MP_TAC o SPEC `b MOD 5`) THEN
    SIMP_TAC[MOD_LT_EQ_LT; ARITH];
    MESON_TAC[]]);;

let five_exact_period = new_definition
 `five_exact_period a b p <=> 0<p /\
   (!n. ITER n five_step (a MOD 5,b MOD 5)=(a MOD 5,b MOD 5) <=> p divides n)`;;

let FIVE_SEED_PERIOD = prove
 (`!a b. five_exact_period a b (five_class (a MOD 5) (b MOD 5))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[five_exact_period; FIVE_SEED_RETURN] THEN
  REWRITE_TAC[five_class] THEN REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let FIVE_SEED_PERIOD_IFF = prove
 (`!a b q. five_exact_period a b q <=> q=five_class (a MOD 5) (b MOD 5)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[five_exact_period; FIVE_SEED_RETURN] THEN
    MESON_TAC[NUMBER_RULE `p divides p`; DIVIDES_ANTISYM];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FIVE_SEED_PERIOD]]);;

let FIVE_PERIOD_SPECTRUM = prove
 (`!q. (?a b. five_exact_period a b q) <=> q=1 \/ q=4 \/ q=20`,
  GEN_TAC THEN REWRITE_TAC[FIVE_SEED_PERIOD_IFF] THEN EQ_TAC THENL
   [MATCH_MP_TAC (MESON[] `(!a b. c a b=1 \/ c a b=4 \/ c a b=20) ==>
       (?a b. q=c (a MOD 5) (b MOD 5)) ==> q=1 \/ q=4 \/ q=20`) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[five_class] THEN REPEAT COND_CASES_TAC THEN REWRITE_TAC[];
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
     [MAP_EVERY EXISTS_TAC [`0`;`0`]; MAP_EVERY EXISTS_TAC [`1`;`3`];
      MAP_EVERY EXISTS_TAC [`0`;`1`]] THEN
    REWRITE_TAC[five_class] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]);;

let FIVE_CYCLE_COVER = prove
 (`!a. a<5 ==> !b. b<5 ==> ?k. k<five_class a b /\
    ITER k five_step (five_rep (five_class a b))=(a,b)`,
  ONCE_REWRITE_TAC[MESON[]
    `(?k:num. k<p /\ P k) <=> ~(!k. k<p ==> ~P k)`] THEN five_table_tac);;

let FIVE_CYCLE_POSITIONS = prove
 (`!a. a<5 ==> !b. b<5 ==> !i. i<five_class a b ==> !j. j<five_class a b ==>
    ITER i five_step (five_rep (five_class a b))=(a,b) /\
    ITER j five_step (five_rep (five_class a b))=(a,b) ==> i=j`,
  five_table_tac);;

let FIVE_UNIQUE_PHASE = prove
 (`!a b. ?!k. k<five_class (a MOD 5) (b MOD 5) /\
    ITER k five_step (five_rep (five_class (a MOD 5) (b MOD 5)))=(a MOD 5,b MOD 5)`,
  let at_residues th =
    let apply_bound v h =
      MP (SPEC v h) (prove(mk_binop `(<):num->num->bool` v `5`,ARITH_TAC)) in
    apply_bound `b MOD 5` (apply_bound `a MOD 5` th) in
  REPEAT GEN_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ACCEPT_TAC(at_residues FIVE_CYCLE_COVER);
    MAP_EVERY X_GEN_TAC [`i:num`;`j:num`] THEN STRIP_TAC THEN
    MP_TAC(SPEC `i:num` (at_residues FIVE_CYCLE_POSITIONS)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]]);;

let five_class_count = new_definition
 `five_class_count p=nsum (0..4) (\a. nsum (0..4) (\b. if five_class a b=p then 1 else 0))`;;

let FIVE_CYCLE_COUNTS = prove
 (`five_class_count 1=1 /\ five_class_count 4=4 /\ five_class_count 20=20`,
  REWRITE_TAC[five_class_count] THEN CONV_TAC(DEPTH_CONV EXPAND_NSUM_CONV) THEN
  REWRITE_TAC[five_class] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* Return moduli for arbitrary pairs and the inverse problem at period 24. *)
let period_advance = new_definition
 `period_advance (x:num#num)=(SND x,FST x+SND x)`;;
let period_reduce = new_definition
 `period_reduce d (x:num#num)=(FST x MOD d,SND x MOD d)`;;
let period_step = new_definition
 `period_step d (x:num#num)=period_reduce d (period_advance x)`;;

let PERIOD_ITER_REDUCTION = prove
 (`!d x n. ITER n (period_step d) (period_reduce d x)=
            period_reduce d (ITER n period_advance x)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER; period_step; period_reduce; period_advance; FST; SND;
                  MOD_MOD_REFL; MOD_ADD_MOD]);;

let period_iter_compute =
  let zero = prove(`!x. ITER 0 period_advance x=x`,REWRITE_TAC[ITER])
  and succ = prove(`!k x. ITER (SUC k) period_advance x=period_advance (ITER k period_advance x)`,
                   REWRITE_TAC[ITER]) in
  fun n x ->
    let rec walk k eq =
      if k=n then eq else
      let step = REWRITE_RULE[eq] (SPECL [mk_small_numeral k;x] succ) in
      let next = CONV_RULE (DEPTH_CONV NUM_SUC_CONV) step in
      let value = (REWRITE_CONV[period_advance; FST; SND] THENC NUM_REDUCE_CONV) (rhs(concl next)) in
      walk (k+1) (TRANS next value) in
    walk 0 (SPEC x zero);;

let period_returns = new_definition
 `period_returns d x n <=> ITER n (period_step d) (period_reduce d x)=period_reduce d x`;;

let period_gap = new_definition
 `period_gap a b=(a-b)+(b-a)`;;

let PERIOD_GAP_CONG = prove
 (`!a b d. (a == b) (mod d) <=> d divides period_gap a b`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `a<=b \/ b<=a`) THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[period_gap; ARITH_RULE `(a+x)-a=x`;ARITH_RULE `a-(a+x)=0`;ADD_CLAUSES] THEN
  NUMBER_TAC);;

let period_return_factor = new_definition
 `period_return_factor (x:num#num) n =
    gcd(period_gap (FST(ITER n period_advance x)) (FST x),
        period_gap (SND(ITER n period_advance x)) (SND x))`;;

let PERIOD_RETURN_GCD = prove
 (`!d x n. period_returns d x n <=> d divides period_return_factor x n`,
  REWRITE_TAC[period_returns;PERIOD_ITER_REDUCTION;period_reduce;PAIR_EQ;
              GSYM CONG;PERIOD_GAP_CONG;period_return_factor;DIVIDES_GCD]);;

let period_gcd_at n x =
  REWRITE_TAC[PERIOD_RETURN_GCD;period_return_factor;period_iter_compute n x;
              FST;SND;period_gap] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV GCD_CONV) THEN REWRITE_TAC[];;

let LUCAS_RETURN_8 = prove
 (`!d. period_returns d (2,1) 8 <=> d divides 15`, GEN_TAC THEN period_gcd_at 8 `2,1`);;
let LUCAS_RETURN_12 = prove
 (`!d. period_returns d (2,1) 12 <=> d divides 40`, GEN_TAC THEN period_gcd_at 12 `2,1`);;
let LUCAS_RETURN_24 = prove
 (`!d. period_returns d (2,1) 24 <=> d divides 720`, GEN_TAC THEN period_gcd_at 24 `2,1`);;
let FIB_RETURN_8 = prove
 (`!d. period_returns d (0,1) 8 <=> d divides 3`, GEN_TAC THEN period_gcd_at 8 `0,1`);;
let FIB_RETURN_12 = prove
 (`!d. period_returns d (0,1) 12 <=> d divides 8`, GEN_TAC THEN period_gcd_at 12 `0,1`);;
let FIB_RETURN_24 = prove
 (`!d. period_returns d (0,1) 24 <=> d divides 144`, GEN_TAC THEN period_gcd_at 24 `0,1`);;

let CYCLE_ORDER_EXISTS = prove
 (`!f:A->A. !x. ?q. !n. ITER n f x=x <=> q divides n`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`(=):A->A->bool`;`f:A->A`;`x:A`] ORDER_EXISTENCE_ITER) THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

let DIVISOR_COVER_24 =
  let short = prove
   (`!q. q<25 ==> q divides 24 ==> q=24 \/ q divides 12 \/ q divides 8`,
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV) in
  prove
   (`!q. q divides 24 ==> q=24 \/ q divides 12 \/ q divides 8`,
    GEN_TAC THEN DISCH_THEN(fun div ->
      let bound = MATCH_MP (ARITH_RULE `q<=24 \/ 24=0 ==> q<25`) (MATCH_MP DIVIDES_LE div) in
      ACCEPT_TAC (MP (MP (SPEC `q:num` short) bound) div)));;

let CYCLE_EXACT_24 = prove
 (`!f:A->A. !x. (!n. ITER n f x=x <=> 24 divides n) <=>
    ITER 24 f x=x /\ ~(ITER 12 f x=x) /\ ~(ITER 8 f x=x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:A->A`;`x:A`] CYCLE_ORDER_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[DIVISOR_COVER_24;prove(`24 divides 24 /\ ~(24 divides 12) /\ ~(24 divides 8)`,REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV)]);;

let LUCAS_EXACT_24_DIVISORS = prove
 (`!d. (!n. period_returns d (2,1) n <=> 24 divides n) <=>
    d divides 720 /\ ~(d divides 40) /\ ~(d divides 15)`,
  GEN_TAC THEN REWRITE_TAC[period_returns; CYCLE_EXACT_24] THEN
  REWRITE_TAC[GSYM period_returns;LUCAS_RETURN_24;LUCAS_RETURN_12;LUCAS_RETURN_8]);;

let FIB_EXACT_24_DIVISORS = prove
 (`!d. (!n. period_returns d (0,1) n <=> 24 divides n) <=>
    d divides 144 /\ ~(d divides 8) /\ ~(d divides 3)`,
  GEN_TAC THEN REWRITE_TAC[period_returns; CYCLE_EXACT_24] THEN
  REWRITE_TAC[GSYM period_returns;FIB_RETURN_24;FIB_RETURN_12;FIB_RETURN_8]);;

(* Prove the finite cases and use the divisor bound to exclude every larger modulus. *)
let period_moduli_list_tac divisor_test bound =
  let bounded = prove(bound,
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[MEM; DIVIDES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
  GEN_TAC THEN REWRITE_TAC[divisor_test] THEN
  let threshold = fst(dest_imp(snd(dest_forall bound))) in
  ASM_CASES_TAC threshold THENL
   [ASM_SIMP_TAC[bounded];
    EQ_TAC THENL
     [DISCH_THEN(fun h -> MP_TAC (MATCH_MP DIVIDES_LE (CONJUNCT1 h))) THEN ASM_ARITH_TAC;
      REWRITE_TAC[MEM] THEN ASM_ARITH_TAC]];;

let FIB_EXACT_24_MODULI = prove
 (`!d. (!n. period_returns d (0,1) n <=> 24 divides n) <=>
       MEM d [6;9;12;16;18;24;36;48;72;144]`,
  period_moduli_list_tac FIB_EXACT_24_DIVISORS
   `!d. d<145 ==> ((d divides 144 /\ ~(d divides 8) /\ ~(d divides 3)) <=>
                   MEM d [6;9;12;16;18;24;36;48;72;144])`);;

let LUCAS_EXACT_24_MODULI = prove
 (`!d. (!n. period_returns d (2,1) n <=> 24 divides n) <=>
       MEM d [6;9;12;16;18;24;30;36;45;48;60;72;80;90;120;144;180;240;360;720]`,
  period_moduli_list_tac LUCAS_EXACT_24_DIVISORS
   `!d. d<721 ==> ((d divides 720 /\ ~(d divides 40) /\ ~(d divides 15)) <=>
                   MEM d [6;9;12;16;18;24;30;36;45;48;60;72;80;90;120;144;180;240;360;720])`);;

(* Taking the gcd of two indices intersects their sets of returning moduli. *)
let PERIOD_RETURNS_GCD_INDEX = prove
 (`!d x m n. period_returns d x (gcd(m,n)) <=>
             period_returns d x m /\ period_returns d x n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_returns] THEN
  MP_TAC(ISPECL [`period_step d`;`period_reduce d x`] CYCLE_ORDER_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN ASM_REWRITE_TAC[DIVIDES_GCD]);;

let PERIOD_FACTOR_STRONG_DIVISIBILITY = prove
 (`!x m n. period_return_factor x (gcd(m,n)) =
           gcd(period_return_factor x m,period_return_factor x n)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [DIVISORS_EQ] THEN
  REWRITE_TAC[DIVIDES_GCD; GSYM PERIOD_RETURN_GCD; PERIOD_RETURNS_GCD_INDEX]);;

let PERIOD_FACTOR_INDEX_DIVIDES = prove
 (`!x m n. m divides n ==> period_return_factor x m divides period_return_factor x n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`x:num#num`;`m:num`;`n:num`] PERIOD_FACTOR_STRONG_DIVISIBILITY) THEN
  ASM_SIMP_TAC[NUMBER_RULE `m divides n ==> gcd(m,n)=m`] THEN MESON_TAC[GCD]);;

(* Powers of the recurrence map, kept linear in the initial coordinates. *)
let period_linear = new_definition
 `period_linear u v (x:num#num) =
     (u*FST x + v*SND x, v*FST x + (u+v)*SND x)`;;

let period_linear_power =
  let zero = prove
   (`!x. ITER 0 period_advance x=period_linear 1 0 x`,
    REWRITE_TAC[ITER;period_linear;MULT_CLAUSES;ADD_CLAUSES;PAIR]) in
  let next = prove
   (`!k u v x. ITER k period_advance x=period_linear u v x ==>
                ITER (SUC k) period_advance x=period_linear v (u+v) x`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ITER;period_advance;period_linear;FST;SND;PAIR_EQ] THEN
    CONV_TAC NUM_RING) in
  let rec power n =
    if n=0 then SPEC_ALL zero else
    CONV_RULE NUM_REDUCE_CONV (MATCH_MP next (power (n-1))) in
  fun n -> GEN_ALL(power n);;

let PERIOD_LINEAR_8 = period_linear_power 8;;
let PERIOD_LINEAR_12 = period_linear_power 12;;
let PERIOD_LINEAR_24 = period_linear_power 24;;

let period_seed_weight = new_definition
 `period_seed_weight a b = gcd(a+3*b,5*b)`;;

let period_weight_tac power first_gap second_gap =
  REPEAT GEN_TAC THEN REWRITE_TAC[period_return_factor;power;period_linear;FST;SND] THEN
  let gap1 = ARITH_RULE first_gap and gap2 = ARITH_RULE second_gap in
  REWRITE_TAC[period_gap;gap1;gap2;ADD_CLAUSES;period_seed_weight;GSYM GCD_LMUL] THEN
  NUMBER_TAC;;

let PERIOD_FACTOR_8_ALL = prove
 (`!a b. period_return_factor (a,b) 8 = 3 * period_seed_weight a b`,
  period_weight_tac PERIOD_LINEAR_8
   `(13*a+21*b)-a=12*a+21*b /\ a-(13*a+21*b)=0`
   `(21*a+(13+21)*b)-b=21*a+33*b /\ b-(21*a+(13+21)*b)=0`);;
let PERIOD_FACTOR_12_ALL = prove
 (`!a b. period_return_factor (a,b) 12 = 8 * period_seed_weight a b`,
  period_weight_tac PERIOD_LINEAR_12
   `(89*a+144*b)-a=88*a+144*b /\ a-(89*a+144*b)=0`
   `(144*a+(89+144)*b)-b=144*a+232*b /\ b-(144*a+(89+144)*b)=0`);;
let PERIOD_FACTOR_24_ALL = prove
 (`!a b. period_return_factor (a,b) 24 = 144 * period_seed_weight a b`,
  period_weight_tac PERIOD_LINEAR_24
   `(28657*a+46368*b)-a=28656*a+46368*b /\ a-(28657*a+46368*b)=0`
   `(46368*a+(28657+46368)*b)-b=46368*a+75024*b /\ b-(46368*a+(28657+46368)*b)=0`);;
let PERIOD_EXACT_24_ALL = prove
 (`!d a b. (!n. period_returns d (a,b) n <=> 24 divides n) <=>
     d divides (144 * period_seed_weight a b) /\
     ~(d divides (8 * period_seed_weight a b)) /\
     ~(d divides (3 * period_seed_weight a b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_returns;CYCLE_EXACT_24] THEN
  REWRITE_TAC[GSYM period_returns;PERIOD_RETURN_GCD;PERIOD_FACTOR_8_ALL;
              PERIOD_FACTOR_12_ALL;PERIOD_FACTOR_24_ALL]);;

let PERIOD_SEED_WEIGHT_BOUND = prove
 (`!a b. period_seed_weight a b divides 5*gcd(a,b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_seed_weight;GSYM GCD_LMUL;DIVIDES_GCD] THEN
  NUMBER_TAC);;

let PERIOD_SEED_WEIGHT_FIVE = prove
 (`!a b. 5 divides period_seed_weight a b <=> (a == 2*b) (mod 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_seed_weight;DIVIDES_GCD] THEN
  MP_TAC(SPECL [`a:num`;`2*b`;`3*b`;`5`]
    (NUMBER_RULE `!a b c d:num. (a+c == b+c) (mod d) <=> (a == b) (mod d)`)) THEN
  REWRITE_TAC[CONG;ARITH_RULE `2*b+3*b=5*b`;MOD_MULT;DIVIDES_MOD]);;

let PERIOD_PRIMITIVE_WEIGHT = prove
 (`!a b. gcd(a,b)=1 ==>
    period_seed_weight a b = if (a == 2*b) (mod 5) then 5 else 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:num`;`b:num`] PERIOD_SEED_WEIGHT_BOUND) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  SUBGOAL_THEN `!w. w divides 5 <=> w=1 \/ w=5` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `w divides 5`)) THEN
      SUBGOAL_THEN `!w. w<6 ==> w divides 5 ==> w=1 \/ w=5` MP_TAC THENL
       [CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
        DISCH_THEN(MP_TAC o SPEC `w:num`) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      MESON_TAC[DIVIDES_1;DIVIDES_REFL]];ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THEN ASM_REWRITE_TAC[GSYM PERIOD_SEED_WEIGHT_FIVE] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let PERIOD_PRIMITIVE_24_CLASS = prove
 (`!a b d. gcd(a,b)=1 ==>
   ((!n. period_returns d (a,b) n <=> 24 divides n) <=>
    if (a == 2*b) (mod 5)
    then (!n. period_returns d (2,1) n <=> 24 divides n)
    else (!n. period_returns d (0,1) n <=> 24 divides n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[PERIOD_EXACT_24_ALL;FIB_EXACT_24_DIVISORS;LUCAS_EXACT_24_DIVISORS] THEN
  ASM_SIMP_TAC[PERIOD_PRIMITIVE_WEIGHT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[period_seed_weight] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV GCD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let PERIOD_WEIGHT_ZERO = prove
 (`!a b. period_seed_weight a b=0 <=> a=0 /\ b=0`,
  REWRITE_TAC[period_seed_weight;GCD_ZERO] THEN ARITH_TAC);;

let PERIOD_LARGEST_24_MODULUS = prove
 (`!a b. ~(a=0 /\ b=0) ==>
    (!n. period_returns (144 * period_seed_weight a b) (a,b) n <=> 24 divides n) /\
    (!d. (!n. period_returns d (a,b) n <=> 24 divides n) ==>
          d <= 144 * period_seed_weight a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM PERIOD_WEIGHT_ZERO] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[PERIOD_EXACT_24_ALL;DIVIDES_REFL;DIVIDES_RMUL2_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[prove(`~(144 divides 8) /\ ~(144 divides 3)`,
                    REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV)] THEN
  ASM_MESON_TAC[DIVIDES_LE;MULT_EQ_0;ARITH_RULE `~(144=0)`]);;

(* A proper divisor of n divides n/t for some prime factor t. *)
let PERIOD_PRIME_COVER = prove
 (`!r n. 0<n /\ r divides n /\ ~(r=n)
         ==> ?k t. prime t /\ n=k*t /\ r divides k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:num`) ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(u=1)` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPEC `u:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `v:num`))) THEN
  MAP_EVERY EXISTS_TAC [`r*v:num`;`t:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[MULT_AC]; MESON_TAC[]]);;

let PERIOD_EXACT_PRIME_CUTS = prove
 (`!f:A->A. !x n. 0<n ==> ((!j. ITER j f x=x <=> n divides j) <=>
    ITER n f x=x /\ (!k t. prime t /\ n=k*t ==> ~(ITER k f x=x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A->A`;`x:A`] CYCLE_ORDER_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(fun same -> REWRITE_TAC[same;DIVIDES_REFL]) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `0<k /\ k<n` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `0<k` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_EQ_0;LT_NZ];ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `k=k*1`] THEN
      ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=t ==> 1<t`;LT_NZ];
      ASM_MESON_TAC[DIVIDES_LE;NOT_LT;LT_NZ]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cuts")) THEN
    ASM_CASES_TAC `r:num=n` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(MATCH_MP (SPECL [`r:num`;`n:num`] PERIOD_PRIME_COVER)
      (end_itlist CONJ [ASSUME `0<n`;ASSUME `r divides n`;ASSUME `~(r:num=n)`])) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC)) THEN
    USE_THEN "cuts" (fun th -> CONTR_TAC (MP (NOT_ELIM (MP
      (SPECL [`k:num`;`t:num`] th) (CONJ (ASSUME `prime t`) (ASSUME `n=k*t`))))
      (ASSUME `r divides k`)))]);;

let PERIOD_SEED_PRIME_PREIMAGE = prove
 (`!d x n. 0<n ==> ((!j. period_returns d x j <=> n divides j) <=>
    d divides period_return_factor x n /\
    (!k t. prime t /\ n=k*t ==> ~(d divides period_return_factor x k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[period_returns;PERIOD_EXACT_PRIME_CUTS] THEN
  REWRITE_TAC[GSYM period_returns;PERIOD_RETURN_GCD]);;

let period_energy = new_definition
 `period_energy (x:num#num)=FST x+2*SND x`;;

let PERIOD_ENERGY_RISE = prove
 (`!x. 0<period_energy x ==> period_energy x < period_energy (period_advance x)`,
  REWRITE_TAC[FORALL_PAIR_THM;period_energy;period_advance;FST;SND] THEN ARITH_TAC);;

let PERIOD_ENERGY_ITER = prove
 (`!n x. 0<period_energy x ==> period_energy x < period_energy (ITER (SUC n) period_advance x)`,
  INDUCT_TAC THENL [REWRITE_TAC[ITER;PERIOD_ENERGY_RISE];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num#num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ITER] THEN
  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `period_energy (ITER (SUC n) period_advance x)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PERIOD_ENERGY_RISE THEN ASM_ARITH_TAC);;

let PERIOD_FACTOR_POSITIVE = prove
 (`!x n. ~(x=(0,0)) /\ 0<n ==> 0<period_return_factor x n`,
  let pair_eq = prove
   (`!u v:num#num. (FST u=FST v /\ SND u=SND v) <=> u=v`,
    REWRITE_TAC[FORALL_PAIR_THM;FST;SND;PAIR_EQ]) in
  let energy_pos = prove
   (`!u. ~(u=(0,0)) ==> 0<period_energy u`,
    REWRITE_TAC[FORALL_PAIR_THM;PAIR_EQ;period_energy;FST;SND] THEN ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LT_NZ;period_return_factor;GCD_ZERO;period_gap;
    ARITH_RULE `(a-b)+(b-a)=0 <=> a=b`;pair_eq] THEN
  DISCH_TAC THEN MP_TAC(SPECL [`PRE n`;`x:num#num`] PERIOD_ENERGY_ITER) THEN
  ASM_SIMP_TAC[ARITH_RULE `0<n ==> SUC(PRE n)=n`;energy_pos;LT_REFL]);;

let PERIOD_SEED_MAXIMUM_PREIMAGE = prove
 (`!d x n. 0<n /\ ~(x=(0,0)) /\ (!j. period_returns d x j <=> n divides j)
    ==> d divides period_return_factor x n /\ d<=period_return_factor x n /\
        (!j. period_returns (period_return_factor x n) x j <=> n divides j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`x:num#num`;`n:num`] PERIOD_SEED_PRIME_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_SEED_PRIME_PREIMAGE;DIVIDES_REFL] THEN
  ASM_MESON_TAC[PERIOD_FACTOR_POSITIVE;DIVIDES_LE;DIVIDES_TRANS;LT_NZ]);;

let PERIOD_SEED_PREIMAGE_EXISTS = prove
 (`!x n. 0<n /\ ~(x=(0,0)) ==>
   ((?d. 0<d /\ (!j. period_returns d x j <=> n divides j)) <=>
    (!k t. prime t /\ n=k*t ==> ~(period_return_factor x n divides period_return_factor x k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`d:num`;`x:num#num`;`n:num`] PERIOD_SEED_MAXIMUM_PREIMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[PERIOD_SEED_PRIME_PREIMAGE;DIVIDES_REFL];
    DISCH_TAC THEN EXISTS_TAC `period_return_factor x n` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PERIOD_FACTOR_POSITIVE];ALL_TAC] THEN
    MATCH_MP_TAC (snd(EQ_IMP_RULE (MP (SPECL [`period_return_factor x n`;`x:num#num`;`n:num`]
      PERIOD_SEED_PRIME_PREIMAGE) (ASSUME `0<n`)))) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL]]);;
let period_moduli_with_cuts = new_definition
 `period_moduli_with_cuts x n cuts =
    FILTER (\d. d divides period_return_factor x n /\
      ALL (\k. ~(d divides period_return_factor x k)) cuts)
    (list_of_seq SUC (period_return_factor x n))`;;

let PERIOD_POSITIVE_RANGE = prove
 (`!m d. MEM d (list_of_seq SUC m) <=> 0<d /\ d<=m`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[list_of_seq;MEM_APPEND;MEM] THEN ARITH_TAC);;

let PERIOD_SEED_PREIMAGE_SIEVE = prove
 (`!x n cuts d. ~(x=(0,0)) /\ 0<n /\
     (!k. MEM k cuts ==> 0<k /\ k<n) /\
     (!k t. prime t /\ n=k*t ==> MEM k cuts)
     ==> (MEM d (period_moduli_with_cuts x n cuts) <=>
          0<d /\ (!j. period_returns d x j <=> n divides j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[period_moduli_with_cuts;MEM_FILTER;PERIOD_POSITIVE_RANGE;GSYM ALL_MEM] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC (snd(EQ_IMP_RULE (MP (SPECL [`d:num`;`x:num#num`;`n:num`] PERIOD_SEED_PRIME_PREIMAGE) (ASSUME `0<n`)))) THEN ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exact")) THEN
    SUBGOAL_THEN `d divides period_return_factor x n` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM PERIOD_RETURN_GCD] THEN ASM_REWRITE_TAC[DIVIDES_REFL];ALL_TAC] THEN
    SUBGOAL_THEN `d<=period_return_factor x n` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_LE;LT_NZ;PERIOD_FACTOR_POSITIVE];ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM PERIOD_RETURN_GCD] THEN
    ASM_MESON_TAC[DIVIDES_LE;LT_NZ;NOT_LE]]);;

let period_seed_moduli = new_definition
 `period_seed_moduli x n = period_moduli_with_cuts x n
    (FILTER (\k. k divides n) (list_of_seq SUC (n-1)))`;;

let PERIOD_SEED_MODULI_COMPLETE = prove
 (`!x n d. ~(x=(0,0)) /\ 0<n ==> (MEM d (period_seed_moduli x n) <=>
      0<d /\ (!j. period_returns d x j <=> n divides j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[period_seed_moduli] THEN
  MATCH_MP_TAC PERIOD_SEED_PREIMAGE_SIEVE THEN
  ASM_REWRITE_TAC[MEM_FILTER;PERIOD_POSITIVE_RANGE] THEN CONJ_TAC THENL
   [ARITH_TAC; REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `0<k` ASSUME_TAC THENL [ASM_MESON_TAC[LT_NZ;MULT_EQ_0];ALL_TAC] THEN
    SUBGOAL_THEN `k<n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `k=k*1`] THEN
      ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=t ==> 1<t`;LT_NZ];
      REPEAT CONJ_TAC THENL [ASM_MESON_TAC[divides];FIRST_ASSUM ACCEPT_TAC;UNDISCH_TAC `k<n` THEN ARITH_TAC]]]);;

let PERIOD_SEED_FIFTEEN_EXAMPLES =
  let factors x = map (fun n ->
    let th = REWRITE_CONV[period_return_factor;period_iter_compute n x;FST;SND;period_gap]
      (list_mk_comb(`period_return_factor`,[x;mk_small_numeral n])) in
    CONV_RULE(RAND_CONV (NUM_REDUCE_CONV THENC DEPTH_CONV GCD_CONV)) th) [1;3;5;15] in
  let range n = CONV_RULE(RAND_CONV NUM_REDUCE_CONV)
    (LIST_OF_SEQ_CONV (list_mk_comb(`list_of_seq:(num->num)->num->num list`,[`SUC`;mk_small_numeral n]))) in
  let filter_at p xs =
    let nil = ISPEC p (GEN `P:A->bool` (CONJUNCT1 FILTER))
    and cons = GENL [`P:A->bool`;`h:A`;`t:A list`] (CONJUNCT2 FILTER) in
    let rec walk l = if l=[] then nil else
      let h=hd l and t=tl l in
      let th = ISPECL [p;h;mk_list(t,`:num`)] cons in
      let test = (BETA_CONV THENC REWRITE_CONV[ALL;DIVIDES_MOD] THENC NUM_REDUCE_CONV)
        (mk_comb(p,h)) in
      REWRITE_RULE[test;walk t] th in
    walk xs in
  let cuts = filter_at `\k:num. k divides 15` (map mk_small_numeral (1--14)) in
  let table x g =
    let fs = factors x in
    let pred0 = mk_abs(`d:num`,list_mk_comb(`(/\)`,
      [list_mk_comb(`(divides):num->num->bool`,[`d:num`;mk_small_numeral g]);
       subst [x,`x:num#num`] `ALL (\k. ~(d divides period_return_factor x k)) [1;3;5]`])) in
    let pred = rhs(concl(REWRITE_CONV(ALL::fs) pred0)) in
    let result = filter_at pred (map mk_small_numeral (1--g)) in
    REWRITE_TAC[period_seed_moduli;period_moduli_with_cuts;ARITH_RULE `15-1=14`;range 14;cuts] THEN
    REWRITE_TAC(ALL::fs) THEN REWRITE_TAC[range g;result] in
  prove
   (`period_seed_moduli (1,4) 15=[22] /\ period_seed_moduli (1,5) 15=[]`,
    CONJ_TAC THENL [table `1,4` 22;table `1,5` 2]);;
let PERIOD_ZERO_SEED_PREIMAGE = prove
 (`!d n. (!j. period_returns d (0,0) j <=> n divides j) <=> n=1`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!j. period_returns d (0,0) j` ASSUME_TAC THENL
   [REWRITE_TAC[period_returns;PERIOD_ITER_REDUCTION] THEN
    SUBGOAL_THEN `!j. ITER j period_advance (0,0)=(0,0)` (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;period_advance;FST;SND;ADD_CLAUSES];
    ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_ONE;DIVIDES_1]]);;

(* The return moduli are a disjoint union of exact-period classes. *)
let PERIOD_MODULI_PARTITION = prove
 (`!x n. ~(x=(0,0)) /\ 0<n ==>
    UNIONS (IMAGE (\k. set_of_list (period_seed_moduli x k)) {k | k divides n}) =
    {d | d divides period_return_factor x n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; IN_SET_OF_LIST] THEN
  X_GEN_TAC `d:num` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `0<k` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_ZERO;LT_NZ];ALL_TAC] THEN
    ASM_MESON_TAC[PERIOD_SEED_MODULI_COMPLETE;PERIOD_RETURN_GCD];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`period_step d`;`period_reduce d x`] CYCLE_ORDER_EXISTS) THEN
    REWRITE_TAC[GSYM period_returns] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (LABEL_TAC "order")) THEN
    SUBGOAL_THEN `k divides n` ASSUME_TAC THENL
     [ASM_MESON_TAC[PERIOD_RETURN_GCD];ALL_TAC] THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `0<k /\ 0<d` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO;LT_NZ;PERIOD_FACTOR_POSITIVE];ALL_TAC] THEN
    ASM_SIMP_TAC[PERIOD_SEED_MODULI_COMPLETE]]);;

let PERIOD_MODULUS_COUNT_SUM = prove
 (`!x n. ~(x=(0,0)) /\ 0<n ==>
    nsum {k | k divides n} (\k. CARD(set_of_list(period_seed_moduli x k))) =
    CARD {d | d divides period_return_factor x n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  ASM_SIMP_TAC[GSYM PERIOD_MODULI_PARTITION] THEN
  MATCH_MP_TAC CARD_UNIONS_IMAGE THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_DIVISORS;LT_NZ];REWRITE_TAC[FINITE_SET_OF_LIST];ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM;EXTENSION;IN_INTER;NOT_IN_EMPTY;IN_SET_OF_LIST] THEN
  MAP_EVERY X_GEN_TAC [`i:num`;`j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<i /\ 0<j` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LT_NZ;DIVIDES_ZERO];ALL_TAC] THEN
  ASM_SIMP_TAC[PERIOD_SEED_MODULI_COMPLETE] THEN
  ASM_MESON_TAC[DIVIDES_ANTISYM;DIVIDES_REFL]);;

needs "Library/multiplicative.ml";;

let PERIOD_MODULUS_COUNT_MOBIUS = prove
 (`!x n. ~(x=(0,0)) /\ 0<n ==>
    &(CARD(set_of_list(period_seed_moduli x n))) =
    sum {k | k divides n} (\k. mobius k * &(CARD {d | d divides period_return_factor x (n DIV k)}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\k. &(CARD(set_of_list(period_seed_moduli x k))):real`;
    `\k. &(CARD {d | d divides period_return_factor x k}):real`] MOBIUS_INVERSION) THEN
  REWRITE_TAC[BETA_THM;ARITH_RULE `1<=k <=> 0<k`] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE {k:num | k divides m}` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_DIVISORS;LT_NZ];ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM;PERIOD_MODULUS_COUNT_SUM];
    ASM_MESON_TAC[]]);;

let PERIOD_MODULUS_COUNT_24_FORMULA =
  let divisor_table (n,tm) =
    let limit = mk_small_numeral(n + 1) in
    let d = `d:num` in
    let v,body = dest_forall(concl(REWRITE_RULE [EXTENSION;IN_ELIM_THM;IN_INSERT;NOT_IN_EMPTY] (ASSUME tm))) in
    let pred = subst [d,v] body in
    let bound = mk_forall(d,mk_imp(mk_binop `(<):num->num->bool` d limit,pred)) in
    let small = prove(bound,CONV_TAC EXPAND_CASES_CONV THEN
      REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV) in
    prove(tm,REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_INSERT;NOT_IN_EMPTY] THEN
      X_GEN_TAC d THEN ASM_CASES_TAC (mk_binop `(<):num->num->bool` d limit) THENL
       [ASM_SIMP_TAC[small];EQ_TAC THENL
         [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;ASM_ARITH_TAC]]) in
  let tables = map divisor_table
   [4,`{k | k divides 4}={1,2,4}`; 8,`{k | k divides 8}={1,2,4,8}`;
    12,`{k | k divides 12}={1,2,3,4,6,12}`; 24,`{k | k divides 24}={1,2,3,4,6,8,12,24}`] in
  prove
   (`!x. ~(x=(0,0)) ==>
      CARD(set_of_list(period_seed_moduli x 24)) +
      CARD{d | d divides period_return_factor x 12} + CARD{d | d divides period_return_factor x 8} =
      CARD{d | d divides period_return_factor x 24} + CARD{d | d divides period_return_factor x 4}`,
    GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY (fun (n,table) ->
      let m = mk_small_numeral n in
      let h = MP (SPECL [`x:num#num`;m] PERIOD_MODULUS_COUNT_SUM)
        (CONJ (ASSUME `~(x=(0,0))`) (EQT_ELIM(NUM_REDUCE_CONV (mk_binop `(<):num->num->bool` `0` m)))) in
      let sums = LAND_CONV (REWRITE_CONV[table] THENC
        SIMP_CONV [NSUM_CLAUSES;FINITE_INSERT;FINITE_EMPTY;IN_INSERT;NOT_IN_EMPTY] THENC
        NUM_REDUCE_CONV THENC REWRITE_CONV[COND_CLAUSES;ADD_CLAUSES]) in
      MP_TAC(CONV_RULE sums h)) (zip [4;8;12;24] tables) THEN
    ARITH_TAC);;

let PERIOD_MODULUS_COUNT_TWENTY_FOUR =
  let count x th =
    let d = `d:num` in
    let xs = rand(rand(snd(dest_forall(concl th)))) in
    let s = mk_comb(`set_of_list:num list->num->bool`,xs) in
    let law = SPECL [x;`24`;d] PERIOD_SEED_MODULI_COMPLETE in
    let hyp = prove(lhand(concl law),REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV) in
    let mem = REWRITE_RULE[th] (MP law hyp) in
    let positive = prove(mk_forall(d,mk_imp(list_mk_comb(`MEM:num->num list->bool`,[d;xs]),`0<d`)),
      GEN_TAC THEN REWRITE_TAC[MEM] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (fun h -> SUBST1_TAC h ORELSE CONTR_TAC h)) THEN
      CONV_TAC NUM_REDUCE_CONV) in
    let eq = prove(mk_eq(mk_comb(`set_of_list:num list->num->bool`,
        list_mk_comb(`period_seed_moduli`,[x;`24`])),s),
      REWRITE_TAC[EXTENSION;IN_SET_OF_LIST] THEN X_GEN_TAC d THEN
      REWRITE_TAC[mem] THEN MESON_TAC[positive]) in
    let spec = ISPEC xs HAS_SIZE_SET_OF_LIST in
    let distinct = prove(rand(concl spec),REWRITE_TAC[PAIRWISE;ALL] THEN CONV_TAC NUM_REDUCE_CONV) in
    let card = REWRITE_RULE[HAS_SIZE;FINITE_SET_OF_LIST]
      (MATCH_MP (snd(EQ_IMP_RULE spec)) distinct) in
    TRANS (AP_TERM `CARD:(num->bool)->num` eq)
      (CONV_RULE (RAND_CONV (REWRITE_CONV[LENGTH] THENC NUM_REDUCE_CONV)) card) in
  CONJ (count `0,1` FIB_EXACT_24_MODULI) (count `2,1` LUCAS_EXACT_24_MODULI);;

(* Cassini for the unreduced orbit, with the successor kept positive. *)
let PERIOD_FIB_CASSINI = prove
 (`!n. let x = FST(ITER n period_advance (0,1)) in
       let y = SND(ITER n period_advance (0,1)) in
       0<y /\ (y*y=x*(x+y)+1 \/ x*(x+y)=y*y+1)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER;period_advance;FST;SND] THENL [ARITH_TAC;POP_ASSUM MP_TAC THEN ARITH_TAC]);;

let ODD_POWER_RETURN_TEST = prove
 (`!d n j. 2<d /\ coprime(d,2) /\ period_returns d (0,1) n ==>
    (period_returns (d EXP j) (0,1) n <=>
     d EXP j divides FST(ITER n period_advance (0,1)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `n:num` PERIOD_FIB_CASSINI) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[PERIOD_RETURN_GCD;period_return_factor;DIVIDES_GCD;FST;SND;period_gap] THEN
  SPEC_TAC(`SND(ITER n period_advance (0,1))`,`y:num`) THEN
  SPEC_TAC(`FST(ITER n period_advance (0,1))`,`x:num`) THEN
  GEN_TAC THEN INDUCT_TAC THENL [ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(x-0)+(0-x)=x`; ARITH_RULE `(SUC y-1)+(1-SUC y)=y`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cass")) THEN STRIP_TAC THEN
  SUBGOAL_THEN `y*(y+2)=x*(x+SUC y)` ASSUME_TAC THENL
   [USE_THEN "cass" DISJ_CASES_TAC THENL
     [ASM_ARITH_TAC;
      SUBGOAL_THEN `d divides 2` MP_TAC THENL
       [SUBGOAL_THEN `y*(y+2)+2=x*(x+SUC y)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
        ASM_MESON_TAC[NUMBER_RULE `d divides y /\ d divides x /\ y*(y+2)+2=x*z ==> d divides 2`];
        ASM_MESON_TAC[DIVIDES_LE;ARITH_RULE `2<d ==> ~(d<=2) /\ ~(2=0)`]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d EXP j,y+2)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
    REWRITE_TAC[coprime] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[coprime] o check (can (term_match [] `coprime(d,2)`) o concl)) THEN
    ASM_MESON_TAC[DIVIDES_TRANS;DIVIDES_ADD_REVR];ALL_TAC] THEN
  EQ_TAC THENL [SIMP_TAC[];DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC (NUMBER_RULE `!a. coprime(d,a) /\ d divides y*a ==> d divides y`) THEN
  EXISTS_TAC `y+2` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[DIVIDES_RMUL]);;

let period_exact = new_definition
 `period_exact d x q <=> 0<q /\ !n. period_returns d x n <=> q divides n`;;

let PERIOD_RETAINED_IFF = prove
 (`!a b x q. a divides b /\ period_exact a x q ==>
    (period_exact b x q <=> period_returns b x q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_exact] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`period_step b`;`period_reduce b x`] CYCLE_ORDER_EXISTS) THEN
  REWRITE_TAC[GSYM period_returns] THEN DISCH_THEN(X_CHOOSE_THEN `r:num` (LABEL_TAC "order")) THEN
  SUBGOAL_THEN `period_returns a x r` ASSUME_TAC THENL
   [SUBGOAL_THEN `period_returns b x r` MP_TAC THENL
     [USE_THEN "order" (fun th -> REWRITE_TAC[th;DIVIDES_REFL]);
      REWRITE_TAC[PERIOD_RETURN_GCD] THEN ASM_MESON_TAC[DIVIDES_TRANS]];
    USE_THEN "order" (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[DIVIDES_REFL;DIVIDES_TRANS]]);;

let ODD_POWER_PERIOD_RETAINED = prove
 (`!d q j. 2<d /\ coprime(d,2) /\ period_exact d (0,1) q ==>
    (period_exact (d EXP (SUC j)) (0,1) q <=>
     d EXP (SUC j) divides FST(ITER q period_advance (0,1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d divides d EXP (SUC j)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL;NOT_SUC];ALL_TAC] THEN
  SUBGOAL_THEN `period_returns d (0,1) q` ASSUME_TAC THENL
   [ASM_MESON_TAC[period_exact;DIVIDES_REFL];ALL_TAC] THEN
  ASM_MESON_TAC[PERIOD_RETAINED_IFF;ODD_POWER_RETURN_TEST]);;

let WALL_SUN_SUN_SQUARE_TEST = prove
 (`!p q. 2<p /\ prime p /\ period_exact p (0,1) q ==>
    (period_exact (p EXP 2) (0,1) q <=>
     p EXP 2 divides FST(ITER q period_advance (0,1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `2=SUC 1`] THEN
  MATCH_MP_TAC ODD_POWER_PERIOD_RETAINED THEN
  ASM_MESON_TAC[PRIME;ARITH_RULE `0<2 /\ 2=SUC 1`]);;

(* Exact periods of an orbit, their behavior under projection, and sampling. *)
let PERIOD_ORBIT_ADD = prove
 (`!f:A->A. !x m n. ITER (m+n) f x=ITER n f (ITER m f x)`,
  REWRITE_TAC[ITER_ADD; ADD_SYM]);;

let PERIOD_RETURN_SHIFT = prove
 (`!f:A->A. !x p n. ITER p f x=x ==> ITER (p+n) f x=ITER n f x`,
  SIMP_TAC[PERIOD_ORBIT_ADD]);;

let PERIOD_RETURN_MULTIPLE = prove
 (`!f:A->A. !x p k. ITER p f x=x ==> ITER (p*k) f x=x`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[GSYM ITER_MUL] THEN ASM_SIMP_TAC[ITER_FIXPOINT]);;

let PERIOD_REDUCE_INDEX = prove
 (`!f:A->A. !x p n. ITER p f x=x ==> ITER n f x=ITER (n MOD p) f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `p=0` THEN
  ASM_REWRITE_TAC[MOD_ZERO] THEN ASM_MESON_TAC[CYCLE_INDEX_REDUCTION;LT_NZ]);;

let PERIOD_RETURN_IFF_MULTIPLE = prove
 (`!f:A->A. !x p. 0<p /\ ITER p f x=x /\ (!k. 0<k /\ ITER k f x=x ==> p<=k)
     ==> !n. ITER n f x=x <=> p divides n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CYCLE_RETURN_CERTIFICATE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `r=0` THEN ASM_REWRITE_TAC[ITER] THEN
  ASM_MESON_TAC[LT_NZ; NOT_LT]);;

let PERIOD_RETURN_PROJECT = prove
 (`!a b x n. a divides b /\ period_returns b x n ==> period_returns a x n`,
  REWRITE_TAC[PERIOD_RETURN_GCD] THEN MESON_TAC[DIVIDES_TRANS]);;

let PERIOD_RETURN_LCM = prove
 (`!a b x n. period_returns (lcm(a,b)) x n <=> period_returns a x n /\ period_returns b x n`,
  REWRITE_TAC[PERIOD_RETURN_GCD; LCM_DIVIDES]);;

let PERIOD_EXACT_UNIQUE = prove
 (`!d x p q. period_exact d x p /\ period_exact d x q ==> p=q`,
  REWRITE_TAC[period_exact] THEN MESON_TAC[MULTIPLES_EQ]);;

let PERIOD_EXACT_MONO = prove
 (`!a b x p q. a divides b /\ period_exact a x p /\ period_exact b x q ==> p divides q`,
  REWRITE_TAC[period_exact] THEN MESON_TAC[PERIOD_RETURN_PROJECT; DIVIDES_REFL]);;

let PERIOD_EXACT_LCM = prove
 (`!a b x p q. period_exact a x p /\ period_exact b x q ==> period_exact (lcm(a,b)) x (lcm(p,q))`,
  REWRITE_TAC[period_exact; PERIOD_RETURN_LCM; LCM_DIVIDES; LT_NZ; LCM_ZERO] THEN MESON_TAC[]);;

let PERIOD_EXACT_CERTIFICATE = prove
 (`!d x p. period_exact d x p <=> 0<p /\ period_returns d x p /\
      (!k. 0<k /\ k<p ==> ~period_returns d x k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_exact] THEN EQ_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THENL
   [MESON_TAC[DIVIDES_LE; LT_NZ; NOT_LT];
    MP_TAC(ISPECL [`period_step d`;`period_reduce d x`;`p:num`] PERIOD_RETURN_IFF_MULTIPLE) THEN
    REWRITE_TAC[GSYM period_returns] THEN ASM_MESON_TAC[NOT_LT]]);;

let PERIOD_ORBIT_COMMUTES = prove
 (`!f g:A->A. (!y. f(g y)=g(f y)) ==> !x n. ITER n f (g x)=g(ITER n f x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER]);;

let PERIOD_SEED_SAME_RESIDUES = prove
 (`!d x y n. period_reduce d x=period_reduce d y ==> (period_returns d x n <=> period_returns d y n)`,
  SIMP_TAC[period_returns]);;

let PERIOD_EXACT_SAME_RESIDUES = prove
 (`!d x y p. period_reduce d x=period_reduce d y ==> (period_exact d x p <=> period_exact d y p)`,
  REWRITE_TAC[period_exact] THEN MESON_TAC[PERIOD_SEED_SAME_RESIDUES]);;

let period_reduce_advance_cancel = prove
 (`!d x y. period_reduce d (period_advance x)=period_reduce d (period_advance y) <=>
           period_reduce d x=period_reduce d y`,
  REWRITE_TAC[FORALL_PAIR_THM;period_reduce;period_advance;FST;SND;PAIR_EQ;GSYM CONG] THEN
  NUMBER_TAC);;

let PERIOD_RETURN_ADVANCE = prove
 (`!d x n. period_returns d (period_advance x) n <=> period_returns d x n`,
  REWRITE_TAC[period_returns;PERIOD_ITER_REDUCTION] THEN
  SIMP_TAC[PERIOD_ORBIT_COMMUTES;period_reduce_advance_cancel]);;

let PERIOD_EXACT_ADVANCE = prove
 (`!d x p. period_exact d (period_advance x) p <=> period_exact d x p`,
  REWRITE_TAC[period_exact; PERIOD_RETURN_ADVANCE]);;

let PERIOD_EXACT_ORBIT = prove
 (`!d x k p. period_exact d (ITER k period_advance x) p <=> period_exact d x p`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;PERIOD_EXACT_ADVANCE]);;

let PERIOD_PHASE_COLLISION = prove
 (`!d x p j n. period_exact d x p ==>
     (ITER (j+n) (period_step d) (period_reduce d x)=ITER j (period_step d) (period_reduce d x) <=> p divides n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:num`;`x:num#num`;`j:num`;`p:num`] PERIOD_EXACT_ORBIT) THEN
  ASM_REWRITE_TAC[period_exact] THEN
  REWRITE_TAC[period_returns; PERIOD_ITER_REDUCTION; ITER_ADD; ADD_SYM] THEN MESON_TAC[]);;

let PERIOD_PHASE_DISTINCT = prove
 (`!d x p i j. period_exact d x p /\ i<j /\ j<p ==>
    ~(ITER i (period_step d) (period_reduce d x)=ITER j (period_step d) (period_reduce d x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(i:num)+(j-i)=j` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p divides (j-i)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP (SPECL [`d:num`;`x:num#num`;`p:num`;`i:num`;`j-i:num`] PERIOD_PHASE_COLLISION)
      (ASSUME `period_exact d x p`)) THEN
    SUBST1_TAC (ASSUME `(i:num)+(j-i)=j`) THEN ASM_MESON_TAC[];
    MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `p divides (j-i)`)) THEN ASM_ARITH_TAC]);;

let period_cycle_member = new_definition
 `period_cycle_member d x m y <=> ?k. k<m /\ ITER k (period_step d) (period_reduce d x)=y`;;

let PERIOD_EXACT_CYCLE_MEMBER = prove
 (`!d x m y p. period_cycle_member d x m (period_reduce d y) ==>
    (period_exact d y p <=> period_exact d x p)`,
  REWRITE_TAC[period_cycle_member; PERIOD_ITER_REDUCTION] THEN
  MESON_TAC[PERIOD_EXACT_ORBIT;PERIOD_EXACT_SAME_RESIDUES]);;

let PERIOD_PHASE_UNIQUE = prove
 (`!d x p y. period_exact d x p /\ period_cycle_member d x p y ==>
    ?!k. k<p /\ ITER k (period_step d) (period_reduce d x)=y`,
  REWRITE_TAC[period_cycle_member; EXISTS_UNIQUE_THM] THEN
  MESON_TAC[PERIOD_PHASE_DISTINCT; LT_CASES; LT_TRANS]);;

let PERIOD_ORBIT_STRIDE = prove
 (`!f:A->A. !x s j. ITER j (ITER s f) x=ITER (s*j) f x`,
  REWRITE_TAC[ITER_MUL;MULT_SYM]);;

let period_cancel_stride = prove
 (`!p s j. 0<p ==> (p divides s*j <=> (p DIV gcd(p,s)) divides j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`;`s:num`] GCD_COPRIME_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
    (CONJUNCTS_THEN2 (LABEL_TAC "p") (CONJUNCTS_THEN2 (LABEL_TAC "s") ASSUME_TAC)))) THEN
  ABBREV_TAC `g=gcd(p,s)` THEN
  SUBGOAL_THEN `~(g=0)` ASSUME_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[GCD_ZERO] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "p" (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] THEN
                           GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [th]) THEN
  USE_THEN "s" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `(v*g)*j=(v*j)*(g:num)`] THEN
  ASM_SIMP_TAC[ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT; DIVIDES_RMUL2_EQ] THEN
  ASM_MESON_TAC[COPRIME_DIVPROD; NUMBER_RULE `u divides j ==> u divides v*j`]);;

let PERIOD_SAMPLED_RETURNS = prove
 (`!d x p s j. period_exact d x p ==> (period_returns d x (s*j) <=> (p DIV gcd(p,s)) divides j)`,
  REWRITE_TAC[period_exact] THEN MESON_TAC[period_cancel_stride]);;

let period_sampled = new_definition
 `period_sampled d x s q <=> 0<q /\ !j. period_returns d x (s*j) <=> q divides j`;;

let PERIOD_SAMPLED_FORMULA = prove
 (`!d x p s q. period_exact d x p ==> (period_sampled d x s q <=> q=p DIV gcd(p,s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `0<p DIV gcd(p,s)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`gcd(p,s)`;`p:num`] DIVIDES_DIV_MULT) THEN REWRITE_TAC[GCD] THEN
    UNDISCH_TAC `period_exact d x p` THEN REWRITE_TAC[period_exact] THEN
    ASM_CASES_TAC `p DIV gcd(p,s)=0` THEN ASM_REWRITE_TAC[LT_NZ;MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[period_sampled;PERIOD_SAMPLED_RETURNS; GSYM MULTIPLES_EQ] THEN ASM_ARITH_TAC);;

let PERIOD_SAMPLED_SPECTRUM = prove
 (`!d x p q. period_exact d x p ==> ((?s. 0<s /\ period_sampled d x s q) <=> q divides p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[PERIOD_SAMPLED_FORMULA] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`gcd(p,s)`;`p:num`] DIVIDES_DIV_MULT) THEN REWRITE_TAC[GCD] THEN
    ASM_MESON_TAC[NUMBER_RULE `a*b=p ==> a divides p`];
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `s:num` SUBST_ALL_TAC) THEN EXISTS_TAC `s:num` THEN
    SUBGOAL_THEN `0<(s:num)` ASSUME_TAC THENL
     [UNDISCH_TAC `period_exact d x (q*s)` THEN REWRITE_TAC[period_exact;LT_NZ;MULT_EQ_0] THEN MESON_TAC[];
      ASM_SIMP_TAC[NUMBER_RULE `gcd(q*s,s)=s`;ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT;GSYM LT_NZ]]]);;

(* The linear map also describes all seeds fixed by a Fibonacci return. *)
let period_seed_action = new_definition
 `period_seed_action x = period_linear (FST x) (SND x)`;;

let PERIOD_SEED_SUPERPOSITION = prove
 (`!x y n. ITER n period_advance (period_seed_action x y)=period_seed_action x (ITER n period_advance y)`,
  GEN_TAC THEN MATCH_MP_TAC PERIOD_ORBIT_COMMUTES THEN
  REWRITE_TAC[period_seed_action;period_linear;period_advance;FST;SND;PAIR_EQ] THEN
  CONV_TAC NUM_RING);;

let period_coords = prove
 (`!d x n. period_returns d x n <=>
    (FST(ITER n period_advance x) == FST x) (mod d) /\ (SND(ITER n period_advance x) == SND x) (mod d)`,
  REWRITE_TAC[period_returns;PERIOD_ITER_REDUCTION;period_reduce;PAIR_EQ;CONG]);;

let PERIOD_RETURN_SEED_ACTION = prove
 (`!d x y n. period_returns d y n ==> period_returns d (period_seed_action x y) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_coords;PERIOD_SEED_SUPERPOSITION;period_seed_action;
    period_linear;FST;SND] THEN NUMBER_TAC);;

let PERIOD_FIB_RETURN_UNIVERSAL = prove
 (`!d n. period_returns d (0,1) n <=> !x. period_returns d x n`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN GEN_TAC THEN
    MP_TAC(SPECL [`d:num`;`x:num#num`;`0,1`;`n:num`] PERIOD_RETURN_SEED_ACTION) THEN
    ASM_REWRITE_TAC[period_seed_action;period_linear;FST;SND;MULT_CLAUSES;ADD_CLAUSES;
                    GSYM period_advance;PERIOD_RETURN_ADVANCE];
    MESON_TAC[]]);;

let PERIOD_SEED_DIVIDES_PISANO = prove
 (`!d x p q. period_exact d (0,1) p /\ period_exact d x q ==> q divides p`,
  REWRITE_TAC[period_exact] THEN MESON_TAC[PERIOD_FIB_RETURN_UNIVERSAL;DIVIDES_REFL]);;

let PERIOD_UNIVERSAL_RETURN_TIMES = prove
 (`!d p n. period_exact d (0,1) p ==> ((!x. period_returns d x n) <=> p divides n)`,
  REWRITE_TAC[period_exact; GSYM PERIOD_FIB_RETURN_UNIVERSAL] THEN MESON_TAC[]);;

(* Exact powers of the transition map by binary composition. Each value
   is a theorem about all seeds; the conversion only evaluates its coefficients. *)
let period_binary_power =
  let identity = prove
   (`!x. ITER 0 period_advance x=period_linear 1 0 x`,
    REWRITE_TAC[ITER;period_linear;MULT_CLAUSES;ADD_CLAUSES;PAIR])
  and double = prove
   (`!k u v. (!x. ITER k period_advance x=period_linear u v x) ==>
       !x. ITER (k+k) period_advance x=period_linear (u*u+v*v) (v*(2*u+v)) x`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[PERIOD_ORBIT_ADD;period_linear;FST;SND;PAIR_EQ] THEN
    CONV_TAC NUM_RING)
  and succ = prove
   (`!k u v. (!x. ITER k period_advance x=period_linear u v x) ==>
       !x. ITER (SUC k) period_advance x=period_linear v (u+v) x`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ITER;period_advance;period_linear;FST;SND;PAIR_EQ] THEN
    CONV_TAC NUM_RING) in
  let rec power n =
    if n=0 then identity else
    let even = CONV_RULE NUM_REDUCE_CONV (MATCH_MP double (power (n/2))) in
    if n mod 2=0 then even else CONV_RULE NUM_REDUCE_CONV (MATCH_MP succ even) in
  power;;

let period_return_conv tm =
  let head,args = strip_comb tm in
  if head<>`period_returns` || length args<>3 then failwith "period_return_conv" else
  let n = dest_small_numeral(last args) in
  (REWRITE_CONV[period_returns;PERIOD_ITER_REDUCTION;period_binary_power n;
    period_linear;period_reduce;FST;SND;PAIR_EQ] THENC NUM_REDUCE_CONV) tm;;

let period_small_exact_tac =
  REWRITE_TAC[PERIOD_EXACT_CERTIFICATE;TAUT `a /\ b ==> ~c <=> b ==> a ==> ~c`] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV period_return_conv) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];;

let PERIOD_PISANO_TWO = prove
 (`period_exact 2 (0,1) 3`, period_small_exact_tac);;

let PERIOD_PISANO_THREE = prove
 (`period_exact 3 (0,1) 8`, period_small_exact_tac);;

let PERIOD_PISANO_FIVE = prove
 (`period_exact 5 (0,1) 20`, period_small_exact_tac);;

let PERIOD_LUCAS_DECIMAL = prove
 (`period_exact 10 (2,1) 12`, period_small_exact_tac);;

let period_prime_interval = prove
 (`!p r t. 0<p /\ prime t /\ p divides r /\ r divides p*t ==> r=p \/ r=p*t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_NZ] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nz")
    (CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a:num` (LABEL_TAC "ra") o REWRITE_RULE[divides])
      (X_CHOOSE_THEN `b:num` (LABEL_TAC "rb") o REWRITE_RULE[divides])))) THEN
  SUBGOAL_THEN `(t:num)=a*b` (LABEL_TAC "factor") THENL
   [USE_THEN "rb" (fun th -> MP_TAC(REWRITE_RULE[ASSUME `r=(p:num)*a`;GSYM MULT_ASSOC;EQ_MULT_LCANCEL;
      ASSUME `~((p:num)=0)`] th)) THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a divides t` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `b:num` THEN ACCEPT_TAC(ASSUME `(t:num)=a*b`); ALL_TAC] THEN
  USE_THEN "pr" (fun th -> MP_TAC(MATCH_MP (SPEC `a:num` (CONJUNCT2(REWRITE_RULE[prime] th)))
    (ASSUME `a divides t`))) THEN
  REWRITE_TAC[ASSUME `r=(p:num)*a`] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[MULT_CLAUSES]);;

let PERIOD_PRIME_GROWTH_CERTIFICATE = prove
 (`!a b x p t. a divides b /\ prime t /\ period_exact a x p /\
       period_returns b x (p*t) /\ ~period_returns b x p ==> period_exact b x (p*t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`period_step b`;`period_reduce b x`] CYCLE_ORDER_EXISTS) THEN
  REWRITE_TAC[GSYM period_returns] THEN DISCH_THEN(X_CHOOSE_THEN `r:num` (LABEL_TAC "order")) THEN
  SUBGOAL_THEN `p divides r` ASSUME_TAC THENL
   [UNDISCH_TAC `period_exact a x p` THEN REWRITE_TAC[period_exact] THEN
    ASM_MESON_TAC[PERIOD_RETURN_PROJECT;DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:num)=p \/ r=p*t` MP_TAC THENL
   [MATCH_MP_TAC period_prime_interval THEN ASM_MESON_TAC[period_exact];
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[DIVIDES_REFL];
      REWRITE_TAC[period_exact;LT_NZ;MULT_EQ_0] THEN ASM_MESON_TAC[period_exact;LT_NZ;PRIME_0]]]);;

let period_small_primes = prove
 (`prime 2 /\ prime 3 /\ prime 5`,
  REWRITE_TAC[PRIME_ALT;TAUT `a /\ b ==> ~c <=> b ==> a ==> ~c`] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let period_exact_args th =
  match strip_comb(concl th) with
    h,[a;x;p] when h=`period_exact` -> a,x,p
  | _ -> failwith "expected an exact-period theorem";;

let period_fib_lift_tac base t =
  MATCH_MP_TAC (
    let a,x,p = period_exact_args base in
    CONV_RULE NUM_REDUCE_CONV (SPECL [a;mk_comb(mk_comb(`( * ):num->num->num`,a),t);x;p;t] PERIOD_PRIME_GROWTH_CERTIFICATE)) THEN
  REWRITE_TAC[base; period_small_primes] THEN
  CONV_TAC(DEPTH_CONV (period_return_conv ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[];;

let period_lcm_rule a b =
  CONV_RULE (DEPTH_CONV LCM_CONV) (MATCH_MP PERIOD_EXACT_LCM (CONJ a b));;

let PERIOD_PISANO_FOUR = prove
 (`period_exact 4 (0,1) 6`, period_fib_lift_tac PERIOD_PISANO_TWO `2`);;

let PERIOD_PISANO_SIX = prove
 (`period_exact 6 (0,1) 24`, MATCH_ACCEPT_TAC(period_lcm_rule PERIOD_PISANO_TWO PERIOD_PISANO_THREE));;

let PERIOD_PISANO_TEN = prove
 (`period_exact 10 (0,1) 60`, MATCH_ACCEPT_TAC(period_lcm_rule PERIOD_PISANO_TWO PERIOD_PISANO_FIVE));;

let PERIOD_PISANO_TWELVE = prove
 (`period_exact 12 (0,1) 24`, MATCH_ACCEPT_TAC(period_lcm_rule PERIOD_PISANO_FOUR PERIOD_PISANO_SIX));;

let PERIOD_PISANO_EIGHT = prove
 (`period_exact 8 (0,1) 12`, period_fib_lift_tac PERIOD_PISANO_FOUR `2`);;

let PERIOD_PISANO_NINE = prove
 (`period_exact 9 (0,1) 24`, period_fib_lift_tac PERIOD_PISANO_THREE `3`);;

let PERIOD_PISANO_TWENTY_SEVEN = prove
 (`period_exact 27 (0,1) 72`, period_fib_lift_tac PERIOD_PISANO_NINE `3`);;

let PERIOD_PISANO_TWENTY_FIVE = prove
 (`period_exact 25 (0,1) 100`, period_fib_lift_tac PERIOD_PISANO_FIVE `5`);;

let PERIOD_PISANO_HUNDRED = prove
 (`period_exact 100 (0,1) 300`, MATCH_ACCEPT_TAC(period_lcm_rule PERIOD_PISANO_FOUR PERIOD_PISANO_TWENTY_FIVE));;

let PERIOD_PISANO_ONE_TWENTY_FIVE = prove
 (`period_exact 125 (0,1) 500`, period_fib_lift_tac PERIOD_PISANO_TWENTY_FIVE `5`);;

let PERIOD_PISANO_THOUSAND = prove
 (`period_exact 1000 (0,1) 1500`, MATCH_ACCEPT_TAC(period_lcm_rule PERIOD_PISANO_EIGHT PERIOD_PISANO_ONE_TWENTY_FIVE));;

let PERIOD_PISANO_TEN_THOUSAND = prove
 (`period_exact 10000 (0,1) 15000`,
  let lift base t =
    let a,x,p = period_exact_args base in
    let mul n = rhs(concl(NUM_MULT_CONV(list_mk_comb(`( * ):num->num->num`,[n;t])))) in
    prove(list_mk_comb(`period_exact`,[mul a;x;mul p]),period_fib_lift_tac base t) in
  MATCH_ACCEPT_TAC(period_lcm_rule (lift PERIOD_PISANO_EIGHT `2`) (lift PERIOD_PISANO_ONE_TWENTY_FIVE `5`)));;

(* Scaling a seed cancels the same gcd as scaling an observation time. *)
let period_scale_pair = new_definition
 `period_scale_pair s (x:num#num)=(s*FST x,s*SND x)`;;

let PERIOD_SCALE_ORBIT = prove
 (`!s x n. ITER n period_advance (period_scale_pair s x)=period_scale_pair s (ITER n period_advance x)`,
  GEN_TAC THEN MATCH_MP_TAC PERIOD_ORBIT_COMMUTES THEN
  REWRITE_TAC[period_scale_pair;period_advance;FST;SND;LEFT_ADD_DISTRIB]);;

let PERIOD_RETURN_SCALED_SEED = prove
 (`!d s x n. 0<d ==> (period_returns d (period_scale_pair s x) n <=> period_returns (d DIV gcd(d,s)) x n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[period_coords;PERIOD_SCALE_ORBIT;period_scale_pair;
    FST;SND;PERIOD_GAP_CONG;period_gap;GSYM LEFT_SUB_DISTRIB;GSYM LEFT_ADD_DISTRIB] THEN
  ASM_SIMP_TAC[period_cancel_stride]);;

let PERIOD_EXACT_SCALED_SEED = prove
 (`!d s x p. 0<d ==> (period_exact d (period_scale_pair s x) p <=> period_exact (d DIV gcd(d,s)) x p)`,
  SIMP_TAC[period_exact;PERIOD_RETURN_SCALED_SEED]);;

let PERIOD_EXACT_SCALED_FIBONACCI = prove
 (`!d s p. 0<d ==> (period_exact d (0,s) p <=> period_exact (d DIV gcd(d,s)) (0,1) p)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`s:num`;`0,1`;`p:num`] PERIOD_EXACT_SCALED_SEED) THEN
  ASM_REWRITE_TAC[period_scale_pair;FST;SND;MULT_CLAUSES]);;

let PERIOD_EXACT_PRIMITIVE_SEED = prove
 (`!d a b p. 0<d ==> (period_exact d (a,b) p <=>
      period_exact (d DIV gcd(d,gcd(a,b))) (a DIV gcd(a,b),b DIV gcd(a,b)) p)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`gcd(a,b)`;`a DIV gcd(a,b),b DIV gcd(a,b)`;`p:num`]
    PERIOD_EXACT_SCALED_SEED) THEN ASM_REWRITE_TAC[period_scale_pair;FST;SND] THEN
  SIMP_TAC[MESON[DIVIDES_DIV_MULT;MULT_SYM] `!g n. g divides n ==> g*(n DIV g)=n`;GCD]);;

let PERIOD_SCALED_FIBONACCI_SPECTRUM = prove
 (`!d p. 0<d ==> ((?s. period_exact d (0,s) p) <=>
                   (?m. m divides d /\ period_exact m (0,1) p))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_EXACT_SCALED_FIBONACCI] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN EXISTS_TAC `d DIV gcd(d,s)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`gcd(d,s)`;`d:num`] DIVIDES_DIV_MULT) THEN REWRITE_TAC[GCD] THEN
    MESON_TAC[NUMBER_RULE `a*b=d ==> a divides d`];
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) ASSUME_TAC)) THEN
    EXISTS_TAC `s:num` THEN SUBGOAL_THEN `~(s=0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[NUMBER_RULE `gcd(m*s,s)=s`;ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT]]]);;

let PERIOD_LUCAS_RETURN_REDUCED = prove
 (`!d n. 0<d /\ period_returns d (2,1) n ==> period_returns (d DIV gcd(d,5)) (0,1) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`2,1`;`2,1`;`n:num`] PERIOD_RETURN_SEED_ACTION) THEN
  ASM_REWRITE_TAC[period_seed_action;period_linear;FST;SND] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`d:num`;`0,5`;`n:num`] PERIOD_RETURN_ADVANCE) THEN
  MP_TAC(SPECL [`d:num`;`5`;`0,1`;`n:num`] PERIOD_RETURN_SCALED_SEED) THEN
  ASM_REWRITE_TAC[period_advance;period_scale_pair;FST;SND;MULT_CLAUSES;ADD_CLAUSES] THEN MESON_TAC[]);;

let PERIOD_LUCAS_RETURN_COPRIME_FIVE = prove
 (`!d n. 0<d /\ coprime(d,5) ==> (period_returns d (2,1) n <=> period_returns d (0,1) n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COPRIME_GCD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`n:num`] PERIOD_LUCAS_RETURN_REDUCED) THEN
  ASM_REWRITE_TAC[DIV_1] THEN MESON_TAC[PERIOD_FIB_RETURN_UNIVERSAL]);;

let PERIOD_LUCAS_EXACT_COPRIME_FIVE = prove
 (`!d p. 0<d /\ coprime(d,5) ==> (period_exact d (2,1) p <=> period_exact d (0,1) p)`,
  SIMP_TAC[period_exact;PERIOD_LUCAS_RETURN_COPRIME_FIVE]);;

let PERIOD_LUCAS_PERIOD_BOUNDS = prove
 (`!d p q t. 0<d /\ period_exact (d DIV gcd(d,5)) (0,1) p /\ period_exact d (2,1) q /\ period_exact d (0,1) t
    ==> p divides q /\ q divides t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`d:num`;`q:num`] PERIOD_LUCAS_RETURN_REDUCED) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[period_exact]) THEN ASM_MESON_TAC[DIVIDES_REFL];
    ASM_MESON_TAC[PERIOD_SEED_DIVIDES_PISANO]]);;

let PERIOD_LUCAS_FIVE = prove
 (`period_exact 5 (2,1) 4`, period_small_exact_tac);;

let period_seed_sum = new_definition
 `period_seed_sum (x:num#num) (y:num#num)=(FST x+FST y,SND x+SND y)`;;

let PERIOD_SEED_SUM_ORBIT = prove
 (`!x y n. ITER n period_advance (period_seed_sum x y)=period_seed_sum (ITER n period_advance x) (ITER n period_advance y)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;period_advance;period_seed_sum;FST;SND;PAIR_EQ] THEN ARITH_TAC);;

let PERIOD_RETURN_SEED_SUM_CANCEL = prove
 (`!d n x y. period_returns d y n ==> (period_returns d (period_seed_sum x y) n <=> period_returns d x n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_coords;PERIOD_SEED_SUM_ORBIT;period_seed_sum;FST;SND] THEN NUMBER_TAC);;

let PERIOD_SEED_CONTENT_ORBIT = prove
 (`!x n. gcd(FST(ITER n period_advance x),SND(ITER n period_advance x))=gcd(FST x,SND x)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;period_advance;FST;SND;NUMBER_RULE `gcd(b,a+b)=gcd(a,b)`]);;

(* A collision among the first d squared plus one observations cancels to
   a return, because advancing a residue pair preserves all return tests. *)
let period_short_collision = prove
 (`!f:num->A. !b t. FINITE t /\ CARD t=b /\ (!k. k<=b ==> f k IN t) ==>
     ?i j. i<j /\ j<=b /\ f i=f j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~P ==> F) ==> P`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN `CARD(IMAGE (f:num->A) {i | i<=b})=CARD {i:num | i<=b}` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LE;IN_ELIM_THM] THEN ASM_MESON_TAC[LT_CASES];
    MP_TAC(ISPECL [`IMAGE (f:num->A) {i | i<=b}`;`t:A->bool`] CARD_SUBSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET;FORALL_IN_IMAGE;IN_ELIM_THM];
      ASM_REWRITE_TAC[CARD_NUMSEG_LE] THEN ARITH_TAC]]);;

let period_return_orbit = prove
 (`!d x j n. period_returns d (ITER j period_advance x) n <=> period_returns d x n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;PERIOD_RETURN_ADVANCE]);;

let PERIOD_BOUNDED_PAIR_RETURN = prove
 (`!d x. 0<d ==> ?p. 0<p /\ p<=d*d /\ period_returns d x p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\k. ITER k (period_step d) (period_reduce d x)`;`d*d:num`;
    `{m:num | m<d} CROSS {m:num | m<d}`] period_short_collision) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS;CARD_CROSS;FINITE_NUMSEG_LT;CARD_NUMSEG_LT;IN_CROSS_FST_SND;IN_ELIM_THM;
             PERIOD_ITER_REDUCTION;period_reduce;FST;SND;MOD_LT_EQ_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) o BETA_RULE) THEN
  EXISTS_TAC `j-i:num` THEN REPEAT CONJ_TAC THENL [ASM_ARITH_TAC;ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`x:num#num`;`i:num`;`j-i:num`] period_return_orbit) THEN
  MATCH_MP_TAC(TAUT `a ==> (a <=> b) ==> b`) THEN
  REWRITE_TAC[period_returns; PERIOD_ITER_REDUCTION;ITER_ADD] THEN
  SUBGOAL_THEN `(j-i)+i=(j:num)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ITER i (period_step d) (period_reduce d x)=ITER j (period_step d) (period_reduce d x)` THEN
  REWRITE_TAC[PERIOD_ITER_REDUCTION] THEN MESON_TAC[]);;

let PERIOD_BOUNDED_EXACT = prove
 (`!d x. 0<d ==> ?p. 0<p /\ p<=d*d /\ (!n. period_returns d x n <=> p divides n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`d:num`;`x:num#num`] PERIOD_BOUNDED_PAIR_RETURN) (ASSUME `0<(d:num)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`period_step d`;`period_reduce d x`] CYCLE_ORDER_EXISTS) THEN
  REWRITE_TAC[GSYM period_returns] THEN DISCH_THEN(X_CHOOSE_THEN `p:num` (LABEL_TAC "order")) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p divides h` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `p divides h`)) THEN
  ASM_CASES_TAC `p=0` THENL [UNDISCH_TAC `p divides h` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let period_fib = define
 `period_fib 0=0 /\ period_fib 1=1 /\ period_fib (n+2)=period_fib n+period_fib (SUC n)`;;

let PERIOD_FIB_PAIR = prove
 (`!n. ITER n period_advance (0,1)=(period_fib n,period_fib (SUC n))`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;period_advance;FST;SND;
    ARITH_RULE `SUC(SUC n)=n+2`;ARITH_RULE `SUC 0=1`;period_fib]);;

let PERIOD_FIB_PERIOD = prove
 (`!d p n. period_returns d (0,1) p ==> period_fib n MOD d=period_fib (n MOD p) MOD d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_returns] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`period_step d`;`period_reduce d (0,1)`;`p:num`;`n:num`] PERIOD_REDUCE_INDEX) THEN
  ASM_REWRITE_TAC[PERIOD_ITER_REDUCTION;PERIOD_FIB_PAIR;period_reduce;PAIR_EQ;FST;SND] THEN MESON_TAC[]);;

let PERIOD_FIB_MOD_TWO = prove
 (`!n. period_fib n MOD 2=period_fib (n MOD 3) MOD 2`,
  MESON_TAC[PERIOD_PISANO_TWO;period_exact;DIVIDES_REFL;PERIOD_FIB_PERIOD]);;

let PERIOD_FIB_MOD_FIVE = prove
 (`!n. period_fib n MOD 5=period_fib (n MOD 20) MOD 5`,
  MESON_TAC[PERIOD_PISANO_FIVE;period_exact;DIVIDES_REFL;PERIOD_FIB_PERIOD]);;

let PERIOD_FIB_LAST_DIGIT = prove
 (`!n. period_fib n MOD 10=period_fib (n MOD 60) MOD 10`,
  MESON_TAC[PERIOD_PISANO_TEN;period_exact;DIVIDES_REFL;PERIOD_FIB_PERIOD]);;

let PERIOD_BOUNDED_INDEX_REDUCTION = prove
 (`!d. 0<d ==> ?p. 0<p /\ p<=d*d /\ !n. period_fib n MOD d=period_fib (n MOD p) MOD d`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`d:num`;`0,1`] PERIOD_BOUNDED_PAIR_RETURN) THEN
  ASM_MESON_TAC[PERIOD_FIB_PERIOD]);;

let PERIOD_POSITIVE_RETURN = prove
 (`!d. 0<d ==> ?p. 0<p /\ p<=d*d /\ d divides period_fib p`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`d:num`;`0,1`] PERIOD_BOUNDED_PAIR_RETURN) THEN
  ASM_REWRITE_TAC[period_coords;PERIOD_FIB_PAIR;FST;SND;NUMBER_RULE `(a == 0) (mod d) <=> d divides a`] THEN MESON_TAC[]);;

let PERIOD_BOUNDED_FIRST_HIT = prove
 (`!d. 0<d ==> ?r. 0<r /\ r<=d*d /\ d divides period_fib r /\
                      (!k. 0<k /\ d divides period_fib k ==> r<=k)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `d:num` PERIOD_POSITIVE_RETURN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `\k. 0<k /\ d divides period_fib k` num_WOP) THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[NOT_LT;LE_TRANS]);;

let period_fib_value_conv =
  let coord = prove
   (`!n. period_fib n=FST(ITER n period_advance (0,1))`,
    REWRITE_TAC[PERIOD_FIB_PAIR;FST]) in
  fun tm ->
    let h,n = dest_comb tm in
    if h<>`period_fib` then failwith "period_fib_value_conv" else
    CONV_RULE (RAND_CONV (REWRITE_CONV[period_binary_power(dest_small_numeral n);period_linear;FST;SND] THENC
                         NUM_REDUCE_CONV)) (SPEC n coord);;

let PERIOD_FIB_EVEN_IFF = prove
 (`!n. period_fib n MOD 2=0 <=> n MOD 3=0`,
  let table = prove
   (`!k. k<3 ==> (period_fib k MOD 2=0 <=> k=0)`,
    CONV_TAC(EXPAND_CASES_CONV THENC DEPTH_CONV period_fib_value_conv THENC NUM_REDUCE_CONV)) in
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [PERIOD_FIB_MOD_TWO] THEN
  MATCH_MP_TAC table THEN REWRITE_TAC[MOD_LT_EQ_LT] THEN ARITH_TAC);;

let PERIOD_FIB_FIVE_IFF = prove
 (`!n. period_fib n MOD 5=0 <=> n MOD 5=0`,
  let table = prove
   (`!k. k<20 ==> (period_fib k MOD 5=0 <=> k MOD 5=0)`,
    CONV_TAC(EXPAND_CASES_CONV THENC DEPTH_CONV period_fib_value_conv THENC NUM_REDUCE_CONV)) in
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [PERIOD_FIB_MOD_FIVE] THEN
  MP_TAC(SPEC `n MOD 20` table) THEN
  REWRITE_TAC[MOD_LT_EQ_LT;CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`;`5`;`4`] MOD_MOD)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let PERIOD_SEED_SEQUENCE_SHIFT_IFF = prove
 (`!d s x. ((!n. (FST(ITER (s+n) period_advance x) == FST(ITER n period_advance x)) (mod d)) <=>
              period_returns d x s)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
    REWRITE_TAC[period_coords;ADD_CLAUSES;GSYM ADD1;ITER_1;ITER;period_advance;FST;SND] THEN MESON_TAC[];
    REWRITE_TAC[period_returns] THEN DISCH_TAC THEN GEN_TAC THEN
    MP_TAC(ISPECL [`period_step d`;`period_reduce d x`;`s:num`;`n:num`] PERIOD_RETURN_SHIFT) THEN
    ASM_REWRITE_TAC[PERIOD_ITER_REDUCTION;period_reduce;PAIR_EQ;GSYM CONG;CONG_REFL] THEN MESON_TAC[]]);;

let PERIOD_FIB_SEQUENCE_SHIFT_IFF = prove
 (`!d s. ((!n. (period_fib(s+n) == period_fib n) (mod d)) <=> period_returns d (0,1) s)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`d:num`;`s:num`;`0,1`] PERIOD_SEED_SEQUENCE_SHIFT_IFF) THEN
  REWRITE_TAC[PERIOD_FIB_PAIR;FST]);;

let PERIOD_SEED_ONE_IFF = prove
 (`!d a b. period_exact d (a,b) 1 <=> d divides a /\ d divides b`,
  REPEAT GEN_TAC THEN SIMP_TAC[PERIOD_EXACT_CERTIFICATE; ARITH_RULE `~(0<k /\ k<1)`; ARITH_RULE `0<1`;
    period_coords;ITER_1;period_advance;FST;SND] THEN NUMBER_TAC);;

(* The coordinate return gcd for Fibonacci agrees with the seed-independent
   displacement gcd, including index zero. *)
let period_fib_gcd = new_definition
 `period_fib_gcd n=gcd(period_fib n,period_fib(SUC n)-1)`;;

let period_fib_gcd_factor = prove
 (`!n. period_return_factor (0,1) n=period_fib_gcd n`,
  GEN_TAC THEN MP_TAC(CONJUNCT1(REWRITE_RULE[LET_DEF;LET_END_DEF;PERIOD_FIB_PAIR;FST;SND]
    (SPEC `n:num` PERIOD_FIB_CASSINI))) THEN
  REWRITE_TAC[period_return_factor;period_fib_gcd;PERIOD_FIB_PAIR;FST;SND;
              period_gap;SUB_0;ARITH_RULE `0-n=0`;ADD_CLAUSES] THEN
  STRIP_TAC THEN SUBGOAL_THEN `1-period_fib(SUC n)=0` SUBST1_TAC THENL
   [ASM_ARITH_TAC;REWRITE_TAC[ADD_CLAUSES]]);;

let PERIOD_FIB_RETURN_GCD = prove
 (`!d n. period_returns d (0,1) n <=> d divides period_fib_gcd n`,
  REWRITE_TAC[PERIOD_RETURN_GCD;period_fib_gcd_factor]);;

let PERIOD_FIB_GCD_POSITIVE = prove
 (`!n. 0<n ==> 0<period_fib_gcd n`,
  GEN_TAC THEN MP_TAC(SPECL [`0,1`;`n:num`] PERIOD_FACTOR_POSITIVE) THEN
  REWRITE_TAC[period_fib_gcd_factor;PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

let PERIOD_FIB_GCD_INDEX_DIVIDES = prove
 (`!m n. m divides n ==> period_fib_gcd m divides period_fib_gcd n`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`0,1`;`m:num`;`n:num`] PERIOD_FACTOR_INDEX_DIVIDES) THEN
  REWRITE_TAC[period_fib_gcd_factor]);;

let PERIOD_FIB_GCD_STRONG = prove
 (`!m n. period_fib_gcd(gcd(m,n))=gcd(period_fib_gcd m,period_fib_gcd n)`,
  REWRITE_TAC[GSYM period_fib_gcd_factor; PERIOD_FACTOR_STRONG_DIVISIBILITY]);;

let PERIOD_FIB_INVERSE_SIEVE = prove
 (`!d p. 0<p ==> (period_exact d (0,1) p <=> d divides period_fib_gcd p /\
     (!k t. prime t /\ p=k*t ==> ~(d divides period_fib_gcd k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[period_exact;PERIOD_SEED_PRIME_PREIMAGE;period_fib_gcd_factor]);;

let PERIOD_FIB_MODULUS_INTERVAL = prove
 (`!a b p. period_exact a (0,1) p /\ a divides b /\ b divides period_fib_gcd p ==> period_exact b (0,1) p`,
  MESON_TAC[PERIOD_RETAINED_IFF;PERIOD_FIB_RETURN_GCD]);;

let PERIOD_FIB_MAXIMAL_MODULUS = prove
 (`!d p. period_exact d (0,1) p ==> d divides period_fib_gcd p /\ period_exact (period_fib_gcd p) (0,1) p`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[period_exact;PERIOD_FIB_RETURN_GCD;DIVIDES_REFL];
    MATCH_MP_TAC (SPECL [`d:num`;`period_fib_gcd p`;`p:num`] PERIOD_FIB_MODULUS_INTERVAL) THEN
    ASM_MESON_TAC[period_exact;PERIOD_FIB_RETURN_GCD;DIVIDES_REFL]]);;

let PERIOD_FIB_REALIZABLE_TEST = prove
 (`!p. 0<p ==> ((?d. 0<d /\ period_exact d (0,1) p) <=>
      (!k t. prime t /\ p=k*t ==> ~(period_fib_gcd k=period_fib_gcd p)))`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`0,1`;`p:num`] PERIOD_SEED_PREIMAGE_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR_EQ; ARITH_RULE `~(1=0)`;period_fib_gcd_factor;period_exact] THEN
  DISCH_THEN SUBST1_TAC THEN
  MESON_TAC[DIVIDES_REFL;DIVIDES_ANTISYM;PERIOD_FIB_GCD_INDEX_DIVIDES;NUMBER_RULE `p=k*t ==> k divides p`]);;

let PERIOD_EXACT_24_SEED_TEST = prove
 (`!d x. period_exact d x 24 <=> period_returns d x 24 /\ ~period_returns d x 12 /\ ~period_returns d x 8`,
  REWRITE_TAC[period_exact;period_returns;CYCLE_EXACT_24] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Express the transition at time n in terms of the orbit of (1,0).
   Its determinant alternates sign at each step. *)
let period_linear_state = prove
 (`!x n. ITER n period_advance x = period_seed_action x (ITER n period_advance (1,0))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[GSYM PERIOD_SEED_SUPERPOSITION] THEN
  REWRITE_TAC[period_seed_action;period_linear;FST;SND;MULT_CLAUSES;ADD_CLAUSES;PAIR]);;

let period_linear_det = prove
 (`!n. let u=FST(ITER n period_advance (1,0)) in
       let v=SND(ITER n period_advance (1,0)) in
       if EVEN n then u*(u+v)=v*v+1 else v*v=u*(u+v)+1`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER;period_advance;FST;SND;EVEN] THENL [ARITH_TAC;ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let period_odd_square = prove
 (`!a b u v:num. v*v=u*(u+v)+1 ==>
   period_seed_action (period_seed_action (a,b) (u,v)) (u,v) =
   period_seed_sum (a,b) (period_scale_pair (2*u+v) (period_seed_action (a,b) (u,v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_seed_action;period_linear;period_seed_sum;period_scale_pair;
    PAIR_EQ;FST;SND] THEN CONV_TAC NUM_RING);;

let period_even_square = prove
 (`!a b u v:num. u*(u+v)=v*v+1 ==>
   period_advance (period_seed_action (period_seed_action (a,b) (u,v)) (u,v)) =
   period_seed_sum (period_advance (a,b))
     (period_scale_pair v (period_seed_action (period_seed_action (2,1) (a,b)) (u,v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_seed_action;period_linear;period_seed_sum;period_scale_pair;
    period_advance;PAIR_EQ;FST;SND] THEN CONV_TAC NUM_RING);;

let period_shift_return = prove
 (`!d n x s z. ITER n period_advance x = period_seed_sum x (period_scale_pair s z) ==>
    (period_returns d x n <=> d divides s*gcd(FST z,SND z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[period_coords;period_seed_sum;period_scale_pair;
     FST;SND;GSYM GCD_LMUL;DIVIDES_GCD] THEN NUMBER_TAC);;

let period_half_state = prove
 (`!n. ?u v. (!x. ITER n period_advance x=period_seed_action x (u,v)) /\
       (if EVEN n then u*(u+v)=v*v+1 else v*v=u*(u+v)+1)`,
  GEN_TAC THEN MAP_EVERY EXISTS_TAC [`FST(ITER n period_advance (1,0))`;`SND(ITER n period_advance (1,0))`] THEN
  REWRITE_TAC[PAIR;GSYM period_linear_state; REWRITE_RULE[LET_DEF;LET_END_DEF] period_linear_det]);;

let period_odd_return = prove
 (`!d n a b. ~EVEN n ==> (period_returns d (a,b) (2*n) <=>
         d divides FST(ITER n period_advance (2,1))*gcd(a,b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `n:num` period_half_state) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
    (CONJUNCTS_THEN2 (LABEL_TAC "state") (LABEL_TAC "det")))) THEN
  MP_TAC(SPECL [`d:num`;`2*n:num`;`a:num,b:num`;`2*u+v:num`;`ITER n period_advance (a,b)`] period_shift_return) THEN
  REWRITE_TAC[PERIOD_SEED_CONTENT_ORBIT;FST;SND] THEN
  USE_THEN "state" (fun th -> REWRITE_TAC[ARITH_RULE `2*n=n+n`;PERIOD_ORBIT_ADD;th]) THEN
  ASM_SIMP_TAC[period_odd_square;period_seed_action;period_linear;FST;SND;MULT_CLAUSES;MULT_SYM;ARITH_RULE `u*2=u+u`]);;

let PERIOD_SEED_RETURN_FOUR_PLUS_TWO = prove
 (`!d k a b. period_returns d (a,b) (2*(2*k+1)) <=>
     d divides FST(ITER (2*k+1) period_advance (2,1))*gcd(a,b)`,
  SIMP_TAC[period_odd_return;EVEN_ADD;EVEN_MULT;ARITH_EVEN]);;

let period_lucas_weight = prove
 (`!a b. gcd(FST(period_seed_action (2,1) (a,b)),SND(period_seed_action (2,1) (a,b)))=period_seed_weight a b`,
  REWRITE_TAC[period_seed_action;period_linear;FST;SND;period_seed_weight] THEN NUMBER_TAC);;

let period_even_return = prove
 (`!d n a b. EVEN n ==> (period_returns d (a,b) (2*n) <=> d divides period_fib n*period_seed_weight a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `n:num` period_half_state) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
    (CONJUNCTS_THEN2 (LABEL_TAC "state") (LABEL_TAC "det")))) THEN
  SUBGOAL_THEN `period_fib n=v` SUBST1_TAC THENL
   [USE_THEN "state" (MP_TAC o SPEC `0,1`) THEN REWRITE_TAC[PERIOD_FIB_PAIR;period_seed_action;period_linear;PAIR_EQ;FST;SND;MULT_CLAUSES;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`2*n:num`;`period_advance (a,b)`;`v:num`;`ITER n period_advance (period_seed_action (2,1) (a,b))`] period_shift_return) THEN
  REWRITE_TAC[PERIOD_RETURN_ADVANCE;PERIOD_SEED_CONTENT_ORBIT;period_lucas_weight] THEN
  REWRITE_TAC[REWRITE_RULE[] (ISPECL [`period_advance`;`period_advance`] PERIOD_ORBIT_COMMUTES)] THEN
  USE_THEN "state" (fun th -> REWRITE_TAC[ARITH_RULE `2*n=n+n`;PERIOD_ORBIT_ADD;th]) THEN
  ASM_SIMP_TAC[period_even_square]);;

let PERIOD_SEED_RETURN_FOUR_MUL = prove
 (`!d k a b. period_returns d (a,b) (2*(2*k)) <=> d divides period_fib (2*k)*period_seed_weight a b`,
  SIMP_TAC[period_even_return;EVEN_MULT;ARITH_EVEN]);;

let period_reference = new_definition
 `period_reference a b = if (a == 2*b) (mod 5) then (2,1) else (0,1)`;;

let PERIOD_PRIMITIVE_EVEN_RETURNS = prove
 (`!d j a b. gcd(a,b)=1 ==> (period_returns d (a,b) (2*j) <=> period_returns d (period_reference a b) (2*j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `EVEN j` THENL
   [MP_TAC(SPEC `j:num` EVEN_EXISTS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    ASM_SIMP_TAC[period_reference;PERIOD_SEED_RETURN_FOUR_MUL;PERIOD_PRIMITIVE_WEIGHT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[PERIOD_SEED_RETURN_FOUR_MUL;period_seed_weight] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV GCD_CONV);
    REWRITE_TAC[period_reference] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[period_odd_return] THEN
    CONV_TAC(DEPTH_CONV GCD_CONV)] THEN REFL_TAC);;

let PERIOD_LUCAS_RETURN_OFF_FOUR = prove
 (`!d n. 0<d /\ ~(4 divides n) ==> (period_returns d (2,1) n <=> period_returns d (0,1) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `~(5 divides d)` ASSUME_TAC THENL
     [ASM_MESON_TAC[REWRITE_RULE[period_exact] PERIOD_LUCAS_FIVE;PERIOD_RETURN_PROJECT];ALL_TAC] THEN
    MP_TAC(SPECL [`d:num`;`n:num`] PERIOD_LUCAS_RETURN_COPRIME_FIVE) THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ;COPRIME_SYM;period_small_primes];
    MESON_TAC[PERIOD_FIB_RETURN_UNIVERSAL]]);;

let PERIOD_PRIMITIVE_REFERENCE_RETURN = prove
 (`!d a b n. 0<d /\ gcd(a,b)=1 /\ period_returns d (period_reference a b) n ==> period_returns d (a,b) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `EVEN n` THENL
   [MP_TAC(SPEC `n:num` EVEN_EXISTS) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PERIOD_PRIMITIVE_EVEN_RETURNS];
    SUBGOAL_THEN `~(4 divides n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_2;DIVIDES_TRANS;NUMBER_RULE `2 divides 4`];ALL_TAC] THEN
    UNDISCH_TAC `period_returns d (period_reference a b) n` THEN
    REWRITE_TAC[period_reference] THEN COND_CASES_TAC THEN ASM_MESON_TAC[PERIOD_FIB_RETURN_UNIVERSAL;PERIOD_LUCAS_RETURN_OFF_FOUR]]);;

let PERIOD_PRIMITIVE_PERIOD_BOUNDS = prove
 (`!d a b p q. 0<d /\ gcd(a,b)=1 /\ period_exact d (a,b) p /\ period_exact d (period_reference a b) q ==>
      p divides q /\ q divides (2*p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_exact] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[DIVIDES_REFL;PERIOD_PRIMITIVE_REFERENCE_RETURN];
    MP_TAC(SPECL [`d:num`;`p:num`;`a:num`;`b:num`] PERIOD_PRIMITIVE_EVEN_RETURNS) THEN
    ASM_REWRITE_TAC[DIVIDES_LMUL;DIVIDES_REFL] THEN ASM_MESON_TAC[DIVIDES_LMUL;DIVIDES_REFL]]);;

let period_exact_exists = prove
 (`!d x. 0<d ==> ?p. period_exact d x p`,
  REWRITE_TAC[period_exact] THEN MESON_TAC[PERIOD_BOUNDED_EXACT]);;

let PERIOD_PRIMITIVE_PERIOD_DICHOTOMY = prove
 (`!d a b p q. 0<d /\ gcd(a,b)=1 /\ period_exact d (a,b) p /\ period_exact d (period_reference a b) q ==>
     p=q \/ (q=2*p /\ p MOD 2=1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p=q \/ q=2*p` DISJ_CASES_TAC THENL
   [MP_TAC(SPECL [`p:num`;`q:num`;`2`] period_prime_interval) THEN
    MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`p:num`;`q:num`] PERIOD_PRIMITIVE_PERIOD_BOUNDS) THEN
    ASM_REWRITE_TAC[period_small_primes;MULT_SYM] THEN ASM_MESON_TAC[period_exact];
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISJ2_TAC THEN ASM_REWRITE_TAC[GSYM ODD_MOD;GSYM NOT_EVEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (LABEL_TAC "even") o REWRITE_RULE[EVEN_EXISTS]) THEN
  SUBGOAL_THEN `period_returns d (period_reference a b) p` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num`;`k:num`;`a:num`;`b:num`] PERIOD_PRIMITIVE_EVEN_RETURNS) THEN
    USE_THEN "even" (fun th -> REWRITE_TAC[GSYM th]) THEN ASM_MESON_TAC[period_exact;DIVIDES_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `q divides p /\ 0<p` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[period_exact];ALL_TAC] THEN
  MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `q divides p`)) THEN ASM_ARITH_TAC);;

let period_midpoint = new_definition
 `period_midpoint d x q = if q MOD 4=2 /\ period_returns d x (q DIV 2) then q DIV 2 else q`;;

let PERIOD_PRIMITIVE_MIDPOINT_PERIOD = prove
 (`!d a b q. 0<d /\ gcd(a,b)=1 /\ period_exact d (period_reference a b) q ==>
     period_exact d (a,b) (period_midpoint d (a,b) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`d:num`;`(a:num,b:num)`] period_exact_exists) (ASSUME `0<(d:num)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (LABEL_TAC "per")) THEN
  SUBGOAL_THEN `period_midpoint d (a,b) q=p` SUBST1_TAC THENL [ALL_TAC;ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`p:num`;`q:num`] PERIOD_PRIMITIVE_PERIOD_DICHOTOMY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[period_midpoint] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `p divides (p DIV 2)` ASSUME_TAC THENL [ASM_MESON_TAC[period_exact];ALL_TAC] THEN
    MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `p divides (p DIV 2)`)) THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[period_midpoint;ARITH_RULE `(2*p) DIV 2=p`] THEN
    SUBGOAL_THEN `(2*p) MOD 4=2` ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `4=2*2`] THEN ASM_REWRITE_TAC[MOD_MULT2;MULT_CLAUSES];ALL_TAC] THEN
    SUBGOAL_THEN `period_returns d (a,b) p` ASSUME_TAC THENL [ASM_MESON_TAC[period_exact;DIVIDES_REFL];ASM_REWRITE_TAC[]]]);;

let period_primitive_return = prove
 (`!d a b n. 0<d ==> (period_returns d (a,b) n <=>
      period_returns (d DIV gcd(d,gcd(a,b))) (a DIV gcd(a,b),b DIV gcd(a,b)) n)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`gcd(a,b)`;`a DIV gcd(a,b),b DIV gcd(a,b)`;`n:num`]
    PERIOD_RETURN_SCALED_SEED) THEN ASM_REWRITE_TAC[period_scale_pair;FST;SND] THEN
  SIMP_TAC[MESON[DIVIDES_DIV_MULT;MULT_SYM] `!g n. g divides n ==> g*(n DIV g)=n`;GCD]);;

let PERIOD_NORMALIZED_MIDPOINT_PERIOD = prove
 (`!d a b q. 0<d /\ ~(a=0 /\ b=0) /\
      period_exact (d DIV gcd(d,gcd(a,b))) (period_reference (a DIV gcd(a,b)) (b DIV gcd(a,b))) q ==>
      period_exact d (a,b) (period_midpoint d (a,b) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<d DIV gcd(d,gcd(a,b))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`gcd(d,gcd(a,b))`;`d:num`] DIVIDES_DIV_MULT) THEN
    REWRITE_TAC[GCD] THEN ASM_CASES_TAC `d DIV gcd(d,gcd(a,b))=0` THEN
    ASM_REWRITE_TAC[LT_NZ;MULT_CLAUSES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `gcd(a DIV gcd(a,b),b DIV gcd(a,b))=1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COPRIME_GCD] THEN MATCH_MP_TAC GCD_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`a:num`;`b:num`] THEN ASM_SIMP_TAC[GCD_ZERO;DIVIDES_DIV_MULT;GCD] THEN MESON_TAC[GCD;DIVIDES_DIV_MULT];ALL_TAC] THEN
  GEN_REWRITE_TAC I [MATCH_MP (SPECL [`d:num`;`a:num`;`b:num`;`period_midpoint d (a,b) q`]
    PERIOD_EXACT_PRIMITIVE_SEED) (ASSUME `0<(d:num)`)] THEN
  MP_TAC(SPECL [`d DIV gcd(d,gcd(a,b))`;`a DIV gcd(a,b)`;`b DIV gcd(a,b)`;`q:num`] PERIOD_PRIMITIVE_MIDPOINT_PERIOD) THEN
  ASM_REWRITE_TAC[period_midpoint;MATCH_MP (SPECL [`d:num`;`a:num`;`b:num`;`q DIV 2`]
    period_primitive_return) (ASSUME `0<(d:num)`)]);;

let period_prime_tests = prove
 (`!d x q. 0<q ==> (period_exact d x q <=> period_returns d x q /\
       (!k t. prime t /\ q=k*t ==> ~period_returns d x k))`,
  SIMP_TAC[period_exact;period_returns;PERIOD_EXACT_PRIME_CUTS]);;

let PERIOD_LUCAS_PERIOD_OFF_FOUR = prove
 (`!d q. 0<d /\ ~(4 divides q) ==> (period_exact d (2,1) q <=> period_exact d (0,1) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `0<(q:num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0;LT_NZ];ALL_TAC] THEN
  ASM_SIMP_TAC[period_prime_tests;PERIOD_LUCAS_RETURN_OFF_FOUR] THEN
  ASM_MESON_TAC[PERIOD_LUCAS_RETURN_OFF_FOUR;DIVIDES_TRANS;NUMBER_RULE `q=k*t ==> k divides q`]);;

let PERIOD_REFERENCE_PERIOD_OFF_FOUR = prove
 (`!d q a b. 0<d /\ ~(4 divides q) ==> (period_exact d (period_reference a b) q <=> period_exact d (0,1) q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[period_reference] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[PERIOD_LUCAS_PERIOD_OFF_FOUR]);;

let period_odd_residues = prove
 (`!r. r MOD 2=1 ==> ~(4 divides r) /\ ~(4 divides (2*r)) /\ ~(r MOD 4=2) /\ (2*r) MOD 4=2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(r MOD 4=0) /\ ~(r MOD 4=2)` STRIP_ASSUME_TAC THENL
   [MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPECL [`r:num`;`2`;`2`] MOD_MOD)) THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC `r MOD 2=(r MOD 4) MOD 2` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `(2*r) MOD 4=2` ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `4=2*2`] THEN ASM_REWRITE_TAC[MOD_MULT2;MULT_CLAUSES];
      ASM_REWRITE_TAC[DIVIDES_MOD;ARITH_EQ]]]);;

let PERIOD_PRIMITIVE_PERIOD_CANDIDATES = prove
 (`!d a b p f l. 0<d /\ gcd(a,b)=1 /\ period_exact d (a,b) p /\ period_exact d (0,1) f /\ period_exact d (2,1) l
    ==> p=f \/ p=l \/ (f=2*p /\ p MOD 2=1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`d:num`;`period_reference a b`] period_exact_exists) (ASSUME `0<(d:num)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (LABEL_TAC "ref")) THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`p:num`;`q:num`] PERIOD_PRIMITIVE_PERIOD_DICHOTOMY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THENL
   [USE_THEN "ref" MP_TAC THEN REWRITE_TAC[period_reference] THEN COND_CASES_TAC THEN ASM_MESON_TAC[PERIOD_EXACT_UNIQUE];
    SUBGOAL_THEN `~(4 divides q)` ASSUME_TAC THENL
     [ASM_MESON_TAC[period_odd_residues];
      ASM_MESON_TAC[PERIOD_REFERENCE_PERIOD_OFF_FOUR;PERIOD_EXACT_UNIQUE]]]);;

let PERIOD_PRIMITIVE_ODD_PERIOD_TEST = prove
 (`!d a b r. 0<d /\ gcd(a,b)=1 /\ r MOD 2=1 ==> (period_exact d (a,b) r <=>
      period_returns d (a,b) r /\ (period_exact d (0,1) r \/ period_exact d (0,1) (2*r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(4 divides r) /\ ~(4 divides (2*r))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[period_odd_residues];ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[period_exact;DIVIDES_REFL];ALL_TAC] THEN
    MP_TAC(MATCH_MP (SPECL [`d:num`;`period_reference a b`] period_exact_exists) (ASSUME `0<(d:num)`)) THEN
    DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
    MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`r:num`;`q:num`] PERIOD_PRIMITIVE_PERIOD_DICHOTOMY) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PERIOD_REFERENCE_PERIOD_OFF_FOUR];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`r:num`] PERIOD_PRIMITIVE_MIDPOINT_PERIOD) THEN
      ASM_SIMP_TAC[PERIOD_REFERENCE_PERIOD_OFF_FOUR;period_midpoint] THEN
      ASM_SIMP_TAC[period_odd_residues];
      MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`2*r:num`] PERIOD_PRIMITIVE_MIDPOINT_PERIOD) THEN
      ASM_SIMP_TAC[PERIOD_REFERENCE_PERIOD_OFF_FOUR;period_midpoint;ARITH_RULE `(2*r) DIV 2=r`] THEN
      ASM_SIMP_TAC[period_odd_residues]]]);;

let PERIOD_MOD_ELEVEN_SEED_PERIODS = prove
 (`period_exact 11 (1,4) 5 /\ period_exact 11 (1,8) 10 /\ period_exact 11 (0,1) 10`,
  REPEAT CONJ_TAC THEN period_small_exact_tac);;

let PERIOD_MIDPOINT_ELEVEN_FAMILY = prove
 (`!s. 0<s ==> period_exact (11*s) (s,4*s) 5 /\ period_exact (11*s) (s,8*s) 10`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`11*s:num`;`s:num`;`1,4`;`5`] PERIOD_EXACT_SCALED_SEED);
    MP_TAC(SPECL [`11*s:num`;`s:num`;`1,8`;`10`] PERIOD_EXACT_SCALED_SEED)] THEN
  ASM_SIMP_TAC[LT_NZ;MULT_EQ_0;ARITH_EQ;NUMBER_RULE `gcd(11*s,s)=s`;DIV_MULT;period_scale_pair;FST;SND;MULT_CLAUSES;MULT_SYM;
   PERIOD_MOD_ELEVEN_SEED_PERIODS] THEN ASM_MESON_TAC[LT_NZ]);;

(* Compare both return predicates at the same observation time. *)
let PERIOD_REFERENCE_RETURN_DIFFERENCE = prove
 (`!d a b p q n. 0<d /\ gcd(a,b)=1 /\ period_exact d (a,b) p /\ period_exact d (period_reference a b) q ==>
     (period_returns d (a,b) n /\ ~period_returns d (period_reference a b) n <=>
      ~(p=q) /\ ODD n /\ p divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[period_exact];
      REWRITE_TAC[GSYM NOT_EVEN;EVEN_EXISTS] THEN
      ASM_MESON_TAC[PERIOD_PRIMITIVE_EVEN_RETURNS];
      ASM_MESON_TAC[period_exact]];
    STRIP_TAC THEN SUBGOAL_THEN `q=2*p` ASSUME_TAC THENL
     [ASM_MESON_TAC[PERIOD_PRIMITIVE_PERIOD_DICHOTOMY];ALL_TAC] THEN
    SUBGOAL_THEN `~(q divides n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS;NUMBER_RULE `2 divides (2*p)`;DIVIDES_2;NOT_EVEN];
      ASM_MESON_TAC[period_exact]]]);;

let PERIOD_SAMPLED_REFERENCE_DIFFERENCE = prove
 (`!d a b p q s. 0<d /\ gcd(a,b)=1 /\ period_exact d (a,b) p /\ period_exact d (period_reference a b) q ==>
     ((?j. period_returns d (a,b) (s*j) /\ ~period_returns d (period_reference a b) (s*j)) <=>
      ~(p=q) /\ ODD s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_REFERENCE_RETURN_DIFFERENCE;ODD_MULT] THEN
  EQ_TAC THENL [MESON_TAC[];STRIP_TAC THEN EXISTS_TAC `p:num` THEN
    ASM_MESON_TAC[PERIOD_PRIMITIVE_PERIOD_DICHOTOMY;ODD_MOD;DIVIDES_LMUL;DIVIDES_REFL]]);;

let PERIOD_FIRST_DISTINGUISHING_OBSERVATION = prove
 (`!d a b p q s. 0<d /\ gcd(a,b)=1 /\ period_exact d (a,b) p /\ period_exact d (period_reference a b) q /\
     ~(p=q) /\ ODD s ==> let t=p DIV gcd(p,s) in
     0<t /\ period_returns d (a,b) (s*t) /\ ~period_returns d (period_reference a b) (s*t) /\
     (!j. 0<j /\ period_returns d (a,b) (s*j) ==> t<=j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `t=p DIV gcd(p,s)` THEN SUBGOAL_THEN `period_sampled d (a,b) s t` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_SAMPLED_FORMULA];ALL_TAC] THEN
  SUBGOAL_THEN `t divides p /\ ODD p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[period_sampled;period_exact;DIVIDES_LMUL;DIVIDES_REFL];
     ASM_MESON_TAC[PERIOD_PRIMITIVE_PERIOD_DICHOTOMY;ODD_MOD]];ALL_TAC] THEN
  SUBGOAL_THEN `ODD (s*t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ODD_MULT;NOT_EVEN;DIVIDES_2;DIVIDES_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `period_returns d (a,b) (s*t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[period_sampled;DIVIDES_REFL];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`p:num`;`q:num`;`s*t:num`] PERIOD_REFERENCE_RETURN_DIFFERENCE) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[period_sampled;period_exact;DIVIDES_LE;LT_NZ]);;

(* Half-index return factors for the Fibonacci and Lucas initial pairs. *)
let period_divisors_identify = prove
 (`!a b. (!d. d divides a <=> d divides b) ==> a=b`,
  MESON_TAC[DIVIDES_REFL;DIVIDES_ANTISYM]);;

let PERIOD_RETURN_GCD_FOUR_MUL = prove
 (`!k. period_fib_gcd (2*(2*k))=period_fib (2*k)`,
  GEN_TAC THEN MATCH_MP_TAC period_divisors_identify THEN
  REWRITE_TAC[GSYM PERIOD_FIB_RETURN_GCD;PERIOD_SEED_RETURN_FOUR_MUL;period_seed_weight] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV GCD_CONV) THEN REWRITE_TAC[MULT_CLAUSES]);;

let PERIOD_RETURN_GCD_FOUR_PLUS_TWO = prove
 (`!k. period_fib_gcd (2*(2*k+1))=FST(ITER (2*k+1) period_advance (2,1))`,
  GEN_TAC THEN MATCH_MP_TAC period_divisors_identify THEN
  REWRITE_TAC[GSYM PERIOD_FIB_RETURN_GCD;PERIOD_SEED_RETURN_FOUR_PLUS_TWO;GCD_0;MULT_CLAUSES]);;

let PERIOD_LUCAS_RETURN_AT_FOUR = prove
 (`!d k. period_returns d (2,1) (4*k) <=> d divides 5*period_fib (2*k)`,
  REWRITE_TAC[ARITH_RULE `4*k=2*(2*k)`;PERIOD_SEED_RETURN_FOUR_MUL;period_seed_weight] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV GCD_CONV) THEN REWRITE_TAC[MULT_SYM]);;

let period_lucas_factor = new_definition
 `period_lucas_factor n=if 4 divides n then 5*period_fib_gcd n else period_fib_gcd n`;;

let PERIOD_LUCAS_RETURN_FACTOR_TEST = prove
 (`!d n. 0<d ==> (period_returns d (2,1) n <=> d divides period_lucas_factor n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[period_lucas_factor] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
    REWRITE_TAC[PERIOD_LUCAS_RETURN_AT_FOUR;ARITH_RULE `4*k=2*(2*k)`;PERIOD_RETURN_GCD_FOUR_MUL];
    ASM_SIMP_TAC[PERIOD_LUCAS_RETURN_OFF_FOUR;PERIOD_FIB_RETURN_GCD]]);;

let PERIOD_LUCAS_FIVEFOLD_RETURN_IFF = prove
 (`!a n. 0<a ==> (period_returns (5*a) (2,1) n <=> 4 divides n /\ period_returns a (0,1) n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `4 divides n` THENL
   [ASM_SIMP_TAC[PERIOD_LUCAS_RETURN_FACTOR_TEST;ARITH_RULE `0<a ==> 0<5*a`;period_lucas_factor;
      PERIOD_FIB_RETURN_GCD;NUMBER_RULE `5*a divides 5*b <=> a divides b`] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REWRITE_RULE[period_exact] PERIOD_LUCAS_FIVE;PERIOD_RETURN_PROJECT;
      NUMBER_RULE `5 divides 5*a`]]);;

let PERIOD_LUCAS_FIVEFOLD_PERIOD_FORMULA = prove
 (`!a p. 0<a /\ period_exact a (0,1) p ==> period_exact (5*a) (2,1) (lcm(4,p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_exact] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PERIOD_LUCAS_FIVEFOLD_RETURN_IFF;LCM_DIVIDES] THEN
  REWRITE_TAC[ARITH_RULE `0<n <=> ~(n=0)`;LCM_ZERO] THEN ASM_ARITH_TAC);;

let PERIOD_LUCAS_INVERSE_PERIOD_SIEVE = prove
 (`!d p. 0<d /\ 0<p ==> (period_exact d (2,1) p <=> d divides period_lucas_factor p /\
     (!k t. prime t /\ p=k*t ==> ~(d divides period_lucas_factor k)))`,
  SIMP_TAC[period_prime_tests;PERIOD_LUCAS_RETURN_FACTOR_TEST]);;

let PERIOD_LUCAS_FIVEFOLD_PERIOD = prove
 (`!d p. 0<d /\ period_exact d (0,1) p /\ period_returns (d*5) (2,1) p ==> period_exact (d*5) (2,1) p`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ARITH_RULE `d*5=5*d`] THEN
  STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`p:num`] PERIOD_LUCAS_FIVEFOLD_PERIOD_FORMULA) THEN
  SUBGOAL_THEN `lcm(4,p)=p` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM DIVIDES_LCM_RIGHT] THEN ASM_MESON_TAC[PERIOD_LUCAS_FIVEFOLD_RETURN_IFF]);;

(* Multiplication of the modulus by five sends the Fibonacci period p
   to the least common multiple of 4 and p for the Lucas pair. *)
let period_gcd_four_blocks = prove
 (`!t r. gcd(4,t*4+r)=gcd(r,4)`,
  INDUCT_TAC THENL [REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;GCD_SYM];
    ASM_REWRITE_TAC[ARITH_RULE `SUC t*4+r=4+(t*4+r)`;GCD_ADD]]);;

let period_lcm_four_residue = prove
 (`!p. lcm(4,p) = if p MOD 4=0 then p else if p MOD 4=2 then 2*p else 4*p`,
  GEN_TAC THEN MP_TAC(SPECL [`4`;`p:num`] MULT_GCD_LCM) THEN
  SUBGOAL_THEN `gcd(4,p)=gcd(p MOD 4,4)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`p:num`;`4`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) ASSUME_TAC) THEN REWRITE_TAC[period_gcd_four_blocks];
    MP_TAC(SPECL [`p:num`;`4`] MOD_LT_EQ) THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    SUBGOAL_THEN `p MOD 4=0 \/ p MOD 4=1 \/ p MOD 4=2 \/ p MOD 4=3` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV GCD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let PERIOD_LUCAS_FIVEFOLD_PERIOD_BY_RESIDUE = prove
 (`!a p n. 0<a /\ period_exact a (0,1) p ==> (period_exact (5*a) (2,1) n <=>
    n=if p MOD 4=0 then p else if p MOD 4=2 then 2*p else 4*p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM period_lcm_four_residue] THEN
  ASM_MESON_TAC[PERIOD_LUCAS_FIVEFOLD_PERIOD_FORMULA;PERIOD_EXACT_UNIQUE]);;

let period_fib_labels = prove
 (`!a p. period_exact a (0,1) p ==> !n. (period_exact a (0,1) n <=> n=p)`,
  MESON_TAC[PERIOD_EXACT_UNIQUE]);;

let period_quarter_residues = prove
 (`!k. (8*k) MOD 4=0 /\ (4*k) MOD 4=0 /\ ((2*k) MOD 4=0 \/ (2*k) MOD 4=2) /\
    (2*(2*k+1)) MOD 4=2 /\ ~((2*k+1) MOD 4=0) /\ ~((2*k+1) MOD 4=2)`,
  GEN_TAC THEN SUBGOAL_THEN `(?s. k=2*s) \/ (?s. k=2*s+1)`
    (DISJ_CASES_THEN (X_CHOOSE_THEN `s:num` SUBST1_TAC)) THENL
   [MESON_TAC[EVEN_EXISTS_LEMMA;ARITH_RULE `SUC(2*s)=2*s+1`];
    ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8*(2*s)=4*(4*s)`;
    ARITH_RULE `2*(2*s)=4*s`;ARITH_RULE `2*(2*s+1)=4*s+2`;ARITH_RULE `8*(2*s+1)=4*(4*s+2)`;
    ARITH_RULE `2*(4*s+1)=4*(2*s)+2`;ARITH_RULE `2*(4*s+3)=4*(2*s+1)+2`;
    ARITH_RULE `(4*s+2)+1=4*s+3`;MOD_MULT_ADD;MOD_MULT] THEN CONV_TAC NUM_REDUCE_CONV);;

let PERIOD_LUCAS_EIGHTFOLD_PREIMAGE = prove
 (`!a k. 0<a ==> (period_exact (5*a) (2,1) (8*k) <=> period_exact a (0,1) (8*k))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`a:num`;`0,1`] period_exact_exists) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `p:num`) THEN
  MP_TAC(SPECL [`a:num`;`p:num`;`8*k`] PERIOD_LUCAS_FIVEFOLD_PERIOD_BY_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MATCH_MP (SPECL [`a:num`;`p:num`] period_fib_labels) (ASSUME `period_exact a (0,1) p`)] THEN
  MP_TAC(SPEC `k:num` period_quarter_residues) THEN STRIP_TAC THEN
  ASM_CASES_TAC `p=8*k` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p=4*k` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p=2*k` THEN ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let PERIOD_LUCAS_ODD_QUARTER_PREIMAGE = prove
 (`!a k. 0<a ==> (period_exact (5*a) (2,1) (4*(2*k+1)) <=>
    period_exact a (0,1) (2*k+1) \/ period_exact a (0,1) (2*(2*k+1)) \/ period_exact a (0,1) (4*(2*k+1)))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`a:num`;`0,1`] period_exact_exists) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `p:num`) THEN
  MP_TAC(SPECL [`a:num`;`p:num`;`4*(2*k+1)`] PERIOD_LUCAS_FIVEFOLD_PERIOD_BY_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MATCH_MP (SPECL [`a:num`;`p:num`] period_fib_labels) (ASSUME `period_exact a (0,1) p`)] THEN
  MP_TAC(SPEC `k:num` period_quarter_residues) THEN STRIP_TAC THEN
  MP_TAC(SPEC `2*k+1` period_quarter_residues) THEN STRIP_TAC THEN
  ASM_CASES_TAC `p=2*k+1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p=2*(2*k+1)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p=4*(2*k+1)` THEN ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let PERIOD_LUCAS_EIGHTFOLD_MODULUS_TEST = prove
 (`!d k. 0<d ==> (period_exact d (2,1) (8*k) <=> period_exact (d DIV gcd(d,5)) (0,1) (8*k))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `5 divides d` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
    REWRITE_TAC[NUMBER_RULE `gcd(5*a,5)=5`;ARITH_RULE `(5*a) DIV 5=a`] THEN
    MATCH_MP_TAC PERIOD_LUCAS_EIGHTFOLD_PREIMAGE THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `coprime(d,5)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ;COPRIME_SYM;period_small_primes];
      ASM_SIMP_TAC[REWRITE_RULE[COPRIME_GCD] (ASSUME `coprime(d,5)`);DIV_1;PERIOD_LUCAS_EXACT_COPRIME_FIVE]]]);;

(* Coordinates of the transition matrix from its action on the Fibonacci seed. *)
let period_fib_coefficients = prove
 (`!n. ?u v. (!x. ITER n period_advance x=period_seed_action x (u,v)) /\
     period_fib n=v /\ period_fib (SUC n)=u+v /\
     (if EVEN n then u*(u+v)=v*v+1 else v*v=u*(u+v)+1)`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` period_half_state) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (CONJUNCTS_THEN2 (LABEL_TAC "state") ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`v:num`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "state" (MP_TAC o SPEC `0,1`) THEN
  REWRITE_TAC[PERIOD_FIB_PAIR;period_seed_action;period_linear;FST;SND;PAIR_EQ;MULT_CLAUSES;ADD_CLAUSES]);;

let PERIOD_LUCAS_HALF_TRACE = prove
 (`!n. FST(ITER n period_advance (2,1))=2*period_fib(SUC n)-period_fib n`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` period_fib_coefficients) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[period_seed_action;period_linear;FST;SND] THEN ARITH_TAC);;

let PERIOD_DOUBLING_COORDINATES = prove
 (`!n. period_fib(2*n)=period_fib n*FST(ITER n period_advance (2,1)) /\
      period_fib(SUC(2*n))=period_fib(SUC n) EXP 2+period_fib n EXP 2`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` period_fib_coefficients) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (CONJUNCTS_THEN2 (LABEL_TAC "state") STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC `2*n` PERIOD_FIB_PAIR) THEN
  USE_THEN "state" (fun th -> ASM_REWRITE_TAC[ARITH_RULE `2*n=n+n`;PERIOD_ORBIT_ADD;th;period_seed_action;
     period_linear;PAIR_EQ;FST;SND;MULT_CLAUSES;ADD_CLAUSES]) THEN CONV_TAC NUM_RING);;

let PERIOD_LUCAS_FOUR_STEP_COORDINATES = prove
 (`!k. ITER (4*k) period_advance (2,1)=
       (2+5*period_fib(2*k)*period_fib(2*k),1+5*period_fib(2*k)*period_fib(SUC(2*k)))`,
  GEN_TAC THEN MP_TAC(SPEC `2*k` period_fib_coefficients) THEN REWRITE_TAC[EVEN_MULT;ARITH_EVEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (CONJUNCTS_THEN2 (LABEL_TAC "state") STRIP_ASSUME_TAC))) THEN
  USE_THEN "state" (fun th -> ASM_REWRITE_TAC[ARITH_RULE `4*k=2*k+2*k`;PERIOD_ORBIT_ADD;th;
    period_seed_action;period_linear;PAIR_EQ;FST;SND]) THEN
  UNDISCH_TAC `u*(u+v)=v*v+1` THEN CONV_TAC NUM_RING);;

let PERIOD_CASSINI_UNIT = prove
 (`!n. period_fib(SUC n) EXP 2=period_fib n*period_fib(n+2)+1 \/
    period_fib n*period_fib(n+2)=period_fib(SUC n) EXP 2+1`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` PERIOD_FIB_CASSINI) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;PERIOD_FIB_PAIR;FST;SND;period_fib;EXP_2] THEN MESON_TAC[]);;

let PERIOD_NO_SEED_PERIOD_TWO = prove
 (`!d a b. ~period_exact d (a,b) 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `period_returns d (a,b) 2` ASSUME_TAC THENL
   [ASM_MESON_TAC[period_exact;DIVIDES_REFL];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`0`;`a:num`;`b:num`] PERIOD_SEED_RETURN_FOUR_PLUS_TWO) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ITER_1;period_advance;FST;MULT_CLAUSES;DIVIDES_GCD;GSYM PERIOD_SEED_ONE_IFF] THEN
  ASM_MESON_TAC[PERIOD_EXACT_UNIQUE;ARITH_RULE `~(1=2)`]);;

let PERIOD_CASSINI_EVEN_ODD = prove
 (`!k. period_fib(SUC(2*k)) EXP 2=period_fib(2*k)*period_fib(2*k+2)+1 /\
    period_fib(SUC(2*k))*period_fib(2*k+3)=period_fib(2*k+2) EXP 2+1`,
  GEN_TAC THEN MP_TAC(SPEC `2*k` period_fib_coefficients) THEN REWRITE_TAC[EVEN_MULT;ARITH_EVEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `period_fib(2*k+3)=period_fib(SUC(2*k))+period_fib(2*k+2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `SUC(2*k)` (GEN_ALL(CONJUNCT2(CONJUNCT2 period_fib)))) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2*k)+2=2*k+3`;ARITH_RULE `SUC(SUC(2*k))=2*k+2`];ALL_TAC] THEN
  ASM_REWRITE_TAC[period_fib] THEN UNDISCH_TAC `u*(u+v)=v*v+1` THEN CONV_TAC NUM_RING);;

(* Two orbits with the same even return times agree on all exact multiples of four. *)
let period_transfer_fourfold = prove
 (`!d x y k. 0<d /\ (!j. period_returns d x (2*j) <=> period_returns d y (2*j)) /\
    period_exact d x (4*k) ==> period_exact d y (4*k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`y:num#num`] period_exact_exists) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
  SUBGOAL_THEN `q divides 4*k /\ 4*k divides 2*q` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[period_exact]) THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) then MP_TAC(SPEC `2*k` th) else failwith "even returns") THEN
    ASM_MESON_TAC[ARITH_RULE `2*(2*k)=4*k`;DIVIDES_REFL;DIVIDES_LMUL];ALL_TAC] THEN
  SUBGOAL_THEN `2 divides q` MP_TAC THENL
   [UNDISCH_TAC `4*k divides 2*q` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN EXISTS_TAC `k*s:num` THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  SUBGOAL_THEN `4*k divides q` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[period_exact]) THEN ASM_MESON_TAC[DIVIDES_REFL];
    ASM_MESON_TAC[DIVIDES_ANTISYM]]);;

let PERIOD_FOURFOLD_PERIOD_FROM_EVEN_RETURNS = prove
 (`!d x y k. 0<d /\ (!j. period_returns d x (2*j) <=> period_returns d y (2*j)) ==>
    (period_exact d x (4*k) <=> period_exact d y (4*k))`,
  MESON_TAC[period_transfer_fourfold]);;

let PERIOD_PRIMITIVE_FOURFOLD_PERIOD = prove
 (`!d a b k. 0<d /\ gcd(a,b)=1 ==>
    (period_exact d (a,b) (4*k) <=> period_exact d (period_reference a b) (4*k))`,
  MESON_TAC[PERIOD_FOURFOLD_PERIOD_FROM_EVEN_RETURNS;PERIOD_PRIMITIVE_EVEN_RETURNS]);;

(* At an odd return, Cassini forces the modulus to divide two. *)
let period_odd_fib_modulus = prove
 (`!d k. period_returns d (0,1) (2*k+1) ==> d divides 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_coords;PERIOD_FIB_PAIR;FST;SND] THEN
  MP_TAC(CONJUNCT2(SPEC `k:num` PERIOD_CASSINI_EVEN_ODD)) THEN
  REWRITE_TAC[ARITH_RULE `2*k+1=SUC(2*k)`;ARITH_RULE `2*k+2=SUC(SUC(2*k))`;EXP_2] THEN
  MATCH_ACCEPT_TAC(NUMBER_RULE `a*c=b*b+1 ==> (a == 0) (mod d) /\ (b == 1) (mod d) ==> d divides 2`));;

let PERIOD_ODD_RETURN_GCD = prove
 (`!k. period_fib_gcd(2*k+1)=if 3 divides (2*k+1) then 2 else 1`,
  GEN_TAC THEN MP_TAC(SPECL [`period_fib_gcd(2*k+1)`;`k:num`] period_odd_fib_modulus) THEN
  REWRITE_TAC[PERIOD_FIB_RETURN_GCD;DIVIDES_REFL] THEN
  MP_TAC(SPEC `2*k+1` (CONJUNCT2(REWRITE_RULE[period_exact] PERIOD_PISANO_TWO))) THEN
  REWRITE_TAC[PERIOD_FIB_RETURN_GCD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[DIVIDES_ANTISYM;REWRITE_RULE[prime] PRIME_2]);;

let period_half_factor = new_definition
 `period_half_factor n=if ODD n then (if 3 divides n then 2 else 1)
   else if EVEN(n DIV 2) then period_fib(n DIV 2) else FST(ITER (n DIV 2) period_advance (2,1))`;;

let PERIOD_RETURN_GCD_CLOSED_FORM = prove
 (`!n. period_fib_gcd n=period_half_factor n`,
  GEN_TAC THEN REWRITE_TAC[period_half_factor] THEN ASM_CASES_TAC `ODD n` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[ODD_EXISTS]) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2*k)=2*k+1`;PERIOD_ODD_RETURN_GCD];
    MP_TAC(SPEC `n:num` EVEN_EXISTS) THEN ASM_REWRITE_TAC[GSYM NOT_ODD] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN REWRITE_TAC[ARITH_RULE `(2*j) DIV 2=j`] THEN
    ASM_CASES_TAC `EVEN j` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[EVEN_EXISTS]) THEN REWRITE_TAC[PERIOD_RETURN_GCD_FOUR_MUL;ODD_MULT;ARITH_ODD];
      MP_TAC(SPEC `j:num` ODD_EXISTS) THEN ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN REWRITE_TAC[ARITH_RULE `SUC(2*k)=2*k+1`;PERIOD_RETURN_GCD_FOUR_PLUS_TWO]]]);;

let PERIOD_HALF_INDEX_RETURN_TEST = prove
 (`!d n. period_returns d (0,1) n <=> d divides period_half_factor n`,
  REWRITE_TAC[PERIOD_FIB_RETURN_GCD;PERIOD_RETURN_GCD_CLOSED_FORM]);;

let PERIOD_ODD_PERIOD_PAIRS = prove
 (`!d k. 0<d ==> (period_exact d (0,1) (2*k+1) <=> d=1 /\ k=0 \/ d=2 /\ k=1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `period_exact 1 (0,1) 1` ASSUME_TAC THENL
   [REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_1];ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `d divides 2` MP_TAC THENL
     [ASM_MESON_TAC[period_odd_fib_modulus;period_exact;DIVIDES_REFL];ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP (CONJUNCT2(REWRITE_RULE[prime] PRIME_2) |> SPEC `d:num`) th)) THEN
    ASM_MESON_TAC[PERIOD_EXACT_UNIQUE;PERIOD_PISANO_TWO;ARITH_RULE `2*k+1=1 ==> k=0`;ARITH_RULE `2*k+1=3 ==> k=1`];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[PERIOD_PISANO_TWO]]);;

(* For a return at twice n, every proper period is at most n. *)
let period_proper_half = prove
 (`!r n. 0<n /\ 0<r /\ r divides (2*n) ==> r=2*n \/ r<=n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `q:num`))) THEN
  ASM_CASES_TAC `q=0` THENL [ASM_MESON_TAC[MULT_CLAUSES;ARITH_RULE `0<n ==> ~(2*n=0)`];ALL_TAC] THEN
  ASM_CASES_TAC `q=1` THENL [ASM_MESON_TAC[MULT_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`;`2`;`q:num`] LE_MULT_LCANCEL) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PERIOD_FIRST_HALF_PERIOD_TEST = prove
 (`!d n x. 0<d /\ 0<n /\ period_returns d x (2*n) /\
     (!r. 0<r /\ r<=n ==> ~period_returns d x r) ==> period_exact d x (2*n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`x:num#num`] period_exact_exists) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN
  SUBGOAL_THEN `r=2*n` (fun th -> ASM_MESON_TAC[th]) THEN
  MP_TAC(SPECL [`r:num`;`n:num`] period_proper_half) THEN ASM_MESON_TAC[period_exact;DIVIDES_REFL]);;

let period_fib_growth = prove
 (`(!n. 0<period_fib(SUC n)) /\ (!m n. m<=n ==> period_fib m<=period_fib n) /\
   (!n. 2<=n ==> period_fib n<period_fib(SUC n))`,
  SUBGOAL_THEN `!n. period_fib n<=period_fib(SUC n) /\ 0<period_fib(SUC n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `SUC 0=1`;ARITH_RULE `SUC(SUC n)=n+2`;period_fib] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[];
    MATCH_MP_TAC LE_INDUCT THEN ASM_MESON_TAC[LE_REFL;LE_TRANS];
    INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(2<=0)`;ARITH_RULE `SUC(SUC n)=n+2`;period_fib] THEN
    ASM_CASES_TAC `n=0` THEN ASM_REWRITE_TAC[ARITH;LT_ADD_RCANCEL;LT_ADD_LCANCEL] THEN
    ASM_MESON_TAC[num_CASES;ARITH_RULE `0<x ==> y<x+y`]]);;

let period_return_fib_bound = prove
 (`!d r. 0<r /\ period_returns d (0,1) r ==> d<=period_fib r`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`period_fib r`] DIVIDES_LE) THEN
  SUBGOAL_THEN `d divides period_fib r` ASSUME_TAC THENL
   [UNDISCH_TAC `period_returns d (0,1) r` THEN SIMP_TAC[PERIOD_FIB_RETURN_GCD;period_fib_gcd;DIVIDES_GCD];ALL_TAC] THEN
  ASM_MESON_TAC[period_fib_growth;num_CASES;LT_REFL;LT_NZ]);;

let PERIOD_LUCAS_HALF_EXACT_PERIOD = prove
 (`!k. 1<=k ==> period_exact (FST(ITER (2*k+1) period_advance (2,1))) (0,1) (2*(2*k+1))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `period_fib(2*k+1)<FST(ITER (2*k+1) period_advance (2,1))` ASSUME_TAC THENL
   [REWRITE_TAC[PERIOD_LUCAS_HALF_TRACE] THEN MP_TAC(SPEC `2*k+1` (CONJUNCT2(CONJUNCT2 period_fib_growth))) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC PERIOD_FIRST_HALF_PERIOD_TEST THEN ASM_REWRITE_TAC[PERIOD_FIB_RETURN_GCD;PERIOD_RETURN_GCD_FOUR_PLUS_TWO;DIVIDES_REFL] THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC;ARITH_TAC;
    REPEAT STRIP_TAC THEN MP_TAC(SPECL [`FST(ITER (2*k+1) period_advance (2,1))`;`r:num`] period_return_fib_bound) THEN
    ASM_MESON_TAC[period_fib_growth;PERIOD_FIB_RETURN_GCD;LET_TRANS;LT_REFL]]);;

let period_fib_boundary_miss = prove
 (`!m. ~period_returns (period_fib(m+4)) (0,1) (m+4)`,
  GEN_TAC THEN
  SUBGOAL_THEN `2<=period_fib(m+3) /\ period_fib(m+3)<period_fib(m+4)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`3`;`m+3`] (CONJUNCT1(CONJUNCT2 period_fib_growth))) THEN
    MP_TAC(SPEC `m+3` (CONJUNCT2(CONJUNCT2 period_fib_growth))) THEN
    CONV_TAC(DEPTH_CONV period_fib_value_conv) THEN REWRITE_TAC[ARITH_RULE `SUC(m+3)=m+4`] THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `period_fib(SUC(m+4))-1=period_fib(m+4)+(period_fib(m+3)-1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `m+3` (GEN_ALL(CONJUNCT2(CONJUNCT2 period_fib)))) THEN
    REWRITE_TAC[ARITH_RULE `(m+3)+2=SUC(m+4)`;ARITH_RULE `SUC(m+3)=m+4`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[PERIOD_FIB_RETURN_GCD;period_fib_gcd;DIVIDES_GCD;DIVIDES_REFL;
    NUMBER_RULE `a divides a+b <=> a divides b`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let PERIOD_FIBONACCI_HALF_EXACT_PERIOD = prove
 (`!k. 2<=k ==> period_exact (period_fib (2*k)) (0,1) (2*(2*k))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?m. 2*k=m+4` (X_CHOOSE_TAC `m:num`) THENL [EXISTS_TAC `2*k-4` THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC PERIOD_FIRST_HALF_PERIOD_TEST THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `m+3` (CONJUNCT1 period_fib_growth)) THEN ASM_REWRITE_TAC[ARITH_RULE `SUC(m+3)=m+4`];
    ASM_ARITH_TAC;
    REWRITE_TAC[PERIOD_FIB_RETURN_GCD;PERIOD_RETURN_GCD_FOUR_MUL;DIVIDES_REFL];
    X_GEN_TAC `r:num` THEN STRIP_TAC THEN ASM_CASES_TAC `r=2*k` THENL
     [ASM_MESON_TAC[period_fib_boundary_miss];ALL_TAC] THEN
    DISCH_TAC THEN MP_TAC(SPECL [`period_fib(2*k)`;`r:num`] period_return_fib_bound) THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`r:num`;`m+3`] (CONJUNCT1(CONJUNCT2 period_fib_growth))) THEN
    MP_TAC(SPEC `m+3` (CONJUNCT2(CONJUNCT2 period_fib_growth))) THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC(m+3)=m+4`] THEN ASM_ARITH_TAC]);;

let period_even_or_odd_half = prove
 (`!r. (?k. r=2*k) \/ (?k. r=2*k+1)`,
  MESON_TAC[EVEN_EXISTS_LEMMA;ARITH_RULE `SUC(2*k)=2*k+1`]);;

let period_fib_even_witness = prove
 (`!r. 3<=r ==> ?d. 0<d /\ period_exact d (0,1) (2*r)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `r:num` period_even_or_odd_half) THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)) THENL
   [EXISTS_TAC `period_fib(2*k)` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PERIOD_RETURN_GCD_FOUR_MUL;PERIOD_FIB_GCD_POSITIVE;ARITH_RULE `3<=2*k ==> 0<2*(2*k)`];
      MATCH_MP_TAC PERIOD_FIBONACCI_HALF_EXACT_PERIOD THEN ASM_ARITH_TAC];
    EXISTS_TAC `FST(ITER (2*k+1) period_advance (2,1))` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PERIOD_RETURN_GCD_FOUR_PLUS_TWO;PERIOD_FIB_GCD_POSITIVE;ARITH_RULE `0<2*(2*k+1)`];
      MATCH_MP_TAC PERIOD_LUCAS_HALF_EXACT_PERIOD THEN ASM_ARITH_TAC]]);;

let period_fib_four_impossible = prove
 (`!d. ~period_exact d (0,1) 4`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT1(MATCH_MP (SPECL [`d:num`;`4`] PERIOD_FIB_MAXIMAL_MODULUS) (ASSUME `period_exact d (0,1) 4`))) THEN
  REWRITE_TAC[REWRITE_RULE[ARITH_RULE `2*(2*1)=4`;ARITH_RULE `2*1=2`] (SPEC `1` PERIOD_RETURN_GCD_FOUR_MUL)] THEN CONV_TAC(DEPTH_CONV period_fib_value_conv THENC NUM_REDUCE_CONV) THEN
  REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `period_exact 1 (0,1) 1` ASSUME_TAC THENL [REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_1];ALL_TAC] THEN
  ASM_MESON_TAC[PERIOD_EXACT_UNIQUE;ARITH_RULE `~(4=1)`]);;

let PERIOD_FIBONACCI_PERIOD_SPECTRUM = prove
 (`!p. (?d. 0<d /\ period_exact d (0,1) p) <=> p=1 \/ p=3 \/ 6<=p /\ 2 divides p`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `p:num` period_even_or_odd_half) THEN DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)) THENL
     [SUBGOAL_THEN `0<2*k /\ ~(2*k=2) /\ ~(2*k=4)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[period_exact;PERIOD_NO_SEED_PERIOD_TWO;period_fib_four_impossible];ALL_TAC] THEN
      REWRITE_TAC[NUMBER_RULE `2 divides 2*k`] THEN MP_TAC(ARITH_RULE `k=0 \/ k=1 \/ k=2 \/ 3<=k`) THEN STRIP_TAC THEN ASM_ARITH_TAC;
      MP_TAC(SPECL [`d:num`;`k:num`] PERIOD_ODD_PERIOD_PAIRS) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    STRIP_TAC THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_1] THEN ARITH_TAC;
      EXISTS_TAC `2` THEN ASM_REWRITE_TAC[PERIOD_PISANO_TWO] THEN ARITH_TAC;
      UNDISCH_TAC `2 divides p` THEN REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
      MATCH_MP_TAC period_fib_even_witness THEN ASM_ARITH_TAC]]);;

let PERIOD_LUCAS_FOURFOLD_WITNESS = prove
 (`!k. 2<=k ==> period_exact (5*period_fib(2*k)) (2,1) (4*k)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`period_fib(2*k)`;`2*(2*k)`] PERIOD_LUCAS_FIVEFOLD_PERIOD_FORMULA) THEN
  ASM_SIMP_TAC[PERIOD_FIBONACCI_HALF_EXACT_PERIOD;ARITH_RULE `2*(2*k)=4*k`;
    REWRITE_RULE[DIVIDES_LCM_RIGHT] (NUMBER_RULE `4 divides 4*k`)] THEN
  ASM_MESON_TAC[PERIOD_FIB_GCD_POSITIVE;PERIOD_RETURN_GCD_FOUR_MUL;ARITH_RULE `2<=k ==> 0<2*(2*k)`]);;

let PERIOD_LUCAS_PERIOD_SPECTRUM = prove
 (`!p. (?d. 0<d /\ period_exact d (2,1) p) <=> p=1 \/ p=3 \/ 4<=p /\ 2 divides p`,
  GEN_TAC THEN ASM_CASES_TAC `4 divides p` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
    ASM_CASES_TAC `k=0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES;period_exact] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    ASM_CASES_TAC `k=1` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MESON_TAC[PERIOD_LUCAS_FIVE;ARITH_RULE `0<5`;NUMBER_RULE `2 divides 4`];ALL_TAC] THEN
    SUBGOAL_THEN `2<=k` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `4<=4*k /\ 2 divides 4*k` STRIP_ASSUME_TAC THENL [REWRITE_TAC[NUMBER_RULE `2 divides 4*k`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `5*period_fib(2*k)` THEN ASM_SIMP_TAC[PERIOD_LUCAS_FOURFOLD_WITNESS] THEN
    ASM_MESON_TAC[PERIOD_FIB_GCD_POSITIVE;PERIOD_RETURN_GCD_FOUR_MUL;ARITH_RULE `2<=k ==> 0<2*(2*k)`;ARITH_RULE `0<n ==> 0<5*n`];
    SUBGOAL_THEN `(?d. 0<d /\ period_exact d (2,1) p) <=> (?d. 0<d /\ period_exact d (0,1) p)` SUBST1_TAC THENL
     [ASM_MESON_TAC[PERIOD_LUCAS_PERIOD_OFF_FOUR];ALL_TAC] THEN
    REWRITE_TAC[PERIOD_FIBONACCI_PERIOD_SPECTRUM] THEN
    ASM_CASES_TAC `p=4` THENL [ASM_MESON_TAC[DIVIDES_REFL];ALL_TAC] THEN
    ASM_CASES_TAC `p=5` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIVIDES_2;ARITH_EVEN];
      ASM_CASES_TAC `2 divides p` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* At a Fibonacci zero the transition is scalar multiplication modulo d. *)
let PERIOD_ZERO_FOURTH_POWER = prove
 (`!d r. d divides period_fib r ==> (period_fib(SUC r) EXP 4 == 1) (mod d)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `r:num` PERIOD_CASSINI_UNIT) THEN
  MATCH_ACCEPT_TAC(NUMBER_RULE
   `y EXP 2=x*z+1 \/ x*z=y EXP 2+1 ==> d divides x ==> (y EXP 4 == 1) (mod d)`));;

let period_reduce_scale = prove
 (`!d s x y. period_reduce d x=period_reduce d y ==>
      period_reduce d (period_scale_pair s x)=period_reduce d (period_scale_pair s y)`,
  REWRITE_TAC[period_scale_pair;period_reduce;PAIR_EQ;FST;SND;GSYM CONG] THEN NUMBER_TAC);;

let PERIOD_ZERO_SHIFT = prove
 (`!d r n. d divides period_fib r ==>
   period_reduce d (ITER (r+n) period_advance (0,1)) =
   period_reduce d (period_scale_pair (period_fib(SUC r)) (ITER n period_advance (0,1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PERIOD_ORBIT_ADD;GSYM PERIOD_SCALE_ORBIT] THEN ONCE_REWRITE_TAC[GSYM PERIOD_ITER_REDUCTION] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PERIOD_FIB_PAIR;period_reduce;period_scale_pair;FST;SND;PAIR_EQ;MULT_CLAUSES;GSYM CONG] THEN
  ASM_MESON_TAC[NUMBER_RULE `d divides x ==> (x == 0) (mod d)`;CONG_REFL]);;

let PERIOD_ZERO_MULTIPLE_STATE = prove
 (`!d r. d divides period_fib r ==> !k. period_reduce d (ITER (r*k) period_advance (0,1))=
      period_reduce d (0,period_fib(SUC r) EXP k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES;ITER;EXP];
    ASM_SIMP_TAC[ARITH_RULE `r*SUC k=r+r*k`;PERIOD_ZERO_SHIFT] THEN
    MP_TAC(SPECL [`d:num`;`period_fib(SUC r)`;`ITER (r*k) period_advance (0,1)`;`0,period_fib(SUC r) EXP k`] period_reduce_scale) THEN
    ASM_REWRITE_TAC[period_scale_pair;FST;SND;MULT_CLAUSES;EXP]]);;

let PERIOD_ZERO_BLOCK_RETURN = prove
 (`!d r k. d divides period_fib r ==>
   (period_returns d (0,1) (r*k) <=> (period_fib(SUC r) EXP k == 1) (mod d))`,
  SIMP_TAC[period_returns;PERIOD_ITER_REDUCTION;PERIOD_ZERO_MULTIPLE_STATE;period_reduce;PAIR_EQ;FST;SND;CONG]);;

let PERIOD_FOUR_BLOCKS_RETURN = prove
 (`!d r. d divides period_fib r ==> period_returns d (0,1) (r*4)`,
  MESON_TAC[PERIOD_ZERO_BLOCK_RETURN;PERIOD_ZERO_FOURTH_POWER]);;

let period_first_hit = new_definition
 `period_first_hit d r <=> 0<r /\ d divides period_fib r /\
     (!k. 0<k /\ d divides period_fib k ==> r<=k)`;;

let PERIOD_ZERO_SHIFT_IFF = prove
 (`!d r n. d divides period_fib r ==> (d divides period_fib(r+n) <=> d divides period_fib n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(AP_TERM `FST:num#num->num` (MATCH_MP (SPECL [`d:num`;`r:num`;`n:num`] PERIOD_ZERO_SHIFT) (ASSUME `d divides period_fib r`))) THEN
  REWRITE_TAC[PERIOD_FIB_PAIR;period_scale_pair;period_reduce;FST;SND;GSYM CONG] THEN
  MP_TAC(MATCH_MP (SPECL [`d:num`;`r:num`] PERIOD_ZERO_FOURTH_POWER) (ASSUME `d divides period_fib r`)) THEN
  MATCH_ACCEPT_TAC(NUMBER_RULE `(s EXP 4 == 1) (mod d) ==> (y == s*x) (mod d) ==> (d divides y <=> d divides x)`));;

let period_zero_blocks_iff = prove
 (`!d r. d divides period_fib r ==> !k n. d divides period_fib(r*k+n) <=> d divides period_fib n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES];
    X_GEN_TAC `n:num` THEN REWRITE_TAC[MULT_CLAUSES;GSYM ADD_ASSOC] THEN
    TRANS_TAC EQ_TRANS `d divides period_fib(r*k+n)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC PERIOD_ZERO_SHIFT_IFF THEN ASM_REWRITE_TAC[];
                    FIRST_ASSUM MATCH_ACCEPT_TAC]]);;

let PERIOD_FIRST_HIT_ZERO_IFF = prove
 (`!d r n. period_first_hit d r ==> (d divides period_fib n <=> r divides n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_first_hit] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`;`r:num`] DIVISION) THEN ASM_REWRITE_TAC[GSYM LT_NZ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d divides period_fib n <=> d divides period_fib (n MOD r)` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n DIV r`;`n MOD r`] (MATCH_MP (SPECL [`d:num`;`r:num`] period_zero_blocks_iff) (ASSUME `d divides period_fib r`))) THEN
    ASM_MESON_TAC[MULT_SYM];ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [DIVIDES_MOD] THEN ASM_CASES_TAC `n MOD r=0` THEN ASM_REWRITE_TAC[period_fib;DIVIDES_0] THEN
  ASM_MESON_TAC[LT_NZ;NOT_LE]);;

let PERIOD_RANK_DIVIDES_RETURN = prove
 (`!d r p. period_first_hit d r /\ period_returns d (0,1) p ==> r divides p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_coords;PERIOD_FIB_PAIR;FST;SND] THEN
  MESON_TAC[PERIOD_FIRST_HIT_ZERO_IFF;NUMBER_RULE `(f == 0) (mod d) <=> d divides f`]);;

let period_divisors_four = prove
 (`!q. q divides 4 ==> q=1 \/ q=2 \/ q=4`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `q divides 4`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(prove(`!q. q<5 ==> q divides 4 ==> q=1 \/ q=2 \/ q=4`,
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV)) THEN
  ASM_MESON_TAC[ARITH_RULE `q<=4 ==> q<5`]);;

let PERIOD_RANK_PERIOD_OPTIONS = prove
 (`!d r p. period_first_hit d r /\ period_exact d (0,1) p ==> p=r \/ p=r*2 \/ p=r*4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r divides p /\ p divides (r*4)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_RANK_DIVIDES_RETURN;PERIOD_FOUR_BLOCKS_RETURN;period_first_hit;period_exact;DIVIDES_REFL];ALL_TAC] THEN
  UNDISCH_TAC `r divides p` THEN REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `q divides 4` ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`;`4`;`r:num`] DIVIDES_LMUL2_EQ) THEN ASM_MESON_TAC[period_first_hit;LT_NZ];
    MP_TAC(MATCH_MP (SPEC `q:num` period_divisors_four) (ASSUME `q divides 4`)) THEN STRIP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES]]);;

let PERIOD_RANK_PERIOD_DECISION = prove
 (`!d r p. period_first_hit d r /\ period_exact d (0,1) p ==>
   p=if period_returns d (0,1) r then r else if period_returns d (0,1) (r*2) then r*2 else r*4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`d:num`;`r:num`;`p:num`] PERIOD_RANK_PERIOD_OPTIONS)
   (CONJ (ASSUME `period_first_hit d r`) (ASSUME `period_exact d (0,1) p`))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[period_exact;period_first_hit]) THEN REPEAT(FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_REFL;NUMBER_RULE `r divides r*2`] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM (MP_TAC o MATCH_MP DIVIDES_LE)) THEN ASM_ARITH_TAC);;

let PERIOD_PERIOD_FROM_RANK = prove
 (`!d r. 0<d /\ period_first_hit d r ==> period_exact d (0,1)
   (if period_returns d (0,1) r then r else if period_returns d (0,1) (r*2) then r*2 else r*4)`,
  MESON_TAC[period_exact_exists;PERIOD_RANK_PERIOD_DECISION]);;

let PERIOD_RETURN_FROM_RANK = prove
 (`!d r n. period_first_hit d r ==> (period_returns d (0,1) n <=>
    r divides n /\ (period_fib(SUC r) EXP (n DIV r) == 1) (mod d))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `r divides n` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
    SUBGOAL_THEN `~(r=0) /\ d divides period_fib r` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[period_first_hit;LT_NZ];ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT;PERIOD_ZERO_BLOCK_RETURN;NUMBER_RULE `r divides r*k`];
    ASM_MESON_TAC[PERIOD_RANK_DIVIDES_RETURN]]);;

let PERIOD_EVEN_HIT_DOUBLE_RETURN = prove
 (`!d k. d divides period_fib(2*k) ==> period_returns d (0,1) ((2*k)*2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_ZERO_BLOCK_RETURN] THEN
  REWRITE_TAC[CONJUNCT1(SPEC `k:num` PERIOD_CASSINI_EVEN_ODD)] THEN
  UNDISCH_TAC `d divides period_fib(2*k)` THEN CONV_TAC NUMBER_RULE);;

let PERIOD_ODD_HIT_DOUBLE_OBSTRUCTION = prove
 (`!d k. d divides period_fib(2*k+1) /\ period_returns d (0,1) ((2*k+1)*2) ==> d divides 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`2*k+1`;`2`] PERIOD_ZERO_BLOCK_RETURN) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(CONJUNCT2(SPEC `k:num` PERIOD_CASSINI_EVEN_ODD)) THEN
  UNDISCH_TAC `d divides period_fib(2*k+1)` THEN
  REWRITE_TAC[ARITH_RULE `2*k+1=SUC(2*k)`;ARITH_RULE `2*k+2=SUC(SUC(2*k))`] THEN CONV_TAC NUMBER_RULE);;

let PERIOD_ODD_RANK_PERIOD = prove
 (`!d k p. 2<d /\ period_first_hit d (2*k+1) /\ period_exact d (0,1) p ==> p=(2*k+1)*4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~period_returns d (0,1) ((2*k+1)*2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_ODD_HIT_DOUBLE_OBSTRUCTION;period_first_hit;DIVIDES_LE;ARITH_RULE `2<d ==> ~(d<=2) /\ ~(2=0)`];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`2*k+1`;`p:num`] PERIOD_RANK_PERIOD_OPTIONS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[period_exact;DIVIDES_REFL;NUMBER_RULE `r divides r*2`]);;

let PERIOD_PERIOD_FROM_MULTIPLIER = prove
 (`!d r. 0<d /\ period_first_hit d r ==> period_exact d (0,1)
   (if (period_fib(SUC r) == 1) (mod d) then r
    else if (period_fib(SUC r) EXP 2 == 1) (mod d) then r*2 else r*4)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`r:num`] PERIOD_PERIOD_FROM_RANK) THEN
  SUBGOAL_THEN `d divides period_fib r` ASSUME_TAC THENL [ASM_MESON_TAC[period_first_hit];ALL_TAC] THEN
  ASM_SIMP_TAC[PERIOD_ZERO_BLOCK_RETURN;REWRITE_RULE[MULT_CLAUSES;EXP_1] (SPECL [`d:num`;`r:num`;`1`] PERIOD_ZERO_BLOCK_RETURN)]);;

let PERIOD_BOUNDED_RANK_PERIOD = prove
 (`!d. 0<d ==> ?r p. period_first_hit d r /\ period_exact d (0,1) p /\
    r<=d*d /\ p<=d*d /\ (p=r \/ p=r*2 \/ p=r*4)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `d:num` PERIOD_BOUNDED_FIRST_HIT) THEN
  MP_TAC(SPECL [`d:num`;`0,1`] PERIOD_BOUNDED_EXACT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`r:num`;`p:num`] THEN
  SUBGOAL_THEN `period_first_hit d r /\ period_exact d (0,1) p` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[period_first_hit;period_exact];MP_TAC(SPECL [`d:num`;`r:num`;`p:num`] PERIOD_RANK_PERIOD_OPTIONS) THEN ASM_REWRITE_TAC[]]);;

(* Count zero indices in the half-open interval (t,t+h]. *)
let period_zero_count = new_definition
 `period_zero_count d t h=CARD {n | t<n /\ n<=t+h /\ d divides period_fib n}`;;

let PERIOD_ZERO_WINDOW_COUNT = prove
 (`!d r t h. period_first_hit d r ==> period_zero_count d t h=(t+h) DIV r-t DIV r`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(r=0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[period_first_hit;LT_NZ];ALL_TAC] THEN
  ASM_SIMP_TAC[period_zero_count;PERIOD_FIRST_HIT_ZERO_IFF] THEN
  SUBGOAL_THEN `{n | t<n /\ n<=t+h /\ r divides n} =
       IMAGE (\k. r*k) ((t DIV r+1)..((t+h) DIV r))` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_IMAGE;IN_NUMSEG;ARITH_RULE `a+1<=b <=> a<b`] THEN
    ASM_SIMP_TAC[RDIV_LT_EQ;LE_RDIV_EQ;divides] THEN MESON_TAC[];
    ASM_SIMP_TAC[CARD_IMAGE_INJ;FINITE_NUMSEG;EQ_MULT_LCANCEL;CARD_NUMSEG] THEN ARITH_TAC]);;

let PERIOD_ZERO_CYCLE_COUNT = prove
 (`!d r p t. period_first_hit d r /\ period_exact d (0,1) p ==>
       period_zero_count d t p=p DIV r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r divides p /\ ~(r=0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_RANK_DIVIDES_RETURN;period_exact;period_first_hit;DIVIDES_REFL;LT_NZ];ALL_TAC] THEN
  UNDISCH_TAC `r divides p` THEN REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[PERIOD_ZERO_WINDOW_COUNT;DIV_MULT_ADD;DIV_MULT] THEN ARITH_TAC);;

let PERIOD_ZERO_CYCLE_MULTIPLICITY = prove
 (`!d r p t. period_first_hit d r /\ period_exact d (0,1) p ==>
    period_zero_count d t p=1 \/ period_zero_count d t p=2 \/ period_zero_count d t p=4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_ZERO_CYCLE_COUNT] THEN
  MP_TAC(SPECL [`d:num`;`r:num`;`p:num`] PERIOD_RANK_PERIOD_OPTIONS) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(r=0)` ASSUME_TAC THENL [ASM_MESON_TAC[period_first_hit;LT_NZ];ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[DIV_MULT;DIV_REFL]);;

let PERIOD_RANK_SINGLE_TEST = prove
 (`!d r. 2<d /\ period_first_hit d r ==> period_exact d (0,1)
    (if ODD r then 4*r else if (period_fib(SUC r) == 1) (mod d) then r else 2*r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `0<d /\ d divides period_fib r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[period_first_hit;ARITH_RULE `2<d ==> 0<d`];ALL_TAC] THEN
  ASM_CASES_TAC `ODD r` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[ODD_EXISTS;ADD1]) THEN
    MP_TAC(SPECL [`d:num`;`0,1`] period_exact_exists) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[PERIOD_ODD_RANK_PERIOD;MULT_SYM];
    MP_TAC(SPEC `r:num` EVEN_EXISTS) THEN ASM_REWRITE_TAC[GSYM NOT_ODD] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
    MP_TAC(SPECL [`d:num`;`2*k`] PERIOD_PERIOD_FROM_MULTIPLIER) THEN
    SUBGOAL_THEN `(period_fib(SUC(2*k)) EXP 2 == 1) (mod d)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PERIOD_ZERO_BLOCK_RETURN;PERIOD_EVEN_HIT_DOUBLE_RETURN];ASM_REWRITE_TAC[MULT_SYM]]]);;

prioritize_num();;

(* A pair of returning seeds determines a Fibonacci return after determinant cancellation. *)
let period_pair_det = new_definition
 `period_pair_det (x:num#num) (y:num#num) = period_gap (FST x*SND y) (SND x*FST y)`;;

let PERIOD_PAIR_DETERMINANT_ADVANCE = prove
 (`!x y. period_pair_det (period_advance x) (period_advance y) = period_pair_det x y`,
  REWRITE_TAC[FORALL_PAIR_THM;period_advance;period_pair_det;period_gap;FST;SND;
              LEFT_ADD_DISTRIB;RIGHT_ADD_DISTRIB] THEN ARITH_TAC);;

let PERIOD_PAIR_DETERMINANT_ORBIT = prove
 (`!x y n. period_pair_det (ITER n period_advance x) (ITER n period_advance y)=period_pair_det x y`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;PERIOD_PAIR_DETERMINANT_ADVANCE]);;

let period_vertical_gap = prove
 (`!d n z u v. period_returns d (z,u) n /\ period_returns d (z,v) n
                ==> period_returns d (0,period_gap u v) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISJ_CASES_TAC(ARITH_RULE `u<=v \/ v<=u`) THENL
   [MP_TAC(SPECL [`d:num`;`n:num`;`0,v-u:num`;`z:num,u:num`] PERIOD_RETURN_SEED_SUM_CANCEL);
    MP_TAC(SPECL [`d:num`;`n:num`;`0,u-v:num`;`z:num,v:num`] PERIOD_RETURN_SEED_SUM_CANCEL)] THEN
  ASM_SIMP_TAC[period_seed_sum;FST;SND;period_gap;ADD_CLAUSES;SUB_EQ_0;SUB_ADD;
    ARITH_RULE `a<=b ==> a-b=0`]);;

let period_return_scale = prove
 (`!d s a b n. period_returns d (a,b) n ==> period_returns d (s*a,s*b) n`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`d:num`;`s:num,0`;`a:num,b:num`;`n:num`] PERIOD_RETURN_SEED_ACTION) THEN
  REWRITE_TAC[period_seed_action;period_linear;FST;SND;MULT_CLAUSES;ADD_CLAUSES]);;

let PERIOD_PAIR_RETURN_REDUCED = prove
 (`!d x y n. 0<d /\ period_returns d x n /\ period_returns d y n ==>
     period_returns (d DIV gcd(d,period_pair_det x y)) (0,1) n`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`d:num`;`a:num`;`b:num`;`c:num`;`e:num`;`n:num`] THEN
  STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`period_pair_det (a,b) (c,e)`;`0,1`;`n:num`] PERIOD_RETURN_SCALED_SEED) THEN
  ASM_REWRITE_TAC[period_scale_pair;FST;SND;MULT_CLAUSES;period_pair_det] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC period_vertical_gap THEN EXISTS_TAC `a*c:num` THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`c:num`;`e:num`;`n:num`] period_return_scale) THEN
  MP_TAC(SPECL [`d:num`;`c:num`;`a:num`;`b:num`;`n:num`] period_return_scale) THEN
  ASM_REWRITE_TAC[MULT_AC] THEN MESON_TAC[]);;

let PERIOD_BASIS_RETURN_TEST = prove
 (`!d x y n. 0<d /\ coprime(d,period_pair_det x y) ==>
    (period_returns d (0,1) n <=> period_returns d x n /\ period_returns d y n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COPRIME_GCD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`x:num#num`;`y:num#num`;`n:num`] PERIOD_PAIR_RETURN_REDUCED) THEN
  ASM_REWRITE_TAC[DIV_1] THEN MESON_TAC[PERIOD_FIB_RETURN_UNIVERSAL]);;

let PERIOD_BASIS_PERIOD_LCM = prove
 (`!d x y p q. 0<d /\ coprime(d,period_pair_det x y) /\ period_exact d x p /\ period_exact d y q
       ==> period_exact d (0,1) (lcm(p,q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_exact] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PERIOD_BASIS_RETURN_TEST;LCM_DIVIDES;LT_NZ;LCM_ZERO] THEN ASM_ARITH_TAC);;

let period_seed_det = new_definition
 `period_seed_det a b=period_pair_det (a,b) (period_advance (a,b))`;;

let PERIOD_SEED_DETERMINANT_ADVANCE = prove
 (`!a b. period_seed_det b (a+b)=period_seed_det a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_seed_det] THEN
  MP_TAC(SPECL [`a:num,b:num`;`period_advance (a,b)`] PERIOD_PAIR_DETERMINANT_ADVANCE) THEN
  REWRITE_TAC[period_advance;FST;SND]);;

let PERIOD_SEED_DETERMINANT_ORBIT = prove
 (`!x n. period_seed_det (FST(ITER n period_advance x)) (SND(ITER n period_advance x))=
          period_seed_det (FST x) (SND x)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER;period_advance;FST;SND;PERIOD_SEED_DETERMINANT_ADVANCE]);;

let PERIOD_SEED_RETURN_REDUCED = prove
 (`!d a b n. 0<d /\ period_returns d (a,b) n ==>
             period_returns (d DIV gcd(d,period_seed_det a b)) (0,1) n`,
  REWRITE_TAC[period_seed_det] THEN MESON_TAC[PERIOD_PAIR_RETURN_REDUCED;PERIOD_RETURN_ADVANCE]);;

let PERIOD_SEED_RETURN_COPRIME_DETERMINANT = prove
 (`!d a b n. 0<d /\ coprime(d,period_seed_det a b) ==>
           (period_returns d (a,b) n <=> period_returns d (0,1) n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_seed_det] THEN
  MP_TAC(SPECL [`d:num`;`a:num,b:num`;`period_advance (a,b)`;`n:num`] PERIOD_BASIS_RETURN_TEST) THEN
  REWRITE_TAC[PERIOD_RETURN_ADVANCE] THEN MESON_TAC[]);;

let PERIOD_SEED_PERIOD_COPRIME_DETERMINANT = prove
 (`!d a b p. 0<d /\ coprime(d,period_seed_det a b) ==>
           (period_exact d (a,b) p <=> period_exact d (0,1) p)`,
  SIMP_TAC[period_exact;PERIOD_SEED_RETURN_COPRIME_DETERMINANT]);;

let PERIOD_SEED_PERIOD_DETERMINANT_BOUNDS = prove
 (`!d a b p q t. 0<d /\ period_exact (d DIV gcd(d,period_seed_det a b)) (0,1) p /\
    period_exact d (a,b) q /\ period_exact d (0,1) t ==> p divides q /\ q divides t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`q:num`] PERIOD_SEED_RETURN_REDUCED) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[period_exact]) THEN ASM_MESON_TAC[DIVIDES_REFL];
    ASM_MESON_TAC[PERIOD_SEED_DIVIDES_PISANO]]);;

let PERIOD_SEED_ROOT_DETERMINANT = prove
 (`!d s. d divides period_seed_det 1 s <=> (s*s == 1+s) (mod d)`,
  REWRITE_TAC[period_seed_det;period_pair_det;period_advance;FST;SND;MULT_CLAUSES;GSYM PERIOD_GAP_CONG] THEN
  MESON_TAC[CONG_SYM]);;

(* A root of s^2=s+1 gives a geometric orbit even over a composite modulus. *)
let PERIOD_GEOMETRIC_SEED_ORBIT = prove
 (`!d s. (s*s == 1+s) (mod d) ==> !n.
    ITER n (period_step d) (period_reduce d (1,s))=period_reduce d (s EXP n,s EXP (SUC n))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER;EXP;MULT_CLAUSES;period_step;period_reduce;period_advance;FST;SND;
    MOD_MOD_REFL;MOD_ADD_MOD;PAIR_EQ;GSYM CONG] THEN
  UNDISCH_TAC `(s*s == 1+s) (mod d)` THEN NUMBER_TAC);;

let PERIOD_GEOMETRIC_SEED_RETURN = prove
 (`!d s n. (s*s == 1+s) (mod d) ==> (period_returns d (1,s) n <=> (s EXP n == 1) (mod d))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[period_returns;PERIOD_GEOMETRIC_SEED_ORBIT;
    period_reduce;FST;SND;PAIR_EQ;GSYM CONG;EXP] THEN NUMBER_TAC);;

let period_scalar_order = new_definition
 `period_scalar_order d s q <=> 0<q /\ (s EXP q == 1) (mod d) /\
    (!k. 0<k /\ (s EXP k == 1) (mod d) ==> q<=k)`;;

let PERIOD_GEOMETRIC_SEED_PERIOD = prove
 (`!d s p. (s*s == 1+s) (mod d) ==> (period_exact d (1,s) p <=> period_scalar_order d s p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_EXACT_CERTIFICATE;PERIOD_GEOMETRIC_SEED_RETURN;period_scalar_order] THEN
  MESON_TAC[NOT_LT]);;

let period_slope_det = prove
 (`!s t. s<=t ==> period_pair_det (1,s) (1,t)=t-s`,
  SIMP_TAC[period_pair_det;period_gap;FST;SND;MULT_CLAUSES;ARITH_RULE `s<=t ==> s-t=0`;ADD_CLAUSES]);;

let PERIOD_SPLIT_ROOT_RETURN = prove
 (`!d s t n. 0<d /\ s<=t /\ coprime(d,t-s) /\ (s*s == 1+s) (mod d) /\ (t*t == 1+t) (mod d)
       ==> (period_returns d (0,1) n <=> (s EXP n == 1) (mod d) /\ (t EXP n == 1) (mod d))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`1,s:num`;`1,t:num`;`n:num`] PERIOD_BASIS_RETURN_TEST) THEN
  ASM_SIMP_TAC[period_slope_det;PERIOD_GEOMETRIC_SEED_RETURN]);;

let PERIOD_SPLIT_ROOT_PERIOD_LCM = prove
 (`!d s t p q. 0<d /\ s<=t /\ coprime(d,t-s) /\ (s*s == 1+s) (mod d) /\ (t*t == 1+t) (mod d) /\
       period_scalar_order d s p /\ period_scalar_order d t q ==> period_exact d (0,1) (lcm(p,q))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`1,s:num`;`1,t:num`;`p:num`;`q:num`] PERIOD_BASIS_PERIOD_LCM) THEN
  ASM_SIMP_TAC[period_slope_det;PERIOD_GEOMETRIC_SEED_PERIOD]);;

let PERIOD_PRIME_SPLIT_PERIOD_LCM = prove
 (`!d s t p q. prime d /\ s<t /\ t<d /\ (s*s == 1+s) (mod d) /\ (t*t == 1+t) (mod d) /\
       period_scalar_order d s p /\ period_scalar_order d t q ==> period_exact d (0,1) (lcm(p,q))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`s:num`;`t:num`;`p:num`;`q:num`] PERIOD_SPLIT_ROOT_PERIOD_LCM) THEN
  ASM_SIMP_TAC[LT_IMP_LE] THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC;ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];REWRITE_TAC[]]);;

let PERIOD_NONUNIT_ROOT_GAP_EXAMPLE = prove
 (`(43*43 == 1+43) (mod 95) /\ (53*53 == 1+53) (mod 95) /\ gcd(95,53-43)=5 /\
    period_returns 95 (1,43) 36 /\ period_returns 95 (1,53) 36 /\ ~period_returns 95 (0,1) 36`,
  CONV_TAC(DEPTH_CONV period_return_conv) THEN REWRITE_TAC[CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV GCD_CONV) THEN REWRITE_TAC[]);;

let PERIOD_SPLIT_ROOT_SUM = prove
 (`!d s t. s<=t /\ coprime(d,t-s) /\ (s*s == 1+s) (mod d) /\ (t*t == 1+t) (mod d)
           ==> (s+t == 1) (mod d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `s<=t` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  MATCH_MP_TAC (SPECL [`k:num`;`d:num`] CONG_MULT_LCANCEL) THEN CONJ_TAC THENL
   [UNDISCH_TAC `coprime(d,(s+k)-s)` THEN REWRITE_TAC[ARITH_RULE `(s+k)-s=k`;COPRIME_SYM];
    UNDISCH_TAC `(s*s == 1+s) (mod d)` THEN UNDISCH_TAC `((s+k)*(s+k) == 1+(s+k)) (mod d)` THEN NUMBER_TAC]);;

let PERIOD_CONJUGATE_ROOT_PRODUCT = prove
 (`!d s t. (s*s == 1+s) (mod d) /\ (s+t == 1) (mod d) ==> (s*t+1 == 0) (mod d)`,
  NUMBER_TAC);;

let PERIOD_NEGATIVE_UNIT_POWERS = prove
 (`!d u. (u+1 == 0) (mod d) ==> !k.
    (u EXP (2*k) == 1) (mod d) /\ (u EXP (2*k+1) == u) (mod d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;EXP;EXP_1;CONG_REFL];
    REWRITE_TAC[ARITH_RULE `2*SUC k=SUC(SUC(2*k))`;ARITH_RULE `k+1=SUC k`;EXP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `k+1=SUC k`;EXP]) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN NUMBER_TAC]);;

let PERIOD_NEGATIVE_UNIT_POWER_TEST = prove
 (`!d u n. 2<d /\ (u+1 == 0) (mod d) ==> ((u EXP n == 1) (mod d) <=> 2 divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((u == 1) (mod d))` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(d divides 2)` MP_TAC THENL
     [ASM_MESON_TAC[DIVIDES_LE;ARITH_RULE `~(2=0)`;NOT_LT];ALL_TAC] THEN
    ASM_MESON_TAC[NUMBER_RULE `(u+1 == 0) (mod d) /\ (u == 1) (mod d) ==> d divides 2`];ALL_TAC] THEN
  REWRITE_TAC[DIVIDES_2] THEN ASM_CASES_TAC `EVEN n` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[EVEN_EXISTS;PERIOD_NEGATIVE_UNIT_POWERS];
    SUBGOAL_THEN `?k. n=2*k+1` (X_CHOOSE_THEN `k:num` SUBST1_TAC) THENL
     [ASM_MESON_TAC[ODD_EXISTS;NOT_EVEN;ADD1];ALL_TAC] THEN
    ASM_MESON_TAC[PERIOD_NEGATIVE_UNIT_POWERS;CONG_SYM;CONG_TRANS]]);;

let period_unordered_root_sum = prove
 (`!d s t. coprime(d,period_pair_det (1,s) (1,t)) /\
      (s*s == 1+s) (mod d) /\ (t*t == 1+t) (mod d) ==> (s+t == 1) (mod d)`,
  REPEAT GEN_TAC THEN DISJ_CASES_TAC(ARITH_RULE `s<=t \/ t<=s`) THENL
   [ASM_SIMP_TAC[period_slope_det] THEN ASM_MESON_TAC[PERIOD_SPLIT_ROOT_SUM];
    ASM_SIMP_TAC[period_pair_det;period_gap;FST;SND;MULT_CLAUSES;ARITH_RULE `t<=s ==> t-s=0`;ADD_CLAUSES] THEN
    ASM_MESON_TAC[PERIOD_SPLIT_ROOT_SUM;ADD_SYM]]);;

let PERIOD_SPLIT_ONE_ROOT_RETURN = prove
 (`!d s t n. 2<d /\ coprime(d,period_pair_det (1,s) (1,t)) /\
     (s*s == 1+s) (mod d) /\ (t*t == 1+t) (mod d) ==>
     (period_returns d (0,1) n <=> 2 divides n /\ (s EXP n == 1) (mod d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s*t+1 == 0) (mod d)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_CONJUGATE_ROOT_PRODUCT;period_unordered_root_sum];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`s*t:num`;`n:num`] PERIOD_NEGATIVE_UNIT_POWER_TEST) THEN
  MP_TAC(SPECL [`d:num`;`1,s:num`;`1,t:num`;`n:num`] PERIOD_BASIS_RETURN_TEST) THEN
  ASM_SIMP_TAC[ARITH_RULE `2<d ==> 0<d`;PERIOD_GEOMETRIC_SEED_RETURN;MULT_EXP] THEN
  MP_TAC(SPECL [`s EXP n`;`t EXP n`;`d:num`] (NUMBER_RULE `!a b d. (a == 1) (mod d) ==> ((a*b == 1) (mod d) <=> (b == 1) (mod d))`)) THEN
  MESON_TAC[]);;

let PERIOD_SPLIT_ONE_ROOT_PERIOD = prove
 (`!d s t q. 2<d /\ coprime(d,period_pair_det (1,s) (1,t)) /\ (s*s == 1+s) (mod d) /\
     (t*t == 1+t) (mod d) /\ period_scalar_order d s q ==> period_exact d (0,1) (lcm(2,q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `period_exact d (1,s) q` MP_TAC THENL [ASM_SIMP_TAC[PERIOD_GEOMETRIC_SEED_PERIOD];ALL_TAC] THEN
  REWRITE_TAC[period_exact] THEN ASM_SIMP_TAC[PERIOD_GEOMETRIC_SEED_RETURN] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LT_NZ;LCM_ZERO;ARITH] THEN ASM_ARITH_TAC;
    X_GEN_TAC `n:num` THEN MP_TAC(SPECL [`d:num`;`s:num`;`t:num`;`n:num`] PERIOD_SPLIT_ONE_ROOT_RETURN) THEN
    ASM_REWRITE_TAC[LCM_DIVIDES]]);;

let period_companion_root = new_definition
 `period_companion_root d s=(1+(d-1)*s) MOD d`;;

let PERIOD_COMPANION_ROOT_SUM = prove
 (`!d s. 0<d ==> (s+period_companion_root d s == 1) (mod d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[period_companion_root] THEN
  MP_TAC(SPECL [`1+(d-1)*s`;`d:num`] CONG_MOD) THEN
  SUBGOAL_THEN `d-1+1=d` MP_TAC THENL [ASM_ARITH_TAC;NUMBER_TAC]);;

let PERIOD_COMPANION_ROOT_EQUATION = prove
 (`!d s. 0<d /\ (s*s == 1+s) (mod d) ==>
    (period_companion_root d s*period_companion_root d s == 1+period_companion_root d s) (mod d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`s:num`] PERIOD_COMPANION_ROOT_SUM) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(s*s == 1+s) (mod d)` THEN NUMBER_TAC);;

let period_gap_square = prove
 (`!s t. period_pair_det (1,s) (1,t) EXP 2 + 4*s*t=(s+t) EXP 2`,
  REPEAT GEN_TAC THEN DISJ_CASES_TAC(ARITH_RULE `s<=t \/ t<=s`) THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[period_pair_det;period_gap;FST;SND;MULT_CLAUSES;
              ARITH_RULE `(a+b)-a=b`;ARITH_RULE `a-(a+b)=0`;ADD_CLAUSES] THEN CONV_TAC NUM_RING);;

let PERIOD_ROOT_GAP_DISCRIMINANT = prove
 (`!d s t. (s*s == 1+s) (mod d) /\ (s+t == 1) (mod d) ==>
      (period_pair_det (1,s) (1,t) EXP 2 == 5) (mod d)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`s:num`;`t:num`] period_gap_square) THEN
  REWRITE_TAC[ARITH_RULE `(s+t) EXP 2=s*s+2*s*t+t*t`] THEN NUMBER_TAC);;

let PERIOD_ROOT_GAP_UNIT_IFF = prove
 (`!d s t. (s*s == 1+s) (mod d) /\ (s+t == 1) (mod d) ==>
    (coprime(d,period_pair_det (1,s) (1,t)) <=> coprime(d,5))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CONG_COPRIME o MATCH_MP PERIOD_ROOT_GAP_DISCRIMINANT) THEN
  REWRITE_TAC[COPRIME_REXP;ARITH]);;

let PERIOD_SINGLE_ROOT_RETURN = prove
 (`!d s n. 2<d /\ coprime(d,5) /\ (s*s == 1+s) (mod d) ==>
      (period_returns d (0,1) n <=> 2 divides n /\ (s EXP n == 1) (mod d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`s:num`;`period_companion_root d s`;`n:num`]
    PERIOD_SPLIT_ONE_ROOT_RETURN) THEN ASM_SIMP_TAC[PERIOD_ROOT_GAP_UNIT_IFF;PERIOD_COMPANION_ROOT_SUM;
      PERIOD_COMPANION_ROOT_EQUATION;ARITH_RULE `2<d ==> 0<d`]);;

let PERIOD_SINGLE_ROOT_PERIOD = prove
 (`!d s q. 2<d /\ coprime(d,5) /\ (s*s == 1+s) (mod d) /\ period_scalar_order d s q ==>
     period_exact d (0,1) (lcm(2,q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`s:num`;`period_companion_root d s`;`q:num`]
    PERIOD_SPLIT_ONE_ROOT_PERIOD) THEN ASM_SIMP_TAC[PERIOD_ROOT_GAP_UNIT_IFF;PERIOD_COMPANION_ROOT_SUM;
      PERIOD_COMPANION_ROOT_EQUATION;ARITH_RULE `2<d ==> 0<d`]);;

let PERIOD_RAMIFIED_FIVE_EXAMPLE = prove
 (`(3*3 == 1+3) (mod 5) /\ period_scalar_order 5 3 4 /\ period_exact 5 (0,1) 20`,
  REWRITE_TAC[PERIOD_PISANO_FIVE] THEN SUBGOAL_THEN `(3*3 == 1+3) (mod 5)` ASSUME_TAC THENL
   [REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV;ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`5`;`3`;`4`] PERIOD_GEOMETRIC_SEED_PERIOD) THEN
  ASM_REWRITE_TAC[prove(`period_exact 5 (1,3) 4`,period_small_exact_tac)]);;

(* Return times at a prime modulus, classified by the normalized seed slope. *)
let PERIOD_PRIME_SEED_RETURN_TEST = prove
 (`!d s n. prime d ==> (period_returns d (1,s) n <=>
    if (s*s == 1+s) (mod d) then (s EXP n == 1) (mod d) else period_returns d (0,1) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[PERIOD_GEOMETRIC_SEED_RETURN];
    MATCH_MP_TAC PERIOD_SEED_RETURN_COPRIME_DETERMINANT THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ;PERIOD_SEED_ROOT_DETERMINANT] THEN ASM_MESON_TAC[PRIME_IMP_NZ;LT_NZ]]);;

let PERIOD_SEED_SLOPE_UNIQUE = prove
 (`!d a b. 1<d /\ coprime(d,a) ==> ?!s. s<d /\ (a*s == b) (mod d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_SOLVE_UNIQUE THEN
  ASM_MESON_TAC[COPRIME_SYM;ARITH_RULE `1<d ==> ~(d=0)`]);;

let PERIOD_SEED_SLOPE_RETURN = prove
 (`!d a b s n. 0<d /\ coprime(d,a) /\ (a*s == b) (mod d) ==>
     (period_returns d (a,b) n <=> period_returns d (1,s) n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COPRIME_GCD;CONG] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`1,s:num`;`n:num`] PERIOD_RETURN_SCALED_SEED) THEN
  ASM_REWRITE_TAC[period_scale_pair;FST;SND;MULT_CLAUSES;DIV_1] THEN
  REWRITE_TAC[period_returns;period_reduce;FST;SND] THEN ASM_REWRITE_TAC[]);;

let PERIOD_SEED_RETURN_ZERO_FIRST = prove
 (`!d a b n. 0<d /\ d divides a ==>
     (period_returns d (a,b) n <=> period_returns (d DIV gcd(d,b)) (0,1) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`b:num`;`0,1`;`n:num`] PERIOD_RETURN_SCALED_SEED) THEN
  ASM_REWRITE_TAC[period_scale_pair;FST;SND;MULT_CLAUSES;period_returns;period_reduce;MOD_0] THEN
  ASM_MESON_TAC[DIVIDES_MOD]);;

let PERIOD_PRIME_PAIR_RETURN_TEST = prove
 (`!d a b n. prime d ==> (period_returns d (a,b) n <=>
    if d divides a then period_returns (d DIV gcd(d,b)) (0,1) n else
    ?s. s<d /\ (a*s == b) (mod d) /\
        (if (s*s == 1+s) (mod d) then (s EXP n == 1) (mod d) else period_returns d (0,1) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `0<d /\ 1<d` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=d ==> 0<d /\ 1<d`];ALL_TAC] THEN
  COND_CASES_TAC THENL [ASM_SIMP_TAC[PERIOD_SEED_RETURN_ZERO_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d,a)` ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_COPRIME_EQ];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`] PERIOD_SEED_SLOPE_UNIQUE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  ASM_MESON_TAC[PERIOD_PRIME_SEED_RETURN_TEST;PERIOD_SEED_SLOPE_RETURN]);;

let PERIOD_PRIME_SEED_PERIOD_ALTERNATIVES = prove
 (`!d a b q. prime d /\ ~(d divides a /\ d divides b) /\ period_exact d (a,b) q ==>
    period_exact d (0,1) q \/ ?s. s<d /\ (s*s == 1+s) (mod d) /\ period_scalar_order d s q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<d /\ 1<d` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=d ==> 0<d /\ 1<d`];ALL_TAC] THEN
  ASM_CASES_TAC `d divides a` THENL
   [DISJ1_TAC THEN SUBGOAL_THEN `gcd(d,b)=1` ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_GCD;PRIME_COPRIME_EQ];ALL_TAC] THEN
    UNDISCH_TAC `period_exact d (a,b) q` THEN ASM_SIMP_TAC[period_exact;PERIOD_SEED_RETURN_ZERO_FIRST;DIV_1];ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d,a)` ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_COPRIME_EQ];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`] PERIOD_SEED_SLOPE_UNIQUE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) (K ALL_TAC)) THEN
  SUBGOAL_THEN `period_exact d (1,s) q` ASSUME_TAC THENL
   [UNDISCH_TAC `period_exact d (a,b) q` THEN REWRITE_TAC[period_exact] THEN
    ASM_MESON_TAC[PERIOD_SEED_SLOPE_RETURN];ALL_TAC] THEN
  ASM_CASES_TAC `(s*s == 1+s) (mod d)` THENL
   [DISJ2_TAC THEN EXISTS_TAC `s:num` THEN ASM_MESON_TAC[PERIOD_GEOMETRIC_SEED_PERIOD];
    DISJ1_TAC THEN UNDISCH_TAC `period_exact d (1,s) q` THEN
    ASM_SIMP_TAC[period_exact;PERIOD_PRIME_SEED_RETURN_TEST]]);;

let PERIOD_PRIME_NONZERO_PERIOD_SPECTRUM = prove
 (`!d q. prime d ==> ((?a b. ~(d divides a /\ d divides b) /\ period_exact d (a,b) q) <=>
     period_exact d (0,1) q \/ ?s. s<d /\ (s*s == 1+s) (mod d) /\ period_scalar_order d s q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[PERIOD_PRIME_SEED_PERIOD_ALTERNATIVES];ALL_TAC] THEN
  SUBGOAL_THEN `~(d divides 1)` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_ONE;PRIME_1];ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`0`;`1`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`1`;`s:num`] THEN ASM_SIMP_TAC[PERIOD_GEOMETRIC_SEED_PERIOD]]);;

let PERIOD_PRIME_PERIOD_SPECTRUM = prove
 (`!d q. prime d ==> ((?a b. period_exact d (a,b) q) <=>
    q=1 \/ period_exact d (0,1) q \/ ?s. s<d /\ (s*s == 1+s) (mod d) /\ period_scalar_order d s q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:num`;`q:num`] PERIOD_PRIME_NONZERO_PERIOD_SPECTRUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `period_exact d (0,0) 1` ASSUME_TAC THENL [REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_0];ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
    ASM_CASES_TAC `d divides a /\ d divides b` THENL
     [DISJ1_TAC THEN MATCH_MP_TAC (SPECL [`d:num`;`a:num,b:num`] PERIOD_EXACT_UNIQUE) THEN
      ASM_REWRITE_TAC[PERIOD_SEED_ONE_IFF];
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`a:num`;`b:num`] THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;

let PERIOD_ROOTLESS_PRIME_PERIOD = prove
 (`!d a b q. prime d /\ ~(d divides a /\ d divides b) /\
    (!s. s<d ==> ~((s*s == 1+s) (mod d))) /\ period_exact d (0,1) q ==> period_exact d (a,b) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`a:num,b:num`] period_exact_exists) THEN
  ASM_SIMP_TAC[REWRITE_RULE[GSYM LT_NZ] PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`k:num`] PERIOD_PRIME_SEED_PERIOD_ALTERNATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(?s. s<d /\ (s*s == 1+s) (mod d) /\ period_scalar_order d s k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ASM_REWRITE_TAC[]] THEN
  ASM_MESON_TAC[PERIOD_EXACT_UNIQUE]);;

let PERIOD_MOD_ELEVEN_PERIOD_SPECTRUM = prove
 (`!q. (?a b. period_exact 11 (a,b) q) <=> q=1 \/ q=5 \/ q=10`,
  GEN_TAC THEN EQ_TAC THENL
   [MP_TAC(SPECL [`11`;`q:num`] PERIOD_PRIME_PERIOD_SPECTRUM) THEN
    REWRITE_TAC[PRIME_CONV `prime 11`] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC))) THENL
     [ASM_REWRITE_TAC[];
      ASM_MESON_TAC[PERIOD_MOD_ELEVEN_SEED_PERIODS;PERIOD_EXACT_UNIQUE];
      SUBGOAL_THEN `!s. s<11 ==> ((s*s == 1+s) (mod 11) <=> s=4 \/ s=8)` ASSUME_TAC THENL
       [CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
      SUBGOAL_THEN `period_exact 11 (1,s) q` MP_TAC THENL [ASM_SIMP_TAC[PERIOD_GEOMETRIC_SEED_PERIOD];ALL_TAC] THEN
      SUBGOAL_THEN `s=4 \/ s=8` DISJ_CASES_TAC THENL [ASM_MESON_TAC[];ALL_TAC;ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[PERIOD_MOD_ELEVEN_SEED_PERIODS;PERIOD_EXACT_UNIQUE]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC [`0`;`0`] THEN REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_0];
      MAP_EVERY EXISTS_TAC [`1`;`4`] THEN REWRITE_TAC[PERIOD_MOD_ELEVEN_SEED_PERIODS];
      MAP_EVERY EXISTS_TAC [`0`;`1`] THEN REWRITE_TAC[PERIOD_MOD_ELEVEN_SEED_PERIODS]]]);;

let period_split_lcm_two = prove
 (`!q. lcm(2,q)=if ODD q then 2*q else q`,
  GEN_TAC THEN MP_TAC(SPECL [`2`;`q:num`] MULT_GCD_LCM) THEN
  REWRITE_TAC[GCD_2_CASES;GSYM NOT_ODD] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let PERIOD_PRIME_NONZERO_PERIOD_DICHOTOMY = prove
 (`!d a b q p. prime d /\ 2<d /\ coprime(d,5) /\ ~(d divides a /\ d divides b) /\
      period_exact d (a,b) q /\ period_exact d (0,1) p ==> q=p \/ (ODD q /\ p=2*q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`q:num`] PERIOD_PRIME_SEED_PERIOD_ALTERNATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[PERIOD_EXACT_UNIQUE];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`s:num`;`q:num`] PERIOD_SINGLE_ROOT_PERIOD) THEN ASM_REWRITE_TAC[period_split_lcm_two] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PERIOD_EXACT_UNIQUE]);;

let PERIOD_PRIME_SHORT_PERIOD_IFF = prove
 (`!d q p. prime d /\ 2<d /\ coprime(d,5) /\ period_exact d (0,1) p /\ q<p ==>
    ((?a b. ~(d divides a /\ d divides b) /\ period_exact d (a,b) q) <=>
     ODD q /\ p=2*q /\ ?s. s<d /\ (s*s == 1+s) (mod d) /\ period_scalar_order d s q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(period_exact d (0,1) q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_EXACT_UNIQUE;LT_REFL];ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`;`q:num`] PERIOD_PRIME_NONZERO_PERIOD_SPECTRUM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`q:num`;`p:num`] PERIOD_PRIME_NONZERO_PERIOD_DICHOTOMY) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_REFL];ASM_MESON_TAC[]]);;

let PERIOD_PRIME_PERIOD_FOUR_RIGIDITY = prove
 (`!d a b p. prime d /\ 2<d /\ coprime(d,5) /\ ~(d divides a /\ d divides b) /\
      period_exact d (0,1) p /\ 4 divides p ==> period_exact d (a,b) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`a:num,b:num`] period_exact_exists) THEN
  ASM_SIMP_TAC[ARITH_RULE `2<d ==> 0<d`] THEN DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
  MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`q:num`;`p:num`] PERIOD_PRIME_NONZERO_PERIOD_DICHOTOMY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `2 divides q` MP_TAC THENL
   [UNDISCH_TAC `4 divides p` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[DIVIDES_2;GSYM NOT_ODD]]);;

let PERIOD_PRIME_ODD_ROOT_SPECTRUM = prove
 (`!d s q k. prime d /\ 2<d /\ coprime(d,5) /\ (s*s == 1+s) (mod d) /\
    period_scalar_order d s q /\ ODD q ==>
    ((?a b. period_exact d (a,b) k) <=> k=1 \/ k=q \/ k=2*q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `period_exact d (0,1) (2*q)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num`;`s:num`;`q:num`] PERIOD_SINGLE_ROOT_PERIOD) THEN ASM_REWRITE_TAC[period_split_lcm_two];ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
    ASM_CASES_TAC `d divides a /\ d divides b` THENL
     [DISJ1_TAC THEN MATCH_MP_TAC (SPECL [`d:num`;`a:num,b:num`] PERIOD_EXACT_UNIQUE) THEN ASM_REWRITE_TAC[PERIOD_SEED_ONE_IFF];
      MP_TAC(SPECL [`d:num`;`a:num`;`b:num`;`k:num`;`2*q`] PERIOD_PRIME_NONZERO_PERIOD_DICHOTOMY) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`0`;`0`] THEN ASM_REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_0];
      MAP_EVERY EXISTS_TAC [`1`;`s:num`] THEN ASM_SIMP_TAC[PERIOD_GEOMETRIC_SEED_PERIOD];
      MAP_EVERY EXISTS_TAC [`0`;`1`] THEN ASM_REWRITE_TAC[]]]);;

(* Coordinates of a block of steps and their first-order growth under repetition. *)
let period_return_identity = prove
 (`!d n. period_returns d (0,1) n <=> period_returns d (1,0) n`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`d:num`;`1,0`;`n:num`] PERIOD_RETURN_ADVANCE) THEN
  REWRITE_TAC[period_advance;FST;SND;ADD_CLAUSES]);;

let PERIOD_BLOCK_COEFFICIENTS = prove
 (`!d p. 1<d /\ period_returns d (0,1) p ==> ?a b.
     ITER p period_advance (1,0)=(1+d*a,d*b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[period_return_identity;period_coords;FST;SND;CONG] THEN
  SPEC_TAC(`ITER p period_advance (1,0)`,`x:num#num`) THEN REWRITE_TAC[FORALL_PAIR_THM;FST;SND;PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`u:num`;`v:num`] THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`u DIV d`;`v DIV d`] THEN
  MP_TAC(SPECL [`u:num`;`d:num`] DIVISION) THEN MP_TAC(SPECL [`v:num`;`d:num`] DIVISION) THEN
  ASM_SIMP_TAC[ARITH_RULE `1<d ==> ~(d=0)`;MOD_LT;MOD_0;MULT_SYM] THEN ARITH_TAC);;

let PERIOD_BLOCK_EXPANSION = prove
 (`!d p a b. ITER p period_advance (1,0)=(1+d*a,d*b) ==> !k. ?r s.
    ITER (p*k) period_advance (1,0)=(1+k*d*a+d*d*r,k*d*b+d*d*s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0`;`0`] THEN REWRITE_TAC[ITER;MULT_CLAUSES;ADD_CLAUSES];
    FIRST_X_ASSUM(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `s:num` ASSUME_TAC)) THEN
    REWRITE_TAC[ARITH_RULE `p*SUC k=p*k+p`;PERIOD_ORBIT_ADD] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`r+a*(k*a+d*r)+b*(k*b+d*s):num`;`s+b*(k*a+d*r)+(a+b)*(k*b+d*s):num`] THEN
    GEN_REWRITE_TAC LAND_CONV [period_linear_state] THEN ASM_REWRITE_TAC[period_seed_action;period_linear;FST;SND;PAIR_EQ] THEN
    REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING]);;

let PERIOD_SEED_BLOCK_RETURN_TEST = prove
 (`!d t n a b u v. 0<d /\ ITER n period_advance (1,0)=(1+d*a,d*b) ==>
    (period_returns (d*t) (u,v) n <=> t divides (u*a+v*b) /\ t divides (v*a+(u+v)*b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`u:num,v:num`;`n:num`] period_linear_state) THEN
  ASM_REWRITE_TAC[period_seed_action;period_linear;FST;SND] THEN DISCH_TAC THEN ASM_REWRITE_TAC[period_coords;FST;SND] THEN
  REWRITE_TAC[NUM_RING `u*(1+d*a)+v*(d*b)=u+d*(u*a+v*b)`;
              NUM_RING `v*(1+d*a)+(u+v)*(d*b)=v+d*(v*a+(u+v)*b)`] THEN
  ASM_SIMP_TAC[NUMBER_RULE `~(d=0) ==> ((x+d*y == x) (mod (d*t)) <=> t divides y)`;GSYM LT_NZ]);;

let PERIOD_BLOCK_RETURN_TEST = prove
 (`!d t p a b. 0<d /\ ITER p period_advance (1,0)=(1+d*a,d*b) ==>
     (period_returns (d*t) (0,1) p <=> t divides a /\ t divides b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`t:num`;`p:num`;`a:num`;`b:num`;`1`;`0`] PERIOD_SEED_BLOCK_RETURN_TEST) THEN
  ASM_REWRITE_TAC[period_return_identity;MULT_CLAUSES;ADD_CLAUSES]);;

let PERIOD_RETURN_LIFT = prove
 (`!d t p. 1<d /\ t divides d /\ period_returns d (0,1) p ==> period_returns (d*t) (0,1) (p*t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`p:num`] PERIOD_BLOCK_COEFFICIENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
  MP_TAC(SPECL [`d:num`;`p:num`;`a:num`;`b:num`] PERIOD_BLOCK_EXPANSION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `s:num` ASSUME_TAC) o SPEC `t:num`) THEN
  ASM_REWRITE_TAC[period_return_identity;period_coords;FST;SND] THEN
  UNDISCH_TAC `t divides d` THEN REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `h:num` SUBST1_TAC) THEN NUMBER_TAC);;

let period_lift_lower = prove
 (`!d t j. 1<d /\ 0<t ==> 1<d*t EXP j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (ARITH_RULE `1<d /\ d<=x ==> 1<x`) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `d=d*1`] THEN
  REWRITE_TAC[LE_MULT_LCANCEL;ARITH_RULE `1<=x <=> ~(x=0)`;EXP_EQ_0] THEN ASM_ARITH_TAC);;

let PERIOD_RETURN_LIFT_POWER = prove
 (`!d t p. 1<d /\ 0<t /\ t divides d /\ period_returns d (0,1) p ==> !j.
          period_returns (d*t EXP j) (0,1) (p*t EXP j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[EXP;MULT_CLAUSES];
    REWRITE_TAC[EXP;ARITH_RULE `a*t*b=(a*b)*t`] THEN MATCH_MP_TAC PERIOD_RETURN_LIFT THEN
    ASM_SIMP_TAC[period_lift_lower;DIVIDES_RMUL]]);;

let PERIOD_PERIOD_LIFT_BOUNDS = prove
 (`!d t p q. 1<d /\ t divides d /\ period_exact d (0,1) p /\ period_exact (d*t) (0,1) q
    ==> p divides q /\ q divides (p*t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[PERIOD_EXACT_MONO;DIVIDES_RMUL;DIVIDES_REFL];
    MP_TAC(SPECL [`d:num`;`t:num`;`p:num`] PERIOD_RETURN_LIFT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[period_exact]) THEN ASM_MESON_TAC[DIVIDES_REFL]]);;

let PERIOD_PRIME_PERIOD_LIFT = prove
 (`!d t p q. 1<d /\ prime t /\ t divides d /\ period_exact d (0,1) p /\ period_exact (d*t) (0,1) q
     ==> q=p \/ q=p*t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC period_prime_interval THEN
  MP_TAC(SPECL [`d:num`;`t:num`;`p:num`;`q:num`] PERIOD_PERIOD_LIFT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[period_exact]);;

let PERIOD_PRIME_LIFT_TEST = prove
 (`!d t p. 1<d /\ prime t /\ t divides d /\ period_exact d (0,1) p /\ ~period_returns (d*t) (0,1) p
          ==> period_exact (d*t) (0,1) (p*t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d*t:num`;`0,1`] period_exact_exists) THEN
  ASM_SIMP_TAC[LT_MULT;REWRITE_RULE[GSYM LT_NZ] PRIME_IMP_NZ;ARITH_RULE `1<d ==> 0<d`] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN MP_TAC(SPECL [`d:num`;`t:num`;`p:num`;`q:num`] PERIOD_PRIME_PERIOD_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[period_exact;DIVIDES_REFL]);;

let PERIOD_PRIME_LIFT_DECISION = prove
 (`!d t p. 1<d /\ prime t /\ t divides d /\ period_exact d (0,1) p ==> period_exact (d*t) (0,1)
      (if period_returns (d*t) (0,1) p then p else p*t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[PERIOD_PRIME_LIFT_TEST] THEN
  MP_TAC(SPECL [`d:num`;`d*t:num`;`0,1`;`p:num`] PERIOD_RETAINED_IFF) THEN
  ASM_SIMP_TAC[DIVIDES_RMUL;DIVIDES_REFL]);;

let period_exact_hits = prove
 (`!d x p. period_exact d x p ==> period_returns d x p`, MESON_TAC[period_exact;DIVIDES_REFL]);;

let PERIOD_DECIMAL_POWER_RETURN = prove
 (`!j. period_returns (1000*10 EXP j) (0,1) (1500*10 EXP j)`,
  MATCH_MP_TAC PERIOD_RETURN_LIFT_POWER THEN SIMP_TAC[ARITH;NUMBER_RULE `10 divides 1000`;
    MATCH_MP period_exact_hits PERIOD_PISANO_THOUSAND]);;

let PERIOD_DECIMAL_INDEX_REDUCTION = prove
 (`!n j. period_fib n MOD (1000*10 EXP j)=period_fib (n MOD (1500*10 EXP j)) MOD (1000*10 EXP j)`,
  MESON_TAC[PERIOD_FIB_PERIOD;PERIOD_DECIMAL_POWER_RETURN]);;

let PERIOD_SEED_LIFT_RETURN_EQUIVALENCE = prove
 (`!d t m n u v. 1<d /\ 0<t /\ (t*m) divides d /\ period_returns d (0,1) n ==>
     (period_returns ((d*t)*m) (u,v) (n*t) <=> period_returns (d*m) (u,v) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`n:num`] PERIOD_BLOCK_COEFFICIENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
  MP_TAC(SPECL [`d:num`;`n:num`;`a:num`;`b:num`] PERIOD_BLOCK_EXPANSION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `s:num` ASSUME_TAC) o SPEC `t:num`) THEN
  UNDISCH_TAC `(t*m) divides d` THEN REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `h:num`) THEN
  SUBGOAL_THEN `ITER (n*t) period_advance (1,0)=(1+(d*t)*(a+m*h*r),(d*t)*(b+m*h*s))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_RING;ALL_TAC] THEN
  UNDISCH_THEN `d=(t*m)*h` (K ALL_TAC) THEN
  SUBGOAL_THEN `0<d /\ 0<d*t` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LT_MULT;ARITH_RULE `1<d ==> 0<d`];ALL_TAC] THEN
  MP_TAC(MATCH_MP (SPECL [`d*t:num`;`m:num`;`n*t:num`;`a+m*h*r:num`;`b+m*h*s:num`;`u:num`;`v:num`] PERIOD_SEED_BLOCK_RETURN_TEST)
    (CONJ (ASSUME `0<d*t`) (ASSUME `ITER (n*t) period_advance (1,0)=(1+(d*t)*(a+m*h*r),(d*t)*(b+m*h*s))`))) THEN
  MP_TAC(MATCH_MP (SPECL [`d:num`;`m:num`;`n:num`;`a:num`;`b:num`;`u:num`;`v:num`] PERIOD_SEED_BLOCK_RETURN_TEST)
    (CONJ (ASSUME `0<d`) (ASSUME `ITER n period_advance (1,0)=(1+d*a,d*b)`))) THEN
  REWRITE_TAC[NUMBER_RULE `m divides i*(a+m*h*r)+j*(b+m*h*s) <=> m divides i*a+j*b`] THEN MESON_TAC[]);;

let PERIOD_LIFT_RETURN_EQUIVALENCE = prove
 (`!d t n. 1<d /\ 0<t /\ (t*t) divides d /\ period_returns d (0,1) n ==>
    (period_returns ((d*t)*t) (0,1) (n*t) <=> period_returns (d*t) (0,1) n)`,
  MESON_TAC[PERIOD_SEED_LIFT_RETURN_EQUIVALENCE]);;

let PERIOD_SEED_RETURN_TOWER = prove
 (`!d t m n u v. 1<d /\ 0<t /\ (t*m) divides d /\ period_returns d (0,1) n ==> !j.
    (period_returns ((d*t EXP j)*m) (u,v) (n*t EXP j) <=> period_returns (d*m) (u,v) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `t divides d` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS;DIVIDES_REFL;DIVIDES_RMUL];ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[EXP;MULT_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL [`d*t EXP j`;`t:num`;`m:num`;`n*t EXP j`;`u:num`;`v:num`] PERIOD_SEED_LIFT_RETURN_EQUIVALENCE) THEN
  ASM_SIMP_TAC[period_lift_lower;DIVIDES_RMUL;PERIOD_RETURN_LIFT_POWER;EXP;ARITH_RULE `a*t*b=(a*b)*t`]);;

let PERIOD_FULL_LIFT_STEP = prove
 (`!d t p. 1<d /\ 0<t /\ (t*t) divides d /\ period_exact d (0,1) p /\ period_exact (d*t) (0,1) (p*t)
     ==> period_exact ((d*t)*t) (0,1) ((p*t)*t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `period_returns ((d*t)*t) (0,1) ((p*t)*t)` ASSUME_TAC THENL
   [MATCH_MP_TAC PERIOD_RETURN_LIFT THEN ASM_SIMP_TAC[DIVIDES_LMUL;DIVIDES_REFL;period_exact_hits] THEN
    MP_TAC(SPECL [`d:num`;`t:num`;`1`] period_lift_lower) THEN ASM_REWRITE_TAC[EXP_1];ALL_TAC] THEN
  UNDISCH_TAC `period_exact d (0,1) p` THEN
  UNDISCH_TAC `period_exact (d*t) (0,1) (p*t)` THEN
  REWRITE_TAC[period_exact] THEN STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LT_MULT];ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `(p*t) divides n` MP_TAC THENL
     [MP_TAC(SPECL [`d*t:num`;`(d*t)*t:num`;`0,1`;`n:num`] PERIOD_RETURN_PROJECT) THEN
      ASM_SIMP_TAC[DIVIDES_RMUL;DIVIDES_REFL];ALL_TAC] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `period_returns ((d*t)*t) (0,1) ((p*k)*t)` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `(p*k)*t=(p*t)*k`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL [`d:num`;`t:num`;`p*k:num`] PERIOD_LIFT_RETURN_EQUIVALENCE) THEN
    ASM_SIMP_TAC[DIVIDES_RMUL;DIVIDES_REFL] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `w:num`) THEN EXISTS_TAC `w:num` THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(p*t)*k=(p*k)*t`] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `p*k=(p*t)*w`] THEN CONV_TAC NUM_RING;
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    UNDISCH_TAC `period_returns ((d*t)*t) (0,1) ((p*t)*t)` THEN REWRITE_TAC[period_returns] THEN
    MATCH_ACCEPT_TAC PERIOD_RETURN_MULTIPLE]);;

let PERIOD_FULL_LIFT_TOWER = prove
 (`!d t p. 1<d /\ 0<t /\ (t*t) divides d /\ period_exact d (0,1) p /\ period_exact (d*t) (0,1) (p*t)
    ==> !j. period_exact (d*t EXP j) (0,1) (p*t EXP j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. period_exact (d*t EXP j) (0,1) (p*t EXP j) /\
                    period_exact ((d*t EXP j)*t) (0,1) ((p*t EXP j)*t)` MP_TAC THENL [ALL_TAC;MESON_TAC[]] THEN
  INDUCT_TAC THENL [ASM_REWRITE_TAC[EXP;MULT_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL [`d*t EXP j`;`t:num`;`p*t EXP j`] PERIOD_FULL_LIFT_STEP) THEN
  ASM_SIMP_TAC[period_lift_lower;DIVIDES_RMUL;EXP;ARITH_RULE `a*t*b=(a*b)*t`]);;

(* Instantiate a certified full lift at two consecutive concrete moduli. *)
let period_tower_instance base step lifted =
  let d,_,p = period_exact_args base in
  let instance = CONV_RULE NUM_REDUCE_CONV (SPECL [d;step;p] PERIOD_FULL_LIFT_TOWER) in
  REWRITE_RULE[base;lifted] (CONV_RULE (DEPTH_CONV DIVIDES_CONV) instance);;

let period_power_family_tac initial base step lifted =
  INDUCT_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[initial];
    MP_TAC(SPEC `j:num` (period_tower_instance base step lifted)) THEN
    REWRITE_TAC[ARITH_RULE `SUC j+1=2+j`;EXP_ADD;EXP] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_ASSOC;NUM_RING `(a*x)*a=a EXP 2*x`] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]];;

let PERIOD_PISANO_TWO_POWERS = prove
 (`!j. period_exact (2 EXP (j+1)) (0,1) (3*2 EXP j)`,
  period_power_family_tac PERIOD_PISANO_TWO PERIOD_PISANO_FOUR `2` PERIOD_PISANO_EIGHT);;

let PERIOD_PISANO_THREE_POWERS = prove
 (`!j. period_exact (3 EXP (j+1)) (0,1) (8*3 EXP j)`,
  period_power_family_tac PERIOD_PISANO_THREE PERIOD_PISANO_NINE `3` PERIOD_PISANO_TWENTY_SEVEN);;

let PERIOD_PISANO_FIVE_POWERS = prove
 (`!j. period_exact (5 EXP (j+1)) (0,1) (20*5 EXP j)`,
  period_power_family_tac PERIOD_PISANO_FIVE PERIOD_PISANO_TWENTY_FIVE `5` PERIOD_PISANO_ONE_TWENTY_FIVE);;

let PERIOD_DECIMAL_POWER_EXACT = prove
 (`!j. period_exact (10 EXP (j+3)) (0,1) (1500*10 EXP j)`,
  GEN_TAC THEN GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o RAND_CONV o RAND_CONV) [ADD_SYM] THEN
  REWRITE_TAC[EXP_ADD;ARITH_RULE `10 EXP 3=1000`] THEN
  MATCH_ACCEPT_TAC(period_tower_instance PERIOD_PISANO_THOUSAND `10` PERIOD_PISANO_TEN_THOUSAND));;

let period_decimal_width = new_definition
 `period_decimal_width w=if w=0 then 1 else if w=1 then 60 else if w=2 then 300 else 1500*10 EXP (w-3)`;;

let PERIOD_DECIMAL_WIDTH_EXACT = prove
 (`!w. period_exact (10 EXP w) (0,1) (period_decimal_width w)`,
  GEN_TAC THEN REWRITE_TAC[period_decimal_width] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_1];
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PERIOD_PISANO_TEN];
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PERIOD_PISANO_HUNDRED];
    MP_TAC(SPEC `w-3` PERIOD_DECIMAL_POWER_EXACT) THEN ASM_SIMP_TAC[ARITH_RULE `~(w=0) /\ ~(w=1) /\ ~(w=2) ==> w-3+3=w`]]);;

let PERIOD_DECIMAL_DIGIT_SHIFT = prove
 (`!w s. ((!n. (period_fib(s+n) == period_fib n) (mod (10 EXP w))) <=> period_decimal_width w divides s)`,
  REWRITE_TAC[PERIOD_FIB_SEQUENCE_SHIFT_IFF] THEN MESON_TAC[PERIOD_DECIMAL_WIDTH_EXACT;period_exact]);;

let period_lucas_full_five = prove
 (`!a p. 0<a /\ 4 divides p /\ period_exact a (0,1) p ==> period_exact (5*a) (2,1) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`a:num`;`p:num`] PERIOD_LUCAS_FIVEFOLD_PERIOD_FORMULA) THEN
  ASM_SIMP_TAC[GSYM DIVIDES_LCM_RIGHT] THEN ASM_MESON_TAC[DIVIDES_LCM_RIGHT]);;

let PERIOD_LUCAS_FIVE_POWERS = prove
 (`!j. period_exact (5 EXP (j+1)) (2,1) (4*5 EXP j)`,
  INDUCT_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PERIOD_LUCAS_FIVE];ALL_TAC] THEN
  MP_TAC(SPECL [`5 EXP (j+1)`;`20*5 EXP j`] period_lucas_full_five) THEN
  SIMP_TAC[PERIOD_PISANO_FIVE_POWERS;LT_NZ;EXP_EQ_0;ARITH;DIVIDES_RMUL;NUMBER_RULE `4 divides 20`] THEN
  REWRITE_TAC[ARITH_RULE `SUC j+1=SUC(j+1)`;EXP;MULT_ASSOC;ARITH_RULE `4*5=20`]);;

let PERIOD_LUCAS_DECIMAL_POWER_EXACT = prove
 (`!j. period_exact (10 EXP (j+3)) (2,1) (300*10 EXP j)`,
  let base = period_lcm_rule PERIOD_PISANO_EIGHT PERIOD_PISANO_TWENTY_FIVE
  and lifted = period_lcm_rule (CONV_RULE NUM_REDUCE_CONV (SPEC `3` PERIOD_PISANO_TWO_POWERS)) PERIOD_PISANO_ONE_TWENTY_FIVE in
  GEN_TAC THEN MP_TAC(SPECL [`200*10 EXP j`;`300*10 EXP j`] period_lucas_full_five) THEN
  SIMP_TAC[period_tower_instance base `10` lifted;LT_NZ;MULT_EQ_0;EXP_EQ_0;ARITH;DIVIDES_RMUL;NUMBER_RULE `4 divides 300`] THEN
  REWRITE_TAC[EXP_ADD;ARITH_RULE `10 EXP 3=1000 /\ 5*(200*x)=1000*x`] THEN MESON_TAC[MULT_SYM]);;

let PERIOD_LUCAS_DECIMAL_WIDTH_EXACT = prove
 (`!j. period_exact (10 EXP (j+1)) (2,1) (period_decimal_width (j+1) DIV 5)`,
  GEN_TAC THEN ASM_CASES_TAC `j=0` THENL
   [ASM_REWRITE_TAC[period_decimal_width] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PERIOD_LUCAS_DECIMAL];ALL_TAC] THEN
  ASM_CASES_TAC `j=1` THENL
   [ASM_REWRITE_TAC[period_decimal_width] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(SPECL [`20`;`60`] period_lucas_full_five) THEN
    REWRITE_TAC[period_lcm_rule PERIOD_PISANO_FOUR PERIOD_PISANO_FIVE;NUMBER_RULE `4 divides 60`] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPEC `j-2` PERIOD_LUCAS_DECIMAL_POWER_EXACT) THEN
    ASM_SIMP_TAC[period_decimal_width;ARITH_RULE `~(j=0) /\ ~(j=1) ==> j-2+3=j+1 /\ ~(j+1=0) /\ ~(j+1=1) /\ ~(j+1=2) /\ (j+1)-3=j-2`;
                 ARITH_RULE `(1500*x) DIV 5=300*x`]]);;

let PERIOD_LUCAS_DECIMAL_SHIFT = prove
 (`!j s. ((!n. (FST(ITER (s+n) period_advance (2,1)) == FST(ITER n period_advance (2,1))) (mod (10 EXP (j+1)))) <=>
           (period_decimal_width (j+1) DIV 5) divides s)`,
  REWRITE_TAC[PERIOD_SEED_SEQUENCE_SHIFT_IFF] THEN MESON_TAC[period_exact;PERIOD_LUCAS_DECIMAL_WIDTH_EXACT]);;

(* HOL Light's factorization index also measures divisibility by powers of a composite base. *)
let PERIOD_POWER_DEPTH_TEST = prove
 (`!t q k. 1<t /\ 0<q ==> (t EXP k divides q <=> k<=index t q)`,
  REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN ARITH_TAC);;

let period_retention_cutoff = new_definition
 `period_retention_cutoff d t p = index t (period_fib_gcd p DIV d)`;;

let PERIOD_TOWER_RETENTION_TEST = prove
 (`!d t p j. 0<d /\ 1<t /\ period_exact d (0,1) p ==>
    (period_returns (d*t EXP j) (0,1) p <=> j<=period_retention_cutoff d t p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d divides period_fib_gcd p /\ 0<period_fib_gcd p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PERIOD_FIB_RETURN_GCD;period_exact_hits;PERIOD_FIB_GCD_POSITIVE;period_exact];ALL_TAC] THEN
  REWRITE_TAC[PERIOD_FIB_RETURN_GCD;period_retention_cutoff] THEN
  UNDISCH_THEN `d divides period_fib_gcd p` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT;DIVIDES_LMUL2_EQ;GSYM LT_NZ] THEN
  MATCH_MP_TAC PERIOD_POWER_DEPTH_TEST THEN ASM_MESON_TAC[LT_MULT]);;

let PERIOD_TOWER_PERIOD_FROM_CUTOFF = prove
 (`!d t p e j. 1<d /\ prime t /\ (t*t) divides d /\ period_exact d (0,1) p /\
      period_returns (d*t EXP e) (0,1) p /\ ~period_returns ((d*t EXP e)*t) (0,1) p ==>
      period_exact (d*t EXP j) (0,1) (p*t EXP (j-e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<t` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ;LT_NZ];ALL_TAC] THEN
  SUBGOAL_THEN `period_exact (d*t EXP e) (0,1) p` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num`;`d*t EXP e`;`0,1`;`p:num`] PERIOD_RETAINED_IFF) THEN
    ASM_SIMP_TAC[DIVIDES_RMUL;DIVIDES_REFL];ALL_TAC] THEN
  ASM_CASES_TAC `j<=e` THENL
   [ASM_SIMP_TAC[ARITH_RULE `j<=e ==> j-e=0`;EXP;MULT_CLAUSES] THEN
    MP_TAC(SPECL [`d:num`;`d*t EXP j`;`0,1`;`p:num`] PERIOD_RETAINED_IFF) THEN
    ASM_SIMP_TAC[DIVIDES_RMUL;DIVIDES_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC PERIOD_RETURN_PROJECT THEN EXISTS_TAC `d*t EXP e` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (NUMBER_RULE `a divides b ==> d*a divides d*b`) THEN ASM_SIMP_TAC[DIVIDES_EXP_LE_IMP];ALL_TAC] THEN
  SUBGOAL_THEN `1<d*t EXP e /\ (t*t) divides (d*t EXP e) /\ t divides (d*t EXP e)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[period_lift_lower;DIVIDES_RMUL] THEN ASM_MESON_TAC[DIVIDES_RMUL;DIVIDES_REFL;DIVIDES_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `period_exact ((d*t EXP e)*t) (0,1) (p*t)` ASSUME_TAC THENL
   [MATCH_MP_TAC PERIOD_PRIME_LIFT_TEST THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL [`d*t EXP e`;`t:num`;`p:num`] PERIOD_FULL_LIFT_TOWER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j-e`) THEN
  ASM_SIMP_TAC[GSYM MULT_ASSOC;GSYM EXP_ADD;ARITH_RULE `~(j<=e) ==> e+(j-e)=j`]);;

let PERIOD_RETENTION_CUTOFF_UNIQUE = prove
 (`!d t p e. 0<d /\ 1<t /\ period_exact d (0,1) p ==>
    ((period_returns (d*t EXP e) (0,1) p /\ ~period_returns (d*t EXP (e+1)) (0,1) p) <=>
      e=period_retention_cutoff d t p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_TOWER_RETENTION_TEST] THEN ARITH_TAC);;

let PERIOD_PRIME_TOWER_PERIOD = prove
 (`!d t p j. 1<d /\ prime t /\ (t*t) divides d /\ period_exact d (0,1) p ==>
     period_exact (d*t EXP j) (0,1) (p*t EXP (j-period_retention_cutoff d t p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC PERIOD_TOWER_PERIOD_FROM_CUTOFF THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`d:num`;`t:num`;`p:num`;`period_retention_cutoff d t p`] PERIOD_RETENTION_CUTOFF_UNIQUE) THEN
  ASM_SIMP_TAC[ARITH_RULE `1<d ==> 0<d`;MESON[PRIME_GE_2;ARITH_RULE `2<=t ==> 1<t`] `prime t ==> 1<t`;
     EXP_ADD;EXP_1;MULT_ASSOC]);;

let PERIOD_PRIME_POWER_TAIL = prove
 (`!t p j. prime t /\ period_exact (t*t) (0,1) p ==>
    period_exact (t EXP (j+2)) (0,1) (p*t EXP (j-period_retention_cutoff (t*t) t p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`t*t:num`;`t:num`;`p:num`;`j:num`] PERIOD_PRIME_TOWER_PERIOD) THEN
  SUBGOAL_THEN `1<t*t` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2;LT_MULT2;ARITH_RULE `1*1=1 /\ (2<=t ==> 1<t)`];ALL_TAC] THEN
  ASM_REWRITE_TAC[DIVIDES_REFL;EXP_ADD;ARITH_RULE `t EXP 2=t*t`] THEN MESON_TAC[MULT_SYM]);;

let PERIOD_DELAYED_DOUBLING_CERTIFICATE = prove
 (`period_fib_gcd 24=144 /\ period_retention_cutoff 12 2 24=2`,
  SUBGOAL_THEN `period_fib_gcd 24=144` ASSUME_TAC THENL
   [REWRITE_TAC[DIVISORS_EQ;GSYM PERIOD_FIB_RETURN_GCD;FIB_RETURN_24];ASM_REWRITE_TAC[period_retention_cutoff]] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC INDEX_UNIQUE THEN EXISTS_TAC `3` THEN
  CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let PERIOD_DELAYED_DOUBLING_EXAMPLE = prove
 (`!j. period_exact (12*2 EXP j) (0,1) (24*2 EXP (j-2))`,
  GEN_TAC THEN MP_TAC(SPECL [`12`;`2`;`24`;`j:num`] PERIOD_PRIME_TOWER_PERIOD) THEN
  REWRITE_TAC[PERIOD_PISANO_TWELVE;PERIOD_DELAYED_DOUBLING_CERTIFICATE;period_small_primes;ARITH;NUMBER_RULE `(2*2) divides 12`]);;

(* Odd return indices for coprime starting pairs. *)
let PERIOD_DIVISOR_COVER_PERIOD_TEST = prove
 (`!d p x cut. 0<d /\ 0<p /\ (!k. cut k ==> 0<k /\ k<p) /\
    (!r. r divides p /\ r<p ==> ?k. cut k /\ r divides k)
    ==> (period_exact d x p <=> period_returns d x p /\ (!k. cut k ==> ~period_returns d x k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`;`x:num#num`] period_exact_exists) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. period_returns d x n <=> r divides n` ASSUME_TAC THENL
   [ASM_MESON_TAC[period_exact]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `p:num=r` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[PERIOD_EXACT_UNIQUE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_MESON_TAC[DIVIDES_LE;LT_NZ;NOT_LT];
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_CASES_TAC `p:num=r` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN SUBGOAL_THEN `r<p` ASSUME_TAC THENL
     [MP_TAC(SPECL [`r:num`;`p:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `r:num` (ASSUME `!r. r divides p /\ r<p ==> ?k. cut k /\ r divides k`)) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let PERIOD_SEED_RETURN_DISPLACEMENTS = prove
 (`!d n a b. period_returns d (a,b) n <=>
    d divides (a*period_fib n+b*(period_fib(SUC n)-1)) /\
    d divides (b*period_fib n+(a+b)*(period_fib(SUC n)-1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`d:num`;`a:num,b:num`;`n:num`] PERIOD_RETURN_ADVANCE) THEN
  SUBGOAL_THEN `period_advance (a,b)=period_seed_action (a,b) (0,1)` SUBST1_TAC THENL
   [REWRITE_TAC[period_advance;period_seed_action;period_linear;PAIR_EQ;FST;SND;MULT_CLAUSES;ADD_CLAUSES]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [period_coords] THEN
  REWRITE_TAC[PERIOD_SEED_SUPERPOSITION;PERIOD_FIB_PAIR;period_seed_action;period_linear;FST;SND;MULT_CLAUSES;ADD_CLAUSES] THEN
  SUBGOAL_THEN `period_fib(SUC n)=1+(period_fib(SUC n)-1)` (fun th -> CONV_TAC (LAND_CONV (LAND_CONV (ONCE_DEPTH_CONV (REWR_CONV th))))) THENL
   [MP_TAC(SPEC `n:num` (CONJUNCT1 period_fib_growth)) THEN ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB;MULT_CLAUSES;NUMBER_RULE `(x+b+y == b) (mod d) <=> d divides (x+y)`]]);;

let period_odd_primitive_factor = new_definition
 (`period_odd_primitive_factor n=FST(ITER n period_advance (2,1)) DIV period_fib_gcd n`);;

let PERIOD_ODD_DISPLACEMENT_DETERMINANT = prove
 (`!k. let n=2*k+1 in let f=period_fib n in let c=period_fib(SUC n)-1 in
       f*(f+c)=c*c+FST(ITER n period_advance (2,1))`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;PERIOD_LUCAS_HALF_TRACE] THEN
  MP_TAC(SPEC `2*k+1` period_fib_coefficients) THEN
  REWRITE_TAC[EVEN_ADD;EVEN_MULT;ARITH_EVEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `u+v=1+((u+v)-1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `2*k+1` (CONJUNCT1 period_fib_growth)) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `2*(u+v)-v=2*u+v`] THEN
  ABBREV_TAC `c=(u+v)-1` THEN
  UNDISCH_TAC `v*v=u*(u+v)+1` THEN
  UNDISCH_TAC `u+v=1+c` THEN CONV_TAC NUM_RING);;

let PERIOD_ODD_PRIMITIVE_FACTOR_CLOSED = prove
 (`!k. period_odd_primitive_factor (2*k+1) =
    if 3 divides (2*k+1) then FST(ITER (2*k+1) period_advance (2,1)) DIV 2
    else FST(ITER (2*k+1) period_advance (2,1))`,
  GEN_TAC THEN REWRITE_TAC[period_odd_primitive_factor;PERIOD_ODD_RETURN_GCD] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[DIV_1]);;

let PERIOD_NINE_WITNESSES = prove
 (`period_exact 19 (1,5) 9 /\ period_exact 38 (1,24) 9`,
  CONJ_TAC THEN period_small_exact_tac);;

let period_odd_matrix_normalize = prove
 (`!f c l. 0<f /\ 0<l /\ f*(f+c)=c*c+l ==>
    ?u v h. let g=gcd(f,c) in 0<g /\ 0<h /\ gcd(u,v)=1 /\ f=g*u /\ c=g*v /\
      u*(u+v)=v*v+h /\ l=g*(g*h) /\ l DIV g=g*h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:num`;`c:num`] GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `g=gcd(f,c)` THEN REWRITE_TAC[COPRIME_GCD] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `0<g` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES;LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(g*g)*(u*(u+v))=(g*g)*(v*v)+l` ASSUME_TAC THENL
   [UNDISCH_TAC `f*(f+c)=c*c+l` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  SUBGOAL_THEN `v*v<u*(u+v)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`g*g:num`;`v*v:num`;`u*(u+v):num`] LT_MULT_LCANCEL) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `h=u*(u+v)-v*v` THEN
  SUBGOAL_THEN `u*(u+v)=v*v+h /\ 0<h` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `l=g*(g*h)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g*g)*(u*(u+v))=(g*g)*(v*v)+l` THEN
    ONCE_REWRITE_TAC[ASSUME `u*(u+v)=v*v+h`] THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:num`;`v:num`;`h:num`] THEN
  ASM_SIMP_TAC[DIV_MULT;GSYM LT_NZ;MULT_SYM]);;

let period_odd_matrix_data = prove
 (`!k. let n=2*k+1 in let g=period_fib_gcd n in
    ?u v h. 0<g /\ 0<h /\ gcd(u,v)=1 /\ period_fib n=g*u /\ period_fib(SUC n)-1=g*v /\
      u*(u+v)=v*v+h /\ FST(ITER n period_advance (2,1))=g*(g*h) /\ period_odd_primitive_factor n=g*h`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;period_odd_primitive_factor;period_fib_gcd] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF;LET_END_DEF] period_odd_matrix_normalize) THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[LET_DEF;LET_END_DEF] PERIOD_ODD_DISPLACEMENT_DETERMINANT)] THEN
  REWRITE_TAC[ARITH_RULE `2*k+1=SUC(2*k)`] THEN
  SIMP_TAC[CONJUNCT1 period_fib_growth;PERIOD_LUCAS_HALF_TRACE] THEN
  MP_TAC(SPECL [`SUC(2*k)`;`SUC(SUC(2*k))`] (CONJUNCT1(CONJUNCT2 period_fib_growth))) THEN
  MP_TAC(SPEC `SUC(2*k)` (CONJUNCT1 period_fib_growth)) THEN ARITH_TAC);;

let PERIOD_ODD_PRIMITIVE_FACTOR_PRODUCT = prove
 (`!k. period_fib_gcd(2*k+1)*period_odd_primitive_factor(2*k+1)=FST(ITER (2*k+1) period_advance (2,1))`,
  GEN_TAC THEN MP_TAC(SPEC `k:num` period_odd_matrix_data) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MESON_TAC[]);;

let period_primitive_matrix_upper = prove
 (`!d g u v h a b. gcd(a,b)=1 /\ u*(u+v)=v*v+h /\
    d divides (g*(u*a+v*b)) /\ d divides (g*(v*a+(u+v)*b)) ==> d divides (g*h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u+v)*(g*(u*a+v*b))=v*(g*(v*a+(u+v)*b))+(g*h)*a /\
    u*(g*(v*a+(u+v)*b))=v*(g*(u*a+v*b))+(g*h)*b` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `u*(u+v)=v*v+h` THEN CONV_TAC NUM_RING; ALL_TAC] THEN
  SUBGOAL_THEN `d divides ((g*h)*a) /\ d divides ((g*h)*b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_LMUL;NUMBER_RULE `d divides x /\ d divides (x+y) ==> d divides y`]; ALL_TAC] THEN
  MP_TAC(SPECL [`(g*h)*a:num`;`(g*h)*b:num`;`d:num`] DIVIDES_GCD) THEN
  ASM_REWRITE_TAC[GCD_LMUL;MULT_CLAUSES]);;

let period_primitive_matrix_witness = prove
 (`!g u v h. 0<g /\ 0<h /\ gcd(u,v)=1 /\ u*(u+v)=v*v+h ==>
    ?a b. gcd(a,b)=1 /\ (g*h) divides (g*(u*a+v*b)) /\ (g*h) divides (g*(v*a+(u+v)*b))`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `a=u+v` THEN ABBREV_TAC `b=(g*h)*a-v` THEN
  SUBGOAL_THEN `b+v=(g*h)*a` ASSUME_TAC THENL
   [SUBGOAL_THEN `1<=g*h` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_EQ_0;LT_NZ;ARITH_RULE `~(x=0) ==> 1<=x`]; ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`;`1`;`g*h:num`] LE_MULT_LCANCEL) THEN REWRITE_TAC[MULT_CLAUSES] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:num`;`b:num`] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `gcd(a,v)=1` ASSUME_TAC THENL [EXPAND_TAC "a" THEN ASM_REWRITE_TAC[NUMBER_RULE `gcd(u+v,v)=gcd(u,v)`]; ALL_TAC] THEN
    MATCH_MP_TAC(NUMBER_RULE `!v t. gcd(a,v)=1 /\ b+v=t*a ==> gcd(a,b)=1`) THEN
    MAP_EVERY EXISTS_TAC [`v:num`;`g*h:num`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `u*a=v*v+h` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN CONJ_TAC THENL
   [EXISTS_TAC `1+v*g*a`; EXISTS_TAC `g*a*a`] THEN
  UNDISCH_TAC `b+v=(g*h)*a` THEN UNDISCH_TAC `u*a=v*v+h` THEN CONV_TAC NUM_RING);;

let PERIOD_ODD_PRIMITIVE_RETURN_MODULI = prove
 (`!d k. (?a b. gcd(a,b)=1 /\ period_returns d (a,b) (2*k+1)) <=>
    d divides period_odd_primitive_factor(2*k+1)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `k:num` period_odd_matrix_data) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[PERIOD_SEED_RETURN_DISPLACEMENTS;
     NUM_RING `a*(g*u)+b*(g*v)=g*(u*a+v*b)`;
     NUM_RING `b*(g*u)+(a+b)*(g*v)=g*(v*a+(u+v)*b)`] THEN
  EQ_TAC THENL [ASM_MESON_TAC[period_primitive_matrix_upper];
    MP_TAC(SPECL [`period_fib_gcd(2*k+1)`;`u:num`;`v:num`;`h:num`] period_primitive_matrix_witness) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_TRANS]]);;

let PERIOD_ODD_PRIMITIVE_EXACT_MODULI = prove
 (`!d k. 0<d ==> ((?a b. gcd(a,b)=1 /\ period_exact d (a,b) (2*k+1)) <=>
    d divides period_odd_primitive_factor (2*k+1) /\
    (period_exact d (0,1) (2*k+1) \/ period_exact d (0,1) (2*(2*k+1))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM PERIOD_ODD_PRIMITIVE_RETURN_MODULI] THEN
  SUBGOAL_THEN `!a b. gcd(a,b)=1 ==> (period_exact d (a,b) (2*k+1) <=>
    period_returns d (a,b) (2*k+1) /\ (period_exact d (0,1) (2*k+1) \/ period_exact d (0,1) (2*(2*k+1))))` MP_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC PERIOD_PRIMITIVE_ODD_PERIOD_TEST THEN
    ASM_REWRITE_TAC[MOD_MULT_ADD] THEN CONV_TAC NUM_REDUCE_CONV; MESON_TAC[]]);;

let period_odd_lucas_growth = prove
 (`!k. 2*FST(ITER (2*k+1) period_advance (2,1)) < FST(ITER (2*SUC k+1) period_advance (2,1))`,
  SUBGOAL_THEN `!n. 0<FST(ITER (SUC n) period_advance (2,1)) /\
    FST(ITER (SUC n) period_advance (2,1))<SND(ITER (SUC n) period_advance (2,1))` ASSUME_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ITER;period_advance;FST;SND] THEN ARITH_TAC;
     POP_ASSUM MP_TAC THEN GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [ITER] THEN
     REWRITE_TAC[period_advance;FST;SND] THEN ARITH_TAC]; ALL_TAC] THEN
  GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `2*k`) THEN
  REWRITE_TAC[ARITH_RULE `2*SUC k+1=SUC(SUC(SUC(2*k)))`;ARITH_RULE `2*k+1=SUC(2*k)`;
              ITER;period_advance;FST;SND] THEN ARITH_TAC);;

let PERIOD_ODD_PRIMITIVE_FACTOR_INCREASING = prove
 (`!i j. i<j ==> period_odd_primitive_factor(2*i+1)<period_odd_primitive_factor(2*j+1)`,
  MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN CONJ_TAC THENL [MESON_TAC[LT_TRANS]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN MP_TAC(SPEC `n:num` period_odd_lucas_growth) THEN
  MP_TAC(SPEC `n:num` PERIOD_ODD_PRIMITIVE_FACTOR_PRODUCT) THEN
  MP_TAC(SPEC `SUC n` PERIOD_ODD_PRIMITIVE_FACTOR_PRODUCT) THEN
  REWRITE_TAC[PERIOD_ODD_RETURN_GCD] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ARITH_TAC);;

let period_odd_factor_positive = prove
 (`!k. 0<period_odd_primitive_factor (2*k+1)`,
  GEN_TAC THEN MP_TAC(SPEC `k:num` period_odd_matrix_data) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[LT_NZ;MULT_EQ_0] THEN ASM_ARITH_TAC);;

let PERIOD_ODD_MAXIMUM_EXACT_PERIOD = prove
 (`!k. let d=period_odd_primitive_factor(2*k+1) in
       0<d /\ ?a b. gcd(a,b)=1 /\ period_exact d (a,b) (2*k+1)`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;period_odd_factor_positive] THEN
  ABBREV_TAC `d=period_odd_primitive_factor (2*k+1)` THEN
  MP_TAC(SPECL [`d:num`;`k:num`] PERIOD_ODD_PRIMITIVE_RETURN_MODULI) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:num`;`b:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`d:num`;`a:num,b:num`] period_exact_exists) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[period_odd_factor_positive]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` ASSUME_TAC) THEN
  SUBGOAL_THEN `p divides (2*k+1)` ASSUME_TAC THENL [ASM_MESON_TAC[period_exact]; ALL_TAC] THEN
  SUBGOAL_THEN `p=2*(p DIV 2)+1` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(2 divides (2*k+1))` ASSUME_TAC THENL
     [REWRITE_TAC[DIVIDES_MOD;MOD_MULT_ADD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `~(2 divides p)` MP_TAC THENL [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`;`2`] DIVISION) THEN REWRITE_TAC[DIVIDES_MOD;ARITH] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d divides period_odd_primitive_factor(2*(p DIV 2)+1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM PERIOD_ODD_PRIMITIVE_RETURN_MODULI] THEN MAP_EVERY EXISTS_TAC [`a:num`;`b:num`] THEN
    ASM_MESON_TAC[period_exact;DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `p=2*k+1` (fun th -> ASM_MESON_TAC[th]) THEN
  MP_TAC(SPECL [`p:num`;`2*k+1`] DIVIDES_LE) THEN
  MP_TAC(SPECL [`d:num`;`period_odd_primitive_factor(2*(p DIV 2)+1)`] DIVIDES_LE) THEN
  MP_TAC(SPECL [`p DIV 2`;`k:num`] PERIOD_ODD_PRIMITIVE_FACTOR_INCREASING) THEN
  MP_TAC(SPEC `p DIV 2` period_odd_factor_positive) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let period_seed_allowed = prove
 (`!d a b p. period_exact d (a,b) p ==> p=1 \/ 3<=p`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`a:num`;`b:num`] PERIOD_NO_SEED_PERIOD_TWO) THEN
  SUBGOAL_THEN `0<p` ASSUME_TAC THENL [ASM_MESON_TAC[period_exact]; ALL_TAC] THEN
  ASM_CASES_TAC `p=2` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `0<p /\ ~(p=2) ==> p=1 \/ 3<=p`]);;

let PERIOD_PRIMITIVE_PERIOD_SPECTRUM = prove
 (`!p. (?d a b. 0<d /\ gcd(a,b)=1 /\ period_exact d (a,b) p) <=> p=1 \/ 3<=p`,
  GEN_TAC THEN EQ_TAC THENL [MESON_TAC[period_seed_allowed]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `2 divides p` THENL
   [SUBGOAL_THEN `4<=p` ASSUME_TAC THENL
     [ASM_CASES_TAC `p=1` THENL [ASM_MESON_TAC[prove(`~(2 divides 1)`,REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV)]; ALL_TAC] THEN
      ASM_CASES_TAC `p=3` THENL [ASM_MESON_TAC[prove(`~(2 divides 3)`,REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV)]; ASM_ARITH_TAC]; ALL_TAC] THEN
    MP_TAC(SPEC `p:num` PERIOD_LUCAS_PERIOD_SPECTRUM) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[NUMBER_RULE `gcd(2,1)=1`];
    MP_TAC(SPEC `p DIV 2` PERIOD_ODD_MAXIMUM_EXACT_PERIOD) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    SUBGOAL_THEN `2*(p DIV 2)+1=p` SUBST1_TAC THENL
     [UNDISCH_TAC `~(2 divides p)` THEN REWRITE_TAC[DIVIDES_MOD] THEN
      MP_TAC(SPECL [`p:num`;`2`] DIVISION) THEN REWRITE_TAC[ARITH] THEN ARITH_TAC; MESON_TAC[]]]);;

let PERIOD_ALL_SEED_PERIOD_SPECTRUM = prove
 (`!p. (?d a b. 0<d /\ period_exact d (a,b) p) <=> p=1 \/ 3<=p`,
  MESON_TAC[PERIOD_PRIMITIVE_PERIOD_SPECTRUM;period_seed_allowed]);;

let PERIOD_PRIMITIVE_PERIOD_NINE_MODULI = prove
 (`!d. 0<d ==> ((?a b. gcd(a,b)=1 /\ period_exact d (a,b) 9) <=> d=19 \/ d=38)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:num`;`4`] PERIOD_ODD_PRIMITIVE_EXACT_MODULI) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `period_odd_primitive_factor 9=38` SUBST1_TAC THENL
   [MP_TAC(SPEC `4` PERIOD_ODD_PRIMITIVE_FACTOR_CLOSED) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIVIDES_MOD;period_iter_compute 9 `2,1`;FST] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `d divides 38 ==> d=1 \/ d=2 \/ d=19 \/ d=38` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `d divides 38`)) THEN
    MP_TAC(SPEC `d:num` (prove(`!t. t<39 ==> (t divides 38 <=> t=1 \/ t=2 \/ t=19 \/ t=38)`,
      CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV))) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_MESON_TAC[PERIOD_EXACT_UNIQUE;PERIOD_PISANO_TWO;
      prove(`period_exact 1 (0,1) 1`,REWRITE_TAC[PERIOD_SEED_ONE_IFF;DIVIDES_1]);
      ARITH_RULE `~(1=9) /\ ~(1=18) /\ ~(3=9) /\ ~(3=18)`];
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[DIVIDES_REFL;NUMBER_RULE `19 divides 38`] THEN
    DISJ2_TAC THEN period_small_exact_tac]);;

(* Count over 1..d, a complete set of residues even when the interval is shifted. *)
let period_grid_sum = new_definition
 (`period_grid_sum d (f:num->num->num)=nsum (1..d) (\b. nsum (1..d) (\a. f a b))`);;

let period_return_population = new_definition
 (`period_return_population d n=period_grid_sum d (\a b. if period_returns d (a,b) n then 1 else 0)`);;

let period_exact_population = new_definition
 (`period_exact_population d n=period_grid_sum d (\a b. if period_exact d (a,b) n then 1 else 0)`);;

let period_quotient_increment = prove
 (`!q n. 0<q ==> SUC n DIV q=n DIV q+(if q divides SUC n then 1 else 0)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`n:num`;`q:num`] DIVISION) THEN
  ASM_REWRITE_TAC[GSYM LT_NZ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `SUC(n MOD q)=q` THENL
   [MP_TAC(SPECL [`SUC n`;`q:num`;`SUC(n DIV q)`;`0`] DIVMOD_UNIQ) THEN
    ANTS_TAC THENL [REWRITE_TAC[MULT;ADD_CLAUSES] THEN ASM_ARITH_TAC; SIMP_TAC[DIVIDES_MOD;ADD1]];
    MP_TAC(SPECL [`SUC n`;`q:num`;`n DIV q`;`SUC(n MOD q)`] DIVMOD_UNIQ) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[DIVIDES_MOD;NOT_SUC;ADD_CLAUSES]]]);;

let period_quotient_telescope = prove
 (`!q t n. 0<q ==> nsum (1..n) (\a. if q divides (t+a) then 1 else 0)+t DIV q=(t+n) DIV q`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NSUM_CLAUSES_NUMSEG;ARITH;ADD_CLAUSES;ARITH_RULE `1<=SUC n`] THEN
  MP_TAC(SPECL [`q:num`;`t+n:num`] period_quotient_increment) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PERIOD_SHIFTED_MULTIPLE_COUNT = prove
 (`!d s t. 0<d ==> nsum (1..d) (\a. if d divides (s*(t+a)) then 1 else 0)=gcd(d,s)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[period_cancel_stride] THEN
  ABBREV_TAC `g=gcd(d,s)` THEN ABBREV_TAC `q=d DIV g` THEN
  SUBGOAL_THEN `q*g=d` ASSUME_TAC THENL [ASM_MESON_TAC[GCD;DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `0<q` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES;LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`;`t:num`;`d:num`] period_quotient_telescope) THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `(t+d) DIV q=t DIV q+g` (fun th -> REWRITE_TAC[th] THEN ARITH_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [GSYM(ASSUME `q*g=d`)] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD;GSYM LT_NZ]);;

let PERIOD_SHIFTED_GRID_POPULATION = prove
 (`!d s u shift. 0<d ==> period_grid_sum d
     (\a b. if d divides (s*(shift b+a)) /\ d divides (u*b) then 1 else 0)=gcd(d,s)*gcd(d,u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[period_grid_sum] THEN
  SUBGOAL_THEN `!b. nsum (1..d) (\a. if d divides (s*(shift b+a)) /\ d divides (u*b) then 1 else 0)=
                       gcd(d,s)*(if d divides (u*b) then 1 else 0)` (fun th -> REWRITE_TAC[th;NSUM_LMUL]) THENL
   [GEN_TAC THEN ASM_CASES_TAC `d divides (u*b)` THEN ASM_SIMP_TAC[PERIOD_SHIFTED_MULTIPLE_COUNT;NSUM_0;MULT_CLAUSES];
    MP_TAC(SPECL [`d:num`;`u:num`;`0`] PERIOD_SHIFTED_MULTIPLE_COUNT) THEN ASM_SIMP_TAC[ADD_CLAUSES]]);;

let PERIOD_RETURN_POPULATION_FOUR_PLUS_TWO = prove
 (`!d k. 0<d ==> period_return_population d (2*(2*k+1))=gcd(d,FST(ITER (2*k+1) period_advance (2,1))) EXP 2`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`FST(ITER (2*k+1) period_advance (2,1))`;
    `FST(ITER (2*k+1) period_advance (2,1))`;`\b:num. 0`] PERIOD_SHIFTED_GRID_POPULATION) THEN
  ASM_REWRITE_TAC[period_return_population;PERIOD_SEED_RETURN_FOUR_PLUS_TWO;GSYM GCD_LMUL;DIVIDES_GCD;ADD_CLAUSES;EXP_2]);;

let PERIOD_RETURN_POPULATION_FOUR_MUL = prove
 (`!d k. 0<d ==> period_return_population d (2*(2*k))=gcd(d,period_fib(2*k))*gcd(d,5*period_fib(2*k))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`period_fib(2*k)`;`5*period_fib(2*k)`;`\b:num. 3*b`] PERIOD_SHIFTED_GRID_POPULATION) THEN
  ASM_REWRITE_TAC[period_return_population;PERIOD_SEED_RETURN_FOUR_MUL;period_seed_weight;GSYM GCD_LMUL;DIVIDES_GCD;
    ARITH_RULE `a+3*b=3*b+a`;NUM_RING `s*(5*b)=(5*s)*b`]);;

let PERIOD_RETURN_POPULATION_TWENTY_FOUR = prove
 (`!d. 0<d ==> period_return_population d 24=gcd(d,144)*gcd(d,720)`,
  GEN_TAC THEN MP_TAC(SPECL [`d:num`;`6`] PERIOD_RETURN_POPULATION_FOUR_MUL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV period_fib_value_conv) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let period_grid_add = prove
 (`!d f g. period_grid_sum d f+period_grid_sum d g=period_grid_sum d (\a b. f a b+g a b)`,
  REWRITE_TAC[period_grid_sum;NSUM_ADD_NUMSEG]);;

let PERIOD_EXACT_POPULATION_TWENTY_FOUR_BALANCE = prove
 (`!d. 0<d ==> period_exact_population d 24+period_return_population d 12+period_return_population d 8=
                 period_return_population d 24+period_return_population d 4`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[period_exact_population;period_return_population;period_grid_add] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`x:num`;`y:num`] THEN
  let common m n = CONV_RULE (DEPTH_CONV GCD_CONV)
    (SPECL [`d:num`;`x:num,y:num`;mk_small_numeral m;mk_small_numeral n] PERIOD_RETURNS_GCD_INDEX) in
  MP_TAC(common 12 8) THEN MP_TAC(common 12 24) THEN MP_TAC(common 8 24) THEN
  REWRITE_TAC[PERIOD_EXACT_24_SEED_TEST] THEN
  MAP_EVERY ASM_CASES_TAC [`period_returns d (x,y) 12`;`period_returns d (x,y) 8`;
    `period_returns d (x,y) 24`;`period_returns d (x,y) 4`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let PERIOD_EXACT_POPULATION_TWENTY_FOUR = prove
 (`!d. 0<d ==> period_exact_population d 24 =
     (gcd(d,144)*gcd(d,720)+gcd(d,5))-(gcd(d,8)*gcd(d,40)+gcd(d,3)*gcd(d,15))`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `d:num` PERIOD_EXACT_POPULATION_TWENTY_FOUR_BALANCE) THEN
  let pop k = CONV_RULE (DEPTH_CONV period_fib_value_conv THENC NUM_REDUCE_CONV)
    (CONV_RULE NUM_REDUCE_CONV (SPECL [`d:num`;mk_small_numeral k] PERIOD_RETURN_POPULATION_FOUR_MUL)) in
  ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_TWENTY_FOUR;pop 1;pop 2;pop 3;GCD_1;MULT_CLAUSES] THEN ARITH_TAC);;

let PERIOD_POPULATION_MOD_TWENTY_FOUR = prove
 (`period_return_population 24 24=576 /\ period_exact_population 24 24=504`,
  SIMP_TAC[PERIOD_RETURN_POPULATION_TWENTY_FOUR;PERIOD_EXACT_POPULATION_TWENTY_FOUR;ARITH] THEN
  CONV_TAC(DEPTH_CONV GCD_CONV THENC NUM_REDUCE_CONV));;

let PERIOD_ODD_MAXIMUM_SEED_TEST = prove
 (`!k a b d. 0<d /\ gcd(a,b)=1 /\ period_returns (period_odd_primitive_factor(2*k+1)) (a,b) (2*k+1)
    ==> (period_exact d (a,b) (2*k+1) <=> ?u v. gcd(u,v)=1 /\ period_exact d (u,v) (2*k+1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o EQ_MP (MATCH_MP (SPECL [`d:num`;`k:num`] PERIOD_ODD_PRIMITIVE_EXACT_MODULI) (ASSUME `0<d`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "reference")) THEN
  MATCH_MP_TAC (snd(EQ_IMP_RULE(MATCH_MP (SPECL [`d:num`;`a:num`;`b:num`;`2*k+1`] PERIOD_PRIMITIVE_ODD_PERIOD_TEST)
    (end_itlist CONJ [ASSUME `0<d`; ASSUME `gcd(a,b)=1`;
      prove(`(2*k+1) MOD 2=1`,REWRITE_TAC[MOD_MULT_ADD] THEN CONV_TAC NUM_REDUCE_CONV)])))) THEN
  CONJ_TAC THENL [MATCH_MP_TAC(SPECL [`d:num`;`period_odd_primitive_factor(2*k+1)`;`a:num,b:num`;`2*k+1`] PERIOD_RETURN_PROJECT) THEN ASM_REWRITE_TAC[];
    USE_THEN "reference" ACCEPT_TAC]);;

let PERIOD_ODD_UNIVERSAL_SEED = prove
 (`!k. ?a b. gcd(a,b)=1 /\ !d. 0<d ==> (period_exact d (a,b) (2*k+1) <=>
           ?u v. gcd(u,v)=1 /\ period_exact d (u,v) (2*k+1))`,
  GEN_TAC THEN MP_TAC(SPECL [`period_odd_primitive_factor(2*k+1)`;`k:num`] PERIOD_ODD_PRIMITIVE_RETURN_MODULI) THEN
  REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:num`;`b:num`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PERIOD_ODD_MAXIMUM_SEED_TEST]);;

let PERIOD_COPRIME_ROW_COEFFICIENTS = prove
 (`!u v m. 0<u /\ 0<m /\ gcd(u,v)=1 ==> ?x y l. x*u+y*v=1+m*l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`u:num`;`v:num`] BEZOUT_GCD_STRONG) THEN
  ASM_REWRITE_TAC[GSYM LT_NZ] THEN DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_TAC `t:num`)) THEN
  SUBGOAL_THEN `?n. m=SUC n` (X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL [EXISTS_TAC `m-1` THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:num`;`n*t:num`;`t*v:num`] THEN
  UNDISCH_TAC `u*x=v*t+1` THEN REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING);;

let period_row_strip = prove
 (`!d n m z. n+m=z /\ d divides m /\ d divides z ==> d divides n`,
  MESON_TAC[DIVIDES_ADD_REVL]);;

let PERIOD_DISPLACEMENT_ROW_REDUCTION = prove
 (`!d g u v h x y l a b. u*(u+v)=v*v+h /\ x*u+y*v=1+h*l ==>
    ((d divides g*(u*a+v*b) /\ d divides g*(v*a+(u+v)*b)) <=>
     (d divides g*((x*v+y*(u+v))*b+a) /\ d divides (g*h)*b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC [`aa=g*(u*a+v*b)`;`bb=g*(v*a+(u+v)*b)`;`cc=g*((x*v+y*(u+v))*b+a)`;`dd=(g*h)*b`;`ww=(g*h)*a`] THEN
  SUBGOAL_THEN `ww+v*bb=(u+v)*aa /\ dd+v*aa=u*bb /\ cc+l*ww=x*aa+y*bb /\
    aa+(v*l+y)*dd=u*cc /\ bb+((u+v)*l)*dd=v*cc+x*dd` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["aa";"bb";"cc";"dd";"ww"] THEN
    UNDISCH_TAC `x*u+y*v=1+h*l` THEN UNDISCH_TAC `u*(u+v)=v*v+h` THEN CONV_TAC NUM_RING;ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `d divides ww` ASSUME_TAC THENL
     [MATCH_MP_TAC period_row_strip THEN MAP_EVERY EXISTS_TAC [`v*bb:num`;`(u+v)*aa:num`] THEN ASM_SIMP_TAC[DIVIDES_LMUL];ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC period_row_strip THENL
     [MAP_EVERY EXISTS_TAC [`l*ww:num`;`x*aa+y*bb:num`];MAP_EVERY EXISTS_TAC [`v*aa:num`;`u*bb:num`]] THEN ASM_SIMP_TAC[DIVIDES_LMUL;DIVIDES_ADD];
    CONJ_TAC THEN MATCH_MP_TAC period_row_strip THENL
     [MAP_EVERY EXISTS_TAC [`(v*l+y)*dd:num`;`u*cc:num`];MAP_EVERY EXISTS_TAC [`((u+v)*l)*dd:num`;`v*cc+x*dd:num`]] THEN ASM_SIMP_TAC[DIVIDES_LMUL;DIVIDES_ADD]]);;

let PERIOD_ODD_RETURN_GRID_TEST = prove
 (`!k. ?s. !d a b. period_returns d (a,b) (2*k+1) <=>
    d divides period_fib_gcd (2*k+1)*(s*b+a) /\ d divides period_odd_primitive_factor (2*k+1)*b`,
  GEN_TAC THEN MP_TAC(SPEC `k:num` period_odd_matrix_data) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `0<u` ASSUME_TAC THENL
   [ASM_CASES_TAC `u=0` THENL [UNDISCH_TAC `u*(u+v)=v*v+h` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;ASM_ARITH_TAC];ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`;`v:num`;`h:num`] PERIOD_COPRIME_ROW_COEFFICIENTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` (X_CHOOSE_THEN `y:num` (X_CHOOSE_TAC `l:num`))) THEN
  EXISTS_TAC `x*v+y*(u+v):num` THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`d:num`;`period_fib_gcd(2*k+1)`;`u:num`;`v:num`;`h:num`;`x:num`;`y:num`;`l:num`;`a:num`;`b:num`] PERIOD_DISPLACEMENT_ROW_REDUCTION) THEN
  ASM_REWRITE_TAC[PERIOD_SEED_RETURN_DISPLACEMENTS;NUM_RING `a*(g*u)+b*(g*v)=g*(u*a+v*b)`;
    NUM_RING `b*(g*u)+(a+b)*(g*v)=g*(v*a+(u+v)*b)`]);;

let PERIOD_RETURN_POPULATION_ODD = prove
 (`!d k. 0<d ==> period_return_population d (2*k+1)=gcd(d,period_fib_gcd(2*k+1))*gcd(d,period_odd_primitive_factor(2*k+1))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `k:num` PERIOD_ODD_RETURN_GRID_TEST) THEN DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
  MP_TAC(SPECL [`d:num`;`period_fib_gcd(2*k+1)`;`period_odd_primitive_factor(2*k+1)`;`\b:num. s*b`] PERIOD_SHIFTED_GRID_POPULATION) THEN
  ASM_REWRITE_TAC[period_return_population]);;

let period_fixed_pair_count = new_definition
 `period_fixed_pair_count d n =
    if n MOD 2 = 1 then gcd(d,period_fib_gcd n)*gcd(d,period_odd_primitive_factor n)
    else if (n DIV 2) MOD 2 = 1 then gcd(d,FST(ITER (n DIV 2) period_advance (2,1))) EXP 2
    else gcd(d,period_fib(n DIV 2))*gcd(d,5*period_fib(n DIV 2))`;;

let PERIOD_RETURN_POPULATION_FORMULA = prove
 (`!d n. 0<d ==> period_return_population d n=period_fixed_pair_count d n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[period_fixed_pair_count] THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL [`d:num`;`n DIV 2`] PERIOD_RETURN_POPULATION_ODD) THEN
    SUBGOAL_THEN `2*(n DIV 2)+1=n` SUBST1_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `2*(n DIV 2)=n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    COND_CASES_TAC THENL
     [MP_TAC(SPECL [`d:num`;`(n DIV 2) DIV 2`] PERIOD_RETURN_POPULATION_FOUR_PLUS_TWO) THEN
      SUBGOAL_THEN `2*((n DIV 2) DIV 2)+1=n DIV 2` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]];
      MP_TAC(SPECL [`d:num`;`(n DIV 2) DIV 2`] PERIOD_RETURN_POPULATION_FOUR_MUL) THEN
      SUBGOAL_THEN `2*((n DIV 2) DIV 2)=n DIV 2` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]]]]);;

let period_excluded_population = new_definition
 `period_excluded_population d n ks = period_grid_sum d (\a b.
    if period_returns d (a,b) n /\ (!j. MEM j ks ==> ~period_returns d (a,b) j) then 1 else 0)`;;

let period_exclusion_count = new_recursive_definition list_RECURSION
 `(!d n. period_exclusion_count [] d n = period_fixed_pair_count d n) /\
  (!k ks d n. period_exclusion_count (CONS k ks) d n =
    period_exclusion_count ks d n - period_exclusion_count ks d (gcd(n,k)))`;;

let PERIOD_RETURN_EXCLUSION_BALANCE = prove
 (`!d n k ks. 0<d ==> period_excluded_population d n (CONS k ks) +
    period_excluded_population d (gcd(n,k)) ks = period_excluded_population d n ks`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[period_excluded_population;period_grid_add] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`a:num`;`b:num`] THEN
  REWRITE_TAC[PERIOD_RETURNS_GCD_INDEX;MEM;
    MESON[] `(!j. (j=k \/ P j) ==> ~Q j) <=> ~Q k /\ (!j. P j ==> ~Q j)`] THEN
  MAP_EVERY ASM_CASES_TAC [`period_returns d (a,b) n`;`period_returns d (a,b) k`;
    `!j. MEM j ks ==> ~period_returns d (a,b) j`] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let PERIOD_RETURN_EXCLUSION_COUNT = prove
 (`!ks d n. 0<d ==> period_exclusion_count ks d n = period_excluded_population d n ks`,
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[period_exclusion_count;GSYM PERIOD_RETURN_POPULATION_FORMULA;period_excluded_population;MEM;period_return_population];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[period_exclusion_count] THEN
    MP_TAC(SPECL [`d:num`;`n:num`;`h:num`;`t:num list`] PERIOD_RETURN_EXCLUSION_BALANCE) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let PERIOD_EXACT_POPULATION_SIEVE = prove
 (`!d n ks. 0<d /\ 0<n /\ (!k. MEM k ks <=> ?t. prime t /\ n=k*t) ==>
    period_exact_population d n=period_exclusion_count ks d n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_RETURN_EXCLUSION_COUNT;period_exact_population;period_excluded_population] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[period_prime_tests] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]);;

let period_population_factors = new_definition
 `period_population_factors n =
    if n MOD 2=1 then (period_fib_gcd n,period_odd_primitive_factor n)
    else if (n DIV 2) MOD 2=1 then
      let l=FST(ITER (n DIV 2) period_advance (2,1)) in (l,l)
    else (period_fib(n DIV 2),5*period_fib(n DIV 2))`;;

let PERIOD_RETURN_POPULATION_FACTORS = prove
 (`!d n. 0<d ==> period_return_population d n =
    gcd(d,FST(period_population_factors n))*gcd(d,SND(period_population_factors n))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FORMULA;period_fixed_pair_count;period_population_factors] THEN
  ASM_CASES_TAC `n MOD 2=1` THEN ASM_CASES_TAC `(n DIV 2) MOD 2=1` THEN ASM_REWRITE_TAC[FST;SND;LET_DEF;LET_END_DEF;EXP_2]);;

let PERIOD_GCD_MODULUS_LIFT = prove
 (`!d s t. 0<d ==> gcd(d*t,s)=gcd(d,s)*gcd(t,s DIV gcd(d,s))`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `g=gcd(d,s)` THEN
  SUBGOAL_THEN `~(g=0)` ASSUME_TAC THENL [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[GCD_ZERO] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `?a b. d=a*g /\ s=b*g /\ coprime(a,b)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[GCD_COPRIME_EXISTS];ALL_TAC] THEN
  SUBGOAL_THEN `s DIV g=b` SUBST1_TAC THENL
   [SUBGOAL_THEN `s=g*b` SUBST1_TAC THENL [ASM_MESON_TAC[MULT_SYM];ASM_SIMP_TAC[DIV_MULT]];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `gcd((a*t)*g,b*g)` THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [UNDISCH_TAC `d=a*g` THEN CONV_TAC NUM_RING;ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[GCD_RMUL;GCD_MUL_COPRIME]]);;

let PERIOD_RETURN_POPULATION_LIFT = prove
 (`!d t n. 0<d /\ 0<t ==> period_return_population (d*t) n=period_return_population d n*
    (gcd(t,FST(period_population_factors n) DIV gcd(d,FST(period_population_factors n)))*
     gcd(t,SND(period_population_factors n) DIV gcd(d,SND(period_population_factors n))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FACTORS;LT_MULT;PERIOD_GCD_MODULUS_LIFT] THEN
  CONV_TAC NUM_RING);;

let PERIOD_RETURN_POPULATION_COPRIME_PRODUCT = prove
 (`!d t n. 0<d /\ 0<t /\ coprime(d,t) ==> period_return_population (d*t) n=
    period_return_population d n*period_return_population t n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FACTORS;LT_MULT;GCD_MUL_COPRIME] THEN
  CONV_TAC NUM_RING);;

let PERIOD_RETURN_POPULATION_PRIME_MULTIPLIER = prove
 (`!d p n. 0<d /\ prime p ==>
    period_return_population (d*p) n=period_return_population d n \/
    period_return_population (d*p) n=period_return_population d n*p \/
    period_return_population (d*p) n=period_return_population d n*p EXP 2`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `0<p` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=p ==> 0<p`];ALL_TAC] THEN
  ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_LIFT] THEN
  SUBGOAL_THEN `!x. gcd(p,x)=1 \/ gcd(p,x)=p` ASSUME_TAC THENL
   [ASM_MESON_TAC[prime;GCD];ALL_TAC] THEN
  ABBREV_TAC `x=FST(period_population_factors n) DIV gcd(d,FST(period_population_factors n))` THEN
  ABBREV_TAC `y=SND(period_population_factors n) DIV gcd(d,SND(period_population_factors n))` THEN
  FIRST_ASSUM(DISJ_CASES_TAC o SPEC `x:num` o check (is_forall o concl)) THEN
  FIRST_ASSUM(DISJ_CASES_TAC o SPEC `y:num` o check (is_forall o concl)) THEN ASM_REWRITE_TAC[MULT_CLAUSES;EXP_2]);;

let PERIOD_POPULATION_FACTORS_ORDERED = prove
 (`!n. 0<n ==> 0<FST(period_population_factors n) /\ 0<SND(period_population_factors n) /\
     FST(period_population_factors n) divides SND(period_population_factors n)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[period_population_factors] THEN
  ASM_CASES_TAC `n MOD 2=1` THEN ASM_REWRITE_TAC[FST;SND] THENL
   [MP_TAC(SPEC `n DIV 2` period_odd_matrix_data) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    SUBGOAL_THEN `2*(n DIV 2)+1=n` SUBST1_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[LT_MULT;DIVIDES_RMUL;DIVIDES_REFL];
    ASM_CASES_TAC `(n DIV 2) MOD 2=1` THEN ASM_REWRITE_TAC[FST;SND;LET_DEF;LET_END_DEF;DIVIDES_REFL] THENL
     [REWRITE_TAC[PERIOD_LUCAS_HALF_TRACE] THEN MP_TAC(SPEC `n DIV 2` (CONJUNCT1 period_fib_growth)) THEN
      MP_TAC(SPECL [`n DIV 2`;`SUC (n DIV 2)`] (CONJUNCT1(CONJUNCT2 period_fib_growth))) THEN ARITH_TAC;
      SUBGOAL_THEN `0<period_fib(n DIV 2)` ASSUME_TAC THENL
       [MP_TAC(SPEC `n DIV 2-1` (CONJUNCT1 period_fib_growth)) THEN
        SUBGOAL_THEN `SUC(n DIV 2-1)=n DIV 2` SUBST1_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[]];
        ASM_SIMP_TAC[LT_MULT;DIVIDES_LMUL;DIVIDES_REFL] THEN ARITH_TAC]]]);;

let PERIOD_POPULATION_COUNT_SQUARE = prove
 (`!x s. 0<x ==> gcd(x*gcd(x,s),s*s)=gcd(x,s)*gcd(x,s)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `g=gcd(x,s)` THEN
  SUBGOAL_THEN `?a b. x=a*g /\ s=b*g /\ coprime(a,b)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[GCD_COPRIME_EXISTS];ALL_TAC] THEN
  SUBGOAL_THEN `x*g=(g*g)*a /\ s*s=(g*g)*(b EXP 2)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x=a*g` THEN UNDISCH_TAC `s=b*g` THEN CONV_TAC NUM_RING;ALL_TAC] THEN
  ASM_SIMP_TAC[GCD_LMUL;GSYM COPRIME_GCD;COPRIME_EXP;MULT_CLAUSES;
    MESON[COPRIME_GCD] `coprime(a,b) ==> gcd(a,b)=1`]);;

let period_population_nested = prove
 (`!k s u. s divides u ==> gcd(gcd(k,u),s)=gcd(k,s)`,NUMBER_TAC);;

let PERIOD_RETURN_POPULATION_SIGNATURE = prove
 (`!d n. 0<d /\ 0<n ==> gcd(period_return_population d n,FST(period_population_factors n)*FST(period_population_factors n))=
   gcd(d,FST(period_population_factors n))*gcd(d,FST(period_population_factors n))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` PERIOD_POPULATION_FACTORS_ORDERED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`gcd(d,SND(period_population_factors n))`;`FST(period_population_factors n)`] PERIOD_POPULATION_COUNT_SQUARE) THEN
  ASM_SIMP_TAC[period_population_nested;PERIOD_RETURN_POPULATION_FACTORS;LT_NZ;GCD_ZERO] THEN
  REWRITE_TAC[MULT_SYM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let PERIOD_RETURN_POPULATION_EQUAL_IFF = prove
 (`!d e n. 0<d /\ 0<e /\ 0<n ==> (period_return_population d n=period_return_population e n <=>
   gcd(d,SND(period_population_factors n))=gcd(e,SND(period_population_factors n)))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` PERIOD_POPULATION_FACTORS_ORDERED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `s=FST(period_population_factors n)` THEN ABBREV_TAC `u=SND(period_population_factors n)` THEN
  SUBGOAL_THEN `!k. gcd(gcd(k,u),s)=gcd(k,s)` ASSUME_TAC THENL [ASM_SIMP_TAC[period_population_nested];ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `gcd(d,s)=gcd(e,s)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`d:num`;`n:num`] PERIOD_RETURN_POPULATION_SIGNATURE) THEN
      MP_TAC(SPECL [`e:num`;`n:num`] PERIOD_RETURN_POPULATION_SIGNATURE) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM EXP_2;EXP_MONO_EQ;ARITH_EQ] THEN
      MESON_TAC[REWRITE_RULE[ARITH_EQ] (SPECL [`gcd(d,s)`;`gcd(e,s)`;`2`] EXP_MONO_EQ)];
      UNDISCH_TAC `period_return_population d n=period_return_population e n` THEN
      ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FACTORS;EQ_MULT_LCANCEL;GCD_ZERO] THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `gcd(d,s)=gcd(e,s)` ASSUME_TAC THENL
     [ASM_MESON_TAC[];ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FACTORS]]]);;

let PERIOD_RETURN_POPULATION_MAXIMUM = prove
 (`!d n. 0<d /\ 0<n ==> period_return_population d n<=FST(period_population_factors n)*SND(period_population_factors n) /\
    (period_return_population d n=FST(period_population_factors n)*SND(period_population_factors n) <=>
      SND(period_population_factors n) divides d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `n:num` PERIOD_POPULATION_FACTORS_ORDERED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `s=FST(period_population_factors n)` THEN ABBREV_TAC `u=SND(period_population_factors n)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FACTORS] THEN MATCH_MP_TAC LE_MULT2 THEN
    ASM_REWRITE_TAC[GCD_LE] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `period_return_population u n=s*u` (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FACTORS;GCD_REFL;NUMBER_RULE `s divides u ==> gcd(u,s)=s`];
      ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_EQUAL_IFF;GCD_REFL;NUMBER_RULE `gcd(d,u)=u <=> u divides d`]]]);;

let PERIOD_RETURN_POPULATION_MODULUS_PERIOD = prove
 (`!n h. 0<n ==> ((!d. 0<d ==> period_return_population (d+h) n=period_return_population d n) <=>
     SND(period_population_factors n) divides h)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` PERIOD_POPULATION_FACTORS_ORDERED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `u=SND(period_population_factors n)` THEN
  SUBGOAL_THEN `!d. 0<d ==> (period_return_population (d+h) n=period_return_population d n <=> gcd(d+h,u)=gcd(d,u))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_EQUAL_IFF;ARITH_RULE `0<d ==> 0<d+h`];ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `gcd(u+h,u)=gcd(u,u)` MP_TAC THENL [ASM_MESON_TAC[];NUMBER_TAC];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN UNDISCH_TAC `u divides h` THEN NUMBER_TAC]);;

let PERIOD_RETURN_POPULATION_INVERSE_CLASS = prove
 (`!d e n. 0<d /\ 0<e /\ 0<n /\ e divides SND(period_population_factors n) ==>
    (period_return_population d n=e*gcd(e,FST(period_population_factors n)) <=>
     gcd(d,SND(period_population_factors n))=e)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`d:num`;`e:num`;`n:num`] PERIOD_RETURN_POPULATION_EQUAL_IFF) THEN
  ASM_SIMP_TAC[NUMBER_RULE `e divides u ==> gcd(e,u)=e`] THEN
  SUBGOAL_THEN `period_return_population e n=e*gcd(e,FST(period_population_factors n))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[PERIOD_RETURN_POPULATION_FACTORS;NUMBER_RULE `e divides u ==> gcd(e,u)=e`;MULT_SYM];REWRITE_TAC[]]);;
