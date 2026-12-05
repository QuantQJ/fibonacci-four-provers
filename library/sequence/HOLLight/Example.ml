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

(* Any ten consecutive terms of an additive sequence sum to eleven
   times the seventh. Specialize the recurrence at each required index,
   then solve the resulting equalities over natural numbers. *)
let TEN_TERM_WINDOW = prove
  (`!u:num->num. (!k. u(k+2) = u k + u(k+1)) ==> !n.
    u n + u(n+1) + u(n+2) + u(n+3) + u(n+4) + u(n+5) +
    u(n+6) + u(n+7) + u(n+8) + u(n+9) = 11 * u(n+6)`,
   GEN_TAC THEN DISCH_THEN(fun step -> GEN_TAC THEN
     MAP_EVERY (fun offset -> MP_TAC (SPEC offset step))
       [`n:num`; `n+1`; `n+2`; `n+3`; `n+4`; `n+5`; `n+6`; `n+7`]) THEN
   REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
   ARITH_TAC);;

let FIB_TEN_WINDOW = MATCH_MP (SPEC `fib:num->num` TEN_TERM_WINDOW)
  (prove(`!k. fib(k+2) = fib k + fib(k+1)`, REWRITE_TAC[fib; ADD1]));;
let LUCAS_TEN_WINDOW = MATCH_MP (SPEC `lucas:num->num` TEN_TERM_WINDOW)
  (prove(`!k. lucas(k+2) = lucas k + lucas(k+1)`, REWRITE_TAC[lucas; ADD1]));;

(* Prefix sums and the finite convolution with the Fibonacci sequence. *)
let cprefix = new_recursive_definition num_RECURSION
  `(!f:num->num. cprefix f 0=0) /\ (!f k. cprefix f (SUC k)=cprefix f k+f k)`;;
let cresponse = new_definition
  `cresponse (f:num->num) n=cprefix (\i. f i*fib(n-i)) n`;;

let conv_fstep = prove
  (`!n. fib(SUC(SUC n))=fib n+fib(SUC n)`,
   REWRITE_TAC[ARITH_RULE `SUC(SUC n)=n+2`; fib]);;
let conv_lstep = prove
  (`!n. lucas(SUC(SUC n))=lucas n+lucas(SUC n)`,
   REWRITE_TAC[ARITH_RULE `SUC(SUC n)=n+2`; lucas]);;
let conv_two = prove
  (`!P:num->bool. P 0 /\ P (SUC 0) /\ (!n. P n /\ P (SUC n) ==> P (SUC(SUC n))) ==> !n. P n`,
   GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `!n. P n /\ P (SUC n)` MP_TAC THENL
    [INDUCT_TAC THEN ASM_MESON_TAC[]; MESON_TAC[]]);;

let MIXED_WINDOW_SUM = prove
  (`!u v:num->num. (!n. u(SUC(SUC n))=u n+u(SUC n)) /\ (!n. v(SUC(SUC n))=v n+v(SUC n)) ==>
    !a b k. 2*cprefix (\i. u(SUC(a+i))*v(SUC(b+i))) k + u a*v(SUC b)+u(SUC a)*v b =
      u(a+k)*v(SUC(b+k))+u(SUC(a+k))*v(b+k)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[cprefix; ADD_CLAUSES; MULT_CLAUSES];
     ASM_SIMP_TAC[cprefix; ADD_CLAUSES] THEN ASM_ARITH_TAC]);;

let cprefix_split = prove
  (`!f:num->num. !n k. k<=SUC n ==>
    cprefix (\i. f i*fib(SUC(SUC n)-i)) k =
    cprefix (\i. f i*fib(n-i)) k + cprefix (\i. f i*fib(SUC n-i)) k`,
   GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[cprefix; ADD_CLAUSES];
     DISCH_TAC THEN SUBGOAL_THEN `k<=SUC n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `SUC(SUC n)-k=SUC(SUC(n-k)) /\ SUC n-k=SUC(n-k)` STRIP_ASSUME_TAC THENL
      [ASM_ARITH_TAC; ASM_SIMP_TAC[cprefix; conv_fstep] THEN ARITH_TAC]]);;

let RESPONSE_STEP = prove
  (`!f:num->num. !n. cresponse f (SUC(SUC n))=cresponse f n+cresponse f (SUC n)+f (SUC n)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[cresponse] THEN
   GEN_REWRITE_TAC LAND_CONV [cprefix] THEN BETA_TAC THEN
   SIMP_TAC[cprefix_split; LE_REFL; ARITH_RULE `SUC(SUC n)-SUC n=1`; fib; MULT_CLAUSES] THEN
   REWRITE_TAC[cprefix; SUB_REFL; fib; MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC);;

let conv_bases = prove
  (`!f:num->num. cresponse f 0=0 /\ cresponse f (SUC 0)=f 0`,
   REWRITE_TAC[cresponse; cprefix; SUB_0; ARITH_RULE `SUC 0=1`; fib; MULT_CLAUSES; ADD_CLAUSES]);;

let FORCED_SOLUTION = prove
  (`!z f:num->num. (!k. z(SUC(SUC k))=z k+z(SUC k)+f k) ==>
    !n. z(SUC n)=fib n*z 0+fib(SUC n)*z 1+cresponse f n`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC conv_two THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[conv_bases; ARITH_RULE `SUC 0=1`; fib; MULT_CLAUSES; ADD_CLAUSES];
     ASM_REWRITE_TAC[conv_bases; conv_fstep; ARITH_RULE `SUC 0=1`; fib; MULT_CLAUSES; ADD_CLAUSES] THEN ARITH_TAC;
     GEN_TAC THEN STRIP_TAC THEN
     GEN_REWRITE_TAC LAND_CONV [ASSUME `!k. z(SUC(SUC k))=z k+z(SUC k)+f k`] THEN
     ASM_REWRITE_TAC[RESPONSE_STEP; conv_fstep] THEN ARITH_TAC]);;

let FORCED_UNIQUE = prove
  (`!z w f:num->num. (!k. z(SUC(SUC k))=z k+z(SUC k)+f k) /\
     (!k. w(SUC(SUC k))=w k+w(SUC k)+f k) /\ z 0=w 0 /\ z 1=w 1 ==> !n. z n=w n`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
    [ASM_REWRITE_TAC[];
     MP_TAC(SPECL [`z:num->num`;`f:num->num`] FORCED_SOLUTION) THEN
     MP_TAC(SPECL [`w:num->num`;`f:num->num`] FORCED_SOLUTION) THEN
     ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let conv_lucas = prove
  (`!n. lucas(SUC n)=2*fib n+fib(SUC n)`,
   MATCH_MP_TAC conv_two THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[ARITH_RULE `SUC 0=1`; fib; lucas] THEN ARITH_TAC;
     REWRITE_TAC[conv_lstep; conv_fstep; ARITH_RULE `SUC 0=1`; fib; lucas] THEN ARITH_TAC;
     GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[conv_lstep; conv_fstep] THEN ASM_ARITH_TAC]);;

let LUCAS_CONVOLUTION = prove
  (`!n. cresponse lucas n=SUC n*fib n`,
   MATCH_MP_TAC conv_two THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[conv_bases; fib; MULT_CLAUSES; ADD_CLAUSES];
     REWRITE_TAC[conv_bases; ARITH_RULE `SUC 0=1`; fib; lucas] THEN ARITH_TAC;
     GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RESPONSE_STEP; conv_lucas; conv_fstep] THEN ARITH_TAC]);;

let conv_trace = prove
  (`!n. lucas n+fib n=2*fib(SUC n)`,
   INDUCT_TAC THEN REWRITE_TAC[conv_lucas; conv_fstep; ARITH_RULE `SUC 0=1`; fib; lucas] THEN ARITH_TAC);;

let FIB_CONVOLUTION = prove
  (`!n. 5*cresponse fib n+fib n=n*lucas n`,
   MATCH_MP_TAC conv_two THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[conv_bases; fib; lucas; MULT_CLAUSES; ADD_CLAUSES];
     REWRITE_TAC[conv_bases; ARITH_RULE `SUC 0=1`; fib; lucas; MULT_CLAUSES; ADD_CLAUSES];
     GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPEC `n:num` conv_trace) THEN MP_TAC(SPEC `n:num` conv_lucas) THEN
     REWRITE_TAC[RESPONSE_STEP; conv_fstep; conv_lstep] THEN ASM_ARITH_TAC]);;

let RESPONSE_SUPERPOSITION = prove
  (`!f g:num->num. !a b n.
    cresponse (\i. a*f i+b*g i) n=a*cresponse f n+b*cresponse g n`,
   REPEAT GEN_TAC THEN REWRITE_TAC[cresponse] THEN
   SUBGOAL_THEN `!k. cprefix (\i. (a*f i+b*g i)*fib(n-i)) k =
    a*cprefix (\i. f i*fib(n-i)) k + b*cprefix (\i. g i*fib(n-i)) k` MATCH_ACCEPT_TAC THEN
   INDUCT_TAC THEN ASM_REWRITE_TAC[cprefix] THEN ARITH_TAC);;

let cprefix_impulse = prove
  (`!m a n k. cprefix (\i. (if i=m then a else 0)*fib(n-i)) k =
     (if m<k then a*fib(n-m) else 0)`,
   GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[cprefix; LT];
     ASM_REWRITE_TAC[cprefix] THEN ASM_CASES_TAC `k:num=m` THEN
     ASM_CASES_TAC `m:num<k` THEN
     ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC]);;

let IMPULSE_RESPONSE = prove
  (`!m a n. cresponse (\i. if i=m then a else 0) n=a*fib(n-m)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[cresponse; cprefix_impulse] THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `n-m=0` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[fib; MULT_CLAUSES]]);;

let cprefix_lucas = prove
  (`!f:num->num. !n k. k<=SUC n ==>
    cprefix (\i. f i*lucas(n-i)) k + cprefix (\i. f i*fib(n-i)) k =
    2*cprefix (\i. f i*fib(SUC n-i)) k`,
   GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[cprefix; MULT_CLAUSES; ADD_CLAUSES];
     DISCH_TAC THEN SUBGOAL_THEN `k<=SUC n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `k<=SUC n`)) THEN
     SUBGOAL_THEN `SUC n-k=SUC(n-k)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     MP_TAC(AP_TERM `( * ) ((f:num->num) k)` (SPEC `n-k:num` conv_trace)) THEN
     ASM_REWRITE_TAC[cprefix] THEN ARITH_TAC]);;

let LUCAS_KERNEL = prove
  (`!f:num->num. !n. cprefix (\i. f i*lucas(n-i)) (SUC n)+cresponse f n=2*cresponse f (SUC n)`,
   REPEAT GEN_TAC THEN MP_TAC(SPECL [`f:num->num`;`n:num`;`SUC n`] cprefix_lucas) THEN
   REWRITE_TAC[LE_REFL; cresponse; cprefix; SUB_REFL; fib; MULT_CLAUSES; ADD_CLAUSES]);;

let LUCAS_SELF_CONVOLUTION = prove
  (`!n. cprefix (\i. lucas i*lucas(n-i)) (SUC n) + SUC n*fib n=2*(SUC(SUC n)*fib(SUC n))`,
   GEN_TAC THEN MP_TAC(SPECL [`lucas:num->num`;`n:num`] LUCAS_KERNEL) THEN
   REWRITE_TAC[LUCAS_CONVOLUTION]);;

(* The reduction of index gcds below uses addition of adjacent Fibonacci
   pairs. All divisibility and gcd operations in this section are natural. *)
needs "Library/prime.ml";;
prioritize_num();;

let rank_addition = prove
  (`!u:num->num. (!n. u(SUC(SUC n))=u n+u(SUC n)) ==> !j k.
    u(SUC(j+k))=fib k*u j+fib(SUC k)*u(SUC j)`,
   GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN MATCH_MP_TAC conv_two THEN
   REPEAT CONJ_TAC THENL
    [REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `SUC 0=1`; fib; MULT_CLAUSES; ADD_CLAUSES];
     REWRITE_TAC[ADD_CLAUSES; conv_fstep; ARITH_RULE `SUC 0=1`; fib] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
     GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
     GEN_REWRITE_TAC LAND_CONV [ASSUME `!n. u(SUC(SUC n))=u n+u(SUC n)`] THEN
     REWRITE_TAC[ASSUME `u(SUC(j+k))=fib k*u j+fib(SUC k)*u(SUC j)`;
       REWRITE_RULE[ADD_CLAUSES] (ASSUME `u(SUC(j+SUC k))=fib(SUC k)*u j+fib(SUC(SUC k))*u(SUC j)`); conv_fstep] THEN ARITH_TAC]);;

let rank_fib_add = MATCH_MP (SPEC `fib:num->num` rank_addition) conv_fstep;;

let FIB_DOUBLE_LUCAS = prove
  (`!n. fib(2*n)=fib n*lucas n`,
   INDUCT_TAC THENL [REWRITE_TAC[MULT_CLAUSES; fib]; ALL_TAC] THEN
   REWRITE_TAC[ARITH_RULE `2*SUC n=SUC(SUC n+n)`; rank_fib_add; conv_lucas; conv_fstep] THEN ARITH_TAC);;

let rank_coprime = prove
  (`!n. coprime(fib n,fib(SUC n))`,
   INDUCT_TAC THENL
    [REWRITE_TAC[ARITH_RULE `SUC 0=1`; fib; COPRIME_1];
     REWRITE_TAC[conv_fstep] THEN POP_ASSUM MP_TAC THEN NUMBER_TAC]);;

let FIB_LUCAS_GCD = prove
  (`!n. gcd(fib n,lucas n)=gcd(fib n,2)`,
   INDUCT_TAC THEN REWRITE_TAC[fib; lucas; conv_lucas; GCD_ADD] THEN
   SIMP_TAC[GCD_MUL_COPRIME; ONCE_REWRITE_RULE[COPRIME_SYM] rank_coprime]);;

let rank_add_gcd = prove
  (`!m n. gcd(fib m,fib(m+n))=gcd(fib m,fib n)`,
   GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[ADD_CLAUSES; fib; GCD_0; GCD_REFL];
     REWRITE_TAC[ADD_CLAUSES; rank_fib_add; NUMBER_RULE `gcd(a,b*a+c)=gcd(a,c)`] THEN
     SIMP_TAC[GCD_MUL_COPRIME; rank_coprime]]);;

let rank_gcd_fib = prove
  (`!m n. gcd(fib m,fib n)=fib(gcd(m,n))`,
   REPEAT GEN_TAC THEN WF_INDUCT_TAC `m+n:num` THEN
   ASM_CASES_TAC `m=0` THEN ASM_REWRITE_TAC[fib; GCD_0] THEN
   ASM_CASES_TAC `n=0` THEN ASM_REWRITE_TAC[fib; GCD_0] THEN
   ASM_CASES_TAC `m:num<=n` THENL
    [SUBGOAL_THEN `gcd(fib m,fib(m+(n-m)))=fib(gcd(m,m+(n-m)))` MP_TAC THENL
      [REWRITE_TAC[rank_add_gcd; GCD_ADD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
       ASM_SIMP_TAC[ARITH_RULE `m<=n ==> m+(n-m)=n`]];
     ONCE_REWRITE_TAC[GCD_SYM] THEN
     SUBGOAL_THEN `gcd(fib n,fib(n+(m-n)))=fib(gcd(n,n+(m-n)))` MP_TAC THENL
      [REWRITE_TAC[rank_add_gcd; GCD_ADD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
       ASM_SIMP_TAC[ARITH_RULE `~(m<=n) ==> n+(m-n)=m`]]]);;

let rank_pos = prove
  (`!n. 0<fib(SUC n)`,
   INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `SUC 0=1`; fib; conv_fstep] THEN ASM_ARITH_TAC);;

let rank_nonzero = prove
  (`!n. ~(n=0) ==> 0<fib n`, INDUCT_TAC THEN REWRITE_TAC[rank_pos]);;

let rank_mono = prove
  (`!m n. m<=n ==> fib m<=fib n`,
   MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN REWRITE_TAC[LE_REFL; LE_TRANS] THEN
   INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `SUC 0=1`; fib; conv_fstep] THEN ARITH_TAC);;

let rank_size = prove
  (`!n. 2<=n ==> fib n<lucas n /\ 2<lucas n`,
   INDUCT_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
   SUBGOAL_THEN `0<fib n` ASSUME_TAC THENL
    [MATCH_MP_TAC rank_nonzero THEN ASM_ARITH_TAC;
     REWRITE_TAC[conv_lucas] THEN MP_TAC (SPEC `n:num` rank_pos) THEN ASM_ARITH_TAC]);;

let rank_lucas_hit = prove
  (`!n. lucas n divides fib(2*n)`,
   REWRITE_TAC[FIB_DOUBLE_LUCAS; NUMBER_RULE `b divides a*b`]);;

let LUCAS_DVD_FIB_IFF = prove
  (`!n m. 2<=n ==> (lucas n divides fib m <=> (2*n) divides m)`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   ABBREV_TAC `g=gcd(2*n,m)` THEN
   SUBGOAL_THEN `g divides (2*n) /\ ~(g=0)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "g" THEN REWRITE_TAC[GCD; GCD_ZERO] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   EQ_TAC THENL
    [DISCH_TAC THEN REWRITE_TAC[DIVIDES_GCD_LEFT] THEN
     ASM_CASES_TAC `g=2*n` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `2*g<=2*n` ASSUME_TAC THENL
      [MATCH_MP_TAC PROPERLY_DIVIDES_LE_IMP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `lucas n divides fib g` ASSUME_TAC THENL
      [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[GSYM rank_gcd_fib; DIVIDES_GCD; rank_lucas_hit]; ALL_TAC] THEN
     SUBGOAL_THEN `0<fib g` ASSUME_TAC THENL [MATCH_MP_TAC rank_nonzero THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC(SPECL [`lucas n`;`fib g`] DIVIDES_LE) THEN
     MP_TAC(SPECL [`g:num`;`n:num`] rank_mono) THEN
     MP_TAC(SPEC `n:num` rank_size) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
     DISCH_THEN(ASSUME_TAC o REWRITE_RULE[DIVIDES_GCD_LEFT]) THEN
     MP_TAC(SPECL [`fib(2*n)`;`fib m`;`lucas n`] DIVIDES_GCD) THEN
     PURE_REWRITE_TAC[rank_gcd_fib; ASSUME `gcd(2*n,m)=2*n`; rank_lucas_hit] THEN MESON_TAC[]]);;

let LUCAS_INDEX_RANK = prove
  (`!n. 2<=n ==> 0<2*n /\ lucas n divides fib(2*n) /\
    (!k. 0<k /\ lucas n divides fib k ==> 2*n<=k)`,
   GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[rank_lucas_hit; LUCAS_DVD_FIB_IFF] THEN
   CONJ_TAC THENL [ASM_ARITH_TAC; GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`2*n`;`k:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let DIVISOR_SHIFT = prove
  (`!u:num->num. (!i. u(SUC(SUC i))=u i+u(SUC i)) ==> !d j r.
    d divides fib r /\ d divides u(SUC j) ==> d divides u(SUC j+r)`,
   GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
   ASM_SIMP_TAC[ADD_CLAUSES; rank_addition] THEN NUMBER_TAC);;

let LUCAS_ODD_MULTIPLE = prove
  (`!n k. lucas n divides lucas(n*(2*k+1))`,
   INDUCT_TAC THENL [REWRITE_TAC[MULT_CLAUSES; DIVIDES_REFL]; ALL_TAC] THEN
   INDUCT_TAC THENL [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; GSYM ADD1; DIVIDES_REFL]; ALL_TAC] THEN
   MP_TAC(SPECL [`lucas(SUC n)`;`SUC n*(2*k)+n`;`2*SUC n`]
     (MATCH_MP (SPEC `lucas:num->num` DIVISOR_SHIFT) conv_lstep)) THEN
   REWRITE_TAC[rank_lucas_hit; ARITH_RULE `SUC (SUC n*(2*k)+n)=SUC n*(2*k+1)`;
      ARITH_RULE `SUC n*(2*k+1)+2*SUC n=SUC n*(2*SUC k+1)`] THEN ASM_REWRITE_TAC[]);;

let rank_no_both = prove
  (`!n m. 2<=n /\ lucas n divides fib m /\ lucas n divides lucas m ==> F`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `lucas n divides 2` ASSUME_TAC THENL
    [SUBGOAL_THEN `lucas n divides gcd(fib m,lucas m)` MP_TAC THENL
      [ASM_REWRITE_TAC[DIVIDES_GCD]; REWRITE_TAC[FIB_LUCAS_GCD] THEN SIMP_TAC[DIVIDES_GCD]];
     MP_TAC(SPECL [`lucas n`;`2`] DIVIDES_LE) THEN MP_TAC(SPEC `n:num` rank_size) THEN
     ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let LUCAS_DVD_LUCAS_IFF = prove
  (`!n m. 2<=n ==> (lucas n divides lucas m <=> ?k. m=n*(2*k+1))`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
    [DISCH_TAC THEN
     SUBGOAL_THEN `(2*n) divides (2*m)` MP_TAC THENL
      [ASM_SIMP_TAC[GSYM (SPEC_ALL LUCAS_DVD_FIB_IFF); FIB_DOUBLE_LUCAS; DIVIDES_LMUL]; ALL_TAC] THEN
     SIMP_TAC[DIVIDES_LMUL2_EQ; ARITH_EQ; divides] THEN DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN
     EXISTS_TAC `s DIV 2` THEN SUBGOAL_THEN `s MOD 2=1` ASSUME_TAC THENL
      [ASM_CASES_TAC `s MOD 2=1` THEN ASM_REWRITE_TAC[] THEN
       SUBGOAL_THEN `m=(2*n)*(s DIV 2)` ASSUME_TAC THENL
        [ONCE_REWRITE_TAC[ARITH_RULE `(2*n)*q=n*(2*q)`] THEN
         TRANS_TAC EQ_TRANS `n*s:num` THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
       SUBGOAL_THEN `lucas n divides fib m` ASSUME_TAC THENL
        [ASM_SIMP_TAC[LUCAS_DVD_FIB_IFF] THEN REWRITE_TAC[divides] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
       MATCH_MP_TAC (SPECL [`n:num`;`m:num`] rank_no_both) THEN ASM_REWRITE_TAC[];
       TRANS_TAC EQ_TRANS `n*s:num` THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_ARITH_TAC];
     MESON_TAC[LUCAS_ODD_MULTIPLE]]);;

let TWO_LUCAS_HITS = prove
  (`!a b m. 2<=a /\ 2<=b ==>
    (lucas a divides fib m /\ lucas b divides fib m <=> lcm(2*a,2*b) divides m)`,
   SIMP_TAC[LCM_DIVIDES; LUCAS_DVD_FIB_IFF]);;

let rank_prime_three = prove
  (`prime 3`, REWRITE_TAC[PRIME_ALT] THEN REPEAT(CONJ_TAC THENL [ARITH_TAC; ALL_TAC]) THEN
   GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `n=2` SUBST1_TAC THENL
    [ASM_ARITH_TAC; CONV_TAC (RAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[]]);;

let rank_fib_even = prove
  (`!m. 2 divides fib m <=> 3 divides m`,
   GEN_TAC THEN SUBGOAL_THEN `fib 3=2` ASSUME_TAC THENL
    [ONCE_REWRITE_TAC[ARITH_RULE `3=SUC(SUC(SUC 0))`] THEN REWRITE_TAC[conv_fstep] THEN REWRITE_TAC[ARITH_RULE `SUC 0=1`; fib] THEN ARITH_TAC;
     GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM(ASSUME `fib 3=2`)] THEN
     GEN_REWRITE_TAC LAND_CONV [DIVIDES_GCD_LEFT] THEN
     SIMP_TAC[rank_gcd_fib; GCD_PRIME_CASES; rank_prime_three] THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[fib] THEN ARITH_TAC]);;

let LUCAS_EVEN_IFF = prove
  (`!m. 2 divides lucas m <=> 3 divides m`,
   REWRITE_TAC[GSYM rank_fib_even; DIVIDES_2] THEN INDUCT_TAC THEN
   REWRITE_TAC[lucas; fib; conv_lucas; EVEN_ADD; EVEN_MULT; ARITH]);;

let FIB_LUCAS_GCD_EXACT = prove
  (`!m. gcd(fib m,lucas m)=(if 3 divides m then 2 else 1)`,
   SIMP_TAC[FIB_LUCAS_GCD; GCD_PRIME_CASES; PRIME_2; rank_fib_even]);;

let LUCAS_DVD_FIB_ALL = prove
  (`!n m. lucas n divides fib m <=>
    (n=0 /\ 3 divides m) \/ n=1 \/ (2<=n /\ 2*n divides m)`,
   REPEAT GEN_TAC THEN ASM_CASES_TAC `n=0` THEN ASM_REWRITE_TAC[lucas; rank_fib_even; ARITH] THEN
   ASM_CASES_TAC `n=1` THEN ASM_REWRITE_TAC[lucas; DIVIDES_1; ARITH] THEN
   SUBGOAL_THEN `2<=n` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[LUCAS_DVD_FIB_IFF]]);;

let LUCAS_DVD_LUCAS_ALL = prove
  (`!n m. lucas n divides lucas m <=>
    (n=0 /\ 3 divides m) \/ n=1 \/ (2<=n /\ (?k. m=n*(2*k+1)))`,
   REPEAT GEN_TAC THEN ASM_CASES_TAC `n=0` THEN ASM_REWRITE_TAC[lucas; LUCAS_EVEN_IFF; ARITH] THEN
   ASM_CASES_TAC `n=1` THEN ASM_REWRITE_TAC[lucas; DIVIDES_1; ARITH] THEN
   SUBGOAL_THEN `2<=n` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[LUCAS_DVD_LUCAS_IFF]]);;

let ip_lucas_pos = prove
  (`!n. 0<lucas n`, MATCH_MP_TAC conv_two THEN
   REWRITE_TAC[ARITH_RULE `SUC 0=1`; lucas; conv_lstep] THEN ARITH_TAC);;

let ip_lucas_grow = prove
  (`!a b. 0<a /\ a<b ==> lucas a<lucas b`,
   SUBGOAL_THEN `!i j. i<j ==> lucas(SUC i)<lucas(SUC j)` ASSUME_TAC THENL
    [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN REWRITE_TAC[LT_TRANS; conv_lstep] THEN
     X_GEN_TAC `h:num` THEN MP_TAC(SPEC `h:num` ip_lucas_pos) THEN ARITH_TAC;
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     SUBGOAL_THEN `0<b /\ a-1<b-1` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     FIRST_X_ASSUM(MP_TAC o SPECL [`a-1`;`b-1`]) THEN
     ASM_SIMP_TAC[ARITH_RULE `0<a ==> SUC(a-1)=a`; ARITH_RULE `0<a /\ a<b ==> 0<b /\ a-1<b-1`]]);;

let ip_quotient = prove
  (`!a b:num. a<b /\ a divides b ==> ?q. 2<=q /\ b=a*q`,
   REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN STRIP_TAC THEN
   EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC `x=0` THEN ASM_CASES_TAC `x=1` THEN
   UNDISCH_TAC `a<b:num` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC);;

let ip_composite = prove
  (`!n. 2<=n /\ ~prime n ==> ?a b. 2<=a /\ 2<=b /\ n=a*b`,
   GEN_TAC THEN REWRITE_TAC[PRIME_ALT] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
   ASM_SIMP_TAC[ARITH_RULE `2<=n ==> ~(n=0) /\ ~(n=1)`; NOT_FORALL_THM; NOT_IMP; NOT_CLAUSES] THEN
   DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
   MP_TAC(SPECL [`a:num`;`n:num`] ip_quotient) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
   MAP_EVERY EXISTS_TAC [`a:num`;`b:num`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let ip_blocks = prove
  (`!p a b:num. prime p /\ 2<=a /\ 2<=b ==> ~(p=a*b)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
   UNDISCH_TAC `prime(a*b)` THEN REWRITE_TAC[prime] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `a:num`) THEN REWRITE_TAC[NUMBER_RULE `a divides a*b`] THEN
   MP_TAC(SPECL [`a:num`;`2`;`b:num`] LE_MULT_LCANCEL) THEN ASM_ARITH_TAC);;

let FIB_FACTOR_WITNESS = prove
  (`!a b. 3<=a /\ 2<=b ==> 2<=fib a /\ ?q. 2<=q /\ fib(a*b)=fib a*q`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `fib 3=2` ASSUME_TAC THENL
    [ONCE_REWRITE_TAC[ARITH_RULE `3=SUC(SUC(SUC 0))`] THEN REWRITE_TAC[conv_fstep] THEN
     REWRITE_TAC[ARITH_RULE `SUC 0=1`; fib] THEN ARITH_TAC; ALL_TAC] THEN
   CONJ_TAC THENL [ASM_MESON_TAC[rank_mono]; MATCH_MP_TAC ip_quotient] THEN
   CONJ_TAC THENL
    [TRANS_TAC LTE_TRANS `fib(SUC a)` THEN CONJ_TAC THENL
      [MP_TAC(SPEC `a-1` conv_fstep) THEN MP_TAC(SPEC `a-1` rank_nonzero) THEN
       ASM_SIMP_TAC[ARITH_RULE `3<=a ==> SUC(a-1)=a /\ ~(a-1=0)`] THEN ARITH_TAC;
       MATCH_MP_TAC rank_mono THEN MP_TAC(SPECL [`a:num`;`2`;`b:num`] LE_MULT_LCANCEL) THEN ASM_ARITH_TAC];
     REWRITE_TAC[DIVIDES_GCD_LEFT; rank_gcd_fib; NUMBER_RULE `gcd(a,a*b)=a`]]);;

let LUCAS_FACTOR_WITNESS = prove
  (`!a k. 2<=a /\ 0<k ==> 2<=lucas a /\ ?q. 2<=q /\ lucas(a*(2*k+1))=lucas a*q`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `a:num` rank_size) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   CONJ_TAC THENL [ASM_ARITH_TAC; MATCH_MP_TAC ip_quotient] THEN REWRITE_TAC[LUCAS_ODD_MULTIPLE] THEN
   MATCH_MP_TAC ip_lucas_grow THEN ASM_SIMP_TAC[ARITH_RULE `2<=a ==> 0<a`; ARITH_RULE `a*(2*k+1)=a+(2*k)*a`;
     ARITH_RULE `a<a+t <=> 0<t`; LT_MULT; ARITH]);;

let FIB_PRIME_INDEX = prove
  (`!n. prime(fib n) ==> prime n \/ n=4`,
   GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `prime n` THEN ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `2<=n` ASSUME_TAC THENL
    [ASM_CASES_TAC `n=0` THENL [ASM_MESON_TAC[fib; PRIME_0]; ALL_TAC] THEN
     ASM_CASES_TAC `n=1` THENL [ASM_MESON_TAC[fib; PRIME_1]; ASM_ARITH_TAC]; ALL_TAC] THEN
   MP_TAC(SPEC `n:num` ip_composite) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
   SUBGOAL_THEN `!x y:num. 3<=x /\ 2<=y /\ n=x*y ==> F` ASSUME_TAC THENL
    [REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`x:num`;`y:num`] FIB_FACTOR_WITNESS) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[ip_blocks]; ALL_TAC] THEN
   ASM_CASES_TAC `3<=a` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
   ASM_CASES_TAC `3<=b` THENL [ASM_MESON_TAC[MULT_SYM]; ALL_TAC] THEN
   SUBGOAL_THEN `a=2 /\ b=2` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let ODD_COFACTOR_SIEVE = prove
  (`!n. 2<=n /\ (!a k. 2<=a /\ 0<k ==> ~(n=a*(2*k+1))) ==>
    prime n \/ ?e. n=2 EXP e`,
   GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `prime n` THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(SPEC `n:num` EVEN_ODD_DECOMPOSITION) THEN
   ASM_SIMP_TAC[ARITH_RULE `2<=n ==> ~(n=0)`] THEN
   DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
   ASM_CASES_TAC `m=1` THENL [EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
   SUBGOAL_THEN `!a b:num. 2<=a /\ ODD b /\ ~(b=1) /\ n=a*b ==> F` ASSUME_TAC THENL
    [REPEAT GEN_TAC THEN REWRITE_TAC[ODD_EXISTS; ADD1] THEN STRIP_TAC THEN
     SUBGOAL_THEN `0<m':num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     MP_TAC(SPECL [`a:num`;`m':num`] (ASSUME `!a k:num. 2<=a /\ 0<k ==> ~(n=a*(2*k+1))`)) THEN
     ASM_MESON_TAC[]; ALL_TAC] THEN
   ASM_CASES_TAC `e=0` THENL
    [SUBGOAL_THEN `ODD n` ASSUME_TAC THENL [ASM_MESON_TAC[EXP; MULT_CLAUSES]; ALL_TAC] THEN
     MP_TAC(SPEC `n:num` ip_composite) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
     SUBGOAL_THEN `ODD b` ASSUME_TAC THENL [ASM_MESON_TAC[ODD_MULT]; ALL_TAC] THEN
     ASM_MESON_TAC[ARITH_RULE `2<=b ==> ~(b=1)`];
     SUBGOAL_THEN `2<=2 EXP e` ASSUME_TAC THENL
      [MP_TAC(SPECL [`2`;`1`;`e:num`] LE_EXP) THEN ASM_REWRITE_TAC[EXP_1] THEN ASM_ARITH_TAC;
       ASM_MESON_TAC[]]]);;

let LUCAS_PRIME_INDEX = prove
  (`!n. prime(lucas n) ==> n=0 \/ prime n \/ ?e. n=2 EXP e`,
   GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `n=0` THEN ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC `n=1` THENL [ASM_MESON_TAC[EXP]; ALL_TAC] THEN
   MATCH_MP_TAC ODD_COFACTOR_SIEVE THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`a:num`;`k:num`] LUCAS_FACTOR_WITNESS) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[ip_blocks]);;

let PRIME_INDEX_EXAMPLES = prove
  (`fib 4=3 /\ prime(fib 4) /\ fib 19=37*113 /\
    lucas 23=139*461 /\ lucas 8=47 /\ prime(lucas 8)`,
   let steps th = map (fun k -> CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral k) th)) (0--21) in
   REWRITE_TAC (fib::lucas::(steps conv_fstep @ steps conv_lstep)) THEN
   CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PRIME_ALT; IMP_CONJ_ALT] THEN
   CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
   CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let dyadic_product = new_recursive_definition num_RECURSION
  `(dyadic_product 0 = 1) /\
   (dyadic_product (SUC k) = dyadic_product k * lucas (2 EXP k))`;;

let FIB_DYADIC_PRODUCT = prove
  (`!k. fib(2 EXP k) = dyadic_product k`,
   INDUCT_TAC THEN ASM_REWRITE_TAC[EXP; fib; dyadic_product; FIB_DOUBLE_LUCAS]);;

let dyadic_prefix_dvd = prove
  (`!j i. i<j ==> lucas(2 EXP i) divides fib(2 EXP j)`,
   REWRITE_TAC[FIB_DYADIC_PRODUCT] THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
   X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[dyadic_product] THEN
   ASM_CASES_TAC `i:num=j` THENL [ASM_REWRITE_TAC[NUMBER_RULE `b divides a*b`];
     MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let LUCAS_DYADIC_COPRIME = prove
  (`!i j. i<j ==> gcd(lucas(2 EXP i),lucas(2 EXP j))=1`,
   REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `~(3 divides 2 EXP j)` ASSUME_TAC THENL
    [MESON_TAC[PRIME_DIVEXP; rank_prime_three; prove(`~(3 divides 2)`, CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[])]; ALL_TAC] THEN
   MP_TAC(SPEC `2 EXP j` FIB_LUCAS_GCD_EXACT) THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(SPECL [`j:num`;`i:num`] dyadic_prefix_dvd) THEN ASM_REWRITE_TAC[] THEN
   NUMBER_TAC);;

let LUCAS_DYADIC_NEW_PRIME = prove
  (`!j. 0<j ==> ?p. prime p /\ p divides lucas(2 EXP j) /\
                   !i. i<j ==> ~(p divides lucas(2 EXP i))`,
   GEN_TAC THEN DISCH_TAC THEN
   SUBGOAL_THEN `2<=2 EXP j` ASSUME_TAC THENL
    [MP_TAC(SPEC `j:num` LT_POW2_REFL) THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
   MP_TAC(SPEC `2 EXP j` rank_size) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   MP_TAC(SPEC `lucas(2 EXP j)` PRIME_FACTOR) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `p:num` THEN
   ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN DISCH_TAC THEN
   SUBGOAL_THEN `p divides gcd(lucas(2 EXP i),lucas(2 EXP j))` MP_TAC THENL
    [ASM_REWRITE_TAC[DIVIDES_GCD]; ASM_SIMP_TAC[LUCAS_DYADIC_COPRIME; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]]);;

let LUCAS_DYADIC_PRIMES_UNBOUNDED = prove
  (`!B. ?j p. B<p /\ prime p /\ p divides lucas(2 EXP j)`,
   GEN_TAC THEN
   SUBGOAL_THEN `!k. ?p. prime p /\ p divides lucas(2 EXP (SUC k)) /\
                   !i. i<SUC k ==> ~(p divides lucas(2 EXP i))` MP_TAC THENL
    [GEN_TAC THEN MATCH_MP_TAC LUCAS_DYADIC_NEW_PRIME THEN ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `f:num->num`) THEN
   SUBGOAL_THEN `!a b:num. a<b ==> ~((f:num->num) a=f b)` ASSUME_TAC THENL
    [ASM_MESON_TAC[ARITH_RULE `a<b ==> SUC a<SUC b`]; ALL_TAC] THEN
   SUBGOAL_THEN `INFINITE(IMAGE (f:num->num) (:num))` MP_TAC THENL
    [MATCH_MP_TAC INFINITE_IMAGE THEN REWRITE_TAC[num_INFINITE; IN_UNIV] THEN ASM_MESON_TAC[LT_CASES];
     REWRITE_TAC[num_INFINITE_EQ; IN_IMAGE; IN_UNIV] THEN
     DISCH_THEN(MP_TAC o SPEC `SUC B`) THEN
     ASM_MESON_TAC[ARITH_RULE `SUC B <= n ==> B<n`]]);;

let first_zero_index = new_definition
  `first_zero_index d r <=> 0<r /\ d divides fib r /\ (!m. 0<m /\ d divides fib m ==> r<=m)`;;

let layer_fib_dvd = prove
  (`!a b. a divides b ==> fib a divides fib b`,
   REPEAT GEN_TAC THEN REWRITE_TAC[DIVIDES_GCD_LEFT; rank_gcd_fib] THEN
   DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let layer_index_hits = prove
  (`!d r m. first_zero_index d r ==> (d divides fib m <=> r divides m)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[first_zero_index] THEN STRIP_TAC THEN EQ_TAC THENL
    [DISCH_TAC THEN
     SUBGOAL_THEN `d divides fib(gcd(r,m))` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[GSYM rank_gcd_fib; DIVIDES_GCD]; ALL_TAC] THEN
     SUBGOAL_THEN `0<gcd(r,m)` ASSUME_TAC THENL
      [REWRITE_TAC[ARITH_RULE `0<x <=> ~(x=0)`; GCD_ZERO] THEN ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `r<=gcd(r,m)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `gcd(r,m)<=r` ASSUME_TAC THENL
      [MP_TAC(SPECL [`gcd(r,m)`;`r:num`] DIVIDES_LE) THEN REWRITE_TAC[GCD] THEN ASM_ARITH_TAC;
       REWRITE_TAC[DIVIDES_GCD_LEFT] THEN ASM_ARITH_TAC];
     ASM_MESON_TAC[layer_fib_dvd; DIVIDES_TRANS]]);;

let PRIME_POWER_RANK_IFF = prove
  (`!p k d. prime p ==> (first_zero_index d (p EXP (SUC k)) <=>
              d divides fib(p EXP (SUC k)) /\ ~(d divides fib(p EXP k)))`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   SUBGOAL_THEN `0<p EXP k /\ p EXP k<p EXP (SUC k)` STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `0<x <=> ~(x=0)`; EXP_EQ_0; LT_EXP] THEN
     MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[first_zero_index] THEN EQ_TAC THENL
    [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NOT_LE]; STRIP_TAC] THEN
   CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
   X_GEN_TAC `m:num` THEN STRIP_TAC THEN ABBREV_TAC `g=gcd(p EXP (SUC k),m)` THEN
   SUBGOAL_THEN `g divides p EXP (SUC k) /\ g divides m /\ d divides fib g` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[GCD; GSYM rank_gcd_fib; DIVIDES_GCD]; ALL_TAC] THEN
   SUBGOAL_THEN `?e. e<=SUC k /\ g=p EXP e` (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THENL
    [ASM_MESON_TAC[DIVIDES_PRIMEPOW]; ALL_TAC] THEN
   ASM_CASES_TAC `e:num=SUC k` THENL
    [MP_TAC(SPECL [`g:num`;`m:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
     SUBGOAL_THEN `g divides p EXP k` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ASM_ARITH_TAC;
       ASM_MESON_TAC[layer_fib_dvd; DIVIDES_TRANS]]]);;

let DYADIC_DIVISOR_RANK = prove
  (`!j d. 1<d /\ d divides lucas(2 EXP j) ==> first_zero_index d (2 EXP (SUC j))`,
   REPEAT STRIP_TAC THEN SIMP_TAC[PRIME_POWER_RANK_IFF; PRIME_2] THEN CONJ_TAC THENL
    [REWRITE_TAC[EXP; FIB_DOUBLE_LUCAS] THEN ASM_MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
   SUBGOAL_THEN `~(3 divides 2 EXP j)` ASSUME_TAC THENL
    [MESON_TAC[PRIME_DIVEXP; rank_prime_three; prove(`~(3 divides 2)`, CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[])]; ALL_TAC] THEN
   MP_TAC(SPEC `2 EXP j` FIB_LUCAS_GCD_EXACT) THEN ASM_REWRITE_TAC[] THEN
   REPEAT STRIP_TAC THEN SUBGOAL_THEN `d divides 1` MP_TAC THENL
    [ASM_MESON_TAC[DIVIDES_GCD]; REWRITE_TAC[DIVIDES_ONE] THEN ASM_ARITH_TAC]);;

let DYADIC_DIVISOR_HITS = prove
  (`!j d m. 1<d /\ d divides lucas(2 EXP j) ==> (d divides fib m <=> 2 EXP (SUC j) divides m)`,
   MESON_TAC[DYADIC_DIVISOR_RANK; layer_index_hits]);;

let DYADIC_FIB_GCD = prove
  (`!j m. gcd(lucas(2 EXP j),fib m)=(if 2 EXP (SUC j) divides m then lucas(2 EXP j) else 1)`,
   REPEAT GEN_TAC THEN COND_CASES_TAC THENL
    [REWRITE_TAC[GSYM DIVIDES_GCD_LEFT] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
     EXISTS_TAC `fib(2 EXP (SUC j))` THEN ASM_SIMP_TAC[layer_fib_dvd; EXP; FIB_DOUBLE_LUCAS; NUMBER_RULE `b divides a*b`];
     ABBREV_TAC `g=gcd(lucas(2 EXP j),fib m)` THEN
     SUBGOAL_THEN `g divides lucas(2 EXP j) /\ g divides fib m /\ ~(g=0)` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "g" THEN REWRITE_TAC[GCD; GCD_ZERO] THEN MP_TAC(SPEC `2 EXP j` ip_lucas_pos) THEN ARITH_TAC; ALL_TAC] THEN
     ASM_MESON_TAC[DYADIC_DIVISOR_HITS; ARITH_RULE `~(g=0) /\ ~(1<g) ==> g=1`]]);;

let DYADIC_PRIME_RANK_EXISTS = prove
  (`!j. 0<j ==> ?p. prime p /\ p divides lucas(2 EXP j) /\ first_zero_index p (2 EXP (SUC j))`,
   MESON_TAC[LUCAS_DYADIC_NEW_PRIME; DYADIC_DIVISOR_RANK; PRIME_GE_2; ARITH_RULE `2<=p ==> 1<p`]);;

let DYADIC_LUCAS_HITS = prove
  (`!j d m. 1<d /\ d divides lucas(2 EXP j) ==>
            (d divides lucas m <=> 2 EXP j divides m /\ ~(2 EXP (SUC j) divides m))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
    [DISCH_TAC THEN
     SUBGOAL_THEN `d divides fib(2*m)` ASSUME_TAC THENL
      [REWRITE_TAC[FIB_DOUBLE_LUCAS] THEN ASM_MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
     SUBGOAL_THEN `2 EXP j divides m` ASSUME_TAC THENL
      [MP_TAC(SPECL [`j:num`;`d:num`;`2*m`] DYADIC_DIVISOR_HITS) THEN
       ASM_SIMP_TAC[EXP; DIVIDES_LMUL2_EQ; ARITH]; ASM_REWRITE_TAC[]] THEN
     DISCH_TAC THEN SUBGOAL_THEN `d divides gcd(fib m,lucas m)` ASSUME_TAC THENL
      [REWRITE_TAC[DIVIDES_GCD] THEN ASM_MESON_TAC[DYADIC_DIVISOR_HITS]; ALL_TAC] THEN
     SUBGOAL_THEN `d divides 2` ASSUME_TAC THENL [ASM_MESON_TAC[FIB_LUCAS_GCD; DIVIDES_GCD]; ALL_TAC] THEN
     SUBGOAL_THEN `d=2` ASSUME_TAC THENL [MP_TAC(SPECL [`d:num`;`2`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `3 divides 2 EXP j` ASSUME_TAC THENL [ASM_MESON_TAC[LUCAS_EVEN_IFF]; ALL_TAC] THEN
     ASM_MESON_TAC[PRIME_DIVEXP; rank_prime_three;
       prove(`~(3 divides 2)`, CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[])];
     STRIP_TAC THEN UNDISCH_TAC `2 EXP j divides m` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
     DISCH_THEN(X_CHOOSE_THEN `s:num` ASSUME_TAC) THEN
     SUBGOAL_THEN `~EVEN s` ASSUME_TAC THENL
      [DISCH_THEN(X_CHOOSE_TAC `t:num` o REWRITE_RULE[EVEN_EXISTS]) THEN
       SUBGOAL_THEN `2 EXP (SUC j) divides m` ASSUME_TAC THENL
        [REWRITE_TAC[divides; EXP] THEN EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;
         ASM_MESON_TAC[]]; ALL_TAC] THEN
     SUBGOAL_THEN `?t. s=SUC(2*t)` (X_CHOOSE_TAC `t:num`) THENL
      [ASM_MESON_TAC[ODD_EXISTS; NOT_EVEN]; ALL_TAC] THEN
     SUBGOAL_THEN `m=(2 EXP j)*(2*t+1)` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING; MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `lucas(2 EXP j)` THEN
       ASM_REWRITE_TAC[ADD1; LUCAS_ODD_MULTIPLE]]]);;

let DYADIC_LUCAS_GCD = prove
  (`!j m. gcd(lucas(2 EXP j),lucas m)=
         (if 2 EXP j divides m /\ ~(2 EXP (SUC j) divides m) then lucas(2 EXP j) else 1)`,
   REPEAT GEN_TAC THEN COND_CASES_TAC THENL
    [REWRITE_TAC[GSYM DIVIDES_GCD_LEFT] THEN ASM_CASES_TAC `lucas(2 EXP j)=1` THEN ASM_REWRITE_TAC[DIVIDES_1] THEN
     MP_TAC(SPEC `2 EXP j` ip_lucas_pos) THEN ASM_MESON_TAC[DYADIC_LUCAS_HITS; DIVIDES_REFL;
       ARITH_RULE `0<a /\ ~(a=1) ==> 1<a`];
     ABBREV_TAC `g=gcd(lucas(2 EXP j),lucas m)` THEN
     SUBGOAL_THEN `g divides lucas(2 EXP j) /\ g divides lucas m /\ ~(g=0)` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "g" THEN REWRITE_TAC[GCD; GCD_ZERO] THEN MP_TAC(SPEC `2 EXP j` ip_lucas_pos) THEN ARITH_TAC;
       ASM_MESON_TAC[DYADIC_LUCAS_HITS; ARITH_RULE `~(g=0) /\ ~(1<g) ==> g=1`]]]);;

let lp_trace_flip = prove
  (`!n. lucas n*fib(SUC n)+lucas(SUC n)*fib(SUC(SUC n)) =
        (fib n EXP 2+fib(SUC n) EXP 2)+(fib(SUC n) EXP 2+fib(SUC(SUC n)) EXP 2)`,
   GEN_TAC THEN MP_TAC(AP_TERM `( * ) (fib(SUC n))` (SPEC `n:num` conv_trace)) THEN
   REWRITE_TAC[conv_lucas; conv_fstep] THEN ARITH_TAC);;

let lp_odd_double = prove
  (`!n. fib(SUC(2*n))=fib n EXP 2+fib(SUC n) EXP 2`,
   GEN_TAC THEN REWRITE_TAC[MULT_2; rank_fib_add; EXP_2]);;

let LUCAS_SIGNED_DOUBLE = prove
  (`!k. lucas(2*k)*fib(SUC(2*k))=fib(SUC(2*(2*k)))+1 /\
        lucas(SUC(2*k))*fib(SUC(SUC(2*k)))+1=fib(SUC(2*SUC(2*k)))`,
   GEN_TAC THEN PURE_REWRITE_TAC[SPEC `2*k` lp_odd_double; SPEC `SUC(2*k)` lp_odd_double] THEN
   SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
    [REWRITE_TAC[MULT_CLAUSES; ARITH_RULE `SUC 0=1`; conv_fstep; fib; lucas] THEN CONV_TAC NUM_REDUCE_CONV;
     REWRITE_TAC[ARITH_RULE `2*SUC k=SUC(SUC(2*k))`] THEN
     MP_TAC(SPEC `SUC(2*k)` lp_trace_flip) THEN MP_TAC(SPEC `SUC(SUC(2*k))` lp_trace_flip) THEN ASM_ARITH_TAC]);;

let DYADIC_NEGATIVE_MULTIPLIER = prove
  (`!j d. 0<j /\ d divides lucas(2 EXP j) ==> d divides (fib(SUC(2 EXP (SUC j)))+1)`,
   INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN GEN_TAC THEN REWRITE_TAC[EXP] THEN STRIP_TAC THEN
   REWRITE_TAC[GSYM (CONJUNCT1(SPEC `2 EXP j` LUCAS_SIGNED_DOUBLE))] THEN ASM_SIMP_TAC[DIVIDES_RMUL]);;

let fib_return = new_definition
  `fib_return d t <=> d divides fib t /\ (fib(SUC t) == 1) (mod d)`;;
let least_fib_period = new_definition
  `least_fib_period d t <=> 0<t /\ fib_return d t /\ !m. 0<m /\ fib_return d m ==> t<=m`;;

let FIB_SIGN_REVERSAL = prove
  (`!d r. d divides fib r /\ d divides (fib(SUC r)+1) ==> !n. d divides (fib(r+n)+fib n)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC conv_two THEN REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[ADD_CLAUSES; fib];
     REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `SUC 0=1`; fib] THEN ASM_REWRITE_TAC[];
     GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; conv_fstep] THEN NUMBER_TAC]);;

let POSITIVE_RANK_PERIOD = prove
  (`!d r. first_zero_index d r /\ (fib(SUC r) == 1) (mod d) ==> least_fib_period d r`,
   REWRITE_TAC[first_zero_index; least_fib_period; fib_return] THEN MESON_TAC[]);;

let DOUBLE_SIGN_RETURN = prove
  (`!d t. 2<d /\ d divides fib t /\ d divides (fib(SUC t)+1) ==> fib_return d (2*t) /\ ~fib_return d t`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(SPECL [`d:num`;`t:num`] FIB_SIGN_REVERSAL) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o SPEC `SUC t`) THEN REWRITE_TAC[ADD_CLAUSES; GSYM MULT_2] THEN DISCH_TAC THEN
   REWRITE_TAC[fib_return; FIB_DOUBLE_LUCAS] THEN REPEAT CONJ_TAC THENL
    [ASM_SIMP_TAC[DIVIDES_RMUL]; ASM_MESON_TAC[NUMBER_RULE `d divides (a+b) /\ d divides (b+1) ==> (a == 1) (mod d)`];
     STRIP_TAC THEN SUBGOAL_THEN `d divides 2` ASSUME_TAC THENL
      [MATCH_MP_TAC (SPECL [`d:num`;`fib(SUC t)`] (NUMBER_RULE
       `!d x:num. (x == 1) (mod d) /\ d divides (x+1) ==> d divides 2`)) THEN ASM_REWRITE_TAC[];
       MP_TAC(SPECL [`d:num`;`2`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NEGATIVE_RANK_PERIOD = prove
  (`!d r. 2<d /\ first_zero_index d r /\ d divides (fib(SUC r)+1) ==> least_fib_period d (2*r)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `0<r /\ d divides fib r` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[first_zero_index]; ALL_TAC] THEN
   MP_TAC(SPECL [`d:num`;`r:num`] DOUBLE_SIGN_RETURN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   REWRITE_TAC[least_fib_period] THEN REPEAT CONJ_TAC THENL
    [ASM_ARITH_TAC;
     ASM_REWRITE_TAC[];
     X_GEN_TAC `m:num` THEN REWRITE_TAC[fib_return] THEN STRIP_TAC THEN
     SUBGOAL_THEN `r divides m` ASSUME_TAC THENL [MP_TAC(SPECL [`d:num`;`r:num`;`m:num`] layer_index_hits) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN `~(m:num=r)` ASSUME_TAC THENL [ASM_MESON_TAC[fib_return]; ALL_TAC] THEN
     MATCH_MP_TAC PROPERLY_DIVIDES_LE_IMP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let LUCAS_MODULUS_PERIOD = prove
  (`!n. 2<=n ==> least_fib_period (lucas n) (if EVEN n then 4*n else 2*n)`,
   GEN_TAC THEN DISCH_TAC THEN
   SUBGOAL_THEN `first_zero_index (lucas n) (2*n)` ASSUME_TAC THENL
    [REWRITE_TAC[first_zero_index] THEN ASM_SIMP_TAC[LUCAS_INDEX_RANK]; ALL_TAC] THEN
   COND_CASES_TAC THENL
    [REWRITE_TAC[ARITH_RULE `4*n=2*(2*n)`] THEN MATCH_MP_TAC NEGATIVE_RANK_PERIOD THEN ASM_REWRITE_TAC[] THEN
     CONJ_TAC THENL [ASM_MESON_TAC[rank_size]; ALL_TAC] THEN
     FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[EVEN_EXISTS]) THEN
     REWRITE_TAC[GSYM (CONJUNCT1(SPEC `k:num` LUCAS_SIGNED_DOUBLE)); NUMBER_RULE `a divides a*b`];
     MATCH_MP_TAC POSITIVE_RANK_PERIOD THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `?k. n=SUC(2*k)` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
      [ASM_MESON_TAC[NOT_EVEN; ODD_EXISTS]; ALL_TAC] THEN
     REWRITE_TAC[GSYM (CONJUNCT2(SPEC `k:num` LUCAS_SIGNED_DOUBLE)); NUMBER_RULE `(a*b+1 == 1) (mod a)`]]);;

let DYADIC_DIVISOR_PERIOD = prove
  (`!j d. 0<j /\ 1<d /\ d divides lucas(2 EXP j) ==> least_fib_period d (2 EXP (SUC(SUC j)))`,
   REPEAT STRIP_TAC THEN GEN_REWRITE_TAC (RAND_CONV) [EXP] THEN MATCH_MP_TAC NEGATIVE_RANK_PERIOD THEN
   ASM_SIMP_TAC[DYADIC_DIVISOR_RANK; DYADIC_NEGATIVE_MULTIPLIER] THEN
   SUBGOAL_THEN `~(d=2)` ASSUME_TAC THENL
    [ASM_MESON_TAC[LUCAS_EVEN_IFF; PRIME_DIVEXP; rank_prime_three;
       prove(`~(3 divides 2)`, CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[])]; ASM_ARITH_TAC]);;

let FIB_RETURN_SHIFT = prove
  (`!d t. fib_return d t ==> !n. (fib(t+n) == fib n) (mod d)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[fib_return] THEN STRIP_TAC THEN MATCH_MP_TAC conv_two THEN
   REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[ADD_CLAUSES; fib; NUMBER_RULE `(x == 0) (mod d) <=> d divides x`];
     REWRITE_TAC[ADD_CLAUSES; ARITH_RULE `SUC 0=1`; fib] THEN ASM_REWRITE_TAC[];
     GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; conv_fstep] THEN NUMBER_TAC]);;

let FIB_PERIOD_TEST = prove
  (`!d t m. least_fib_period d t ==> (fib_return d m <=> t divides m)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[least_fib_period] THEN STRIP_TAC THEN
   SUBGOAL_THEN `!k n. (fib(k*t+n) == fib n) (mod d)` ASSUME_TAC THENL
    [INDUCT_TAC THENL [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; NUMBER_RULE `(x == x) (mod d)`]; ALL_TAC] THEN
     GEN_TAC THEN REWRITE_TAC[ARITH_RULE `SUC k*t+n=t+(k*t+n)`] THEN
     MP_TAC(SPECL [`d:num`;`t:num`] FIB_RETURN_SHIFT) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC `k*t+n:num`) THEN ASM_MESON_TAC[NUMBER_RULE
      `(a == b) (mod d) /\ (b == c) (mod d) ==> (a == c) (mod d)`]; ALL_TAC] THEN
   MP_TAC(SPECL [`m:num`;`t:num`] DIVISION) THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
   SUBGOAL_THEN `fib_return d m <=> fib_return d (m MOD t)` ASSUME_TAC THENL
    [FIRST_ASSUM(fun th -> let f = SPECL [`m DIV t`;`m MOD t`] th and
                              g = SPECL [`m DIV t`;`SUC(m MOD t)`] th in
      MP_TAC f THEN MP_TAC g) THEN
     REWRITE_TAC[ADD_CLAUSES; GSYM(ASSUME `m=m DIV t*t+m MOD t`); fib_return] THEN NUMBER_TAC;
     REWRITE_TAC[DIVIDES_MOD] THEN EQ_TAC THENL
      [DISCH_TAC THEN ASM_CASES_TAC `m MOD t=0` THEN ASM_REWRITE_TAC[] THEN
       SUBGOAL_THEN `t<=m MOD t` ASSUME_TAC THENL
        [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `~(a=0) ==> 0<a`];
         ASM_ARITH_TAC];
       DISCH_TAC THEN SUBGOAL_THEN `fib_return d (m MOD t)` ASSUME_TAC THENL
        [ASM_REWRITE_TAC[fib_return; ARITH_RULE `SUC 0=1`; fib; DIVIDES_0; NUMBER_RULE `(x == x) (mod d)`]; ASM_MESON_TAC[]]]]);;

let LUCAS_MODULUS_PERIOD_ALL = prove
  (`!n. least_fib_period (lucas n)
       (if n=0 then 3 else if n=1 then 1 else if EVEN n then 4*n else 2*n)`,
   GEN_TAC THEN ASM_CASES_TAC `n=0` THEN ASM_REWRITE_TAC[lucas] THENL
    [MATCH_MP_TAC POSITIVE_RANK_PERIOD THEN CONJ_TAC THENL
      [REWRITE_TAC[first_zero_index; rank_fib_even; DIVIDES_REFL; ARITH] THEN
       GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`3`;`m:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
       REWRITE_TAC[ARITH_RULE `3=SUC(SUC(SUC 0))`; conv_fstep; ARITH_RULE `SUC 0=1`; fib] THEN
       CONV_TAC NUM_REDUCE_CONV THEN NUMBER_TAC]; ALL_TAC] THEN
   ASM_CASES_TAC `n=1` THEN ASM_REWRITE_TAC[lucas] THENL
    [REWRITE_TAC[least_fib_period; fib_return; DIVIDES_1; NUMBER_RULE `(x == 1) (mod 1)`] THEN ARITH_TAC;
     MATCH_MP_TAC LUCAS_MODULUS_PERIOD THEN ASM_ARITH_TAC]);;
let PERIOD_FROM_RETURN = prove
  (`!d t. 0<t /\ fib_return d t ==> ?q. least_fib_period d q /\ q divides t`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `?q. 0<q /\ fib_return d q` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
   GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `q:num` THEN
   SUBGOAL_THEN `least_fib_period d q` ASSUME_TAC THENL
    [REWRITE_TAC[least_fib_period] THEN ASM_MESON_TAC[NOT_LE];
     ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FIB_PERIOD_TEST]]);;

let PRIME_POWER_PERIOD_CERTIFICATE = prove
  (`!d r p k. first_zero_index d r /\ prime p ==>
    (least_fib_period d (r*p EXP (SUC k)) <=>
     fib_return d (r*p EXP (SUC k)) /\ ~(fib_return d (r*p EXP k)))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `0<r /\ 2<=p` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[first_zero_index; PRIME_GE_2]; ALL_TAC] THEN
   SUBGOAL_THEN `0<r*p EXP k /\ r*p EXP k<r*p EXP (SUC k)` STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[LT_MULT_LCANCEL; LT_EXP; ARITH_RULE `0<x <=> ~(x=0)`; MULT_EQ_0; EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
   EQ_TAC THENL [REWRITE_TAC[least_fib_period] THEN ASM_MESON_TAC[NOT_LE]; STRIP_TAC] THEN
   MP_TAC(SPECL [`d:num`;`r*p EXP (SUC k)`] PERIOD_FROM_RETURN) THEN ASM_REWRITE_TAC[] THEN
   ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)] THEN
   SUBGOAL_THEN `r divides q` MP_TAC THENL
    [MP_TAC(SPECL [`d:num`;`r:num`;`q:num`] layer_index_hits) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[least_fib_period; fib_return];
     REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `b:num`)] THEN
   SUBGOAL_THEN `b divides p EXP (SUC k)` ASSUME_TAC THENL
    [MP_TAC(ASSUME `q divides (r*p EXP (SUC k))`) THEN PURE_REWRITE_TAC[ASSUME `q=r*b`] THEN
     ASM_SIMP_TAC[DIVIDES_LMUL2_EQ; ARITH_RULE `0<r ==> ~(r=0)`]; ALL_TAC] THEN
   SUBGOAL_THEN `?i. i<=SUC k /\ b=p EXP i` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THENL
    [MATCH_MP_TAC (fst(EQ_IMP_RULE (SPEC `b:num` (MATCH_MP (SPEC `p:num` (INST [`SUC k`,`k:num`] DIVIDES_PRIMEPOW)) (ASSUME `prime p`))))) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_CASES_TAC `i:num=SUC k` THENL [MP_TAC(ASSUME `least_fib_period d q`) THEN PURE_REWRITE_TAC[ASSUME `q=r*b`; ASSUME `b=p EXP i`; ASSUME `i=SUC k`] THEN REWRITE_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `q divides (r*p EXP k)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC (NUMBER_RULE `a divides b ==> (r*a) divides (r*b)`) THEN MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ASM_ARITH_TAC;
     MP_TAC(SPECL [`d:num`;`q:num`;`r*p EXP k`] FIB_PERIOD_TEST) THEN ASM_REWRITE_TAC[]]);;

let fp_balance = prove
  (`!n. fib n*lucas(SUC n)+lucas n*fib(SUC n)=2*fib(SUC(2*n))`,
   GEN_TAC THEN MP_TAC(AP_TERM `( * ) (fib(SUC n))` (SPEC `n:num` conv_trace)) THEN
   REWRITE_TAC[lp_odd_double; conv_lucas; EXP_2] THEN ARITH_TAC);;

let FIB_SIGNED_DOUBLE = prove
  (`!k. fib(SUC(2*(2*k)))=fib(2*k)*lucas(SUC(2*k))+1 /\
       fib(SUC(2*SUC(2*k)))+1=fib(SUC(2*k))*lucas(SUC(SUC(2*k)))`,
   GEN_TAC THEN MP_TAC(SPEC `k:num` LUCAS_SIGNED_DOUBLE) THEN
   MP_TAC(SPEC `2*k` fp_balance) THEN MP_TAC(SPEC `SUC(2*k)` fp_balance) THEN ARITH_TAC);;

let FIB_FIRST_HIT_SUCCESSOR = prove
  (`!n. 4<=n ==> fib(SUC n) MOD fib n=fib(n-1) /\ 1<fib(n-1) /\ fib(n-1)<fib n`,
   GEN_TAC THEN DISCH_TAC THEN
   SUBGOAL_THEN `SUC(n-1)=n /\ SUC(SUC(n-2))=n /\ SUC(n-2)=n-1 /\ ~(n-2=0) /\ 3<=n-1` STRIP_ASSUME_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `fib(n-1)<fib n` ASSUME_TAC THENL
    [MP_TAC(SPEC `n-2` conv_fstep) THEN MP_TAC(SPEC `n-2` rank_nonzero) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `1<fib(n-1)` ASSUME_TAC THENL
    [MP_TAC(SPECL [`3`;`n-1`] rank_mono) THEN ASM_REWRITE_TAC[] THEN
     ONCE_REWRITE_TAC[ARITH_RULE `3=SUC(SUC(SUC 0))`] THEN REWRITE_TAC[conv_fstep; ARITH_RULE `SUC 0=1`; fib] THEN ARITH_TAC; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `n-1` conv_fstep) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_SYM]);;

let fp_rank = prove
  (`!n. 4<=n ==> first_zero_index (fib n) n`,
   REPEAT STRIP_TAC THEN REWRITE_TAC[first_zero_index; DIVIDES_REFL] THEN
   CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
   ASM_CASES_TAC `n<=m` THEN ASM_REWRITE_TAC[] THEN
   MP_TAC(SPECL [`m:num`;`n-1`] rank_mono) THEN
   MP_TAC(SPECL [`fib n`;`fib m`] DIVIDES_LE) THEN
   MP_TAC(SPEC `m:num` rank_nonzero) THEN
   MP_TAC(SPEC `n:num` FIB_FIRST_HIT_SUCCESSOR) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let FIB_MODULUS_PERIOD = prove
  (`!n. 4<=n ==> least_fib_period (fib n) (if EVEN n then 2*n else 4*n)`,
   GEN_TAC THEN DISCH_TAC THEN
   SUBGOAL_THEN `first_zero_index (fib n) n` ASSUME_TAC THENL [ASM_SIMP_TAC[fp_rank]; ALL_TAC] THEN
   MP_TAC(SPEC `n:num` FIB_FIRST_HIT_SUCCESSOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   SUBGOAL_THEN `fib n divides fib(2*n)` ASSUME_TAC THENL [REWRITE_TAC[FIB_DOUBLE_LUCAS; NUMBER_RULE `a divides a*b`]; ALL_TAC] THEN
   COND_CASES_TAC THENL
    [MP_TAC(SPECL [`fib n`;`n:num`;`2`;`0`] PRIME_POWER_PERIOD_CERTIFICATE) THEN
     ASM_REWRITE_TAC[PRIME_2; EXP; MULT_CLAUSES; ARITH_RULE `n*2=2*n`] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     REWRITE_TAC[fib_return] THEN ASM_REWRITE_TAC[DIVIDES_REFL] THEN CONJ_TAC THENL
      [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[EVEN_EXISTS]) THEN
       REWRITE_TAC[CONJUNCT1(SPEC `k:num` FIB_SIGNED_DOUBLE); NUMBER_RULE `(a*b+1 == 1) (mod a)`];
       REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE `1<a /\ a<b ==> 1<b`] THEN ASM_ARITH_TAC];
     MP_TAC(SPECL [`fib n`;`n:num`;`2`;`1`] PRIME_POWER_PERIOD_CERTIFICATE) THEN
     ASM_REWRITE_TAC[PRIME_2; EXP; EXP_1; ARITH; ARITH_RULE `n*4=2*(2*n) /\ n*2=2*n /\ 4*n=2*(2*n)`] THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MATCH_MP_TAC DOUBLE_SIGN_RETURN THEN
     ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
      [ASM_ARITH_TAC; FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[NOT_EVEN; ODD_EXISTS]) THEN
       REWRITE_TAC[CONJUNCT2(SPEC `k:num` FIB_SIGNED_DOUBLE); NUMBER_RULE `a divides a*b`]]]);;


let fp_period_unique = prove
  (`!d a b. least_fib_period d a /\ least_fib_period d b ==> a=b`,
   REWRITE_TAC[least_fib_period] THEN MESON_TAC[LE_ANTISYM]);;

let fp_small = prove
  (`fib 1=1 /\ fib 2=1 /\ fib 3=2`,
   MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPEC `0` conv_fstep)) THEN
   MP_TAC(CONV_RULE NUM_REDUCE_CONV (SPEC `1` conv_fstep)) THEN
   REWRITE_TAC[fib] THEN ARITH_TAC);;

let FIB_MODULUS_PERIOD_ALL = prove
  (`!n t. least_fib_period (fib n) t <=>
     0<n /\ t=(if n<=2 then 1 else if n=3 then 3 else if EVEN n then 2*n else 4*n)`,
   REPEAT GEN_TAC THEN ASM_CASES_TAC `n=0` THENL
    [ASM_REWRITE_TAC[fib; ARITH; least_fib_period; fib_return; NUMBER_RULE `0 divides x <=> x=0`] THEN
     MP_TAC(SPEC `t:num` rank_nonzero) THEN ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `0<n` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
   SUBGOAL_THEN `least_fib_period (fib n)
     (if n<=2 then 1 else if n=3 then 3 else if EVEN n then 2*n else 4*n)` ASSUME_TAC THENL
    [ASM_CASES_TAC `n<=2` THEN ASM_REWRITE_TAC[] THENL
      [SUBGOAL_THEN `fib n=1` SUBST1_TAC THENL
        [SUBGOAL_THEN `n=1 \/ n=2` STRIP_ASSUME_TAC THENL
          [ASM_ARITH_TAC; ASM_REWRITE_TAC[fib]; ASM_REWRITE_TAC[fp_small]];
         MP_TAC(SPEC `1` LUCAS_MODULUS_PERIOD_ALL) THEN REWRITE_TAC[lucas; ARITH]];
       ASM_CASES_TAC `n=3` THEN ASM_REWRITE_TAC[] THENL
        [REWRITE_TAC[fp_small] THEN
         MP_TAC(SPEC `0` LUCAS_MODULUS_PERIOD_ALL) THEN REWRITE_TAC[lucas; ARITH];
         MATCH_MP_TAC FIB_MODULUS_PERIOD THEN ASM_ARITH_TAC]];
     ASM_MESON_TAC[fp_period_unique]]);;

let LUCAS_FIB_ADD_COORDINATES = prove
 (`!m n. 2*lucas(m+n)=lucas m*lucas n+5*fib m*fib n /\
         2*fib(m+n)=fib m*lucas n+lucas m*fib n`,
  GEN_TAC THEN MATCH_MP_TAC conv_two THEN CONJ_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;fib;lucas] THEN ARITH_TAC;ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `m:num` conv_trace) THEN REWRITE_TAC[ADD_CLAUSES;conv_lucas;
      ARITH_RULE `SUC 0=1`;fib;lucas] THEN ARITH_TAC;
    REWRITE_TAC[ADD_CLAUSES;conv_fstep;conv_lstep] THEN ARITH_TAC]);;

let FIB_MULTIPLE_EXPANSION = prove
 (`!m k. ?a b.
    2 EXP (SUC k)*lucas(m*SUC k)=2*lucas m EXP (SUC k)+fib m EXP 2*a /\
    2 EXP (SUC k)*fib(m*SUC k)=2*SUC k*fib m*lucas m EXP k+fib m EXP 3*b`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0`;`0`] THEN REWRITE_TAC[EXP;MULT_CLAUSES;ADD_CLAUSES] THEN ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`lucas m*a+5*(2*SUC k*lucas m EXP k+fib m EXP 2*b)`;`a+lucas m*b`] THEN
    REWRITE_TAC[ARITH_RULE `m*SUC(SUC k)=m*SUC k+m`; prove(`2 EXP SUC(SUC k)*v=2 EXP SUC k*(2*v)`,REWRITE_TAC[EXP] THEN ARITH_TAC);
      CONJUNCT1(SPECL [`m*SUC k`;`m:num`] LUCAS_FIB_ADD_COORDINATES);
      CONJUNCT2(SPECL [`m*SUC k`;`m:num`] LUCAS_FIB_ADD_COORDINATES)] THEN
    SUBGOAL_THEN `!c x y z w l f a b. c*x=2*l*z+f EXP 2*a /\ c*y=2*w*f*z+f EXP 3*b ==>
      c*(x*l+5*y*f)=2*l*(l*z)+f EXP 2*(l*a+5*(2*w*z+f EXP 2*b)) /\
      c*(y*l+x*f)=2*(w+1)*f*(l*z)+f EXP 3*(a+l*b)` MP_TAC THENL
     [CONV_TAC NUM_RING;
      DISCH_THEN(MP_TAC o SPECL [`2 EXP SUC k`;`lucas(m*SUC k)`;`fib(m*SUC k)`;
       `lucas m EXP k`;`SUC k`;`lucas m`;`fib m`;`a:num`;`b:num`]) THEN ASM_REWRITE_TAC[GSYM EXP;ADD1] THEN ARITH_TAC]]);;

let FIB_QUOTIENT_SQUARE_TEST = prove
 (`!p m k h. prime p /\ 2<p /\ 0<m /\ p divides fib m /\ h divides p EXP 2 ==>
    (h divides (fib(m*k) DIV fib m) <=> h divides k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i:num` SUBST1_TAC) (SPEC `k:num` num_CASES) THENL
   [REWRITE_TAC[MULT_CLAUSES;fib;DIV_0;DIVIDES_0];ALL_TAC] THEN
  ABBREV_TAC `q=fib(m*SUC i) DIV fib m` THEN
  SUBGOAL_THEN `q*fib m=fib(m*SUC i)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN
    MATCH_MP_TAC layer_fib_dvd THEN MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`;`i:num`] FIB_MULTIPLE_EXPANSION) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `2 EXP SUC i*q=2*SUC i*lucas m EXP i+fib m EXP 2*b` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(fib m=0)` ASSUME_TAC THENL [ASM_MESON_TAC[rank_nonzero;LT_NZ];ALL_TAC] THEN
    MATCH_MP_TAC(NUM_RING `!f:num. ~(f=0) /\ f*x=f*y ==> x=y`) THEN EXISTS_TAC `fib m` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`q:num`;`fib m`;`fib(m*SUC i)`;`2 EXP SUC i`;`SUC i`;`lucas m EXP i`;`b:num`]
      (NUM_RING `!q f v c k z b. q*f=v /\ c*v=2*k*f*z+f EXP 3*b ==> f*(c*q)=f*(2*k*z+f EXP 2*b)`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,2) /\ coprime(p,lucas m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME;ARITH_RULE `0<2`];ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    SUBGOAL_THEN `p divides gcd(fib m,lucas m)` MP_TAC THENL [ASM_REWRITE_TAC[DIVIDES_GCD];ALL_TAC] THEN
    REWRITE_TAC[FIB_LUCAS_GCD] THEN REWRITE_TAC[DIVIDES_GCD] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE o CONJUNCT2) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `coprime(h,2) /\ coprime(h,lucas m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC COPRIME_DIVISORS THENL
     [MAP_EVERY EXISTS_TAC [`p EXP 2`;`2`]; MAP_EVERY EXISTS_TAC [`p EXP 2`;`lucas m`]] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL;COPRIME_LEXP];ALL_TAC] THEN
  SUBGOAL_THEN `h divides fib m EXP 2*b` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_RMUL THEN TRANS_TAC DIVIDES_TRANS `p EXP 2` THEN
    ASM_SIMP_TAC[DIVIDES_EXP];ALL_TAC] THEN
  MP_TAC(SPECL [`h:num`;`2 EXP SUC i`;`q:num`;`2`;`SUC i`;`lucas m EXP i`;`fib m EXP 2*b`]
   (NUMBER_RULE `!h a q c k z e. coprime(h,a) /\ coprime(h,c) /\ coprime(h,z) /\
     h divides e /\ a*q=c*k*z+e ==> (h divides q <=> h divides k)`)) THEN
  ASM_SIMP_TAC[COPRIME_REXP]);;

let lte_short = prove
 (`!p m k. prime p /\ 2<p /\ 0<m /\ 0<k /\ p divides fib m /\ ~(p EXP 2 divides k) ==>
    index p (fib(m*k))=index p (fib m)+index p k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `q=fib(m*k) DIV fib m` THEN
  SUBGOAL_THEN `q*fib m=fib(m*k)` (LABEL_TAC "factor") THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN MATCH_MP_TAC layer_fib_dvd THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `~(fib m=0) /\ ~(fib(m*k)=0) /\ ~(q=0) /\ ~(k=0) /\ ~(p=1)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `0<fib m /\ 0<fib(m*k)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC rank_nonzero THEN ASM_SIMP_TAC[GSYM LT_NZ;LT_MULT];ALL_TAC] THEN
    SUBGOAL_THEN `0<q*fib m` MP_TAC THENL [USE_THEN "factor" SUBST1_TAC THEN ASM_REWRITE_TAC[];REWRITE_TAC[LT_MULT] THEN ASM_ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `!h. h divides p EXP 2 ==> (h divides q <=> h divides k)` (LABEL_TAC "test") THENL
   [EXPAND_TAC "q" THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FIB_QUOTIENT_SQUARE_TEST THEN EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `index p q=index p k` ASSUME_TAC THENL
   [SUBGOAL_THEN `(index p q=0 <=> index p k=0)` ASSUME_TAC THENL
     [USE_THEN "test" (MP_TAC o SPEC `p:num`) THEN
      REWRITE_TAC[EXP_2;NUMBER_RULE `p divides p*p`] THEN ASM_REWRITE_TAC[INDEX_EQ_0] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(2<=index p q) /\ ~(2<=index p k)` MP_TAC THENL
     [USE_THEN "test" (MP_TAC o SPEC `p EXP 2`) THEN REWRITE_TAC[DIVIDES_REFL] THEN
      UNDISCH_TAC `~(p EXP 2 divides k)` THEN ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN MESON_TAC[];
      ASM_ARITH_TAC];
    USE_THEN "factor" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[INDEX_MUL;ADD_SYM]]);;

let FIB_ODD_PRIME_LTE = prove
 (`!p m k. prime p /\ 2<p /\ 0<m /\ 0<k /\ p divides fib m ==>
     index p (fib(m*k))=index p (fib m)+index p k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`;`p:num`] INDEX_DECOMPOSITION) THEN
  ASM_SIMP_TAC[ARITH_RULE `0<k ==> ~(k=0)`;ARITH_RULE `2<p ==> ~(p=1)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0<u /\ ~(p EXP 2 divides u) /\ ~(p EXP 2 divides p)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [UNDISCH_TAC `p EXP (index p k)*u=k` THEN ASM_CASES_TAC `u=0` THEN ASM_REWRITE_TAC[MULT_CLAUSES;LT_NZ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_RMUL2) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`p:num`;`1`;`p:num`] DIVIDES_LMUL2_EQ) THEN ASM_SIMP_TAC[MULT_CLAUSES;DIVIDES_ONE;PRIME_IMP_NZ;ARITH_RULE `2<p ==> ~(p=1)`]];ALL_TAC] THEN
  SUBGOAL_THEN `!e n. 0<n /\ p divides fib n ==>
     index p (fib(n*(p EXP e*u)))=index p (fib n)+e` MP_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `n:num` THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[EXP;MULT_CLAUSES;ADD_CLAUSES] THEN
      SUBGOAL_THEN `index p u=0` ASSUME_TAC THENL [ASM_REWRITE_TAC[INDEX_EQ_0];ALL_TAC] THEN
      MP_TAC(SPECL [`p:num`;`n:num`;`u:num`] lte_short) THEN ASM_REWRITE_TAC[ADD_CLAUSES];
      REWRITE_TAC[EXP;ARITH_RULE `n*((p*t)*u)=(n*p)*(t*u)`] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n*p:num` o check (is_forall o concl)) THEN
      SUBGOAL_THEN `p divides fib(n*p)` ASSUME_TAC THENL
       [TRANS_TAC DIVIDES_TRANS `fib n` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC layer_fib_dvd THEN
        REWRITE_TAC[NUMBER_RULE `n divides n*p`];ALL_TAC] THEN
      MP_TAC(SPECL [`p:num`;`n:num`;`p:num`] lte_short) THEN
      ASM_SIMP_TAC[LT_MULT;INDEX_REFL;ARITH_RULE `2<p ==> 0<p /\ ~(p<=1)`] THEN ARITH_TAC];
    DISCH_THEN(MP_TAC o SPECL [`index p k`;`m:num`]) THEN ASM_REWRITE_TAC[]]);;

let FIB_VALUATION_FROM_RANK = prove
 (`!p r n. prime p /\ 2<p /\ first_zero_index p r /\ 0<n ==>
    index p (fib n)=if r divides n then index p (fib r)+index p (n DIV r) else 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `r*(n DIV r)=n` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT];ALL_TAC] THEN
    SUBGOAL_THEN `0<r*(n DIV r)` MP_TAC THENL [ASM_REWRITE_TAC[];REWRITE_TAC[LT_MULT] THEN STRIP_TAC] THEN
    MP_TAC(SPECL [`p:num`;`r:num`;`n DIV r`] FIB_ODD_PRIME_LTE) THEN
    SUBGOAL_THEN `p divides fib r` ASSUME_TAC THENL [ASM_MESON_TAC[first_zero_index];ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`p:num`;`r:num`;`n:num`] layer_index_hits) THEN ASM_REWRITE_TAC[INDEX_EQ_0] THEN MESON_TAC[]]);;

let LUCAS_VALUATION_FROM_RANK = prove
 (`!p r n. prime p /\ 2<p /\ first_zero_index p r /\ 0<n ==>
    index p (lucas n)=if r divides 2*n /\ ~(r divides n) then
       index p (fib r)+index p ((2*n) DIV r) else 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `r divides n` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `p divides fib n` ASSUME_TAC THENL [MP_TAC(SPECL [`p:num`;`r:num`;`n:num`] layer_index_hits) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    REWRITE_TAC[INDEX_EQ_0] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `p divides gcd(fib n,lucas n)` MP_TAC THENL [ASM_REWRITE_TAC[DIVIDES_GCD];ALL_TAC] THEN
    REWRITE_TAC[FIB_LUCAS_GCD] THEN REWRITE_TAC[DIVIDES_GCD] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE o CONJUNCT2) THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `index p (fib n)=0` ASSUME_TAC THENL [MP_TAC(SPECL [`p:num`;`r:num`;`n:num`] layer_index_hits) THEN ASM_REWRITE_TAC[INDEX_EQ_0] THEN MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`;`r:num`;`2*n`] FIB_VALUATION_FROM_RANK) THEN
    SUBGOAL_THEN `~(lucas n=0) /\ ~(fib n=0)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `0<fib n` ASSUME_TAC THENL [MATCH_MP_TAC rank_nonzero THEN ASM_ARITH_TAC;ALL_TAC] THEN
      CONJ_TAC THENL [MP_TAC(SPEC `n:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC)) THEN REWRITE_TAC[lucas;conv_lucas] THEN MP_TAC(SPEC `j:num` rank_pos) THEN ARITH_TAC; ASM_ARITH_TAC];
      ASM_SIMP_TAC[LT_MULT;ARITH;FIB_DOUBLE_LUCAS;INDEX_MUL;ADD_CLAUSES]]]);;

let dyadic_small_values =
  let steps th = map (fun k -> CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral k) th)) (0--4) in
  prove(`fib 5=5 /\ fib 6=8 /\ fib 3=2 /\ lucas 3=4 /\ lucas 0=2`,
        REWRITE_TAC(fib::lucas::(steps conv_fstep @ steps conv_lstep)) THEN CONV_TAC NUM_REDUCE_CONV);;

let SIX_STEP_MOD_EIGHT = prove
 (`!u:num->num. (!n. u(SUC(SUC n))=u n+u(SUC n)) ==> !n. u(n+6) MOD 8=(5*u n) MOD 8`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`;`5`] (MATCH_MP (SPEC `u:num->num` rank_addition) (ASSUME `!n. u(SUC(SUC n))=u n+u(SUC n)`))) THEN
  REWRITE_TAC[ARITH_RULE `SUC(n+5)=n+6`;ARITH_RULE `SUC 5=6`;dyadic_small_values] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MOD_MULT_ADD]);;

let DYADIC_SEED_RESIDUES = prove
 (`!k. fib(6*k+3) MOD 8=2 /\ lucas(6*k+3) MOD 8=4 /\ lucas(6*k) MOD 8=2`,
  let fs = MATCH_MP (SPEC `fib:num->num` SIX_STEP_MOD_EIGHT) conv_fstep
  and ls = MATCH_MP (SPEC `lucas:num->num` SIX_STEP_MOD_EIGHT) conv_lstep in
  INDUCT_TAC THENL [REWRITE_TAC[MULT_CLAUSES;ADD_CLAUSES;dyadic_small_values] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `6*SUC k+3=(6*k+3)+6`;ARITH_RULE `6*SUC k=6*k+6`] THEN
  REWRITE_TAC[fs;ls] THEN ONCE_REWRITE_TAC[GSYM MOD_MULT_RMOD] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let dyadic_small_order = prove
 (`!x. (x MOD 8=2 ==> index 2 x=1) /\ (x MOD 8=4 ==> index 2 x=2)`,
  let v2 = CONV_RULE NUM_REDUCE_CONV (SPEC `2` INDEX_REFL) in
  let v4 = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[PRIME_2;v2]
    (SPECL [`2`;`2`;`2`] INDEX_EXP)) in
  let lift n = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[v2;v4]
    (SPECL [`2`;`x DIV 8`;n;`3`] (CONJUNCT1 INDEX_MULT_ADD))) in
  GEN_TAC THEN MP_TAC(SPECL [`x:num`;`8`] DIVISION) THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `x=8*(x DIV 8)+2` SUBST1_TAC THENL [ASM_ARITH_TAC;ACCEPT_TAC(lift `2`)];
    SUBGOAL_THEN `x=8*(x DIV 8)+4` SUBST1_TAC THENL [ASM_ARITH_TAC;MP_TAC(lift `4`) THEN REWRITE_TAC[v4]]]);;

let dyadic_odd_triple = prove
 (`!n. 3 divides n /\ ~(6 divides n) ==> ?j. n=6*j+3`,
  GEN_TAC THEN REWRITE_TAC[divides] THEN DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `s:num`) ASSUME_TAC) THEN
  MP_TAC(SPEC `s:num` EVEN_OR_ODD) THEN REWRITE_TAC[EVEN_EXISTS;ODD_EXISTS] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `j:num`)) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o REWRITE_RULE[NOT_EXISTS_THM] o check (is_neg o concl)) THEN ASM_ARITH_TAC;
    EXISTS_TAC `j:num` THEN ASM_ARITH_TAC]);;

let LUCAS_TWO_VALUATION = prove
 (`!n. index 2 (lucas n)=if 6 divides n then 1 else if 3 divides n then 2 else 0`,
  GEN_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
    MP_TAC(SPEC `k:num` DYADIC_SEED_RESIDUES) THEN MESON_TAC[dyadic_small_order];
    COND_CASES_TAC THENL
     [MP_TAC(SPEC `n:num` dyadic_odd_triple) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN MP_TAC(SPEC `k:num` DYADIC_SEED_RESIDUES) THEN MESON_TAC[dyadic_small_order];
      ASM_REWRITE_TAC[INDEX_EQ_0;LUCAS_EVEN_IFF;ARITH]]]);;

let FIB_TWO_VALUATION = prove
 (`!n. 0<n ==> index 2 (fib n)=
    if 6 divides n then index 2 n+2 else if 3 divides n then 1 else 0`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ind") THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` (LABEL_TAC "six") o REWRITE_RULE[divides] o check (can (term_match [] `6 divides n`) o concl)) THEN
    ABBREV_TAC `t=3*j` THEN SUBGOAL_THEN `2*t=n /\ 0<t /\ t<n /\ 3 divides t` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[NUMBER_RULE `3 divides 3*j`] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    REMOVE_THEN "six" (K ALL_TAC) THEN
    SUBGOAL_THEN `index 2 n=1+index 2 t` ASSUME_TAC THENL
     [MP_TAC(SPECL [`2`;`t:num`] (INST [`2`,`p:num`] INDEX_MUL)) THEN
      ANTS_TAC THENL [REWRITE_TAC[PRIME_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `2*t=n`;CONV_RULE NUM_REDUCE_CONV (SPEC `2` INDEX_REFL)];ALL_TAC] THEN
    SUBGOAL_THEN `~(fib t=0) /\ ~(lucas t=0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[rank_nonzero;LT_NZ];ALL_TAC] THEN
      MP_TAC(SPEC `t:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
      REWRITE_TAC[lucas;conv_lucas] THEN MP_TAC(SPEC `i:num` rank_pos) THEN ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `index 2 (fib n)=index 2 (fib t)+index 2 (lucas t)` ASSUME_TAC THENL
     [MP_TAC(AP_TERM `index 2` (SPEC `t:num` FIB_DOUBLE_LUCAS)) THEN
      ASM_SIMP_TAC[INDEX_MUL;PRIME_2];ALL_TAC] THEN
    ASM_CASES_TAC `6 divides t` THENL
     [ALL_TAC; SUBGOAL_THEN `index 2 t=0` ASSUME_TAC THENL
       [REWRITE_TAC[INDEX_EQ_0] THEN ASM_MESON_TAC[CONV_RULE (DEPTH_CONV COPRIME_CONV THENC NUM_REDUCE_CONV) (SPECL [`2`;`3`;`t:num`] DIVIDES_MUL)];ALL_TAC]] THEN
    USE_THEN "ind" (MP_TAC o (fun th -> MATCH_MP (MATCH_MP (SPEC `t:num` th) (ASSUME `t<n`)) (ASSUME `0<t`))) THEN
    MP_TAC(SPEC `t:num` LUCAS_TWO_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    COND_CASES_TAC THENL
     [MP_TAC(SPEC `n:num` dyadic_odd_triple) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN MP_TAC(SPEC `j:num` DYADIC_SEED_RESIDUES) THEN MESON_TAC[dyadic_small_order];
      ASM_REWRITE_TAC[INDEX_EQ_0;rank_fib_even;ARITH]]]);;

let first_from_divisibility = prove
 (`!d r. 0<r /\ (!n. 0<n ==> (d divides fib n <=> r divides n)) ==> first_zero_index d r`,
  REWRITE_TAC[first_zero_index] THEN MESON_TAC[DIVIDES_REFL;DIVIDES_LE;LT_NZ]);;

let TWO_POWER_RANK = prove
 (`!j. first_zero_index (2 EXP (SUC j)) (if j=0 then 3 else 6*2 EXP (j-2))`,
  let v3 = prove(`index 2 3=0`,REWRITE_TAC[INDEX_EQ_0] THEN CONV_TAC (DEPTH_CONV DIVIDES_CONV THENC NUM_REDUCE_CONV)) in
  let v6 = CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[PRIME_2;v3;INDEX_REFL;ARITH]
    (SPECL [`2`;`3`] (INST [`2`,`p:num`] INDEX_MUL))) in
  INDUCT_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP (SUC 0)=2`] THEN MATCH_MP_TAC first_from_divisibility THEN REWRITE_TAC[rank_fib_even;ARITH];
    REWRITE_TAC[NOT_SUC] THEN MATCH_MP_TAC first_from_divisibility THEN CONJ_TAC THENL
     [REWRITE_TAC[LT_MULT;ARITH_RULE `0<x <=> ~(x=0)`;EXP_EQ_0;ARITH];ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN SUBGOAL_THEN `~(fib n=0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[rank_nonzero;LT_NZ];ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [PRIMEPOW_DIVIDES_INDEX] THEN ASM_REWRITE_TAC[ARITH] THEN
    ASM_SIMP_TAC[FIB_TWO_VALUATION] THEN ASM_CASES_TAC `6 divides n` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[divides] o check (can (term_match [] `6 divides n`) o concl)) THEN
      SUBGOAL_THEN `~(k=0)` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES;LT_REFL];ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_LMUL2_EQ;INDEX_MUL;PRIME_2;ARITH;v6;PRIMEPOW_DIVIDES_INDEX] THEN ARITH_TAC;
      SUBGOAL_THEN `~((6*2 EXP (SUC j-2)) divides n)` ASSUME_TAC THENL
       [ASM_MESON_TAC[DIVIDES_RMUL2];ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ARITH_TAC]]]);;

let ODD_PRIME_POWER_RANK = prove
 (`!p r j. prime p /\ 2<p /\ first_zero_index p r ==>
    first_zero_index (p EXP (SUC j)) (r*p EXP (SUC j-index p (fib r)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<r /\ ~(r=0) /\ ~(p=1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[first_zero_index;LT_NZ;ARITH_RULE `2<p ==> ~(p=1)`];ALL_TAC] THEN
  MATCH_MP_TAC first_from_divisibility THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[LT_MULT;ARITH_RULE `0<x <=> ~(x=0)`;EXP_EQ_0] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN SUBGOAL_THEN `~(fib n=0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[rank_nonzero;LT_NZ];ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [PRIMEPOW_DIVIDES_INDEX] THEN ASM_REWRITE_TAC[] THEN
  SUBST1_TAC (MATCH_MP (SPECL [`p:num`;`r:num`;`n:num`] FIB_VALUATION_FROM_RANK)
    (end_itlist CONJ (map ASSUME [`prime p`;`2<p`;`first_zero_index p r`;`0<n`]))) THEN
  ASM_CASES_TAC `r divides n` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[divides] o check (can (term_match [] `r divides n`) o concl)) THEN
    SUBGOAL_THEN `~(k=0)` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES;LT_REFL];ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT;DIVIDES_LMUL2_EQ;PRIMEPOW_DIVIDES_INDEX] THEN ARITH_TAC;
    SUBGOAL_THEN `~((r*p EXP (SUC j-index p (fib r))) divides n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_RMUL2];ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

(* A proper divisor of n divides n/t for some prime factor t. *)
let rank_prime_cover = prove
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

let RANK_PRIME_FACTOR_TEST = prove
 (`!d n. 0<n ==> (first_zero_index d n <=> d divides fib n /\
       (!k q. prime q /\ n=k*q ==> ~(d divides fib k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[first_zero_index] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `0<k /\ k<n` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `0<k` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_EQ_0;LT_NZ];ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `k=k*1`] THEN
      ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=t ==> 1<t`;LT_NZ];
      ASM_MESON_TAC[NOT_LE]];
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN ASM_CASES_TAC `n<=m:num` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `g=gcd(n,m)` THEN
    SUBGOAL_THEN `g divides n /\ g divides m /\ d divides fib g` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[GCD;GSYM rank_gcd_fib;DIVIDES_GCD];ALL_TAC] THEN
    SUBGOAL_THEN `~(g:num=n)` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_LE;LT_NZ];ALL_TAC] THEN
    MP_TAC(SPECL [`g:num`;`n:num`] rank_prime_cover) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)) THEN
    ASM_MESON_TAC[layer_fib_dvd;DIVIDES_TRANS]]);;

let SEMIPRIME_RANK_IFF = prove
 (`!a b d. prime a /\ prime b ==> (first_zero_index d (a*b) <=>
      d divides fib(a*b) /\ ~(d divides fib a) /\ ~(d divides fib b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<a*b` ASSUME_TAC THENL [REWRITE_TAC[LT_MULT] THEN ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=a ==> 0<a`];ALL_TAC] THEN
  ASM_SIMP_TAC[RANK_PRIME_FACTOR_TEST] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[MULT_SYM];REPEAT GEN_TAC THEN STRIP_TAC] THEN
  SUBGOAL_THEN `q divides (a*b)` ASSUME_TAC THENL [ASM_REWRITE_TAC[NUMBER_RULE `q divides k*q`];ALL_TAC] THEN
  SUBGOAL_THEN `(q:num)=a \/ q=b` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`;`a:num`;`b:num`] PRIME_DIVPROD) THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    MP_TAC(CONV_RULE (LAND_CONV(REWR_CONV MULT_SYM)) (ASSUME `a*b=k*q`)) THEN ASM_REWRITE_TAC[EQ_MULT_RCANCEL] THEN ASM_MESON_TAC[PRIME_0];
    MP_TAC(ASSUME `a*b=k*q`) THEN REWRITE_TAC[ASSUME `q=b:num`;EQ_MULT_RCANCEL] THEN ASM_MESON_TAC[PRIME_0]]);;

let PRIME_INDEX_DIVISOR_RANK = prove
 (`!n d. prime n /\ 1<d /\ d divides fib n ==> first_zero_index d n`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`n:num`;`0`;`d:num`] PRIME_POWER_RANK_IFF) THEN
  ASM_SIMP_TAC[EXP;MULT_CLAUSES;ARITH;fib;DIVIDES_ONE;ARITH_RULE `1<d ==> ~(d=1)`]);;

let PRIME_INDEX_PRIMITIVE_EXISTS = prove
 (`!n. prime n /\ 3<=n ==> ?p. prime p /\ first_zero_index p n`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`3`;`n:num`] rank_mono) THEN
  ASM_REWRITE_TAC[dyadic_small_values] THEN DISCH_TAC THEN MP_TAC(SPEC `fib n` PRIME_FACTOR) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;ASM_MESON_TAC[PRIME_INDEX_DIVISOR_RANK;PRIME_GE_2;ARITH_RULE `2<=p ==> 1<p`]]);;

let TWICE_PRIME_LUCAS_RANK = prove
 (`!n d. prime n /\ 2<d /\ d divides lucas n ==> first_zero_index d (2*n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SEMIPRIME_RANK_IFF;PRIME_2;FIB_DOUBLE_LUCAS;DIVIDES_LMUL;fp_small;DIVIDES_ONE;DIVIDES_1] THEN
  SUBGOAL_THEN `~(d divides fib n)` ASSUME_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `d divides gcd(fib n,lucas n)` MP_TAC THENL [ASM_REWRITE_TAC[DIVIDES_GCD];ALL_TAC] THEN
    REWRITE_TAC[FIB_LUCAS_GCD] THEN REWRITE_TAC[DIVIDES_GCD] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE o CONJUNCT2) THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let TWICE_PRIME_PRIMITIVE_EXISTS = prove
 (`!n. prime n /\ 3<n ==> ?p. prime p /\ p divides lucas n /\ first_zero_index p (2*n)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` rank_size) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;STRIP_TAC] THEN MP_TAC(SPEC `lucas n` PRIME_FACTOR) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC;DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TWICE_PRIME_LUCAS_RANK THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `~(p=2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN SUBGOAL_THEN `3 divides n` ASSUME_TAC THENL
     [ASM_MESON_TAC[LUCAS_EVEN_IFF];MP_TAC(SPECL [`3`;`n:num`] DIVIDES_PRIME_PRIME) THEN ASM_REWRITE_TAC[rank_prime_three] THEN ASM_ARITH_TAC];
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* Elementary sequence identities and explicit first-zero certificates. *)
let WINDOW_SUM = prove
 (`!u:num->num. (!j. u(SUC(SUC j))=u j+u(SUC j)) ==> !n k.
    cprefix (\i. u(n+i)) k+u(SUC n)=u(SUC(n+k))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[cprefix;ADD_CLAUSES] THEN ASM_ARITH_TAC);;

let STRIDE_SUM = prove
 (`!u:num->num. (!j. u(SUC(SUC j))=u j+u(SUC j)) ==> !n k.
    cprefix (\i. u(SUC(n+2*i))) k+u n=u(n+2*k)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[cprefix;ARITH_RULE `2*SUC k=SUC(SUC(2*k))`;MULT_CLAUSES;ADD_CLAUSES] THEN ASM_ARITH_TAC);;

let SQUARE_SUM = prove
 (`!u:num->num. (!j. u(SUC(SUC j))=u j+u(SUC j)) ==> !n k.
    cprefix (\i. u(SUC(n+i)) EXP 2) k+u n*u(SUC n)=u(n+k)*u(SUC(n+k))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`n:num`;`n:num`;`k:num`] (MATCH_MP (SPECL [`u:num->num`;`u:num->num`] MIXED_WINDOW_SUM)
    (CONJ (ASSUME `!j. u(SUC(SUC j))=u j+u(SUC j)`) (ASSUME `!j. u(SUC(SUC j))=u j+u(SUC j)`)))) THEN
  REWRITE_TAC[EXP_2] THEN ARITH_TAC);;

(* Load arithmetic and analysis before the Fibonacci companion binds EVEN_DOUBLE. *)
needs "Library/multiplicative.ml";;
needs "Library/transc.ml";;
prioritize_num();;

let EVEN_DOUBLE = prove
 (`!n. fib(SUC(SUC(n+n)))=fib(SUC n)*(fib n+fib(SUC(SUC n)))`,
  GEN_TAC THEN MP_TAC(SPECL [`SUC n`;`n:num`] rank_fib_add) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN ARITH_TAC);;

let GCD_SHIFT = prove
 (`!u:num->num. (!j. u(SUC(SUC j))=u j+u(SUC j)) ==> !n k.
    gcd(u(n+k),u(SUC(n+k)))=gcd(u n,u(SUC n))`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ADD_CLAUSES;GCD_ADD] THEN ASM_MESON_TAC[GCD_SYM]);;

let COMMON_DIVISOR = prove
 (`!u:num->num. (!j. u(SUC(SUC j))=u j+u(SUC j)) ==> !n k d.
     (d divides u(n+k) /\ d divides u(SUC(n+k)) <=> d divides u n /\ d divides u(SUC n))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM DIVIDES_GCD;GCD_SHIFT]);;

let LUCAS_COPRIME = prove
 (`!n. gcd(lucas n,lucas(SUC n))=1`,
  GEN_TAC THEN MP_TAC(SPECL [`0`;`n:num`] (MATCH_MP (SPEC `lucas:num->num` GCD_SHIFT) conv_lstep)) THEN
  REWRITE_TAC[ADD_CLAUSES;ARITH_RULE `SUC 0=1`;lucas;GCD_1]);;

let FIB_GCD_REMAINDER = prove
 (`!m n. gcd(fib m,fib(n MOD m))=gcd(fib m,fib n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rank_gcd_fib] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`n:num`;`m:num`] DIVISION_0) THEN
  MESON_TAC[NUMBER_RULE `gcd(m,q*m+r)=gcd(m,r)`;MOD_ZERO]);;

let FIB_SHARED_DIVISOR = prove
 (`!m n d. d divides fib(gcd(m,n)) <=> d divides fib m /\ d divides fib n`,
  REWRITE_TAC[GSYM rank_gcd_fib;DIVIDES_GCD]);;

let SIMULTANEOUS_RANKS = prove
 (`!a b r s n. first_zero_index a r /\ first_zero_index b s ==>
    (a divides fib n /\ b divides fib n <=> lcm(r,s) divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LCM_DIVIDES] THEN
  ASM_MESON_TAC[layer_index_hits]);;

let FIB_INDEX_RANK = prove
 (`!n. 3<=n ==> first_zero_index (fib n) n`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n=3` THENL
   [ASM_REWRITE_TAC[fp_small] THEN MATCH_MP_TAC first_from_divisibility THEN REWRITE_TAC[rank_fib_even;ARITH];
    MATCH_MP_TAC fp_rank THEN ASM_ARITH_TAC]);;

let FIB_DVD_IFF_INDEX = prove
 (`!m n. 3<=m ==> (fib m divides fib n <=> m divides n)`,
  MESON_TAC[FIB_INDEX_RANK;layer_index_hits]);;

let RANK_CERTIFICATE = prove
 (`!d r. first_zero_index d r <=> 0<r /\ d divides fib r /\
    (!k. k<r ==> 0<k ==> ~(d divides fib k))`,
  REWRITE_TAC[first_zero_index] THEN MESON_TAC[NOT_LE]);;

let concrete_fib_rank_tac =
  let steps = map (fun k -> CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral k) conv_fstep)) (0--10) in
  REWRITE_TAC[RANK_CERTIFICATE] THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC (fib::steps) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];;

let RANK_TWELVE = prove
 (`first_zero_index 12 12`, concrete_fib_rank_tac);;

let RANK_SEVEN = prove
 (`first_zero_index 7 8`, concrete_fib_rank_tac);;

let SEVEN_AND_TWELVE = prove
 (`!n. 7 divides fib n /\ 12 divides fib n <=> 24 divides n`,
  GEN_TAC THEN MP_TAC(SPECL [`7`;`12`;`8`;`12`;`n:num`] SIMULTANEOUS_RANKS) THEN
  REWRITE_TAC[RANK_SEVEN;RANK_TWELVE;LCM_CONV `lcm(8,12)`]);;

let FIB_QUOTIENT_EXPANSION = prove
 (`!s k. ?u v. fib(SUC s*SUC k)=fib(SUC s)*(SUC k*fib s EXP k+fib(SUC s)*u) /\
    fib(SUC(SUC s*SUC k))=fib s EXP (SUC k)+fib(SUC s)*v`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0`;`1`] THEN REWRITE_TAC[ARITH_RULE `SUC 0=1`;EXP_1;EXP;MULT_CLAUSES;ADD_CLAUSES;conv_fstep];
    FIRST_X_ASSUM(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `t=SUC s*SUC k` THEN
    MAP_EVERY EXISTS_TAC [`fib s*u+v`;`fib t+fib s*v+fib(SUC t)`] THEN
    SUBGOAL_THEN `SUC s*SUC(SUC k)=SUC(t+s)` ASSUME_TAC THENL [EXPAND_TAC "t" THEN ARITH_TAC;ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[SPECL [`t:num`;`s:num`] rank_fib_add;EXP] THEN ARITH_TAC;
      ONCE_REWRITE_TAC[ASSUME `SUC s*SUC(SUC k)=SUC(t+s)`] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `SUC(SUC(t+s))=SUC(t+SUC s)`] THEN
      REWRITE_TAC[SPECL [`t:num`;`SUC s`] rank_fib_add;conv_fstep] THEN
      ASM_REWRITE_TAC[EXP] THEN ARITH_TAC]]);;

let FIB_QUOTIENT_DIVISOR_TEST = prove
 (`!m d k. 0<m /\ d divides fib m ==> (d divides (fib(m*k) DIV fib m) <=> d divides k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `m:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:num` SUBST_ALL_TAC)) THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `k:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC)) THENL
   [REWRITE_TAC[ARITH_RULE `m*0=0`;CONJUNCT1 fib;DIV_0;DIVIDES_0];ALL_TAC] THEN
  MP_TAC(SPECL [`s:num`;`j:num`] FIB_QUOTIENT_EXPANSION) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)))) THEN
  SIMP_TAC[DIV_MULT;GSYM LT_NZ;rank_pos] THEN
  SUBGOAL_THEN `coprime(d,fib s)` ASSUME_TAC THENL
   [MATCH_MP_TAC COPRIME_DIVISORS THEN MAP_EVERY EXISTS_TAC [`fib(SUC s)`;`fib s`] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL;ONCE_REWRITE_RULE[COPRIME_SYM] rank_coprime];ALL_TAC] THEN
  SUBGOAL_THEN `d divides (fib(SUC s)*u)` ASSUME_TAC THENL [ASM_SIMP_TAC[DIVIDES_RMUL];ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d,fib s EXP j)` ASSUME_TAC THENL [ASM_SIMP_TAC[COPRIME_REXP];ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `d divides (SUC j*fib s EXP j)` MP_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ADD_REVL];ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_MESON_TAC[COPRIME_DIVPROD]];
    ASM_MESON_TAC[DIVIDES_ADD;DIVIDES_RMUL]]);;

let FIB_QUOTIENT_GCD = prove
 (`!m k. 0<m ==> gcd(fib m,fib(m*k) DIV fib m)=gcd(fib m,k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DIVIDES_ANTISYM;DIVIDES_GCD] THEN
  ASM_MESON_TAC[FIB_QUOTIENT_DIVISOR_TEST;GCD]);;

let FIB_BLOCK_GROWTH = prove
 (`!m k. 3<=m ==> (2*k+1)*fib m<=fib(m*SUC k)`,
  GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[ARITH_RULE `SUC 0=1`;MULT_CLAUSES;ADD_CLAUSES;LE_REFL];ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `3<=m`)) THEN
  ABBREV_TAC `t=m*SUC k` THEN
  SUBGOAL_THEN `m<=SUC t /\ SUC(SUC(SUC t))<=m*SUC(SUC k)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(MATCH_MP (SPECL [`m:num`;`SUC t`] rank_mono) (ASSUME `m<=SUC t`)) THEN
  MP_TAC(MATCH_MP (SPECL [`SUC(SUC(SUC t))`;`m*SUC(SUC k)`] rank_mono) (ASSUME `SUC(SUC(SUC t))<=m*SUC(SUC k)`)) THEN
  REWRITE_TAC[conv_fstep] THEN ARITH_TAC);;

let quotient_only_prime_square = prove
 (`!x q. 1<q /\ q<x /\ (!p. prime p /\ p divides x ==> p=q) ==> q EXP 2 divides x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "only"))) THEN
  MP_TAC(SPEC `x:num` PRIME_FACTOR) THEN ANTS_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (fun h -> ASSUME_TAC(CONJUNCT2 h) THEN USE_THEN "only" (fun th -> SUBST_ALL_TAC(MATCH_MP (SPEC `p:num` th) h)))) THEN
  MP_TAC(REWRITE_RULE[divides] (ASSUME `q divides x`)) THEN DISCH_THEN(X_CHOOSE_THEN `y:num` (LABEL_TAC "fac")) THEN
  MP_TAC(SPEC `y:num` PRIME_FACTOR) THEN ANTS_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z divides x` ASSUME_TAC THENL [USE_THEN "fac" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[DIVIDES_LMUL];ALL_TAC] THEN
  SUBGOAL_THEN `(z:num)=q` SUBST_ALL_TAC THENL [USE_THEN "only" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  USE_THEN "fac" (fun th -> REWRITE_TAC[th;EXP_2]) THEN ASM_SIMP_TAC[DIVIDES_MUL_L]);;

let PRIME_MULTIPLIER_NEW_DIVISOR = prove
 (`!m q. 3<=m /\ prime q /\ 2<q ==>
    ?p. prime p /\ p divides (fib(m*q) DIV fib m) /\ ~(p divides fib m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `x=fib(m*q) DIV fib m` THEN
  SUBGOAL_THEN `x*fib m=fib(m*q)` (LABEL_TAC "fac") THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN MATCH_MP_TAC layer_fib_dvd THEN REWRITE_TAC[NUMBER_RULE `m divides m*q`];ALL_TAC] THEN
  SUBGOAL_THEN `~(fib m=0) /\ 0<m /\ SUC(q-1)=q` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `m:num` rank_nonzero) THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `q<x:num` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP (SPECL [`m:num`;`q-1`] FIB_BLOCK_GROWTH) (ASSUME `3<=m`)) THEN
    REWRITE_TAC[ASSUME `SUC(q-1)=q`;SYM(ASSUME `x*fib m=fib(m*q)`);LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_CASES_TAC `?p. prime p /\ p divides x /\ ~(p divides fib m)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!p. prime p /\ p divides x ==> p divides fib m` (LABEL_TAC "old") THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p /\ p divides x ==> p=q` (LABEL_TAC "only") THENL
   [GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN USE_THEN "old" (fun old -> ASSUME_TAC(MATCH_MP (SPEC `p:num` old) th))) THEN
    MP_TAC(SPECL [`m:num`;`p:num`;`q:num`] FIB_QUOTIENT_DIVISOR_TEST) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];ALL_TAC] THEN
  SUBGOAL_THEN `q EXP 2 divides x` ASSUME_TAC THENL
   [MATCH_MP_TAC quotient_only_prime_square THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `q divides fib m` ASSUME_TAC THENL
   [USE_THEN "old" MATCH_MP_TAC THEN ASM_MESON_TAC[DIVIDES_RMUL2;EXP_2];ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`;`m:num`;`q:num`;`q EXP 2`] FIB_QUOTIENT_SQUARE_TEST) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  REWRITE_TAC[EXP_2] THEN MP_TAC(SPECL [`1`;`q:num`;`q:num`] LT_MULT_RCANCEL) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC);;

let PRIME_POWER_PRIMITIVE_EXISTS = prove
 (`!q k. prime q /\ 3<=q EXP (SUC k) ==> ?p. prime p /\ first_zero_index p (q EXP (SUC k))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP;MULT_CLAUSES] THEN MESON_TAC[PRIME_INDEX_PRIMITIVE_EXISTS];ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `q=2` THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `SUC k` DYADIC_PRIME_RANK_EXISTS) THEN REWRITE_TAC[LT_0] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `2<q` ASSUME_TAC THENL [MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ABBREV_TAC `m=q EXP (SUC k)` THEN SUBGOAL_THEN `3<=m` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[EXP] THEN
    MP_TAC(SPECL [`q:num`;`1`;`q EXP k`] LE_MULT_LCANCEL) THEN
    MP_TAC(SPECL [`k:num`;`q:num`] EXP_LT_0) THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`;`q:num`] PRIME_MULTIPLIER_NEW_DIVISOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[PRIME_POWER_RANK_IFF] THEN
  SUBGOAL_THEN `q EXP SUC(SUC k)=m*q` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 EXP] THEN ASM_REWRITE_TAC[MULT_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `(fib(m*q) DIV fib m)*fib m=fib(m*q)` (LABEL_TAC "fac") THENL
   [REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN MATCH_MP_TAC layer_fib_dvd THEN REWRITE_TAC[NUMBER_RULE `m divides m*q`];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_RMUL]);;

let strip_common = new_recursive_definition num_RECURSION
 `(!x a. strip_common 0 x a=x) /\
  (!i x a. strip_common (SUC i) x a=
    if gcd(x,a)=1 then x else strip_common i (x DIV gcd(x,a)) (gcd(x,a)))`;;

let fib_sieve = new_recursive_definition list_RECURSION
 `(!x. fib_sieve [] x=x) /\
  (!k ks x. fib_sieve (CONS k ks) x=fib_sieve ks (strip_common x x (fib k)))`;;

let prime_cuts = new_definition
 `prime_cuts n ks <=> !k. MEM k ks <=> ?q. prime q /\ n=k*q`;;

let STRIP_COMMON_STEP = prove
 (`!x a d. (d divides (x DIV gcd(x,a)) /\ coprime(d,gcd(x,a))) <=>
           d divides x /\ coprime(d,a)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(x DIV gcd(x,a))*gcd(x,a)=x` (LABEL_TAC "fac") THENL
   [REWRITE_TAC[GSYM DIVIDES_DIV_MULT; GCD]; ALL_TAC] THEN
  SUBGOAL_THEN `d divides x ==> (coprime(d,gcd(x,a)) <=> coprime(d,a))` (LABEL_TAC "same") THENL
   [NUMBER_TAC; ALL_TAC] THEN
  ABBREV_TAC `y=x DIV gcd(x,a)` THEN ABBREV_TAC `g=gcd(x,a)` THEN
  ASM_MESON_TAC[NUMBER_RULE `d divides y ==> d divides y*g`;
    NUMBER_RULE `d divides y*g /\ coprime(d,g) ==> d divides y`]);;

let STRIP_COMMON_SPEC = prove
 (`!fuel x a d. 0<x /\ x<=fuel ==>
    (d divides strip_common fuel x a <=> d divides x /\ coprime(d,a))`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[strip_common] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[COPRIME_GCD; NUMBER_RULE `d divides x /\ coprime(x,a) ==> coprime(d,a)`]; ALL_TAC] THEN
  SUBGOAL_THEN `(x DIV gcd(x,a))*gcd(x,a)=x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_DIV_MULT; GCD]; ALL_TAC] THEN
  SUBGOAL_THEN `0<x DIV gcd(x,a)` ASSUME_TAC THENL
   [ASM_CASES_TAC `x DIV gcd(x,a)=0` THEN ASM_REWRITE_TAC[LT_NZ] THEN
    UNDISCH_TAC `(x DIV gcd(x,a))*gcd(x,a)=x` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1<gcd(x,a)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:num`;`a:num`] GCD_ZERO) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x DIV gcd(x,a)<x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_RULE `1<g ==> ~(g=0)`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM(ARITH_RULE `1*x=x`)] THEN ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x DIV gcd(x,a)<=fuel` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[STRIP_COMMON_STEP]);;

let FIB_SIEVE_DIVISORS = prove
 (`!ks x d. 0<x ==> (d divides fib_sieve ks x <=>
      d divides x /\ (!k. MEM k ks ==> coprime(d,fib k)))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[fib_sieve; MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[fib_sieve; MEM] THEN
  SUBGOAL_THEN `0<strip_common x x (fib h)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:num`;`x:num`;`fib h`;`0`] STRIP_COMMON_SPEC) THEN
    ASM_REWRITE_TAC[LE_REFL; DIVIDES_ZERO] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[STRIP_COMMON_SPEC; LE_REFL] THEN MESON_TAC[]);;

let sieve_fib_pos = prove
 (`!n. 0<n ==> 0<fib n`, INDUCT_TAC THEN REWRITE_TAC[LT_REFL; rank_pos]);;

let sieve_clean_prime = prove
 (`!d v p. coprime(d,v) /\ prime p /\ p divides d ==> ~(p divides v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p divides gcd(d,v)` MP_TAC THENL [ASM_REWRITE_TAC[DIVIDES_GCD]; ALL_TAC] THEN
  ASM_MESON_TAC[COPRIME_GCD; DIVIDES_ONE; PRIME_1]);;

let PRIMITIVE_PART_SPEC = prove
 (`!n ks d. 0<n /\ prime_cuts n ks ==>
    (d divides fib_sieve ks (fib n) <=>
     d divides fib n /\ (!j. 0<j /\ j<n ==> coprime(d,fib j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_cuts] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIB_SIEVE_DIVISORS; sieve_fib_pos] THEN
  EQ_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "div") (LABEL_TAC "clean")) THEN
  ASM_REWRITE_TAC[] THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[COPRIME_GCD] THEN
    MATCH_MP_TAC(TAUT `(~P ==> F) ==> P`) THEN DISCH_TAC THEN
    MP_TAC(SPEC `gcd(d,fib j)` PRIME_FACTOR) THEN ASM_REWRITE_TAC[DIVIDES_GCD] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `first_zero_index p n` MP_TAC THENL
     [ASM_SIMP_TAC[RANK_PRIME_FACTOR_TEST] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPECL [`d:num`;`fib k`;`p:num`] sieve_clean_prime) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "clean" MATCH_MP_TAC THEN ASM_MESON_TAC[];
      REWRITE_TAC[first_zero_index] THEN ASM_MESON_TAC[NOT_LT]];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN USE_THEN "clean" MATCH_MP_TAC THEN
    SUBGOAL_THEN `?q. prime q /\ n=k*q` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(k=0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `n=k*q` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[LT_NZ] THEN GEN_REWRITE_TAC LAND_CONV [GSYM(ARITH_RULE `k*1=k`)] THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2<=q ==> 1<q`]]);;

let PRIMITIVE_PART_PRIME_POWERS = prove
 (`!n ks p e. 0<n /\ prime_cuts n ks /\ prime p ==>
     (p EXP (SUC e) divides fib_sieve ks (fib n) <=>
      p EXP (SUC e) divides fib n /\ first_zero_index p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[PRIMITIVE_PART_SPEC; COPRIME_LEXP;
    NOT_SUC; PRIME_COPRIME_EQ; first_zero_index] THEN
  SUBGOAL_THEN `p divides p EXP (SUC e)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP] THEN NUMBER_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[DIVIDES_TRANS; NOT_LT]);;

let PRIMITIVE_PART_UNIT_IFF = prove
 (`!n ks. 0<n /\ prime_cuts n ks ==>
    (fib_sieve ks (fib n)=1 <=> ~(?p. prime p /\ first_zero_index p n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p ==> (p divides fib_sieve ks (fib n) <=> first_zero_index p n)` ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`;`ks:num list`;`p:num`;`0`] PRIMITIVE_PART_PRIME_POWERS) THEN
    ASM_REWRITE_TAC[EXP_1; ARITH_RULE `SUC 0=1`; first_zero_index] THEN MESON_TAC[];
    ASM_MESON_TAC[PRIME_FACTOR; DIVIDES_ONE; PRIME_1]]);;

let proper_cut_list = new_recursive_definition num_RECURSION
 `(!n. proper_cut_list 0 n=[]) /\
  (!k n. proper_cut_list (SUC k) n=
    if (SUC k) divides n then CONS (SUC k) (proper_cut_list k n) else proper_cut_list k n)`;;

let proper_cut_mem = prove
 (`!k n j. MEM j (proper_cut_list k n) <=> 0<j /\ j<=k /\ j divides n`,
  INDUCT_TAC THENL [REWRITE_TAC[proper_cut_list; MEM] THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[proper_cut_list] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[ARITH_RULE `j<=SUC k <=> j=SUC k \/ j<=k`; LT_0]);;

let primitive_part = new_definition
 `primitive_part n=fib_sieve (proper_cut_list (n-1) n) (fib n)`;;

let DIVISOR_INDEX_GCD = prove
 (`!d n j. d divides fib n ==> gcd(d,fib(gcd(n,j)))=gcd(d,fib j)`,
  REWRITE_TAC[GSYM rank_gcd_fib; GCD_ASSOC; DIVIDES_GCD_LEFT] THEN MESON_TAC[]);;

let PROPER_DIVISOR_SIEVE_SPEC = prove
 (`!n d. 0<n ==> (d divides primitive_part n <=>
     d divides fib n /\ (!j. 0<j /\ j<n ==> coprime(d,fib j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[primitive_part; FIB_SIEVE_DIVISORS; sieve_fib_pos; proper_cut_mem] THEN
  EQ_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "clean")) THEN
  ASM_REWRITE_TAC[] THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[COPRIME_GCD] THEN ONCE_REWRITE_TAC[GSYM(MATCH_MP (SPECL [`d:num`;`n:num`;`j:num`] DIVISOR_INDEX_GCD)
      (ASSUME `d divides fib n`))] THEN
    REWRITE_TAC[GSYM COPRIME_GCD] THEN USE_THEN "clean" MATCH_MP_TAC THEN
    REWRITE_TAC[GCD; LT_NZ; GCD_ZERO] THEN
    MP_TAC(MATCH_MP (SPECL [`gcd(n,j)`;`j:num`] DIVIDES_LE) (CONJUNCT2(CONJUNCT1(SPECL [`n:num`;`j:num`] GCD)))) THEN
    ASM_ARITH_TAC;
    ASM_MESON_TAC[ARITH_RULE `0<j /\ j<=n-1 ==> j<n`]]);;

let PROPER_DIVISOR_SIEVE_PRIME = prove
 (`!n p. 0<n /\ prime p ==> (p divides primitive_part n <=> first_zero_index p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[PROPER_DIVISOR_SIEVE_SPEC; PRIME_COPRIME_EQ;
    first_zero_index] THEN MESON_TAC[NOT_LT]);;

let PROPER_DIVISOR_SIEVE_DETECTS = prove
 (`!n. 0<n ==> (~(primitive_part n=1) <=> ?p. prime p /\ first_zero_index p n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP PRIME_FACTOR) THEN ASM_MESON_TAC[PROPER_DIVISOR_SIEVE_PRIME];
    ASM_MESON_TAC[PROPER_DIVISOR_SIEVE_PRIME; DIVIDES_ONE; PRIME_1]]);;

(* Kernel conversions evaluate the sieve on numerals. Fibonacci values are
   memoized theorems of the recurrence, shared between the individual cuts. *)
let range_sieve_conv =
  let cuts = prove
   (`!k n. proper_cut_list k n=if k=0 then [] else
       if k divides n then CONS k (proper_cut_list (k-1) n) else proper_cut_list (k-1) n`,
    INDUCT_TAC THEN REWRITE_TAC[proper_cut_list; NOT_SUC; ARITH_RULE `SUC k-1=k`])
  and strip = prove
   (`!i x a. strip_common i x a=if i=0 then x else
       if gcd(x,a)=1 then x else strip_common (i-1) (x DIV gcd(x,a)) (gcd(x,a))`,
    INDUCT_TAC THEN REWRITE_TAC[strip_common; NOT_SUC; ARITH_RULE `SUC k-1=k`]) in
  let values = Hashtbl.create 257 in
  Hashtbl.add values 0 (CONJUNCT1 fib);
  Hashtbl.add values 1 (CONJUNCT1(CONJUNCT2 fib));
  let rec fib_value i =
    try Hashtbl.find values i with Not_found ->
      let step = SPEC (mk_small_numeral(i-2)) conv_fstep in
      let th = CONV_RULE (LAND_CONV (RAND_CONV NUM_REDUCE_CONV) THENC
                          RAND_CONV (RAND_CONV (RAND_CONV NUM_SUC_CONV))) step in
      let value = CONV_RULE (RAND_CONV NUM_ADD_CONV)
                    (SUBS [fib_value(i-2); fib_value(i-1)] th) in
      Hashtbl.add values i value; value in
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND:bool->A->A->A` (Some 1);
  num_compute_add_convs cs;
  Compute.add_conv (`fib`,1,(fun t -> fib_value(dest_small_numeral(rand t)))) cs;
  Compute.add_conv (`gcd:num#num->num`,1,GCD_CONV) cs;
  Compute.add_conv (`(divides):num->num->bool`,2,DIVIDES_CONV) cs;
  Compute.add_thms [primitive_part; fib_sieve; cuts; strip] cs;
  Compute.WEAK_CBV_CONV cs;;

let PRIMITIVE_DIVISORS_THROUGH_256 = prove
 (`!n. 0<n /\ n<=256 ==>
     ((?p. prime p /\ first_zero_index p n) <=> ~(n=1) /\ ~(n=2) /\ ~(n=6) /\ ~(n=12))`,
  SUBGOAL_THEN `!k. k<257 ==> ((primitive_part k=1) <=> k=1 \/ k=2 \/ k=6 \/ k=12)`
    ASSUME_TAC THENL
   [CONV_TAC(EXPAND_CASES_CONV THENC range_sieve_conv);
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM PROPER_DIVISOR_SIEVE_DETECTS] THEN
    ASM_MESON_TAC[ARITH_RULE `n<=256 ==> n<257`]]);;

let PROPER_DIVISOR_SIEVE_AGREES = prove
 (`!n ks. 0<n /\ prime_cuts n ks ==> primitive_part n=fib_sieve ks (fib n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d. d divides primitive_part n <=> d divides fib_sieve ks (fib n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROPER_DIVISOR_SIEVE_SPEC; PRIMITIVE_PART_SPEC];
    ASM_MESON_TAC[DIVIDES_ANTISYM; DIVIDES_REFL]]);;

let OLD_PRIME_POWER_LIFT = prove
 (`!p m k e. prime p /\ 0<m /\ 0<k /\ p divides fib m /\ p EXP e divides fib(m*k)
             ==> p EXP e divides fib m*(2*k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p=1) /\ ~(fib m=0) /\ ~(fib(m*k)=0) /\ ~(k=0) /\ ~(m=0)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=p ==> ~(p=1)`;sieve_fib_pos;LT_NZ;LT_MULT];ALL_TAC] THEN
  UNDISCH_TAC `p EXP e divides fib(m*k)` THEN
  ASM_SIMP_TAC[PRIMEPOW_DIVIDES_INDEX;INDEX_MUL;MULT_EQ_0;ARITH] THEN
  ASM_CASES_TAC `p=2` THENL
   [SUBST_ALL_TAC (ASSUME `p=2`) THEN
    SUBGOAL_THEN `~(index 2 (fib m)=0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[INDEX_EQ_0;ARITH];ALL_TAC] THEN
    ASM_SIMP_TAC[FIB_TWO_VALUATION;LT_MULT;INDEX_MUL;PRIME_2;INDEX_REFL;ARITH] THEN
    ASM_CASES_TAC `6 divides m` THEN ASM_REWRITE_TAC[] THENL
     [REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_CASES_TAC `3 divides m` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `index 2 m=0` ASSUME_TAC THENL
         [REWRITE_TAC[INDEX_EQ_0] THEN ASM_MESON_TAC[CONV_RULE (ONCE_DEPTH_CONV LCM_CONV) (SPECL [`2`;`3`;`m:num`] LCM_DIVIDES)];
          ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
        UNDISCH_TAC `~(index 2 (fib m)=0)` THEN ASM_SIMP_TAC[FIB_TWO_VALUATION]]];
    SUBGOAL_THEN `2<p` ASSUME_TAC THENL [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[FIB_ODD_PRIME_LTE] THEN ARITH_TAC]);;

let PRIMITIVE_CUT_OBSTRUCTION = prove
 (`!n d. 0<n /\ (!k q. prime q /\ n=k*q ==> fib k divides d) /\
        ~(?p. prime p /\ first_zero_index p n) ==> fib n divides d*(2*n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[PRIMEPOW_DIVISORS_DIVIDES] THEN
  MAP_EVERY X_GEN_TAC [`p:num`;`e:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `e=0` THEN ASM_REWRITE_TAC[EXP;DIVIDES_1] THEN
  SUBGOAL_THEN `p divides fib n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:num`;`p:num`;`p:num`] PRIME_DIVEXP_EQ) THEN ASM_MESON_TAC[DIVIDES_REFL;DIVIDES_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `?k q. prime q /\ n=k*q /\ p divides fib k` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`;`n:num`] RANK_PRIME_FACTOR_TEST) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `0<k /\ 0<q` STRIP_ASSUME_TAC THENL [UNDISCH_TAC `0<n` THEN ASM_REWRITE_TAC[LT_MULT];ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `fib k*(2*q)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC OLD_PRIME_POWER_LIFT THEN ASM_MESON_TAC[];
    MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM MULT_ASSOC] THEN
    ASM_MESON_TAC[NUMBER_RULE `2*q divides 2*(k*q)`]]);;

let PRIMITIVE_CUT_GROWTH = prove
 (`!n d. 0<n /\ 0<d /\ (!k q. prime q /\ n=k*q ==> fib k divides d) /\ d*(2*n)<fib n
         ==> ?p. prime p /\ first_zero_index p n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `?p. prime p /\ first_zero_index p n` THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`n:num`;`d:num`] PRIMITIVE_CUT_OBSTRUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_SIMP_TAC[MULT_EQ_0;GSYM LT_NZ;ARITH] THEN ASM_ARITH_TAC);;

let cut_fib_product = prove
 (`!a b. fib a*fib b<=fib(a+b)`,
  GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[fib;MULT_CLAUSES;LE_0];
    REWRITE_TAC[ADD_CLAUSES;rank_fib_add] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `fib(SUC a)*fib(SUC b)` THEN
    SIMP_TAC[LE_MULT_RCANCEL;MATCH_MP (SPECL [`a:num`;`SUC a`] rank_mono) (ARITH_RULE `a<=SUC a`)] THEN
    REWRITE_TAC[MULT_SYM] THEN ARITH_TAC]);;

let cut_fib_lower = prove
 (`!t. 12*(16+t)+12<fib (16+t)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC range_sieve_conv;
    MP_TAC(MATCH_MP (SPECL [`15`;`15+t`] rank_mono) (ARITH_RULE `15<=15+t`)) THEN
    SUBGOAL_THEN `12<=fib 15` ASSUME_TAC THENL [CONV_TAC range_sieve_conv;ALL_TAC] THEN
    MP_TAC(SPEC `15+t` conv_fstep) THEN
    REWRITE_TAC[ARITH_RULE `SUC(15+t)=16+t`;ARITH_RULE `SUC(16+t)=16+SUC t`] THEN ASM_ARITH_TAC]);;

let TWO_CUT_SIZE_BOUND = prove
 (`!n a b. 96<=n /\ 0<a /\ 0<b /\ a+b+n DIV 6<=n ==> fib a*fib b*(2*n)<fib n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`;`6`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  MP_TAC(SPEC `n DIV 6-16` cut_fib_lower) THEN
  SUBGOAL_THEN `16+(n DIV 6-16)=n DIV 6` ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN SUBGOAL_THEN `2*n<fib(n DIV 6)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `(fib a*fib b)*fib(n DIV 6)` THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE `x*y*z=(x*y)*z`] THEN ASM_SIMP_TAC[LT_MULT_LCANCEL;MULT_EQ_0;GSYM LT_NZ;LT_MULT;sieve_fib_pos];
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `fib(a+b)*fib(n DIV 6)` THEN
    SIMP_TAC[LE_MULT_RCANCEL;cut_fib_product] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `fib((a+b)+n DIV 6)` THEN REWRITE_TAC[cut_fib_product] THEN MATCH_MP_TAC rank_mono THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC]]);;

let TWO_PRIME_SUPPORT_PRIMITIVE = prove
 (`!n p q. 12<n /\ prime p /\ prime q /\ p<q /\ p divides n /\ q divides n /\
     (!s. prime s /\ s divides n ==> s=p \/ s=q) ==> ?s. prime s /\ first_zero_index s n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n<=256` THENL
   [MP_TAC(SPEC `n:num` PRIMITIVE_DIVISORS_THROUGH_256) THEN ASM_SIMP_TAC[ARITH_RULE `12<n ==> 0<n /\ ~(n=1) /\ ~(n=2) /\ ~(n=6) /\ ~(n=12)`];ALL_TAC] THEN
  SUBGOAL_THEN `0<n /\ ~(p=0) /\ ~(q=0) /\ p<=n /\ q<=n /\ 2<=p /\ 3<=q` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN MP_TAC(SPEC `q:num` PRIME_GE_2) THEN
    MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `p divides n`)) THEN MP_TAC(MATCH_MP DIVIDES_LE (ASSUME `q divides n`)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `0<n DIV p /\ 0<n DIV q` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LT_NZ;DIV_EQ_0] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC PRIMITIVE_CUT_GROWTH THEN EXISTS_TAC `fib(n DIV p)*fib(n DIV q)` THEN
  ASM_SIMP_TAC[LT_MULT;sieve_fib_pos] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:num`;`s:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:num)=p \/ s=q` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL [MATCH_MP_TAC (SPEC `s:num` (ASSUME `!s. prime s /\ s divides n ==> s=p \/ s=q`)) THEN ASM_REWRITE_TAC[NUMBER_RULE `s divides k*s`];ALL_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT;ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT;DIVIDES_LMUL;DIVIDES_RMUL;DIVIDES_REFL];
    ONCE_REWRITE_TAC[GSYM MULT_ASSOC] THEN MATCH_MP_TAC TWO_CUT_SIZE_BOUND THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`;`n:num`;`2`] DIV_MONO2) THEN MP_TAC(SPECL [`q:num`;`n:num`;`3`] DIV_MONO2) THEN
    MP_TAC(SPECL [`n:num`;`2`] (CONJUNCT1 DIVISION_SIMP)) THEN
    MP_TAC(SPECL [`n:num`;`3`] (CONJUNCT1 DIVISION_SIMP)) THEN
    MP_TAC(SPECL [`n:num`;`6`] (CONJUNCT1 DIVISION_SIMP)) THEN
    ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC]);;

let TWO_PRIME_POWER_PRODUCT_PRIMITIVE = prove
 (`!p q a b. prime p /\ prime q /\ p<q /\ 12<p EXP (SUC a)*q EXP (SUC b)
    ==> ?s. prime s /\ first_zero_index s (p EXP (SUC a)*q EXP (SUC b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TWO_PRIME_SUPPORT_PRIMITIVE THEN
  MAP_EVERY EXISTS_TAC [`p:num`;`q:num`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXP] THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[EXP] THEN CONV_TAC NUMBER_RULE;
    MESON_TAC[PRIME_DIVPROD;PRIME_DIVEXP;DIVIDES_PRIME_PRIME;ASSUME `prime p`;ASSUME `prime q`]]);;

let PRIMITIVE_QUOTIENT_CERTIFICATE = prove
 (`!n d q. 0<n /\ 0<d /\ (!k s. prime s /\ n=k*s ==> fib k divides d) /\
   fib n=d*q /\ ~(q divides 2*n) ==> ?p. prime p /\ first_zero_index p n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `?p. prime p /\ first_zero_index p n` THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`n:num`;`d:num`] PRIMITIVE_CUT_OBSTRUCTION) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`q:num`;`2*n`;`d:num`] DIVIDES_LMUL2_EQ) THEN
  ASM_REWRITE_TAC[GSYM LT_NZ] THEN ASM_MESON_TAC[]);;

let seq_prefix_lcm = new_recursive_definition num_RECURSION
 `(!u:num->num. seq_prefix_lcm u 0=1) /\
  (!u t. seq_prefix_lcm u (SUC t)=lcm(seq_prefix_lcm u t,u(SUC t)))`;;

let seq_lcm_factor = new_definition
 `seq_lcm_factor (u:num->num) k=u k DIV gcd(u k,seq_prefix_lcm u (k-1))`;;

let seq_divisor_factor_product = new_recursive_definition num_RECURSION
 `(!u:num->num. !n. seq_divisor_factor_product u n 0=1) /\
  (!u n t. seq_divisor_factor_product u n (SUC t)=seq_divisor_factor_product u n t*
      (if SUC t divides n then seq_lcm_factor u (SUC t) else 1))`;;

let PREFIX_LCM_MULTIPLE = prove
 (`!u:num->num. !i t. 0<i /\ i<=t ==> u i divides seq_prefix_lcm u t`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [ARITH_TAC;ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[seq_prefix_lcm] THEN MATCH_MP_TAC DIVIDES_LCM THEN
  ASM_CASES_TAC `i=SUC t` THEN ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let seq_lcm_expand = prove
 (`!a b. lcm(a,b)=a*(b DIV gcd(b,a))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `gcd(b,a)=0` THENL
   [UNDISCH_TAC `gcd(b,a)=0` THEN REWRITE_TAC[GCD_ZERO] THEN STRIP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;LCM_0];ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`;`b:num`] MULT_LCM_GCD) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [GCD_SYM] THEN
  MP_TAC(REWRITE_RULE[DIVIDES_DIV_MULT] (NUMBER_RULE `gcd(b,a) divides b`)) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`lcm(a,b)`;`a*(b DIV gcd(b,a))`;`gcd(b,a)`] EQ_MULT_RCANCEL) THEN
  ASM_REWRITE_TAC[GSYM MULT_ASSOC]);;

let LCM_FACTOR_STEP = prove
 (`!u:num->num. !t. seq_prefix_lcm u (SUC t)=seq_prefix_lcm u t*seq_lcm_factor u (SUC t)`,
  REWRITE_TAC[seq_prefix_lcm;seq_lcm_factor;ARITH_RULE `SUC t-1=t`;seq_lcm_expand]);;

let STRONG_DIVISIBILITY_FACTOR_STEP = prove
 (`!u:num->num. (!i. 0<i ==> 0<u i) /\
      (!i j. 0<i /\ 0<j ==> gcd(u i,u j)=u(gcd(i,j))) ==>
     !n t. 0<n ==> gcd(u n,seq_prefix_lcm u (SUC t))=
       gcd(u n,seq_prefix_lcm u t)*(if SUC t divides n then seq_lcm_factor u (SUC t) else 1)`,
  GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[seq_prefix_lcm;GCD_LCM_DISTRIB] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `gcd((u:num->num) n,u(SUC t))=u(SUC t)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LT_0;NUMBER_RULE `k divides n ==> gcd(n,k)=k`];ALL_TAC] THEN
    ASM_REWRITE_TAC[seq_lcm_expand;seq_lcm_factor;ARITH_RULE `SUC t-1=t`;
      GCD_REFL;NUMBER_RULE `gcd(x,gcd(y,z))=gcd(gcd(y,x),z)`];
    SUBGOAL_THEN `0<gcd(n,SUC t) /\ gcd(n,SUC t)<=t` STRIP_ASSUME_TAC THENL
     [MP_TAC(MATCH_MP DIVIDES_LE (NUMBER_RULE `gcd(n,SUC t) divides SUC t`)) THEN
      SUBGOAL_THEN `~(gcd(n,SUC t)=SUC t)` ASSUME_TAC THENL
       [ASM_MESON_TAC[NUMBER_RULE `gcd(n,k) divides n`];ASM_SIMP_TAC[LT_NZ;GCD_ZERO;NOT_SUC] THEN ASM_ARITH_TAC];ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES;GSYM DIVIDES_LCM_LEFT;DIVIDES_GCD] THEN
    CONJ_TAC THENL [CONV_TAC NUMBER_RULE;ASM_SIMP_TAC[LT_0;PREFIX_LCM_MULTIPLE]]]);;

let STRONG_DIVISIBILITY_PREFIX_PRODUCT = prove
 (`!u:num->num. (!i. 0<i ==> 0<u i) /\
      (!i j. 0<i /\ 0<j ==> gcd(u i,u j)=u(gcd(i,j))) ==>
    !n t. 0<n ==> gcd(u n,seq_prefix_lcm u t)=seq_divisor_factor_product u n t`,
  GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP (SPEC `u:num->num` STRONG_DIVISIBILITY_FACTOR_STEP) th)) THEN
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[seq_prefix_lcm;seq_divisor_factor_product;GCD_1]);;

let STRONG_DIVISIBILITY_FACTORIZATION = prove
 (`!u:num->num. (!i. 0<i ==> 0<u i) /\
      (!i j. 0<i /\ 0<j ==> gcd(u i,u j)=u(gcd(i,j))) ==>
    !n. 0<n ==> u n=seq_divisor_factor_product u n n`,
  GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP (SPEC `u:num->num` STRONG_DIVISIBILITY_PREFIX_PRODUCT) th)) THEN
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`u:num->num`;`n:num`;`n:num`] PREFIX_LCM_MULTIPLE) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[NUMBER_RULE `x divides y ==> gcd(x,y)=x`]);;

let FIB_LCM_FACTORIZATION = prove
 (`!n. 0<n ==> fib n=seq_divisor_factor_product fib n n`,
  MATCH_MP_TAC (SPEC `fib:num->num` STRONG_DIVISIBILITY_FACTORIZATION) THEN
  SIMP_TAC[sieve_fib_pos;rank_gcd_fib]);;

let FIB_COFACTOR_LCM_SPEC = prove
 (`!n d. 0<n ==> (gcd(fib n,seq_prefix_lcm fib (n-1)) divides d <=>
     !k q. prime q /\ n=k*q ==> fib k divides d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `0<k /\ k<n` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `0<k` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_EQ_0;LT_NZ];ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `k=k*1`] THEN
      ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=t ==> 1<t`;LT_NZ];ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `gcd(fib n,seq_prefix_lcm fib (n-1))` THEN
    ASM_REWRITE_TAC[DIVIDES_GCD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC layer_fib_dvd THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC PREFIX_LCM_MULTIPLE THEN ASM_ARITH_TAC];
    DISCH_TAC THEN SUBGOAL_THEN `!t. t<n ==> gcd(fib n,seq_prefix_lcm fib t) divides d` MP_TAC THENL
     [INDUCT_TAC THENL [SIMP_TAC[seq_prefix_lcm;GCD_1;DIVIDES_1];ALL_TAC] THEN
      DISCH_TAC THEN REWRITE_TAC[seq_prefix_lcm;GCD_LCM_DISTRIB;LCM_DIVIDES] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
      REWRITE_TAC[rank_gcd_fib] THEN MP_TAC(SPECL [`gcd(n,SUC t)`;`n:num`] rank_prime_cover) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GCD] THEN MP_TAC(MATCH_MP DIVIDES_LE (NUMBER_RULE `gcd(n,SUC t) divides SUC t`)) THEN ASM_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)) THEN
        ASM_MESON_TAC[layer_fib_dvd;DIVIDES_TRANS]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let FIB_LCM_FACTOR_CERTIFICATE = prove
 (`!n. 0<n /\ ~(seq_lcm_factor fib n divides 2*n) ==> ?p. prime p /\ first_zero_index p n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIMITIVE_QUOTIENT_CERTIFICATE THEN
  MAP_EVERY EXISTS_TAC [`gcd(fib n,seq_prefix_lcm fib (n-1))`;`seq_lcm_factor fib n`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC (SPEC `n:num` sieve_fib_pos) THEN ASM_REWRITE_TAC[LT_NZ;GCD_ZERO] THEN MESON_TAC[];
    MP_TAC(SPECL [`n:num`;`gcd(fib n,seq_prefix_lcm fib (n-1))`] FIB_COFACTOR_LCM_SPEC) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    REWRITE_TAC[seq_lcm_factor] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[GSYM DIVIDES_DIV_MULT] THEN CONV_TAC NUMBER_RULE]);;

needs "Library/pocklington.ml";;

let seq_totient_weight = new_definition
 `seq_totient_weight p w n = if p divides n then w:num else 1`;;

let seq_weight_mul = prove
 (`!p w a b. prime p /\ coprime(a,b) ==> seq_totient_weight p w (a*b) =
      seq_totient_weight p w a * seq_totient_weight p w b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[seq_totient_weight] THEN
  SUBGOAL_THEN `(p divides a*b) <=> (p divides a \/ p divides b)` SUBST1_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVPROD;DIVIDES_LMUL;DIVIDES_RMUL];ALL_TAC] THEN
  MAP_EVERY ASM_CASES_TAC [`p divides a`;`p divides b`] THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  ASM_MESON_TAC[COPRIME_PRIME]);;

let seq_weight_prime_power = prove
 (`!p k. prime p ==> (p EXP k) EXP 2 <=
      (seq_totient_weight 2 4 (p EXP k)*seq_totient_weight 3 2 (p EXP k)) *
       phi(p EXP k) EXP 3`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP;seq_totient_weight;DIVIDES_ONE;PHI_1] THEN ARITH_TAC;ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[PHI_PRIMEPOW_ALT;NOT_SUC;SUC_SUB1] THEN
  ABBREV_TAC `c=seq_totient_weight 2 4 (p EXP SUC k)*seq_totient_weight 3 2 (p EXP SUC k)` THEN
  SUBGOAL_THEN `p EXP 2 <= c*(p-1) EXP 3` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[seq_totient_weight] THEN
    ASM_SIMP_TAC[PRIME_DIVEXP_EQ;PRIME_2;EQT_ELIM(PRIME_CONV `prime 3`);NOT_SUC] THEN
    ASM_CASES_TAC `p=2` THENL
     [ASM_REWRITE_TAC[DIVIDES_REFL] THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    ASM_CASES_TAC `p=3` THENL
     [ASM_REWRITE_TAC[DIVIDES_REFL] THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME;PRIME_2;EQT_ELIM(PRIME_CONV `prime 3`);MULT_CLAUSES;EQ_SYM_EQ] THEN
    SUBGOAL_THEN `4<=p` ASSUME_TAC THENL [MP_TAC(MATCH_MP PRIME_GE_2 (ASSUME `prime p`)) THEN ASM_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `p=(p-4)+4` SUBST1_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(t+4)-1=t+3`] THEN CONV_TAC(LAND_CONV NUM_NORMALIZE_CONV) THEN
    CONV_TAC(RAND_CONV NUM_NORMALIZE_CONV) THEN ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `(p EXP k) EXP 2 <= (p EXP k) EXP 3` ASSUME_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  REWRITE_TAC[EXP;MULT_EXP] THEN
  GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `c*(x*y)=(c*y)*x:num`] THEN
  MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]);;

let TOTIENT_CUBIC_BOUND = prove
 (`!n. n EXP 2 <= 8 * phi n EXP 3`,
  SUBGOAL_THEN `!n. n EXP 2 <= (seq_totient_weight 2 4 n*seq_totient_weight 3 2 n)*phi n EXP 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INDUCT_COPRIME_ALT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `0 EXP 2=0`;LE_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[seq_weight_mul;PRIME_2;EQT_ELIM(PRIME_CONV `prime 3`);PHI_MULTIPLICATIVE;MULT_EXP] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC
       `((seq_totient_weight 2 4 a*seq_totient_weight 3 2 a)*phi a EXP 3)*
        ((seq_totient_weight 2 4 b*seq_totient_weight 3 2 b)*phi b EXP 3)` THEN
      CONJ_TAC THENL [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC NUM_RING];
      MATCH_ACCEPT_TAC seq_weight_prime_power];ALL_TAC] THEN
  GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[seq_totient_weight] THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

(* Integer powers with exponents supplied by the real-valued Mobius function. *)
let seq_mobius_power = new_definition
 `seq_mobius_power d (x:real) =
     if mobius d = &0 then &1 else if mobius d = &1 then x else inv x`;;

let seq_mobius_cases = prove
 (`!d. mobius d = &0 \/ mobius d = &1 \/ mobius d = -- &1`,
  GEN_TAC THEN REWRITE_TAC[mobius;REAL_POW_NEG;REAL_POW_ONE] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[]);;

let seq_exp_mobius = prove
 (`!d x. &0<x ==> exp(mobius d * ln x) = seq_mobius_power d x`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `d:num` seq_mobius_cases) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[seq_mobius_power;REAL_MUL_LZERO;REAL_MUL_LID;
    REAL_MUL_LNEG;REAL_EXP_0;REAL_EXP_NEG;EXP_LN] THEN REAL_ARITH_TAC);;

let seq_exp_sum = prove
 (`!s:A->bool. FINITE s ==> !f. exp(sum s f) = product s (\x. exp(f x))`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES;PRODUCT_CLAUSES;REAL_EXP_0;REAL_EXP_ADD] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN REFL_TAC);;

(* Apply additive Mobius inversion to logarithms of positive factors. *)
let seq_positive_inversion = prove
 (`!f g:num->real. (!n. 1<=n ==> &0<f n) /\
     (!n. 1<=n ==> g n = product {d | d divides n} f)
     ==> !n. 1<=n ==> f n =
       product {d | d divides n} (\d. seq_mobius_power d (g(n DIV d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. 1<=n ==> &0<(g:num->real) n /\
    ln(g n)=sum {d | d divides n} (\d. ln(f d))` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE {d | d divides n} /\ (!d. d divides n ==> &0<(f:num->real) d)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIVISORS;ARITH_RULE `1<=n ==> ~(n=0)`] THEN ASM_MESON_TAC[DIVIDES_LE_STRONG;LE_1];ALL_TAC] THEN
    SUBGOAL_THEN `&0 < product {d | d divides n} f` ASSUME_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_SIMP_TAC[IN_ELIM_THM];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MATCH_MP (ASSUME `!n. 1<=n ==> (g:num->real) n = product {d | d divides n} f`) (ASSUME `1<=n`)] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ln(exp(sum {d | d divides n} (\d. ln(f d))))` THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN ASM_SIMP_TAC[seq_exp_sum] THEN MATCH_MP_TAC PRODUCT_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[EXP_LN];REWRITE_TAC[LN_EXP]];ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. ln((f:num->real) n)`;`\n. ln((g:num->real) n)`] MOBIUS_INVERSION) THEN
  BETA_TAC THEN ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_TAC THEN DISCH_TAC THEN MP_TAC(MATCH_MP (SPEC `n:num` th) (ASSUME `1<=n`))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `exp`) THEN
  ASM_SIMP_TAC[EXP_LN;seq_exp_sum;FINITE_DIVISORS;ARITH_RULE `1<=n ==> ~(n=0)`] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC seq_exp_mobius THEN
  ASM_MESON_TAC[DIVIDES_DIV_SELF;DIVIDES_LE_STRONG;LE_1]);;

let seq_divisor_segment = prove
 (`!n. 0<n ==> {d | d divides n} = {d | d IN (1..n) /\ d divides n}`,
  REWRITE_TAC[EXTENSION;IN_ELIM_THM;IN_NUMSEG] THEN MESON_TAC[DIVIDES_LE_STRONG;LT_NZ]);;

let seq_fib_factor_positive = prove
 (`!k. 0<k ==> 0<seq_lcm_factor fib k`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `k:num` sieve_fib_pos) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[seq_lcm_factor;LT_NZ] THEN
  SUBGOAL_THEN `~(gcd(fib k,seq_prefix_lcm fib (k-1))=0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GCD_ZERO] THEN ASM_ARITH_TAC;ALL_TAC] THEN ASM_SIMP_TAC[DIV_EQ_0;NOT_LT] THEN
  MP_TAC(MATCH_MP DIVIDES_LE (NUMBER_RULE `gcd(fib k,seq_prefix_lcm fib (k-1)) divides fib k`)) THEN
  ASM_ARITH_TAC);;

let seq_divisor_product_real = prove
 (`!n t. &(seq_divisor_factor_product fib n t) =
     product (1..t) (\k. if k divides n then &(seq_lcm_factor fib k) else &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[seq_divisor_factor_product;PRODUCT_CLAUSES_NUMSEG;
    ARITH_RULE `~(1=0) /\ 1<=SUC t`;GSYM REAL_OF_NUM_MUL] THEN
  BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL]);;

let DIVISOR_PRODUCT_MOEBIUS = prove
 (`!u f:num->num. (!i. 0<i ==> 0<u i) /\
      (!i. 0<i ==> u i=nproduct {d | d divides i} f) ==>
    !n. 0<n ==> &(f n)=product {d | d divides n} (\d. seq_mobius_power d (&(u(n DIV d))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `0<n <=> 1<=n`] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`\i. &((f:num->num) i)`;`\i. &((u:num->num) i)`] seq_positive_inversion)) THEN
  REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `1<=n <=> 0<n`;AND_FORALL_THM;TAUT `(a ==> b) /\ (a ==> c) <=> a ==> b /\ c`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE {d | d divides n}` ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_DIVISORS;LT_NZ];ALL_TAC] THEN
  SUBGOAL_THEN `0<nproduct {d | d divides n} (f:num->num)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:num->num`;`{d:num | d divides n}`] NPRODUCT_EQ_0) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[LT_NZ;DIVIDES_REFL];
    ASM_MESON_TAC[REAL_OF_NUM_NPRODUCT]]);;

let seq_divisor_product_nat = prove
 (`!u n t. seq_divisor_factor_product u n t =
    nproduct (1..t) (\k. if k divides n then seq_lcm_factor u k else 1)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[seq_divisor_factor_product;NPRODUCT_CLAUSES_NUMSEG;
    ARITH_RULE `~(1=0) /\ 1<=SUC t`] THEN ASM_REWRITE_TAC[]);;

let STRONG_DIVISIBILITY_FACTOR_MOEBIUS = prove
 (`!u:num->num. (!i. 0<i ==> 0<u i) /\
      (!i j. 0<i /\ 0<j ==> gcd(u i,u j)=u(gcd(i,j))) ==>
    !n. 0<n ==> &(seq_lcm_factor u n) =
       product {d | d divides n} (\d. seq_mobius_power d (&(u(n DIV d))))`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPECL [`u:num->num`;`seq_lcm_factor u`] DIVISOR_PRODUCT_MOEBIUS) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[MATCH_MP seq_divisor_segment (ASSUME `0<n`)] THEN
  REWRITE_TAC[NPRODUCT_RESTRICT_SET;GSYM seq_divisor_product_nat] THEN
  MATCH_MP_TAC(SPEC `n:num` (MATCH_MP (SPEC `u:num->num` STRONG_DIVISIBILITY_FACTORIZATION)
    (CONJ (ASSUME `!i. 0<i ==> 0<(u:num->num) i`) (ASSUME `!i j. 0<i /\ 0<j ==> gcd(u i,u j)=u(gcd(i,j))`)))) THEN ASM_REWRITE_TAC[]);;

let FIB_LCM_FACTOR_MOEBIUS = prove
 (`!n. 0<n ==> &(seq_lcm_factor fib n) =
       product {d | d divides n} (\d. seq_mobius_power d (&(fib(n DIV d))))`,
  MATCH_MP_TAC(SPEC `fib:num->num` STRONG_DIVISIBILITY_FACTOR_MOEBIUS) THEN
  SIMP_TAC[sieve_fib_pos;rank_gcd_fib]);;

let TOTIENT_DIVISOR_SUM = prove
 (`!n. 0<n ==> nsum {d | d divides n} phi=n`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REWRITE_RULE[ETA_AX] (SPEC `n:num` PHI_DIVISORSUM)) THEN ASM_ARITH_TAC);;

let DIVISOR_SUM_MOEBIUS = prove
 (`!u f:num->num. (!i. 0<i ==> u i=nsum {d | d divides i} f) ==>
   !n. 0<n ==> &(f n)=sum {d | d divides n} (\d. mobius d * &(u(n DIV d)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `0<n <=> 1<=n`] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`\i. &((f:num->num) i)`;`\i. &((u:num->num) i)`] MOBIUS_INVERSION)) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE {d | d divides j}` ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_DIVISORS;LE_1];ALL_TAC] THEN
  MP_TAC(ISPECL [`f:num->num`;`{d:num | d divides j}`] REAL_OF_NUM_SUM) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `1<=j ==> 0<j`]);;

let TOTIENT_MOEBIUS_SUM = prove
 (`!n. 0<n ==> &(phi n)=sum {d | d divides n} (\d. mobius d * &(n DIV d))`,
  MATCH_MP_TAC(BETA_RULE(ISPECL [`\i:num. i`;`phi:num->num`] DIVISOR_SUM_MOEBIUS)) THEN
  MESON_TAC[TOTIENT_DIVISOR_SUM]);;

let seq_alpha = new_definition `seq_alpha=(&1+sqrt(&5)) / &2`;;
let seq_beta = new_definition `seq_beta=(&1-sqrt(&5)) / &2`;;

let seq_root_bounds = prove
 (`&3 / &2 < seq_alpha /\ seq_alpha <= &5 / &3 /\ &0 < seq_alpha /\
   &0 < sqrt(&5) /\ seq_beta < &0 /\ seq_alpha-seq_beta=sqrt(&5) /\
   seq_alpha pow 2=seq_alpha + &1 /\ seq_beta pow 2=seq_beta + &1`,
  REWRITE_TAC[seq_alpha;seq_beta] THEN
  MP_TAC(SPECL [`&2`;`&5`] REAL_LT_RSQRT) THEN
  MP_TAC(SPECL [`&5`;`&7 / &3`] REAL_LE_LSQRT) THEN
  MP_TAC(SPEC `&5` SQRT_WORKS) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* Derive Binet from the two roots and the Fibonacci initial conditions. *)
let seq_binet = prove
 (`!k. &(fib k)*sqrt(&5) = seq_alpha pow k-seq_beta pow k`,
  MATCH_MP_TAC conv_two THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[fib;real_pow] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `SUC 0=1`;fib;REAL_POW_1] THEN MP_TAC seq_root_bounds THEN REAL_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[conv_fstep;GSYM REAL_OF_NUM_ADD;REAL_ADD_RDISTRIB] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARITH_RULE `SUC(SUC k)=k+2`;REAL_POW_ADD;real_pow] THEN
    MP_TAC seq_root_bounds THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(AP_TERM `\x:real. x*seq_alpha pow k` (ASSUME `seq_alpha pow 2=seq_alpha + &1`)) THEN
    MP_TAC(AP_TERM `\x:real. x*seq_beta pow k` (ASSUME `seq_beta pow 2=seq_beta + &1`)) THEN
    BETA_TAC THEN REAL_ARITH_TAC]);;

let seq_binet_normalized = prove
 (`!k. &(fib k) = (seq_alpha pow k / sqrt(&5))*(&1 - (seq_beta / seq_alpha) pow k)`,
  GEN_TAC THEN REWRITE_TAC[REAL_POW_DIV] THEN
  MATCH_MP_TAC(REAL_FIELD `&0<s /\ &0<a /\ f*s=a-b ==> f=(a/s)*(&1-b/a)`) THEN
  SIMP_TAC[seq_binet;REAL_POW_LT;MESON[seq_root_bounds] `&0<seq_alpha /\ &0<sqrt(&5)`]);;

(* The divisor sum of the totient recovers the leading power. *)
let seq_leading_product = prove
 (`!a c. &0<a /\ &0<c ==> !n. 1<n ==> a pow (phi n) =
      product {d | d divides n} (\d. seq_mobius_power d (a pow (n DIV d) / c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i. a pow (phi i) / (if i=1 then c else &1)`;`\i. a pow i / c`]
    seq_positive_inversion) THEN BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LT_DIV;REAL_POW_LT;REAL_LT_01];
      GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[PRODUCT_DIV;PRODUCT_DELTA;IN_ELIM_THM;DIVIDES_1;GSYM REAL_POW_NSUM;FINITE_DIVISORS;ARITH_RULE `1<=n ==> ~(n=0)`;
        REWRITE_RULE[ETA_AX] PHI_DIVISORSUM]];
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_SIMP_TAC[ARITH_RULE `1<n ==> 1<=n /\ ~(n=1)`;REAL_DIV_1]]);;

let seq_mobius_mul = prove
 (`!d x y. seq_mobius_power d (x*y) = seq_mobius_power d x * seq_mobius_power d y`,
  REPEAT GEN_TAC THEN MAP_EVERY ASM_CASES_TAC [`mobius d = &0`;`mobius d = &1`] THEN ASM_REWRITE_TAC[seq_mobius_power] THEN
  ASM_REWRITE_TAC[REAL_INV_MUL;REAL_MUL_LID]);;

let FIB_LCM_FACTOR_BINET = prove
 (`!n. 1<n ==> &(seq_lcm_factor fib n) = seq_alpha pow (phi n) *
    product {d | d divides n}
      (\d. seq_mobius_power d (&1-(seq_beta / seq_alpha) pow (n DIV d)))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` FIB_LCM_FACTOR_MOEBIUS) THEN
  ASM_SIMP_TAC[ARITH_RULE `1<n ==> 0<n`] THEN
  DISCH_THEN SUBST1_TAC THEN ONCE_REWRITE_TAC[seq_binet_normalized] THEN
  REWRITE_TAC[seq_mobius_mul] THEN
  ASM_SIMP_TAC[PRODUCT_MUL;FINITE_DIVISORS;ARITH_RULE `1<n ==> ~(n=0)`;
    GSYM (MATCH_MP (SPECL [`seq_alpha`;`sqrt(&5)`] seq_leading_product)
        (MESON[seq_root_bounds] `&0<seq_alpha /\ &0<sqrt(&5)`))]);;

let seq_ratio_bound = prove
 (`abs(seq_beta / seq_alpha) <= &2 / &5`,
  MP_TAC seq_root_bounds THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ABS_DIV;REAL_ARITH `x < &0 ==> abs x = --x`;
    REAL_ARITH `&0 < x ==> abs x = x`;REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `seq_alpha+seq_beta = &1` MP_TAC THENL
   [REWRITE_TAC[seq_alpha;seq_beta] THEN REAL_ARITH_TAC;ASM_REAL_ARITH_TAC]);;

let seq_error_factor = prove
 (`!k d. 0<k ==> &1-(&2 / &5) pow k <=
       seq_mobius_power d (&1-(seq_beta / seq_alpha) pow k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r=(&2 / &5) pow k` THEN ABBREV_TAC `x=(seq_beta / seq_alpha) pow k` THEN
  SUBGOAL_THEN `&0<=r /\ r < &1 /\ abs(x)<=r` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["r";"x"] THEN REWRITE_TAC[REAL_ABS_POW] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_1_LT THEN ASM_REWRITE_TAC[GSYM LT_NZ] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_ABS_POS;seq_ratio_bound]];ALL_TAC] THEN
  REWRITE_TAC[seq_mobius_power] THEN REPEAT COND_CASES_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN REWRITE_TAC[GSYM real_div] THEN
  SUBGOAL_THEN `&0 < &1-x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MP_TAC(SPECL [`&1-r`;`x+r:real`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `r:real` REAL_LE_SQUARE) THEN ASM_REAL_ARITH_TAC);;

(* A finite geometric bound controls the full product of error factors. *)
let seq_product_floor = prove
 (`!n. &1 / &3 + (&2 / &3)*(&2 / &5) pow n <=
      product(1..n) (\k. &1-(&2 / &5) pow k)`,
  INDUCT_TAC THEN REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG;ARITH_RULE `~(1=0) /\ 1<=SUC n`;
    real_pow] THEN BETA_TAC THEN REWRITE_TAC[real_pow] THEN TRY(CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC) THEN
  ABBREV_TAC `r=(&2 / &5) pow n` THEN
  SUBGOAL_THEN `&0<=r /\ r<= &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE;MATCH_MP_TAC REAL_POW_1_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &3+(&2 / &3)*r)*(&1-(&2 / &5)*r)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`r:real`;`&1-r`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let seq_divisor_product_flip = prove
 (`!n f:num->real. 0<n ==> product {d | d divides n} f =
      product {d | d divides n} (\k. f(n DIV k))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`f:num->real`;`\d. n DIV d`;`{d | d divides n}`] PRODUCT_INJECTION) THEN
  REWRITE_TAC[o_DEF;IN_ELIM_THM] THEN BETA_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS;DIVIDES_DIV_SELF;GSYM LT_NZ] THEN
    ASM_MESON_TAC[DIV_BY_DIV;LT_NZ];SIMP_TAC[]]);;

let FIB_LCM_FACTOR_GROWTH = prove
 (`!n. 1<n ==> seq_alpha pow (phi n) / &3 <= &(seq_lcm_factor fib n)`,
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[FIB_LCM_FACTOR_BINET] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_POW_LE;REAL_LT_IMP_LE;MESON[seq_root_bounds] `&0<seq_alpha`] THEN
  ONCE_REWRITE_TAC[MATCH_MP (SPECL [`n:num`;`\d. seq_mobius_power d
       (&1-(seq_beta * inv seq_alpha) pow (n DIV d))`] seq_divisor_product_flip)
       (MATCH_MP (ARITH_RULE `1<n ==> 0<n`) (ASSUME `1<n`))] THEN BETA_TAC THEN
  SUBGOAL_THEN `{d | d divides n} = {d | d IN (1..n) /\ d divides n}` SUBST1_TAC THENL
   [MATCH_MP_TAC seq_divisor_segment THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_RESTRICT_SET] THEN BETA_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `product(1..n) (\k. &1-(&2 / &5) pow k)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `n:num` seq_product_floor) THEN MP_TAC(SPECL [`&2 / &5`;`n:num`] REAL_POW_LE) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;ALL_TAC] THEN
  MATCH_MP_TAC PRODUCT_LE_NUMSEG THEN BETA_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&2 / &5) pow i /\ (&2 / &5) pow i <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE;MATCH_MP_TAC REAL_POW_1_LE] THEN CONV_TAC REAL_RAT_REDUCE_CONV;ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC;ALL_TAC] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[DIV_BY_DIV;ARITH_RULE `1<n ==> ~(n=0)`;GSYM real_div] THEN
    MATCH_MP_TAC seq_error_factor THEN ASM_ARITH_TAC;ASM_REAL_ARITH_TAC]);;

let seq_exp_beats_square = prove
 (`!k. 20<=k ==> &2 * (&k) pow 2 < (&3 / &2) pow k / &3`,
  SUBGOAL_THEN `!j. &2 * (&(j+20)) pow 2 < (&3 / &2) pow (j+20) / &3` MP_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC REAL_RAT_REDUCE_CONV;ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `SUC j+20=SUC(j+20)`;GSYM REAL_OF_NUM_SUC;real_pow] THEN
    SUBGOAL_THEN `&20 <= &(j+20):real` ASSUME_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;ALL_TAC] THEN
    MP_TAC(SPECL [`&(j+20)- &20`;`&(j+20)+ &16`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k-20`) THEN
    ASM_SIMP_TAC[ARITH_RULE `20<=k ==> k-20+20=k`]]);;

let TOTIENT_PRIME_STEP = prove
 (`!p m. prime p ==> phi(p*m)=(if p divides m then p else p-1)*phi m`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m=0` THEN ASM_REWRITE_TAC[PHI_0;MULT_CLAUSES] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;ASM_SIMP_TAC[PHI_MULTIPLICATIVE;PHI_PRIME;PRIME_COPRIME_EQ]] THEN
  MP_TAC(SPECL [`m:num`;`p:num`] INDEX_DECOMPOSITION_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(index p m=0)` ASSUME_TAC THENL [ASM_SIMP_TAC[INDEX_EQ_0] THEN ASM_MESON_TAC[PRIME_1];ALL_TAC] THEN
  SUBGOAL_THEN `?a. index p m=SUC a` (X_CHOOSE_TAC `a:num`) THENL [ASM_MESON_TAC[num_CASES];ALL_TAC] THEN
  SUBGOAL_THEN `m=p EXP SUC a*b` SUBST1_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[MULT_ASSOC;GSYM(CONJUNCT2 EXP)] THEN
  ASM_SIMP_TAC[PHI_MULTIPLICATIVE;COPRIME_LEXP;PHI_PRIMEPOW_ALT;NOT_SUC;SUC_SUB1;EXP] THEN CONV_TAC NUM_RING);;

let TOTIENT_GROWTH_CUTOFF = prove
 (`!n. 256<n ==> 20<=phi n /\ n<=phi n EXP 2`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `n:num` TOTIENT_CUBIC_BOUND) THEN
  ABBREV_TAC `k=phi n` THEN DISCH_TAC THEN
  SUBGOAL_THEN `20<=k` ASSUME_TAC THENL
   [ASM_CASES_TAC `20<=k` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:num`;`19`;`3`] EXP_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`257`;`n:num`;`2`] EXP_MONO_LE_IMP) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `n<=k EXP 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`;`k EXP 2`;`2`] EXP_MONO_LE) THEN
    REWRITE_TAC[ARITH_RULE `~(2=0)`] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `8*k EXP 3` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NUM_RING `(k EXP 2) EXP 2=k*k EXP 3`;LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let TOTIENT_EXPONENTIAL_THRESHOLD = prove
 (`!n. 256<n ==> 6*n*2 EXP (phi n)<3 EXP (phi n)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(MATCH_MP TOTIENT_GROWTH_CUTOFF (ASSUME `256<n`)) THEN
  ABBREV_TAC `k=phi n` THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP seq_exp_beats_square (ASSUME `20<=k`)) THEN
  SIMP_TAC[REAL_POW_DIV;REAL_LT_RDIV_EQ;REAL_POW_LT;REAL_OF_NUM_LT;ARITH] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT;GSYM REAL_OF_NUM_MUL;GSYM REAL_OF_NUM_POW] THEN
  MP_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE;GSYM REAL_OF_NUM_POW] (ASSUME `n<=k EXP 2`)) THEN
  DISCH_TAC THEN SUBGOAL_THEN `(&n:real)* &2 pow k <= (&k) pow 2 * &2 pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE;REAL_POS];ASM_REAL_ARITH_TAC]);;

(* Above the finite base, exponential growth dominates twice the index. *)
let seq_totient_threshold = prove
 (`!n. 256<n ==> &2 * &n < seq_alpha pow phi n / &3`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(MATCH_MP TOTIENT_GROWTH_CUTOFF (ASSUME `256<n`)) THEN
  ABBREV_TAC `k=phi n` THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP seq_exp_beats_square (ASSUME `20<=k`)) THEN
  MP_TAC(SPECL [`k:num`;`&3 / &2`;`seq_alpha`] REAL_POW_LE2) THEN
  MP_TAC seq_root_bounds THEN
  MP_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE;GSYM REAL_OF_NUM_POW] (ASSUME `n<=k EXP 2`)) THEN REAL_ARITH_TAC);;

let FIB_LCM_FACTOR_GT_DOUBLE = prove
 (`!n. 256<n ==> 2*n < seq_lcm_factor fib n`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` FIB_LCM_FACTOR_GROWTH) THEN MP_TAC(SPEC `n:num` seq_totient_threshold) THEN
  ASM_SIMP_TAC[ARITH_RULE `256<n ==> 1<n`;GSYM REAL_OF_NUM_LT;GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC);;

let FIBONACCI_CARMICHAEL = prove
 (`!n. 12<n ==> ?p. prime p /\ first_zero_index p n`,
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `n<=256` THENL
   [MP_TAC(SPEC `n:num` PRIMITIVE_DIVISORS_THROUGH_256) THEN
    ASM_SIMP_TAC[ARITH_RULE `12<n ==> 0<n /\ ~(n=1) /\ ~(n=2) /\ ~(n=6) /\ ~(n=12)`];ALL_TAC] THEN
  MATCH_MP_TAC FIB_LCM_FACTOR_CERTIFICATE THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN MP_TAC(SPEC `n:num` FIB_LCM_FACTOR_GT_DOUBLE) THEN ASM_ARITH_TAC);;

let FIBONACCI_PRIMITIVE_IFF = prove
 (`!n. 0<n ==> ((?p. prime p /\ first_zero_index p n) <=>
       ~(n=1) /\ ~(n=2) /\ ~(n=6) /\ ~(n=12))`,
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `n<=256` THEN ASM_SIMP_TAC[PRIMITIVE_DIVISORS_THROUGH_256] THEN
  SUBGOAL_THEN `12<n` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[FIBONACCI_CARMICHAEL] THEN ASM_ARITH_TAC);;

let PRIMITIVE_SIEVE_EXCEPTIONS = prove
 (`!n ks. 0<n /\ prime_cuts n ks ==>
     (fib_sieve ks (fib n)=1 <=> n=1 \/ n=2 \/ n=6 \/ n=12)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `n:num` FIBONACCI_PRIMITIVE_IFF) THEN
  MP_TAC(SPEC `n:num` PROPER_DIVISOR_SIEVE_DETECTS) THEN
  ASM_SIMP_TAC[PROPER_DIVISOR_SIEVE_AGREES] THEN
  ASM_MESON_TAC[PROPER_DIVISOR_SIEVE_AGREES]);;

let first_lucas_index = new_definition
 `first_lucas_index p n <=> 0<n /\ p divides lucas n /\ (!k. k<n ==> ~(p divides lucas k))`;;

let first_positive_lucas_index = new_definition
 `first_positive_lucas_index p n <=> 0<n /\ p divides lucas n /\
    (!k. 0<k /\ k<n ==> ~(p divides lucas k))`;;

let LUCAS_HIT_FROM_RANK = prove
 (`!p r m. prime p /\ ~(p divides 2) /\ first_zero_index p r ==>
    (p divides lucas m <=> r divides 2*m /\ ~(r divides m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. r divides j <=> p divides fib j` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[layer_index_hits]; ALL_TAC] THEN REWRITE_TAC[FIB_DOUBLE_LUCAS] THEN
  SUBGOAL_THEN `~(p divides fib m /\ p divides lucas m)` ASSUME_TAC THENL
   [MP_TAC(SPEC `m:num` FIB_LUCAS_GCD) THEN ASM_MESON_TAC[DIVIDES_GCD];
    ASM_MESON_TAC[PRIME_DIVPROD; NUMBER_RULE `p divides b ==> p divides a*b`]]);;

let LUCAS_PRIMITIVE_RANK = prove
 (`!p n. prime p /\ 0<n ==> (first_lucas_index p n <=> first_zero_index p (2*n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[first_lucas_index] THEN ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~(p divides 2)` ASSUME_TAC THENL [ASM_MESON_TAC[lucas];ALL_TAC] THEN
    SUBGOAL_THEN `?r. 0<r /\ p divides fib r` MP_TAC THENL
     [EXISTS_TAC `2*n` THEN ASM_REWRITE_TAC[FIB_DOUBLE_LUCAS;ARITH_RULE `0<2*n <=> 0<n`] THEN ASM_MESON_TAC[NUMBER_RULE `p divides b ==> p divides a*b`];ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `first_zero_index p r` ASSUME_TAC THENL
     [REWRITE_TAC[first_zero_index] THEN ASM_MESON_TAC[NOT_LE];ALL_TAC] THEN
    SUBGOAL_THEN `r divides 2*n /\ ~(r divides n)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LUCAS_HIT_FROM_RANK];ALL_TAC] THEN
    SUBGOAL_THEN `2 divides r` MP_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ;PRIME_2;COPRIME_SYM;COPRIME_DIVPROD];ALL_TAC] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `t:num` ASSUME_TAC) THEN
    SUBGOAL_THEN `0<t /\ t divides n /\ ~(r divides t)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [UNDISCH_TAC `r divides 2*n` THEN ASM_SIMP_TAC[DIVIDES_LMUL2_EQ;ARITH_EQ];
        DISCH_TAC THEN MP_TAC(SPECL [`r:num`;`t:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];ALL_TAC] THEN
    SUBGOAL_THEN `p divides lucas t` ASSUME_TAC THENL [MP_TAC(SPECL [`p:num`;`r:num`;`t:num`] LUCAS_HIT_FROM_RANK) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_REFL];ALL_TAC] THEN
    SUBGOAL_THEN `t=n:num` ASSUME_TAC THENL
     [MP_TAC(SPECL [`t:num`;`n:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_CASES_TAC `t<n:num` THENL [ASM_MESON_TAC[];ASM_ARITH_TAC];ASM_MESON_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides fib (2*n) /\ ~(p divides fib n)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `first_zero_index p (2*n)` THEN REWRITE_TAC[first_zero_index] THEN ASM_MESON_TAC[ARITH_RULE `0<n ==> ~(2*n<=n)`];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[FIB_DOUBLE_LUCAS;PRIME_DIVPROD];ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_CASES_TAC `k=0` THENL
     [ASM_REWRITE_TAC[lucas] THEN DISCH_TAC THEN
      SUBGOAL_THEN `p divides fib 3` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[fp_small];ALL_TAC] THEN
      SUBGOAL_THEN `2 divides 3` MP_TAC THENL [MP_TAC(SPECL [`p:num`;`2*n`;`3`] layer_index_hits) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_RMUL2]; CONV_TAC (LAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[]];
      DISCH_TAC THEN SUBGOAL_THEN `p divides fib (2*k)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[FIB_DOUBLE_LUCAS] THEN ASM_MESON_TAC[NUMBER_RULE `p divides b ==> p divides a*b`];ALL_TAC] THEN
      UNDISCH_TAC `first_zero_index p (2*n)` THEN REWRITE_TAC[first_zero_index] THEN
      ASM_MESON_TAC[ARITH_RULE `~(k=0) /\ k<n ==> 0<2*k /\ ~(2*n<=2*k)`]]]);;

let LUCAS_POSITIVE_PRIMITIVE_RANK = prove
 (`!p n. prime p /\ 0<n ==> (first_positive_lucas_index p n <=>
      first_zero_index p (2*n) \/ (p=2 /\ n=3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM LUCAS_PRIMITIVE_RANK;first_lucas_index;first_positive_lucas_index] THEN
  ASM_CASES_TAC `p=2` THENL
   [ASM_REWRITE_TAC[LUCAS_EVEN_IFF] THEN
    SUBGOAL_THEN `3 divides 0 /\ 3 divides 3` STRIP_ASSUME_TAC THENL [REWRITE_TAC[DIVIDES_0;DIVIDES_REFL];ALL_TAC] THEN
    MP_TAC(SPECL [`3`;`n:num`] DIVIDES_LE) THEN
    ASM_MESON_TAC[ARITH_RULE `0<3`;LT_NZ;LT_LE;DIVIDES_LE;ARITH_RULE `0<k /\ k<3 ==> ~(3<=k) /\ ~(k=0)`];
    SUBGOAL_THEN `~(p divides lucas 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[lucas] THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME;PRIME_2];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_NZ]]]);;

let LUCAS_PRIMITIVE_PART_DIVIDES = prove
 (`!n. 0<n ==> primitive_part (2*n) divides lucas n`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2*n`;`primitive_part(2*n)`] PROPER_DIVISOR_SIEVE_SPEC) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0<2*n <=> 0<n`; DIVIDES_REFL; FIB_DOUBLE_LUCAS] THEN
  MESON_TAC[ARITH_RULE `0<n ==> n<2*n`; ASSUME `0<n`; NUMBER_RULE `d divides a*b /\ coprime(d,a) ==> d divides b`]);;

let LUCAS_PRIMITIVE_PRIME_POWERS = prove
 (`!n ks p e. 0<n /\ prime_cuts (2*n) ks /\ prime p ==>
    (p EXP (SUC e) divides fib_sieve ks (fib (2*n)) <=>
     p EXP (SUC e) divides lucas n /\ first_lucas_index p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LUCAS_PRIMITIVE_RANK] THEN
  MP_TAC(SPECL [`2*n`;`ks:num list`;`p:num`;`e:num`] PRIMITIVE_PART_PRIME_POWERS) THEN
  MP_TAC(SPECL [`2*n`;`ks:num list`] PROPER_DIVISOR_SIEVE_AGREES) THEN
  MP_TAC(SPEC `n:num` LUCAS_PRIMITIVE_PART_DIVIDES) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0<2*n <=> 0<n`] THEN
  MESON_TAC[DIVIDES_TRANS;FIB_DOUBLE_LUCAS;NUMBER_RULE `p divides b ==> p divides a*b`]);;

let LUCAS_PRIMITIVE_IFF = prove
 (`!n. 0<n ==> ((?p. prime p /\ first_lucas_index p n) <=> ~(n=1) /\ ~(n=3) /\ ~(n=6))`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `2*n` FIBONACCI_PRIMITIVE_IFF) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0<2*n <=> 0<n`;ARITH_RULE `~(2*n=1) /\ ~(2*n=2) /\ ~(2*n=6) /\ ~(2*n=12) <=> ~(n=1) /\ ~(n=3) /\ ~(n=6)`] THEN
  ASM_MESON_TAC[LUCAS_PRIMITIVE_RANK]);;

let LUCAS_POSITIVE_PRIMITIVE_IFF = prove
 (`!n. 0<n ==> ((?p. prime p /\ first_positive_lucas_index p n) <=> ~(n=1) /\ ~(n=6))`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `n:num` LUCAS_PRIMITIVE_IFF) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `n=3` THENL
   [ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN EXISTS_TAC `2` THEN SIMP_TAC[PRIME_2;LUCAS_POSITIVE_PRIMITIVE_RANK;ARITH];
    ASM_MESON_TAC[LUCAS_POSITIVE_PRIMITIVE_RANK;LUCAS_PRIMITIVE_RANK]]);;

(* Integer form of the finite geometric product bound. *)
let seq_floor_step = prove
 (`!x y a b u v. 0<x /\ y<=x /\ (x+2*y)*b<=3*x*a /\ (5*x-2*y)*v<=5*x*u
      ==> (5*x+4*y)*(b*v)<=15*x*(a*u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `5*x*(5*x+4*y)<=5*(x+2*y)*(5*x-2*y)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[LE_EXISTS] (ASSUME `y:num<=x`)) THEN DISCH_THEN(X_CHOOSE_TAC `z:num`) THEN
    SUBGOAL_THEN `5*x-2*y=3*y+5*z` SUBST1_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `(5*x)*((5*x+4*y)*(b*v)) <= (5*x)*(15*x*(a*u))` MP_TAC THENL
   [MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `5*x*(5*x+4*y)<=5*(x+2*y)*(5*x-2*y)`) (SPEC `b*v:num` LE_REFL))) THEN
    MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `(x+2*y)*b<=3*x*a`) (SPEC `5*(5*x-2*y)*v` LE_REFL))) THEN
    MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `(5*x-2*y)*v<=5*x*u`) (SPEC `15*x*a` LE_REFL))) THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[LE_MULT_LCANCEL;MULT_EQ_0] THEN ASM_ARITH_TAC]);;

let GEOMETRIC_PRODUCT_FLOOR = prove
 (`!a b n. (!k. 0<k /\ k<=n ==> (5 EXP k-2 EXP k)*b k<=5 EXP k*a k)
    ==> (5 EXP n+2*2 EXP n)*nproduct(1..n) b <= 3*5 EXP n*nproduct(1..n) a`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES_NUMSEG;EXP] THEN ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `k<=n ==> k<=SUC n`];DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n` o check (is_forall o concl)) THEN
    REWRITE_TAC[ARITH_RULE `0<SUC n /\ SUC n<=SUC n`;EXP] THEN DISCH_TAC THEN
    SIMP_TAC[NPRODUCT_CLAUSES_NUMSEG;ARITH_RULE `1<=SUC n`;EXP;ARITH_RULE `2*(2*y)=4*y /\ 3*(5*x)=15*x`] THEN
    MP_TAC(SPECL [`5 EXP n`;`2 EXP n`;`nproduct(1..n) a`;`nproduct(1..n) b`;`(a:num->num)(SUC n)`;`(b:num->num)(SUC n)`] seq_floor_step) THEN
    ASM_SIMP_TAC[EXP_MONO_LE_IMP;ARITH;LT_NZ;EXP_EQ_0] THEN ASM_ARITH_TAC]);;

let seq_reciprocal_floor = prove
 (`!x y a b. 0<x /\ y<=x /\ x*a<=(x+y)*b ==> (x-y)*a<=x*b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x-y)*(x+y)<=x*x` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[LE_EXISTS] (ASSUME `y:num<=x`)) THEN DISCH_THEN(X_CHOOSE_TAC `z:num`) THEN
    SUBGOAL_THEN `x-y=z` SUBST1_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[] THEN ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `x*((x-y)*a)<=x*(x*b)` MP_TAC THENL
   [MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `(x-y)*(x+y)<=x*x`) (SPEC `b:num` LE_REFL))) THEN
    MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `x*a<=(x+y)*b`) (SPEC `x-y:num` LE_REFL))) THEN ARITH_TAC;
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let SIGNED_CORRECTION_PRODUCT_FLOOR = prove
 (`!a b inverse n. (!k. 0<k /\ k<=n ==> (5 EXP k-2 EXP k)*b k<=5 EXP k*a k /\
        5 EXP k*a k<=(5 EXP k+2 EXP k)*b k)
     ==> (5 EXP n+2*2 EXP n)*nproduct(1..n) (\k. if inverse k then a k else b k) <=
         3*5 EXP n*nproduct(1..n) (\k. if inverse k then b k else a k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GEOMETRIC_PRODUCT_FLOOR THEN BETA_TAC THEN
  GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC seq_reciprocal_floor THEN ASM_SIMP_TAC[EXP_MONO_LE_IMP;ARITH;LT_NZ;EXP_EQ_0]);;

let seq_binet_denominator = new_definition
 `seq_binet_denominator k=fib(2*k)+2*fib(SUC(2*k))`;;

let BINET_DENOMINATOR_STEP = prove
 (`!k. 2*seq_binet_denominator(SUC k)=5*seq_binet_denominator k+fib(2*k)`,
  GEN_TAC THEN REWRITE_TAC[seq_binet_denominator;ARITH_RULE `2*SUC k=SUC(SUC(2*k))`;conv_fstep] THEN ARITH_TAC);;

let BINET_DENOMINATOR_GROWTH = prove
 (`!k. 2*5 EXP k <= 2 EXP k*seq_binet_denominator k`,
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP;seq_binet_denominator;MULT_CLAUSES;ARITH_RULE `SUC 0=1`;fib] THEN ARITH_TAC;
    MP_TAC(AP_TERM `\z:num. 2 EXP k*z` (SPEC `k:num` BINET_DENOMINATOR_STEP)) THEN
    MP_TAC(MATCH_MP LE_MULT2 (CONJ (SPEC `5` LE_REFL) (ASSUME `2*5 EXP k<=2 EXP k*seq_binet_denominator k`))) THEN
    REWRITE_TAC[EXP] THEN BETA_TAC THEN ARITH_TAC]);;

let seq_binet_error_compare = prove
 (`!d x y a b. 0<d /\ y<=x /\ 2*x<=y*d /\ d*b<=d*a+2*b /\ d*a<=d*b+2*b
   ==> (x-y)*b<=x*a /\ x*a<=(x+y)*b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `2*x<=y*d`) (SPEC `b:num` LE_REFL))) THEN
  MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `d*b<=d*a+2*b`) (SPEC `x:num` LE_REFL))) THEN
  MP_TAC(MATCH_MP LE_MULT2 (CONJ (ASSUME `d*a<=d*b+2*b`) (SPEC `x:num` LE_REFL))) THEN
  MP_TAC(AP_TERM `\t:num. d*b*t` (MATCH_MP (ARITH_RULE `y<=x ==> x=(x-y)+y`) (ASSUME `y:num<=x`))) THEN
  BETA_TAC THEN REPEAT DISCH_TAC THEN
  FIRST [SUBGOAL_THEN `d*((x-y)*b)<=d*(x*a)` MP_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC];
         SUBGOAL_THEN `d*(x*a)<=d*((x+y)*b)` MP_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]]);;

let BINET_CORRECTION_PRODUCT_FLOOR = prove
 (`!a b inverse n. (!k. 0<k /\ k<=n ==> seq_binet_denominator k*b k<=seq_binet_denominator k*a k+2*b k /\
       seq_binet_denominator k*a k<=seq_binet_denominator k*b k+2*b k)
    ==> (5 EXP n+2*2 EXP n)*nproduct(1..n) (\k. if inverse k then a k else b k) <=
        3*5 EXP n*nproduct(1..n) (\k. if inverse k then b k else a k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGNED_CORRECTION_PRODUCT_FLOOR THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC seq_binet_error_compare THEN EXISTS_TAC `seq_binet_denominator k` THEN
  ASM_SIMP_TAC[BINET_DENOMINATOR_GROWTH;EXP_MONO_LE_IMP;ARITH] THEN
  MP_TAC(SPEC `k:num` BINET_DENOMINATOR_GROWTH) THEN
  ASM_CASES_TAC `seq_binet_denominator k=0` THEN ASM_REWRITE_TAC[MULT_CLAUSES;LT_NZ;LE;MULT_EQ_0;EXP_EQ_0] THEN ARITH_TAC);;

let seq_binet_lower_denominator = new_definition
 `seq_binet_lower_denominator k=2*fib(2*k)+3*fib(SUC(2*k))`;;

let seq_even_fib_norm = prove
 (`!k. fib(SUC(2*k)) EXP 2=fib(2*k)*fib(SUC(2*k))+fib(2*k) EXP 2+1`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES;ARITH_RULE `SUC 0=1`;fib] THEN ARITH_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `2*SUC k=SUC(SUC(2*k))`;conv_fstep] THEN ASM_ARITH_TAC]);;

let BINET_ROOT_BRACKET = prove
 (`!k. let f=fib(2*k) and l=lucas(2*k) and b=seq_binet_denominator k and c=seq_binet_lower_denominator k in
      2*l*b=b EXP 2+4+f EXP 2 /\ c EXP 2+9=3*l*c+f EXP 2 /\ 2*c=3*b+f`,
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;seq_binet_denominator;seq_binet_lower_denominator] THEN
  MP_TAC(SPEC `k:num` seq_even_fib_norm) THEN
  MP_TAC(AP_TERM `\t:num. t*fib(2*k)` (SPEC `2*k` conv_trace)) THEN
  MP_TAC(AP_TERM `\t:num. t*fib(SUC(2*k))` (SPEC `2*k` conv_trace)) THEN BETA_TAC THEN ARITH_TAC);;

let fib_list_lcm = new_recursive_definition list_RECURSION
 `(fib_list_lcm [] = 1) /\
  (!m ms. fib_list_lcm (CONS m ms) = lcm(fib m,fib_list_lcm ms))`;;

let cover_power_not_one = prove
 (`!p e. prime p ==> ~(p EXP (SUC e) divides 1)`,
  SIMP_TAC[DIVIDES_ONE;EXP_EQ_1;PRIME_1;NOT_SUC] THEN MESON_TAC[PRIME_1]);;

let FIB_PRIME_POWER_RANK_IFF = prove
 (`!n. ((?p e. prime p /\ first_zero_index (p EXP (SUC e)) n) <=> 3<=n)`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
    MP_TAC(REWRITE_RULE[first_zero_index] (ASSUME `first_zero_index (p EXP (SUC e)) n`)) THEN
    MP_TAC(MATCH_MP (SPECL [`p:num`;`e:num`] cover_power_not_one) (ASSUME `prime p`)) THEN
    ASM_CASES_TAC `n=1` THEN ASM_REWRITE_TAC[fp_small] THEN
    ASM_CASES_TAC `n=2` THEN ASM_REWRITE_TAC[fp_small] THEN
    ASM_MESON_TAC[ARITH_RULE `0<n /\ ~(n=1) /\ ~(n=2) ==> 3<=n`];
    DISCH_TAC THEN ASM_CASES_TAC `n=6` THENL
     [MAP_EVERY EXISTS_TAC [`2`;`2`] THEN ASM_REWRITE_TAC[PRIME_2] THEN
      ACCEPT_TAC(CONV_RULE (RAND_CONV NUM_REDUCE_CONV) (SPEC `2` TWO_POWER_RANK));ALL_TAC] THEN
    ASM_CASES_TAC `n=12` THENL
     [MAP_EVERY EXISTS_TAC [`2`;`3`] THEN ASM_REWRITE_TAC[PRIME_2] THEN
      ACCEPT_TAC(CONV_RULE (RAND_CONV NUM_REDUCE_CONV) (SPEC `3` TWO_POWER_RANK));ALL_TAC] THEN
    MP_TAC(SPEC `n:num` FIBONACCI_PRIMITIVE_IFF) THEN
    ASM_SIMP_TAC[ARITH_RULE `3<=n ==> 0<n /\ ~(n=1) /\ ~(n=2)`] THEN
    MESON_TAC[ARITH_RULE `p EXP (SUC 0)=p`]]);;

let cover_power_list = prove
 (`!p e. prime p ==> !ms. (p EXP (SUC e) divides fib_list_lcm ms <=>
                              ?m. MEM m ms /\ p EXP (SUC e) divides fib m)`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[fib_list_lcm;MEM;cover_power_not_one;PRIMEPOW_DIVIDES_LCM] THEN MESON_TAC[]);;

let cover_member = prove
 (`!ms m. MEM m ms ==> fib m divides fib_list_lcm ms`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MEM;fib_list_lcm] THEN
  ASM_MESON_TAC[DIVIDES_LCM;DIVIDES_REFL]);;

let cover_zero = prove
 (`!ms. fib_list_lcm ms=0 <=> MEM 0 ms`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[fib_list_lcm;MEM;LCM_ZERO;ARITH] THEN
  MESON_TAC[fib; sieve_fib_pos;LT_NZ]);;

let FIB_DVD_LIST_LCM = prove
 (`!n ms. fib n divides fib_list_lcm ms <=>
         n=1 \/ n=2 \/ ?m. MEM m ms /\ n divides m`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n=0` THENL
   [ASM_REWRITE_TAC[fib;DIVIDES_ZERO;cover_zero;ARITH] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `n=1` THEN ASM_REWRITE_TAC[fp_small;DIVIDES_1] THEN
  ASM_CASES_TAC `n=2` THEN ASM_REWRITE_TAC[fp_small;DIVIDES_1] THEN
  SUBGOAL_THEN `?p e. prime p /\ first_zero_index (p EXP (SUC e)) n`
    (X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THENL
   [REWRITE_TAC[FIB_PRIME_POWER_RANK_IFF] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`p EXP (SUC e)`;`fib n`;`fib_list_lcm ms`] DIVIDES_TRANS) THEN
    SUBGOAL_THEN `p EXP (SUC e) divides fib n` ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[first_zero_index] (ASSUME `first_zero_index (p EXP (SUC e)) n`)) THEN MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[cover_power_list] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p EXP (SUC e)`;`n:num`;`m:num`] layer_index_hits) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `fib m` THEN
    ASM_SIMP_TAC[layer_fib_dvd;cover_member]]);;

let FIB_LIST_LCM_DVD_IFF = prove
 (`!xs ys. fib_list_lcm xs divides fib_list_lcm ys <=>
       !n. MEM n xs ==> n=1 \/ n=2 \/ ?m. MEM m ys /\ n divides m`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[fib_list_lcm;MEM;DIVIDES_1;LCM_DIVIDES;FIB_DVD_LIST_LCM] THEN MESON_TAC[]);;

let FIB_LIST_LCM_REDUNDANT = prove
 (`!n ms. fib_list_lcm (CONS n ms)=fib_list_lcm ms <=>
     n=1 \/ n=2 \/ ?m. MEM m ms /\ n divides m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM FIB_DVD_LIST_LCM;fib_list_lcm] THEN
  MESON_TAC[DIVIDES_ANTISYM;LCM_DIVIDES;DIVIDES_LCM;DIVIDES_REFL]);;

(* A prime power dividing a prefix lcm already occurs in one positive-index term. *)
let cover_power_prefix = prove
 (`!p e. prime p ==> !t. (p EXP (SUC e) divides seq_prefix_lcm fib t <=>
     ?m. 0<m /\ m<=t /\ p EXP (SUC e) divides fib m)`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[seq_prefix_lcm;cover_power_not_one;LE;ARITH_RULE `~(0<0)`] THEN
    MESON_TAC[ARITH_RULE `m=0 ==> ~(0<m)`];
    ASM_SIMP_TAC[seq_prefix_lcm;PRIMEPOW_DIVIDES_LCM] THEN
    REWRITE_TAC[ARITH_RULE `m<=SUC t <=> m<=t \/ m=SUC t`] THEN
    MESON_TAC[ARITH_RULE `0<SUC t`]]);;

let cover_prefix_pos = prove
 (`!t. 0<seq_prefix_lcm fib t`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[seq_prefix_lcm] THENL
   [ARITH_TAC;
    REWRITE_TAC[LT_NZ;LCM_ZERO] THEN ASM_MESON_TAC[LT_NZ;sieve_fib_pos;NOT_SUC]]);;

let cover_prefix_le = prove
 (`!n. seq_prefix_lcm fib n <= seq_prefix_lcm fib (SUC n)`,
  GEN_TAC THEN MATCH_MP_TAC (ARITH_RULE `(a<=b \/ b=0) /\ 0<b ==> a<=b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_LE THEN REWRITE_TAC[seq_prefix_lcm] THEN MESON_TAC[DIVIDES_LCM;DIVIDES_REFL];
    REWRITE_TAC[cover_prefix_pos]]);;

let FIB_PREFIX_LCM_STRICT = prove
 (`!n. seq_prefix_lcm fib n<seq_prefix_lcm fib (SUC n) <=> 2<=n`,
  GEN_TAC THEN ASM_CASES_TAC `n<=1` THENL
   [SUBGOAL_THEN `fib(SUC n)=1` ASSUME_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `n<=1 ==> SUC n=1 \/ SUC n=2`;fp_small];ALL_TAC] THEN
    ASM_REWRITE_TAC[seq_prefix_lcm;LCM_1;LT_REFL] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `2<=n /\ 3<=SUC n` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC;ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPEC `SUC n` FIB_PRIME_POWER_RANK_IFF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(p EXP (SUC e) divides seq_prefix_lcm fib n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[cover_power_prefix] THEN ASM_MESON_TAC[first_zero_index;ARITH_RULE `~(SUC n<=m /\ m<=n)`];ALL_TAC] THEN
  SUBGOAL_THEN `~(lcm(seq_prefix_lcm fib n,fib(SUC n))=seq_prefix_lcm fib n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[first_zero_index;DIVIDES_LCM];ALL_TAC] THEN
  MP_TAC(SPEC `n:num` cover_prefix_le) THEN REWRITE_TAC[seq_prefix_lcm] THEN ASM_ARITH_TAC);;

let reduced_fib_indices = new_definition
 `reduced_fib_indices xs <=> !x. MEM x xs ==> ~(x=1) /\ ~(x=2) /\
     (!z. MEM z xs /\ x divides z ==> x=z)`;;

let cover_reduced_inclusion = prove
 (`!a b. reduced_fib_indices a /\ reduced_fib_indices b /\
         fib_list_lcm a divides fib_list_lcm b /\ fib_list_lcm b divides fib_list_lcm a
         ==> !x. MEM x a ==> MEM x b`,
  REWRITE_TAC[reduced_fib_indices;FIB_LIST_LCM_DVD_IFF] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?y. MEM y b /\ x divides y` (X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?z. MEM z a /\ y divides z` (X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `x:num=z` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_TRANS];ALL_TAC] THEN
  ASM_MESON_TAC[DIVIDES_ANTISYM]);;

let FIB_LIST_LCM_ANTICHAIN_UNIQUE = prove
 (`!xs ys. reduced_fib_indices xs /\ reduced_fib_indices ys ==>
     (fib_list_lcm xs = fib_list_lcm ys <=> !n. MEM n xs <=> MEM n ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_MESON_TAC[cover_reduced_inclusion;DIVIDES_REFL];
    DISCH_TAC THEN MATCH_MP_TAC (MESON[DIVIDES_ANTISYM] `a divides b /\ b divides a ==> a=b`) THEN
    REWRITE_TAC[FIB_LIST_LCM_DVD_IFF] THEN ASM_MESON_TAC[DIVIDES_REFL]]);;

let sampled_first = new_definition
 `sampled_first d s n <=> 0<n /\ d divides fib(s*n) /\
    (!k. 0<k /\ d divides fib(s*k) ==> n<=k)`;;

let SAMPLED_RANK_HITS = prove
 (`!d r s t k. first_zero_index d r /\ 0<s /\ s*t=lcm(s,r)
     ==> (d divides fib(s*k) <=> t divides k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[layer_index_hits] THEN
  SUBGOAL_THEN `(r divides s*k <=> lcm(s,r) divides s*k)` SUBST1_TAC THENL
   [REWRITE_TAC[LCM_DIVIDES] THEN CONV_TAC NUMBER_RULE;
    ASM_MESON_TAC[DIVIDES_LMUL2_EQ;LT_NZ]]);;

let sampled_minimal_multiple = prove
 (`!t n. 0<t ==> ((0<n /\ t divides n /\ (!k. 0<k /\ t divides k ==> n<=k)) <=> n=t)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN SUBGOAL_THEN `n<=t` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[DIVIDES_REFL];ALL_TAC] THEN
    MP_TAC(SPECL [`t:num`;`n:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`t:num`;`k:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let SAMPLED_RANK_LCM = prove
 (`!d r s n. first_zero_index d r /\ 0<s ==> (sampled_first d s n <=> s*n=lcm(s,r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(SPECL [`s:num`;`r:num`] LCM)) THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` ASSUME_TAC) THEN
  SUBGOAL_THEN `0<t` ASSUME_TAC THENL
   [UNDISCH_TAC `first_zero_index d r` THEN REWRITE_TAC[first_zero_index] THEN STRIP_TAC THEN
    ASM_CASES_TAC `t=0` THENL
     [UNDISCH_TAC `lcm(s,r)=s*t` THEN ASM_SIMP_TAC[MULT_CLAUSES;LCM_ZERO;LT_NZ] THEN ASM_ARITH_TAC;ASM_ARITH_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `!k. d divides fib(s*k) <=> t divides k` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC (SPECL [`d:num`;`r:num`;`s:num`;`t:num`;`k:num`] SAMPLED_RANK_HITS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[sampled_first] THEN ASM_SIMP_TAC[sampled_minimal_multiple;EQ_MULT_LCANCEL;LT_NZ] THEN ASM_ARITH_TAC);;

let SAMPLED_PRIMITIVE_RANKS = prove
 (`!s n. 0<s /\ 0<n ==> ((?p. prime p /\ sampled_first p s n) <=>
     ?r. 0<r /\ r<=s*n /\ ~(r=1) /\ ~(r=2) /\ ~(r=6) /\ ~(r=12) /\ s*n=lcm(s,r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?r. 0<r /\ p divides fib r` MP_TAC THENL
     [EXISTS_TAC `s*n:num` THEN ASM_MESON_TAC[LT_MULT;sampled_first];ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `first_zero_index p r` ASSUME_TAC THENL
     [REWRITE_TAC[first_zero_index] THEN ASM_MESON_TAC[NOT_LE];ALL_TAC] THEN
    EXISTS_TAC `r:num` THEN
    SUBGOAL_THEN `r<=s*n:num` ASSUME_TAC THENL
     [ASM_MESON_TAC[first_zero_index;sampled_first;LT_MULT];ALL_TAC] THEN
    ASM_MESON_TAC[FIBONACCI_PRIMITIVE_IFF;SAMPLED_RANK_LCM];
    DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `r:num` FIBONACCI_PRIMITIVE_IFF) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SAMPLED_RANK_LCM]]);;

let sampled_small_table = prove
 (`!s. s<13 ==> !n. n<13 ==> 0<s /\ 0<n /\ s*n<=12 ==>
   (~(!r. r<13 ==> ~(0<r /\ r<=s*n /\ ~(r=1) /\ ~(r=2) /\ ~(r=6) /\ ~(r=12) /\ s*n=lcm(s,r))) <=>
   (~(s=1) \/ ~(n=1) /\ ~(n=2) /\ ~(n=6) /\ ~(n=12)) /\
   (~(s=2) \/ ~(n=1) /\ ~(n=6)) /\ (~(s=3) \/ ~(n=2)))`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV LCM_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let SAMPLED_PRIMITIVE_IFF = prove
 (`!s n. 0<s /\ 0<n ==> ((?p. prime p /\ sampled_first p s n) <=>
   (~(s=1) \/ ~(n=1) /\ ~(n=2) /\ ~(n=6) /\ ~(n=12)) /\
   (~(s=2) \/ ~(n=1) /\ ~(n=6)) /\ (~(s=3) \/ ~(n=2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SAMPLED_PRIMITIVE_RANKS] THEN
  ASM_CASES_TAC `s*n<=12` THENL
   [SUBGOAL_THEN `s<13 /\ n<13` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LE_MULT_LCANCEL;LE_MULT_RCANCEL;MULT_CLAUSES;LT_NZ;
        ARITH_RULE `a<=b /\ b<=12 ==> a<13`;ARITH_RULE `0<a ==> 1<=a`];ALL_TAC] THEN
    MP_TAC(SPECL [`s:num`;`n:num`] (REWRITE_RULE[RIGHT_IMP_FORALL_THM;IMP_IMP] sampled_small_table)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[ARITH_RULE `r<=s*n /\ s*n<=12 ==> r<13`;ASSUME `s*n<=12`];
    SUBGOAL_THEN `(~(s=1) \/ ~(n=1) /\ ~(n=2) /\ ~(n=6) /\ ~(n=12)) /\
      (~(s=2) \/ ~(n=1) /\ ~(n=6)) /\ (~(s=3) \/ ~(n=2))` ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REWRITE_TAC[TAUT `~a \/ b <=> a ==> b`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `s*n:num` THEN
    REWRITE_TAC[LCM_UNIQUE] THEN TRY(CONV_TAC NUMBER_RULE) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(a<=12) ==> 0<a /\ ~(a=1) /\ ~(a=2) /\ ~(a=6) /\ ~(a=12)`;LE_REFL] THEN
    CONV_TAC NUMBER_RULE]);;

let sampled_sieve = new_definition
 `sampled_sieve a n ks = fib_sieve (MAP (( * ) a) ks) (fib(a*n))`;;

let SAMPLED_SHARED_DIVISOR = prove
 (`!a m n d. d divides fib(a*gcd(m,n)) <=> d divides fib(a*m) /\ d divides fib(a*n)`,
  REWRITE_TAC[GSYM GCD_LMUL;GSYM rank_gcd_fib;DIVIDES_GCD]);;

let SAMPLED_RANK_COFACTOR = prove
 (`!a d n. 0<n ==> (sampled_first d a n <=> d divides fib(a*n) /\
       (!k q. prime q /\ n=k*q ==> ~(d divides fib(a*k))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[sampled_first] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `0<k /\ k<n` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `0<k` ASSUME_TAC THENL [ASM_MESON_TAC[MULT_EQ_0;LT_NZ];ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `k=k*1`] THEN
      ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=t ==> 1<t`;LT_NZ];
      ASM_MESON_TAC[NOT_LE]];
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN ASM_CASES_TAC `n<=m:num` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `g=gcd(n,m)` THEN
    SUBGOAL_THEN `g divides n /\ g divides m /\ d divides fib(a*g)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN ASM_REWRITE_TAC[GCD;SAMPLED_SHARED_DIVISOR];ALL_TAC] THEN
    SUBGOAL_THEN `~(g:num=n)` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_LE;LT_NZ];ALL_TAC] THEN
    MP_TAC(SPECL [`g:num`;`n:num`] rank_prime_cover) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `fib(a*g) divides fib(a*k)` ASSUME_TAC THENL
     [MATCH_MP_TAC layer_fib_dvd THEN ASM_MESON_TAC[NUMBER_RULE `g divides k ==> a*g divides a*k`];
      ASM_MESON_TAC[DIVIDES_TRANS]]]);;

let sampled_sieve_cuts = prove
 (`!a n ks d. 0<a /\ 0<n ==> (d divides sampled_sieve a n ks <=>
     d divides fib(a*n) /\ (!k. MEM k ks ==> coprime(d,fib(a*k))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[sampled_sieve;FIB_SIEVE_DIVISORS;sieve_fib_pos;LT_MULT;MEM_MAP] THEN
  MESON_TAC[]);;

let SAMPLED_SIEVE_DIVISORS = prove
 (`!a n ks d. 0<a /\ 0<n /\ prime_cuts n ks ==>
    (d divides sampled_sieve a n ks <=>
     d divides fib(a*n) /\ (!j. 0<j /\ j<n ==> coprime(d,fib(a*j))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_cuts] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[sampled_sieve_cuts] THEN
  EQ_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "div") (LABEL_TAC "clean")) THEN
  ASM_REWRITE_TAC[] THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[COPRIME_GCD] THEN
    MATCH_MP_TAC(TAUT `(~P ==> F) ==> P`) THEN DISCH_TAC THEN
    MP_TAC(SPEC `gcd(d,fib(a*j))` PRIME_FACTOR) THEN ASM_REWRITE_TAC[DIVIDES_GCD] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `sampled_first p a n` MP_TAC THENL
     [ASM_SIMP_TAC[SAMPLED_RANK_COFACTOR] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPECL [`d:num`;`fib(a*k)`;`p:num`] sieve_clean_prime) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "clean" MATCH_MP_TAC THEN ASM_MESON_TAC[];
      REWRITE_TAC[sampled_first] THEN ASM_MESON_TAC[NOT_LT]];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN USE_THEN "clean" MATCH_MP_TAC THEN
    SUBGOAL_THEN `?q. prime q /\ n=k*q` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(k=0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `n=k*q` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[LT_NZ] THEN GEN_REWRITE_TAC LAND_CONV [GSYM(ARITH_RULE `k*1=k`)] THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2<=q ==> 1<q`]]);;

let SAMPLED_SIEVE_PRIME_POWERS = prove
 (`!a n ks p e. 0<a /\ 0<n /\ prime_cuts n ks /\ prime p ==>
     (p EXP (SUC e) divides sampled_sieve a n ks <=>
      p EXP (SUC e) divides fib(a*n) /\ sampled_first p a n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SAMPLED_SIEVE_DIVISORS; COPRIME_LEXP;
    NOT_SUC; PRIME_COPRIME_EQ; sampled_first] THEN
  SUBGOAL_THEN `p divides p EXP (SUC e)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP] THEN NUMBER_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[DIVIDES_TRANS; NOT_LT]);;

let sampled_no_prime_unit = prove
 (`!a n ks. 0<a /\ 0<n /\ prime_cuts n ks ==>
    (sampled_sieve a n ks=1 <=> ~(?p. prime p /\ sampled_first p a n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p ==> (p divides sampled_sieve a n ks <=> sampled_first p a n)` ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:num`;`n:num`;`ks:num list`;`p:num`;`0`] SAMPLED_SIEVE_PRIME_POWERS) THEN
    ASM_REWRITE_TAC[EXP_1; ARITH_RULE `SUC 0=1`; sampled_first] THEN MESON_TAC[];
    ASM_MESON_TAC[PRIME_FACTOR; DIVIDES_ONE; PRIME_1]]);;

let SAMPLED_SIEVE_UNIT_IFF = prove
 (`!a n ks. 0<a /\ 0<n /\ prime_cuts n ks ==>
    (sampled_sieve a n ks=1 <=>
     a=1 /\ (n=1 \/ n=2 \/ n=6 \/ n=12) \/ a=2 /\ (n=1 \/ n=6) \/ a=3 /\ n=2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[sampled_no_prime_unit;SAMPLED_PRIMITIVE_IFF] THEN CONV_TAC TAUT);;

let SAMPLED_SIEVE_STRIDE_MULTIPLE = prove
 (`!a b n xs ys. 0<a /\ 0<b /\ 0<n /\ prime_cuts (b*n) xs /\ prime_cuts n ys ==>
    sampled_sieve a (b*n) xs divides sampled_sieve (a*b) n ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `d=sampled_sieve a (b*n) xs` THEN
  SUBGOAL_THEN `d divides sampled_sieve a (b*n) xs` MP_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_REFL];ALL_TAC] THEN
  ASM_SIMP_TAC[SAMPLED_SIEVE_DIVISORS;LT_MULT;GSYM MULT_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fine")) THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN STRIP_TAC THEN USE_THEN "fine" (MP_TAC o SPEC `b*j:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LT_MULT;LT_MULT_LCANCEL] THEN ASM_ARITH_TAC;REWRITE_TAC[]]);;
let SAMPLED_SIEVE_COFACTORS = prove
 (`!a n ks d. 0<a /\ 0<n /\ prime_cuts n ks ==>
    (d divides sampled_sieve a n ks <=> d divides fib(a*n) /\
       (!q. prime q /\ q divides n ==> coprime(d,fib((a*n) DIV q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[sampled_sieve_cuts] THEN
  SUBGOAL_THEN `!q k. prime q /\ n=k*q ==> (a*n) DIV q=a*k` (LABEL_TAC "index") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MULT_ASSOC] THEN
    ASM_SIMP_TAC[ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT;PRIME_IMP_NZ];ALL_TAC] THEN
  UNDISCH_TAC `prime_cuts n ks` THEN REWRITE_TAC[prime_cuts] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(P <=> Q) ==> (H /\ P <=> H /\ Q)`) THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "clean") THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?k. n=k*q` (X_CHOOSE_TAC `k:num`) THENL
     [ASM_MESON_TAC[divides;MULT_SYM];ALL_TAC] THEN
    SUBGOAL_THEN `MEM (k:num) ks` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `(a*n) DIV q=a*k` SUBST1_TAC THENL
     [USE_THEN "index" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];USE_THEN "clean" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "clean") THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?q. prime q /\ n=k*q` (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `q divides n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN NUMBER_TAC;ALL_TAC] THEN
    USE_THEN "clean" (MP_TAC o SPEC `q:num`) THEN
    DISCH_THEN(fun th -> MP_TAC(MP th (CONJ (ASSUME `prime q`) (ASSUME `q divides n`)))) THEN
    USE_THEN "index" (fun th -> REWRITE_TAC[MATCH_MP (SPECL [`q:num`;`k:num`] th)
      (CONJ (ASSUME `prime q`) (ASSUME `n=k*q`))])]);;

let SAMPLED_SIEVE_SAME_SUPPORT = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\
    a*n=b*m /\ (!q. prime q ==> (q divides n <=> q divides m)) ==>
    sampled_sieve a n xs=sampled_sieve b m ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d. d divides sampled_sieve a n xs <=> d divides sampled_sieve b m ys` MP_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[SAMPLED_SIEVE_COFACTORS] THEN ASM_MESON_TAC[];
    MESON_TAC[DIVIDES_ANTISYM;DIVIDES_REFL]]);;

let SAMPLED_SIEVE_GCD = prove
 (`!a b c n m xs ys zs. 0<a /\ 0<b /\ 0<c /\ 0<n /\ 0<m /\ prime_cuts n xs /\
    prime_cuts m ys /\ prime_cuts (lcm(n,m)) zs /\ a*n=b*m /\ a*n=c*lcm(n,m) ==>
    gcd(sampled_sieve a n xs,sampled_sieve b m ys)=sampled_sieve c (lcm(n,m)) zs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<lcm(n,m)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_NZ;LCM_ZERO];ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q ==> (q divides lcm(n,m) <=> q divides n \/ q divides m)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`n:num`;`m:num`;`q:num`;`1`] PRIMEPOW_DIVIDES_LCM) THEN
    ASM_REWRITE_TAC[EXP_1];ALL_TAC] THEN
  SUBGOAL_THEN `!d. d divides gcd(sampled_sieve a n xs,sampled_sieve b m ys) <=>
                       d divides sampled_sieve c (lcm(n,m)) zs` MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[DIVIDES_GCD] THEN ASM_SIMP_TAC[SAMPLED_SIEVE_COFACTORS] THEN
    ASM_MESON_TAC[];MESON_TAC[DIVIDES_ANTISYM;DIVIDES_REFL]]);;

let fib_rank_basis = new_definition
 `fib_rank_basis h = if h=1 \/ h=2 then [] else if h=6 then [3] else if h=12 then [3;4] else [h]`;;

let FIB_RANK_BASIS_WITNESSES = prove
 (`!h r. 0<h /\ MEM r (fib_rank_basis h) ==> r divides h /\ (?p. prime p /\ first_zero_index p r)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `0<h /\ MEM r (fib_rank_basis h) ==> r divides h /\ 0<r /\
    ~(r=1) /\ ~(r=2) /\ ~(r=6) /\ ~(r=12)` MP_TAC THENL
   [REWRITE_TAC[fib_rank_basis] THEN
    ASM_CASES_TAC `h=1` THEN ASM_REWRITE_TAC[MEM] THEN
    ASM_CASES_TAC `h=2` THEN ASM_REWRITE_TAC[MEM] THEN
    ASM_CASES_TAC `h=6` THEN ASM_REWRITE_TAC[MEM] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN ARITH_TAC;ALL_TAC] THEN
    ASM_CASES_TAC `h=12` THEN ASM_REWRITE_TAC[MEM] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_ARITH_TAC];
    MESON_TAC[FIBONACCI_PRIMITIVE_IFF]]);;

let FIB_RANK_BASIS_COPRIME = prove
 (`!d h. coprime(d,fib h) <=> !r. MEM r (fib_rank_basis h) ==> coprime(d,fib r)`,
  SUBGOAL_THEN `fib 1=1 /\ fib 2=1 /\ fib 6=(fib 3) EXP 3 /\ fib 12=(fib 3) EXP 4*(fib 4) EXP 2`
    STRIP_ASSUME_TAC THENL [CONV_TAC range_sieve_conv;ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[fib_rank_basis] THEN
  ASM_CASES_TAC `h=1` THEN ASM_REWRITE_TAC[MEM;COPRIME_1] THEN
  ASM_CASES_TAC `h=2` THEN ASM_REWRITE_TAC[MEM;COPRIME_1] THEN
  ASM_CASES_TAC `h=6` THEN ASM_REWRITE_TAC[MEM;COPRIME_REXP;COPRIME_RMUL;ARITH] THEN
  ASM_CASES_TAC `h=12` THEN ASM_REWRITE_TAC[MEM;COPRIME_REXP;COPRIME_RMUL;ARITH] THEN MESON_TAC[]);;

let SAMPLED_SIEVE_RANK_CUT = prove
 (`!a n xs h. 0<a /\ 0<n /\ prime_cuts n xs /\ h divides a*n /\
    (?p. prime p /\ first_zero_index p h) ==>
    (coprime(sampled_sieve a n xs,fib h) <=> ~(lcm(a,h)=a*n))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN EQ_TAC THENL
   [REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `sampled_first p a n` ASSUME_TAC THENL [ASM_MESON_TAC[SAMPLED_RANK_LCM];ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`;`n:num`;`xs:num list`;`p:num`;`0`] SAMPLED_SIEVE_PRIME_POWERS) THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC 0=1`;EXP_1] THEN
    ASM_MESON_TAC[sieve_clean_prime;sampled_first;first_zero_index];
    DISCH_TAC THEN MP_TAC(CONJUNCT1(SPECL [`a:num`;`h:num`] LCM)) THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    SUBGOAL_THEN `0<h` ASSUME_TAC THENL [ASM_MESON_TAC[first_zero_index];ALL_TAC] THEN
    SUBGOAL_THEN `0<k` ASSUME_TAC THENL
     [ASM_CASES_TAC `k=0` THENL
       [UNDISCH_TAC `lcm(a,h)=a*k` THEN ASM_REWRITE_TAC[MULT_CLAUSES;LCM_ZERO] THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];ALL_TAC] THEN
    SUBGOAL_THEN `lcm(a,h) divides a*n` MP_TAC THENL [REWRITE_TAC[LCM_DIVIDES] THEN ASM_REWRITE_TAC[NUMBER_RULE `a divides a*n`];ALL_TAC] THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ;ARITH_RULE `0<a ==> ~(a=0)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `k<n` ASSUME_TAC THENL
     [MP_TAC(SPECL [`k:num`;`n:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `k=n:num` THENL [ASM_MESON_TAC[];ASM_ARITH_TAC];ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`;`n:num`;`xs:num list`;`sampled_sieve a n xs`] SAMPLED_SIEVE_DIVISORS) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `k:num`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC COPRIME_DIVISORS THEN MAP_EVERY EXISTS_TAC [`sampled_sieve a n xs`;`fib(a*k)`] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN MATCH_MP_TAC layer_fib_dvd THEN ASM_MESON_TAC[LCM]]);;

let SAMPLED_SIEVE_COPRIME_TEST = prove
 (`!a n xs h. 0<a /\ 0<n /\ prime_cuts n xs /\ 0<h /\ h divides a*n ==>
     (coprime(sampled_sieve a n xs,fib h) <=> !r. MEM r (fib_rank_basis h) ==> ~(lcm(a,r)=a*n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[FIB_RANK_BASIS_COPRIME] THEN
  MATCH_MP_TAC (MESON[] `(!r. M r ==> (P r <=> Q r)) ==> ((!r. M r ==> P r) <=> (!r. M r ==> Q r))`) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SAMPLED_SIEVE_RANK_CUT THEN
  ASM_MESON_TAC[FIB_RANK_BASIS_WITNESSES;DIVIDES_TRANS]);;

let sampled_inclusion = new_definition
 `sampled_inclusion a n m <=> !q. prime q /\ q divides m ==>
     !r. MEM r (fib_rank_basis ((a*n) DIV q)) ==> ~(lcm(a,r)=a*n)`;;

let order_positive_cofactor = prove
 (`!v q. 0<v /\ q divides v ==> 0<v DIV q /\ (v DIV q) divides v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(EQ_MP (SPECL [`q:num`;`v:num`] DIVIDES_DIV_MULT) (ASSUME `q divides v`)) THEN
  ABBREV_TAC `z=v DIV q` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_CASES_TAC `z=0` THENL [UNDISCH_TAC `z*q=v` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;ASM_ARITH_TAC];
    ASM_MESON_TAC[NUMBER_RULE `z divides z*q`]]);;

let SAMPLED_SIEVE_DVD_TEST = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m ==>
    (sampled_sieve a n xs divides sampled_sieve b m ys <=> sampled_inclusion a n m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sampled_sieve a n xs divides fib(a*n)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:num`;`n:num`;`xs:num list`;`sampled_sieve a n xs`] SAMPLED_SIEVE_DIVISORS) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides m ==>
    (coprime(sampled_sieve a n xs,fib((a*n) DIV q)) <=>
      !r. MEM r (fib_rank_basis ((a*n) DIV q)) ==> ~(lcm(a,r)=a*n))` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `0<a*n /\ q divides a*n` ASSUME_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[LT_MULT] THEN ASM_REWRITE_TAC[];
       ASM_MESON_TAC[NUMBER_RULE `q divides m ==> q divides b*m`]];ALL_TAC] THEN
    MATCH_MP_TAC SAMPLED_SIEVE_COPRIME_TEST THEN
    MP_TAC(MATCH_MP (SPECL [`a*n:num`;`q:num`] order_positive_cofactor) (ASSUME `0<a*n /\ q divides a*n`)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MATCH_MP (SPECL [`b:num`;`m:num`;`ys:num list`;`sampled_sieve a n xs`] SAMPLED_SIEVE_COFACTORS)
      (end_itlist CONJ (map ASSUME [`0<b`;`0<m`;`prime_cuts m ys`]))] THEN
    REWRITE_TAC[GSYM(ASSUME `a*n=b*m`);sampled_inclusion;ASSUME `sampled_sieve a n xs divides fib(a*n)`] THEN
    MATCH_MP_TAC (MESON[] `(!q. H q ==> (P q <=> Q q)) ==> ((!q. H q ==> P q) <=> (!q. H q ==> Q q))`) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let SAMPLED_SIEVE_EQ_TEST = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m ==>
    (sampled_sieve a n xs=sampled_sieve b m ys <=> sampled_inclusion a n m /\ sampled_inclusion b m n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`;`b:num`;`n:num`;`m:num`;`xs:num list`;`ys:num list`] SAMPLED_SIEVE_DVD_TEST) THEN
  MP_TAC(SPECL [`b:num`;`a:num`;`m:num`;`n:num`;`ys:num list`;`xs:num list`] SAMPLED_SIEVE_DVD_TEST) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_ANTISYM;DIVIDES_REFL]);;

let LCM_PRIME_COFACTOR_EQ = prove
 (`!a n q. 0<a /\ 0<n /\ prime q /\ q divides a*n ==>
    (lcm(a,(a*n) DIV q)=a*n <=> ~(q divides n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(EQ_MP (SPECL [`q:num`;`a*n:num`] DIVIDES_DIV_MULT) (ASSUME `q divides a*n`)) THEN
  ABBREV_TAC `c=(a*n) DIV q` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(c=0) /\ ~(a=0) /\ ~(q=0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0;ARITH_RULE `0<k ==> ~(k=0)`;PRIME_IMP_NZ];ALL_TAC] THEN
  SUBGOAL_THEN `a divides c <=> q divides n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`;`n:num`;`a:num`] DIVIDES_LMUL2_EQ) THEN
    MP_TAC(SPECL [`a:num`;`c:num`;`q:num`] DIVIDES_RMUL2_EQ) THEN
    ASM_REWRITE_TAC[] THEN ITAUT_TAC;ALL_TAC] THEN
  MP_TAC(CONJUNCT2(SPECL [`a:num`;`c:num`] LCM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:num` ASSUME_TAC o REWRITE_RULE[divides]) (MP_TAC o SPEC `a*n:num`)) THEN
  SUBGOAL_THEN `a divides a*n /\ c divides a*n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_RULE `k divides k*v`];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `t divides q` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:num`;`q:num`;`c:num`] DIVIDES_LMUL2_EQ) THEN
    REWRITE_TAC[GSYM(ASSUME `lcm(a,c)=c*t`);ASSUME `c*q=a*n`] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `q divides n` THENL
   [SUBGOAL_THEN `lcm(a,c)=c` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN ASM_MESON_TAC[LCM_DIVIDES;LCM;DIVIDES_REFL];ALL_TAC] THEN
    MP_TAC(SPECL [`c:num`;`1`;`q:num`] EQ_MULT_LCANCEL) THEN REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[PRIME_1];
    SUBGOAL_THEN `(t:num)=q` MP_TAC THENL
     [MP_TAC(SPEC `t:num` (CONJUNCT2(REWRITE_RULE[prime] (ASSUME `prime q`)))) THEN
      ASM_MESON_TAC[CONJUNCT1(SPECL [`a:num`;`c:num`] LCM);MULT_CLAUSES];ASM_MESON_TAC[]]]);;

let SAMPLED_SIEVE_REGULAR_DVD = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m /\
    (!q. prime q /\ q divides m ==> ~((a*n) DIV q=1) /\ ~((a*n) DIV q=2) /\
         ~((a*n) DIV q=6) /\ ~((a*n) DIV q=12)) ==>
    (sampled_sieve a n xs divides sampled_sieve b m ys <=> !q. prime q /\ q divides m ==> q divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SAMPLED_SIEVE_DVD_TEST;sampled_inclusion] THEN
  MATCH_MP_TAC (MESON[] `(!q. H q ==> (P q <=> Q q)) ==> ((!q. H q ==> P q) <=> (!q. H q ==> Q q))`) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `q divides a*n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_LMUL];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[fib_rank_basis;MEM] THEN ASM_MESON_TAC[LCM_PRIME_COFACTOR_EQ]);;
let SAMPLED_SIEVE_REGULAR_EQ = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m /\
    (!q. prime q /\ q divides a*n ==> ~((a*n) DIV q=1) /\ ~((a*n) DIV q=2) /\
         ~((a*n) DIV q=6) /\ ~((a*n) DIV q=12)) ==>
    (sampled_sieve a n xs=sampled_sieve b m ys <=> !q. prime q ==> (q divides n <=> q divides m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sampled_sieve a n xs divides sampled_sieve b m ys <=>
    !q. prime q /\ q divides m ==> q divides n` ASSUME_TAC THENL
   [MATCH_MP_TAC SAMPLED_SIEVE_REGULAR_DVD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[DIVIDES_LMUL];ALL_TAC] THEN
  SUBGOAL_THEN `sampled_sieve b m ys divides sampled_sieve a n xs <=>
    !q. prime q /\ q divides n ==> q divides m` ASSUME_TAC THENL
   [MATCH_MP_TAC SAMPLED_SIEVE_REGULAR_DVD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[DIVIDES_LMUL];ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM DIVIDES_ANTISYM] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LCM_COMPLEMENT_PRODUCT = prove
 (`!a n r t. 0<n /\ 0<t /\ a*n=r*t ==> lcm(a,r)*gcd(t,n)=a*n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n*t)*lcm(a,r)=(a*n)*lcm(t,n)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM LCM_LMUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [CONV_TAC NUM_RING;
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(n*t)*r=(r*t)*n`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `(n*t)*(lcm(a,r)*gcd(t,n))=(n*t)*(a*n)` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [MULT_ASSOC] THEN
    REWRITE_TAC[ASSUME `(n*t)*lcm(a,r)=(a*n)*lcm(t,n)`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM MULT_ASSOC] THEN REWRITE_TAC[MULT_LCM_GCD] THEN CONV_TAC NUM_RING;
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL;MULT_EQ_0] THEN ASM_ARITH_TAC]);;

let LCM_COMPLEMENT_FULL = prove
 (`!a n r t. 0<a /\ 0<n /\ 0<t /\ a*n=r*t ==> (lcm(a,r)=a*n <=> coprime(t,n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`;`n:num`;`r:num`;`t:num`] LCM_COMPLEMENT_PRODUCT) THEN
  ASM_REWRITE_TAC[COPRIME_GCD] THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`r*t:num`;`gcd(t,n)`;`1`] EQ_MULT_LCANCEL) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[MULT_EQ_0;ARITH_RULE `0<k ==> ~(k=0)`];
    ASM_MESON_TAC[MULT_CLAUSES]]);;

let cut_covered = new_definition
 `cut_covered n q h <=> q divides n \/ h=1 \/ h=2 \/ (h=6 /\ 2 divides n) \/
                     (h=12 /\ 2 divides n /\ 3 divides n)`;;

let SAMPLED_CUT_COVERED_IFF = prove
 (`!a n h q. 0<a /\ 0<n /\ prime q /\ a*n=h*q ==>
     ((!r. MEM r (fib_rank_basis h) ==> ~(lcm(a,r)=a*n)) <=> cut_covered n q h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<q` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2;ARITH_RULE `2<=q ==> 0<q`];ALL_TAC] THEN
  ASM_CASES_TAC `h=1` THENL [ASM_REWRITE_TAC[fib_rank_basis;cut_covered;MEM];ALL_TAC] THEN
  ASM_CASES_TAC `h=2` THENL [ASM_REWRITE_TAC[fib_rank_basis;cut_covered;MEM];ALL_TAC] THEN
  ASM_CASES_TAC `h=6` THENL
   [SUBGOAL_THEN `lcm(a,3)=a*n <=> coprime(2*q,n)` ASSUME_TAC THENL
     [MATCH_MP_TAC LCM_COMPLEMENT_FULL THEN ASM_REWRITE_TAC[LT_MULT;ARITH] THEN CONV_TAC NUM_RING;ALL_TAC] THEN
    ASM_REWRITE_TAC[fib_rank_basis;cut_covered;MEM;ARITH] THEN
    ASM_MESON_TAC[COPRIME_LMUL;PRIME_COPRIME_EQ;PRIME_2];ALL_TAC] THEN
  ASM_CASES_TAC `h=12` THENL
   [SUBGOAL_THEN `lcm(a,3)=a*n <=> coprime(2*(2*q),n)` ASSUME_TAC THENL
     [MATCH_MP_TAC LCM_COMPLEMENT_FULL THEN ASM_REWRITE_TAC[LT_MULT;ARITH] THEN CONV_TAC NUM_RING;ALL_TAC] THEN
    SUBGOAL_THEN `lcm(a,4)=a*n <=> coprime(3*q,n)` ASSUME_TAC THENL
     [MATCH_MP_TAC LCM_COMPLEMENT_FULL THEN ASM_REWRITE_TAC[LT_MULT;ARITH] THEN CONV_TAC NUM_RING;ALL_TAC] THEN
    ASM_REWRITE_TAC[fib_rank_basis;cut_covered;MEM;ARITH] THEN
    ASM_MESON_TAC[COPRIME_LMUL;PRIME_COPRIME_EQ;PRIME_2;EQT_ELIM(PRIME_CONV `prime 3`)];ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`;`n:num`;`h:num`;`q:num`] LCM_COMPLEMENT_FULL) THEN
  ASM_REWRITE_TAC[fib_rank_basis;cut_covered;MEM] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ]);;

let SAMPLED_SIEVE_COMPLETE_DVD = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m ==>
    (sampled_sieve a n xs divides sampled_sieve b m ys <=>
     !q. prime q /\ q divides m ==> cut_covered n q ((a*n) DIV q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (SPECL [`a:num`;`b:num`;`n:num`;`m:num`;`xs:num list`;`ys:num list`] SAMPLED_SIEVE_DVD_TEST)
    (end_itlist CONJ (map ASSUME [`0<a`;`0<b`;`0<n`;`0<m`;`prime_cuts n xs`;`prime_cuts m ys`;`a*n=b*m`]))) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[sampled_inclusion] THEN
  MATCH_MP_TAC (MESON[] `(!q. H q ==> (P q <=> Q q)) ==> ((!q. H q ==> P q) <=> (!q. H q ==> Q q))`) THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SAMPLED_CUT_COVERED_IFF THEN
  SUBGOAL_THEN `q divides a*n` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_LMUL];ALL_TAC] THEN
  ASM_MESON_TAC[DIVIDES_DIV_MULT]);;

let SAMPLED_SIEVE_COMPLETE_EQ = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m ==>
    (sampled_sieve a n xs=sampled_sieve b m ys <=>
     (!q. prime q /\ q divides m ==> cut_covered n q ((a*n) DIV q)) /\
     (!q. prime q /\ q divides n ==> cut_covered m q ((b*m) DIV q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`;`b:num`;`n:num`;`m:num`;`xs:num list`;`ys:num list`] SAMPLED_SIEVE_COMPLETE_DVD) THEN
  MP_TAC(SPECL [`b:num`;`a:num`;`m:num`;`n:num`;`ys:num list`;`xs:num list`] SAMPLED_SIEVE_COMPLETE_DVD) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[DIVIDES_ANTISYM]);;

let EXCEPTIONAL_CUT_UNIQUE = prove
 (`!p q N. prime p /\ prime q /\
    (N=p \/ N=2*p \/ N=6*p \/ N=12*p) /\ (N=q \/ N=2*q \/ N=6*q \/ N=12*q) ==> p=q`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `p=q \/ p=2*q \/ p=3*q \/ p=6*q \/ p=12*q \/
                         q=2*p \/ q=3*p \/ q=6*p \/ q=12*p` MP_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  ASM_MESON_TAC[DIVIDES_PRIME_PRIME; DIVIDES_LMUL; DIVIDES_REFL]);;

let SAMPLED_CUT_COPRIME = prove
 (`!a n xs h q. 0<a /\ 0<n /\ prime_cuts n xs /\ prime q /\ a*n=h*q ==>
    (cut_covered n q h <=> coprime(sampled_sieve a n xs,fib h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0<h` ASSUME_TAC THENL [ASM_MESON_TAC[LT_MULT; LT_NZ; MULT_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `h divides a*n` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`;`n:num`;`xs:num list`;`h:num`] SAMPLED_SIEVE_COPRIME_TEST) THEN
  MP_TAC(SPECL [`a:num`;`n:num`;`h:num`;`q:num`] SAMPLED_CUT_COVERED_IFF) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let SAMPLED_SIEVE_SIGNATURE_EQ = prove
 (`!a b n m xs ys. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m ==>
    (sampled_sieve a n xs=sampled_sieve b m ys <=>
     !q. prime q /\ q divides a*n ==> (cut_covered n q ((a*n) DIV q) <=> cut_covered m q ((a*n) DIV q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `a*n=((a*n) DIV q)*q` ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_DIV_MULT];ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`;`n:num`;`xs:num list`;`(a*n) DIV q`;`q:num`] SAMPLED_CUT_COPRIME) THEN
    MP_TAC(SPECL [`b:num`;`m:num`;`ys:num list`;`(a*n) DIV q`;`q:num`] SAMPLED_CUT_COPRIME) THEN
    ASM_MESON_TAC[];
    DISCH_TAC THEN MP_TAC(SPECL [`a:num`;`b:num`;`n:num`;`m:num`;`xs:num list`;`ys:num list`] SAMPLED_SIEVE_COMPLETE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `!u v w. u divides v ==> cut_covered v u w` ASSUME_TAC THENL [SIMP_TAC[cut_covered];ALL_TAC] THEN
    ASM_MESON_TAC[DIVIDES_LMUL]]);;

let sampled_signatures = new_recursive_definition list_RECURSION
 `(sampled_signatures [] missed = if missed then [[F];[T]] else [[T]]) /\
  (sampled_signatures (CONS flag fs) missed =
    APPEND (MAP (CONS F) (sampled_signatures fs (missed \/ flag)))
           (MAP (CONS T) (sampled_signatures fs missed)))`;;

let SAMPLED_SIGNATURE_COUNT = prove
 (`!fs. LENGTH (sampled_signatures fs T) = 2 * 2 EXP LENGTH fs /\
    LENGTH (sampled_signatures fs F) + 2 EXP LENGTH (FILTER (\b. ~b) fs) = 2 * 2 EXP LENGTH fs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[sampled_signatures; FILTER; LENGTH; EXP] THEN ARITH_TAC;ALL_TAC] THEN
  BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[sampled_signatures;FILTER;LENGTH;LENGTH_APPEND;LENGTH_MAP;EXP] THEN ASM_ARITH_TAC);;

let stride_other_cut = prove
 (`!N p u. (?q. prime p /\ prime q /\ p divides N /\ ~(p=q) /\ (N=q \/ N=2*q \/ N=6*q \/ N=12*q)) ==>
    (cut_covered u p (N DIV p) <=> p divides u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `q:num` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(N=p \/ N=2*p \/ N=6*p \/ N=12*p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EXCEPTIONAL_CUT_UNIQUE];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[DIVIDES_DIV_MULT] (ASSUME `p divides N`)) THEN
  REWRITE_TAC[cut_covered] THEN
  MAP_EVERY ASM_CASES_TAC [`N DIV p=1`;`N DIV p=2`;`N DIV p=6`;`N DIV p=12`] THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[]);;

let SAMPLED_SIEVE_ONE_CUT_EQ = prove
 (`!a b n m xs ys q. 0<a /\ 0<b /\ 0<n /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m /\ prime q /\
    (a*n=q \/ a*n=2*q \/ a*n=6*q \/ a*n=12*q) ==>
    (sampled_sieve a n xs=sampled_sieve b m ys <=>
     (cut_covered n q ((a*n) DIV q) <=> cut_covered m q ((a*n) DIV q)) /\
     (!p. prime p /\ p divides a*n /\ ~(p=q) ==> (p divides n <=> p divides m)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `q divides a*n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_LMUL;DIVIDES_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p /\ p divides a*n /\ ~(p=q) ==> !u. cut_covered u p ((a*n) DIV p) <=> p divides u` (LABEL_TAC "ordinary") THENL
   [GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN MATCH_MP_TAC stride_other_cut THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBST1_TAC(MATCH_MP (SPECL [`a:num`;`b:num`;`n:num`;`m:num`;`xs:num list`;`ys:num list`] SAMPLED_SIEVE_SIGNATURE_EQ)
    (end_itlist CONJ (map ASSUME [`0<a`;`0<b`;`0<n`;`0<m`;`prime_cuts n xs`;`prime_cuts m ys`;`a*n=b*m`]))) THEN
  MATCH_MP_TAC (prove
   (`D (q:num) /\ E q /\ (!p. D p /\ E p /\ ~(p=q) ==> (A p <=> X p) /\ (B p <=> Y p)) ==>
    ((!p. D p /\ E p ==> (A p <=> B p)) <=> (A q <=> B q) /\ (!p. D p /\ E p /\ ~(p=q) ==> (X p <=> Y p)))`,
    STRIP_TAC THEN EQ_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC THEN X_GEN_TAC `p:num` THEN ASM_CASES_TAC `p:num=q` THEN ASM_MESON_TAC[]])) THEN
  REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN USE_THEN "ordinary" (fun th ->
    let rule = MATCH_MP (SPEC `p:num` th) (end_itlist CONJ (map ASSUME [`prime p`;`p divides a*n`;`~(p:num=q)`])) in
    REWRITE_TAC[rule]));;

let stride_unrank = new_recursive_definition list_RECURSION
 `(stride_unrank [] i = []) /\
  (stride_unrank (CONS r rs) i = CONS (i MOD r) (stride_unrank rs (i DIV r)))`;;
let stride_rank = new_recursive_definition list_RECURSION
 `(stride_rank [] ds = 0) /\ (stride_rank (CONS r rs) ds =
   if ds=[] then 0 else HD ds + r * stride_rank rs (TL ds))`;;
let stride_digits = new_recursive_definition list_RECURSION
 `(stride_digits [] ds <=> ds=[]) /\ (stride_digits (CONS r rs) ds <=>
   ~(ds=[]) /\ HD ds < r /\ stride_digits rs (TL ds))`;;

let STRIDE_RANK_UNRANK = prove
 (`!rs i. i < ITLIST ( * ) rs 1 ==>
    stride_digits rs (stride_unrank rs i) /\ stride_rank rs (stride_unrank rs i)=i`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST;stride_unrank;stride_rank;stride_digits] THEN ARITH_TAC;ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ITLIST;stride_unrank;stride_digits;stride_rank;NOT_CONS_NIL;HD;TL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(h=0)` ASSUME_TAC THENL [ASM_MESON_TAC[ARITH_RULE `~(x<0)`;MULT_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `i DIV h < ITLIST ( * ) t 1` ASSUME_TAC THENL [ASM_SIMP_TAC[RDIV_LT_EQ];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i DIV h` o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`i:num`;`h:num`] DIVISION) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let STRIDE_UNRANK_RANK = prove
 (`!rs ds. stride_digits rs ds ==>
    stride_rank rs ds < ITLIST ( * ) rs 1 /\ stride_unrank rs (stride_rank rs ds)=ds`,
  LIST_INDUCT_TAC THENL [SIMP_TAC[stride_digits;stride_rank;stride_unrank;ITLIST;ARITH];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ds:num list` list_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `ds':num list` SUBST_ALL_TAC))) THENL
   [ASM_MESON_TAC[stride_digits];ALL_TAC] THEN
  UNDISCH_TAC `stride_digits (CONS h t) (CONS d ds')` THEN REWRITE_TAC[stride_digits;HD;TL;NOT_CONS_NIL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ds':num list` o check (is_forall o concl)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[stride_rank;HD;TL;NOT_CONS_NIL;ITLIST;stride_unrank] THEN
  SUBGOAL_THEN `(d+h*stride_rank t ds') DIV h = stride_rank t ds' /\ (d+h*stride_rank t ds') MOD h = d` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `h*SUC (stride_rank t ds')` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES;LT_ADD_RCANCEL;LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let CUT_CLASS_FLEXIBLE = prove
 (`!n m q h. (~(q=2) ==> (2 divides n <=> 2 divides m)) /\ (~(q=3) ==> (3 divides n <=> 3 divides m)) ==>
    ((cut_covered n q h <=> cut_covered m q h) <=>
     ((q divides n <=> q divides m) \/ h=1 \/ h=2 \/ (h=6 /\ ~(q=2) /\ 2 divides n) \/
      (h=12 /\ ~(q=2) /\ ~(q=3) /\ 2 divides n /\ 3 divides n)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q=2` THEN ASM_CASES_TAC `q=3` THEN ASM_REWRITE_TAC[cut_covered;ARITH] THEN CONV_TAC TAUT);;

let stride_prefix = new_recursive_definition num_RECURSION
 `(stride_prefix 0 lo tails = []) /\
  (stride_prefix (SUC w) lo tails = APPEND (stride_prefix w lo tails) (MAP (CONS (lo+w)) tails))`;;
let stride_box = new_recursive_definition list_RECURSION
 `(stride_box [] = [[]]) /\
  (stride_box (CONS axis axes) = stride_prefix (SND axis) (FST axis) (stride_box axes))`;;

let STRIDE_BOX_COUNT = prove
 (`!axes. LENGTH(stride_box axes) = ITLIST ( * ) (MAP SND axes) 1`,
  SUBGOAL_THEN `!w lo tails. LENGTH(stride_prefix w lo tails) = w * LENGTH tails` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[stride_prefix;LENGTH;LENGTH_APPEND;LENGTH_MAP;MULT_CLAUSES] THEN ARITH_TAC;ALL_TAC] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[stride_box;MAP;ITLIST;LENGTH;ARITH]);;

let stride_weights = new_recursive_definition list_RECURSION
 `(stride_weights [] e missed = if missed then [1;e] else [1+e]) /\
  (stride_weights (CONS axis axes) e missed = APPEND (stride_weights axes e (missed \/ FST axis))
      (MAP (( * ) (SND axis)) (stride_weights axes e missed)))`;;
let stride_moment = new_recursive_definition list_RECURSION
 `(stride_moment k [] = 0) /\ (stride_moment k (CONS w ws)=w EXP k+stride_moment k ws)`;;
let stride_ordinary_mass = new_recursive_definition list_RECURSION
 `(stride_ordinary_mass k ([]:(bool#num)list)=1) /\ (stride_ordinary_mass k (CONS axis axes)=
    (1+(SND axis) EXP k)*stride_ordinary_mass k axes)`;;
let stride_required_mass = new_recursive_definition list_RECURSION
 `(stride_required_mass k []=1) /\ (stride_required_mass k (CONS axis axes)=
    (if FST axis then (SND axis) EXP k else 1+(SND axis) EXP k)*stride_required_mass k axes)`;;

let STRIDE_MOMENT_JOIN = prove
 (`!k c xs ys. stride_moment k (APPEND xs (MAP (( * ) c) ys))=stride_moment k xs+c EXP k*stride_moment k ys`,
  GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `!ys. stride_moment k (MAP (( * ) c) ys) = c EXP k * stride_moment k ys` ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;stride_moment;MULT_EXP;LEFT_ADD_DISTRIB;MULT_CLAUSES];ALL_TAC] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;stride_moment;ADD_CLAUSES;ADD_ASSOC]);;

let STRIDE_CLASS_MOMENTS = prove
 (`!axes e k. stride_moment k (stride_weights axes e T)=(1+e EXP k)*stride_ordinary_mass k axes /\
    stride_moment k (stride_weights axes e F)+(1+e EXP k)*stride_required_mass k axes=
    (1+e EXP k)*stride_ordinary_mass k axes+(1+e) EXP k*stride_required_mass k axes`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[stride_weights;stride_moment;stride_ordinary_mass;stride_required_mass;EXP_ONE;MULT_CLAUSES;ADD_CLAUSES] THEN ARITH_TAC;ALL_TAC] THEN
  GEN_TAC THEN GEN_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPECL [`e:num`;`k:num`]) THEN
  ASM_CASES_TAC `FST (h:bool#num)` THEN ASM_REWRITE_TAC[stride_weights;stride_ordinary_mass;stride_required_mass;STRIDE_MOMENT_JOIN] THEN
  CONJ_TAC THEN TRY(CONV_TAC NUM_RING) THEN
  FIRST [TRANS_TAC EQ_TRANS `(1+e EXP k)*stride_ordinary_mass k t + (SND (h:bool#num)) EXP k *
          (stride_moment k (stride_weights t e F)+(1+e EXP k)*stride_required_mass k t)` THEN
         CONJ_TAC THENL [CONV_TAC NUM_RING;ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING];
         TRANS_TAC EQ_TRANS `(1+(SND (h:bool#num)) EXP k)*(stride_moment k (stride_weights t e F)+(1+e EXP k)*stride_required_mass k t)` THEN
         CONJ_TAC THENL [CONV_TAC NUM_RING;ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING]]);;

let STRIDE_PAIR_COLLISIONS = prove
 (`!axes e. stride_moment 2 (stride_weights axes e F)=(1+e EXP 2)*stride_ordinary_mass 2 axes+2*e*stride_required_mass 2 axes`,
  REPEAT GEN_TAC THEN MP_TAC(CONJUNCT2(SPECL [`axes:(bool#num)list`;`e:num`;`2`] STRIDE_CLASS_MOMENTS)) THEN
  REWRITE_TAC[NUM_RING `(1+e) EXP 2*r = (1+e EXP 2)*r + 2*e*r`] THEN ARITH_TAC);;

let stride_layouts = new_recursive_definition list_RECURSION
 `(stride_layouts [] e missed = if missed then [[(0,1)];[(1,e)]] else [[(0,1+e)]]) /\
  (stride_layouts (CONS axis axes) e missed = APPEND
    (MAP (CONS (0,1)) (stride_layouts axes e (missed \/ FST axis)))
    (MAP (CONS (1,SND axis)) (stride_layouts axes e missed)))`;;

let STRIDE_WEIGHTS_BOX_SIZES = prove
 (`!axes e missed. MAP (\box. LENGTH(stride_box box)) (stride_layouts axes e missed)=stride_weights axes e missed`,
  SUBGOAL_THEN `!boxes lo w. MAP (\box. LENGTH(stride_box box)) (MAP (CONS (lo,w)) boxes) =
      MAP (( * ) w) (MAP (\box. LENGTH(stride_box box)) boxes)` ASSUME_TAC THENL
   [REWRITE_TAC[STRIDE_BOX_COUNT] THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;ITLIST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `!ws. MAP (( * ) 1) ws = ws` ASSUME_TAC THENL [LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;MULT_CLAUSES];ALL_TAC] THEN
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN GEN_TAC THEN ASM_CASES_TAC `missed:bool` THEN ASM_REWRITE_TAC[stride_layouts;stride_weights;MAP;STRIDE_BOX_COUNT;ITLIST;SND;MULT_CLAUSES];
    ASM_REWRITE_TAC[stride_layouts;stride_weights;MAP_APPEND]]);;

let STRIDE_DISTINCT_PAIRS = prove
 (`!ws. ITLIST (+) (MAP (\w. w*(w-1)) ws) 0 + stride_moment 1 ws = stride_moment 2 ws`,
  SUBGOAL_THEN `!w. w*(w-1)+w=w EXP 2` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ARITH; ARITH_RULE `SUC n-1=n`;EXP_2;MULT_CLAUSES] THEN ARITH_TAC;ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;ITLIST;stride_moment;EXP_1;ADD_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:num` o check (is_forall o concl)) THEN ASM_ARITH_TAC);;

let inverse_marker = new_recursive_definition list_RECURSION
 `(inverse_marker N d [] = 1) /\ (inverse_marker N d (CONS p ps) =
    if coprime(d,fib (N DIV p)) then inverse_marker N d ps else p*inverse_marker N d ps)`;;
let inverse_position = new_definition `inverse_position N d ps = strip_common N N (inverse_marker N d ps)`;;
let inverse_stride = new_definition `inverse_stride N d ps = N DIV inverse_position N d ps`;;

let INVERSE_MARKER_PRIME = prove
 (`!N d q ps. prime q /\ (!p. MEM p ps ==> prime p) ==>
   (q divides inverse_marker N d ps <=> MEM q ps /\ ~(coprime(d,fib(N DIV q))))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[inverse_marker;MEM;DIVIDES_ONE] THEN MESON_TAC[PRIME_1];ALL_TAC] THEN
  REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime h` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `q divides inverse_marker N d t <=> MEM q t /\ ~(coprime(d,fib(N DIV q)))` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `q:num=h` THEN ASM_CASES_TAC `coprime(d,fib(N DIV h))` THEN ASM_REWRITE_TAC[inverse_marker] THEN
  ASM_MESON_TAC[DIVIDES_PRIME_PRIME;PRIME_DIVPROD;DIVIDES_LMUL;DIVIDES_RMUL;DIVIDES_REFL]);;

let SAMPLED_SIEVE_INVERSE_POSITION = prove
 (`!a n d xs ps. 0<a /\ 0<n /\ prime_cuts n xs /\ (!q. MEM q ps <=> prime q /\ q divides a*n) ==>
   (d divides sampled_sieve a n xs <=> d divides fib(a*n) /\ n divides inverse_position (a*n) d ps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. prime q /\ q divides n ==> (q divides inverse_marker (a*n) d ps <=> ~(coprime(d,fib((a*n) DIV q))))` (LABEL_TAC "marker") THENL
   [GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`a*n:num`;`d:num`;`q:num`;`ps:num list`] INVERSE_MARKER_PRIME) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[DIVIDES_LMUL]];ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`;`n:num`;`xs:num list`;`d:num`] SAMPLED_SIEVE_COFACTORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[inverse_position;STRIP_COMMON_SPEC;LT_MULT;LE_REFL;DIVIDES_LMUL;DIVIDES_REFL] THEN
  REWRITE_TAC[SPECL [`n:num`;`inverse_marker (a*n) d ps`] COPRIME_PRIME_EQ] THEN ASM_MESON_TAC[]);;

let INVERSE_STRIDE_FACTORIZATION = prove
 (`!N d ps. 0<N ==> 0<inverse_position N d ps /\ 0<inverse_stride N d ps /\ inverse_stride N d ps * inverse_position N d ps=N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `inverse_position N d ps divides N` ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`;`N:num`;`inverse_marker N d ps`;`inverse_position N d ps`] STRIP_COMMON_SPEC) THEN
    ASM_REWRITE_TAC[LE_REFL;GSYM inverse_position;DIVIDES_REFL] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `inverse_stride N d ps * inverse_position N d ps=N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[inverse_stride;GSYM DIVIDES_DIV_MULT];ALL_TAC] THEN ASM_MESON_TAC[LT_MULT]);;

let COMPLEMENTARY_STRIDE_DVD = prove
 (`!a n b m. 0<b /\ 0<n /\ a*n=b*m ==> (n divides m <=> b divides a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[divides] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THENL
   [SUBGOAL_THEN `a*n=(b*k)*n` MP_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;ASM_SIMP_TAC[EQ_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `b*m=b*(n*k)` MP_TAC THENL [ASM_MESON_TAC[NUM_RING `(b*k)*n=b*(n*k)`];ASM_SIMP_TAC[EQ_MULT_LCANCEL] THEN ASM_ARITH_TAC]]);;

let SAMPLED_SIEVE_INVERSE_STRIDE = prove
 (`!a n d xs ps. 0<a /\ 0<n /\ prime_cuts n xs /\ (!q. MEM q ps <=> prime q /\ q divides a*n) ==>
   (d divides sampled_sieve a n xs <=> d divides fib(a*n) /\ inverse_stride (a*n) d ps divides a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`a:num`;`n:num`;`d:num`;`xs:num list`;`ps:num list`] SAMPLED_SIEVE_INVERSE_POSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC(SPECL [`a*n:num`;`d:num`;`ps:num list`] INVERSE_STRIDE_FACTORIZATION) THEN
  MP_TAC(SPECL [`a:num`;`n:num`;`inverse_stride (a*n) d ps`;`inverse_position (a*n) d ps`] COMPLEMENTARY_STRIDE_DVD) THEN
  ASM_REWRITE_TAC[LT_MULT] THEN MESON_TAC[]);;

let SAMPLED_SIEVE_STRIDE_MONOTONE = prove
 (`!a n b m xs ys. 0<a /\ 0<n /\ 0<b /\ 0<m /\ prime_cuts n xs /\ prime_cuts m ys /\ a*n=b*m /\ b divides a ==>
    sampled_sieve b m ys divides sampled_sieve a n xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n divides m` ASSUME_TAC THENL [ASM_MESON_TAC[COMPLEMENTARY_STRIDE_DVD];ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`;`n:num`;`xs:num list`;`sampled_sieve b m ys`] SAMPLED_SIEVE_COFACTORS) THEN
  MP_TAC(SPECL [`b:num`;`m:num`;`ys:num list`;`sampled_sieve b m ys`] SAMPLED_SIEVE_COFACTORS) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_MESON_TAC[DIVIDES_TRANS]);;

let SAMPLED_SIEVE_INVERSE_IMAGE = prove
 (`!N d ps ys. 0<N /\ (!q. MEM q ps <=> prime q /\ q divides N) /\ prime_cuts (inverse_position N d ps) ys ==>
   ((?a n xs. 0<a /\ 0<n /\ a*n=N /\ prime_cuts n xs /\ sampled_sieve a n xs=d) <=>
    sampled_sieve (inverse_stride N d ps) (inverse_position N d ps) ys=d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`;`d:num`;`ps:num list`] INVERSE_STRIDE_FACTORIZATION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `xs:num list` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL [`a:num`;`n:num`;`d:num`;`xs:num list`;`ps:num list`] SAMPLED_SIEVE_INVERSE_STRIDE) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`a:num`;`n:num`;`inverse_stride N d ps`;`inverse_position N d ps`;`xs:num list`;`ys:num list`] SAMPLED_SIEVE_STRIDE_MONOTONE) THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`inverse_stride N d ps`;`inverse_position N d ps`;`d:num`;`ys:num list`;`ps:num list`] SAMPLED_SIEVE_INVERSE_STRIDE) THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`inverse_stride N d ps`;`inverse_position N d ps`;`ys:num list`] THEN ASM_REWRITE_TAC[]]);;

let inverse_batch = new_recursive_definition list_RECURSION
 `(inverse_batch N ps [] = 1) /\
  (!d ds. inverse_batch N ps (CONS d ds) = lcm(inverse_stride N d ps,inverse_batch N ps ds))`;;

let mixed_stride_test = new_definition
 `mixed_stride_test N ps req ban s <=>
    (!d. MEM d req ==> d divides fib N) /\ inverse_batch N ps req divides s /\
    (!d. MEM d ban ==> d divides fib N ==> ~(inverse_stride N d ps divides s))`;;

let INVERSE_BATCH_DVD = prove
 (`!N s ps ds. inverse_batch N ps ds divides s <=> !d. MEM d ds ==> inverse_stride N d ps divides s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[inverse_batch;MEM;DIVIDES_1;LCM_DIVIDES] THEN MESON_TAC[]);;

let INVERSE_BATCH_TARGET = prove
 (`!N ps ds. 0<N ==> inverse_batch N ps ds divides N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INVERSE_BATCH_DVD] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`;`d:num`;`ps:num list`] INVERSE_STRIDE_FACTORIZATION) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[NUMBER_RULE `b*m=N ==> b divides N`]);;

let SAMPLED_SIEVE_MIXED_TEST = prove
 (`!a n xs ps req ban. 0<a /\ 0<n /\ prime_cuts n xs /\ (!q. MEM q ps <=> prime q /\ q divides a*n) ==>
   (((!d. MEM d req ==> d divides sampled_sieve a n xs) /\ (!d. MEM d ban ==> ~(d divides sampled_sieve a n xs))) <=>
    mixed_stride_test (a*n) ps req ban a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[mixed_stride_test;INVERSE_BATCH_DVD] THEN
  ASM_SIMP_TAC[SAMPLED_SIEVE_INVERSE_STRIDE] THEN
  MP_TAC(GEN `d:num` (SPECL [`a:num`;`n:num`;`d:num`;`xs:num list`;`ps:num list`] SAMPLED_SIEVE_INVERSE_STRIDE)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let INVERSE_BATCH_FEASIBLE = prove
 (`!N ps req ban. 0<N ==>
   ((?s. 0<s /\ s divides N /\ mixed_stride_test N ps req ban s) <=>
    mixed_stride_test N ps req ban (inverse_batch N ps req))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `inverse_batch N ps req divides N` ASSUME_TAC THENL
   [ASM_MESON_TAC[INVERSE_BATCH_TARGET];ALL_TAC] THEN
  SUBGOAL_THEN `0<inverse_batch N ps req` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO;ARITH_RULE `!n:num. 0<n <=> ~(n=0)`];ALL_TAC] THEN
  REWRITE_TAC[mixed_stride_test] THEN EQ_TAC THENL
   [MESON_TAC[DIVIDES_REFL;DIVIDES_TRANS];
    DISCH_TAC THEN EXISTS_TAC `inverse_batch N ps req` THEN ASM_REWRITE_TAC[]]);;

let stride_exclusions = new_definition
 `stride_exclusions N ps ban = MAP (\d. inverse_stride N d ps) (FILTER (\d. d divides fib N) ban)`;;

let stride_allowed = new_definition
 `stride_allowed b gs s <=> b divides s /\ (!g. MEM g gs ==> ~(g divides s))`;;

let MIXED_STRIDE_EXCLUSIONS = prove
 (`!N ps req ban s. mixed_stride_test N ps req ban s <=>
    (!d. MEM d req ==> d divides fib N) /\ stride_allowed (inverse_batch N ps req) (stride_exclusions N ps ban) s`,
  REWRITE_TAC[mixed_stride_test;stride_allowed;stride_exclusions;MEM_MAP;MEM_FILTER] THEN MESON_TAC[]);;

let stride_tally = new_definition
 `stride_tally b gs xs = LENGTH (FILTER (stride_allowed b gs) xs)`;;

let stride_count = new_recursive_definition list_RECURSION
 `(stride_count mass b [] = mass b) /\
  (!g gs b. stride_count mass b (CONS g gs) = stride_count mass b gs - stride_count mass (lcm(b,g)) gs)`;;

let STRIDE_TALLY_SPLIT = prove
 (`!b g gs xs. stride_tally b gs xs = stride_tally b (CONS g gs) xs + stride_tally (lcm(b,g)) gs xs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[stride_tally] THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[FILTER;LENGTH;ADD_CLAUSES] THEN
  ASM_CASES_TAC `b divides h` THEN ASM_CASES_TAC `g divides h` THEN
  ASM_CASES_TAC `!v. MEM v gs ==> ~(v divides h)` THEN
  ASM_SIMP_TAC[stride_allowed;MEM;LCM_DIVIDES;MESON[] `(!v. v=g \/ P v ==> Q v) <=> Q g /\ (!v. P v ==> Q v)`;
    LENGTH;ADD_CLAUSES] THEN ASM_ARITH_TAC);;

let STRIDE_EXCLUSION_COUNT = prove
 (`!mass xs. (!b. mass b = stride_tally b [] xs) ==> !gs b. stride_count mass b gs = stride_tally b gs xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[stride_count] THEN
  GEN_TAC THEN MP_TAC(SPECL [`b:num`;`h:num`;`t:num list`;`xs:num list`] STRIDE_TALLY_SPLIT) THEN ARITH_TAC);;

let STRIDE_DIVISOR_QUOTIENT = prove
 (`!b m s. 0<b ==> ((b divides s /\ s divides b*m) <=> (?!k. k divides m /\ s=b*k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN EQ_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC `b divides s` THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `k:num` THEN REWRITE_TAC[] THEN UNDISCH_TAC `b*k divides b*m` THEN ASM_SIMP_TAC[DIVIDES_LMUL2_EQ];
      ASM_SIMP_TAC[EQ_MULT_LCANCEL] THEN MESON_TAC[]];
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) (K ALL_TAC)) THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ;NUMBER_RULE `b divides b*k`]]);;
