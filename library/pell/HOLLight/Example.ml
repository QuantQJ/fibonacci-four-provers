(* Integer coefficient pairs for t + sqrt(t^2+1). *)
let pnorm = new_definition
  `pnorm (t:int) (x,y) = x pow 2 - (t pow 2 + &1)*y pow 2`;;
let pforward = new_definition
  `pforward (t:int) (x,y) = (t*x+(t pow 2 + &1)*y, x+t*y)`;;
let pback = new_definition
  `pback (t:int) (x,y) = (y-t*(x-t*y), x-t*y)`;;
let ppow = new_recursive_definition num_RECURSION
  `(!t:int. ppow t 0 = (&1:int,&0:int)) /\
   (!t n. ppow t (SUC n) = pforward t (ppow t n))`;;

let PELL_INVERSES = prove
  (`!t z. pforward t (pback t z)=z /\ pback t (pforward t z)=z`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; pback; pforward; PAIR_EQ] THEN
   REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;
let PELL_NORM_STEP = prove
  (`!t z. pnorm t (pforward t z) = --(pnorm t z) /\ pnorm t (pback t z) = --(pnorm t z)`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; pback; pforward; pnorm] THEN
   REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;
let PELL_NORM_POWER = prove
  (`!t n. pnorm t (ppow t n)=(-- &1) pow n`,
   GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ppow; pnorm; PELL_NORM_STEP; INT_POW] THEN
   CONV_TAC INT_RING);;

prioritize_int();;

let PELL_DESCENT = prove
  (`!t x y. &1<=t /\ &0<=x /\ &0<y /\ abs (pnorm t (x,y))= &1
    ==> &0<=x-t*y /\ &2*t*(x-t*y)<=y /\ x-t*y<y /\ &0<=y-t*(x-t*y)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[pnorm] THEN STRIP_TAC THEN
   ABBREV_TAC `v:int=x-t*y` THEN
   SUBGOAL_THEN `&0<t*y` ASSUME_TAC THENL [MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `&0<=v` ASSUME_TAC THENL
    [ASM_CASES_TAC `&0<=v` THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `&0<(t*y-x)*(t*y+x)` ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `&0<=(y- &1)*(y+ &1)` ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]; ALL_TAC] THEN
   SUBGOAL_THEN `v pow 2+y*(&2*t*v-y)=x pow 2-(t pow 2+ &1)*y pow 2` ASSUME_TAC THENL
    [EXPAND_TAC "v" THEN CONV_TAC INT_RING; ALL_TAC] THEN
   SUBGOAL_THEN `&2*t*v<=y` ASSUME_TAC THENL
    [ASM_CASES_TAC `&2*t*v<=y` THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `~(v= &0)` ASSUME_TAC THENL
      [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RZERO]) THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `&0<v*v /\ &0<y*(&2*t*v-y)` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]; ALL_TAC] THEN
   SUBGOAL_THEN `&0<=(t- &1)*v` ASSUME_TAC THENL
    [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

let psteps = new_recursive_definition num_RECURSION
  `(!t z. psteps 0 t z=0) /\
   (!n t z. psteps (SUC n) t z=if SND z= &0 then 0 else SUC (psteps n t (pback t z)))`;;

let pell_zero = prove
  (`!t x. &0<=x /\ abs (pnorm t (x,&0))= &1 ==> x= &1`,
   REPEAT GEN_TAC THEN REWRITE_TAC[pnorm; INT_POW_2; INT_MUL_RZERO; INT_SUB_RZERO] THEN
   STRIP_TAC THEN ASM_CASES_TAC `x = &0` THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_LZERO; INT_ABS_NUM]) THEN ASM_INT_ARITH_TAC;
     ALL_TAC] THEN
   ASM_CASES_TAC `x= &1` THEN ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `&0<(x- &1)*(x+ &1)` ASSUME_TAC THENL
    [MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

let PELL_RECONSTRUCT = prove
  (`!fuel t x y. &1<=t /\ &0<=x /\ &0<=y /\ y<= &fuel /\ abs(pnorm t (x,y))= &1
     ==> ppow t (psteps fuel t (x,y))=(x,y)`,
   INDUCT_TAC THENL
    [REPEAT STRIP_TAC THEN SUBGOAL_THEN `y= &0` SUBST_ALL_TAC THENL
      [ASM_INT_ARITH_TAC; ASM_MESON_TAC[pell_zero; psteps; ppow]];
     POP_ASSUM MP_TAC THEN DISCH_THEN(fun ih ->
       REPEAT STRIP_TAC THEN ASM_CASES_TAC `y= &0` THENL
        [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[psteps; SND; ppow; PAIR_EQ] THEN
         ASM_MESON_TAC[pell_zero];
         MP_TAC (SPECL [`t:int`;`x:int`;`y:int`] PELL_DESCENT) THEN
         ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
         MP_TAC (SPECL [`t:int`;`y-t*(x-t*y)`;`x-t*y`] ih) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THENL
            [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
             RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN ASM_INT_ARITH_TAC;
             MP_TAC (SPECL [`t:int`;`(x:int,y:int)`] PELL_NORM_STEP) THEN
             ASM_MESON_TAC[pback; INT_ABS_NEG]];
           REWRITE_TAC[GSYM (SPECL [`x:int`;`t:int`;`y:int`] pback)] THEN
           DISCH_TAC THEN ASM_REWRITE_TAC[psteps; SND; ppow; PELL_INVERSES]]])]);;

let pindex = new_definition
  `pindex t x y = psteps (num_of_int(abs y)) t (abs x,abs y)`;;

let pell_abs_norm = prove
  (`!t x y. pnorm t (abs x,abs y)=pnorm t (x,y)`,
   REWRITE_TAC[pnorm; GSYM INT_ABS_POW; INT_POW2_ABS] THEN
   SIMP_TAC[INT_POW_2; INT_LE_SQUARE; INT_ABS_REFL]);;

let PELL_INDEX_SPEC = prove
  (`!t x y. &1<=t ==>
    (ppow t (pindex t x y)=(abs x,abs y) <=> abs(pnorm t (x,y))= &1)`,
   REPEAT STRIP_TAC THEN EQ_TAC THENL
    [DISCH_TAC THEN MP_TAC (SPECL [`t:int`;`pindex t x y`] PELL_NORM_POWER) THEN
     ASM_REWRITE_TAC[pell_abs_norm] THEN DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC[INT_ABS_POW; INT_ABS_NEG; INT_ABS_NUM; INT_POW_ONE];
     DISCH_TAC THEN REWRITE_TAC[pindex] THEN MATCH_MP_TAC PELL_RECONSTRUCT THEN
     ASM_SIMP_TAC[INT_ABS_POS; INT_OF_NUM_OF_INT; INT_LE_REFL; pell_abs_norm]]);;

let pell_forward_components = prove
  (`!t z. FST(pforward t z)=t*FST z+(t pow 2+ &1)*SND z /\
          SND(pforward t z)=FST z+t*SND z`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; pforward; FST; SND]);;

let PELL_HEIGHT = prove
  (`!t n. &1<=t ==> &1<=FST(ppow t n) /\ &n<=SND(ppow t n)`,
   GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ppow; FST; SND; pell_forward_components] THENL
    [INT_ARITH_TAC; DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `&1<=t`)) THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `&0<=(t- &1)*FST(ppow t n) /\ &0<=(t- &1)*SND(ppow t n) /\
         &0<=(t pow 2+ &1)*SND(ppow t n)` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
       MP_TAC (SPEC `t:int` INT_LE_SQUARE) THEN MP_TAC (SPEC `n:num` INT_POS) THEN ASM_INT_ARITH_TAC;
       REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_INT_ARITH_TAC]]);;

let PELL_STEPS_POWER = prove
  (`!t n fuel. &1<=t /\ n<=fuel ==> psteps fuel t (ppow t n)=n`,
   GEN_TAC THEN INDUCT_TAC THENL
    [INDUCT_TAC THEN REWRITE_TAC[psteps; ppow; SND];
     POP_ASSUM MP_TAC THEN DISCH_THEN(fun ih ->
       INDUCT_TAC THENL [REWRITE_TAC[ARITH_RULE `~(SUC n<=0)`]; ALL_TAC] THEN
       STRIP_TAC THEN SUBGOAL_THEN `~(SND(ppow t (SUC n))= &0)` ASSUME_TAC THENL
        [MP_TAC (SPECL [`t:int`;`SUC n`] PELL_HEIGHT) THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
         MP_TAC (SPEC `n:num` INT_POS) THEN INT_ARITH_TAC;
         ONCE_REWRITE_TAC[psteps] THEN ASM_REWRITE_TAC[] THEN
         SUBGOAL_THEN `pback t (ppow t (SUC n))=ppow t n` SUBST1_TAC THENL
          [REWRITE_TAC[ppow; PELL_INVERSES]; AP_TERM_TAC THEN MATCH_MP_TAC ih THEN ASM_ARITH_TAC]])]);;

let PELL_INDEX_EXACT = prove
  (`!t n x y. &1<=t /\ ppow t n=(abs x,abs y) ==> pindex t x y=n`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[pindex] THEN
   GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM (ASSUME `ppow t n=(abs x,abs y)`)] THEN
   MATCH_MP_TAC PELL_STEPS_POWER THEN ASM_REWRITE_TAC[] THEN
   ONCE_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
   ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
   MP_TAC (SPECL [`t:int`;`n:num`] PELL_HEIGHT) THEN ASM_REWRITE_TAC[SND] THEN INT_ARITH_TAC);;

let PELL_CLASSIFICATION = prove
  (`!t x y. &1<=t ==> (abs(pnorm t (x,y))= &1 <=> ?!n. ppow t n=(abs x,abs y))`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
   MP_TAC (SPECL [`t:int`;`x:int`;`y:int`] PELL_INDEX_SPEC) THEN
   MP_TAC (SPECL [`t:int`] PELL_INDEX_EXACT) THEN
   ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let PELL_NORM_PARITY = prove
  (`!t n x y. ppow t n=(abs x,abs y) ==>
    pnorm t (x,y)=(if EVEN n then &1 else -- &1)`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   MP_TAC (SPECL [`t:int`;`n:num`] PELL_NORM_POWER) THEN
   ASM_REWRITE_TAC[pell_abs_norm; INT_POW_NEG; INT_POW_ONE]);;

let PELL_COORD_RECURRENCE = prove
  (`!t n. ppow t (SUC(SUC n)) =
    (&2*t*FST(ppow t (SUC n))+FST(ppow t n),
     &2*t*SND(ppow t (SUC n))+SND(ppow t n))`,
   REPEAT GEN_TAC THEN REWRITE_TAC[ppow] THEN
   SPEC_TAC (`ppow t n`,`z:int#int`) THEN
   REWRITE_TAC[FORALL_PAIR_THM; pforward; FST; SND; PAIR_EQ] THEN
   REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let PELL_GEOMETRIC_HEIGHT = prove
  (`!t n. &1<=t ==> (&2*t) pow n<=SND(ppow t (SUC n))`,
   GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[ppow; pforward; SND; INT_POW] THEN INT_ARITH_TAC;
     DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `&1<=t`)) THEN DISCH_TAC THEN
     ONCE_REWRITE_TAC[PELL_COORD_RECURRENCE] THEN REWRITE_TAC[SND; INT_POW] THEN
     SUBGOAL_THEN `(&2*t)*(&2*t) pow n<= (&2*t)*SND(ppow t (SUC n))` ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC;
       MP_TAC (SPECL [`t:int`;`n:num`] PELL_HEIGHT) THEN MP_TAC(SPEC `n:num` INT_POS) THEN
       ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]]);;

let PELL_INDEX_TEN = prove
  (`ppow (&3) 3=(&117,&37) /\ pindex (&3) (-- &117) (&37)=3`,
   SUBGOAL_THEN `ppow (&3) 3=(&117,&37)` ASSUME_TAC THENL
    [REWRITE_TAC[ARITH_RULE `3=SUC(SUC(SUC 0))`; ppow; pforward; PAIR_EQ] THEN
     CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV;
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PELL_INDEX_EXACT THEN
     ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM] THEN INT_ARITH_TAC]);;

(* The generator t + sqrt(t^2-1) has norm +1. *)
let bnorm = new_definition
  `bnorm (t:int) (x,y) = x pow 2-(t pow 2- &1)*y pow 2`;;
let bforward = new_definition
  `bforward (t:int) (x,y) = (t*x+(t pow 2- &1)*y,x+t*y)`;;
let bback = new_definition
  `bback (t:int) (x,y) = (y-t*(t*y-x),t*y-x)`;;
let bpow = new_recursive_definition num_RECURSION
  `(!t:int. bpow t 0=(&1:int,&0:int)) /\ (!t n. bpow t (SUC n)=bforward t (bpow t n))`;;

let BELOW_INVERSES = prove
  (`!t z. bforward t (bback t z)=z /\ bback t (bforward t z)=z`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; bforward; bback; PAIR_EQ] THEN
   REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;
let BELOW_NORM_STEP = prove
  (`!t z. bnorm t (bforward t z)=bnorm t z /\ bnorm t (bback t z)=bnorm t z`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; bforward; bback; bnorm] THEN
   REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;
let BELOW_NORM_POWER = prove
  (`!t n. bnorm t (bpow t n)= &1`,
   GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[bpow; bnorm; BELOW_NORM_STEP] THEN CONV_TAC INT_RING);;

let BELOW_DESCENT = prove
  (`!t x y. &2<=t /\ &0<=x /\ &0<y /\ abs(bnorm t (x,y))= &1 ==>
    &0<=t*y-x /\ t*y-x<y /\ (&2*t- &1)*(t*y-x)<=y /\ &0<=y-t*(t*y-x)`,
   REPEAT GEN_TAC THEN REWRITE_TAC[bnorm] THEN STRIP_TAC THEN
   ABBREV_TAC `v:int=t*y-x` THEN
   SUBGOAL_THEN `&0<t*y /\ &0<y*y` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `&0<=v` ASSUME_TAC THENL
    [ASM_CASES_TAC `&0<=v` THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `&0<(x-t*y)*(x+t*y)` ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LT_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]; ALL_TAC] THEN
   SUBGOAL_THEN `v<y` ASSUME_TAC THENL
    [ASM_CASES_TAC `v<y` THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `&0<=((t- &1)*y-x)*((t- &1)*y+x) /\ &0<=(t- &2)*(y*y)` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]; ALL_TAC] THEN
   SUBGOAL_THEN `v pow 2-y*(&2*t*v-y)=x pow 2-(t pow 2- &1)*y pow 2` ASSUME_TAC THENL
    [EXPAND_TAC "v" THEN CONV_TAC INT_RING; ALL_TAC] THEN
   SUBGOAL_THEN `(&2*t- &1)*v<=y` ASSUME_TAC THENL
    [ASM_CASES_TAC `(&2*t- &1)*v<=y` THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `~(v= &0)` ASSUME_TAC THENL
      [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RZERO]) THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `&0<=y*(&2*t*v-y-v- &1) /\ &0<=v*(y-v- &1)` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]; ALL_TAC] THEN
   SUBGOAL_THEN `&0<=(t- &1)*v` ASSUME_TAC THENL
    [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

let below_zero = prove
  (`!t x. &0<=x /\ abs(bnorm t (x,&0))= &1 ==> x= &1`,
   REWRITE_TAC[bnorm; INT_POW_2; INT_MUL_RZERO; INT_SUB_RZERO] THEN
   MESON_TAC[REWRITE_RULE[pnorm; INT_POW_2; INT_MUL_RZERO; INT_SUB_RZERO] pell_zero]);;

let BELOW_EXHAUSTION = prove
  (`!m t x y. &2<=t /\ &0<=x /\ &0<=y /\ y<= &m /\ abs(bnorm t (x,y))= &1 ==>
    ?n. bpow t n=(x,y)`,
   INDUCT_TAC THENL
    [REPEAT STRIP_TAC THEN SUBGOAL_THEN `y= &0` SUBST_ALL_TAC THENL
      [ASM_INT_ARITH_TAC; ASM_MESON_TAC[below_zero; bpow]];
     POP_ASSUM MP_TAC THEN DISCH_THEN(fun ih ->
       REPEAT STRIP_TAC THEN ASM_CASES_TAC `y= &0` THENL
        [ASM_MESON_TAC[below_zero; bpow];
         MP_TAC (SPECL [`t:int`;`x:int`;`y:int`] BELOW_DESCENT) THEN
         ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
         MP_TAC (SPECL [`t:int`;`y-t*(t*y-x)`;`t*y-x`] ih) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THENL
            [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
             RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN ASM_INT_ARITH_TAC;
             ASM_MESON_TAC[bback; BELOW_NORM_STEP]];
           REWRITE_TAC[GSYM (SPECL [`x:int`;`t:int`;`y:int`] bback)] THEN
           DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `SUC n` THEN
           ASM_REWRITE_TAC[bpow; BELOW_INVERSES]]])]);;

let below_abs_norm = prove
  (`!t x y. bnorm t (abs x,abs y)=bnorm t (x,y)`,
   REWRITE_TAC[bnorm; INT_POW2_ABS]);;

let BELOW_NEGATIVE_IMPOSSIBLE = prove
  (`!t x y. &2<=t ==> ~(bnorm t (x,y)= -- &1)`,
   REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
   MP_TAC(SPECL [`num_of_int(abs y)`;`t:int`;`abs x`;`abs y`] BELOW_EXHAUSTION) THEN
   ASM_SIMP_TAC[INT_ABS_POS; INT_OF_NUM_OF_INT; INT_LE_REFL; below_abs_norm;
                INT_ABS_NEG; INT_ABS_NUM] THEN
   DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
   MP_TAC(SPECL [`t:int`;`n:num`] BELOW_NORM_POWER) THEN ASM_REWRITE_TAC[below_abs_norm] THEN INT_ARITH_TAC);;

let below_components = prove
  (`!t z. FST(bforward t z)=t*FST z+(t pow 2- &1)*SND z /\ SND(bforward t z)=FST z+t*SND z`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; bforward; FST; SND]);;
let BELOW_HEIGHT = prove
  (`!t n. &2<=t ==> &1<=FST(bpow t n) /\ &n<=SND(bpow t n)`,
   GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[bpow; FST; SND; below_components] THENL
    [INT_ARITH_TAC; DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `&2<=t`)) THEN
     STRIP_TAC THEN
     SUBGOAL_THEN `&0<=(t- &1)*FST(bpow t n) /\ &0<=(t- &1)*SND(bpow t n) /\
         &0<=(t pow 2- &1)*SND(bpow t n)` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
       MP_TAC (SPEC `t- &1:int` INT_LE_SQUARE) THEN MP_TAC(SPEC `n:num` INT_POS) THEN ASM_INT_ARITH_TAC;
       REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_INT_ARITH_TAC]]);;

let below_nonzero = prove
  (`!t n. &2<=t ==> ~(bpow t (SUC n)=bpow t 0)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
   MP_TAC (SPECL [`t:int`;`SUC n`] BELOW_HEIGHT) THEN
   ASM_REWRITE_TAC[bpow; SND; GSYM INT_OF_NUM_SUC] THEN
   MP_TAC(SPEC `n:num` INT_POS) THEN ASM_INT_ARITH_TAC);;
let below_cancel = prove
  (`!t m n. bpow t (SUC m)=bpow t (SUC n) ==> bpow t m=bpow t n`,
   REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `bback t`) THEN REWRITE_TAC[bpow; BELOW_INVERSES]);;
let BELOW_POWER_INJECTIVE = prove
  (`!t. &2<=t ==> !m n. bpow t m=bpow t n ==> m=n`,
   GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
   ASM_MESON_TAC[below_nonzero; below_cancel]);;

let BELOW_CLASSIFICATION = prove
  (`!t x y. &2<=t ==> (bnorm t (x,y)= &1 <=> ?!n. bpow t n=(abs x,abs y))`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
    [DISCH_TAC THEN MP_TAC(SPECL [`num_of_int(abs y)`;`t:int`;`abs x`;`abs y`] BELOW_EXHAUSTION) THEN
     ASM_SIMP_TAC[INT_ABS_POS; INT_OF_NUM_OF_INT; INT_LE_REFL; below_abs_norm; INT_ABS_NUM] THEN
     REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[BELOW_POWER_INJECTIVE];
     REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
     DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) (K ALL_TAC)) THEN
     MP_TAC(SPECL [`t:int`;`n:num`] BELOW_NORM_POWER) THEN ASM_REWRITE_TAC[below_abs_norm]]);;

(* Two steps above the square equal one step below the larger square
   after multiplying the second coordinate by 2t. *)
let bscl = new_definition `bscl (s:int) (x:int,y)=(x,s*y)`;;
let BELOW_LIFT_STEP = prove
  (`!t z. pforward t (pforward t (bscl (&2*t) z)) =
         bscl (&2*t) (bforward (&2*t pow 2+ &1) z)`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; pforward; bforward; bscl; PAIR_EQ] THEN
   REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;
let BELOW_LIFT = prove
  (`!t k. ppow t (2*k)=bscl (&2*t) (bpow (&2*t pow 2+ &1) k)`,
   GEN_TAC THEN INDUCT_TAC THENL
    [REWRITE_TAC[MULT_CLAUSES; ppow; bpow; bscl; INT_MUL_RZERO];
     ASM_REWRITE_TAC[ARITH_RULE `2*SUC k=SUC(SUC(2*k))`; ppow; bpow; BELOW_LIFT_STEP]]);;

let BELOW_COORD_RECURRENCE = prove
  (`!t n. bpow t (SUC(SUC n)) =
    (&2*t*FST(bpow t (SUC n))-FST(bpow t n),
     &2*t*SND(bpow t (SUC n))-SND(bpow t n))`,
   REPEAT GEN_TAC THEN REWRITE_TAC[bpow] THEN
   SPEC_TAC (`bpow t n`,`z:int#int`) THEN
   REWRITE_TAC[FORALL_PAIR_THM; bforward; FST; SND; PAIR_EQ] THEN
   REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;
let BELOW_FIFTEEN = prove
  (`bpow (&4) 3=(&244,&63) /\ bnorm (&4) (&244,&63)= &1`,
   REWRITE_TAC[ARITH_RULE `3=SUC(SUC(SUC 0))`; bpow; bforward; bnorm; PAIR_EQ] THEN
   CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let below_scaled_snd = prove
  (`!s (z:int#int). SND(bscl s z)=s*SND z`,
   GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; bscl; SND]);;
let BELOW_HEIGHT_MULTIPLE = prove
  (`!t x y. &1<=t /\ pnorm t (x,y)= &1 ==> ?z:int. y=(&2*t)*z`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC(SPECL [`t:int`;`x:int`;`y:int`] PELL_CLASSIFICATION) THEN
   ASM_REWRITE_TAC[INT_ABS_NUM; EXISTS_UNIQUE_THM] THEN
   DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) (K ALL_TAC)) THEN
   SUBGOAL_THEN `EVEN n` MP_TAC THENL
    [MP_TAC(SPECL [`t:int`;`n:num`;`x:int`;`y:int`] PELL_NORM_PARITY) THEN
     ASM_CASES_TAC `EVEN n` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
     REWRITE_TAC[EVEN_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`)] THEN
   MP_TAC(AP_TERM `SND:int#int->int` (ASSUME `ppow t n=(abs x,abs y)`)) THEN
   PURE_REWRITE_TAC[ASSUME `n=2*k:num`; BELOW_LIFT; below_scaled_snd; SND] THEN
   ABBREV_TAC `w:int=SND(bpow (&2*t pow 2+ &1) k)` THEN
   ASM_CASES_TAC `&0<=y` THEN ASM_REWRITE_TAC[INT_ABS] THEN DISCH_TAC THENL
    [EXISTS_TAC `w:int` THEN ASM_INT_ARITH_TAC;
     EXISTS_TAC `--w:int` THEN ASM_INT_ARITH_TAC]);;
let below_scaled_norm = prove
  (`!t x z. pnorm t (x,(&2*t)*z)=bnorm (&2*t pow 2+ &1) (x,z)`,
   REWRITE_TAC[pnorm; bnorm] THEN REPEAT GEN_TAC THEN CONV_TAC INT_RING);;
let BELOW_CORRESPONDENCE = prove
  (`!t x y. &1<=t ==> (pnorm t (x,y)= &1 <=>
     ?!z:int. y=(&2*t)*z /\ bnorm (&2*t pow 2+ &1) (x,z)= &1)`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
   SUBGOAL_THEN `!a b:int. (&2*t)*a=(&2*t)*b ==> a=b` ASSUME_TAC THENL
    [REWRITE_TAC[INT_EQ_MUL_LCANCEL] THEN ASM_INT_ARITH_TAC;
     ASM_MESON_TAC[BELOW_HEIGHT_MULTIPLE; below_scaled_norm]]);;

prioritize_num();;

(* Evaluations of T_n and U_(n-1) share the same second-order recurrence. *)
let pcheb_rec = define
 `(pcheb_rec (t:int) (u:int) (v:int) 0=u) /\
  (pcheb_rec t u v 1=v) /\
  (pcheb_rec t u v (n+2)= &2*t*pcheb_rec t u v (n+1)-pcheb_rec t u v n)`;;
let pcheb_t = new_definition `pcheb_t (t:int) = pcheb_rec t (&1) t`;;
let pcheb_s = new_definition `pcheb_s (t:int) = pcheb_rec t (&0) (&1)`;;

let BELOW_CHEBYSHEV = prove
 (`!t n. bpow t n=(pcheb_t t n,pcheb_s t n)`,
  GEN_TAC THEN
  SUBGOAL_THEN `!n. bpow t n=(pcheb_t t n,pcheb_s t n) /\
    bpow t (SUC n)=(pcheb_t t (SUC n),pcheb_s t (SUC n))` (fun h -> MESON_TAC[h]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[bpow;bforward;pcheb_t;pcheb_s;ARITH_RULE `SUC 0=1`;pcheb_rec;PAIR_EQ] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[BELOW_COORD_RECURRENCE;FST;SND] THEN
    REWRITE_TAC[pcheb_t;pcheb_s;ARITH_RULE `SUC(SUC n)=n+2`;ADD1;pcheb_rec]]);;

let pell_qpower = new_recursive_definition num_RECURSION
 `(!d a b:int. pell_qpower d a b 0=(&1:int,&0:int)) /\
   (!d a b n. pell_qpower d a b (SUC n)=
    (FST(pell_qpower d a b n)*a+d*SND(pell_qpower d a b n)*b,
     FST(pell_qpower d a b n)*b+SND(pell_qpower d a b n)*a))`;;

let pell_qscale = prove
 (`!d a b. a pow 2-d*b pow 2= &1 ==> !n.
    pell_qpower d a b n=(FST(bpow a n),b*SND(bpow a n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_qpower;bpow;FST;SND;INT_MUL_RZERO];
    ASM_REWRITE_TAC[pell_qpower;bpow;FST;SND] THEN
    MP_TAC(ISPEC `bpow a n:int#int` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` SUBST1_TAC)) THEN
    REWRITE_TAC[bforward;FST;SND;PAIR_EQ] THEN CONJ_TAC THEN UNDISCH_TAC `a pow 2-d*b pow 2= &1` THEN CONV_TAC INTEGER_RULE]);;

let PELL_CHEBYSHEV_COORDINATES = prove
 (`!d a b n. a pow 2-d*b pow 2= &1 ==>
    pell_qpower d a b n=(pcheb_t a n,b*pcheb_s a n)`,
  SIMP_TAC[pell_qscale;BELOW_CHEBYSHEV;FST;SND]);;

let CHEBYSHEV_PELL_IDENTITY = prove
 (`!t n. (pcheb_t t n) pow 2-(t pow 2- &1)*(pcheb_s t n) pow 2= &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`t:int`;`n:num`] BELOW_NORM_POWER) THEN
  REWRITE_TAC[BELOW_CHEBYSHEV;bnorm]);;

let CHEBYSHEV_PELL_CLASSIFICATION = prove
 (`!t x y. &2<=t ==> (x pow 2-(t pow 2- &1)*y pow 2= &1 <=>
    ?!n. (pcheb_t t n,pcheb_s t n)=(abs x,abs y))`,
  REWRITE_TAC[GSYM BELOW_CHEBYSHEV;GSYM bnorm;BELOW_CLASSIFICATION]);;

let NEAR_EVEN_CHEBYSHEV = prove
 (`!t k. ppow t (2*k)=(pcheb_t (&2*t pow 2+ &1) k,&2*t*pcheb_s (&2*t pow 2+ &1) k)`,
  REWRITE_TAC[BELOW_LIFT;BELOW_CHEBYSHEV;bscl;INT_MUL_ASSOC]);;

let PELL_POWER_ADD = prove
 (`!d a b m n. pell_qpower d a b (m+n)=
   (FST(pell_qpower d a b m)*FST(pell_qpower d a b n)+d*SND(pell_qpower d a b m)*SND(pell_qpower d a b n),
    FST(pell_qpower d a b m)*SND(pell_qpower d a b n)+SND(pell_qpower d a b m)*FST(pell_qpower d a b n))`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;pell_qpower;FST;SND;INT_MUL_RZERO;INT_MUL_RID;INT_ADD_RID;INT_ADD_LID;PAIR] THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let PELL_POWER_MULTIPLY_INDEX = prove
 (`!d a b m n. pell_qpower d a b (m*n)=pell_qpower d (FST(pell_qpower d a b m)) (SND(pell_qpower d a b m)) n`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES;pell_qpower;PELL_POWER_ADD] THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let CHEBYSHEV_COMPOSITION = prove
 (`!t m n. pcheb_t t (m*n)=pcheb_t (pcheb_t t m) n /\
          pcheb_s t (m*n)=pcheb_s t m*pcheb_s (pcheb_t t m) n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`t pow 2- &1`;`t:int`;`&1:int`;`m:num`;`n:num`] PELL_POWER_MULTIPLY_INDEX) THEN
  SIMP_TAC[PELL_CHEBYSHEV_COORDINATES;INT_RING `t pow 2-(t pow 2- &1)* &1 pow 2= &1`;
           INT_MUL_LID;FST;SND;CHEBYSHEV_PELL_IDENTITY;PAIR_EQ]);;

let CHEBYSHEV_TRIPLE_FACTOR =
  let step n = CONV_RULE NUM_REDUCE_CONV
    (INST [mk_small_numeral n,`n:num`] (CONJUNCT2(CONJUNCT2 pcheb_rec))) in
  prove
   (`!t n. (pcheb_t t (n*3)) pow 2- &1 =
      ((pcheb_t t n) pow 2- &1)*(&4*(pcheb_t t n) pow 2- &1) pow 2`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT1(SPECL [`t:int`;`n:num`;`3`] CHEBYSHEV_COMPOSITION)] THEN
    SPEC_TAC(`pcheb_t t n`,`v:int`) THEN GEN_TAC THEN
    REWRITE_TAC[pcheb_t;step 1;step 0;CONJUNCT1 pcheb_rec;CONJUNCT1(CONJUNCT2 pcheb_rec)] THEN
    CONV_TAC INT_RING);;

(* Replay each power step with a closed numeral for its predecessor. *)
let pell_power_at base step args rules n =
  let rec at k =
    if k=0 then SPECL args base else
    let prev = at (k-1) in
    let next = SPECL (args @ [mk_small_numeral(k-1)]) step in
    CONV_RULE (RAND_CONV INT_REDUCE_CONV)
      (REWRITE_RULE (prev::rules) (CONV_RULE (LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) next)) in
  at n;;

let CHEBYSHEV_INDEX_EIGHTEEN =
  let value = pell_power_at (CONJUNCT1 bpow) (CONJUNCT2 bpow) [`&2:int`] [bforward;FST;SND] 18 in
  let two = pell_power_at (CONJUNCT1 bpow) (CONJUNCT2 bpow) [`&2:int`] [bforward;FST;SND] 2 in
  let base = REWRITE_RULE[FST;SND;BELOW_CHEBYSHEV] (AP_TERM `FST:int#int->int` two) in
  prove
   (`pcheb_t (&7) 9=pcheb_t (&2) 18 /\ !n. bpow (&2) n=(&9863382151,&5694626340) <=> n=18`,
    CONJ_TAC THENL
     [MP_TAC(CONJUNCT1(SPECL [`&2:int`;`2`;`9`] CHEBYSHEV_COMPOSITION)) THEN
      REWRITE_TAC[base] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
      REWRITE_TAC[GSYM value] THEN MESON_TAC[BELOW_POWER_INJECTIVE;INT_LE_REFL]]);;

let PELL_33_FUNDAMENTAL = prove
 (`(&23:int) pow 2- &33* &4 pow 2= &1 /\
   !x y:int. &0<=x /\ &0<y /\ x pow 2- &33*y pow 2= &1 ==> &4<=y`,
  CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV;REPEAT GEN_TAC THEN STRIP_TAC] THEN
  ASM_CASES_TAC `&4:int<=y` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `y= &1 \/ y= &2 \/ y= &3` MP_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  let gap lo hi =
    ASM_CASES_TAC (mk_binop `(<=):int->int->bool` `x:int` lo) THENL
     [MP_TAC(SPECL [`2`;`x:int`;lo] INT_POW_LE2) THEN ASM_INT_ARITH_TAC;
      MP_TAC(SPECL [`2`;hi;`x:int`] INT_POW_LE2) THEN ASM_INT_ARITH_TAC] in
  FIRST [gap `&5:int` `&6:int`;gap `&11:int` `&12:int`;gap `&17:int` `&18:int`]);;

let SMOOTH_INDEX_NINE_WITNESS =
  let value = pell_power_at (CONJUNCT1 pell_qpower) (CONJUNCT2 pell_qpower)
    [`&33:int`;`&23:int`;`&4:int`] [FST;SND] 9 in
  let coords = SIMP_RULE[INT_REDUCE_CONV `(&23:int) pow 2- &33* &4 pow 2= &1`]
    (SPECL [`&33:int`;`&23:int`;`&4:int`;`9`] PELL_CHEBYSHEV_COORDINATES) in
  let xval = REWRITE_RULE[FST] (AP_TERM `FST:int#int->int` (TRANS (SYM coords) value)) in
  prove
   (`pcheb_t (&23) 9= &2* &229568340458699+ &1 /\
    !n. pell_qpower (&33) (&23) (&4) n=(&459136680917399,&79925437177380) <=> n=9`,
    CONJ_TAC THENL [REWRITE_TAC[xval] THEN CONV_TAC INT_REDUCE_CONV;ALL_TAC] THEN
    GEN_TAC THEN REWRITE_TAC[GSYM value] THEN EQ_TAC THENL
     [SIMP_TAC[PELL_CHEBYSHEV_COORDINATES;INT_REDUCE_CONV `(&23:int) pow 2- &33* &4 pow 2= &1`;
               PAIR_EQ;INT_EQ_MUL_LCANCEL;INT_REDUCE_CONV `~(&4:int= &0)`] THEN
      DISCH_TAC THEN MATCH_MP_TAC (SPECL [`n:num`;`9`] (MATCH_MP (SPEC `&23:int` BELOW_POWER_INJECTIVE)
        (INT_ARITH `(&2:int)<= &23`))) THEN ASM_REWRITE_TAC[BELOW_CHEBYSHEV;PAIR_EQ] THEN ASM_MESON_TAC[INT_ARITH `~(&4:int= &0)`];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let SMOOTH_INDEX_NINE_FACTORIZATION = prove
 (`(&229568340458699:int)* &229568340458700 =
    &2 pow 2 * &3 pow 7 * &5 pow 2 * &11 * &37 pow 4 * &47 pow 2 * &71 pow 2 * &179 pow 2 * &181 pow 2`,
  CONV_TAC INT_REDUCE_CONV);;

needs "Library/pocklington.ml";;

let SMOOTH_INDEX_NINE_PRIME_BOUND = prove
 (`prime 181 /\ 181 divides 229568340458699*229568340458700 /\
    !p. prime p /\ p divides 229568340458699*229568340458700 ==> p<=181`,
  REPEAT CONJ_TAC THENL
   [CONV_TAC PRIME_CONV;
    REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[ARITH_RULE `229568340458699*229568340458700 =
      2 EXP 2 * 3 EXP 7 * 5 EXP 2 * 11 * 37 EXP 4 * 47 EXP 2 * 71 EXP 2 * 179 EXP 2 * 181 EXP 2`] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ;PRIME_DIVEXP_EQ;ARITH] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (MP_TAC o MATCH_MP DIVIDES_LE)) THEN ARITH_TAC]);;

(* Multiplication in the quadratic order and growth of its positive powers. *)
let PELL_NORM_COMPOSITION = prove
 (`!a b c e d:int. (a*c+d*b*e) pow 2-d*(a*e+b*c) pow 2 =
                    (a pow 2-d*b pow 2)*(c pow 2-d*e pow 2)`,
  CONV_TAC INT_RING);;

let PELL_COMPOSE = prove
 (`!a b c e d:int. a pow 2-d*b pow 2= &1 /\ c pow 2-d*e pow 2= &1 ==>
      (a*c+d*b*e) pow 2-d*(a*e+b*c) pow 2= &1`,
  SIMP_TAC[PELL_NORM_COMPOSITION;INT_MUL_LID]);;

let PELL_NEXT = prove
 (`!a b:int. a pow 2- &2*b pow 2= &1 ==>
     (&3*a+ &4*b) pow 2- &2*(&2*a+ &3*b) pow 2= &1`,
  CONV_TAC INT_RING);;

let PELL_EXAMPLE = prove
 (`(&17:int) pow 2- &2* &12 pow 2= &1`, CONV_TAC INT_REDUCE_CONV);;

let PELL_POWER_NORM = prove
 (`!d a b n. FST(pell_qpower d a b n) pow 2-d*SND(pell_qpower d a b n) pow 2=(a pow 2-d*b pow 2) pow n`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[pell_qpower;FST;SND;PELL_NORM_COMPOSITION;INT_POW] THEN CONV_TAC INT_RING);;

let pell_positive_step = prove
 (`!d a b x y:int. &0<=d /\ &1<=a /\ &1<=b /\ &1<=x /\ &0<=y ==>
     &1<=x*a+d*y*b /\ y<x*b+y*a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0<=x*(a- &1) /\ &0<=(d*y)*b /\ &0<=x*(b- &1) /\ &0<=y*(a- &1)` MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
    REPEAT CONJ_TAC THEN FIRST [ASM_INT_ARITH_TAC; MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC];
    ASM_INT_ARITH_TAC]);;

let PELL_POWER_POSITIVE = prove
 (`!d a b. &0<=d /\ &1<=a /\ &1<=b ==> !n. &1<=FST(pell_qpower d a b n) /\ &0<=SND(pell_qpower d a b n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[pell_qpower;FST;SND] THENL
   [INT_ARITH_TAC; MP_TAC(SPECL [`d:int`;`a:int`;`b:int`;`FST(pell_qpower d a b n)`;`SND(pell_qpower d a b n)`] pell_positive_step) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

let PELL_POWER_HEIGHT_STRICT = prove
 (`!d a b. &0<=d /\ &1<=a /\ &1<=b ==> !m n. m<n ==> SND(pell_qpower d a b m)<SND(pell_qpower d a b n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN
  CONJ_TAC THENL [MESON_TAC[INT_LT_TRANS]; GEN_TAC THEN REWRITE_TAC[pell_qpower;SND] THEN
    ASM_MESON_TAC[pell_positive_step;PELL_POWER_POSITIVE]]);;

let PELL_POWER_HEIGHT_BOUND = prove
 (`!d a b. &0<=d /\ &1<=a /\ &1<=b ==> !n. &n<=SND(pell_qpower d a b n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_qpower;SND;INT_LE_REFL];
    MP_TAC(SPECL [`n:num`;`SUC n`] (MATCH_MP (SPECL [`d:int`;`a:int`;`b:int`] PELL_POWER_HEIGHT_STRICT)
      (end_itlist CONJ [ASSUME `&0<=d:int`;ASSUME `&1<=a:int`;ASSUME `&1<=b:int`]))) THEN
    REWRITE_TAC[LT;GSYM INT_OF_NUM_SUC] THEN ASM_INT_ARITH_TAC]);;

let PELL_POWER_INJECTIVE = prove
 (`!d a b. &0<=d /\ &1<=a /\ &1<=b ==> !m n. pell_qpower d a b m=pell_qpower d a b n ==> m=n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:num`;`n:num`] LT_CASES) THEN
  ASM_MESON_TAC[PELL_POWER_HEIGHT_STRICT;INT_LT_REFL;LT_CASES;LE_LT]);;

let PELL_UNBOUNDED = prove
 (`!d a b bound. &0<=d /\ &1<=a /\ &1<=b /\ a pow 2-d*b pow 2= &1 ==>
    ?x y:int. &1<=x /\ &bound<y /\ x pow 2-d*y pow 2= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`FST(pell_qpower d a b (SUC bound))`;`SND(pell_qpower d a b (SUC bound))`] THEN
  ASM_SIMP_TAC[PELL_POWER_NORM;PELL_POWER_POSITIVE;INT_POW_ONE] THEN
  MP_TAC(SPEC `SUC bound` (MATCH_MP (SPECL [`d:int`;`a:int`;`b:int`] PELL_POWER_HEIGHT_BOUND)
    (end_itlist CONJ [ASSUME `&0<=d:int`;ASSUME `&1<=a:int`;ASSUME `&1<=b:int`]))) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC);;

let PELL_TWO_UNBOUNDED = prove
 (`!bound. ?x y:int. &1<=x /\ &bound<y /\ x pow 2- &2*y pow 2= &1`,
  GEN_TAC THEN MATCH_ACCEPT_TAC (CONV_RULE INT_REDUCE_CONV
    (SPECL [`&2:int`;`&3:int`;`&2:int`;`bound:num`] PELL_UNBOUNDED)));;

let PELL_POWER_SCALE = prove
 (`!d s a b n. bscl s (pell_qpower (d*s pow 2) a b n)=pell_qpower d a (s*b) n`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_qpower;bscl;INT_MUL_RZERO];
    ONCE_REWRITE_TAC[pell_qpower] THEN POP_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    SPEC_TAC(`pell_qpower (d*s pow 2) a b n`,`z:int#int`) THEN
    REWRITE_TAC[FORALL_PAIR_THM;bscl;FST;SND;PAIR_EQ] THEN CONV_TAC INT_RING]);;

(* ppow uses the generator of norm -1 at d=t^2+1. *)
let pell_near_qpower = prove
 (`!t n. ppow t n=pell_qpower (t pow 2+ &1) t (&1) n`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ppow;pell_qpower] THEN
  SPEC_TAC(`pell_qpower (t pow 2+ &1) t (&1) n`,`z:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;pforward;FST;SND;PAIR_EQ] THEN CONV_TAC INT_RING);;

let PELL_NEAR_EVEN_POWER = prove
 (`!t k. ppow t (2*k)=pell_qpower (t pow 2+ &1) (&2*t pow 2+ &1) (&2*t) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pell_near_qpower;PELL_POWER_MULTIPLY_INDEX] THEN
  REWRITE_TAC[ARITH_RULE `2=SUC(SUC 0)`;pell_qpower;FST;SND] THEN
  REWRITE_TAC[ARITH_RULE `SUC(SUC 0)=2`] THEN
  MATCH_MP_TAC (MESON[] `a=b /\ c=e ==> f a c k=f b e k`) THEN
  CONJ_TAC THEN CONV_TAC INT_RING);;

let PELL_NEAR_PREVIOUS = prove
 (`!t n. pback t (ppow t (SUC n))=ppow t n`, REWRITE_TAC[ppow;PELL_INVERSES]);;

let pell_sign_index = prove
 (`!n p. p<2 ==> (((-- &1:int) pow n=(-- &1) pow p) <=> ?k. n=2*k+p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `p=0 \/ p=1` DISJ_CASES_TAC THENL [ASM_ARITH_TAC;ALL_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_POW_NEG;INT_POW_ONE;ARITH_EVEN;ADD_CLAUSES] THEN
  REWRITE_TAC[GSYM EVEN_EXISTS;GSYM ADD1;GSYM ODD_EXISTS;GSYM NOT_EVEN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let PELL_NEAR_PARITY = prove
 (`!t x y p. &1<=t /\ p<2 ==>
     (pnorm t (x,y)=(-- &1) pow p <=> ?!k. ppow t (2*k+p)=(abs x,abs y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `abs(pnorm t (x,y))= &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_ABS_POW;INT_ABS_NEG;INT_ABS_NUM;INT_POW_ONE];ALL_TAC] THEN
    MP_TAC(SPECL [`t:int`;`x:int`;`y:int`] PELL_CLASSIFICATION) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` (LABEL_TAC "power")) (LABEL_TAC "unique")) THEN
    SUBGOAL_THEN `?k. n=2*k+p` (X_CHOOSE_THEN `k:num` ASSUME_TAC) THENL
     [MP_TAC(SPECL [`n:num`;`p:num`] pell_sign_index) THEN
      MP_TAC(SPECL [`t:int`;`n:num`] PELL_NORM_POWER) THEN
      ASM_REWRITE_TAC[pell_abs_norm] THEN MESON_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [EXISTS_TAC `k:num` THEN ASM_MESON_TAC[];ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`;`j:num`] THEN STRIP_TAC THEN SUBGOAL_THEN `2*i+p=2*j+p` MP_TAC THENL
     [ASM_MESON_TAC[];ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `k:num` ASSUME_TAC) (K ALL_TAC)) THEN
    MP_TAC(SPECL [`t:int`;`2*k+p:num`] PELL_NORM_POWER) THEN ASM_REWRITE_TAC[pell_abs_norm] THEN
    ASM_MESON_TAC[pell_sign_index]]);;

let PELL_NEAR_POSITIVE = prove
 (`!t x y. &1<=t ==> (pnorm t (x,y)= &1 <=>
    ?!k. pell_qpower (t pow 2+ &1) (&2*t pow 2+ &1) (&2*t) k=(abs x,abs y))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`t:int`;`x:int`;`y:int`;`0`] PELL_NEAR_PARITY) THEN
  REWRITE_TAC[ARITH;INT_POW;ADD_CLAUSES;PELL_NEAR_EVEN_POWER]);;

let pell_silver_power = CONV_RULE INT_REDUCE_CONV (SPEC `&1:int` pell_near_qpower);;

let PELL_SILVER_DESCENT = prove
 (`!x y:int. &0<=x /\ &0<y /\ (x pow 2- &2*y pow 2= &1 \/ x pow 2- &2*y pow 2= -- &1) ==>
    &0<= &2*y-x /\ &0<=x-y /\ x-y<y /\ (&2*y-x) pow 2- &2*(x-y) pow 2= --(x pow 2- &2*y pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&1:int`;`x:int`;`y:int`] PELL_DESCENT) THEN
  REWRITE_TAC[pnorm] THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[INT_ABS_NEG;INT_ABS_NUM;INT_MUL_LID] THEN ASM_INT_ARITH_TAC);;

let PELL_SILVER_EVEN_POWER = prove
 (`!n. pell_qpower (&2) (&1) (&1) (2*n)=pell_qpower (&2) (&3) (&2) n`,
  REWRITE_TAC[GSYM pell_silver_power;PELL_NEAR_EVEN_POWER] THEN CONV_TAC INT_REDUCE_CONV);;

let PELL_SILVER_ODD_NORM = prove
 (`!k. FST(pell_qpower (&2) (&1) (&1) (2*k+1)) pow 2-
    &2*SND(pell_qpower (&2) (&1) (&1) (2*k+1)) pow 2= -- &1`,
  REWRITE_TAC[PELL_POWER_NORM] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_POW_NEG;INT_POW_ONE;EVEN_ADD;EVEN_MULT;ARITH_EVEN]);;

let PELL_TWO_SIGNED = prove
 (`!x y:int. x pow 2- &2*y pow 2= &1 <=> ?!k. pell_qpower (&2) (&3) (&2) k=(abs x,abs y)`,
  MP_TAC(SPEC `&1:int` PELL_NEAR_POSITIVE) THEN REWRITE_TAC[pnorm] THEN CONV_TAC INT_REDUCE_CONV);;

let PELL_TWO_NEGATIVE = prove
 (`!x y:int. x pow 2- &2*y pow 2= -- &1 <=> ?!k. pell_qpower (&2) (&1) (&1) (2*k+1)=(abs x,abs y)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`&1:int`;`x:int`;`y:int`;`1`] PELL_NEAR_PARITY) THEN
  REWRITE_TAC[pnorm;pell_silver_power] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let pell_nonnegative_classification = prove
 (`!f:num->int#int. !P:int->int->bool.
    (!n. &0<=FST(f n) /\ &0<=SND(f n)) /\
    (!x y. P x y <=> ?!n. f n=(abs x,abs y)) ==>
    !x y. (&0<=x /\ &0<=y /\ P x y <=> ?!n. f n=(x,y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "positive") (LABEL_TAC "classified")) THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN USE_THEN "classified" (MP_TAC o SPECL [`x:int`;`y:int`]) THEN ASM_REWRITE_TAC[INT_ABS];DISCH_TAC] THEN
  SUBGOAL_THEN `&0<=x /\ &0<=y` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `?!n:num. f n=(x:int,y:int)` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` ASSUME_TAC) (K ALL_TAC)) THEN
    USE_THEN "positive" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[ASSUME `(f:num->int#int) n=(x,y)`;FST;SND];
    USE_THEN "classified" (MP_TAC o SPECL [`x:int`;`y:int`]) THEN ASM_REWRITE_TAC[INT_ABS]]);;

let PELL_TWO_CLASSIFICATION = prove
 (`!x y:int. (&0<=x /\ &0<=y /\ x pow 2- &2*y pow 2= &1 <=> ?!k. pell_qpower (&2) (&3) (&2) k=(x,y))`,
  MATCH_MP_TAC pell_nonnegative_classification THEN REWRITE_TAC[PELL_TWO_SIGNED] THEN
  MP_TAC(SPECL [`&2:int`;`&3:int`;`&2:int`] PELL_POWER_POSITIVE) THEN
  CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[INT_ARITH `&1<=x ==> &0<=x`]);;

let PELL_SILVER_CLASSIFICATION = prove
 (`!x y:int. (&0<=x /\ &0<=y /\ (x pow 2- &2*y pow 2= &1 \/ x pow 2- &2*y pow 2= -- &1) <=>
              ?!k. pell_qpower (&2) (&1) (&1) k=(x,y))`,
  MATCH_MP_TAC pell_nonnegative_classification THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&2:int`;`&1:int`;`&1:int`] PELL_POWER_POSITIVE) THEN
    CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[INT_ARITH `&1<=x ==> &0<=x`];
    MP_TAC(SPEC `&1:int` PELL_CLASSIFICATION) THEN REWRITE_TAC[pnorm;pell_silver_power] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_ARITH `abs x= &1 <=> x= &1 \/ x= -- &1`]]);;

(* Conjugate the norm-one Pell step by (u,v) |-> (2u+1,v). *)
let pell_consecutive_step = new_definition
 `pell_consecutive_step (c:int) (u:int,v) =
   ((&2*c+ &1)*u+ &2*c*(c+ &1)*v+c, &2*u+ &1+(&2*c+ &1)*v)`;;

let pell_consecutive = new_recursive_definition num_RECURSION
 `(!c:int. pell_consecutive c 0=(&0:int,&0:int)) /\
   (!c n. pell_consecutive c (SUC n)=pell_consecutive_step c (pell_consecutive c n))`;;

let PELL_CONSECUTIVE_PRODUCT_COORDINATES = prove
 (`!c n. (&2*FST(pell_consecutive c n)+ &1,SND(pell_consecutive c n))=(pcheb_t (&2*c+ &1) n,pcheb_s (&2*c+ &1) n)`,
  GEN_TAC THEN REWRITE_TAC[GSYM BELOW_CHEBYSHEV] THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_consecutive;bpow;FST;SND;PAIR_EQ] THEN INT_ARITH_TAC;
    REWRITE_TAC[pell_consecutive;bpow] THEN POP_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    SPEC_TAC(`pell_consecutive c n`,`z:int#int`) THEN
    REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;bforward;FST;SND;PAIR_EQ] THEN CONV_TAC INT_RING]);;

let pell_consecutive_coords = REWRITE_RULE[PAIR_EQ] PELL_CONSECUTIVE_PRODUCT_COORDINATES;;

let PELL_CONSECUTIVE_PRODUCT_NORM = prove
 (`!c n. FST(pell_consecutive c n)*(FST(pell_consecutive c n)+ &1)=c*(c+ &1)*SND(pell_consecutive c n) pow 2`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`&2*c+ &1:int`;`n:num`] CHEBYSHEV_PELL_IDENTITY) THEN
  MP_TAC(SPECL [`c:int`;`n:num`] pell_consecutive_coords) THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN INT_ARITH_TAC);;

let PELL_CONSECUTIVE_PRODUCT_CLASSIFICATION = prove
 (`!c u v:int. &1<=c /\ &0<=u /\ &0<=v ==>
     (u*(u+ &1)=c*(c+ &1)*v pow 2 <=> ?!n. pell_consecutive c n=(u,v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&2*c+ &1:int`;`&2*u+ &1:int`;`v:int`] CHEBYSHEV_PELL_CLASSIFICATION) THEN
  SUBGOAL_THEN `&2<= &2*c+ &1 /\ &0<= &2*u+ &1` STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ABS] THEN
  SUBGOAL_THEN `!n. ((pcheb_t (&2*c+ &1) n,pcheb_s (&2*c+ &1) n)=(&2*u+ &1,v) <=>
                    pell_consecutive c n=(u,v))` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PELL_CONSECUTIVE_PRODUCT_COORDINATES] THEN
    SPEC_TAC(`pell_consecutive c n`,`z:int#int`) THEN REWRITE_TAC[FORALL_PAIR_THM;PAIR_EQ;FST;SND;
     INT_ARITH `&2*a+ &1= &2*b+ &1 <=> a=b`];ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(&2*u+ &1) pow 2-((&2*c+ &1) pow 2- &1)*v pow 2= &1 <=>
    u*(u+ &1)=c*(c+ &1)*v pow 2`]);;

let PELL_CONSECUTIVE_PRODUCT_COMPOSITION = prove
 (`!c m n. pell_consecutive c (m*n)=
    (FST(pell_consecutive (FST(pell_consecutive c m)) n),
     SND(pell_consecutive c m)*SND(pell_consecutive (FST(pell_consecutive c m)) n))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`&2*c+ &1:int`;`m:num`;`n:num`] CHEBYSHEV_COMPOSITION) THEN
  REWRITE_TAC[GSYM (CONJUNCT1(SPEC_ALL pell_consecutive_coords));GSYM (CONJUNCT2(SPEC_ALL pell_consecutive_coords));
    INT_ARITH `&2*a+ &1= &2*b+ &1 <=> a=b`] THEN MESON_TAC[PAIR]);;

let PELL_CONSECUTIVE_PRODUCT_INDEX_BOUND = prove
 (`!c. &1<=c ==> !n. c* &n<=FST(pell_consecutive c n) /\ &n<=SND(pell_consecutive c n)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_consecutive;FST;SND] THEN INT_ARITH_TAC;ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[pell_consecutive] THEN SPEC_TAC(`pell_consecutive c n`,`z:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;FST;SND;GSYM INT_OF_NUM_SUC] THEN
  MAP_EVERY X_GEN_TAC [`u:int`;`v:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0<=u /\ &0<=v` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0<=c* &n` MP_TAC THENL [MATCH_MP_TAC INT_LE_MUL;ALL_TAC] THEN
    MP_TAC(SPEC `n:num` INT_POS) THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `&0<=c*u /\ &0<=c*v /\ &0<=(c*(c+ &1))*v` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN REPEAT CONJ_TAC THEN
    FIRST [ASM_INT_ARITH_TAC;MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC];ASM_INT_ARITH_TAC]);;

let PELL_CONSECUTIVE_PRODUCT_SQUARE_QUOTIENT = prove
 (`!c m n. let u=FST(pell_consecutive c m) in let w=FST(pell_consecutive c (m*n)) in
    w*(w+ &1)=u*(u+ &1)*SND(pell_consecutive u n) pow 2`,
  REWRITE_TAC[LET_DEF;LET_END_DEF;PELL_CONSECUTIVE_PRODUCT_COMPOSITION;FST] THEN
  MESON_TAC[PELL_CONSECUTIVE_PRODUCT_NORM]);;

let PELL_CONSECUTIVE_PRODUCT_CONE = prove
 (`!c. &1<=c ==> !n. c*SND(pell_consecutive c n)<=FST(pell_consecutive c n) /\
     FST(pell_consecutive c n)<=(c+ &1)*SND(pell_consecutive c n)`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_consecutive;FST;SND] THEN INT_ARITH_TAC;ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[pell_consecutive] THEN SPEC_TAC(`pell_consecutive c n`,`z:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;FST;SND] THEN MAP_EVERY X_GEN_TAC [`u:int`;`v:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0<=c*v` ASSUME_TAC THENL [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;ASM_INT_ARITH_TAC]);;

let PELL_CONSECUTIVE_PRODUCT_GROWTH_STEP = prove
 (`!c. &1<=c ==> !n. (&4*c+ &1)*(&4*FST(pell_consecutive c n)+ &1)<= &4*FST(pell_consecutive c (SUC n))+ &1 /\
      &4*FST(pell_consecutive c (SUC n))+ &1 <= (&4*c+ &3)*(&4*FST(pell_consecutive c n)+ &1)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN MP_TAC(SPEC `n:num` (MATCH_MP (SPEC `c:int` PELL_CONSECUTIVE_PRODUCT_CONE) (ASSUME `&1<=c`))) THEN
  REWRITE_TAC[pell_consecutive] THEN SPEC_TAC(`pell_consecutive c n`,`z:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;FST;SND] THEN MAP_EVERY X_GEN_TAC [`u:int`;`v:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0<=c*((c+ &1)*v-u) /\ &0<=(c+ &1)*(u-c*v)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;ASM_INT_ARITH_TAC]);;

let PELL_CONSECUTIVE_PRODUCT_HEIGHT_WINDOW = prove
 (`!c. &1<=c ==> !n. (&4*c+ &1) pow n<= &4*FST(pell_consecutive c n)+ &1 /\
   &4*FST(pell_consecutive c n)+ &1<=(&4*c+ &3) pow n`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_consecutive;FST;INT_POW] THEN INT_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `n:num` (MATCH_MP (SPEC `c:int` PELL_CONSECUTIVE_PRODUCT_GROWTH_STEP) (ASSUME `&1<=c`))) THEN STRIP_TAC THEN
  REWRITE_TAC[INT_POW] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&4*c+ &1)*(&4*FST(pell_consecutive c n)+ &1)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC;ASM_REWRITE_TAC[]];
    MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&4*c+ &3)*(&4*FST(pell_consecutive c n)+ &1)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[];MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC]]);;

let PELL_CONSECUTIVE_PRODUCT_SUPPORT = prove
 (`!P:int->bool. (!x y. P(x*y) <=> P x /\ P y) ==> !c n.
    ((P(FST(pell_consecutive c n)) /\ P(FST(pell_consecutive c n)+ &1)) <=>
      P c /\ P(c+ &1) /\ P(SND(pell_consecutive c n)))`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM(ASSUME `!x y:int. P(x*y) <=> P x /\ P y`)] THEN
  REWRITE_TAC[PELL_CONSECUTIVE_PRODUCT_NORM;INT_POW_2] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let PELL_CONSECUTIVE_PRODUCT_SUPPORT_MULTIPLE = prove
 (`!P:int->bool. (!x y. P(x*y) <=> P x /\ P y) ==> !c m n.
   P(FST(pell_consecutive c (m*n))) /\ P(FST(pell_consecutive c (m*n))+ &1) ==>
   P(FST(pell_consecutive c m)) /\ P(FST(pell_consecutive c m)+ &1)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] (SPECL [`c:int`;`m:num`;`n:num`] PELL_CONSECUTIVE_PRODUCT_SQUARE_QUOTIENT)) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM(ASSUME `!x y:int. P(x*y) <=> P x /\ P y`)] THEN REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let pell_consecutive_join = new_definition
 `pell_consecutive_join c (u:int,v) (w:int,z) =
    (u+w+ &2*u*w+ &2*c*(c+ &1)*v*z, (&2*u+ &1)*z+(&2*w+ &1)*v)`;;

let PELL_CONSECUTIVE_PRODUCT_ADD = prove
 (`!c m n. pell_consecutive c (m+n)=pell_consecutive_join c (pell_consecutive c m) (pell_consecutive c n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES;pell_consecutive] THENL
   [SPEC_TAC(`pell_consecutive c m`,`p:int#int`);
    SPEC_TAC(`pell_consecutive c m`,`p:int#int`) THEN SPEC_TAC(`pell_consecutive c n`,`q:int#int`)] THEN
  REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;pell_consecutive_join;PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC INT_RING);;

let PELL_CONSECUTIVE_PRODUCT_DOUBLE = prove
 (`!c n. pell_consecutive c (n+n)=
     (&4*FST(pell_consecutive c n)*(FST(pell_consecutive c n)+ &1),
      &2*(&2*FST(pell_consecutive c n)+ &1)*SND(pell_consecutive c n))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`n:num`] PELL_CONSECUTIVE_PRODUCT_NORM) THEN
  REWRITE_TAC[PELL_CONSECUTIVE_PRODUCT_ADD] THEN SPEC_TAC(`pell_consecutive c n`,`p:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_join;FST;SND;PAIR_EQ] THEN REPEAT GEN_TAC THEN INT_ARITH_TAC);;

let PELL_CONSECUTIVE_PRODUCT_ODD_SQUARES = prove
 (`!c n. let u=FST(pell_consecutive c n) in let v=SND(pell_consecutive c n) in
    let w=FST(pell_consecutive c (SUC(n+n))) in
    w=c*(&2*u+ &1+ &2*(c+ &1)*v) pow 2 /\ w+ &1=(c+ &1)*(&2*u+ &1+ &2*c*v) pow 2`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`n:num`] PELL_CONSECUTIVE_PRODUCT_NORM) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;pell_consecutive;PELL_CONSECUTIVE_PRODUCT_DOUBLE;pell_consecutive_step;FST] THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `(\z:int. c*z)` th)) THEN BETA_TAC THEN INT_ARITH_TAC);;

let PELL_CONSECUTIVE_PRODUCT_ORDER = prove
 (`!c. &1<=c ==> !m n. (FST(pell_consecutive c m)<FST(pell_consecutive c n) <=> m<n)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m n. m<n ==> FST(pell_consecutive c m)<FST(pell_consecutive c n)` ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN CONJ_TAC THENL [INT_ARITH_TAC;GEN_TAC] THEN
    MP_TAC(SPEC `n:num` (MATCH_MP (SPEC `c:int` PELL_CONSECUTIVE_PRODUCT_GROWTH_STEP) (ASSUME `&1<=c`))) THEN
    MP_TAC(SPEC `n:num` (MATCH_MP (SPEC `c:int` PELL_CONSECUTIVE_PRODUCT_INDEX_BOUND) (ASSUME `&1<=c`))) THEN
    REPEAT STRIP_TAC THEN SUBGOAL_THEN `&0<=c* &n` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN MP_TAC(SPEC `n:num` INT_POS) THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `&0<=c*FST(pell_consecutive c n)` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;ASM_INT_ARITH_TAC];
    REPEAT GEN_TAC THEN ASM_CASES_TAC `m:num=n` THEN ASM_REWRITE_TAC[LT_REFL;INT_LT_REFL] THEN
    ASM_MESON_TAC[LT_CASES;INT_LT_ANTISYM;LT_LE]]);;

let PELL_CONSECUTIVE_PRODUCT_INDEX_BRACKET = prove
 (`!c H n m. &1<=c /\ FST(pell_consecutive c n)<=H /\ H<FST(pell_consecutive c (SUC n)) ==>
    (FST(pell_consecutive c m)<=H <=> m<=n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`;`m:num`] (MATCH_MP (SPEC `c:int` PELL_CONSECUTIVE_PRODUCT_ORDER) (ASSUME `&1<=c`))) THEN
  MP_TAC(SPECL [`m:num`;`SUC n`] (MATCH_MP (SPEC `c:int` PELL_CONSECUTIVE_PRODUCT_ORDER) (ASSUME `&1<=c`))) THEN
  REWRITE_TAC[LT_SUC_LE;GSYM NOT_LE] THEN ASM_CASES_TAC `m:num<=n` THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let pell_double_y = GEN_ALL(REWRITE_RULE[SND] (AP_TERM `SND:int#int->int` (SPEC_ALL PELL_CONSECUTIVE_PRODUCT_DOUBLE)));;
let pell_double_x = GEN_ALL(REWRITE_RULE[FST] (AP_TERM `FST:int#int->int` (SPEC_ALL PELL_CONSECUTIVE_PRODUCT_DOUBLE)));;
let pell_index_twice = prove
 (`!e t. 2 EXP (SUC e)*(2*t+1)=2 EXP e*(2*t+1)+2 EXP e*(2*t+1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP] THEN CONV_TAC NUM_RING);;

let PELL_CONSECUTIVE_MULTIPLIER_ODD = prove
 (`!c t. ?z:int. SND(pell_consecutive c (2*t+1))= &2*z+ &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2*t+1=SUC(t+t)`;pell_consecutive;PELL_CONSECUTIVE_PRODUCT_DOUBLE;pell_consecutive_step;SND] THEN
  EXISTS_TAC `&4*FST(pell_consecutive c t)*(FST(pell_consecutive c t)+ &1)+(&2*c+ &1)*((&2*FST(pell_consecutive c t)+ &1)*SND(pell_consecutive c t))` THEN CONV_TAC INT_RING);;

let PELL_CONSECUTIVE_MULTIPLIER_TWOS = prove
 (`!c e t. ?z:int. SND(pell_consecutive c (2 EXP e*(2*t+1)))= &2 pow e*(&2*z+ &1)`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[EXP;MULT_CLAUSES;INT_POW;INT_MUL_LID;PELL_CONSECUTIVE_MULTIPLIER_ODD];
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
    REWRITE_TAC[pell_index_twice;pell_double_y;INT_POW] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `FST(pell_consecutive c (2 EXP e*(2*t+1)))*(&2*z+ &1)+z` THEN CONV_TAC INT_RING]);;

let PELL_CONSECUTIVE_ODD_DYADIC_FACTORS = prove
 (`!c t. ?a b:int. FST(pell_consecutive c (2*t+1))=c*(&2*a+ &1) pow 2 /\
    FST(pell_consecutive c (2*t+1))+ &1=(c+ &1)*(&2*b+ &1) pow 2`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`t:num`] PELL_CONSECUTIVE_PRODUCT_ODD_SQUARES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;ARITH_RULE `2*t+1=SUC(t+t)`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`FST(pell_consecutive c t)+(c+ &1)*SND(pell_consecutive c t)`;
    `FST(pell_consecutive c t)+c*SND(pell_consecutive c t)`] THEN ASM_INT_ARITH_TAC);;

let PELL_CONSECUTIVE_EVEN_DYADIC_FACTORS = prove
 (`!c e t. let n=2 EXP (SUC e)*(2*t+1) in ?a b:int.
   FST(pell_consecutive c n)=c*(c+ &1)*(&2 pow (SUC e)*(&2*a+ &1)) pow 2 /\
   FST(pell_consecutive c n)+ &1=(&2*b+ &1) pow 2`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`e:num`;`t:num`] PELL_CONSECUTIVE_MULTIPLIER_TWOS) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN MP_TAC(SPECL [`c:int`;`2 EXP e*(2*t+1)`] PELL_CONSECUTIVE_PRODUCT_NORM) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;pell_index_twice;pell_double_x;INT_POW] THEN
  DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`a:int`;`FST(pell_consecutive c (2 EXP e*(2*t+1)))`] THEN ASM_INT_ARITH_TAC);;

let PELL_DYADIC_ODD_DIVISIBILITY = prove
 (`!k e. !z:int. ((&2 pow k) divides (&2 pow e*(&2*z+ &1)) <=> k<=e)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[INT_POW;LE_0;INTEGER_RULE `!x:int. &1 divides x`];ALL_TAC] THEN
  INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[INT_POW;INT_MUL_LID;ARITH_RULE `~(SUC k<=0)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&2:int) divides (&2*z+ &1)` MP_TAC THENL
     [ASM_MESON_TAC[INTEGER_RULE `(a*b:int) divides x ==> a divides x`];
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN ASM_CASES_TAC `z:int<x` THEN ASM_INT_ARITH_TAC];
    REWRITE_TAC[INT_POW;INT_MUL_ASSOC;LE_SUC] THEN
    ONCE_REWRITE_TAC[INT_RING `(&2*a)*b:int= &2*(a*b)`] THEN
    ASM_REWRITE_TAC[INTEGER_RULE `(&2*x:int) divides (&2*y) <=> x divides y`]]);;

let PELL_CONSECUTIVE_DYADIC_RETURN = prove
 (`!c k e t. let n=2 EXP e*(2*t+1) in
   ((&2 pow k divides FST(pell_consecutive c n) /\ &2 pow k divides SND(pell_consecutive c n)) <=> k<=e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`c:int`;`e:num`;`t:num`] PELL_CONSECUTIVE_MULTIPLIER_TWOS) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int` (fun th -> REWRITE_TAC[th;PELL_DYADIC_ODD_DIVISIBILITY])) THEN
  EQ_TAC THENL [MESON_TAC[];DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `k<=e:num` THEN STRUCT_CASES_TAC (SPEC `e:num` num_CASES) THEN DISCH_TAC THENL
   [SUBGOAL_THEN `k=0` SUBST1_TAC THENL [ASM_ARITH_TAC;REWRITE_TAC[INT_POW;INTEGER_RULE `!x:int. &1 divides x`]];
    MP_TAC(SPECL [`c:int`;`n:num`;`t:num`] PELL_CONSECUTIVE_EVEN_DYADIC_FACTORS) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?j. SUC n=k+j` (X_CHOOSE_TAC `j:num`) THENL [ASM_MESON_TAC[LE_EXISTS];ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INTEGER_RULE]);;

let PELL_CONSECUTIVE_DYADIC_RETURN_IFF = prove
 (`!c k n. (&2 pow k divides FST(pell_consecutive c n) /\ &2 pow k divides SND(pell_consecutive c n) <=>
    (&2:int) pow k divides &n)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n=0` THENL
   [ASM_REWRITE_TAC[pell_consecutive;FST;SND;INTEGER_RULE `!x:int. x divides &0`];ALL_TAC] THEN
  MP_TAC(SPEC `n:num` EVEN_ODD_DECOMPOSITION) THEN ASM_REWRITE_TAC[ODD_EXISTS;ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 (X_CHOOSE_TAC `t:num`) ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL;GSYM INT_OF_NUM_POW;GSYM INT_OF_NUM_ADD;PELL_DYADIC_ODD_DIVISIBILITY;
    REWRITE_RULE[LET_DEF;LET_END_DEF] PELL_CONSECUTIVE_DYADIC_RETURN]);;

let pell_join_y = prove
 (`!c p q. SND(pell_consecutive_join c p q) = (&2*FST p+ &1)*SND q+(&2*FST q+ &1)*SND p`,
 REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_join;FST;SND]);;

let PELL_CONSECUTIVE_MULTIPLIER_SHIFT = prove
 (`!c m e t. let h=2 EXP e*(2*t+1) in ?z:int.
     SND(pell_consecutive c (m+h))-SND(pell_consecutive c m)= &2 pow e*(&2*z+ &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`c:int`;`e:num`;`t:num`] PELL_CONSECUTIVE_MULTIPLIER_TWOS) THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
  MP_TAC(SPECL [`c:int`;`e:num`;`e:num`;`t:num`] PELL_CONSECUTIVE_DYADIC_RETURN) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;LE_REFL;int_divides] THEN DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `w:int`) (K ALL_TAC)) THEN
  EXISTS_TAC `FST(pell_consecutive c m)*(&2*z+ &1)+z+w*SND(pell_consecutive c m)` THEN
  ASM_REWRITE_TAC[PELL_CONSECUTIVE_PRODUCT_ADD;pell_join_y] THEN CONV_TAC INT_RING);;

let PELL_CONSECUTIVE_MULTIPLIER_ISOMETRY = prove
 (`!c m h k. ((&2:int) pow k divides SND(pell_consecutive c (m+h))-SND(pell_consecutive c m) <=>
      (&2:int) pow k divides &h)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `h=0` THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES;INT_SUB_REFL];ALL_TAC] THEN
  MP_TAC(SPEC `h:num` EVEN_ODD_DECOMPOSITION) THEN ASM_REWRITE_TAC[ODD_EXISTS;ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (X_CHOOSE_TAC `t:num`) ASSUME_TAC))) THEN
  MP_TAC(SPECL [`c:int`;`m:num`;`e:num`;`t:num`] PELL_CONSECUTIVE_MULTIPLIER_SHIFT) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL;GSYM INT_OF_NUM_POW;GSYM INT_OF_NUM_ADD;PELL_DYADIC_ODD_DIVISIBILITY]);;

let PELL_CONSECUTIVE_MULTIPLIER_PHASE = prove
 (`!c y k. ?n. n<2 EXP k /\ (&2:int) pow k divides y-SND(pell_consecutive c n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[EXP;INT_POW;int_divides;INT_MUL_LID;ARITH_RULE `0 < 1`] THEN MESON_TAC[];ALL_TAC] THEN
  POP_ASSUM(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `q:int` o REWRITE_RULE[int_divides]))) THEN
  MP_TAC(SPECL [`c:int`;`n:num`;`k:num`;`0`] PELL_CONSECUTIVE_MULTIPLIER_SHIFT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;MULT_CLAUSES;ADD_CLAUSES] THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
  MP_TAC(SPECL [`q:int`;`&2:int`] INT_DIVISION) THEN CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_CASES_TAC `q rem &2 = &0` THENL
   [EXISTS_TAC `n:num` THEN REWRITE_TAC[EXP;INT_POW;int_divides] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    EXISTS_TAC `q div &2` THEN
    MATCH_MP_TAC(INT_RING `!q:int. y-v=M*q /\ q= &2*j ==> y-v=(&2*M)*j`) THEN
    EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    EXISTS_TAC `n+2 EXP k` THEN REWRITE_TAC[EXP;INT_POW;int_divides] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    EXISTS_TAC `q div &2-z` THEN
    MATCH_MP_TAC(INT_RING `!v q:int. y-v=M*q /\ w-v=M*(&2*z+ &1) /\ q= &2*j+ &1 ==> y-w=(&2*M)*(j-z)`) THEN
    MAP_EVERY EXISTS_TAC [`SND(pell_consecutive c n)`;`q:int`] THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

let PELL_CONSECUTIVE_BRANCH_PARITY = prove
 (`!c n. (&2:int) divides FST(pell_consecutive c n)-c*SND(pell_consecutive c n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_consecutive;FST;SND] THEN CONV_TAC INTEGER_RULE;ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[pell_consecutive] THEN SPEC_TAC(`pell_consecutive c n`,`p:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;FST;SND;int_divides] THEN MAP_EVERY X_GEN_TAC [`a:int`;`b:int`] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN EXISTS_TAC `q+c*b:int` THEN UNDISCH_TAC `a-c*b= &2*q` THEN CONV_TAC INT_RING);;

needs "Library/integer.ml";;

let PELL_DYADIC_ROOT_SEPARATION = prove
 (`!k x a. (&2:int) divides x-a /\ (&2:int) pow k divides x*(x+ &1)-a*(a+ &1) ==> (&2:int) pow k divides x-a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `x+a+ &1:int` THEN
  ASM_REWRITE_TAC[INT_RING `(x+a+ &1)*(x-a):int=x*(x+ &1)-a*(a+ &1)`;INT_COPRIME_LPOW] THEN
  DISJ1_TAC THEN UNDISCH_TAC `(&2:int) divides x-a` THEN REWRITE_TAC[int_divides;int_coprime] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN MAP_EVERY EXISTS_TAC [`--(j+a):int`;`&1:int`] THEN ASM_INT_ARITH_TAC);;

let pell_dyadic_norm_transfer = prove
 (`!M K c x y a b:int. M= &2*K /\ a*(a+ &1)=c*(c+ &1)*b pow 2 /\ &2 divides a-c*b /\ M divides y-b ==>
    (M divides x-a ==> &2 divides x-c*y /\ M divides x*(x+ &1)-c*(c+ &1)*y pow 2) /\
    (&2 divides x-c*y /\ M divides x*(x+ &1)-c*(c+ &1)*y pow 2 ==> &2 divides x-a /\ M divides x*(x+ &1)-a*(a+ &1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:int`) (X_CHOOSE_TAC `j:int`)))) THEN CONJ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `w:int`) THEN CONJ_TAC THENL
     [EXISTS_TAC `K*w+p-c*K*j:int`; EXISTS_TAC `w*(x+a+ &1)-c*(c+ &1)*j*(y+b):int`];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `q:int`) (X_CHOOSE_TAC `r:int`)) THEN CONJ_TAC THENL
     [EXISTS_TAC `q-p+c*K*j:int`; EXISTS_TAC `r+c*(c+ &1)*j*(y+b):int`]] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let PELL_CONSECUTIVE_DYADIC_ORBIT = prove
 (`!c x y k. (?n. n<2 EXP (SUC k) /\ (&2:int) pow (SUC k) divides x-FST(pell_consecutive c n) /\
      (&2:int) pow (SUC k) divides y-SND(pell_consecutive c n)) <=>
    (&2:int) divides x-c*y /\ (&2:int) pow (SUC k) divides x*(x+ &1)-c*(c+ &1)*y pow 2`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!n. (&2:int) pow (SUC k) divides y-SND(pell_consecutive c n) ==>
    ((&2:int) pow (SUC k) divides x-FST(pell_consecutive c n) <=>
     (&2:int) divides x-c*y /\ (&2:int) pow (SUC k) divides x*(x+ &1)-c*(c+ &1)*y pow 2)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`(&2:int) pow (SUC k)`;`(&2:int) pow k`;`c:int`;`x:int`;`y:int`;
      `FST(pell_consecutive c n)`;`SND(pell_consecutive c n)`] pell_dyadic_norm_transfer) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PELL_CONSECUTIVE_PRODUCT_NORM;PELL_CONSECUTIVE_BRANCH_PARITY] THEN REWRITE_TAC[INT_POW];ALL_TAC] THEN
    MESON_TAC[PELL_DYADIC_ROOT_SEPARATION];
    MP_TAC(SPECL [`c:int`;`y:int`;`SUC k`] PELL_CONSECUTIVE_MULTIPLIER_PHASE) THEN ASM_MESON_TAC[]]);;

let pell_quadratic_lift_step = new_definition
 `pell_quadratic_lift_step (a:int) p =
   let u=FST p-SND p*(FST p*(FST p+ &1)-a) in (u,SND p*(&2-SND p*(&2*u+ &1)))`;;

let pell_quadratic_lift = new_recursive_definition num_RECURSION
 `(pell_quadratic_lift a 0=(&0:int,&1:int)) /\
  (pell_quadratic_lift a (SUC r)=pell_quadratic_lift_step a (pell_quadratic_lift a r))`;;

let PELL_QUADRATIC_LIFT_DOUBLE = prove
 (`!a M x b:int. M divides x*(x+ &1)-a /\ M divides &1-b*(&2*x+ &1) ==>
   let p=pell_quadratic_lift_step a (x,b) in
   M pow 2 divides FST p*(FST p+ &1)-a /\ M pow 2 divides &1-SND p*(&2*FST p+ &1) /\ M divides FST p-x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides;LET_DEF;LET_END_DEF;pell_quadratic_lift_step;FST;SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `f:int`) (X_CHOOSE_TAC `i:int`)) THEN
  ABBREV_TAC `u=x-b*(x*(x+ &1)-a):int` THEN
  SUBGOAL_THEN `u*(u+ &1)-a=(x*(x+ &1)-a)*((&1-b*(&2*x+ &1))+b pow 2*(x*(x+ &1)-a))` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CONV_TAC INT_RING;ALL_TAC] THEN
  SUBGOAL_THEN `&1-b*(&2*u+ &1)=(&1-b*(&2*x+ &1))+ &2*b pow 2*(x*(x+ &1)-a)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CONV_TAC INT_RING;ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `f*(i+b pow 2*f):int` THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    EXISTS_TAC `((i+ &2*b pow 2*f) pow 2):int` THEN
    GEN_REWRITE_TAC LAND_CONV [INT_RING `&1-(b*(&2-b*d))*d=(&1-b*(d:int)) pow 2`] THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING;
    EXISTS_TAC `--b*f:int` THEN EXPAND_TAC "u" THEN UNDISCH_TAC `x*(x+ &1)-a=M*f:int` THEN CONV_TAC INT_RING]);;

let PELL_QUADRATIC_LIFT_PRECISION = prove
 (`!a r. (&2:int) divides a ==> let p=pell_quadratic_lift a r in let M=(&2:int) pow (2 EXP r) in
   M divides FST p*(FST p+ &1)-a /\ M divides &1-SND p*(&2*FST p+ &1) /\ &2 divides FST p`,
  GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THENL
   [REWRITE_TAC[pell_quadratic_lift;FST;SND;EXP;INT_POW_1] THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO;INT_MUL_RZERO;INT_ADD_LID;INT_MUL_LID;INT_SUB_REFL;INT_SUB_LZERO;INT_DIVIDES_0;INT_DIVIDES_RNEG];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o C MATCH_MP (ASSUME `(&2:int) divides a`)) THEN
  MP_TAC(ISPEC `pell_quadratic_lift a r` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `b:int` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[FST;SND;pell_quadratic_lift;EXP;ARITH_RULE `2*n=n*2`;GSYM INT_POW_POW] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`;`(&2:int) pow (2 EXP r)`;`x:int`;`b:int`] PELL_QUADRATIC_LIFT_DOUBLE) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&2:int) divides (&2:int) pow (2 EXP r)` ASSUME_TAC THENL
   [SIMP_TAC[INT_2_DIVIDES_POW;EXP_EQ_0;INT_DIVIDES_REFL;ARITH];ALL_TAC] THEN
  ASM_MESON_TAC[INT_DIVIDES_TRANS;INTEGER_RULE `!m u x:int. m divides (u-x) /\ m divides x ==> m divides u`]);;

let PELL_QUADRATIC_LIFT_BRANCH = prove
 (`!a x s k r. (&2:int) divides a /\ k <= 2 EXP r /\ (&2:int) divides x-s /\ (&2:int) pow k divides x*(x+ &1)-a ==>
   let e=FST(pell_quadratic_lift a r) in (&2:int) pow k divides x-(if (&2:int) divides s then e else -- &1-e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`a:int`;`r:num`] PELL_QUADRATIC_LIFT_PRECISION) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `e=FST(pell_quadratic_lift a r)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) pow k divides e*(e+ &1)-a` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_POW_LE_IMP;INT_DIVIDES_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `(&2:int) pow k divides x*(x+ &1)-e*(e+ &1)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[INT_RING `x*(x+ &1)-e*(e+ &1):int=(x*(x+ &1)-a)-(e*(e+ &1)-a)`] THEN
    ASM_SIMP_TAC[INT_DIVIDES_SUB];ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC PELL_DYADIC_ROOT_SEPARATION THEN
  ASM_REWRITE_TAC[INT_RING `(-- &1-e)*(-- &1-e+ &1):int=e*(e+ &1)`] THEN
  UNDISCH_TAC `(&2:int) divides x-s` THEN
  ASM_REWRITE_TAC[INT_2_DIVIDES_SUB;GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_MESON_TAC[INT_REM_EQ_0]);;

let PELL_CONSECUTIVE_DYADIC_ROOT_RECOVERY = prove
 (`!c n k r. k<=2 EXP r ==> let u=FST(pell_consecutive c n) in let y=SND(pell_consecutive c n) in
   let e=FST(pell_quadratic_lift (c*(c+ &1)*y pow 2) r) in
   (&2:int) pow k divides u-(if (&2:int) divides c*y then e else -- &1-e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF] PELL_QUADRATIC_LIFT_BRANCH) THEN
  ASM_REWRITE_TAC[PELL_CONSECUTIVE_BRANCH_PARITY;PELL_CONSECUTIVE_PRODUCT_NORM;INT_SUB_REFL;INT_DIVIDES_0] THEN
  REWRITE_TAC[INT_2_DIVIDES_MUL;INT_2_DIVIDES_ADD] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN CONV_TAC TAUT);;

let PELL_CONSECUTIVE_LOWER_FIBER = prove
 (`!c y n k. let u=FST(pell_consecutive c n) in let v=SND(pell_consecutive c n) in
   ((?j. j<2 EXP (SUC k) /\ (&2:int) pow (SUC k) divides u-FST(pell_consecutive c j) /\
     (&2:int) pow (SUC k) divides y-SND(pell_consecutive c j)) <=>
    &2 divides c*(y-v) /\ (&2:int) pow (SUC k) divides c*(c+ &1)*(y pow 2-v pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;PELL_CONSECUTIVE_DYADIC_ORBIT;PELL_CONSECUTIVE_PRODUCT_NORM;
    INT_RING `c*(c+ &1)*v pow 2-c*(c+ &1)*(y:int) pow 2= --(c*(c+ &1)*(y pow 2-v pow 2))`;INT_DIVIDES_RNEG] THEN
  MP_TAC(SPECL [`c:int`;`n:num`] PELL_CONSECUTIVE_BRANCH_PARITY) THEN
  ABBREV_TAC `u=FST(pell_consecutive c n)` THEN ABBREV_TAC `v=SND(pell_consecutive c n)` THEN
  REWRITE_TAC[INT_2_DIVIDES_SUB;INT_2_DIVIDES_MUL] THEN CONV_TAC TAUT);;

let pell_square_half = prove
 (`!P Q y:int. (&4*P) divides y pow 2- &4*Q <=> ?w. y= &2*w /\ P divides w pow 2-Q`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `(&2:int) divides y` MP_TAC THENL
     [SUBGOAL_THEN `(&2:int) divides y pow 2- &4*Q` MP_TAC THENL
       [MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&4*P:int` THEN
        ASM_REWRITE_TAC[INT_2_DIVIDES_MUL;GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
        REWRITE_TAC[INT_2_DIVIDES_SUB;INT_2_DIVIDES_MUL;INT_2_DIVIDES_POW;GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[ARITH_RULE `~(2=0)`] THEN CONV_TAC TAUT];
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `w:int`) THEN EXISTS_TAC `w:int` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(&4*P) divides y pow 2- &4*Q` THEN ASM_REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_TAC `h:int`) THEN EXISTS_TAC `h:int` THEN ASM_INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `w:int` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `h:int`) THEN EXISTS_TAC `h:int` THEN ASM_INT_ARITH_TAC]);;

let PELL_DYADIC_SQUARE_DESCENT = prove
 (`!M T e y. ((&4:int) pow e*M) divides y pow 2- &4 pow e*T <=>
   ?z. y= &2 pow e*z /\ M divides z pow 2-T`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[INT_POW;INT_MUL_LID] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_POW;GSYM INT_MUL_ASSOC;pell_square_half] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:int` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `z:int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC) THEN EXISTS_TAC `(&2:int) pow e*z` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:int` THEN ASM_REWRITE_TAC[]]);;

let PELL_DYADIC_ODD_SQUARE_FIBER = prove
 (`!b y k. let R= &2*b+ &1 in (&4*(&2:int) pow k) divides y pow 2-R pow 2 <=>
     (&2*(&2:int) pow k) divides y-R \/ (&2*(&2:int) pow k) divides y+R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `~((&2:int) divides y)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(&2:int) divides y pow 2-(&2*b+ &1) pow 2` MP_TAC THENL
       [MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&4*(&2:int) pow k` THEN
        ASM_REWRITE_TAC[INT_2_DIVIDES_MUL;GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
        REWRITE_TAC[INT_2_DIVIDES_SUB;INT_2_DIVIDES_POW;INT_2_DIVIDES_ADD;INT_2_DIVIDES_MUL;GSYM INT_REM_EQ_0] THEN
        CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[ARITH_RULE `~(2=0)`] THEN CONV_TAC TAUT];ALL_TAC] THEN
    SUBGOAL_THEN `?w:int. y= &2*w+ &1` (X_CHOOSE_THEN `w:int` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `y div &2` THEN MP_TAC(SPECL [`y:int`;`&2:int`] INT_DIVISION) THEN
      MP_TAC(SPEC `y:int` (CONJUNCT2 INT_REM_2_DIVIDES)) THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;ALL_TAC] THEN
    SUBGOAL_THEN `(&2:int) pow k divides w*(w+ &1)-b*(b+ &1)` ASSUME_TAC THENL
     [UNDISCH_TAC `(&4*(&2:int) pow k) divides (&2*w+ &1) pow 2-(&2*b+ &1) pow 2` THEN
      REWRITE_TAC[INT_RING `(&2*w+ &1) pow 2-(&2*b+ &1) pow 2= &4*(w*(w+ &1)-b*(b+ &1)):int`] THEN
      SIMP_TAC[INT_DIVIDES_LMUL2_EQ;INT_ARITH `~(&4:int = &0)`];ALL_TAC] THEN
    ASM_CASES_TAC `(&2:int) divides w-b` THENL
     [DISJ1_TAC THEN MP_TAC(SPECL [`k:num`;`w:int`;`b:int`] PELL_DYADIC_ROOT_SEPARATION) THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN MP_TAC(SPECL [`k:num`;`w:int`;`-- &1-b:int`] PELL_DYADIC_ROOT_SEPARATION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[INT_RING `(-- &1-b)*(-- &1-b+ &1):int=b*(b+ &1)`] THEN
        UNDISCH_TAC `~((&2:int) divides w-b)` THEN REWRITE_TAC[INT_2_DIVIDES_SUB;GSYM INT_REM_EQ_0] THEN
        CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[ARITH_RULE `~(2=0)`] THEN CONV_TAC TAUT;ALL_TAC]] THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN EXISTS_TAC `j:int` THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THENL
     [EXISTS_TAC `j*((&2*b+ &1)+(&2:int) pow k*j)`;EXISTS_TAC `j*(--(&2*b+ &1)+(&2:int) pow k*j)`] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING]);;

let PELL_DYADIC_SQUARE_LIFT_FIBER = prove
 (`!a y k r. (&2:int) divides a /\ k<=2 EXP r ==> let R= &2*FST(pell_quadratic_lift a r)+ &1 in
   (&4*(&2:int) pow k) divides y pow 2-(&4*a+ &1) <=>
   (&2*(&2:int) pow k) divides y-R \/ (&2*(&2:int) pow k) divides y+R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MP_TAC(SPECL [`a:int`;`r:num`] PELL_QUADRATIC_LIFT_PRECISION) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ABBREV_TAC `e=FST(pell_quadratic_lift a r)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) pow k divides e*(e+ &1)-a` MP_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_POW_LE_IMP;INT_DIVIDES_TRANS];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:int` o REWRITE_RULE[int_divides]) THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[LET_DEF;LET_END_DEF] PELL_DYADIC_ODD_SQUARE_FIBER);int_divides] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THENL [EXISTS_TAC `j-h:int`;EXISTS_TAC `j+h:int`] THEN
  ASM_INT_ARITH_TAC);;

let PELL_DYADIC_SQUARE_ZERO_FIBER = prove
 (`!y e. ((&4:int) pow e divides y pow 2 <=> (&2:int) pow e divides y) /\
   ((&4:int) pow e* &2 divides y pow 2 <=> (&2:int) pow e* &2 divides y)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&1:int`;`&0:int`;`e:num`;`y:int`] PELL_DYADIC_SQUARE_DESCENT) THEN
    REWRITE_TAC[INT_MUL_RID;INT_MUL_RZERO;INT_SUB_RZERO;INT_DIVIDES_1;int_divides];
    MP_TAC(SPECL [`&2:int`;`&0:int`;`e:num`;`y:int`] PELL_DYADIC_SQUARE_DESCENT) THEN
    REWRITE_TAC[INT_MUL_RZERO;INT_SUB_RZERO;INT_2_DIVIDES_POW;ARITH_RULE `~(2=0)`] THEN
    ABBREV_TAC `P=(&2:int) pow e` THEN
    SUBGOAL_THEN `(?z:int. y=P*z /\ &2 divides z) <=> (P* &2) divides y` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[int_divides;GSYM INT_MUL_ASSOC] THEN MESON_TAC[]]);;

let PELL_DYADIC_ODD_SQUARE_EXISTENCE = prove
 (`!T k. (?w:int. (&8*(&2:int) pow k) divides (&2*w+ &1) pow 2-T) <=> &8 divides T- &1`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_THEN `w:int` (X_CHOOSE_TAC `j:int`)) THEN
    SUBGOAL_THEN `(&2:int) divides w*(w+ &1)` MP_TAC THENL
     [REWRITE_TAC[INT_2_DIVIDES_MUL;INT_2_DIVIDES_ADD;GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN CONV_TAC TAUT;ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `v:int`) THEN
    EXISTS_TAC `v-(&2:int) pow k*j` THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
    MP_TAC(SPECL [`&2*a:int`;`SUC k`] PELL_QUADRATIC_LIFT_PRECISION) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;INT_DIVIDES_RMUL;INT_DIVIDES_REFL] THEN
    ANTS_TAC THENL [REWRITE_TAC[int_divides] THEN EXISTS_TAC `a:int` THEN REFL_TAC;ALL_TAC] THEN
    ABBREV_TAC `e=FST(pell_quadratic_lift (&2*a) (SUC k))` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&2:int) pow (SUC k) divides e*(e+ &1)- &2*a` MP_TAC THENL
     [ASM_MESON_TAC[INT_DIVIDES_POW_LE_IMP;INT_DIVIDES_TRANS;LT_POW2_REFL;LT_IMP_LE];ALL_TAC] THEN
    REWRITE_TAC[int_divides;INT_POW] THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
    MAP_EVERY EXISTS_TAC [`e:int`;`j:int`] THEN ASM_INT_ARITH_TAC]);;

let PELL_WEIGHTED_SQUARE_REDUCTION = prove
 (`!g M d i X y:int. M divides d*i- &1 ==>
   ((g*M) divides g*d*y pow 2-X <=> ?U. X=g*U /\ M divides y pow 2-i*U)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `h:int`) THEN EXISTS_TAC `d*y pow 2-M*h:int` THEN CONJ_TAC THENL
     [ASM_INT_ARITH_TAC; EXISTS_TAC `i*h-b*y pow 2` THEN UNDISCH_TAC `d*i- &1=M*b:int` THEN CONV_TAC INT_RING];
    DISCH_THEN(X_CHOOSE_THEN `U:int` (CONJUNCTS_THEN2 SUBST1_TAC (X_CHOOSE_TAC `j:int`))) THEN
    EXISTS_TAC `d*j+b*U:int` THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING]);;

let PELL_CONSECUTIVE_PRODUCT_SUBTRACT = prove
 (`!c m n. let a=pell_consecutive c m in let b=pell_consecutive c (m+n) in
     FST(pell_consecutive c n)=FST b+FST a+ &2*FST b*FST a- &2*c*(c+ &1)*SND b*SND a /\
     SND(pell_consecutive c n)=(&2*FST a+ &1)*SND b-(&2*FST b+ &1)*SND a`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`m:num`] PELL_CONSECUTIVE_PRODUCT_NORM) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;PELL_CONSECUTIVE_PRODUCT_ADD] THEN
  SPEC_TAC(`pell_consecutive c m`,`p:int#int`) THEN SPEC_TAC(`pell_consecutive c n`,`q:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_join;FST;SND] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let PELL_CONSECUTIVE_REFLECTED_RETURN = prove
 (`!c m n k. (&2:int) pow k divides &m+ &n ==>
   (&2:int) pow k divides FST(pell_consecutive c n)-FST(pell_consecutive c m) /\
   (&2:int) pow k divides SND(pell_consecutive c n)+SND(pell_consecutive c m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_ADD] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:int`;`k:num`;`m+n:num`] PELL_CONSECUTIVE_DYADIC_RETURN_IFF) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[int_divides] THEN DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:int`) (X_CHOOSE_TAC `q:int`)) THEN
  MP_TAC(SPECL [`c:int`;`m:num`;`n:num`] PELL_CONSECUTIVE_PRODUCT_SUBTRACT) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN REWRITE_TAC[int_divides] THEN CONJ_TAC THENL
   [EXISTS_TAC `(&1+ &2*FST(pell_consecutive c m))*p- &2*c*(c+ &1)*q*SND(pell_consecutive c m)`;
    EXISTS_TAC `(&2*FST(pell_consecutive c m)+ &1)*q- &2*p*SND(pell_consecutive c m)`] THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING);;

let PELL_CONSECUTIVE_MULTIPLIER_DIFFERENCE = prove
 (`!c n m k. (&2:int) pow k divides SND(pell_consecutive c n)-SND(pell_consecutive c m) <=> (&2:int) pow k divides &n- &m`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!a b. a<=b ==> ((&2:int) pow k divides SND(pell_consecutive c b)-SND(pell_consecutive c a) <=> (&2:int) pow k divides &b- &a)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `h:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD;INT_ARITH `(a+h)-a:int=h`;PELL_CONSECUTIVE_MULTIPLIER_ISOMETRY];ALL_TAC] THEN
  ASM_CASES_TAC `m:num <= n` THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `n:num <= m` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  ONCE_REWRITE_TAC[INT_ARITH `x-y:int= --(y-x)`] THEN REWRITE_TAC[INT_DIVIDES_RNEG] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let PELL_CONSECUTIVE_MULTIPLIER_REFLECTION = prove
 (`!c n m k. (&2:int) pow k divides SND(pell_consecutive c n)+SND(pell_consecutive c m) <=> (&2:int) pow k divides &n+ &m`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ABBREV_TAC `p=(2 EXP k-1)*m` THEN
    SUBGOAL_THEN `(&2:int) pow k divides &m+ &p` ASSUME_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `&m:int` THEN EXPAND_TAC "p" THEN
      REWRITE_TAC[INT_OF_NUM_ADD;INT_OF_NUM_POW;INT_OF_NUM_MUL;INT_OF_NUM_EQ] THEN
      MP_TAC(SPEC `k:num` LT_POW2_REFL) THEN DISCH_TAC THEN
      SUBGOAL_THEN `2 EXP k=(2 EXP k-1)+1` (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
       [ASM_ARITH_TAC;REWRITE_TAC[RIGHT_ADD_DISTRIB;MULT_CLAUSES;ADD_SYM]];ALL_TAC] THEN
    MP_TAC(SPECL [`c:int`;`m:num`;`p:num`;`k:num`] PELL_CONSECUTIVE_REFLECTED_RETURN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&2:int) pow k divides &n- &p` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(SPECL [`c:int`;`n:num`;`p:num`;`k:num`] PELL_CONSECUTIVE_MULTIPLIER_DIFFERENCE)] THEN
      ASM_MESON_TAC[INTEGER_RULE `!d x y z:int. d divides (x+z) /\ d divides (y+z) ==> d divides (x-y)`];ALL_TAC] THEN
    ASM_MESON_TAC[INTEGER_RULE `!d x y z:int. d divides (x-z) /\ d divides (y+z) ==> d divides (x+y)`];
    DISCH_TAC THEN MP_TAC(SPECL [`c:int`;`m:num`;`n:num`;`k:num`] PELL_CONSECUTIVE_REFLECTED_RETURN) THEN
    ASM_MESON_TAC[INT_ADD_SYM]]);;

let pell_consecutive_phase = new_recursive_definition num_RECURSION
 `(pell_consecutive_phase c y 0=0) /\ (pell_consecutive_phase c y (SUC k)=
   let a=pell_consecutive_phase c y k in if (&2:int) pow (SUC k) divides y-SND(pell_consecutive c a) then a else a+2 EXP k)`;;

let PELL_CONSECUTIVE_PHASE_DECODE = prove
 (`!c y k. pell_consecutive_phase c y k<2 EXP k /\ (&2:int) pow k divides y-SND(pell_consecutive c (pell_consecutive_phase c y k))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[pell_consecutive_phase;EXP;INT_POW;ARITH_RULE `0<1`;INT_DIVIDES_1];ALL_TAC] THEN
  REWRITE_TAC[pell_consecutive_phase;LET_DEF;LET_END_DEF] THEN ABBREV_TAC `a=pell_consecutive_phase c y k` THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `q:int` o REWRITE_RULE[int_divides])) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[EXP] THENL [ASM_ARITH_TAC;ALL_TAC] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`c:int`;`a:num`;`k:num`;`0`] PELL_CONSECUTIVE_MULTIPLIER_SHIFT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;MULT_CLAUSES;ADD_CLAUSES] THEN DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN
  MP_TAC(SPECL [`q:int`;`&2:int`] INT_DIVISION) THEN CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `q rem &2 = &1` ASSUME_TAC THENL
   [ASM_CASES_TAC `q rem &2 = &0` THENL [ALL_TAC;ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN `(&2:int) pow (SUC k) divides y-SND(pell_consecutive c a)` MP_TAC THENL [ALL_TAC;ASM_MESON_TAC[]] THEN
    REWRITE_TAC[INT_POW;int_divides] THEN EXISTS_TAC `q div &2` THEN
    MATCH_MP_TAC(INT_RING `!q:int. y-v=M*q /\ q= &2*j ==> y-v=(&2*M)*j`) THEN
    EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[INT_POW;int_divides] THEN EXISTS_TAC `q div &2-z` THEN
  MATCH_MP_TAC(INT_RING `!v q:int. y-v=M*q /\ w-v=M*(&2*z+ &1) /\ q= &2*j+ &1 ==> y-w=(&2*M)*(j-z)`) THEN
  MAP_EVERY EXISTS_TAC [`SND(pell_consecutive c a)`;`q:int`] THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let PELL_CONSECUTIVE_SIGNED_PHASE_CLASS = prove
 (`!c y n k. let a=pell_consecutive_phase c y k in
   ((&2:int) pow k divides SND(pell_consecutive c n)-y <=> (&2:int) pow k divides &n- &a) /\
   ((&2:int) pow k divides SND(pell_consecutive c n)+y <=> (&2:int) pow k divides &n+ &a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN MP_TAC(SPECL [`c:int`;`y:int`;`k:num`] PELL_CONSECUTIVE_PHASE_DECODE) THEN
  ABBREV_TAC `a=pell_consecutive_phase c y k` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:int`;`n:num`;`a:num`;`k:num`] PELL_CONSECUTIVE_MULTIPLIER_DIFFERENCE) THEN
  MP_TAC(SPECL [`c:int`;`n:num`;`a:num`;`k:num`] PELL_CONSECUTIVE_MULTIPLIER_REFLECTION) THEN
  ASM_MESON_TAC[INTEGER_RULE `!M x y v:int. M divides (y-v) ==> (M divides (x-y) <=> M divides (x-v)) /\ (M divides (x+y) <=> M divides (x+v))`]);;

let PELL_RESIDUE_PAIR_FIRST_HIT = prove
 (`!S t a b:int. &0<S ==> let f=t+min ((a-t) rem S) ((b-t) rem S) in
   t<=f /\ (S divides f-a \/ S divides f-b) /\
   (!j. t<=j ==> (S divides j-a \/ S divides j-b) ==> f<=j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `!x:int. S divides (t+(x-t) rem S)-x` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[int_divides] THEN EXISTS_TAC `--((x-t) div S):int` THEN
    MP_TAC(SPECL [`x-t:int`;`S:int`] INT_DIVISION) THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `!x j:int. t<=j /\ S divides j-x ==> (x-t) rem S<=j-t` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `(x-t) rem S=(j-t) rem S` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ;int_congruent] THEN UNDISCH_TAC `S divides j-x:int` THEN
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `q:int`) THEN EXISTS_TAC `--q:int` THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[INT_REM_LE_EQ] THEN ASM_INT_ARITH_TAC];ALL_TAC] THEN
  MP_TAC(SPECL [`a-t:int`;`S:int`] INT_REM_POS) THEN MP_TAC(SPECL [`b-t:int`;`S:int`] INT_REM_POS) THEN
  ASM_SIMP_TAC[INT_ARITH `(&0:int)<s ==> ~(s= &0)`] THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;REWRITE_TAC[INT_MIN] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC(INT_ARITH
     `!u v t j:int. u<=j-t \/ v<=j-t ==> t+min u v<=j`) THEN ASM_MESON_TAC[]]);;

let pell_lower_window = new_definition
 `pell_lower_window c M m h <=>
   M divides FST(pell_consecutive c (m+h))-FST(pell_consecutive c m) /\
   M divides FST(pell_consecutive c (SUC(m+h)))-FST(pell_consecutive c (SUC m))`;;

let PELL_CONSECUTIVE_LOWER_RECURRENCE = prove
 (`!c n. FST(pell_consecutive c (SUC(SUC n)))+FST(pell_consecutive c n)=
  &2*(&2*c+ &1)*FST(pell_consecutive c (SUC n))+ &2*c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pell_consecutive] THEN
  SPEC_TAC(`pell_consecutive c n`,`p:int#int`) THEN REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;FST;SND] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_RING);;

let pell_lower_shift_rule = INTEGER_RULE
 `!M t a b d:int. d+a=t*b ==> ((M divides b /\ M divides d) <=> M divides a /\ M divides b)`;;

let PELL_CONSECUTIVE_LOWER_WINDOW_SHIFT = prove
 (`!c M h m. pell_lower_window c M m h <=> pell_lower_window c M 0 h`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN REWRITE_TAC[pell_lower_window;ADD_CLAUSES] THEN
  MATCH_MP_TAC pell_lower_shift_rule THEN EXISTS_TAC `&2*(&2*c+ &1):int` THEN
  MP_TAC(SPECL [`c:int`;`m+h:num`] PELL_CONSECUTIVE_LOWER_RECURRENCE) THEN
  MP_TAC(SPECL [`c:int`;`m:num`] PELL_CONSECUTIVE_LOWER_RECURRENCE) THEN CONV_TAC INT_RING);;

let PELL_CONSECUTIVE_LOWER_WINDOW_ORIGIN = prove
 (`!c M h. pell_lower_window c M 0 h <=>
    M divides FST(pell_consecutive c h) /\ M divides (&2*c*(c+ &1))*SND(pell_consecutive c h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pell_lower_window;ADD_CLAUSES;pell_consecutive] THEN
  SPEC_TAC(`pell_consecutive c h`,`p:int#int`) THEN REWRITE_TAC[FORALL_PAIR_THM;pell_consecutive_step;FST;SND] THEN
  REPEAT GEN_TAC THEN INTEGER_TAC);;

let PELL_DYADIC_ODD_FACTOR_CANCEL = prove
 (`!k x a. (&2:int) pow k divides x*(&2*a+ &1) <=> (&2:int) pow k divides x`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [DISCH_TAC;MESON_TAC[INT_DIVIDES_RMUL]] THEN
  MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `&2*a+ &1:int` THEN
  CONJ_TAC THENL [ONCE_REWRITE_TAC[INT_MUL_SYM] THEN ASM_REWRITE_TAC[]; REWRITE_TAC[INT_COPRIME_LPOW] THEN DISJ1_TAC THEN REWRITE_TAC[int_coprime] THEN MAP_EVERY EXISTS_TAC [`--a:int`;`&1:int`] THEN CONV_TAC INT_RING]);;

let PELL_CONSECUTIVE_WEIGHTED_MULTIPLIER = prove
 (`!c w k n. (&2:int) pow k divides w*SND(pell_consecutive c n) <=> (&2:int) pow k divides w* &n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n=0` THENL [ASM_REWRITE_TAC[pell_consecutive;SND];ALL_TAC] THEN
  MP_TAC(SPEC `n:num` EVEN_ODD_DECOMPOSITION) THEN ASM_REWRITE_TAC[ODD_EXISTS;ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (X_CHOOSE_TAC `t:num`) ASSUME_TAC))) THEN
  MP_TAC(SPECL [`c:int`;`e:num`;`t:num`] PELL_CONSECUTIVE_MULTIPLIER_TWOS) THEN
  DISCH_THEN(X_CHOOSE_TAC `z:int`) THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL;GSYM INT_OF_NUM_POW;GSYM INT_OF_NUM_ADD;INT_MUL_ASSOC;PELL_DYADIC_ODD_FACTOR_CANCEL]);;

let PELL_CONSECUTIVE_LOWER_EVEN_WINDOW = prove
 (`!c k s. pell_lower_window c ((&2:int) pow k) 0 (2*s) <=> (&2:int) pow k divides (&4*c*(c+ &1))* &s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PELL_CONSECUTIVE_LOWER_WINDOW_ORIGIN;MULT_2;pell_double_x;pell_double_y] THEN
  MP_TAC(SPECL [`c:int`;`s:num`] PELL_CONSECUTIVE_PRODUCT_NORM) THEN
  ABBREV_TAC `u=FST(pell_consecutive c s)` THEN ABBREV_TAC `v=SND(pell_consecutive c s)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&4*(u*(u+ &1))=((&4*c*(c+ &1))*v)*v` SUBST1_TAC THENL
   [FIRST_X_ASSUM MP_TAC THEN CONV_TAC INT_RING;ALL_TAC] THEN
  REWRITE_TAC[INT_RING `(&2*c*(c+ &1))*(&2*(&2*u+ &1)*v)=((&4*c*(c+ &1))*v)*(&2*u+ &1)`;PELL_DYADIC_ODD_FACTOR_CANCEL] THEN
  MP_TAC(SPECL [`c:int`;`&4*c*(c+ &1):int`;`k:num`;`s:num`] PELL_CONSECUTIVE_WEIGHTED_MULTIPLIER) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[INT_DIVIDES_RMUL]);;

let PELL_CONSECUTIVE_LOWER_WINDOW_PERIOD = prove
 (`!c k m h. pell_lower_window c ((&2:int) pow k) m h <=>
   ((&2:int) pow k divides c) \/ (&2 divides &h /\ (&2:int) pow k divides (&2*c*(c+ &1))* &h)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[PELL_CONSECUTIVE_LOWER_WINDOW_SHIFT] THEN
  DISJ_CASES_TAC(SPEC `h:num` EVEN_OR_ODD) THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EVEN_EXISTS]) THEN DISCH_THEN(X_CHOOSE_THEN `s:num` SUBST1_TAC) THEN
    REWRITE_TAC[PELL_CONSECUTIVE_LOWER_EVEN_WINDOW;GSYM INT_OF_NUM_MUL;
      INT_RING `(&2*c*(c+ &1))* &2*s=(&4*c*(c+ &1))*s`;
      INTEGER_RULE `!s:int. &2 divides &2*s`] THEN
    MESON_TAC[INTEGER_RULE `!N c s:int. N divides c ==> N divides (&4*c*(c+ &1))*s`];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ODD_EXISTS;ADD1]) THEN DISCH_THEN(X_CHOOSE_THEN `s:num` SUBST1_TAC) THEN
    REWRITE_TAC[PELL_CONSECUTIVE_LOWER_WINDOW_ORIGIN] THEN MP_TAC(SPECL [`c:int`;`s:num`] PELL_CONSECUTIVE_ODD_DYADIC_FACTORS) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[INT_RING `c*(&2*a+ &1) pow 2=(c*(&2*a+ &1))*(&2*a+ &1)`;PELL_DYADIC_ODD_FACTOR_CANCEL;GSYM INT_OF_NUM_ADD;GSYM INT_OF_NUM_MUL] THEN
    SUBGOAL_THEN `~((&2:int) divides &2* &s+ &1)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[INT_2_DIVIDES_ADD;INT_2_DIVIDES_MUL;INT_DIVIDES_REFL;GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
      MESON_TAC[INTEGER_RULE `!N c v:int. N divides c ==> N divides (&2*c*(c+ &1))*v`]]]);;

let PELL_CONSECUTIVE_SCALED_DIVISOR = prove
 (`!n w s:int. &0<n ==> &0<n div gcd(n,w) /\
    (n divides w*s <=> n div gcd(n,w) divides s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`n:int`;`w:int`] INT_GCD_COPRIME_EXISTS) THEN
  MP_TAC(SPECL [`n:int`;`w:int`] INT_GCD_POS) THEN
  MP_TAC(SPECL [`n:int`;`w:int`] INT_GCD_EQ_0) THEN
  ABBREV_TAC `g=gcd(n,w):int` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0<g /\ ~(g= &0)` STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `&0<a` ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int`;`g:int`] INT_MUL_POS_LT) THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `n=a*g:int`;ASSUME `w=b*g:int`] THEN
  SUBGOAL_THEN `(b*g)*s=(b*s)*g:int` SUBST1_TAC THENL [CONV_TAC INT_RING;ALL_TAC] THEN
  SIMP_TAC[ASSUME `~(g= &0)`;ASSUME `&0<a`;INT_DIV_MUL;INT_DIVIDES_RMUL2_EQ] THEN
  ASM_MESON_TAC[INT_COPRIME_DIVPROD;INT_DIVIDES_LMUL]);;

let pell_lower_trace_period = new_definition
 `pell_lower_trace_period c k =
   if (&2:int) pow k divides c then &1 else &2*((&2 pow k) div gcd(&2 pow k,&4*c*(c+ &1)))`;;

let pell_half_window_divides = prove
 (`!n b q h:int. (!s. n divides b*(&2*s) <=> q divides s) ==>
     ((&2 divides h /\ n divides b*h) <=> (&2*q) divides h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[int_divides]) ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_TAC `s:int`) THEN SUBGOAL_THEN `q divides s` ASSUME_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[INT_DIVIDES_MUL_L]];
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
    SUBGOAL_THEN `h= &2*(q*j)` ASSUME_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[];REWRITE_TAC[GSYM int_divides] THEN ASM_MESON_TAC[INT_DIVIDES_RMUL;INT_DIVIDES_REFL]]]);;

let pell_modulus_positive = prove
 (`!k. &0 < (&2:int) pow k`, SIMP_TAC[INT_POW_LT;INT_ARITH `&0:int< &2`]);;

let PELL_CONSECUTIVE_LOWER_WINDOW_EXACT_PERIOD = prove
 (`!c k m h. pell_lower_window c ((&2:int) pow k) m h <=> pell_lower_trace_period c k divides &h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PELL_CONSECUTIVE_LOWER_WINDOW_PERIOD;pell_lower_trace_period] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_DIVIDES_1] THEN MATCH_MP_TAC pell_half_window_divides THEN
  GEN_TAC THEN REWRITE_TAC[INT_RING `(&2*c*(c+ &1))*(&2*s)=(&4*c*(c+ &1))*s`] THEN
  MESON_TAC[PELL_CONSECUTIVE_SCALED_DIVISOR;pell_modulus_positive]);;

let PELL_CONSECUTIVE_LOWER_WINDOW_LEAST_RETURN = prove
 (`!c k m. &0<pell_lower_trace_period c k /\
     pell_lower_window c ((&2:int) pow k) m (num_of_int(pell_lower_trace_period c k)) /\
     (!h. 0<h /\ pell_lower_window c ((&2:int) pow k) m h ==> pell_lower_trace_period c k <= &h)`,
  REPEAT GEN_TAC THEN SUBGOAL_THEN `&0<pell_lower_trace_period c k` ASSUME_TAC THENL
   [REWRITE_TAC[pell_lower_trace_period] THEN COND_CASES_TAC THENL [INT_ARITH_TAC;ALL_TAC] THEN
    MP_TAC(SPECL [`(&2:int) pow k`;`&4*c*(c+ &1):int`;`&0:int`] PELL_CONSECUTIVE_SCALED_DIVISOR) THEN
    REWRITE_TAC[pell_modulus_positive] THEN INT_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[PELL_CONSECUTIVE_LOWER_WINDOW_EXACT_PERIOD;INT_OF_NUM_OF_INT;INT_LT_IMP_LE;INT_DIVIDES_REFL] THEN
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`pell_lower_trace_period c k`;`&h:int`] INT_DIVIDES_LE) THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT]) THEN ASM_INT_ARITH_TAC);;

let PELL_CONSECUTIVE_LOWER_WINDOW_LIFT = prove
 (`!c k m h. (pell_lower_window c ((&2:int) pow SUC k) m h ==> pell_lower_window c (&2 pow k) m h) /\
    (pell_lower_window c (&2 pow k) m h ==> pell_lower_window c (&2 pow SUC k) m (2*h))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[pell_lower_window;INT_POW] THEN MESON_TAC[INT_DIVIDES_LMUL2];
    REWRITE_TAC[PELL_CONSECUTIVE_LOWER_WINDOW_PERIOD;INT_POW;GSYM INT_OF_NUM_MUL;
      INTEGER_RULE `!s:int. &2 divides &2*s`] THEN
    MESON_TAC[INTEGER_RULE `!N c s:int. N divides c ==> (&2*N) divides (&2*c*(c+ &1))*(&2*s)`;
      INTEGER_RULE `!N w s:int. N divides w*s ==> (&2*N) divides w*(&2*s)`]]);;

let pell_positive_divisor_double = prove
 (`!p q:int. &0<p /\ &0<q /\ p divides q /\ q<= &2*p ==> q=p \/ q= &2*p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0<x /\ x<= &2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&0:int`;`x:int`;`p:int`] INT_LT_LMUL_EQ) THEN
    MP_TAC(SPECL [`x:int`;`&2:int`;`p:int`] INT_LE_LMUL_EQ) THEN ASM_INT_ARITH_TAC;
    SUBGOAL_THEN `x= &1 \/ x= &2` DISJ_CASES_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC;ALL_TAC] THEN UNDISCH_TAC `q=p*x:int` THEN ASM_REWRITE_TAC[INT_MUL_RID] THEN INT_ARITH_TAC]);;

let PELL_CONSECUTIVE_LOWER_PERIOD_LIFT = prove
 (`!c k. pell_lower_trace_period c (SUC k)=pell_lower_trace_period c k \/
    pell_lower_trace_period c (SUC k)= &2*pell_lower_trace_period c k`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`k:num`;`0`] PELL_CONSECUTIVE_LOWER_WINDOW_LEAST_RETURN) THEN
  MP_TAC(SPECL [`c:int`;`SUC k`;`0`] PELL_CONSECUTIVE_LOWER_WINDOW_LEAST_RETURN) THEN
  ABBREV_TAC `p=pell_lower_trace_period c k` THEN ABBREV_TAC `q=pell_lower_trace_period c (SUC k)` THEN
  STRIP_TAC THEN STRIP_TAC THEN MATCH_MP_TAC pell_positive_divisor_double THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:int`;`k:num`;`0`;`num_of_int q`] PELL_CONSECUTIVE_LOWER_WINDOW_LIFT) THEN
  MP_TAC(SPECL [`c:int`;`k:num`;`0`;`num_of_int p`] PELL_CONSECUTIVE_LOWER_WINDOW_LIFT) THEN
  MP_TAC(SPECL [`c:int`;`k:num`;`0`;`num_of_int q`] PELL_CONSECUTIVE_LOWER_WINDOW_EXACT_PERIOD) THEN
  SUBGOAL_THEN `&(num_of_int p)=p /\ &(num_of_int q)=q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT;INT_LT_IMP_LE];ALL_TAC] THEN
  SUBGOAL_THEN `0<2*num_of_int p` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT;GSYM INT_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  ASM_MESON_TAC[INT_OF_NUM_MUL]);;

let PELL_CONSECUTIVE_LOWER_PERIOD_POWER = prove
 (`!c k. ?r. pell_lower_trace_period c k=(&2:int) pow r`,
  GEN_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[pell_lower_trace_period;INT_POW;INT_DIVIDES_1];
    FIRST_X_ASSUM(X_CHOOSE_TAC `r:num`) THEN MP_TAC(SPECL [`c:int`;`k:num`] PELL_CONSECUTIVE_LOWER_PERIOD_LIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `r:num`;EXISTS_TAC `SUC r`] THEN REWRITE_TAC[INT_POW]]);;

let PELL_CONSECUTIVE_LOWER_POWER_RETURN = prove
 (`!c k j. pell_lower_trace_period c k divides (&2:int) pow SUC j <=>
     (&2:int) pow k divides (&4*c*(c+ &1))* &2 pow j`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`c:int`;`k:num`;`0`;`2*(2 EXP j)`] PELL_CONSECUTIVE_LOWER_WINDOW_EXACT_PERIOD) THEN
  REWRITE_TAC[PELL_CONSECUTIVE_LOWER_EVEN_WINDOW;GSYM INT_OF_NUM_MUL;GSYM INT_OF_NUM_POW;INT_POW] THEN MESON_TAC[]);;

let PELL_CONSECUTIVE_LOWER_PERIOD_ONE = prove
 (`!c k. pell_lower_trace_period c k= &1 <=> (&2:int) pow k divides c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pell_lower_trace_period] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[prove(`!q:int. ~(&2*q= &1)`, GEN_TAC THEN ASM_CASES_TAC `q:int<= &0` THEN ASM_INT_ARITH_TAC)]);;

let PELL_CONSECUTIVE_LOWER_PERIOD_TWO = prove
 (`!c k. pell_lower_trace_period c k= &2 <=>
    ~((&2:int) pow k divides c) /\ (&2:int) pow k divides &4*c*(c+ &1)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`k:num`;`0`] PELL_CONSECUTIVE_LOWER_POWER_RETURN) THEN
  REWRITE_TAC[INT_POW;INT_MUL_RID;GSYM(SPECL [`c:int`;`k:num`] PELL_CONSECUTIVE_LOWER_PERIOD_ONE)] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(CONJUNCT1(SPECL [`c:int`;`k:num`;`0`] PELL_CONSECUTIVE_LOWER_WINDOW_LEAST_RETURN)) THEN
  ABBREV_TAC `p=pell_lower_trace_period c k` THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_DIVIDES_REFL] THEN INT_ARITH_TAC;
    STRIP_TAC THEN MP_TAC(SPECL [`p:int`;`&2:int`] INT_DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

let pell_two_power_order = prove
 (`!a b. ((&2:int) pow a divides &2 pow b) <=> a<=b`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`a:num`;`b:num`;`&0:int`] PELL_DYADIC_ODD_DIVISIBILITY) THEN
  REWRITE_TAC[INT_MUL_RZERO;INT_ADD_LID;INT_MUL_RID]);;

let PELL_CONSECUTIVE_LOWER_PRECISION_PREIMAGE = prove
 (`!c z e j k. &4*c*(c+ &1)=(&2:int) pow e*(&2*z+ &1) ==>
    (pell_lower_trace_period c k= &2 pow SUC(SUC j) <=> k=e+j+1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:int`;`k:num`] PELL_CONSECUTIVE_LOWER_PERIOD_POWER) THEN DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN
  SUBGOAL_THEN `!t. r<=SUC t <=> k<=e+t` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`c:int`;`k:num`;`t:num`] PELL_CONSECUTIVE_LOWER_POWER_RETURN) THEN
    ASM_REWRITE_TAC[pell_two_power_order;INT_RING `(a*(&2*z+ &1))*b:int=(a*b)*(&2*z+ &1)`;GSYM INT_POW_ADD;PELL_DYADIC_ODD_DIVISIBILITY];
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `j:num` th) THEN MP_TAC(SPEC `SUC j` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(&2:int) pow r= &2 pow SUC(SUC j) <=> r=SUC(SUC j)` SUBST1_TAC THENL
     [EQ_TAC THENL [DISCH_TAC;MESON_TAC[]] THEN
      MP_TAC(SPECL [`r:num`;`SUC(SUC j)`] pell_two_power_order) THEN
      MP_TAC(SPECL [`SUC(SUC j)`;`r:num`] pell_two_power_order) THEN
      REWRITE_TAC[ASSUME `(&2:int) pow r= &2 pow SUC(SUC j)`;INT_DIVIDES_REFL] THEN ARITH_TAC;ASM_ARITH_TAC]]);;

let PELL_CONSECUTIVE_LOWER_PRECISION_PLATEAUS = prove
 (`!c x z a e k. c=(&2:int) pow a*(&2*x+ &1) /\ &4*c*(c+ &1)= &2 pow e*(&2*z+ &1) ==>
     (pell_lower_trace_period c k= &1 <=> k<=a) /\
     (pell_lower_trace_period c k= &2 <=> a<k /\ k<=e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PELL_CONSECUTIVE_LOWER_PERIOD_ONE;PELL_CONSECUTIVE_LOWER_PERIOD_TWO] THEN
  ONCE_REWRITE_TAC[ASSUME `&4*c*(c+ &1)=(&2:int) pow e*(&2*z+ &1)`] THEN
  ASM_REWRITE_TAC[PELL_DYADIC_ODD_DIVISIBILITY] THEN ARITH_TAC);;

let PELL_CONSECUTIVE_LOWER_PRECISION_DEGENERATE = prove
 (`!k. pell_lower_trace_period (&0) k= &1 /\ pell_lower_trace_period (-- &1) (SUC k)= &2`,
  GEN_TAC THEN REWRITE_TAC[PELL_CONSECUTIVE_LOWER_PERIOD_ONE;PELL_CONSECUTIVE_LOWER_PERIOD_TWO;
    INT_ADD_LINV;INT_MUL_RZERO;INT_DIVIDES_0] THEN
  MP_TAC(SPECL [`SUC k`;`0`;`-- &1:int`] PELL_DYADIC_ODD_DIVISIBILITY) THEN
  REWRITE_TAC[INT_POW;INT_MUL_LID;ARITH_RULE `~(SUC k<=0)`;INT_ARITH `&2*(-- &1)+ &1 = -- &1:int`]);;

let PELL_SIGNED_DYADIC_FACTOR = prove
 (`!w:int. ~(w= &0) ==> ?e z. w= &2 pow e*(&2*z+ &1)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `n=num_of_int(abs w)` THEN
  SUBGOAL_THEN `&n=abs w` ASSUME_TAC THENL [EXPAND_TAC "n" THEN SIMP_TAC[INT_OF_NUM_OF_INT;INT_ABS_POS];ALL_TAC] THEN
  SUBGOAL_THEN `~(n=0)` ASSUME_TAC THENL [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `n:num` EVEN_ODD_DECOMPOSITION) THEN ASM_REWRITE_TAC[ODD_EXISTS;ADD1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (X_CHOOSE_TAC `t:num`) ASSUME_TAC))) THEN
  SUBGOAL_THEN `abs w=(&2:int) pow e*(&2* &t+ &1)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL;INT_OF_NUM_POW;INT_OF_NUM_ADD] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `e:num` THEN ASM_CASES_TAC `&0<=w` THENL
   [EXISTS_TAC `&t:int` THEN ASM_INT_ARITH_TAC;
    EXISTS_TAC `-- &t- &1:int` THEN REWRITE_TAC[INT_RING `a*(&2*(--t- &1)+ &1)= --(a*(&2*t+ &1)):int`] THEN ASM_INT_ARITH_TAC]);;

let PELL_CONSECUTIVE_LOWER_PERIOD_SPECTRUM = prove
 (`!c p:int. ~(c= &0) /\ ~(c= -- &1) ==>
   ((?k. pell_lower_trace_period c k=p) <=> (?r. p= &2 pow r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [MESON_TAC[PELL_CONSECUTIVE_LOWER_PERIOD_POWER];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
  MP_TAC(SPEC `&4*c*(c+ &1):int` PELL_SIGNED_DYADIC_FACTOR) THEN
  ANTS_TAC THENL [REWRITE_TAC[INT_ENTIRE] THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `z:int` ASSUME_TAC)) THEN
  SUBGOAL_THEN `!k. pell_lower_trace_period c k= &4 <=> k=SUC e` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`c:int`;`z:int`;`e:num`;`0`;`k:num`] PELL_CONSECUTIVE_LOWER_PRECISION_PREIMAGE) THEN
    ASM_REWRITE_TAC[INT_POW;ADD_CLAUSES;GSYM ADD1;INT_REDUCE_CONV `(&2:int)* &2* &1`];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `t:num` SUBST1_TAC) (SPEC `r:num` num_CASES) THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[pell_lower_trace_period;INT_POW;INT_DIVIDES_1];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num` SUBST1_TAC) (SPEC `t:num` num_CASES) THENL
   [EXISTS_TAC `e:num` THEN FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `e:num` th) THEN MP_TAC(SPEC `SUC e` th)) THEN
    MP_TAC(SPECL [`c:int`;`e:num`] PELL_CONSECUTIVE_LOWER_PERIOD_LIFT) THEN REWRITE_TAC[NOT_SUC;INT_POW;INT_MUL_RID] THEN
    REWRITE_TAC[ARITH_RULE `~(e=SUC e)`] THEN INT_ARITH_TAC;
    EXISTS_TAC `e+j+1` THEN ASM_MESON_TAC[PELL_CONSECUTIVE_LOWER_PRECISION_PREIMAGE]]);;

let pell_integer_halves = prove
 (`!c:int. (?t. c= &2*t) \/ (?t. c= &2*t+ &1)`,
  GEN_TAC THEN MP_TAC(SPECL [`c:int`;`&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_ABS_NUM; INT_ARITH `~(&2:int= &0)`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `c rem &2= &0` THENL [DISJ1_TAC;DISJ2_TAC] THEN
  EXISTS_TAC `c div &2:int` THEN ASM_INT_ARITH_TAC);;

let PELL_DYADIC_NEIGHBOR_DIVIDES = prove
 (`!c d. (&2:int) pow d divides c*(c+ &1) <=> &2 pow d divides c \/ &2 pow d divides c+ &1`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN DISJ_CASES_THEN (X_CHOOSE_TAC `t:int`) (SPEC `c:int` pell_integer_halves) THENL
     [DISJ1_TAC THEN MP_TAC(SPECL [`d:num`;`c:int`;`t:int`] PELL_DYADIC_ODD_FACTOR_CANCEL) THEN ASM_MESON_TAC[];
      DISJ2_TAC THEN MP_TAC(SPECL [`d:num`;`c+ &1:int`;`t:int`] PELL_DYADIC_ODD_FACTOR_CANCEL) THEN ASM_MESON_TAC[INT_MUL_SYM]];
    MESON_TAC[INT_DIVIDES_RMUL;INT_DIVIDES_LMUL]]);;

let PELL_CONSECUTIVE_LOWER_PARAMETER_CUT = prove
 (`!c d j. pell_lower_trace_period c (d+j+2) divides (&2:int) pow SUC j <=>
    &2 pow d divides c \/ &2 pow d divides c+ &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PELL_CONSECUTIVE_LOWER_POWER_RETURN;GSYM PELL_DYADIC_NEIGHBOR_DIVIDES] THEN
  SUBGOAL_THEN `(&2:int) pow (d+j+2)=(&4* &2 pow j)* &2 pow d` SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_RING;ALL_TAC] THEN
  SUBGOAL_THEN `(&4*c*(c+ &1))* &2 pow j=(&4* &2 pow j)*(c*(c+ &1)):int` SUBST1_TAC THENL
   [CONV_TAC INT_RING;ALL_TAC] THEN MATCH_MP_TAC INT_DIVIDES_LMUL2_EQ THEN
  MP_TAC(SPEC `j:num` pell_modulus_positive) THEN INT_ARITH_TAC);;

let PELL_CONSECUTIVE_LOWER_PARAMETER_TWO = prove
 (`!c d. pell_lower_trace_period c (d+2)= &2 <=>
    ~((&2:int) pow (d+2) divides c) /\ (&2 pow d divides c \/ &2 pow d divides c+ &1)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`d:num`;`0`] PELL_CONSECUTIVE_LOWER_PARAMETER_CUT) THEN
  REWRITE_TAC[ADD_CLAUSES;PELL_CONSECUTIVE_LOWER_POWER_RETURN;INT_POW;INT_MUL_RID;PELL_CONSECUTIVE_LOWER_PERIOD_TWO] THEN MESON_TAC[]);;

let PELL_CONSECUTIVE_LOWER_PARAMETER_EXACT = prove
 (`!c d j. pell_lower_trace_period c (d+j+3)=(&2:int) pow SUC(SUC j) <=>
     (&2 pow d divides c \/ &2 pow d divides c+ &1) /\
     ~(&2 pow SUC d divides c \/ &2 pow SUC d divides c+ &1)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`d+j+3:num`] PELL_CONSECUTIVE_LOWER_PERIOD_POWER) THEN
  DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN
  MP_TAC(SPECL [`c:int`;`d:num`;`SUC j`] PELL_CONSECUTIVE_LOWER_PARAMETER_CUT) THEN
  MP_TAC(SPECL [`c:int`;`SUC d`;`j:num`] PELL_CONSECUTIVE_LOWER_PARAMETER_CUT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `d+SUC j+2=d+j+3`;ARITH_RULE `SUC d+j+2=d+j+3`;pell_two_power_order] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `(&2:int) pow r= &2 pow SUC(SUC j) <=> r=SUC(SUC j)` SUBST1_TAC THENL
   [EQ_TAC THENL [DISCH_TAC;MESON_TAC[]] THEN
    MP_TAC(SPECL [`r:num`;`SUC(SUC j)`] pell_two_power_order) THEN
    MP_TAC(SPECL [`SUC(SUC j)`;`r:num`] pell_two_power_order) THEN
    REWRITE_TAC[ASSUME `(&2:int) pow r= &2 pow SUC(SUC j)`;INT_DIVIDES_REFL] THEN ARITH_TAC;ARITH_TAC]);;

let PELL_CONSECUTIVE_LOWER_PARAMETER_CAP = prove
 (`!c j. pell_lower_trace_period c (j+3) divides (&2:int) pow SUC j`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:int`;`1`;`j:num`] PELL_CONSECUTIVE_LOWER_PARAMETER_CUT) THEN
  REWRITE_TAC[ARITH_RULE `1+j+2=j+3`;INT_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_TAC `t:int`) (SPEC `c:int` pell_integer_halves) THENL
   [DISJ1_TAC THEN REWRITE_TAC[int_divides] THEN EXISTS_TAC `t:int` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN REWRITE_TAC[int_divides] THEN EXISTS_TAC `t+ &1:int` THEN ASM_INT_ARITH_TAC]);;

let PELL_DYADIC_HALF_CLASS = prove
 (`!x d. ((&2:int) pow d divides x /\ ~(&2 pow SUC d divides x)) <=>
    ?i. x= &2 pow d*(&2*i+ &1)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[int_divides]) ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_TAC `v:int`) THEN DISJ_CASES_THEN (X_CHOOSE_TAC `i:int`) (SPEC `v:int` pell_integer_halves) THENL
     [SUBGOAL_THEN `(&2:int) pow SUC d divides x` MP_TAC THENL
       [REWRITE_TAC[int_divides] THEN EXISTS_TAC `i:int` THEN ASM_REWRITE_TAC[INT_POW] THEN CONV_TAC INT_RING;ASM_REWRITE_TAC[]];
      EXISTS_TAC `i:int` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `i:int` SUBST1_TAC) THEN REWRITE_TAC[PELL_DYADIC_ODD_DIVISIBILITY;LE_REFL;ARITH_RULE `~(SUC d<=d)`]]);;

let PELL_CONSECUTIVE_LOWER_PARAMETER_BLOCKS = prove
 (`!c t j. pell_lower_trace_period c (t+j+4)=(&2:int) pow SUC(SUC j) <=>
    (?i. c= &2 pow SUC t*(&2*i+ &1)) \/ (?i. c+ &1= &2 pow SUC t*(&2*i+ &1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `t+j+4=SUC t+j+3`;PELL_CONSECUTIVE_LOWER_PARAMETER_EXACT;GSYM PELL_DYADIC_HALF_CLASS] THEN
  SUBGOAL_THEN `(&2:int) divides &2 pow SUC t /\ &2 pow SUC t divides &2 pow SUC(SUC t)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_POW] THEN MESON_TAC[INT_DIVIDES_RMUL;INT_DIVIDES_LMUL;INT_DIVIDES_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `~((&2:int) pow SUC t divides c /\ &2 pow SUC t divides c+ &1)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_2_DIVIDES_ADD] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&2:int) divides c /\ &2 divides c+ &1` MP_TAC THENL
     [ASM_MESON_TAC[INT_DIVIDES_TRANS];REWRITE_TAC[INT_2_DIVIDES_ADD;GSYM INT_REM_EQ_0] THEN
      REWRITE_TAC[INT_REDUCE_CONV `(&1:int) rem &2`] THEN INT_ARITH_TAC];
    ASM_MESON_TAC[INT_DIVIDES_TRANS]]);;

let PELL_ADJACENT_BLOCK_INDEX = prove
 (`!h i b q:int. &0<h /\ (b= &0 \/ b= &1) ==>
    (h*(&2*i+ &1)-b) div (&2*h)=i /\
    ((&0<=h*(&2*i+ &1)-b /\ h*(&2*i+ &1)-b<(&2*h)*q) <=> &0<=i /\ i<q)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!v:int. (&2*h)*v<=h*(&2*i+ &1)-b <=> v<=i` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `v:int<=i` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`h:int`;`i-v:int`] INT_LE_MUL);
      MP_TAC(SPECL [`h:int`;`v-i- &1:int`] INT_LE_MUL)] THEN
    ASM_REWRITE_TAC[INT_SUB_LDISTRIB] THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `h-b:int` THEN CONJ_TAC THENL [CONV_TAC INT_RING;ASM_INT_ARITH_TAC];
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `&0:int` th) THEN MP_TAC(SPEC `q:int` th)) THEN INT_ARITH_TAC]);;

let PELL_CONSECUTIVE_LOWER_PARAMETER_ENUMERATION = prove
 (`!c t j. let h=(&2:int) pow SUC t in let p=(&2:int) pow SUC(SUC j) in let i=c div (&2*h) in
   (&0<=c /\ c< &2 pow (t+j+4) /\ pell_lower_trace_period c (t+j+4)=p <=>
    &0<=i /\ i<p /\ (c=h*(&2*i+ &1) \/ c+ &1=h*(&2*i+ &1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;PELL_CONSECUTIVE_LOWER_PARAMETER_BLOCKS] THEN
  SUBGOAL_THEN `(&2:int) pow (t+j+4)=(&2* &2 pow SUC t)* &2 pow SUC(SUC j)` SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_ADD;INT_POW] THEN CONV_TAC INT_RING;ALL_TAC] THEN
  MP_TAC(SPEC `SUC t` pell_modulus_positive) THEN
  ABBREV_TAC `h=(&2:int) pow SUC t` THEN ABBREV_TAC `p=(&2:int) pow SUC(SUC j)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n:int. c=h*(&2*n+ &1) ==> c div (&2*h)=n /\
     ((&0<=c /\ c<(&2*h)*p) <=> &0<=n /\ n<p)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN MP_TAC(SPECL [`h:int`;`n:int`;`&0:int`;`p:int`] PELL_ADJACENT_BLOCK_INDEX) THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO];ALL_TAC] THEN
  SUBGOAL_THEN `!n:int. c+ &1=h*(&2*n+ &1) ==> c div (&2*h)=n /\
     ((&0<=c /\ c<(&2*h)*p) <=> &0<=n /\ n<p)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`h:int`;`n:int`;`&1:int`;`p:int`] PELL_ADJACENT_BLOCK_INDEX) THEN
    SUBGOAL_THEN `h*(&2*n+ &1)- &1=c:int` SUBST1_TAC THENL [ASM_INT_ARITH_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
  ASM_MESON_TAC[]);;
