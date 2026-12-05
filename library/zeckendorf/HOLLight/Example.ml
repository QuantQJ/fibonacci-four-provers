(* Width w permits the indices 2 through w+1. Split the lists by
   whether the largest index is absent or present. *)
let zrows = define
  `(zrows 0 = [ [] ]:(num list)list) /\
   (zrows 1 = [ []; [2] ]) /\
   (zrows (w+2) =
     APPEND (zrows (SUC w)) (MAP (CONS (w+3)) (zrows w)))`;;

let zlegal = new_recursive_definition list_RECURSION
  `(!t:num. zlegal t [] <=> T) /\
   (!t i xs. zlegal t (CONS i xs) <=>
      2 <= i /\ i < t /\ zlegal (i-1) xs)`;;

let ZLEGAL_SMALL = prove
  (`!xs t. t <= 2 ==> (zlegal t xs <=> xs = [])`,
   LIST_INDUCT_TAC THEN REWRITE_TAC[zlegal; NOT_CONS_NIL] THEN ARITH_TAC);;

let ZLEGAL_SPLIT = prove
  (`!w xs. zlegal (w+4) xs <=>
     zlegal (w+3) xs \/ ?ys. zlegal (w+2) ys /\ xs = CONS (w+3) ys`,
   GEN_TAC THEN LIST_INDUCT_TAC THEN
   REWRITE_TAC[zlegal; NOT_CONS_NIL; CONS_11] THEN
   ASM_CASES_TAC `h:num = w+3` THEN
   ASM_REWRITE_TAC[ARITH_RULE `(w+3)-1=w+2`] THEN
   ASM_MESON_TAC[ARITH_RULE `x < w+4 <=> x < w+3 \/ x=w+3`;
                 ARITH_RULE `2<=w+3 /\ w+3<w+4`]);;

let ZROWS_BASE = prove
  (`(!xs. MEM xs (zrows 0) <=> zlegal 2 xs) /\
    (!xs. MEM xs (zrows 1) <=> zlegal 3 xs)`,
   CONJ_TAC THENL
    [SIMP_TAC[zrows; MEM; ZLEGAL_SMALL; LE_REFL; EQ_SYM_EQ];
     LIST_INDUCT_TAC THEN REWRITE_TAC[zrows; MEM; zlegal; NOT_CONS_NIL; CONS_11] THEN
     ASM_CASES_TAC `h:num = 2` THEN
     ASM_SIMP_TAC[ARITH_RULE `2-1=1`; ZLEGAL_SMALL; ARITH_RULE `1<=2`] THEN
     ASM_ARITH_TAC]);;

let zinduct2 = prove
  (`!P:num->bool. P 0 /\ P 1 /\ (!w. P w /\ P (SUC w) ==> P (w+2))
      ==> !w. P w`,
   GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `!w. P w /\ P (SUC w)` (fun th -> MESON_TAC[th]) THEN
   INDUCT_TAC THEN ASM_MESON_TAC[ARITH_RULE `SUC 0=1`;
                                 ARITH_RULE `SUC (SUC w)=w+2`]);;

let ZROWS_SPEC = prove
  (`!w xs. MEM xs (zrows w) <=> zlegal (w+2) xs`,
   MATCH_MP_TAC zinduct2 THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
    [CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[ZROWS_BASE];
     CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[ZROWS_BASE];
     GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
     REWRITE_TAC[zrows; MEM_APPEND; MEM_MAP; ARITH_RULE `(w+2)+2=w+4`;
                 ZLEGAL_SPLIT] THEN
     ASM_REWRITE_TAC[ARITH_RULE `SUC w+2=w+3`]]);;

let ZROWS_DISTINCT = prove
  (`!w. PAIRWISE (\xs ys. ~(xs = ys)) (zrows w)`,
   MATCH_MP_TAC zinduct2 THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[zrows; PAIRWISE; ALL];
     REWRITE_TAC[zrows; PAIRWISE; ALL; NOT_CONS_NIL];
     GEN_TAC THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[zrows; PAIRWISE_APPEND; PAIRWISE_MAP; CONS_11; MEM_MAP;
                     ZROWS_SPEC; ARITH_RULE `SUC w+2=w+3`] THEN
     MESON_TAC[prove(`!ys. ~zlegal (w+3) (CONS (w+3) ys)`,
       REWRITE_TAC[zlegal; LT_REFL])]]);;

let ZROWS_SIZE = prove
  (`(!w. LENGTH (zrows (w+2)) = LENGTH (zrows (SUC w)) + LENGTH (zrows w)) /\
    LENGTH (zrows 0) = 1 /\ LENGTH (zrows 1) = 2`,
   REWRITE_TAC[zrows; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
   CONV_TAC NUM_REDUCE_CONV);;

(* Evaluate the summand-count polynomial on these lists. *)
let zweight = new_recursive_definition list_RECURSION
  `(!z:int. zweight z [] = &0) /\
   (!z (xs:num list) rest. zweight z (CONS xs rest) =
      z pow (LENGTH xs) + zweight z rest)`;;

let ZWEIGHT_APPEND = prove
  (`!z a b. zweight z (APPEND a b) = zweight z a + zweight z b`,
   GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; zweight] THEN
   INT_ARITH_TAC);;

let ZWEIGHT_PREPEND = prove
  (`!z i rows. zweight z (MAP (CONS i) rows) = z * zweight z rows`,
   GEN_TAC THEN GEN_TAC THEN
   LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP; zweight; LENGTH; INT_POW] THEN
   CONV_TAC INT_RING);;

let ZWIDTH_STEP = prove
  (`!z w. zweight z (zrows (w+2)) =
    zweight z (zrows (SUC w)) + z * zweight z (zrows w)`,
   REWRITE_TAC[zrows; ZWEIGHT_APPEND; ZWEIGHT_PREPEND]);;

let ZPARITY_THREE = prove
  (`!w. zweight (-- &1) (zrows (w+3)) = --(zweight (-- &1) (zrows w))`,
   GEN_TAC THEN MP_TAC (SPECL [`-- &1:int`;`SUC w`] ZWIDTH_STEP) THEN
   MP_TAC (SPECL [`-- &1:int`;`w:num`] ZWIDTH_STEP) THEN
   REWRITE_TAC[ADD1; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
   INT_ARITH_TAC);;

let ZPARITY_SIX = prove
  (`!w. zweight (-- &1) (zrows (w+6)) = zweight (-- &1) (zrows w)`,
   GEN_TAC THEN ONCE_REWRITE_TAC[ARITH_RULE `w+6=(w+3)+3`] THEN
   REWRITE_TAC[ZPARITY_THREE; INT_NEG_NEG]);;

let ZPARITY_COUNT = prove
  (`!rows. zweight (-- &1) rows =
     &2 * &(LENGTH (FILTER (\xs. EVEN (LENGTH xs)) rows)) - &(LENGTH rows)`,
   LIST_INDUCT_TAC THENL
    [REWRITE_TAC[zweight; FILTER; LENGTH] THEN INT_ARITH_TAC;
     ASM_CASES_TAC `EVEN (LENGTH (h:num list))` THEN
     ASM_REWRITE_TAC[zweight; FILTER; LENGTH; INT_POW_NEG; INT_POW_ONE; GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC]);;

let ZPARITY_SEEDS = prove
  (`zweight (-- &1) (zrows 0) = &1 /\
    zweight (-- &1) (zrows 1) = &0 /\
    zweight (-- &1) (zrows 2) = -- &1 /\
    zweight (-- &1) (zrows 3) = -- &1 /\
    zweight (-- &1) (zrows 4) = &0 /\
    zweight (-- &1) (zrows 5) = &1`,
   MP_TAC (SPECL [`-- &1:int`;`0`] ZWIDTH_STEP) THEN
   MAP_EVERY (fun n -> MP_TAC (SPEC n ZPARITY_THREE)) [`0`;`1`;`2`] THEN
   CONV_TAC NUM_REDUCE_CONV THEN
   REWRITE_TAC[zrows; zweight; LENGTH; INT_POW] THEN INT_ARITH_TAC);;

(* Reduce an arbitrary width to one of the six checked initial values. *)
let ZPARITY_RESIDUE = prove
  (`!w. zweight (-- &1) (zrows w) = zweight (-- &1) (zrows (w MOD 6))`,
   SUBGOAL_THEN
    `!k r. zweight (-- &1) (zrows (r+6*k)) = zweight (-- &1) (zrows r)`
    ASSUME_TAC THENL
    [INDUCT_TAC THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
     ASM_REWRITE_TAC[ARITH_RULE `r+(6*k+6)=(r+6*k)+6`; ZPARITY_SIX;
                     ARITH_RULE `r+(6+6*k)=(r+6*k)+6`];
     GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL [`w DIV 6`; `w MOD 6`]) THEN
     MP_TAC (SPECL [`w:num`; `6`] DIVISION) THEN
     REWRITE_TAC[ARITH_RULE `~(6=0)`] THEN
     MESON_TAC[ADD_SYM; MULT_SYM]]);;

(* Count and select a fixed summand class in the width enumeration. *)
let zclass = new_definition
  `zclass w k = FILTER (\xs. LENGTH xs=k) (zrows w)`;;

let ZCLASS_MEM = prove
  (`!xs w k. MEM xs (zclass w k) <=> LENGTH xs=k /\ zlegal (w+2) xs`,
   REWRITE_TAC[zclass; MEM_FILTER; ZROWS_SPEC]);;

let ZCLASS_SPLIT = prove
  (`!w k. zclass (w+2) k = APPEND (zclass (SUC w) k)
       (if k=0 then [] else MAP (CONS (w+3)) (zclass w (k-1)))`,
   GEN_TAC THEN INDUCT_TAC THEN
   REWRITE_TAC[zclass; zrows; FILTER_APPEND; FILTER_MAP; o_DEF; LENGTH;
               NOT_SUC; SUC_INJ; SUC_SUB1] THEN
   REWRITE_TAC[prove(`!l:(num list)list. FILTER (\xs. F) l=[]`,
              LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER]); MAP]);;

let znum = define
  `(znum 0 k = if k=0 then 1 else 0) /\
   (znum 1 k = if k<=1 then 1 else 0) /\
   (znum (w+2) k = znum (SUC w) k +
        (if k=0 then 0 else znum w (k-1)))`;;

let ZCLASS_BASE = prove
  (`(!k. zclass 0 k = if k=0 then [ [] ] else []) /\
    (!k. zclass 1 k = if k=0 then [ [] ] else if k=1 then [ [2] ] else [])`,
   REWRITE_TAC[zclass; zrows; FILTER; LENGTH; ARITH_RULE `SUC 0=1`] THEN
   CONJ_TAC THEN GEN_TAC THEN
   ASM_CASES_TAC `k=0` THEN ASM_REWRITE_TAC[] THEN
   ASM_CASES_TAC `k=1` THEN ASM_REWRITE_TAC[ARITH_EQ; EQ_SYM_EQ]);;

let ZCLASS_SIZE = prove
  (`!w k. LENGTH (zclass w k) = znum w k`,
   MATCH_MP_TAC zinduct2 THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
    [GEN_TAC THEN REWRITE_TAC[ZCLASS_BASE; znum] THEN
     COND_CASES_TAC THEN REWRITE_TAC[LENGTH; ARITH];
     GEN_TAC THEN REWRITE_TAC[ZCLASS_BASE; znum] THEN
     REPEAT COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC;
     GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
     ASM_REWRITE_TAC[ZCLASS_SPLIT; znum; LENGTH_APPEND] THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; LENGTH_MAP]]);;

let zpick = define
  `(zpick 0 k r = []:num list) /\
   (zpick 1 k r = if k=0 then [] else [2]) /\
   (zpick (w+2) k r =
      if r < znum (SUC w) k then zpick (SUC w) k r
      else CONS (w+3) (zpick w (k-1) (r-znum (SUC w) k)))`;;

let ZPICK_INDEX = prove
  (`!w k r. r < znum w k ==> zpick w k r = EL r (zclass w k)`,
   MATCH_MP_TAC zinduct2 THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
    [REPEAT GEN_TAC THEN REWRITE_TAC[znum; zpick; ZCLASS_BASE] THEN
     COND_CASES_TAC THEN REWRITE_TAC[ARITH_RULE `~(r<0)`; ARITH_RULE `r<1 <=> r=0`] THEN
     SIMP_TAC[EL; HD];
     REPEAT GEN_TAC THEN REWRITE_TAC[znum; zpick; ZCLASS_BASE] THEN
     REPEAT COND_CASES_TAC THEN
     REWRITE_TAC[ARITH_RULE `~(r<0)`; ARITH_RULE `r<1 <=> r=0`] THEN
     SIMP_TAC[EL; HD] THEN ASM_ARITH_TAC;
     GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
     REWRITE_TAC[znum; zpick; ZCLASS_SPLIT; EL_APPEND; ZCLASS_SIZE] THEN
     ASM_CASES_TAC `r < znum (SUC w) k` THEN ASM_SIMP_TAC[] THEN
     ASM_CASES_TAC `k=0` THENL
      [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     SUBGOAL_THEN `r-znum (SUC w) k < znum w (k-1)` ASSUME_TAC THENL
      [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_MAP; ZCLASS_SIZE]]]);;

let ZPICK_VALID = prove
  (`!w k r. r < znum w k ==> LENGTH (zpick w k r)=k /\ zlegal (w+2) (zpick w k r)`,
   MESON_TAC[ZCLASS_MEM; ZPICK_INDEX; ZCLASS_SIZE; MEM_EL]);;

let ZPICK_COVERS = prove
  (`!xs w k. LENGTH xs=k /\ zlegal (w+2) xs <=>
             ?r. r < znum w k /\ zpick w k r = xs`,
   MESON_TAC[ZCLASS_MEM; ZCLASS_SIZE; MEM_EXISTS_EL; ZPICK_INDEX]);;

let ZCLASS_DISTINCT = prove
  (`!w k. PAIRWISE (\xs ys. ~(xs=ys)) (zclass w k)`,
   SUBGOAL_THEN
    `!l:(num list)list. !P. PAIRWISE (\x y. ~(x=y)) l
       ==> PAIRWISE (\x y. ~(x=y)) (FILTER P l)`
    (fun th -> SIMP_TAC[zclass; th; ZROWS_DISTINCT]) THEN
   LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; FILTER] THEN GEN_TAC THEN
   COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIRWISE; GSYM ALL_MEM; MEM_FILTER] THEN
   ASM_MESON_TAC[]);;

let zdistinct_el = prove
  (`!l:(num list)list. !i j. PAIRWISE (\x y. ~(x=y)) l /\ i<LENGTH l /\
     j<LENGTH l /\ EL i l=EL j l ==> i=j`,
   LIST_INDUCT_TAC THENL
    [REWRITE_TAC[LENGTH; LT]; INDUCT_TAC THEN INDUCT_TAC THEN
     REWRITE_TAC[PAIRWISE; LENGTH; EL; HD; TL; LT_SUC; SUC_INJ; GSYM ALL_MEM] THEN
     ASM_MESON_TAC[MEM_EL]]);;

let ZPICK_INJECTIVE = prove
  (`!w k i j. i < znum w k /\ j < znum w k
    ==> (zpick w k i = zpick w k j <=> i=j)`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   MP_TAC (SPECL [`zclass w k`; `i:num`; `j:num`] zdistinct_el) THEN
   ASM_SIMP_TAC[ZCLASS_DISTINCT; ZPICK_INDEX; ZCLASS_SIZE] THEN MESON_TAC[]);;

(* Positional value and the greedy inverse. Index 2 carries the unit weight. *)
let zfib = define
 `zfib 0=0 /\ zfib 1=1 /\ zfib(n+2)=zfib(SUC n)+zfib n`;;

let zfib_growth = prove
 (`(!n. 0<zfib(SUC n)) /\ (!m n. m<=n ==> zfib m<=zfib n)`,
  SUBGOAL_THEN `!n. 0<zfib(SUC n) /\ zfib n<=zfib(SUC n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `SUC 0=1`;ARITH_RULE `SUC(SUC n)=n+2`;zfib] THEN ASM_ARITH_TAC;
    CONJ_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC LE_INDUCT THEN ASM_MESON_TAC[LE_REFL;LE_TRANS]]]);;

let zfib_pos = prove
 (`!n. 0<n ==> 0<zfib n`,MESON_TAC[zfib_growth;num_CASES;LT_REFL]);;

let zval = new_recursive_definition list_RECURSION
 `zval []=0 /\ (!i xs. zval(CONS i xs)=zfib i+zval xs)`;;

let zcan = new_definition `zcan xs <=> ?t. zlegal t xs`;;

let zlegal_widen = prove
 (`!xs p q. zlegal p xs /\ p<=q ==> zlegal q xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[zlegal] THEN MESON_TAC[LTE_TRANS]);;

let ZVALUE_BOUND = prove
 (`!xs t. 0<t /\ zlegal t xs ==> zval xs<zfib t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[zval;zlegal;zfib_pos] THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `h-1`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`SUC h`;`t:num`] (CONJUNCT2 zfib_growth)) THEN
  SUBGOAL_THEN `zfib(SUC h)=zfib h+zfib(h-1)` SUBST1_TAC THENL
   [MP_TAC(SPEC `h-1` (GEN_ALL(CONJUNCT2(CONJUNCT2 zfib)))) THEN
    ASM_SIMP_TAC[ARITH_RULE `2<=h ==> (h-1)+2=SUC h /\ SUC(h-1)=h`]; ASM_ARITH_TAC]);;

let ZHEAD_INTERVAL = prove
 (`!i xs. zcan(CONS i xs) ==> zfib i<=zval(CONS i xs) /\ zval(CONS i xs)<zfib(SUC i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zcan;zlegal] THEN STRIP_TAC THEN
  CONJ_TAC THENL [REWRITE_TAC[zval] THEN ARITH_TAC;
    MATCH_MP_TAC ZVALUE_BOUND THEN ASM_REWRITE_TAC[zlegal;LT_SUC_LE;LE_REFL] THEN ARITH_TAC]);;

let zcan_cons = prove
 (`!i xs. zcan(CONS i xs) <=> 2<=i /\ zlegal (i-1) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zcan;zlegal] THEN EQ_TAC THENL [MESON_TAC[];
    STRIP_TAC THEN EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[ARITH_RULE `i<SUC i`]]);;

let ZBOUNDED_IFF = prove
 (`!xs t. zcan xs /\ 0<t ==> (zlegal t xs <=> zval xs<zfib t)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[zlegal;zval] THEN MESON_TAC[zfib_pos]; ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN EQ_TAC THENL [ASM_MESON_TAC[ZVALUE_BOUND]; ALL_TAC] THEN
  REWRITE_TAC[zlegal;zval] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`;`h:num`] (CONJUNCT2 zfib_growth)) THEN
  MP_TAC(REWRITE_RULE[zcan_cons] (ASSUME `zcan(CONS h t)`)) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let zgreedy = new_recursive_definition num_RECURSION
 `(!n. zgreedy 0 n=[]) /\
  (!w n. zgreedy (SUC w) n=if zfib(w+2)<=n then CONS (w+2) (zgreedy w (n-zfib(w+2))) else zgreedy w n)`;;

let ZGREEDY_BOUNDED = prove
 (`!w n. n<zfib(w+2) ==> zlegal (w+2) (zgreedy w n) /\ zval(zgreedy w n)=n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[zgreedy;zlegal;zval;zfib;ARITH_RULE `SUC 0=1`] THEN ARITH_TAC;
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `zfib(SUC w+2)=zfib(w+2)+zfib(SUC w)` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [CONJUNCT2(CONJUNCT2 zfib)] THEN REWRITE_TAC[ARITH_RULE `SUC(SUC w)=w+2`]; ALL_TAC] THEN
    REWRITE_TAC[zgreedy] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[zval;zlegal] THENL
     [ABBREV_TAC `r=n-zfib(w+2)` THEN SUBGOAL_THEN `r<zfib(SUC w) /\ r<zfib(w+2)` STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`SUC w`;`w+2`] (CONJUNCT2 zfib_growth)) THEN ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r:num` o check(is_forall o concl)) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `zcan (zgreedy w r)` ASSUME_TAC THENL [ASM_MESON_TAC[zcan]; ALL_TAC] THEN
      MP_TAC(SPECL [`zgreedy w r`;`SUC w`] ZBOUNDED_IFF) THEN ASM_REWRITE_TAC[ARITH_RULE `0<SUC w`;ARITH_RULE `(w+2)-1=SUC w`] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check(is_forall o concl)) THEN ASM_REWRITE_TAC[GSYM NOT_LE] THEN
      MESON_TAC[zlegal_widen;ARITH_RULE `w+2<=SUC w+2`]]]);;

let zseek = new_recursive_definition num_RECURSION
 `(!w a b n. zseek 0 w a b n=w) /\
  (!f w a b n. zseek (SUC f) w a b n=if n<a then w else zseek f (SUC w) b (a+b) n)`;;

let zcutoff = new_definition `zcutoff n=zseek (SUC n) 0 1 2 n`;;

let zseek_spec = prove
 (`!f w n. n<zfib(w+2)+f /\ (w=0 \/ zfib(SUC w)<=n) ==>
   let c=zseek f w (zfib(w+2)) (zfib(w+3)) n in
       n<zfib(c+2) /\ (c=0 \/ zfib(SUC c)<=n)`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[zseek;ADD_CLAUSES]; ALL_TAC] THEN DISCH_TAC THEN REWRITE_TAC[zseek] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SUC w`;`n:num`] o check(is_forall o concl)) THEN
  REWRITE_TAC[ARITH_RULE `SUC w+2=w+3 /\ SUC(SUC w)=w+2 /\ SUC w+3=(w+2)+2`] THEN
  SUBGOAL_THEN `zfib((w+2)+2)=zfib(w+2)+zfib(w+3)` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [CONJUNCT2(CONJUNCT2 zfib)] THEN REWRITE_TAC[ARITH_RULE `SUC(w+2)=w+3`;ADD_SYM]; ALL_TAC] THEN
  ANTS_TAC THENL [MP_TAC(SPEC `SUC w` (CONJUNCT1 zfib_growth)) THEN
    MP_TAC(SPEC `SUC w` (GEN_ALL(CONJUNCT2(CONJUNCT2 zfib)))) THEN
    REWRITE_TAC[ARITH_RULE `SUC(SUC w)=w+2 /\ SUC w+2=w+3`] THEN MP_TAC(SPEC `w:num` (CONJUNCT1 zfib_growth)) THEN ASM_ARITH_TAC;
    REWRITE_TAC[]]);;

let zfib_conv tm =
  let h,i=dest_comb tm in
  if h<>`zfib` then failwith "zfib_conv" else
  let n=dest_small_numeral i in
  let a=CONJUNCT1 zfib and b=CONJUNCT1(CONJUNCT2 zfib) in
  let rec go k x y = if k=n then x else if k+1=n then y else
    let z=CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral k) (GEN_ALL(CONJUNCT2(CONJUNCT2 zfib)))) in
    go (k+1) y (CONV_RULE (RAND_CONV (REWRITE_CONV[x;y] THENC NUM_REDUCE_CONV)) z) in
  go 0 a b;;

let ZCUTOFF_SPEC = prove
 (`!n. n<zfib(zcutoff n+2) /\ (zcutoff n=0 \/ zfib(SUC(zcutoff n))<=n)`,
  GEN_TAC THEN MP_TAC(SPECL [`SUC n`;`0`;`n:num`] zseek_spec) THEN
  REWRITE_TAC[zcutoff;ADD_CLAUSES] THEN CONV_TAC(DEPTH_CONV zfib_conv) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;ARITH_RULE `n<SUC(1+n)`]);;

let zencode = new_definition `zencode n=zgreedy (zcutoff n) n`;;

let ZVALUE_ENCODE = prove
 (`!n. zval(zencode n)=n`,
  REWRITE_TAC[zencode] THEN MESON_TAC[ZCUTOFF_SPEC;ZGREEDY_BOUNDED]);;

let ZENCODE_CANONICAL = prove
 (`!n. zcan(zencode n)`,
  REWRITE_TAC[zencode;zcan] THEN MESON_TAC[ZCUTOFF_SPEC;ZGREEDY_BOUNDED]);;

let zlex = new_recursive_definition list_RECURSION
 `(!ys:num list. zlex [] ys <=> ~(ys=[])) /\
  (!i xs ys. zlex(CONS i xs) ys <=> ~(ys=[]) /\ (i<HD ys \/ i=HD ys /\ zlex xs (TL ys)))`;;

let zhead_strict = prove
 (`!i j xs ys. zcan(CONS i xs) /\ i<j ==> zval(CONS i xs)<zval(CONS j ys)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`i:num`;`xs:num list`] ZHEAD_INTERVAL) THEN
  MP_TAC(SPECL [`SUC i`;`j:num`] (CONJUNCT2 zfib_growth)) THEN ASM_REWRITE_TAC[zval] THEN ASM_ARITH_TAC);;

let znonempty = prove
 (`!i xs. zcan(CONS i xs) ==> 0<zval(CONS i xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zcan_cons;zval] THEN STRIP_TAC THEN
  MP_TAC(SPEC `i:num` zfib_pos) THEN ASM_ARITH_TAC);;

let zcompare = prove
 (`!xs ys. zcan xs /\ zcan ys ==> ((zval xs=zval ys <=> xs=ys) /\ (zval xs<zval ys <=> zlex xs ys))`,
  LIST_INDUCT_TAC THEN X_GEN_TAC `ys:num list` THEN DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `rest:num list` SUBST1_TAC)) (ISPEC `ys:num list` list_CASES) THENL
   [REWRITE_TAC[zlex;zval;LT_REFL];
    REWRITE_TAC[zlex;NOT_CONS_NIL;zval;MESON[NOT_CONS_NIL] `~([]=CONS j rest)`] THEN
    MESON_TAC[znonempty;zval;LT_NZ;EQ_SYM_EQ];
    REWRITE_TAC[zlex;NOT_CONS_NIL;zval;LT] THEN MESON_TAC[znonempty;zval;LT_NZ];
    STRIP_TAC THEN
    REWRITE_TAC[zlex;HD;TL;NOT_CONS_NIL;CONS_11] THEN
    ASM_CASES_TAC `h:num=j` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[zval;LT_REFL;EQ_ADD_LCANCEL;LT_ADD_LCANCEL] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[zcan_cons;zcan];
      MP_TAC(SPECL [`h:num`;`j:num`;`t:num list`;`rest:num list`] zhead_strict) THEN
      MP_TAC(SPECL [`j:num`;`h:num`;`rest:num list`;`t:num list`] zhead_strict) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let ZLEX_ORDER = prove
 (`!xs ys. zcan xs /\ zcan ys ==> (zlex xs ys <=> zval xs<zval ys)`,MESON_TAC[zcompare]);;

let ZVALUE_INJECTIVE = prove
 (`!xs ys. zcan xs /\ zcan ys /\ zval xs=zval ys ==> xs=ys`,MESON_TAC[zcompare]);;

let ZENCODE_VALUE = prove
 (`!xs. zcan xs ==> zencode(zval xs)=xs`,MESON_TAC[ZVALUE_INJECTIVE;ZVALUE_ENCODE;ZENCODE_CANONICAL]);;

let ZZECKENDORF_UNIQUE = prove
 (`!n. ?!xs. zcan xs /\ zval xs=n`,
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[ZENCODE_CANONICAL;ZVALUE_ENCODE;ZVALUE_INJECTIVE]);;

let ZENCODE_HUNDRED = prove
 (`zencode 100=[11;6;4]`,
  MP_TAC(SPEC `[11;6;4]` ZENCODE_VALUE) THEN
  SUBGOAL_THEN `zcan[11;6;4]` ASSUME_TAC THENL [REWRITE_TAC[zcan_cons;zlegal] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[zval] THEN CONV_TAC(DEPTH_CONV zfib_conv THENC NUM_REDUCE_CONV) THEN REWRITE_TAC[]);;

let ZGREEDY_VALUE = prove
 (`!w xs. zlegal (w+2) xs ==> zgreedy w (zval xs)=xs`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`w:num`;`zval xs`] ZGREEDY_BOUNDED) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ZVALUE_BOUND;ARITH_RULE `0<w+2`]; ASM_MESON_TAC[zcan;ZVALUE_INJECTIVE]]);;

let ZENCODE_PREFIX = prove
 (`!w n. n<zfib(SUC w) ==> zencode(zfib(w+2)+n)=CONS (w+2) (zencode n)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `CONS (w+2) (zencode n)` ZENCODE_VALUE) THEN
  REWRITE_TAC[zcan_cons;zval;ZVALUE_ENCODE;ARITH_RULE `2<=w+2 /\ (w+2)-1=SUC w`] THEN
  ASM_MESON_TAC[ZBOUNDED_IFF;ZENCODE_CANONICAL;ZVALUE_ENCODE;ARITH_RULE `0<SUC w`]);;

let ZENUMERATION_SPLIT = prove
 (`!w. zrows (w+2)=APPEND (zrows (SUC w)) (MAP (CONS (w+3)) (zrows w))`,
  REWRITE_TAC[zrows]);;

let ZENUMERATION_COUNT = prove
 (`!w. PAIRWISE (\xs ys. ~(xs=ys)) (zrows w) /\ LENGTH(zrows w)=zfib(w+2)`,
  REWRITE_TAC[ZROWS_DISTINCT] THEN MATCH_MP_TAC zinduct2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ZROWS_SIZE] THEN CONV_TAC (NUM_REDUCE_CONV THENC DEPTH_CONV zfib_conv) THEN REFL_TAC;
    REWRITE_TAC[ZROWS_SIZE] THEN CONV_TAC (NUM_REDUCE_CONV THENC DEPTH_CONV zfib_conv) THEN REFL_TAC;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ZROWS_SIZE] THEN
    GEN_REWRITE_TAC RAND_CONV [CONJUNCT2(CONJUNCT2 zfib)] THEN REWRITE_TAC[ARITH_RULE `SUC(w+2)=SUC w+2`]]);;

let zseq_plus = prove
 (`!m n. list_of_seq (f:num->A) (m+n)=APPEND (list_of_seq f m) (list_of_seq (\j. f(m+j)) n)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES;list_of_seq;APPEND_NIL;APPEND_ASSOC]);;

let zseq_upper = prove
 (`!w n. n<=zfib(SUC w) ==> list_of_seq zencode (zfib(w+2)+n)=
   APPEND (list_of_seq zencode (zfib(w+2))) (MAP (CONS(w+2)) (list_of_seq zencode n))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [zseq_plus] THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [LIST_EQ] THEN REWRITE_TAC[LENGTH_LIST_OF_SEQ;LENGTH_MAP] THEN
  SIMP_TAC[EL_LIST_OF_SEQ;EL_MAP;LENGTH_LIST_OF_SEQ] THEN ASM_MESON_TAC[ZENCODE_PREFIX;LTE_TRANS]);;

let zrows_ordered = prove
 (`!w. list_of_seq zencode (zfib(w+2))=zrows w`,
  SUBGOAL_THEN `zencode 0=[] /\ zencode 1=[2]` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `[]:num list` ZENCODE_VALUE) THEN MP_TAC(SPEC `[2]` ZENCODE_VALUE) THEN
    REWRITE_TAC[zcan_cons;zval;zlegal;prove(`zcan []`,REWRITE_TAC[zcan;zlegal])] THEN
    CONV_TAC(DEPTH_CONV zfib_conv THENC NUM_REDUCE_CONV) THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC zinduct2 THEN REPEAT CONJ_TAC THENL
   [CONV_TAC (NUM_REDUCE_CONV THENC DEPTH_CONV zfib_conv) THEN REWRITE_TAC[zrows;num_CONV `1`;list_of_seq;APPEND] THEN ASM_REWRITE_TAC[];
    CONV_TAC (NUM_REDUCE_CONV THENC DEPTH_CONV zfib_conv) THEN REWRITE_TAC[zrows;num_CONV `2`;num_CONV `1`;list_of_seq;APPEND] THEN ASM_REWRITE_TAC[ARITH];
    GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`SUC w`;`zfib(w+2)`] zseq_upper) THEN
    REWRITE_TAC[ARITH_RULE `SUC(SUC w)=w+2`;LE_REFL] THEN ASM_REWRITE_TAC[zrows] THEN
    REWRITE_TAC[ARITH_RULE `SUC w+2=w+3`] THEN
    REWRITE_TAC[prove(`!w. zfib((w+2)+2)=zfib(w+3)+zfib(w+2)`,GEN_TAC THEN
       GEN_REWRITE_TAC LAND_CONV [CONJUNCT2(CONJUNCT2 zfib)] THEN REWRITE_TAC[ARITH_RULE `SUC(w+2)=w+3`])]]);;

let ZPREFIX_ROWS_BLOCK = prove
 (`!w n. n<=zfib(SUC w) ==> list_of_seq zencode (zfib(w+2)+n)=
     APPEND (zrows w) (MAP (CONS(w+2)) (list_of_seq zencode n))`,
  REWRITE_TAC[GSYM zrows_ordered;zseq_upper]);;

let ZWEIGHT_STEP = prove
 (`!w k. LENGTH(zclass (w+2) (SUC k))=LENGTH(zclass (SUC w) (SUC k))+LENGTH(zclass w k)`,
  REWRITE_TAC[ZCLASS_SIZE;znum;NOT_SUC;SUC_SUB1]);;

let ZWEIGHT_ZERO = prove
 (`!w. LENGTH(zclass w 0)=1`,
  REWRITE_TAC[ZCLASS_SIZE] THEN MATCH_MP_TAC zinduct2 THEN
  SIMP_TAC[znum;ADD_CLAUSES;ARITH]);;

needs "Library/binomial.ml";;

let ZWEIGHT_BINOMIAL = prove
 (`!w k. LENGTH(zclass w k)=binom((w+1)-k,k)`,
  REWRITE_TAC[ZCLASS_SIZE] THEN MATCH_MP_TAC zinduct2 THEN REPEAT CONJ_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[znum;NOT_SUC;binom;ARITH_RULE `(0+1)-SUC k=0`];
    INDUCT_TAC THEN REWRITE_TAC[znum;binom;ARITH] THEN
    SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[ARITH_RULE `~(SUC(SUC k)<=1) /\ (1+1)-SUC(SUC k)=0`;binom] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BINOM_REFL;ARITH_RULE `2-SUC(SUC k)=0`;binom];
    GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[znum;binom;NOT_SUC;SUC_SUB1;ADD_CLAUSES] THEN
    ASM_CASES_TAC `k<=w+1` THENL
     [ASM_SIMP_TAC[ARITH_RULE `k<=w+1 ==> ((w+2)+1)-SUC k=SUC((w+1)-k) /\ (SUC(w+1))-SUC k=(w+1)-k`;binom];
      ASM_SIMP_TAC[ARITH_RULE `~(k<=w+1) ==> ((w+2)+1)-SUC k=0 /\ (SUC(w+1))-SUC k=0 /\ (w+1)-k=0 /\ ~(k=0)`;BINOM_0;NOT_SUC;ADD_CLAUSES] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let ZWEIGHT_POSSIBLE = prove
 (`!w k. 0<LENGTH(zclass w k) <=> 2*k<=w+1`,
  REWRITE_TAC[ZWEIGHT_BINOMIAL;LT_NZ;BINOM_EQ_0] THEN ARITH_TAC);;

let ZMAXIMAL_WEIGHT_COUNTS = prove
 (`!m. LENGTH(zclass (2*m) m)=m+1 /\ LENGTH(zclass (2*m+1) (m+1))=1`,
  REWRITE_TAC[ZWEIGHT_BINOMIAL;ARITH_RULE `(2*m+1)-m=SUC m /\ ((2*m+1)+1)-(m+1)=m+1`;
    BINOM_REFL;GSYM ADD1;BINOM_PENULT]);;

(* Every canonical prefix ending at i admits exactly the tails below F(i-1). *)
let ZVALUE_APPEND = prove
 (`!xs ys. zval(APPEND xs ys)=zval xs+zval ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;zval;ADD_CLAUSES;ADD_ASSOC]);;

let ZPREFIX_TAIL_BOUND = prove
 (`!xs ys i q. zlegal q (APPEND (APPEND xs [i]) ys) <=>
      zlegal q (APPEND xs [i]) /\ zlegal (i-1) ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;zlegal] THEN MESON_TAC[]);;

let zlast_min = prove
 (`!xs i q. zlegal q (APPEND xs [i]) ==> 2<=i`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND;zlegal] THEN ASM_MESON_TAC[]);;

let zcan_prefix = prove
 (`!xs i ys. zcan(APPEND (APPEND xs [i]) ys) <=>
             zcan(APPEND xs [i]) /\ zlegal (i-1) ys`,
  REWRITE_TAC[zcan;ZPREFIX_TAIL_BOUND] THEN MESON_TAC[]);;

let ZPREFIX_COMPLETION = prove
 (`!xs i r. zcan(APPEND xs [i]) /\ r<zfib(i-1) ==>
    zencode(zval(APPEND xs [i])+r)=APPEND (APPEND xs [i]) (zencode r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0<i-1` ASSUME_TAC THENL
   [ASM_MESON_TAC[zcan;zlast_min;ARITH_RULE `2<=i ==> 0<i-1`]; ALL_TAC] THEN
  SUBGOAL_THEN `zlegal (i-1) (zencode r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ZBOUNDED_IFF;ZVALUE_ENCODE;ZENCODE_CANONICAL]; ALL_TAC] THEN
  MP_TAC(SPEC `APPEND (APPEND xs [i]) (zencode r)` ZENCODE_VALUE) THEN
  ASM_REWRITE_TAC[zcan_prefix;ZVALUE_APPEND;ZVALUE_ENCODE]);;

let ZPREFIX_INTERVAL = prove
 (`!xs i n. zcan(APPEND xs [i]) ==>
     ((?ys. zencode n=APPEND (APPEND xs [i]) ys) <=>
      zval(APPEND xs [i])<=n /\ n<zval(APPEND xs [i])+zfib(i-1))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `ys:num list` ASSUME_TAC) THEN
    SUBGOAL_THEN `zlegal (i-1) ys` ASSUME_TAC THENL
     [ASM_MESON_TAC[zcan_prefix;ZENCODE_CANONICAL]; ALL_TAC] THEN
    SUBGOAL_THEN `0<i-1` ASSUME_TAC THENL
     [ASM_MESON_TAC[zcan;zlast_min;ARITH_RULE `2<=i ==> 0<i-1`]; ALL_TAC] THEN
    MP_TAC(SPECL [`ys:num list`;`i-1`] ZVALUE_BOUND) THEN
    MP_TAC(SPEC `n:num` ZVALUE_ENCODE) THEN
    ASM_REWRITE_TAC[ZVALUE_APPEND] THEN ARITH_TAC;
    STRIP_TAC THEN EXISTS_TAC `zencode(n-zval(APPEND xs [i]))` THEN
    MP_TAC(SPECL [`xs:num list`;`i:num`;`n-zval(APPEND xs [i])`] ZPREFIX_COMPLETION) THEN
    ASM_SIMP_TAC[ARITH_RULE `a<=n ==> a+(n-a)=n`] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

let ZPREFIX_INTERVAL_EXAMPLE = prove
 (`!n. (?ys. zencode n=APPEND [11;6] ys) <=> 97<=n /\ n<102`,
  GEN_TAC THEN MP_TAC(SPECL [`[11]`;`6`;`n:num`] ZPREFIX_INTERVAL) THEN
  REWRITE_TAC[APPEND;zcan_cons;zlegal;zval] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV zfib_conv THENC NUM_REDUCE_CONV) THEN REWRITE_TAC[]);;

(* Count the integers below a numerical cutoff that use exactly k summands. *)
let zcount = new_definition
 `zcount n k = LENGTH (FILTER (\xs. LENGTH xs=k) (list_of_seq zencode n))`;;

let ZCOUNT_FIBONACCI = prove
 (`!w k. zcount (zfib(w+2)) k=binom((w+1)-k,k)`,
  REWRITE_TAC[zcount;zrows_ordered;GSYM zclass;ZWEIGHT_BINOMIAL]);;

let ZCOUNT_BLOCK = prove
 (`!w n k. n<=zfib(SUC w) ==> zcount (zfib(w+2)+n) k =
    binom((w+1)-k,k) + (if k=0 then 0 else zcount n (k-1))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[zcount;ZPREFIX_ROWS_BLOCK;FILTER_APPEND;LENGTH_APPEND;
    FILTER_MAP;o_DEF;LENGTH;NOT_SUC;SUC_SUB1;SUC_INJ;LENGTH_MAP;
    GSYM zclass;ZWEIGHT_BINOMIAL;
    prove(`!l:(num list)list. FILTER (\xs. F) l=[]`,LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER])]);;

let zdigitcount = new_recursive_definition list_RECURSION
 `(!k. zdigitcount [] k=0) /\
  (!i xs k. zdigitcount (CONS i xs) k=binom(((i-2)+1)-k,k)+
     (if k=0 then 0 else zdigitcount xs (k-1)))`;;

let ztail_fits = prove
 (`!i xs. zcan(CONS i xs) ==> 2<=i /\ zcan xs /\ zval xs<=zfib(SUC(i-2))`,
  REWRITE_TAC[zcan_cons] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_MESON_TAC[zcan];
    MP_TAC(SPECL [`xs:num list`;`i-1`] ZVALUE_BOUND) THEN
    ASM_SIMP_TAC[ARITH_RULE `2<=i ==> SUC(i-2)=i-1 /\ 0<i-1`] THEN ARITH_TAC]);;

let ZDIGIT_COUNT_CORRECT = prove
 (`!xs. zcan xs ==> !k. zdigitcount xs k=zcount (zval xs) k`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[zdigitcount;zval;zcount;list_of_seq;FILTER;LENGTH];
    DISCH_TAC THEN GEN_TAC THEN
    MP_TAC(SPECL [`h:num`;`t:num list`] ztail_fits) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h-2`;`zval t`;`k:num`] ZCOUNT_BLOCK) THEN
    ASM_SIMP_TAC[zdigitcount;zval;ARITH_RULE `2<=h ==> (h-2)+2=h`] THEN MESON_TAC[]]);;

let ZCOUNT_FROM_DIGITS = prove
 (`!n k. zcount n k=zdigitcount (zencode n) k`,
  MESON_TAC[ZDIGIT_COUNT_CORRECT;ZENCODE_CANONICAL;ZVALUE_ENCODE]);;

let ZCOUNT_HUNDRED = prove
 (`list_of_seq (zcount 100) 6=[1;10;33;40;15;1]`,
  CONV_TAC(LAND_CONV LIST_OF_SEQ_CONV) THEN
  REWRITE_TAC[ZCOUNT_FROM_DIGITS;ZENCODE_HUNDRED;zdigitcount] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV NUM_BINOM_CONV THENC NUM_REDUCE_CONV) THEN REWRITE_TAC[]);;

let ZCOUNT_NEXT = prove
 (`!n k. zcount (SUC n) k=zcount n k+(if LENGTH(zencode n)=k then 1 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zcount;list_of_seq;FILTER_APPEND;LENGTH_APPEND;FILTER] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH;ARITH]);;

let ZCOUNT_MONO = prove
 (`!a b. a<=b ==> !k. zcount a k<=zcount b k`,
  MATCH_MP_TAC LE_INDUCT THEN REWRITE_TAC[LE_REFL;ZCOUNT_NEXT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `zcount b k` THEN
  ASM_REWRITE_TAC[LE_ADD]);;

let ZCOUNT_STRICT = prove
 (`!a b k. a<b /\ LENGTH(zencode a)=k ==> zcount a k<zcount b k`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`SUC a`;`b:num`] ZCOUNT_MONO) THEN
  ASM_SIMP_TAC[ARITH_RULE `a<b ==> SUC a<=b`;ZCOUNT_NEXT] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let zrank_exists = prove
 (`!n k r. r<zcount n k ==> ?a. a<n /\ LENGTH(zencode a)=k /\ zcount a k=r`,
  INDUCT_TAC THENL [REWRITE_TAC[zcount;list_of_seq;FILTER;LENGTH;LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ZCOUNT_NEXT] THEN
  ASM_CASES_TAC `r<zcount n k` THENL
   [ASM_MESON_TAC[ARITH_RULE `a<n ==> a<SUC n`]; ALL_TAC] THEN
  COND_CASES_TAC THEN DISCH_TAC THENL
   [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[ARITH_RULE `n<SUC n`] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let ZRANK_UNIQUE = prove
 (`!n k r. r<zcount n k <=>
     (?!a. a<n /\ LENGTH(zencode a)=k /\ zcount a k=r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[zrank_exists]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:num`;`b:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:num`;`b:num`;`k:num`] ZCOUNT_STRICT) THEN
    MP_TAC(SPECL [`b:num`;`a:num`;`k:num`] ZCOUNT_STRICT) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) (K ALL_TAC)) THEN
    MP_TAC(SPECL [`a:num`;`n:num`;`k:num`] ZCOUNT_STRICT) THEN ASM_REWRITE_TAC[]]);;

let zcombrank = new_recursive_definition list_RECURSION
 `zcombrank []=0 /\
  (!i xs. zcombrank(CONS i xs)=binom((i-2)-LENGTH xs,SUC(LENGTH xs))+zcombrank xs)`;;

let ZCOMBINADIC_SUM = prove
 (`!xs. zdigitcount xs (LENGTH xs)=zcombrank xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;zdigitcount;zcombrank;NOT_SUC;SUC_SUB1;
    ARITH_RULE `(w+1)-SUC k=w-k`]);;

let ZCOMBINADIC_RANK = prove
 (`!xs. zcan xs ==> zcount (zval xs) (LENGTH xs)=zcombrank xs`,
  MESON_TAC[ZCOMBINADIC_SUM;ZDIGIT_COUNT_CORRECT]);;

(* The filtered enumeration is in numerical order. Its element at the prefix
   count is the representation at the next matching integer. *)
let zselect_row = prove
 (`!n k t. LENGTH(zencode n)=k ==>
    EL (zcount n k) (FILTER (\xs. LENGTH xs=k) (list_of_seq zencode (SUC n+t)))=zencode n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[zseq_plus] THEN
  ASM_REWRITE_TAC[list_of_seq;FILTER_APPEND;FILTER;GSYM APPEND_ASSOC;APPEND;zcount;EL_APPEND;LT_REFL;SUB_REFL;EL;HD]);;


let zunrank = new_definition `zunrank w k r=zval(zpick w k r)`;;

let ZUNRANK_INVERSE = prove
 (`!w n k. n<zfib(w+2) /\ LENGTH(zencode n)=k ==>
     zunrank w k (zcount n k)=n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `zcount n k<znum w k` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`;`zfib(w+2)`;`k:num`] ZCOUNT_STRICT) THEN
    ASM_REWRITE_TAC[zcount;zrows_ordered;GSYM zclass;ZCLASS_SIZE]; ALL_TAC] THEN
  SUBGOAL_THEN `zfib(w+2)=SUC n+(zfib(w+2)-SUC n)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`;`k:num`;`zfib(w+2)-SUC n`] zselect_row) THEN
  ASM_SIMP_TAC[GSYM(ASSUME `zfib(w+2)=SUC n+(zfib(w+2)-SUC n)`);zrows_ordered;GSYM zclass;
               zunrank;ZPICK_INDEX] THEN MESON_TAC[ZVALUE_ENCODE]);;

let zselect = new_definition
 `zselect n k r=if r<zdigitcount (zencode n) k then SOME(zunrank (zcutoff n) k r) else NONE`;;

let ZSELECT_SPEC = prove
 (`!n k r a. zselect n k r=SOME a <=>
             a<n /\ LENGTH(zencode a)=k /\ zcount a k=r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zselect;GSYM ZCOUNT_FROM_DIGITS] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPECL [`n:num`;`k:num`;`r:num`] zrank_exists) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `x<zfib(zcutoff n+2)` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` ZCUTOFF_SPEC) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`zcutoff n`;`x:num`;`k:num`] ZUNRANK_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ] THEN
    EQ_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`x:num`;`a:num`;`k:num`] ZCOUNT_STRICT) THEN
    MP_TAC(SPECL [`a:num`;`x:num`;`k:num`] ZCOUNT_STRICT) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[option_DISTINCT] THEN ASM_MESON_TAC[ZCOUNT_STRICT]]);;

let ZSELECT_OUT_OF_RANGE = prove
 (`!n k r. zselect n k r=NONE <=> zcount n k<=r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zselect;GSYM ZCOUNT_FROM_DIGITS] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN ASM_ARITH_TAC);;

let ZSELECT_HUNDRED = prove
 (`zselect 100 3 0=SOME 12 /\ zselect 100 3 39=SOME 99 /\ zselect 100 3 40=NONE`,
  SUBGOAL_THEN `zencode 12=[6;4;2] /\ zencode 99=[11;6;3]` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `[6;4;2]` ZENCODE_VALUE) THEN MP_TAC(SPEC `[11;6;3]` ZENCODE_VALUE) THEN
    REWRITE_TAC[zcan_cons;zlegal;zval] THEN
    CONV_TAC(DEPTH_CONV zfib_conv THENC NUM_REDUCE_CONV) THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ZSELECT_SPEC;ZSELECT_OUT_OF_RANGE;ZCOUNT_FROM_DIGITS;ZENCODE_HUNDRED;zdigitcount;LENGTH] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV NUM_BINOM_CONV THENC NUM_REDUCE_CONV));;

(* Translating a suffix by a canonical prefix preserves the within-class rank. *)
let ZPREFIX_COUNT_SHIFT = prove
 (`!xs i k r. zcan(APPEND xs [i]) /\ r<=zfib(i-1) ==>
    zcount (zval(APPEND xs [i])+r) (LENGTH(APPEND xs [i])+k) =
      zcount (zval(APPEND xs [i])) (LENGTH(APPEND xs [i])+k) + zcount r k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;prove(`!k. zcount 0 k=0`,REWRITE_TAC[zcount;list_of_seq;FILTER;LENGTH])];
    STRIP_TAC THEN SUBGOAL_THEN `r<zfib(i-1)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ADD_CLAUSES;ZCOUNT_NEXT;ZPREFIX_COMPLETION;LT_IMP_LE] THEN
    REWRITE_TAC[LENGTH_APPEND;EQ_ADD_LCANCEL;ADD_ASSOC]]);;

let ZPREFIX_WEIGHT_COUNT = prove
 (`!xs i k. zcan(APPEND xs [i]) ==>
    zcount (zval(APPEND xs [i])+zfib(i-1)) (LENGTH(APPEND xs [i])+k) =
      zcount (zval(APPEND xs [i])) (LENGTH(APPEND xs [i])+k) + binom(((i-3)+1)-k,k)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ZPREFIX_COUNT_SHIFT;LE_REFL;EQ_ADD_LCANCEL] THEN
  SUBGOAL_THEN `2<=i` ASSUME_TAC THENL [ASM_MESON_TAC[zcan;zlast_min]; ALL_TAC] THEN
  MP_TAC(SPECL [`i-3`;`k:num`] ZCOUNT_FIBONACCI) THEN
  ASM_CASES_TAC `i=2` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV zfib_conv) THEN REWRITE_TAC[];
    ASM_SIMP_TAC[ARITH_RULE `2<=i /\ ~(i=2) ==> (i-3)+2=i-1`]]);;

let ZPREFIX_SELECT_SHIFT = prove
 (`!xs i k r a. zcan(APPEND xs [i]) /\ zselect (zfib(i-1)) k r=SOME a ==>
   zselect (zval(APPEND xs [i])+zfib(i-1)) (LENGTH(APPEND xs [i])+k)
     (zcount (zval(APPEND xs [i])) (LENGTH(APPEND xs [i])+k)+r) =
   SOME(zval(APPEND xs [i])+a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ZSELECT_SPEC;LT_ADD_LCANCEL] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ZPREFIX_COMPLETION;ZPREFIX_COUNT_SHIFT;LT_IMP_LE;LENGTH_APPEND]);;

(* Total summands across all rows, and across the integers below a cutoff. *)
let zmass = new_recursive_definition list_RECURSION
 `zmass []=0 /\ (!xs:num list. !rows. zmass(CONS xs rows)=LENGTH xs+zmass rows)`;;

let zmass_append = prove
 (`!a b. zmass(APPEND a b)=zmass a+zmass b`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;zmass;ADD_CLAUSES;ADD_ASSOC]);;

let zmass_cons = prove
 (`!i rows. zmass(MAP (CONS i) rows)=zmass rows+LENGTH rows`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;zmass;LENGTH] THEN ARITH_TAC);;

let ZTOTAL_WEIGHT_STEP = prove
 (`!w. zmass(zrows(w+2))=zmass(zrows(SUC w))+zmass(zrows w)+zfib(w+2)`,
  REWRITE_TAC[zrows;zmass_append;zmass_cons;REWRITE_RULE[ZROWS_DISTINCT] ZENUMERATION_COUNT;ADD_ASSOC]);;

let ZTOTAL_WEIGHT_FORMULA = prove
 (`!w. 5*zmass(zrows w)=(2*w+2)*zfib w+w*zfib(SUC w)`,
  MATCH_MP_TAC zinduct2 THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[zrows;zmass;LENGTH;zfib] THEN ARITH_TAC;
    REWRITE_TAC[zrows;zmass;LENGTH;ARITH_RULE `SUC 1=2`] THEN
    CONV_TAC(DEPTH_CONV zfib_conv THENC NUM_REDUCE_CONV);
    GEN_TAC THEN REWRITE_TAC[ZTOTAL_WEIGHT_STEP;ARITH_RULE `SUC(SUC w)=w+2 /\ SUC(w+2)=SUC w+2`;zfib] THEN
    REWRITE_TAC[ARITH_RULE `SUC(SUC w)=w+2`;zfib;ADD1] THEN CONV_TAC NUM_RING]);;

let zcumulative = new_definition `zcumulative n=zmass(list_of_seq zencode n)`;;

let ZCUMULATIVE_BLOCK = prove
 (`!w n. n<=zfib(SUC w) ==> zcumulative(zfib(w+2)+n)=zmass(zrows w)+zcumulative n+n`,
  SIMP_TAC[zcumulative;ZPREFIX_ROWS_BLOCK;zmass_append;zmass_cons;LENGTH_LIST_OF_SEQ;ADD_ASSOC]);;

let zdigitsum = new_recursive_definition list_RECURSION
 `(!s. zdigitsum [] s=0) /\
  (!i xs s. zdigitsum (CONS i xs) s =
      ((2*(i-2)+2)*zfib(i-2)+(i-2)*zfib(SUC(i-2))) DIV 5 +
      s*zfib i + zdigitsum xs (SUC s))`;;

let ZDIGIT_SUM_CORRECT = prove
 (`!xs. zcan xs ==> !s. zdigitsum xs s=zcumulative(zval xs)+s*zval xs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[zdigitsum;zcumulative;zval;list_of_seq;zmass;MULT_CLAUSES;ADD_CLAUSES]; ALL_TAC] THEN
  DISCH_TAC THEN GEN_TAC THEN MP_TAC(SPECL [`h:num`;`t:num list`] ztail_fits) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MP_TAC(SPECL [`h-2`;`zval t`] ZCUMULATIVE_BLOCK) THEN
  ASM_SIMP_TAC[ARITH_RULE `2<=h ==> (h-2)+2=h`;zdigitsum;zval;GSYM ZTOTAL_WEIGHT_FORMULA;DIV_MULT;ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD1] THEN CONV_TAC NUM_RING);;

let ZCUMULATIVE_FROM_DIGITS = prove
 (`!n. zdigitsum (zencode n) 0=zcumulative n`,
  GEN_TAC THEN MP_TAC(SPEC `zencode n` ZDIGIT_SUM_CORRECT) THEN
  REWRITE_TAC[ZENCODE_CANONICAL;ZVALUE_ENCODE] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[ADD_CLAUSES;MULT_CLAUSES]);;

let ZCUMULATIVE_HUNDRED = prove
 (`zcumulative 100=261`,
  ONCE_REWRITE_TAC[GSYM ZCUMULATIVE_FROM_DIGITS] THEN REWRITE_TAC[ZENCODE_HUNDRED;zdigitsum] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC DEPTH_CONV zfib_conv THENC NUM_REDUCE_CONV));;

(* A generating polynomial weights each representation by z to its length. *)
let zpoly = define
 `zpoly z 0= &1 /\ zpoly z 1= &1+z /\
  zpoly z (w+2)=zpoly z (SUC w)+z*zpoly z w:int`;;

let ZWIDTH_POLYNOMIAL = prove
 (`!z w. zweight z (zrows w)=zpoly z w`,
  GEN_TAC THEN MATCH_MP_TAC zinduct2 THEN
  SIMP_TAC[zpoly;ZWIDTH_STEP;zrows;zweight;LENGTH;INT_POW;ZWEIGHT_APPEND;ZWEIGHT_PREPEND] THEN INT_ARITH_TAC);;

let zprefix = new_definition `zprefix z n=zweight z (list_of_seq zencode n)`;;

let ZPREFIX_POLYNOMIAL_BLOCK = prove
 (`!z w n. n<=zfib(SUC w) ==> zprefix z (zfib(w+2)+n)=zpoly z w+z*zprefix z n`,
  SIMP_TAC[zprefix;ZPREFIX_ROWS_BLOCK;ZWEIGHT_APPEND;ZWEIGHT_PREPEND;ZWIDTH_POLYNOMIAL]);;

let zdigiteval = new_recursive_definition list_RECURSION
 `(!z. zdigiteval [] z= &0) /\
  (!i xs z. zdigiteval (CONS i xs) z=zpoly z (i-2)+z*zdigiteval xs z:int)`;;

let ZDIGIT_EVAL_CORRECT = prove
 (`!xs. zcan xs ==> !z. zdigiteval xs z=zprefix z (zval xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[zdigiteval;zprefix;zval;list_of_seq;zweight]; ALL_TAC] THEN
  DISCH_TAC THEN GEN_TAC THEN MP_TAC(SPECL [`h:num`;`t:num list`] ztail_fits) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MP_TAC(SPECL [`z:int`;`h-2`;`zval t`] ZPREFIX_POLYNOMIAL_BLOCK) THEN
  ASM_SIMP_TAC[ARITH_RULE `2<=h ==> (h-2)+2=h`;zdigiteval;zval] THEN MESON_TAC[]);;

let ZPREFIX_FROM_DIGITS = prove
 (`!z n. zprefix z n=zdigiteval (zencode n) z`,
  MESON_TAC[ZDIGIT_EVAL_CORRECT;ZENCODE_CANONICAL;ZVALUE_ENCODE]);;

let zeven = new_definition
 `zeven n=LENGTH(FILTER (\xs. EVEN(LENGTH xs)) (list_of_seq zencode n))`;;

let ZPARITY_DIFFERENCE = prove
 (`!n. zprefix (-- &1) n= (&2:int) * &(zeven n) - &n`,
  REWRITE_TAC[zprefix;zeven;ZPARITY_COUNT;LENGTH_LIST_OF_SEQ]);;

let zphase = new_definition
 `zphase w=if w MOD 6=0 \/ w MOD 6=5 then &1
           else if w MOD 6=2 \/ w MOD 6=3 then -- &1 else &0:int`;;

let ZPARITY_CYCLE = prove
 (`!w. zpoly (-- &1) w=zphase w`,
  GEN_TAC THEN REWRITE_TAC[GSYM ZWIDTH_POLYNOMIAL;zphase] THEN
  GEN_REWRITE_TAC LAND_CONV [ZPARITY_RESIDUE] THEN
  SUBGOAL_THEN `w MOD 6=0 \/ w MOD 6=1 \/ w MOD 6=2 \/ w MOD 6=3 \/ w MOD 6=4 \/ w MOD 6=5`
   (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
   [MP_TAC(SPECL [`w:num`;`6`] DIVISION) THEN ARITH_TAC;
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC] THEN
  REWRITE_TAC[ZPARITY_SEEDS;ARITH]);;

let ZFIBONACCI_PARITY_BALANCE = prove
 (`!w. (&2:int) * &(zeven(zfib(w+2))) - &(zfib(w+2))=zphase w`,
  REWRITE_TAC[GSYM ZPARITY_DIFFERENCE;zprefix;zrows_ordered;ZWIDTH_POLYNOMIAL;ZPARITY_CYCLE]);;

let zphase_bound = prove
 (`!w. abs(zphase w)<= &1`,GEN_TAC THEN REWRITE_TAC[zphase] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV);;

let ZPARITY_DIGIT_BOUND = prove
 (`!xs. abs(zdigiteval xs (-- &1))<= &(LENGTH xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[zdigiteval;LENGTH;ZPARITY_CYCLE;GSYM INT_OF_NUM_SUC] THEN
  MP_TAC(SPEC `h-2` zphase_bound) THEN ASM_INT_ARITH_TAC);;

let ZPREFIX_PARITY_BOUND = prove
 (`!n. abs((&2:int) * &(zeven n) - &n)<= &(LENGTH(zencode n))`,
  REWRITE_TAC[GSYM ZPARITY_DIFFERENCE;ZPREFIX_FROM_DIGITS;ZPARITY_DIGIT_BOUND]);;

let zchain = new_recursive_definition num_RECURSION
 `(!b. zchain 0 b=[]) /\ (!m b. zchain (SUC m) b=CONS (6*m+b+3) (CONS (6*m+b) (zchain m b)))`;;

let ZPARITY_CHAIN_VALID = prove
 (`!m b. 2<=b ==> zlegal ((6*m+b)-1) (zchain m b) /\ LENGTH(zchain m b)=2*m`,
  INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[zchain;zlegal;LENGTH] THEN ASM_ARITH_TAC);;

let ZPARITY_CHAIN_VALUES = prove
 (`!m. zdigiteval (zchain m 5) (-- &1)= &2 * &m /\
       zdigiteval (zchain m 2) (-- &1)= -- &2 * &m`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[zchain;zdigiteval;ZPARITY_CYCLE;GSYM INT_OF_NUM_SUC;zphase;
    ARITH_RULE `((6*m+5)+3)-2=6*m+6 /\ (6*m+5)-2=6*m+3 /\
                ((6*m+2)+3)-2=6*m+3 /\ (6*m+2)-2=6*m`;
    MOD_MULT_ADD;MOD_MULT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `(6*m+8)-2=6*m+6 /\ (6*m+5)-2=6*m+3`;MOD_MULT_ADD;ARITH] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let ZPARITY_BOUND_ATTAINED = prove
 (`!m. ?a b. LENGTH(zencode a)=2*m /\ LENGTH(zencode b)=2*m /\
    (&2:int) * &(zeven a) - &a= &2 * &m /\ (&2:int) * &(zeven b) - &b= -- &2 * &m`,
  GEN_TAC THEN MAP_EVERY EXISTS_TAC [`zval(zchain m 5)`;`zval(zchain m 2)`] THEN
  MP_TAC(SPECL [`m:num`;`5`] ZPARITY_CHAIN_VALID) THEN MP_TAC(SPECL [`m:num`;`2`] ZPARITY_CHAIN_VALID) THEN
  REWRITE_TAC[ARITH;GSYM ZPARITY_DIFFERENCE;ZPREFIX_FROM_DIGITS] THEN
  MESON_TAC[zcan;ZENCODE_VALUE;ZPARITY_CHAIN_VALUES]);;

(* Any desired contribution -1, 0 or 1 can be placed above the existing digits. *)
let zphase_lift = prove
 (`!q s. -- &1<=s /\ s<= &1 ==> ?i. 2<=i /\ q<=i-1 /\ zphase(i-2)=s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:int)= -- &1 \/ s= &0 \/ s= &1` (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
   [ASM_CASES_TAC `s< &0:int` THENL [DISJ1_TAC THEN ASM_INT_ARITH_TAC; DISJ2_TAC] THEN
    ASM_CASES_TAC `&0:int<s` THENL [DISJ2_TAC THEN ASM_INT_ARITH_TAC; DISJ1_TAC THEN ASM_INT_ARITH_TAC];
    EXISTS_TAC `6*q+4`;
    EXISTS_TAC `6*q+3`;
    EXISTS_TAC `6*q+2`] THEN
  REWRITE_TAC[zphase;ARITH_RULE `(6*q+4)-2=6*q+2 /\ (6*q+3)-2=6*q+1 /\ (6*q+2)-2=6*q`;
              MOD_MULT_ADD;MOD_MULT;ARITH] THEN ARITH_TAC);;

let ZPARITY_EXTEND = prove
 (`!xs s. zcan xs /\ -- &1<=s /\ s<= &1 ==>
   ?i. zcan(CONS i xs) /\ zdigiteval (CONS i xs) (-- &1)=s-zdigiteval xs (-- &1)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[zcan] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `q:num`) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`q:num`;`s:int`] zphase_lift) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `i:num` THEN
  REWRITE_TAC[GSYM zcan;zcan_cons;zdigiteval;ZPARITY_CYCLE] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[zlegal_widen]; ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let ZPARITY_DIGIT_SPECTRUM = prove
 (`!k d. --(&k)<=d /\ d<= &k ==>
   ?xs. zcan xs /\ LENGTH xs=k /\ zdigiteval xs (-- &1)=d`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `[]:num list` THEN
    REWRITE_TAC[prove(`zcan []`,REWRITE_TAC[zcan;zlegal]);LENGTH;zdigiteval] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN STRIP_TAC THEN
  ABBREV_TAC `s:int=if (d:int)< &0 then -- &1 else if &0<d then &1 else &0` THEN
  SUBGOAL_THEN `-- (&1:int)<=s /\ s<= &1 /\ --(&k)<=s-d /\ s-d<= &k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s-d:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:num list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`xs:num list`;`s:int`] ZPARITY_EXTEND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CONS (i:num) xs` THEN ASM_REWRITE_TAC[LENGTH] THEN INT_ARITH_TAC);;

let ZPREFIX_PARITY_SPECTRUM = prove
 (`!k d. (?n. LENGTH(zencode n)=k /\ (&2:int) * &(zeven n) - &n=d) <=> abs d<= &k`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `n:num` ZPREFIX_PARITY_BOUND) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MP_TAC(SPECL [`k:num`;`d:int`] ZPARITY_DIGIT_SPECTRUM) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN DISCH_THEN(X_CHOOSE_THEN `xs:num list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `zval xs` THEN ASM_SIMP_TAC[GSYM ZPARITY_DIFFERENCE;ZPREFIX_FROM_DIGITS;ZENCODE_VALUE]]);;
