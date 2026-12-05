(* Rational brackets produced by positive Pell units.  All comparisons use
   integer cross-products of the endpoint and candidate coordinates. *)
prioritize_int();;
let pbracket = new_definition
  `pbracket (d:int) x y p q <=> &0<x*p-d*y*q /\ &0<x*q-y*p`;;

let PELL_BRACKET_ERRORS = prove
  (`!d x y:int. x pow 2-d*y pow 2= &1 ==>
    x*x-(d*y)*y= &1 /\ (d*y) pow 2-d*x pow 2= --d`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
   POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let PELL_BRACKET_NORM = prove
  (`!d x y u v:int. x pow 2-d*y pow 2= &1 ==>
    (d*y*u+x*v) pow 2-d*(x*u+y*v) pow 2=v pow 2-d*u pow 2`,
   REPEAT GEN_TAC THEN CONV_TAC INT_RING);;

let pbracket_inverse = prove
  (`!d x y p q:int. x pow 2-d*y pow 2= &1 ==>
    p=d*y*(x*q-y*p)+x*(x*p-d*y*q) /\ q=x*(x*q-y*p)+y*(x*p-d*y*q)`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let pbracket_forward = prove
  (`!d x y u v:int. x pow 2-d*y pow 2= &1 ==>
    x*(d*y*u+x*v)-d*y*(x*u+y*v)=v /\ x*(x*u+y*v)-y*(d*y*u+x*v)=u`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let pbracket_coordinates = prove
  (`!d x y p q. x pow 2-d*y pow 2= &1 ==> (pbracket d x y p q <=>
    ?u v:int. &0<u /\ &0<v /\ p=d*y*u+x*v /\ q=x*u+y*v)`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[pbracket] THEN EQ_TAC THENL
    [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`x*q-y*p:int`;`x*p-d*y*q:int`] THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC pbracket_inverse THEN ASM_REWRITE_TAC[];
     DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC)) THEN
     ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[pbracket_forward]]);;

let PELL_BRACKET_PARAMETERIZATION = prove
  (`!d x y p q r. x pow 2-d*y pow 2= &1 ==>
    (pbracket d x y p q /\ p pow 2-d*q pow 2=r <=>
     ?u v:int. &0<u /\ &0<v /\ p=d*y*u+x*v /\ q=x*u+y*v /\ v pow 2-d*u pow 2=r)`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[pbracket_coordinates] THEN
   EQ_TAC THENL
    [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC)) MP_TAC) THEN
     ASM_SIMP_TAC[PELL_BRACKET_NORM] THEN DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`u:int`;`v:int`] THEN ASM_REWRITE_TAC[];
     DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC)) THEN
     ASM_SIMP_TAC[PELL_BRACKET_NORM] THEN MAP_EVERY EXISTS_TAC [`u:int`;`v:int`] THEN ASM_REWRITE_TAC[]]);;

let PELL_BRACKET_MINIMUM = prove
  (`!d x y. &0<x /\ &0<y /\ x pow 2-d*y pow 2= &1 ==>
    pbracket d x y (d*y+x) (x+y) /\
    (!p q. pbracket d x y p q ==> x+y<=q /\ (q=x+y ==> p=d*y+x))`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[pbracket_coordinates] THEN CONJ_TAC THENL
    [MAP_EVERY EXISTS_TAC [`&1:int`;`&1:int`] THEN INT_ARITH_TAC;
     REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC)) THEN
     SUBGOAL_THEN `&0<=(x- &1)*(u- &1) /\ &0<=(y- &1)*(v- &1)` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC THEN
       SUBGOAL_THEN `u= &1 /\ v= &1` STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ASM_REWRITE_TAC[INT_MUL_RID]]]]);;

let PELL_BRACKET_SPECTRUM = prove
  (`!d x y q. x pow 2-d*y pow 2= &1 ==> ((?p. pbracket d x y p q) <=>
    ?i j:int. &0<=i /\ &0<=j /\ q=x+y+x*i+y*j)`,
   REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[pbracket_coordinates] THEN EQ_TAC THENL
    [DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC))) THEN
     MAP_EVERY EXISTS_TAC [`u- &1:int`;`v- &1:int`] THEN ASM_INT_ARITH_TAC;
     DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC)) THEN
     MAP_EVERY EXISTS_TAC [`d*y*(i+ &1)+x*(j+ &1):int`;`i+ &1:int`;`j+ &1:int`] THEN ASM_INT_ARITH_TAC]);;

let PELL_BRACKET_REFINE = prove
  (`!d x y X Y:int. &0<d /\ &0<x /\ &0<y /\ x pow 2-d*y pow 2= &1 /\
    X=x pow 2+d*y pow 2 /\ Y= &2*x*y ==>
    X pow 2-d*Y pow 2= &1 /\ pbracket d x y (d*Y) X /\ pbracket d x y X Y`,
   REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[pbracket_coordinates] THEN REPEAT CONJ_TAC THENL
    [UNDISCH_TAC `x pow 2-d*y pow 2= &1` THEN CONV_TAC INT_RING;
     MAP_EVERY EXISTS_TAC [`x:int`;`d*y:int`] THEN ASM_SIMP_TAC[INT_LT_MUL] THEN CONJ_TAC THEN CONV_TAC INT_RING;
     MAP_EVERY EXISTS_TAC [`y:int`;`x:int`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC INT_RING]);;
prioritize_num();;

(* Determinants for second-order linear recurrences with integer coefficients. *)
let det_follows = new_definition
 `det_follows (p:int) q (u:num->int) <=> !n. u(n+2)=p*u(n+1)+q*u n`;;
let det_adjacent = new_definition
 `det_adjacent (u:num->int) v n=u n*v(n+1)-u(n+1)*v n`;;
let det_sequence = define
 `det_sequence (a:int) b 0=a /\ det_sequence a b 1=b /\
  det_sequence a b (n+2)=det_sequence a b n+det_sequence a b (n+1)`;;
let det_fundamental = define
 `det_fundamental (p:int) q 0= &0 /\ det_fundamental p q 1= &1 /\
  det_fundamental p q (n+2)=p*det_fundamental p q (n+1)+q*det_fundamental p q n`;;

let det_shifted_sequence = prove
 (`!p q u i. det_follows p q u ==> det_follows p q (\k. u(i+k))`,
  REWRITE_TAC[det_follows;ADD_ASSOC] THEN MESON_TAC[]);;

let DET_STEP = prove
 (`!p q u v n. det_follows p q u /\ det_follows p q v ==>
     det_adjacent u v (n+1)= --q*det_adjacent u v n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_follows;det_adjacent] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n+1)+1=n+2`] THEN CONV_TAC INT_RING);;

let DET_SHIFT = prove
 (`!p q u v n. det_follows p q u /\ det_follows p q v ==>
    !k. det_adjacent u v (n+k)=(--q) pow k*det_adjacent u v n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;INT_POW;INT_MUL_LID];
    REWRITE_TAC[ARITH_RULE `n+SUC k=(n+k)+1`;INT_POW] THEN
    MP_TAC(SPECL [`p:int`;`q:int`;`u:num->int`;`v:num->int`;`n+k:num`] DET_STEP) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING]);;

let DET_INITIAL = prove
 (`!p q u v n. det_follows p q u /\ det_follows p q v ==>
   det_adjacent u v n=(--q) pow n*(u 0*v 1-u 1*v 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` (MATCH_MP (SPECL [`p:int`;`q:int`;`u:num->int`;`v:num->int`;`0`] DET_SHIFT)
    (ASSUME `det_follows p q u /\ det_follows p q v`))) THEN REWRITE_TAC[ADD_CLAUSES;det_adjacent]);;

let DET_ZERO_PERSISTS = prove
 (`!p q u v n k. det_follows p q u /\ det_follows p q v /\ det_adjacent u v n= &0 ==>
    det_adjacent u v (n+k)= &0`, MESON_TAC[DET_SHIFT;INT_MUL_RZERO]);;

let DET_CASSINI_GENERAL = prove
 (`!p q u n. det_follows p q u ==> u n*u(n+2)-u(n+1) pow 2=(--q) pow n*(u 0*u 2-u 1 pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPECL [`p:int`;`q:int`;`u:num->int`;`\k:num. (u:num->int)(1+k)`;`n:num`] DET_INITIAL) THEN
  ASSUME_TAC(MATCH_MP (SPECL [`p:int`;`q:int`;`u:num->int`;`1`] det_shifted_sequence) (ASSUME `det_follows p q u`)) THEN
  ASM_REWRITE_TAC[det_adjacent;ARITH_RULE `1+(n+1)=n+2`;ADD_CLAUSES;INT_POW_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_SYM]);;

let DET_QUADRATIC_INVARIANT = prove
 (`!p q u n. det_follows p q u ==> u(n+1) pow 2-p*u n*u(n+1)-q*(u n) pow 2 =
    (--q) pow n*(u 1 pow 2-p*u 0*u 1-q*(u 0) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(MATCH_MP (SPECL [`p:int`;`q:int`;`u:num->int`;`n:num`] DET_CASSINI_GENERAL)
    (ASSUME `det_follows p q u`)) THEN
  FIRST_ASSUM(fun th -> let recu=REWRITE_RULE[det_follows] th in REWRITE_TAC[SPEC `n:num` recu;REWRITE_RULE[ADD_CLAUSES] (SPEC `0` recu)]) THEN
  CONV_TAC INT_RING);;

let DET_SEQ_FOLLOWS = prove
 (`!a b. det_follows (&1) (&1) (det_sequence a b)`,
  REWRITE_TAC[det_follows;det_sequence;INT_MUL_LID;INT_ADD_SYM]);;

let DET_FIB_CASSINI = prove
 (`!n. det_sequence (&0) (&1) n*det_sequence (&0) (&1) (n+2)-det_sequence (&0) (&1) (n+1) pow 2= --((-- &1) pow n)`,
  GEN_TAC THEN MP_TAC(SPECL [`&1:int`;`&1:int`;`det_sequence (&0) (&1)`;`n:num`] DET_CASSINI_GENERAL) THEN
  REWRITE_TAC[DET_SEQ_FOLLOWS;det_sequence;INT_MUL_LZERO] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let det_sequence_two = REWRITE_RULE[ADD_CLAUSES;CONJUNCT1 det_sequence;CONJUNCT1(CONJUNCT2 det_sequence)] (INST [`0`,`n:num`] (CONJUNCT2(CONJUNCT2 det_sequence)));;

let DET_LUCAS_CASSINI = prove
 (`!n. det_sequence (&2) (&1) n*det_sequence (&2) (&1) (n+2)-det_sequence (&2) (&1) (n+1) pow 2= &5*(-- &1) pow n`,
  GEN_TAC THEN MP_TAC(SPECL [`&1:int`;`&1:int`;`det_sequence (&2) (&1)`;`n:num`] DET_CASSINI_GENERAL) THEN
  REWRITE_TAC[DET_SEQ_FOLLOWS;det_sequence;det_sequence_two] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let DET_FIB_LUCAS_DET = prove
 (`!n. det_adjacent (det_sequence (&0) (&1)) (det_sequence (&2) (&1)) n= -- &2*(-- &1) pow n`,
  GEN_TAC THEN MP_TAC(SPECL [`&1:int`;`&1:int`;`det_sequence (&0) (&1)`;`det_sequence (&2) (&1)`;`n:num`] DET_INITIAL) THEN
  REWRITE_TAC[DET_SEQ_FOLLOWS;det_sequence] THEN INT_ARITH_TAC);;

let det_two_induct = prove
 (`!P:num->bool. P 0 /\ P 1 /\ (!n. P n /\ P(n+1) ==> P(n+2)) ==> !n. P n`,
  GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `!n. P n /\ P(n+1)` (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES;ADD1;ARITH_RULE `SUC n+1=n+2`;ARITH_RULE `(n+1)+1=n+2`] THEN ASM_MESON_TAC[]);;

let DET_GENERAL_GAP = prove
 (`!p q u v n. det_follows p q u /\ det_follows p q v ==> !r.
    u n*v(n+r)-u(n+r)*v n=det_fundamental p q r*det_adjacent u v n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_follows] THEN STRIP_TAC THEN MATCH_MP_TAC det_two_induct THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;det_fundamental] THEN INT_ARITH_TAC;
    REWRITE_TAC[det_fundamental;det_adjacent;INT_MUL_LID];
    GEN_TAC THEN DISCH_THEN(LABEL_TAC "previous") THEN REWRITE_TAC[ADD_ASSOC;det_fundamental] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "previous" MP_TAC THEN REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC INT_RING]);;

let DET_SHIFTED_MINOR = prove
 (`!p q u v n i j. det_follows p q u /\ det_follows p q v ==>
    u(i+n)*v(n+j)-u(i+n+j)*v n=
      (--q) pow n*det_fundamental p q j*(u i*v 1-u(i+1)*v 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP (SPECL [`p:int`;`q:int`;`u:num->int`;`i:num`] det_shifted_sequence) (ASSUME `det_follows p q u`)) THEN
  MP_TAC(SPEC `j:num` (MATCH_MP (SPECL [`p:int`;`q:int`;`\k:num. (u:num->int)(i+k)`;`v:num->int`;`n:num`] DET_GENERAL_GAP)
    (CONJ (ASSUME `det_follows p q (\k. u(i+k))`) (ASSUME `det_follows p q v`)))) THEN
  ASM_SIMP_TAC[MATCH_MP (SPECL [`p:int`;`q:int`;`\k:num. (u:num->int)(i+k)`;`v:num->int`;`n:num`] DET_INITIAL)
    (CONJ (ASSUME `det_follows p q (\k. u(i+k))`) (ASSUME `det_follows p q v`));ADD_CLAUSES;ADD_ASSOC] THEN
  CONV_TAC INT_RING);;

let DET_RECURRENCE_VAJDA = prove
 (`!p q u n i j. det_follows p q u ==>
    u(n+i)*u(n+j)-u n*u(n+i+j)=(--q) pow n*det_fundamental p q i*det_fundamental p q j*
      (u 1 pow 2-u 0*u 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:int`;`q:int`;`u:num->int`;`u:num->int`;`n:num`;`i:num`;`j:num`] DET_SHIFTED_MINOR) THEN
  ASSUME_TAC(MATCH_MP (SPECL [`p:int`;`q:int`;`u:num->int`;`1`] det_shifted_sequence) (ASSUME `det_follows p q u`)) THEN
  MP_TAC(SPEC `i:num` (MATCH_MP (SPECL [`p:int`;`q:int`;`u:num->int`;`\k:num. (u:num->int)(1+k)`;`0`] DET_GENERAL_GAP)
    (CONJ (ASSUME `det_follows p q u`) (ASSUME `det_follows p q (\k. u(1+k))`)))) THEN
  ASM_REWRITE_TAC[det_adjacent;ADD_CLAUSES;ARITH_RULE `1+1=2`;ADD_ASSOC] THEN
  REWRITE_TAC[ARITH_RULE `i+n=n+i:num`] THEN CONV_TAC INT_RING);;

let DET_RECURRENCE_CATALAN = prove
 (`!p q u n r. det_follows p q u ==> u(n+r) pow 2-u n*u(n+2*r)=
    (--q) pow n*det_fundamental p q r pow 2*(u 1 pow 2-u 0*u 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:int`;`q:int`;`u:num->int`;`n:num`;`r:num`;`r:num`] DET_RECURRENCE_VAJDA) THEN
  ASM_REWRITE_TAC[ARITH_RULE `n+2*r=n+r+r`] THEN CONV_TAC INT_RING);;

let det_fibonacci_fundamental = prove
 (`!r. det_fundamental (&1) (&1) r=det_sequence (&0) (&1) r`,
  MATCH_MP_TAC det_two_induct THEN REWRITE_TAC[det_fundamental;det_sequence] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let DET_DET_GAP = prove
 (`!u v n r. det_follows (&1) (&1) u /\ det_follows (&1) (&1) v ==>
   u n*v(n+r)-u(n+r)*v n=det_sequence (&0) (&1) r*det_adjacent u v n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `r:num` (MATCH_MP (SPECL [`&1:int`;`&1:int`;`u:num->int`;`v:num->int`;`n:num`] DET_GENERAL_GAP)
    (ASSUME `det_follows (&1) (&1) u /\ det_follows (&1) (&1) v`))) THEN REWRITE_TAC[det_fibonacci_fundamental]);;

let DET_DOCAGNE = prove
 (`!m n. det_sequence (&0) (&1) (m+n)*det_sequence (&0) (&1) (n+1)-
    det_sequence (&0) (&1) ((m+n)+1)*det_sequence (&0) (&1) n=(-- &1) pow n*det_sequence (&0) (&1) m`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`&1:int`;`&1:int`;`det_sequence (&0) (&1)`;`det_sequence (&0) (&1)`;
    `n:num`;`m:num`;`1`] DET_SHIFTED_MINOR) THEN
  REWRITE_TAC[DET_SEQ_FOLLOWS;ADD_ASSOC;det_fundamental;CONJUNCT1 det_sequence;CONJUNCT1(CONJUNCT2 det_sequence)] THEN
  CONV_TAC INT_RING);;

let DET_VAJDA = prove
 (`!n i j. det_sequence (&0) (&1) (n+i)*det_sequence (&0) (&1) (n+j)-
    det_sequence (&0) (&1) n*det_sequence (&0) (&1) (n+i+j)=
    (-- &1) pow n*det_sequence (&0) (&1) i*det_sequence (&0) (&1) j`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`&1:int`;`&1:int`;`det_sequence (&0) (&1)`;`n:num`;`i:num`;`j:num`] DET_RECURRENCE_VAJDA) THEN
  REWRITE_TAC[DET_SEQ_FOLLOWS;det_fibonacci_fundamental;CONJUNCT1 det_sequence;CONJUNCT1(CONJUNCT2 det_sequence)] THEN
  CONV_TAC INT_RING);;

let DET_CATALAN = prove
 (`!n r. det_sequence (&0) (&1) (n+r) pow 2-det_sequence (&0) (&1) n*det_sequence (&0) (&1) (n+2*r)=
    (-- &1) pow n*det_sequence (&0) (&1) r pow 2`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`&1:int`;`&1:int`;`det_sequence (&0) (&1)`;`n:num`;`r:num`] DET_RECURRENCE_CATALAN) THEN
  REWRITE_TAC[DET_SEQ_FOLLOWS;det_fibonacci_fundamental;CONJUNCT1 det_sequence;CONJUNCT1(CONJUNCT2 det_sequence)] THEN
  CONV_TAC INT_RING);;

(* Cross-products give integer coordinates for the neighboring fractions. *)
let det_cross = new_definition `det_cross (a:int) b c d=b*c-a*d`;;
let det_inside = new_definition
 `det_inside a b p q c d <=> &0<det_cross a b p q /\ &0<det_cross p q c d`;;
let det_between = new_definition
 `det_between a b p q c d <=> det_inside a b p q c d \/ det_inside c d p q a b`;;

let DET_NEIGHBOR_COORDINATES = prove
 (`!a b c d p q. det_cross a b c d= &1 ==>
   p=a*det_cross p q c d+c*det_cross a b p q /\ q=b*det_cross p q c d+d*det_cross a b p q`,
  REWRITE_TAC[det_cross] THEN CONV_TAC INT_RING);;

let DET_NEIGHBOR_INVERSE = prove
 (`!a b c d u v. det_cross a b c d= &1 ==>
   det_cross (a*u+c*v) (b*u+d*v) c d=u /\ det_cross a b (a*u+c*v) (b*u+d*v)=v`,
  REWRITE_TAC[det_cross] THEN CONV_TAC INT_RING);;

let DET_INTERVAL_PARAMETERIZATION = prove
 (`!a b c d p q. det_cross a b c d= &1 ==> (det_inside a b p q c d <=>
   ?u v:int. &0<u /\ &0<v /\ p=a*u+c*v /\ q=b*u+d*v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[det_inside] THEN EQ_TAC THENL
   [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`det_cross p q c d`;`det_cross a b p q`] THEN
    ASM_MESON_TAC[DET_NEIGHBOR_COORDINATES];
    DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[DET_NEIGHBOR_INVERSE]]);;

let DET_MEDIANT_CHILDREN = prove
 (`!a b c d. det_cross a b (a+c) (b+d)=det_cross a b c d /\ det_cross (a+c) (b+d) c d=det_cross a b c d`,
  REWRITE_TAC[det_cross] THEN CONV_TAC INT_RING);;

let DET_MEDIANT_COMPARE = prove
 (`!a b c d p q. det_cross (a+c) (b+d) p q=det_cross a b p q-det_cross p q c d`,
  REWRITE_TAC[det_cross] THEN CONV_TAC INT_RING);;

let DET_NEIGHBOR_MINIMUM = prove
 (`!a b c d p q. &0<b /\ &0<d /\ det_cross a b c d= &1 /\ det_inside a b p q c d ==>
      b+d<=q /\ (q=b+d ==> p=a+c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`;`b:int`;`c:int`;`d:int`;`p:int`;`q:int`] DET_INTERVAL_PARAMETERIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `&0<=(b- &1)*(u- &1) /\ &0<=(d- &1)*(v- &1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC;DISCH_TAC THEN
    SUBGOAL_THEN `u= &1 /\ v= &1` STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC;ASM_REWRITE_TAC[INT_MUL_RID]]]);;

let det_oriented = prove
 (`!a b c d p q. &0<b /\ &0<d /\ &0<q /\ det_inside a b p q c d ==> &0<det_cross a b c d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_inside] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0<q*det_cross a b c d` ASSUME_TAC THENL
   [SUBGOAL_THEN `q*det_cross a b c d=b*det_cross p q c d+d*det_cross a b p q` SUBST1_TAC THENL
     [REWRITE_TAC[det_cross] THEN CONV_TAC INT_RING;ALL_TAC] THEN
    MATCH_MP_TAC INT_LT_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `&0<q*det_cross a b c d` THEN REWRITE_TAC[INT_MUL_POS_LT] THEN ASM_INT_ARITH_TAC]);;

let DET_UNSIGNED_MINIMUM = prove
 (`!a b c d p q. &0<b /\ &0<d /\ &0<q /\ (det_cross a b c d= &1 \/ det_cross a b c d= -- &1) /\
     det_between a b p q c d ==> b+d<=q /\ (q=b+d ==> p=a+c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_between] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "unit") DISJ_CASES_TAC)))) THENL
   [MATCH_MP_TAC DET_NEIGHBOR_MINIMUM THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0<det_cross a b c d` ASSUME_TAC THENL [ASM_MESON_TAC[det_oriented];ASM_INT_ARITH_TAC];
    MP_TAC(SPECL [`c:int`;`d:int`;`a:int`;`b:int`;`p:int`;`q:int`] DET_NEIGHBOR_MINIMUM) THEN
    SUBGOAL_THEN `det_cross c d a b= &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0<det_cross c d a b` ASSUME_TAC THENL [ASM_MESON_TAC[det_oriented];ALL_TAC] THEN
      USE_THEN "unit" MP_TAC THEN UNDISCH_TAC `&0<det_cross c d a b` THEN REWRITE_TAC[det_cross] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[INT_ADD_SYM]]]);;

let DET_DENOMINATOR_SPECTRUM = prove
 (`!a b c d q. det_cross a b c d= &1 ==> ((?p. det_inside a b p q c d) <=>
    ?i j:int. &0<=i /\ &0<=j /\ q=b+d+b*i+d*j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[DET_INTERVAL_PARAMETERIZATION] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`u- &1:int`;`v- &1:int`] THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a*(i+ &1)+c*(j+ &1):int`;`i+ &1:int`;`j+ &1:int`] THEN ASM_INT_ARITH_TAC]);;

let DET_COORDINATE_DIVISORS = prove
 (`!a b c d u v k:int. det_cross a b c d= &1 ==>
     (k divides (a*u+c*v) /\ k divides (b*u+d*v) <=> k divides u /\ k divides v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_cross] THEN CONV_TAC INTEGER_RULE);;

let DET_SECOND_DENOMINATOR = prove
 (`!a b c d. &0<b /\ &0<d /\ det_cross a b c d= &1 ==>
   (?p. det_inside a b p (b+d+min b d) c d) /\
   (!p q. det_inside a b p q c d /\ b+d<q ==> b+d+min b d<=q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[DET_DENOMINATOR_SPECTRUM] THEN REWRITE_TAC[INT_MIN] THEN COND_CASES_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`;`&0:int`];MAP_EVERY EXISTS_TAC [`&0:int`;`&1:int`]] THEN INT_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i j:int. &0<=i /\ &0<=j /\ q=b+d+b*i+d*j`
      (X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[DET_DENOMINATOR_SPECTRUM];ALL_TAC] THEN
    ASM_CASES_TAC `i= &0` THENL
     [SUBGOAL_THEN `&0<j` ASSUME_TAC THENL
       [ASM_CASES_TAC `j= &0` THENL
        [UNDISCH_TAC `q=b+d+b*i+d*j:int` THEN ASM_REWRITE_TAC[INT_MUL_RZERO] THEN ASM_INT_ARITH_TAC;ASM_INT_ARITH_TAC];ALL_TAC] THEN
      SUBGOAL_THEN `&0<=d*(j- &1)` ASSUME_TAC THENL [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;ALL_TAC] THEN
      UNDISCH_TAC `q=b+d+b*i+d*j:int` THEN ASM_REWRITE_TAC[INT_MUL_RZERO] THEN ASM_INT_ARITH_TAC;
      SUBGOAL_THEN `&0<=b*(i- &1) /\ &0<=d*j` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]]]);;

let det_fib = new_definition `det_fib=det_sequence (&0) (&1)`;;

let det_fib_small = prove
 (`det_fib 0= &0 /\ det_fib 1= &1 /\ det_fib 2= &1`,
  REWRITE_TAC[det_fib;det_sequence;det_sequence_two] THEN INT_ARITH_TAC);;

let det_fib_offsets = prove
 (`!n. det_fib(n+3)=det_fib(n+1)+det_fib(n+2) /\ det_fib(n+4)=det_fib(n+2)+det_fib(n+3)`,
  GEN_TAC THEN MP_TAC(GEN_REWRITE_RULE I [det_follows] (SPECL [`&0:int`;`&1:int`] DET_SEQ_FOLLOWS)) THEN
  REWRITE_TAC[GSYM det_fib;INT_MUL_LID] THEN DISCH_THEN(fun th -> MP_TAC(SPEC `n+1:num` th) THEN MP_TAC(SPEC `n+2:num` th)) THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let det_fib_pos = prove
 (`!n. &0<det_fib(n+1)`,
  MATCH_MP_TAC det_two_induct THEN REWRITE_TAC[ADD_CLAUSES;ARITH_RULE `1+1=2`;det_fib_small;INT_LT_01] THEN
  GEN_TAC THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[det_fib_offsets] THEN INT_ARITH_TAC);;

let DET_FIB_FRACTION_UNIT = prove
 (`!n. det_cross (det_fib(n+2)) (det_fib(n+1)) (det_fib(n+3)) (det_fib(n+2))=(-- &1) pow n`,
  GEN_TAC THEN MP_TAC(SPEC `n+1:num` DET_FIB_CASSINI) THEN
  REWRITE_TAC[GSYM det_fib;det_cross;GSYM ADD_ASSOC;INT_POW_ADD;INT_POW_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_RING);;

let det_fib_gap = new_definition
 `det_fib_gap n p q=det_between (det_fib(n+2)) (det_fib(n+1)) p q (det_fib(n+3)) (det_fib(n+2))`;;

let det_mediant_inside = prove
 (`!a b c d. det_cross a b c d= &1 \/ det_cross a b c d= -- &1 ==>
    det_between a b (a+c) (b+d) c d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_cross;det_between;det_inside] THEN INT_ARITH_TAC);;

let DET_FIB_MEDIANT_INSIDE = prove
 (`!n. det_fib_gap n (det_fib(n+4)) (det_fib(n+3))`,
  GEN_TAC THEN REWRITE_TAC[det_fib_gap] THEN
  MP_TAC(SPECL [`det_fib(n+2)`;`det_fib(n+1)`;`det_fib(n+3)`;`det_fib(n+2)`] det_mediant_inside) THEN
  REWRITE_TAC[DET_FIB_FRACTION_UNIT;INT_POW_NEG;INT_POW_ONE] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL det_fib_offsets));GSYM(CONJUNCT2(SPEC_ALL det_fib_offsets))] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let DET_FIB_FRACTION_MINIMUM = prove
 (`!n p q. &0<q /\ det_fib_gap n p q ==> det_fib(n+3)<=q /\ (q=det_fib(n+3) ==> p=det_fib(n+4))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_fib_gap] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`det_fib(n+2)`;`det_fib(n+1)`;`det_fib(n+3)`;`det_fib(n+2)`;`p:int`;`q:int`] DET_UNSIGNED_MINIMUM) THEN
  SUBGOAL_THEN `&0<det_fib(n+2)` ASSUME_TAC THENL [MP_TAC(SPEC `n+1:num` det_fib_pos) THEN REWRITE_TAC[GSYM ADD_ASSOC;ARITH_RULE `1+1=2`];ALL_TAC] THEN
  ASM_REWRITE_TAC[det_fib_pos;DET_FIB_FRACTION_UNIT;INT_POW_NEG;INT_POW_ONE;
    GSYM(CONJUNCT1(SPEC_ALL det_fib_offsets));GSYM(CONJUNCT2(SPEC_ALL det_fib_offsets))] THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let DET_FIB_FRACTION_THRESHOLD = prove
 (`!n cap. (?p q. &0<q /\ q<=cap /\ det_fib_gap n p q) <=> det_fib(n+3)<=cap`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [MESON_TAC[DET_FIB_FRACTION_MINIMUM;INT_LE_TRANS];DISCH_TAC THEN
   MAP_EVERY EXISTS_TAC [`det_fib(n+4)`;`det_fib(n+3)`] THEN ASM_REWRITE_TAC[DET_FIB_MEDIANT_INSIDE] THEN
   MP_TAC(SPEC `n+2:num` det_fib_pos) THEN REWRITE_TAC[GSYM ADD_ASSOC;ARITH_RULE `2+1=3`]]);;

(* A list of left/right choices denotes a Stern--Brocot interval.
   Recover the choices from the two positive mediant coefficients. *)

(* Stern-Brocot paths, coordinate recovery and the sharp denominator bound. *)
let det_weights = new_recursive_definition list_RECURSION
 `det_weights []=(&1:int,&1:int) /\
  (!side rest. det_weights (CONS side rest)=
    if side then (FST(det_weights rest),FST(det_weights rest)+SND(det_weights rest))
    else (FST(det_weights rest)+SND(det_weights rest),SND(det_weights rest)))`;;

let det_search = new_recursive_definition num_RECURSION
 `(!u v:int. det_search 0 u v=[]:bool list) /\
  (!n u v. det_search (SUC n) u v=
    if v<u then CONS F (det_search n (u-v) v)
    else if u<v then CONS T (det_search n u (v-u)) else [])`;;

let det_fraction_walk = new_recursive_definition list_RECURSION
 `(!a:int. !b c d:int. det_fraction_walk [] a b c d=(a+c,b+d)) /\
  (!side rest a b c d. det_fraction_walk (CONS side rest) a b c d=
    if side then det_fraction_walk rest (a+c) (b+d) c d else det_fraction_walk rest a b (a+c) (b+d))`;;

let det_primitive = new_definition
 `det_primitive (u:int) v <=> !k:int. &0<k /\ k divides u /\ k divides v ==> k= &1`;;

let DET_WEIGHTS_POSITIVE = prove
 (`!path. &0<FST(det_weights path) /\ &0<SND(det_weights path)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[det_weights;FST;SND] THENL
   [INT_ARITH_TAC;BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[FST;SND] THEN ASM_INT_ARITH_TAC]);;

let DET_SEARCH_WEIGHTS = prove
 (`!path fuel. LENGTH path<=fuel ==> det_search fuel (FST(det_weights path)) (SND(det_weights path))=path`,
  LIST_INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[det_search;det_weights;FST;SND;INT_LT_REFL];
    INDUCT_TAC THEN REWRITE_TAC[LENGTH;LE_SUC;ARITH_RULE `~(SUC n<=0)`] THEN
    DISCH_TAC THEN MP_TAC(SPEC `t:bool list` DET_WEIGHTS_POSITIVE) THEN STRIP_TAC THEN
    SUBGOAL_THEN `det_search fuel (FST(det_weights t)) (SND(det_weights t))=t` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `~(SND(det_weights t)< &0)` ASSUME_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC] THEN
    BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[det_weights;FST;SND;det_search;
      INT_ARITH `u<u+v <=> &0<v`;INT_ARITH `v<u+v <=> &0<u`;INT_ARITH `u+v<u <=> v< &0`;
      INT_ARITH `(u+v)-v=u:int`;INT_ARITH `(u+v)-u=v:int`] THEN ASM_INT_ARITH_TAC]);;

let DET_WEIGHTS_INJECTIVE = prove
 (`!x y. det_weights x=det_weights y ==> x=y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:bool list`;`LENGTH(x:bool list)+LENGTH(y:bool list)`] DET_SEARCH_WEIGHTS) THEN
  MP_TAC(SPECL [`y:bool list`;`LENGTH(x:bool list)+LENGTH(y:bool list)`] DET_SEARCH_WEIGHTS) THEN
  ASM_REWRITE_TAC[ARITH_RULE `a<=a+b /\ b<=a+b`] THEN MESON_TAC[]);;

let det_primitive_euclid = prove
 (`!u v. (det_primitive (u-v) v <=> det_primitive u v) /\ (det_primitive u (v-u) <=> det_primitive u v)`,
  REWRITE_TAC[det_primitive;INTEGER_RULE `(k:int) divides (u-v) /\ k divides v <=> k divides u /\ k divides v`;
    INTEGER_RULE `(k:int) divides u /\ k divides (v-u) <=> k divides u /\ k divides v`]);;

let DET_SEARCH_RECONSTRUCT = prove
 (`!fuel u v. &0<u /\ &0<v /\ det_primitive u v /\ u+v<= &fuel+ &1 ==>
        det_weights (det_search fuel u v)=(u,v)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[det_search] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `det_weights(det_search fuel (u-v) v)=(u-v,v)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[det_primitive_euclid] THEN
      UNDISCH_TAC `u+v<= &(SUC fuel)+ &1` THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[det_weights;FST;SND;PAIR_EQ] THEN INT_ARITH_TAC];ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `det_weights(det_search fuel u (v-u))=(u,v-u)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[det_primitive_euclid] THEN
      UNDISCH_TAC `u+v<= &(SUC fuel)+ &1` THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[det_weights;FST;SND;PAIR_EQ] THEN INT_ARITH_TAC];
    SUBGOAL_THEN `u=v:int` SUBST_ALL_TAC THENL [ASM_INT_ARITH_TAC;ALL_TAC] THEN
    REWRITE_TAC[det_weights;PAIR_EQ] THEN UNDISCH_TAC `det_primitive v v` THEN
    REWRITE_TAC[det_primitive] THEN DISCH_THEN(MP_TAC o SPEC `v:int`) THEN
    ASM_REWRITE_TAC[INTEGER_RULE `(v:int) divides v`] THEN INT_ARITH_TAC]);;

let DET_WEIGHTS_PRIMITIVE = prove
 (`!path. det_primitive (FST(det_weights path)) (SND(det_weights path))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[det_weights;FST;SND] THENL
   [REWRITE_TAC[det_primitive] THEN REPEAT STRIP_TAC THEN MP_TAC(SPECL [`k:int`;`&1:int`] INT_DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[FST;SND] THEN
    POP_ASSUM_LIST(MP_TAC o last) THEN REWRITE_TAC[det_primitive] THEN
    MESON_TAC[INTEGER_RULE `(k:int) divides (a+b) /\ k divides b ==> k divides a`;
              INTEGER_RULE `(k:int) divides a /\ k divides (a+b) ==> k divides b`]]);;

let DET_WALK_COORDINATES = prove
 (`!path a b c d. det_fraction_walk path a b c d=
    (a*FST(det_weights path)+c*SND(det_weights path),b*FST(det_weights path)+d*SND(det_weights path))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[det_fraction_walk;det_weights;FST;SND;INT_MUL_RID] THEN
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[PAIR_EQ;FST;SND] THEN CONV_TAC INT_RING);;

let det_fraction_path = new_definition
 `det_fraction_path a b p q c d=
   det_search (num_of_int(det_cross p q c d+det_cross a b p q)) (det_cross p q c d) (det_cross a b p q)`;;

let DET_FRACTION_SEARCH = prove
 (`!a b c d p q. det_cross a b c d= &1 /\ det_inside a b p q c d /\ det_primitive p q ==>
      det_fraction_walk (det_fraction_path a b p q c d) a b c d=(p,q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[det_inside] THEN STRIP_TAC THEN
  ABBREV_TAC `u=det_cross p q c d` THEN ABBREV_TAC `v=det_cross a b p q` THEN
  SUBGOAL_THEN `p=a*u+c*v /\ q=b*u+d*v:int` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u";"v"] THEN ASM_SIMP_TAC[DET_NEIGHBOR_COORDINATES];ALL_TAC] THEN
  SUBGOAL_THEN `det_primitive u v` ASSUME_TAC THENL
   [UNDISCH_TAC `det_primitive p q` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME `p=a*u+c*v:int`] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ASSUME `q=b*u+d*v:int`] THEN
    REWRITE_TAC[det_primitive] THEN ASM_SIMP_TAC[DET_COORDINATE_DIVISORS];ALL_TAC] THEN
  REWRITE_TAC[DET_WALK_COORDINATES;det_fraction_path] THEN
  REWRITE_TAC[ASSUME `det_cross p q c d=u`; ASSUME `det_cross a b p q=v`] THEN
  SUBGOAL_THEN `det_weights(det_search (num_of_int(u+v)) u v)=(u,v)` MP_TAC THENL
   [MATCH_MP_TAC DET_SEARCH_RECONSTRUCT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0<=u+v:int` ASSUME_TAC THENL [ASM_INT_ARITH_TAC;ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN INT_ARITH_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[th;FST;SND;PAIR_EQ]) THEN ASM_MESON_TAC[]]);;

let det_coordinates_injective = prove
 (`!a b c d u v r s:int. det_cross a b c d= &1 /\ a*u+c*v=a*r+c*s /\ b*u+d*v=b*r+d*s ==> u=r /\ v=s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`;`b:int`;`c:int`;`d:int`;`u:int`;`v:int`] DET_NEIGHBOR_INVERSE) THEN
  MP_TAC(SPECL [`a:int`;`b:int`;`c:int`;`d:int`;`r:int`;`s:int`] DET_NEIGHBOR_INVERSE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let DET_WALK_INJECTIVE = prove
 (`!a b c d x y. det_cross a b c d= &1 /\ det_fraction_walk x a b c d=det_fraction_walk y a b c d ==> x=y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DET_WALK_COORDINATES;PAIR_EQ] THEN STRIP_TAC THEN
  MATCH_MP_TAC DET_WEIGHTS_INJECTIVE THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
  MATCH_MP_TAC (SPECL [`a:int`;`b:int`;`c:int`;`d:int`] det_coordinates_injective) THEN ASM_REWRITE_TAC[]);;

let DET_WALK_RANGE = prove
 (`!a b c d p q. det_cross a b c d= &1 ==>
    ((?path. det_fraction_walk path a b c d=(p,q)) <=> det_inside a b p q c d /\ det_primitive p q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `path:bool list` MP_TAC) THEN REWRITE_TAC[DET_WALK_COORDINATES;PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN REWRITE_TAC[det_inside;det_primitive] THEN
    ASM_SIMP_TAC[DET_NEIGHBOR_INVERSE;DET_COORDINATE_DIVISORS;DET_WEIGHTS_POSITIVE] THEN MESON_TAC[DET_WEIGHTS_PRIMITIVE;det_primitive];
    DISCH_TAC THEN EXISTS_TAC `det_fraction_path a b p q c d` THEN ASM_SIMP_TAC[DET_FRACTION_SEARCH]]);;

let det_zigzag = new_recursive_definition num_RECURSION
 `(!side:bool. det_zigzag 0 side=[]:bool list) /\
  (!n side. det_zigzag (SUC n) side=CONS side (det_zigzag n (~side)))`;;

let DET_ZIGZAG_WEIGHTS = prove
 (`!n. det_weights(det_zigzag n T)=(det_fib(n+1),det_fib(n+2)) /\
       det_weights(det_zigzag n F)=(det_fib(n+2),det_fib(n+1))`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[det_zigzag;det_weights;ADD_CLAUSES;det_fib_small;FST;SND;PAIR_EQ] THEN
  REWRITE_TAC[ARITH_RULE `SUC(n+1)=n+2`;ARITH_RULE `SUC(n+2)=n+3`;det_fib_offsets] THEN INT_ARITH_TAC);;

let DET_ZIGZAG_FRACTIONS = prove
 (`!n. det_fraction_walk (det_zigzag n T) (&1) (&1) (&2) (&1)=(det_fib(n+4),det_fib(n+3))`,
  REWRITE_TAC[DET_WALK_COORDINATES;DET_ZIGZAG_WEIGHTS;FST;SND;PAIR_EQ;det_fib_offsets] THEN INT_ARITH_TAC);;

let DET_ZIGZAG_LENGTH = prove
 (`!n side. LENGTH(det_zigzag n side)=n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[det_zigzag;LENGTH]);;

let DET_WEIGHTS_ENVELOPE = prove
 (`!path. FST(det_weights path)<=det_fib(LENGTH path+2) /\
          SND(det_weights path)<=det_fib(LENGTH path+2) /\
          FST(det_weights path)+SND(det_weights path)<=det_fib(LENGTH path+3)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[det_weights;LENGTH;FST;SND;ADD_CLAUSES;det_fib_small] THEN
    MP_TAC(SPEC `0` det_fib_offsets) THEN REWRITE_TAC[ADD_CLAUSES;det_fib_small] THEN INT_ARITH_TAC;
    MP_TAC(SPEC `t:bool list` DET_WEIGHTS_POSITIVE) THEN
    MP_TAC(SPEC `LENGTH(t:bool list)` det_fib_offsets) THEN
    BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[det_weights;LENGTH;FST;SND;
      ARITH_RULE `SUC n+2=n+3`;ARITH_RULE `SUC n+3=n+4`] THEN ASM_INT_ARITH_TAC]);;

let det_peak = new_definition
 `det_peak n (b:int) d=min b d*det_fib(n+1)+max b d*det_fib(n+2)`;;

let det_ordered_bound = prove
 (`!b d u v x y:int. &0<=b /\ b<=d /\ u+v<=x+y /\ v<=y ==> b*u+d*v<=b*x+d*y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b*(u+v)<=b*(x+y) /\ (d-b)*v<=(d-b)*y:int` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[INT_ADD_LDISTRIB;INT_SUB_RDISTRIB] THEN INT_ARITH_TAC]);;

let DET_WALK_DENOMINATOR_BOUND = prove
 (`!path a b c d. &0<=b /\ &0<=d ==> SND(det_fraction_walk path a b c d)<=det_peak (LENGTH path) b d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `path:bool list` DET_WEIGHTS_ENVELOPE) THEN REWRITE_TAC[det_fib_offsets] THEN STRIP_TAC THEN
  REWRITE_TAC[det_peak;INT_MIN;INT_MAX;DET_WALK_COORDINATES;SND] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC det_ordered_bound THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC LAND_CONV [INT_ADD_SYM] THEN MATCH_MP_TAC det_ordered_bound THEN ASM_INT_ARITH_TAC]);;

let DET_WALK_DENOMINATOR_MAXIMUM = prove
 (`!n a b c d. &0<=b /\ &0<=d ==>
   (?path. LENGTH path=n /\ SND(det_fraction_walk path a b c d)=det_peak n b d) /\
   (!path. LENGTH path=n ==> SND(det_fraction_walk path a b c d)<=det_peak n b d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_CASES_TAC `b:int<=d` THENL [EXISTS_TAC `det_zigzag n T`;EXISTS_TAC `det_zigzag n F`] THEN
    ASM_REWRITE_TAC[DET_ZIGZAG_LENGTH;DET_WALK_COORDINATES;DET_ZIGZAG_WEIGHTS;FST;SND;det_peak;INT_MIN;INT_MAX] THEN INT_ARITH_TAC;
    ASM_MESON_TAC[DET_WALK_DENOMINATOR_BOUND]]);;
