(* Two consecutive equal values propagate through a common recurrence. *)
let RECURRENCE_UNIQUE = prove
 (`!u v:num->real. !p q. u 0=v 0 /\ u 1=v 1 /\
   (!n. u(n+2)=p*u(n+1)+q*u n) /\ (!n. v(n+2)=p*v(n+1)+q*v n)
   ==> !n. u n=v n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (u:num->real) n=v n /\ u(n+1)=v(n+1)`
    (fun th -> X_GEN_TAC `n:num` THEN ACCEPT_TAC(CONJUNCT1(SPEC `n:num` th))) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[ARITH_RULE `SUC n+1=n+2`] THEN ASM_REWRITE_TAC[ADD1]]);;

let ZERO_INITIAL = prove
 (`!u:num->real. !p q. u 0= &0 /\ u 1= &0 /\
   (!n. u(n+2)=p*u(n+1)+q*u n) ==> !n. u n= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num->real`;`\n:num. &0:real`;`p:real`;`q:real`] RECURRENCE_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO;REAL_ADD_LID]);;

let SCALED_SOLUTION = prove
 (`!u:num->real. !p q c. (!n. u(n+2)=p*u(n+1)+q*u n)
    ==> !n. c*u(n+2)=p*(c*u(n+1))+q*(c*u n)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;
