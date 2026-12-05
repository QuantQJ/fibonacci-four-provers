(* Reflection about 1/2 converts an upper bound into a two-sided strip. *)
let REFLECTED_STRIP = prove
 (`!p:real->bool. !b x. (!y. p y ==> p(&1-y)) /\ (!y. p y ==> y<=b) /\ p x
    ==> &1-b<=x /\ x<=b`,
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[REAL_ARITH `&1-x<=b ==> &1-b<=x`]);;

let QUASI_STRIP = prove
 (`!p:real->bool. !x. (!y. p y ==> p(&1-y)) /\ (!y. p y ==> y<= &7 / &8) /\ p x
    ==> &1 / &8<=x /\ x<= &7 / &8 /\ abs(&1 / &2-x)<= &3 / &8 /\ abs(&1 / &2-x)< &2 / &5`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:real->bool`;`&7 / &8:real`;`x:real`] REFLECTED_STRIP) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let DECAY_IMPROVEMENT = prove
 (`&1 - (&1 / &2) pow 2 = &3 / &4 /\
   &1 - (&2 / &5) pow 2 = &21 / &25 /\
   &1 - (&1 / &2) pow 2 < &1 - (&2 / &5) pow 2`,
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let OFF_LINE_EXAMPLE = prove
 (`(!x:real. x= &1 / &8 \/ x= &7 / &8 ==> &1-x= &1 / &8 \/ &1-x= &7 / &8) /\
   (!x:real. x= &1 / &8 \/ x= &7 / &8 ==> x<= &7 / &8) /\ ~(&7 / &8 = &1 / &2:real)`,
  REAL_ARITH_TAC);;

let CENTERED_STRIP = prove
 (`!p:real->bool. !b x. (!y. p y ==> p(&1-y)) /\ (!y. p y ==> y<=b) /\ p x
    ==> abs(&1 / &2-x)<=b- &1 / &2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:real->bool`;`b:real`;`x:real`] REFLECTED_STRIP) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let THREE_QUARTERS_STRIP = prove
 (`!p:real->bool. !x. (!y. p y ==> p(&1-y)) /\ (!y. p y ==> y<= &3 / &4) /\ p x
    ==> abs(&1 / &2-x)<= &1 / &4`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:real->bool`;`&3 / &4:real`;`x:real`] CENTERED_STRIP) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;
