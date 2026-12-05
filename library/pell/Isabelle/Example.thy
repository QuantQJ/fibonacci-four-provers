theory Example imports Complex_Main begin
lemma norm_composition:
  fixes a b c e d :: int
  shows "(a*c+d*b*e)^2-d*(a*e+b*c)^2 = (a^2-d*b^2)*(c^2-d*e^2)"
  by (simp add: power2_eq_square algebra_simps)
lemma pell_compose:
  fixes a b c e d :: int
  assumes h1: "a^2-d*b^2=1" and h2: "c^2-d*e^2=1"
  shows "(a*c+d*b*e)^2-d*(a*e+b*c)^2 = 1"
  by (simp only: norm_composition h1 h2; simp)
lemma pell_next:
  fixes a b :: int
  assumes h: "a^2-2*b^2=1"
  shows "(3*a+4*b)^2-2*(2*a+3*b)^2=1"
  using h by algebra
lemma pell_example: "(17::int)^2-2*12^2=1"
  by (simp add: power2_eq_square)

primrec unit_power :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int \<times> int" where
  "unit_power d a b 0 = (1,0)"
| "unit_power d a b (Suc n) = (let (x,y) = unit_power d a b n in (x*a+d*y*b, x*b+y*a))"

lemma power_norm:
  "(fst (unit_power d a b n))^2-d*(snd (unit_power d a b n))^2 = (a^2-d*b^2)^n"
  by (induction n) (simp_all add: case_prod_beta norm_composition power_Suc)

lemma power_positive:
  assumes "0\<le>d" "1\<le>a" "1\<le>b"
  shows "1 \<le> fst (unit_power d a b n) \<and> 0 \<le> snd (unit_power d a b n)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  let ?x = "fst (unit_power d a b n)" and ?y = "snd (unit_power d a b n)"
  have one: "1 \<le> ?x*a" using mult_pos_pos[of ?x a] Suc.IH assms by linarith
  have zero: "0 \<le> d*?y*b" "0 \<le> ?x*b" "0 \<le> ?y*a"
    using assms Suc.IH by (intro mult_nonneg_nonneg; linarith)+
  show ?case using one zero by (simp add: case_prod_beta; linarith)
qed

lemma height_step:
  assumes "0\<le>d" "1\<le>a" "1\<le>b"
  shows "snd (unit_power d a b n) < snd (unit_power d a b (Suc n))"
proof -
  let ?x = "fst (unit_power d a b n)" and ?y = "snd (unit_power d a b n)"
  have pos: "1\<le>?x" "0\<le>?y" using power_positive[OF assms, of n] by auto
  have one: "1 \<le> ?x*b" using mult_pos_pos[of ?x b] pos assms by linarith
  have "?y * 1 \<le> ?y * a" by (rule mult_left_mono[OF assms(2) pos(2)])
  then show ?thesis using one by (simp add: case_prod_beta; linarith)
qed

lemma power_height_strict: "0\<le>d \<Longrightarrow> 1\<le>a \<Longrightarrow> 1\<le>b \<Longrightarrow> strict_mono (\<lambda>n. snd (unit_power d a b n))"
  by (simp only: strict_mono_Suc_iff; blast intro: height_step)
lemma power_height_bound:
  assumes "0\<le>d" "1\<le>a" "1\<le>b"
  shows "int n \<le> snd (unit_power d a b n)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n) with height_step[OF assms, of n] show ?case by linarith
qed
lemma power_injective: "0\<le>d \<Longrightarrow> 1\<le>a \<Longrightarrow> 1\<le>b \<Longrightarrow> inj (unit_power d a b)"
  using strict_mono_on_imp_inj_on[OF power_height_strict] by (auto simp: inj_def)

lemma pell_unbounded:
  assumes "0\<le>d" "1\<le>a" "1\<le>b" "a^2-d*b^2=1"
  shows "\<exists>x y. 1\<le>x \<and> int bound < y \<and> x^2-d*y^2=1"
proof -
  let ?w = "unit_power d a b (Suc bound)"
  have "1 \<le> fst ?w" using power_positive[OF assms(1-3), of "Suc bound"] by simp
  moreover have "int bound < snd ?w" using power_height_bound[OF assms(1-3), of "Suc bound"] by linarith
  moreover have "(fst ?w)^2-d*(snd ?w)^2=1" by (simp only: power_norm assms(4) power_one)
  ultimately show ?thesis by blast
qed
lemma pell_two_unbounded: "\<exists>x y::int. 1\<le>x \<and> int bound < y \<and> x^2-2*y^2=1"
  by (rule pell_unbounded[where a=3 and b=2]) simp_all

lemma silver_descent:
  fixes x y :: int
  assumes "0\<le>x" "0<y" "x^2-2*y^2=1 \<or> x^2-2*y^2= -1"
  shows "0\<le>2*y-x \<and> 0\<le>x-y \<and> x-y<y \<and> (2*y-x)^2-2*(x-y)^2 = -(x^2-2*y^2)"
proof -
  have square: "0 \<le> (y-1)^2" by simp
  have lo: "y\<le>x"
  proof (rule ccontr)
    assume "\<not> y\<le>x"
    then have "0<(y-x)*(y+x)" using assms by (intro mult_pos_pos; linarith)
    with assms square show False by (elim disjE; simp_all add: power2_eq_square algebra_simps; linarith)
  qed
  have hi: "x<2*y"
  proof (rule ccontr)
    assume "\<not> x<2*y"
    then have "0\<le>(x-2*y)*(x+2*y)" using assms by (intro mult_nonneg_nonneg; linarith)
    with assms square show False by (elim disjE; simp_all add: power2_eq_square algebra_simps; linarith)
  qed
  show ?thesis using lo hi by (simp add: power2_eq_square algebra_simps)
qed

lemma silver_exists:
  fixes x y :: int
  assumes "0\<le>x" "0\<le>y" "x^2-2*y^2=1 \<or> x^2-2*y^2= -1"
  shows "\<exists>n. unit_power 2 1 1 n = (x,y)"
  using assms
proof (induction "nat y" arbitrary: x y rule: less_induct)
  case less
  show ?case
  proof (cases "y=0")
    case True
    have "x=1" using less.prems True mult_nonneg_nonneg[OF less.prems(1) less.prems(1)] by (auto simp: power2_eq_square zmult_eq_1_iff; linarith)
    with True show ?thesis by (intro exI[where x=0]) simp
  next
    case False
    then have pos: "0<y" using less.prems by simp
    from silver_descent[OF less.prems(1) pos less.prems(3)]
    have bounds: "0\<le>2*y-x" "0\<le>x-y" "x-y<y"
      and flip: "(2*y-x)^2-2*(x-y)^2 = -(x^2-2*y^2)" by auto
    have sign: "(2*y-x)^2-2*(x-y)^2=1 \<or> (2*y-x)^2-2*(x-y)^2= -1"
      using flip less.prems by linarith
    obtain n where hn: "unit_power 2 1 1 n = (2*y-x,x-y)"
      using less.hyps[of "x-y" "2*y-x"] bounds sign by auto
    show ?thesis by (intro exI[where x="Suc n"]) (simp add: hn algebra_simps)
  qed
qed

lemma silver_classification:
  "(0\<le>x \<and> 0\<le>y \<and> (x^2-2*y^2=1 \<or> x^2-2*y^2= -1)) \<longleftrightarrow> (\<exists>!n. unit_power 2 1 1 n = (x,y))"
proof
  assume pos: "0\<le>x \<and> 0\<le>y \<and> (x^2-2*y^2=1 \<or> x^2-2*y^2= -1)"
  have inj: "inj (unit_power 2 1 1)" by (rule power_injective) simp_all
  from pos silver_exists inj show "\<exists>!n. unit_power 2 1 1 n = (x,y)" by (metis injD)
next
  assume "\<exists>!n. unit_power 2 1 1 n = (x,y)"
  then obtain n where eq: "unit_power 2 1 1 n = (x,y)" by blast
  have signs: "(-1::int)^n=1 \<or> (-1::int)^n= -1" by (induction n) (auto simp: power_Suc)
  have pos: "1\<le>x \<and> 0\<le>y" using power_positive[of 2 1 1 n] eq by simp
  have norm: "x^2-2*y^2=(-1)^n" using power_norm[of 2 1 1 n] by (simp add: eq)
  show "0\<le>x \<and> 0\<le>y \<and> (x^2-2*y^2=1 \<or> x^2-2*y^2= -1)" using pos norm signs by auto
qed

lemma silver_even_power: "unit_power 2 1 1 (2*n) = unit_power 2 3 2 n"
  by (induction n) (simp_all add: case_prod_beta algebra_simps)

lemma silver_odd_norm:
  "(fst (unit_power 2 1 1 (Suc (2*k))))^2-2*(snd (unit_power 2 1 1 (Suc (2*k))))^2 = -1"
  by (simp only: power_norm power_Suc power_mult) simp

lemma pell_two_classification:
  "(0\<le>x \<and> 0\<le>y \<and> x^2-2*y^2=1) \<longleftrightarrow> (\<exists>!k. unit_power 2 3 2 k = (x,y))"
proof
  assume pos: "0\<le>x \<and> 0\<le>y \<and> x^2-2*y^2=1"
  obtain n where hn: "unit_power 2 1 1 n = (x,y)" using silver_classification pos by blast
  let ?k = "n div 2"
  have even: "n=2*?k"
  proof (rule ccontr)
    assume "n \<noteq> 2*?k" then have odd: "Suc (2*?k)=n" by presburger
    from silver_odd_norm[of ?k] pos show False by (simp only: odd hn fst_conv snd_conv; linarith)
  qed
  have witness: "unit_power 2 3 2 ?k = (x,y)" by (simp only: silver_even_power[symmetric] even[symmetric] hn)
  have inj: "inj (unit_power 2 3 2)" by (rule power_injective) simp_all
  with witness show "\<exists>!k. unit_power 2 3 2 k = (x,y)" by (metis injD)
next
  assume "\<exists>!k. unit_power 2 3 2 k = (x,y)"
  then obtain n where hn: "unit_power 2 3 2 n = (x,y)" by blast
  have pos: "1\<le>x \<and> 0\<le>y" using power_positive[of 2 3 2 n] hn by simp
  have "x^2-2*y^2=1" using power_norm[of 2 3 2 n] by (simp add: hn)
  with pos show "0\<le>x \<and> 0\<le>y \<and> x^2-2*y^2=1" by simp
qed

lemma pell_two_signed:
  "x^2-2*y^2=1 \<longleftrightarrow> (\<exists>!k. unit_power 2 3 2 k = (abs x,abs y))"
  using pell_two_classification[of "abs x" "abs y"] by simp

lemma pell_two_negative:
  "x^2-2*y^2= -1 \<longleftrightarrow> (\<exists>!k. unit_power 2 1 1 (Suc (2*k)) = (abs x,abs y))"
proof
  assume unit: "x^2-2*y^2= -1"
  obtain n where hn: "unit_power 2 1 1 n=(abs x,abs y)"
    using silver_exists[of "abs x" "abs y"] unit by auto
  let ?k = "n div 2"
  have odd: "Suc (2*?k)=n"
  proof (rule ccontr)
    assume "Suc (2*?k) \<noteq> n" then have even: "n=2*?k" by presburger
    have even_pair: "unit_power 2 3 2 ?k = (abs x,abs y)"
      using hn by (simp only: silver_even_power[symmetric] even[symmetric])
    have "x^2-2*y^2=1" using power_norm[of 2 3 2 ?k] by (simp add: even_pair)
    with unit show False by simp
  qed
  have witness: "unit_power 2 1 1 (Suc (2*?k))=(abs x,abs y)" by (simp only: odd hn)
  have injective: "inj (unit_power 2 1 1)" by (rule power_injective) simp_all
  show "\<exists>!k. unit_power 2 1 1 (Suc (2*k)) = (abs x,abs y)"
  proof (rule ex1I[where a="?k"], rule witness)
    fix k assume hk: "unit_power 2 1 1 (Suc (2*k)) = (abs x,abs y)"
    have "Suc (2*k) = Suc (2*?k)" using injD[OF injective] hk witness by metis
    then show "k=?k" by simp
  qed
next
  assume "\<exists>!k. unit_power 2 1 1 (Suc (2*k))=(abs x,abs y)"
  then obtain k where hk: "unit_power 2 1 1 (Suc (2*k))=(abs x,abs y)" by blast
  from silver_odd_norm[of k] show "x^2-2*y^2= -1" by (simp only: hk fst_conv snd_conv power2_abs)
qed
definition near_power where "near_power t = unit_power (t^2+1) t 1"
lemma near_norm: "fst (near_power t n)^2-(t^2+1)*snd (near_power t n)^2=(-1)^n"
  by (simp add: near_power_def power_norm)
lemma near_descent:
  fixes t x y :: int
  assumes t: "1\<le>t" and x: "0\<le>x" and y: "0<y" and norm: "abs (x^2-(t^2+1)*y^2)=1"
  defines "v \<equiv> x-t*y"
  shows "0\<le>v \<and> 2*t*v\<le>y \<and> v<y \<and> 0\<le>y-t*v \<and>
    (y-t*v)^2-(t^2+1)*v^2= -(x^2-(t^2+1)*y^2)"
proof -
  have unit: "-1\<le>x^2-(t^2+1)*y^2" "x^2-(t^2+1)*y^2\<le>1" using norm by linarith+
  have ty: "0<t*y" by (rule mult_pos_pos; use t y in arith)
  have lo: "0\<le>v"
  proof (rule ccontr)
    assume "\<not>0\<le>v"
    then have gap: "0<(t*y-x)*(t*y+x)" using ty x unfolding v_def by (intro mult_pos_pos; linarith)
    have "0\<le>(y-1)*(y+1)" by (rule mult_nonneg_nonneg; use y in arith)
    with gap unit show False by (simp only: power2_eq_square algebra_simps; linarith)
  qed
  have eq: "v^2+y*(2*t*v-y)=x^2-(t^2+1)*y^2" unfolding v_def by algebra
  have half: "2*t*v\<le>y"
  proof (rule ccontr)
    assume bad: "\<not>2*t*v\<le>y"
    have pos: "0<v" using bad lo y by (cases "v=0"; simp_all)
    have "0<v*v" by (rule mult_pos_pos[OF pos pos])
    moreover have "0<y*(2*t*v-y)" by (rule mult_pos_pos[OF y]; use bad in arith)
    ultimately show False using eq unit(2) by (simp only: power2_eq_square; linarith)
  qed
  have mono: "0\<le>(t-1)*v" by (rule mult_nonneg_nonneg; use t lo in arith)
  have flip: "(y-t*v)^2-(t^2+1)*v^2= -(x^2-(t^2+1)*y^2)" unfolding v_def by algebra
  have prod: "v\<le>t*v" using mono by (simp add: algebra_simps)
  have bound: "2*(t*v)\<le>y" using half by (simp only: mult.assoc)
  have small: "v<y" and nonneg: "0\<le>y-t*v" using prod bound lo y by linarith+
  show ?thesis using lo half small nonneg flip by blast
qed

lemma near_exists:
  fixes t x y :: int
  assumes t: "1\<le>t" and "0\<le>x" "0\<le>y" "abs (x^2-(t^2+1)*y^2)=1"
  shows "\<exists>n. near_power t n=(x,y)"
  using assms(2-4)
proof (induction "nat y" arbitrary: x y rule: less_induct)
  case less
  show ?case
  proof (cases "y=0")
    case True
    have "x=1" using less.prems True by (simp_all add: abs_if power2_eq_square zmult_eq_1_iff split: if_splits; linarith)
    with True show ?thesis by (rule_tac x=0 in exI; simp add: near_power_def)
  next
    case False
    let ?v="x-t*y"
    have pos: "0<y" using less.prems False by simp
    from near_descent[OF t less.prems(1) pos less.prems(3)]
    have bounds: "0\<le>?v" "?v<y" "0\<le>y-t*?v"
      and flip: "(y-t*?v)^2-(t^2+1)*?v^2= -(x^2-(t^2+1)*y^2)" by auto
    have unit: "abs ((y-t*?v)^2-(t^2+1)*?v^2)=1" by (simp only: flip abs_minus_cancel less.prems)
    obtain n where hn: "near_power t n=(y-t*?v,?v)" using less.hyps[of ?v "y-t*?v"] bounds unit by auto
    show ?thesis using hn unfolding near_power_def by (rule_tac x="Suc n" in exI; simp add: algebra_simps power2_eq_square)
  qed
qed
lemma near_classification:
  assumes t: "1\<le>t"
  shows "abs (x^2-(t^2+1)*y^2)=1 \<longleftrightarrow> (\<exists>!n. near_power t n=(abs x,abs y))"
proof
  assume "abs (x^2-(t^2+1)*y^2)=1"
  then obtain n where hn: "near_power t n=(abs x,abs y)" using near_exists[OF t, of "abs x" "abs y"] by auto
  have inj: "inj (near_power t)" unfolding near_power_def by (rule power_injective; use t in simp_all)
  show "\<exists>!n. near_power t n=(abs x,abs y)" using inj hn by (metis injD)
next
  assume "\<exists>!n. near_power t n=(abs x,abs y)"
  then obtain n where hn: "near_power t n=(abs x,abs y)" by blast
  show "abs (x^2-(t^2+1)*y^2)=1" using arg_cong[OF near_norm[of t n], of abs] by (simp add: hn power_abs)
qed
lemma near_even_power: "near_power t (2*k)=unit_power (t^2+1) (2*t^2+1) (2*t) k"
  unfolding near_power_def by (induction k) (simp_all add: case_prod_beta algebra_simps power2_eq_square)
lemma near_sign: "fst (near_power t (2*k+p))^2-(t^2+1)*snd (near_power t (2*k+p))^2=(-1)^p"
  by (simp add: near_norm power_add power_mult)
lemma near_parity:
  assumes t: "1\<le>t" and p: "p<2"
  shows "x^2-(t^2+1)*y^2=(-1)^p \<longleftrightarrow> (\<exists>!k. near_power t (2*k+p)=(abs x,abs y))"
proof
  assume h: "x^2-(t^2+1)*y^2=(-1)^p"
  have unit: "abs (x^2-(t^2+1)*y^2)=1" by (simp add: h power_abs)
  obtain n where hn: "near_power t n=(abs x,abs y)" using near_classification[OF t] unit by blast
  let ?k="n div 2" and ?r="n mod 2"
  have eq: "2*?k+?r=n" by simp
  have par: "(-1::int)^?r=(-1)^p" using near_sign[of t ?k ?r] by (simp only: eq hn fst_conv snd_conv power2_abs h)
  have r: "?r=0 \<or> ?r=1" by arith
  have pp: "p=0 \<or> p=1" using p by arith
  have same: "?r=p" using r pp par by (elim disjE; simp_all)
  have witness: "near_power t (2*?k+p)=(abs x,abs y)" using hn by (simp only: same[symmetric] eq)
  have inj: "inj (near_power t)" unfolding near_power_def by (rule power_injective; use t in simp_all)
  show "\<exists>!k. near_power t (2*k+p)=(abs x,abs y)"
  proof (rule ex1I[where a="?k"], rule witness)
    fix j assume "near_power t (2*j+p)=(abs x,abs y)"
    then have "2*j+p=2*?k+p" using witness inj by (metis injD)
    then show "j=?k" by simp
  qed
next
  assume "\<exists>!k. near_power t (2*k+p)=(abs x,abs y)"
  then obtain k where hk: "near_power t (2*k+p)=(abs x,abs y)" by blast
  show "x^2-(t^2+1)*y^2=(-1)^p" using near_sign[of t k p] by (simp add: hk)
qed
lemma near_positive: "1\<le>t \<Longrightarrow> x^2-(t^2+1)*y^2=1 \<longleftrightarrow>
  (\<exists>!k. unit_power (t^2+1) (2*t^2+1) (2*t) k=(abs x,abs y))"
  using near_parity[where t=t and x=x and y=y and p=0] by (simp add: near_even_power)
lemma near_recurrence: "near_power t (Suc (Suc n)) =
  (2*t*fst (near_power t (Suc n))+fst (near_power t n),
   2*t*snd (near_power t (Suc n))+snd (near_power t n))"
  by (simp add: near_power_def case_prod_beta power2_eq_square algebra_simps)
lemma near_growth: "1\<le>t \<Longrightarrow> (2*t)^n \<le> snd (near_power t (Suc n))"
proof (induction n)
  case 0 then show ?case by (simp add: near_power_def)
next
  case (Suc n)
  have hy: "0 \<le> snd (near_power t n)" using power_positive[of "t^2+1" t 1 n] Suc.prems by (simp add: near_power_def)
  have grow: "2*t*(2*t)^n \<le> 2*t*snd (near_power t (Suc n))"
    by (rule mult_left_mono[OF Suc.IH[OF Suc.prems]]; use Suc.prems in arith)
  show ?case using grow hy by (simp only: near_recurrence snd_conv power_Suc; linarith)
qed
definition near_back :: "int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int" where
  "near_back t z=(let v=fst z-t*snd z in (snd z-t*v,v))"
lemma near_previous: "near_back t (near_power t (Suc n))=near_power t n"
  by (simp add: near_back_def near_power_def Let_def case_prod_beta power2_eq_square algebra_simps)
fun near_steps where "near_steps t 0 z=0" |
  "near_steps t (Suc fuel) z=(if snd z=0 then 0 else Suc (near_steps t fuel (near_back t z)))"
lemma near_steps_power:
  assumes "1\<le>t" "n\<le>fuel" shows "near_steps t fuel (near_power t n)=n"
  using assms(2)
proof (induction n arbitrary: fuel)
  case 0 then show ?case by (cases fuel; simp add: near_power_def)
next
  case (Suc n)
  obtain f where f: "fuel=Suc f" and size: "n\<le>f" using Suc.prems by (cases fuel; auto)
  have bound: "int (Suc n)\<le>snd (near_power t (Suc n))"
    unfolding near_power_def by (rule power_height_bound; use assms(1) in simp_all)
  have nz: "snd (near_power t (Suc n))\<noteq>0" using bound by arith
  show ?case by (simp only: f near_steps.simps if_not_P[OF nz] near_previous Suc.IH[OF size])
qed
definition near_index where "near_index t x y=near_steps t (nat (abs y)) (abs x,abs y)"
lemma near_index_exact:
  assumes t: "1\<le>t" and h: "near_power t n=(abs x,abs y)" shows "near_index t x y=n"
proof -
  have "int n\<le>snd (near_power t n)" unfolding near_power_def by (rule power_height_bound; use t in simp_all)
  then have size: "n\<le>nat (abs y)" by (simp add: h)
  show ?thesis using near_steps_power[OF t size] by (simp only: h near_index_def)
qed
lemma near_index_spec:
  assumes t: "1\<le>t" shows "near_power t (near_index t x y)=(abs x,abs y) \<longleftrightarrow> abs (x^2-(t^2+1)*y^2)=1"
proof
  assume hn: "near_power t (near_index t x y)=(abs x,abs y)"
  show "abs (x^2-(t^2+1)*y^2)=1"
    using arg_cong[OF near_norm[of t "near_index t x y"], of abs] by (simp add: hn power_abs)
next
  assume "abs (x^2-(t^2+1)*y^2)=1"
  then obtain n where hn: "near_power t n=(abs x,abs y)" using near_classification[OF t] by blast
  show "near_power t (near_index t x y)=(abs x,abs y)" by (simp only: near_index_exact[OF t hn] hn)
qed
lemma near_ten_example: "near_index 3 (-117) 37=3 \<and> near_power 3 3=(117,37)"
  unfolding near_index_def near_back_def near_power_def by code_simp
definition below_power where "below_power t=unit_power (t^2-1) t 1"
lemma below_norm: "fst (below_power t n)^2-(t^2-1)*snd (below_power t n)^2=1"
  by (simp add: below_power_def power_norm)
lemma below_descent:
  fixes t x y :: int
  assumes t: "2\<le>t" and x: "0\<le>x" and y: "0<y" and norm: "abs (x^2-(t^2-1)*y^2)=1"
  defines "v \<equiv> t*y-x"
  shows "0\<le>v \<and> v<y \<and> (2*t-1)*v\<le>y \<and> 0\<le>y-t*v \<and>
    (y-t*v)^2-(t^2-1)*v^2=x^2-(t^2-1)*y^2"
proof -
  have unit: "-1\<le>x^2-(t^2-1)*y^2" "x^2-(t^2-1)*y^2\<le>1" using norm by linarith+
  have ty: "0<t*y" by (rule mult_pos_pos; use t y in arith)
  have yy: "1\<le>y*y" using mult_pos_pos[OF y y] by arith
  have lo: "0\<le>v"
  proof (rule ccontr)
    assume "\<not>0\<le>v"
    then have "0<(x-t*y)*(x+t*y)" using ty x unfolding v_def by (intro mult_pos_pos; linarith)
    with unit yy show False by (simp only: power2_eq_square algebra_simps; linarith)
  qed
  have small: "v<y"
  proof (rule ccontr)
    assume bad: "\<not>v<y"
    have pos: "0\<le>(t-1)*y" by (rule mult_nonneg_nonneg; use t y in arith)
    have gap: "0\<le>((t-1)*y-x)*((t-1)*y+x)" using bad x pos unfolding v_def
      by (intro mult_nonneg_nonneg; simp only: algebra_simps; linarith)
    have "0\<le>(t-2)*(y*y)" by (rule mult_nonneg_nonneg; use t yy in arith)
    with unit yy gap show False by (simp only: power2_eq_square algebra_simps; linarith)
  qed
  have eq: "v^2-y*(2*t*v-y)=x^2-(t^2-1)*y^2" unfolding v_def by algebra
  have shrink: "(2*t-1)*v\<le>y"
  proof (rule ccontr)
    assume bad: "\<not>(2*t-1)*v\<le>y"
    have pos: "0<v" using bad lo y by (cases "v=0"; simp_all)
    have a: "0\<le>y*(2*t*v-y-v-1)" by (rule mult_nonneg_nonneg; use bad y in \<open>simp only: algebra_simps; arith\<close>)
    have b: "0\<le>v*(y-v-1)" by (rule mult_nonneg_nonneg; use small lo in arith)
    from a b eq unit pos small show False by (simp only: power2_eq_square algebra_simps; linarith)
  qed
  have mono: "0\<le>(t-1)*v" by (rule mult_nonneg_nonneg; use t lo in arith)
  have pos: "0\<le>y-t*v" using shrink mono by (simp only: algebra_simps; linarith)
  have same: "(y-t*v)^2-(t^2-1)*v^2=x^2-(t^2-1)*y^2" unfolding v_def by algebra
  show ?thesis using lo small shrink pos same by blast
qed
lemma below_exists:
  fixes t x y :: int
  assumes t: "2\<le>t" and "0\<le>x" "0\<le>y" "abs (x^2-(t^2-1)*y^2)=1"
  shows "\<exists>n. below_power t n=(x,y)"
  using assms(2-4)
proof (induction "nat y" arbitrary: x y rule: less_induct)
  case less
  show ?case
  proof (cases "y=0")
    case True
    have "x=1" using less.prems True by (simp_all add: abs_if power2_eq_square zmult_eq_1_iff split: if_splits; linarith)
    with True show ?thesis by (rule_tac x=0 in exI; simp add: below_power_def)
  next
    case False
    let ?v="t*y-x"
    have pos: "0<y" using less.prems False by simp
    from below_descent[OF t less.prems(1) pos less.prems(3)]
    have bounds: "0\<le>?v" "?v<y" "0\<le>y-t*?v"
      and same: "(y-t*?v)^2-(t^2-1)*?v^2= (x^2-(t^2-1)*y^2)" by auto
    have unit: "abs ((y-t*?v)^2-(t^2-1)*?v^2)=1" by (simp only: same less.prems)
    obtain n where hn: "below_power t n=(y-t*?v,?v)" using less.hyps[of ?v "y-t*?v"] bounds unit by auto
    show ?thesis using hn unfolding below_power_def by (rule_tac x="Suc n" in exI; simp add: algebra_simps power2_eq_square)
  qed
qed
lemma below_classification:
  assumes t: "2\<le>t"
  shows "x^2-(t^2-1)*y^2=1 \<longleftrightarrow> (\<exists>!n. below_power t n=(abs x,abs y))"
proof
  assume "x^2-(t^2-1)*y^2=1"
  then obtain n where hn: "below_power t n=(abs x,abs y)" using below_exists[OF t, of "abs x" "abs y"] by auto
  have d: "0\<le>t^2-1" using t mult_mono[of 1 t 1 t] by (simp add: power2_eq_square)
  have inj: "inj (below_power t)" unfolding below_power_def by (rule power_injective; use t d in arith)
  show "\<exists>!n. below_power t n=(abs x,abs y)" using inj hn by (metis injD)
next
  assume "\<exists>!n. below_power t n=(abs x,abs y)"
  then obtain n where hn: "below_power t n=(abs x,abs y)" by blast
  show "x^2-(t^2-1)*y^2=1" using below_norm[of t n] by (simp add: hn)
qed
lemma below_negative_impossible: fixes t x y :: int shows "2\<le>t \<Longrightarrow> x^2-(t^2-1)*y^2 \<noteq> -1"
proof
  assume "2\<le>t" "x^2-(t^2-1)*y^2= -1"
  then obtain n where hn: "below_power t n=(abs x,abs y)" using below_exists[of t "abs x" "abs y"] by auto
  from below_norm[of t n] show False using \<open>x^2-(t^2-1)*y^2= -1\<close> by (simp add: hn)
qed
lemma below_recurrence: "below_power t (Suc (Suc n)) =
  (2*t*fst (below_power t (Suc n))-fst (below_power t n),
   2*t*snd (below_power t (Suc n))-snd (below_power t n))"
  by (simp add: below_power_def case_prod_beta power2_eq_square algebra_simps)
definition scale_y :: "int \<Rightarrow> int\<times>int \<Rightarrow> int\<times>int" where "scale_y s z=(fst z,s*snd z)"
lemma power_scale: "scale_y s (unit_power (d*s^2) a b n)=unit_power d a (s*b) n"
proof (induction n)
  case 0 then show ?case by (simp add: scale_y_def)
next
  case (Suc n)
  obtain x y where h: "unit_power (d*s^2) a b n=(x,y)" by (cases "unit_power (d*s^2) a b n"; simp)
  have hs: "unit_power d a (s*b) n=(x,s*y)" using Suc.IH by (simp only: h scale_y_def fst_conv snd_conv)
  show ?case by (simp only: unit_power.simps h hs case_prod_conv scale_y_def fst_conv snd_conv; simp add: algebra_simps power2_eq_square)
qed
lemma below_lift: "near_power t (2*k)=scale_y (2*t) (below_power (2*t^2+1) k)"
proof -
  have rad: "(2*t^2+1)^2-1=(t^2+1)*(2*t)^2" by algebra
  show ?thesis by (simp only: below_power_def rad power_scale near_even_power; simp)
qed
lemma near_height_multiple:
  fixes t x y :: int
  assumes t: "1\<le>t" and unit: "x^2-(t^2+1)*y^2=1"
  shows "2*t dvd y"
proof -
  obtain k where h: "near_power t (2*k)=(abs x,abs y)"
    using near_parity[OF t, of 0 x y] unit by auto
  have "abs y=(2*t)*snd (below_power (2*t^2+1) k)" using arg_cong[OF h, of snd]
    by (simp only: below_lift scale_y_def snd_conv)
  then have "2*t dvd abs y" by (rule dvdI)
  then show ?thesis by simp
qed
lemma near_below_correspondence:
  fixes t x y :: int
  assumes t: "1\<le>t"
  shows "x^2-(t^2+1)*y^2=1 \<longleftrightarrow> (\<exists>!z. y=(2*t)*z \<and> x^2-((2*t^2+1)^2-1)*z^2=1)"
proof
  assume unit: "x^2-(t^2+1)*y^2=1"
  obtain z where hz: "y=(2*t)*z" using near_height_multiple[OF t unit] by (auto elim: dvdE)
  have eq: "x^2-((2*t^2+1)^2-1)*z^2=1" using unit by (simp only: hz; algebra)
  show "\<exists>!z. y=(2*t)*z \<and> x^2-((2*t^2+1)^2-1)*z^2=1"
  proof (rule ex1I[where a=z])
    show "y=(2*t)*z \<and> x^2-((2*t^2+1)^2-1)*z^2=1" using hz eq by blast
  next
    fix w assume "y=(2*t)*w \<and> x^2-((2*t^2+1)^2-1)*w^2=1"
    then have "(2*t)*w=(2*t)*z" using hz by metis
    then show "w=z" using t by auto
  qed
next
  assume "\<exists>!z. y=(2*t)*z \<and> x^2-((2*t^2+1)^2-1)*z^2=1"
  then obtain z where eq: "y=(2*t)*z" "x^2-((2*t^2+1)^2-1)*z^2=1" by blast
  show "x^2-(t^2+1)*y^2=1" using eq(2) by (simp only: eq(1); algebra)
qed
lemma below_fifteen_example: "below_power 4 3=(244,63) \<and> (244::int)^2-15*63^2=1"
  unfolding below_power_def by code_simp

fun cheb_rec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "cheb_rec t u v 0=u"
| "cheb_rec t u v (Suc 0)=v"
| "cheb_rec t u v (Suc (Suc n))=2*t*cheb_rec t u v (Suc n)-cheb_rec t u v n"
abbreviation cheb_t where "cheb_t t \<equiv> cheb_rec t 1 t"
abbreviation cheb_s where "cheb_s t \<equiv> cheb_rec t 0 1"

lemma below_chebyshev: "below_power t n=(cheb_t t n,cheb_s t n)"
proof -
  have pair: "below_power t k=(cheb_t t k,cheb_s t k) \<and>
    below_power t (Suc k)=(cheb_t t (Suc k),cheb_s t (Suc k))" for k
  proof (induction k)
    case 0 then show ?case by (simp add: below_power_def)
  next
    case (Suc k) then show ?case by (simp add: below_recurrence)
  qed
  show ?thesis using pair by blast
qed

lemma pell_chebyshev_coordinates:
  assumes "a^2-d*b^2=1"
  shows "unit_power d a b n=(cheb_t a n,b*cheb_s a n)"
proof -
  have rad: "d*b^2=a^2-1" using assms by arith
  show ?thesis using power_scale[of b d a 1 n]
    by (simp add: rad below_power_def[symmetric] below_chebyshev scale_y_def)
qed

lemma chebyshev_pell_identity: "(cheb_t t n)^2-(t^2-1)*(cheb_s t n)^2=1"
  using below_norm[of t n] by (simp only: below_chebyshev fst_conv snd_conv)

lemma chebyshev_pell_classification:
  assumes "2\<le>t"
  shows "x^2-(t^2-1)*y^2=1 \<longleftrightarrow> (\<exists>!n. (cheb_t t n,cheb_s t n)=(abs x,abs y))"
  using below_classification[OF assms] by (simp only: below_chebyshev)

lemma near_even_chebyshev:
  "near_power t (2*k)=(cheb_t (2*t^2+1) k,2*t*cheb_s (2*t^2+1) k)"
  by (simp only: below_lift below_chebyshev scale_y_def fst_conv snd_conv)

lemma pell_power_add:
  "unit_power d a b (m+n) =
    (fst (unit_power d a b m)*fst (unit_power d a b n)+d*snd (unit_power d a b m)*snd (unit_power d a b n),
     fst (unit_power d a b m)*snd (unit_power d a b n)+snd (unit_power d a b m)*fst (unit_power d a b n))"
  by (induction n) (simp_all add: case_prod_beta algebra_simps)

lemma pell_power_multiply_index:
  "unit_power d a b (m*n)=unit_power d (fst (unit_power d a b m)) (snd (unit_power d a b m)) n"
  by (induction n) (simp_all add: mult_Suc_right pell_power_add case_prod_beta ac_simps)

lemma chebyshev_composition:
  "cheb_t t (m*n)=cheb_t (cheb_t t m) n \<and> cheb_s t (m*n)=cheb_s t m*cheb_s (cheb_t t m) n"
  using pell_power_multiply_index[of "t^2-1" t 1 m n]
  by (simp only: below_power_def[symmetric] below_chebyshev fst_conv snd_conv
      pell_chebyshev_coordinates[OF chebyshev_pell_identity] prod.inject)

lemma chebyshev_triple_factor:
  "(cheb_t t (n*3))^2-1=((cheb_t t n)^2-1)*(4*(cheb_t t n)^2-1)^2"
proof -
  have tr: "cheb_t u 3=4*u^3-3*u" for u by (simp add: numeral_eq_Suc; algebra)
  show ?thesis by (subst conjunct1[OF chebyshev_composition]; subst tr; algebra)
qed

lemma chebyshev_index_eighteen:
  "cheb_t 7 9=cheb_t 2 18 \<and> (\<forall>n. below_power 2 n=(9863382151,5694626340) \<longleftrightarrow> n=18)"
proof -
  have calc: "below_power 2 18=(9863382151,5694626340)" by code_simp
  have idx: "below_power 2 n=below_power 2 18 \<Longrightarrow> n=18" for n
    unfolding below_power_def by (rule injD[OF power_injective]; simp)
  have comp: "cheb_t 7 9=cheb_t 2 18" using conjunct1[OF chebyshev_composition[of 2 2 9]] by (simp add: numeral_2_eq_2)
  show ?thesis using calc idx comp by metis
qed

lemma pell_33_fundamental:
  "(23::int)^2-33*4^2=1 \<and> (\<forall>x y::int. 0\<le>x \<longrightarrow> 0<y \<longrightarrow> x^2-33*y^2=1 \<longrightarrow> 4\<le>y)"
proof -
  have gap: "\<not>(lo^2 < x^2 \<and> x^2 < (lo+1)^2)" if "0\<le>x" "0\<le>lo" for x lo :: int
  proof (cases "x\<le>lo")
    case True then show ?thesis using power_mono[OF True that(1), of 2] by arith
  next
    case False then have "lo+1\<le>x" by arith
    then have "(lo+1)^2\<le>x^2" by (rule power_mono; use that in arith)
    then show ?thesis by arith
  qed
  have bound: "4\<le>y" if h: "0\<le>x" "0<y" "x^2-33*y^2=1" for x y :: int
  proof (rule ccontr)
    assume "\<not>4\<le>y" then have "y=1 \<or> y=2 \<or> y=3" using h by arith
    then show False using h gap[of x 5] gap[of x 11] gap[of x 17]
      by (elim disjE; simp_all; arith)
  qed
  show ?thesis using bound by auto
qed

lemma smooth_index_nine_witness:
  "cheb_t 23 9=2*229568340458699+1 \<and>
   (\<forall>n. unit_power 33 23 4 n=(459136680917399,79925437177380) \<longleftrightarrow> n=9)"
proof -
  have val: "unit_power 33 23 4 9=(459136680917399,79925437177380)" by code_simp
  have tr: "cheb_t 23 9=2*229568340458699+1" by code_simp
  have idx: "unit_power 33 23 4 n=unit_power 33 23 4 9 \<Longrightarrow> n=9" for n by (rule injD[OF power_injective]; simp)
  show ?thesis using val tr idx by metis
qed

lemma smooth_index_nine_factorization:
  "(229568340458699::int)*229568340458700=2^2*3^7*5^2*11*37^4*47^2*71^2*179^2*181^2"
  by simp

definition pell_prime :: "nat \<Rightarrow> bool" where
  "pell_prime p \<longleftrightarrow> 1<p \<and> (\<forall>k. k dvd p \<longrightarrow> k=1 \<or> k=p)"

lemma smooth_index_nine_prime_bound:
  "pell_prime 181 \<and> (181::nat) dvd 229568340458699*229568340458700 \<and>
   (\<forall>p. pell_prime p \<longrightarrow> p dvd 229568340458699*229568340458700 \<longrightarrow> p\<le>181)"
proof -
  have check: "list_all (\<lambda>k::nat. \<not>k dvd 181) [2..<181]" by code_simp
  have prime: "pell_prime 181" unfolding pell_prime_def
  proof (intro conjI allI impI)
    fix k::nat assume d: "k dvd 181"
    have "k\<le>181" using dvd_imp_le[OF d] by simp
    moreover have "k\<noteq>0" using d by (cases k) auto
    moreover have "\<not>(2\<le>k \<and> k<181)"
    proof
      assume r: "2\<le>k \<and> k<181"
      then have "k \<in> set [2..<181]" by (simp only: set_upt atLeastLessThan_iff)
      then have "\<not>k dvd 181" by (rule bspec[OF check[unfolded list_all_iff]])
      then show False using d by blast
    qed
    ultimately show "k=1 \<or> k=181" by arith
  qed simp
  have fac: "(229568340458699::nat)*229568340458700=2^2*3^7*5^2*11*37^4*47^2*71^2*179^2*181^2" by simp
  have bound: "p\<le>181" if pr: "pell_prime p" and hit: "p dvd 229568340458699*229568340458700" for p
  proof (rule ccontr)
    assume big: "\<not>p\<le>181"
    have c: "coprime p k" if "0<k" "k\<le>181" for k
    proof -
      have all: "\<forall>j. j dvd p \<longrightarrow> j=1 \<or> j=p" using pr by (simp add: pell_prime_def)
      have "gcd p k=1 \<or> gcd p k=p" using spec[OF all, of "gcd p k"] by simp
      moreover have "\<not>p dvd k" using dvd_imp_le[of p k] that big by arith
      ultimately have "gcd p k=1" using gcd_dvd2[of p k] by metis
      then show ?thesis by (simp only: coprime_iff_gcd_eq_1)
    qed
    have cop: "coprime p (229568340458699*229568340458700)" using c[of 2] c[of 3] c[of 5] c[of 11] c[of 37] c[of 47] c[of 71] c[of 179] c[of 181]
      by (simp only: fac coprime_mult_right_iff coprime_power_right_iff; simp)
    then have "p=1" using hit by (simp add: coprime_iff_gcd_eq_1 gcd_nat.absorb1)
    then show False using big by simp
  qed
  have hit181: "(181::nat) dvd 229568340458699*229568340458700"
    unfolding dvd_def by (rule exI[of _ 291169187519123567724117300]; simp)
  show ?thesis using prime hit181 bound by blast
qed

fun consecutive_power :: "int \<Rightarrow> nat \<Rightarrow> int \<times> int" where
  "consecutive_power c 0=(0,0)"
| "consecutive_power c (Suc n)=(let (u,v)=consecutive_power c n in
    ((2*c+1)*u+2*c*(c+1)*v+c,2*u+1+(2*c+1)*v))"

lemma consecutive_product_coordinates:
  "(2*fst(consecutive_power c n)+1,snd(consecutive_power c n))=(cheb_t (2*c+1) n,cheb_s (2*c+1) n)"
proof -
  have "(2*fst(consecutive_power c n)+1,snd(consecutive_power c n))=below_power (2*c+1) n"
  proof (induction n)
    case 0 show ?case by (simp add: below_power_def)
  next
    case (Suc n)
    show ?case unfolding below_power_def
      by (simp only: unit_power.simps consecutive_power.simps Suc.IH[unfolded below_power_def, symmetric];
          cases "consecutive_power c n"; simp add: algebra_simps power2_eq_square)
  qed
  then show ?thesis by (simp only: below_chebyshev)
qed

lemma consecutive_product_norm:
  "fst(consecutive_power c n)*(fst(consecutive_power c n)+1)=c*(c+1)*snd(consecutive_power c n)^2"
proof -
  have id: "(2*fst(consecutive_power c n)+1)^2-((2*c+1)^2-1)*snd(consecutive_power c n)^2=1"
    using chebyshev_pell_identity[of "2*c+1" n] consecutive_product_coordinates[of c n] by (simp only: prod.inject; metis)
  from id show ?thesis by (simp add: algebra_simps power2_eq_square)
qed

lemma consecutive_product_classification:
  fixes c u v :: int
  assumes "1\<le>c" "0\<le>u" "0\<le>v"
  shows "u*(u+1)=c*(c+1)*v^2 \<longleftrightarrow> (\<exists>!n. consecutive_power c n=(u,v))"
proof -
  have t: "2\<le>2*c+1" using assms by arith
  have eq: "((cheb_t (2*c+1) n,cheb_s (2*c+1) n)=(2*u+1,v))=(consecutive_power c n=(u,v))" for n
    using consecutive_product_coordinates[of c n] by (cases "consecutive_power c n"; auto)
  have pos: "0\<le>2*u+1" using assms by arith
  have h: "((2*u+1)^2-((2*c+1)^2-1)*v^2=1)=(\<exists>!n. consecutive_power c n=(u,v))"
    using chebyshev_pell_classification[OF t, of "2*u+1" v]
    by (simp only: abs_of_nonneg[OF assms(3)] abs_of_nonneg[OF pos] eq)
  have identity: "(2*u+1)^2-((2*c+1)^2-1)*v^2=4*(u*(u+1)-c*(c+1)*v^2)+1"
    by (simp add: algebra_simps power2_eq_square)
  have cancel: "(4*(i-j)+1=1)=(i=j)" for i j :: int by presburger
  from h show ?thesis by (simp only: identity cancel)
qed

lemma consecutive_product_composition:
  "consecutive_power c (m*n)=(fst(consecutive_power (fst(consecutive_power c m)) n),
     snd(consecutive_power c m)*snd(consecutive_power (fst(consecutive_power c m)) n))"
proof -
  have coords: "cheb_t (2*d+1) k=2*fst(consecutive_power d k)+1"
               "cheb_s (2*d+1) k=snd(consecutive_power d k)" for d k
    using consecutive_product_coordinates[of d k] by auto
  note h = chebyshev_composition[of "2*c+1" m n]
  show ?thesis using h by (cases "consecutive_power c (m*n)"; simp add: coords)
qed

lemma consecutive_product_index_bound:
  fixes c :: int assumes c: "1\<le>c"
  shows "c*int n\<le>fst(consecutive_power c n) \<and> int n\<le>snd(consecutive_power c n)"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  obtain u v where eq: "consecutive_power c n=(u,v)" by (cases "consecutive_power c n")
  have bounds: "c*int n\<le>u" "int n\<le>v" using Suc.IH by (simp_all add: eq)
  have c0: "0\<le>c" using c by arith
  have cn: "0\<le>c*int n" by (rule mult_nonneg_nonneg[OF c0]; simp)
  have pos: "0\<le>u" "0\<le>v" using bounds cn by linarith+
  have a: "0\<le>c*u" "0\<le>c*v" "0\<le>c*(c+1)*v" using c0 pos by (intro mult_nonneg_nonneg; simp)+
  show ?case using bounds a pos by (simp_all add: eq algebra_simps; linarith)
qed

lemma consecutive_product_square_quotient:
  fixes c :: int and m n :: nat
  defines "u \<equiv> fst(consecutive_power c m)" and "w \<equiv> fst(consecutive_power c (m*n))"
  shows "w*(w+1)=u*(u+1)*snd(consecutive_power u n)^2"
  unfolding u_def w_def by (simp only: consecutive_product_composition fst_conv; rule consecutive_product_norm)

lemma consecutive_product_cone:
  fixes c :: int assumes hc: "1\<le>c"
  shows "c*snd(consecutive_power c n)\<le>fst(consecutive_power c n) \<and>
    fst(consecutive_power c n)\<le>(c+1)*snd(consecutive_power c n)"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  obtain u v where eq: "consecutive_power c n=(u,v)" by (cases "consecutive_power c n")
  have lo: "c*v\<le>u" and hi: "u\<le>(c+1)*v" using Suc.IH by (simp_all add: eq)
  have v: "0\<le>v" using lo hi by (simp add: algebra_simps; linarith)
  have cv: "0\<le>c*v" using hc v by (intro mult_nonneg_nonneg; linarith)
  show ?case using lo cv v by (simp add: eq algebra_simps; linarith)
qed

lemma consecutive_product_growth_step:
  fixes c :: int assumes hc: "1\<le>c"
  shows "(4*c+1)*(4*fst(consecutive_power c n)+1)\<le>4*fst(consecutive_power c (Suc n))+1 \<and>
    4*fst(consecutive_power c (Suc n))+1\<le>(4*c+3)*(4*fst(consecutive_power c n)+1)"
proof -
  obtain u v where eq: "consecutive_power c n=(u,v)" by (cases "consecutive_power c n")
  have lo: "c*v\<le>u" and hi: "u\<le>(c+1)*v" using consecutive_product_cone[OF hc, of n] by (simp_all add: eq)
  have a: "0\<le>c*((c+1)*v-u)" using hc hi by (intro mult_nonneg_nonneg; linarith)
  have b: "0\<le>(c+1)*(u-c*v)" using hc lo by (intro mult_nonneg_nonneg; linarith)
  show ?thesis using a b by (simp add: eq algebra_simps; linarith)
qed

lemma consecutive_product_height_window:
  fixes c :: int assumes hc: "1\<le>c"
  shows "(4*c+1)^n\<le>4*fst(consecutive_power c n)+1 \<and> 4*fst(consecutive_power c n)+1\<le>(4*c+3)^n"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have lo: "(4*c+1)*(4*c+1)^n\<le>(4*c+1)*(4*fst(consecutive_power c n)+1)"
    using Suc.IH hc by (intro mult_left_mono; linarith)
  have hi: "(4*c+3)*(4*fst(consecutive_power c n)+1)\<le>(4*c+3)*(4*c+3)^n"
    using Suc.IH hc by (intro mult_left_mono; linarith)
  show ?case using lo hi consecutive_product_growth_step[OF hc, of n] unfolding power_Suc by (meson order_trans)
qed

lemma consecutive_product_support:
  fixes P :: "int \<Rightarrow> bool"
  assumes mul: "\<And>x y. P(x*y) \<longleftrightarrow> P x \<and> P y"
  shows "(P(fst(consecutive_power c n)) \<and> P(fst(consecutive_power c n)+1)) \<longleftrightarrow>
    P c \<and> P(c+1) \<and> P(snd(consecutive_power c n))"
proof -
  note eq = arg_cong[where f=P, OF consecutive_product_norm[of c n]]
  show ?thesis using eq by (simp only: power2_eq_square mul; blast)
qed

lemma consecutive_product_support_multiple:
  fixes P :: "int \<Rightarrow> bool"
  assumes mul: "\<And>x y. P(x*y) \<longleftrightarrow> P x \<and> P y"
  shows "P(fst(consecutive_power c (m*n))) \<and> P(fst(consecutive_power c (m*n))+1) \<Longrightarrow>
    P(fst(consecutive_power c m)) \<and> P(fst(consecutive_power c m)+1)"
proof -
  note eq = arg_cong[where f=P, OF consecutive_product_square_quotient[of c m n]]
  assume h: "P(fst(consecutive_power c (m*n))) \<and> P(fst(consecutive_power c (m*n))+1)"
  show ?thesis using h eq unfolding mul by blast
qed

definition consecutive_join :: "int \<Rightarrow> int\<times>int \<Rightarrow> int\<times>int \<Rightarrow> int\<times>int" where
 "consecutive_join c p q = (fst p+fst q+2*fst p*fst q+2*c*(c+1)*snd p*snd q,
     (2*fst p+1)*snd q+(2*fst q+1)*snd p)"

lemma consecutive_product_add:
 "consecutive_power c (m+n)=consecutive_join c (consecutive_power c m) (consecutive_power c n)"
  by (induction n) (simp_all add: consecutive_join_def case_prod_beta algebra_simps)

lemma consecutive_product_double:
 "consecutive_power c (n+n)=(4*fst(consecutive_power c n)*(fst(consecutive_power c n)+1),
     2*(2*fst(consecutive_power c n)+1)*snd(consecutive_power c n))"
proof -
  note norm = consecutive_product_norm[of c n]
  show ?thesis unfolding consecutive_product_add consecutive_join_def using norm
    by (simp only: prod.inject; algebra)
qed

lemma consecutive_product_odd_squares:
  fixes c :: int and n :: nat
  defines "u \<equiv> fst(consecutive_power c n)" and "v \<equiv> snd(consecutive_power c n)"
    and "w \<equiv> fst(consecutive_power c (Suc(n+n)))"
  shows "w=c*(2*u+1+2*(c+1)*v)^2 \<and> w+1=(c+1)*(2*u+1+2*c*v)^2"
proof -
  have norm: "u*(u+1)=c*(c+1)*v^2" unfolding u_def v_def by (rule consecutive_product_norm)
  have wform: "w=(2*c+1)*(4*u*(u+1))+2*c*(c+1)*(2*(2*u+1)*v)+c"
    by (simp add: w_def u_def v_def consecutive_product_double)
  show ?thesis unfolding wform using norm by algebra
qed

lemma consecutive_product_order:
  fixes c :: int assumes hc: "1\<le>c"
  shows "fst(consecutive_power c m)<fst(consecutive_power c n) \<longleftrightarrow> m<n"
proof -
  have st: "fst(consecutive_power c k)<fst(consecutive_power c (Suc k))" for k
  proof -
    have cn: "0\<le>c*int k" using hc by (intro mult_nonneg_nonneg; simp; linarith)
    have u: "0\<le>fst(consecutive_power c k)" using consecutive_product_index_bound[OF hc, of k] cn by linarith
    have prod: "0\<le>c*fst(consecutive_power c k)" using hc u by (intro mult_nonneg_nonneg; linarith)
    show ?thesis using consecutive_product_growth_step[OF hc, of k] hc prod by (simp add: algebra_simps; linarith)
  qed
  have inc: "strict_mono (\<lambda>k. fst(consecutive_power c k))" by (simp only: strict_mono_Suc_iff; blast intro: st)
  show ?thesis using strict_mono_less[OF inc, of m n] by simp
qed

lemma consecutive_product_index_bracket:
  fixes c H :: int assumes hc: "1\<le>c" and lo: "fst(consecutive_power c n)\<le>H"
    and hi: "H<fst(consecutive_power c (Suc n))"
  shows "fst(consecutive_power c m)\<le>H \<longleftrightarrow> m\<le>n"
  using consecutive_product_order[OF hc, of n m] consecutive_product_order[OF hc, of m "Suc n"] lo hi by linarith

lemma consecutive_multiplier_odd:
  "\<exists>z::int. snd(consecutive_power c (2*t+1))=2*z+1"
proof -
  let ?u="fst(consecutive_power c t)" and ?v="snd(consecutive_power c t)"
  have step: "2*t+1=Suc(t+t)" by simp
  show ?thesis by (rule exI[of _ "4*?u*(?u+1)+(2*c+1)*((2*?u+1)*?v)"])
    (subst step; subst consecutive_power.simps(2); subst consecutive_product_double; simp add: algebra_simps)
qed

lemma consecutive_multiplier_twos:
  "\<exists>z::int. snd(consecutive_power c (2^e*(2*t+1)))=2^e*(2*z+1)"
proof (induction e)
  case 0 show ?case using consecutive_multiplier_odd by simp
next
  case (Suc e)
  let ?h="(2::nat)^e*(2*t+1)" and ?u="fst(consecutive_power c (2^e*(2*t+1)))"
  obtain z where hz: "snd(consecutive_power c ?h)=(2::int)^e*(2*z+1)" using Suc.IH by blast
  have eq: "2^Suc e*(2*t+1)=?h+?h" by (simp add: algebra_simps)
  show ?case by (rule exI[of _ "?u*(2*z+1)+z"])
    (subst eq; subst consecutive_product_double; simp only: snd_conv hz power_Suc; algebra)
qed

lemma consecutive_odd_dyadic_factors:
  "\<exists>a b::int. fst(consecutive_power c (2*t+1))=c*(2*a+1)^2 \<and>
    fst(consecutive_power c (2*t+1))+1=(c+1)*(2*b+1)^2"
proof -
  let ?u="fst(consecutive_power c t)" and ?v="snd(consecutive_power c t)"
  have eq: "2*t+1=Suc(t+t)" by simp
  note h=consecutive_product_odd_squares[where c=c and n=t]
  have ra: "2*?u+1+2*(c+1)*?v=2*(?u+(c+1)*?v)+1" by algebra
  have rb: "2*?u+1+2*c*?v=2*(?u+c*?v)+1" by algebra
  show ?thesis unfolding eq using h[unfolded ra rb] by blast
qed

lemma consecutive_even_dyadic_factors:
  fixes e t :: nat defines "n \<equiv> 2^Suc e*(2*t+1)"
  shows "\<exists>a b::int. fst(consecutive_power c n)=c*(c+1)*(2^Suc e*(2*a+1))^2 \<and>
    fst(consecutive_power c n)+1=(2*b+1)^2"
proof -
  let ?h="(2::nat)^e*(2*t+1)" and ?u="fst(consecutive_power c (2^e*(2*t+1)))"
  obtain a where ha: "snd(consecutive_power c ?h)=(2::int)^e*(2*a+1)"
    using consecutive_multiplier_twos[of c e t] by blast
  have norm: "?u*(?u+1)=c*(c+1)*(2^e*(2*a+1))^2"
    using consecutive_product_norm[of c ?h] by (simp only: ha)
  have n: "n=?h+?h" by (simp add: n_def algebra_simps)
  have x: "fst(consecutive_power c n)=4*?u*(?u+1)" by (subst n; subst consecutive_product_double; simp)
  have lo: "fst(consecutive_power c n)=c*(c+1)*(2^Suc e*(2*a+1))^2"
  proof -
    have "fst(consecutive_power c n)=4*(?u*(?u+1))" using x by algebra
    also have "...=4*(c*(c+1)*(2^e*(2*a+1))^2)" by (simp only: norm)
    also have "...=c*(c+1)*(2^Suc e*(2*a+1))^2" by (simp add: power2_eq_square algebra_simps)
    finally show ?thesis .
  qed
  have hi: "fst(consecutive_power c n)+1=(2*?u+1)^2" unfolding x by algebra
  show ?thesis using lo hi by blast
qed

lemma dyadic_odd_divisibility:
  fixes z :: int shows "(2::int)^k dvd 2^e*(2*z+1) \<longleftrightarrow> k\<le>e"
proof (induction k arbitrary: e)
  case 0 show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases e)
    case 0
    have no: "\<not>(2::int) dvd 2*z+1" by simp
    have two: "(2::int) dvd 2^Suc k" by simp
    have bad: "\<not>((2::int)^Suc k dvd 2*z+1)" using no two by (meson dvd_trans)
    show ?thesis using bad 0 by simp
  next
    case (Suc j)
    then show ?thesis using \<open>\<And>e. (2::int)^k dvd 2^e*(2*z+1) \<longleftrightarrow> k\<le>e\<close>[of j]
      by (simp add: mult.assoc)
  qed
qed

lemma consecutive_dyadic_return:
  fixes e t :: nat defines "n \<equiv> 2^e*(2*t+1)"
  shows "((2::int)^k dvd fst(consecutive_power c n) \<and>
    (2::int)^k dvd snd(consecutive_power c n)) \<longleftrightarrow> k\<le>e"
proof -
  obtain z where hz: "snd(consecutive_power c n)=(2::int)^e*(2*z+1)"
    using consecutive_multiplier_twos[of c e t] unfolding n_def by blast
  have lo: "(2::int)^k dvd fst(consecutive_power c n)" if le: "k\<le>e"
  proof (cases e)
    case 0 then show ?thesis using le by simp
  next
    case (Suc j)
    obtain a where eq: "fst(consecutive_power c n)=c*(c+1)*(2^e*(2*a+1))^2"
      using consecutive_even_dyadic_factors[where e=j and t=t and c=c] by (auto simp only: n_def Suc)
    have dv: "(2::int)^k dvd 2^e" by (rule le_imp_power_dvd[OF le])
    obtain w where w: "(2::int)^e=2^k*w" using dv by (auto elim: dvdE)
    show ?thesis unfolding eq dvd_def by (rule exI[of _ "c*(c+1)*2^k*(w*(2*a+1))^2"])
      (simp add: w power2_eq_square algebra_simps)
  qed
  show ?thesis unfolding hz dyadic_odd_divisibility using lo by blast
qed

lemma pell_positive_dyadic_index:
  assumes "0<(h::nat)" shows "\<exists>e t::nat. h=2^e*(2*t+1)"
  using assms
  proof (induction h rule: less_induct)
    case (less h)
    show ?case
    proof (cases "even h")
      case False then obtain t where "h=2*t+1" by (auto elim: oddE)
      then show ?thesis by (intro exI[of _ 0] exI[of _ t]; simp)
    next
      case True then obtain j where eq: "h=2*j" by (auto elim: evenE)
      have "0<j" "j<h" using less.prems eq by linarith+
      then obtain e t where et: "j=2^e*(2*t+1)" using less.IH by blast
      show ?thesis by (intro exI[of _ "Suc e"] exI[of _ t]; simp add: eq et algebra_simps)
    qed
  qed

lemma consecutive_dyadic_return_iff:
  "((2::int)^k dvd fst(consecutive_power c n) \<and> (2::int)^k dvd snd(consecutive_power c n))
    \<longleftrightarrow> (2::int)^k dvd int n"
proof (cases "n=0")
  case True then show ?thesis by simp
next
  case False
  obtain e t where idx: "n=2^e*(2*t+1)" using pell_positive_dyadic_index[of n] False by blast
  have cast: "int n=(2::int)^e*(2*int t+1)" by (simp add: idx algebra_simps)
  have r: "(2::int)^k dvd int n \<longleftrightarrow> k\<le>e" unfolding cast by (rule dyadic_odd_divisibility)
  have l: "((2::int)^k dvd fst(consecutive_power c n) \<and> (2::int)^k dvd snd(consecutive_power c n)) \<longleftrightarrow> k\<le>e"
    unfolding idx by (rule consecutive_dyadic_return)
  from l r show ?thesis by blast
qed

lemma consecutive_multiplier_shift:
  fixes e t :: nat defines "h \<equiv> 2^e*(2*t+1)"
  shows "\<exists>z::int. snd(consecutive_power c (m+h))-snd(consecutive_power c m)=2^e*(2*z+1)"
proof -
  obtain z where z: "snd(consecutive_power c h)=2^e*(2*z+1)"
    unfolding h_def using consecutive_multiplier_twos[of c e t] by blast
  obtain w where w: "fst(consecutive_power c h)=2^e*w"
    using consecutive_dyadic_return[where c=c and k=e and e=e and t=t] unfolding h_def
    by (auto elim: dvdE)
  show ?thesis by (rule exI[of _ "fst(consecutive_power c m)*(2*z+1)+z+w*snd(consecutive_power c m)"])
    (simp only: consecutive_product_add[of c m h] consecutive_join_def snd_conv z w; algebra)
qed

lemma consecutive_multiplier_isometry:
  "(2::int)^k dvd snd(consecutive_power c (m+h))-snd(consecutive_power c m) \<longleftrightarrow> (2::int)^k dvd int h"
proof (cases "h=0")
  case True then show ?thesis by simp
next
  case False
  obtain e t where idx: "h=2^e*(2*t+1)" using pell_positive_dyadic_index[of h] False by blast
  obtain z where z: "snd(consecutive_power c (m+h))-snd(consecutive_power c m)=2^e*(2*z+1)"
    unfolding idx using consecutive_multiplier_shift[where c=c and m=m and e=e and t=t] by blast
  have cast: "int h=(2::int)^e*(2*int t+1)" by (simp add: idx algebra_simps)
  show ?thesis by (simp only: z cast dyadic_odd_divisibility)
qed

lemma consecutive_multiplier_phase:
  "\<exists>n<2^k. (2::int)^k dvd y-snd(consecutive_power c n)"
proof (induction k)
  case 0 then show ?case by (intro exI[of _ 0]; simp)
next
  case (Suc k)
  obtain n q where hn: "n<(2::nat)^k" and hq: "y-snd(consecutive_power c n)=2^k*q"
    using Suc.IH by (auto elim: dvdE)
  obtain z where hz: "snd(consecutive_power c (n+2^k))-snd(consecutive_power c n)=2^k*(2*z+1)"
    using consecutive_multiplier_shift[where c=c and m=n and e=k and t=0] by auto
  show ?case
  proof (cases "even q")
    case True then obtain j where j: "q=2*j" by (auto elim: evenE)
    have "y-snd(consecutive_power c n)=2^Suc k*j" by (simp add: hq j mult_ac)
    with hn show ?thesis by (intro exI[of _ n]; auto simp: dvd_def)
  next
    case False then obtain j where j: "q=2*j+1" by (auto elim: oddE)
    have eq: "y-snd(consecutive_power c (n+2^k))=2^Suc k*(j-z)"
      using hz hq[unfolded j] by (simp add: algebra_simps; linarith)
    with hn show ?thesis by (intro exI[of _ "n+2^k"]; auto simp: dvd_def)
  qed
qed

lemma consecutive_branch_parity:
  "(2::int) dvd fst(consecutive_power c n)-c*snd(consecutive_power c n)"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  obtain a b where ab: "consecutive_power c n=(a,b)" by (cases "consecutive_power c n"; blast)
  obtain q where q: "a-c*b=2*q" using Suc.IH unfolding ab fst_conv snd_conv dvd_def by blast
  show ?case unfolding dvd_def by (rule exI[of _ "q+c*b"]; simp add: ab; insert q; algebra)
qed

lemma dyadic_root_separation:
  fixes x a :: int assumes "2 dvd x-a" "2^k dvd x*(x+1)-a*(a+1)"
  shows "2^k dvd x-a"
proof -
  have odd: "odd (x+a+1)" using assms(1) by presburger
  have cop: "coprime ((2::int)^k) (x+a+1)" using odd by simp
  have eq: "x*(x+1)-a*(a+1)=(x-a)*(x+a+1)" by algebra
  show ?thesis using assms(2)[unfolded eq] coprime_dvd_mult_left_iff[OF cop] by blast
qed

lemma consecutive_dyadic_orbit:
  "(\<exists>n<2^Suc k. (2::int)^Suc k dvd x-fst(consecutive_power c n) \<and> (2::int)^Suc k dvd y-snd(consecutive_power c n))
    \<longleftrightarrow> 2 dvd x-c*y \<and> (2::int)^Suc k dvd x*(x+1)-c*(c+1)*y^2"
proof -
  let ?M="(2::int)^Suc k"
  have transfer: "(?M dvd x-fst(consecutive_power c n)) \<longleftrightarrow> 2 dvd x-c*y \<and> ?M dvd x*(x+1)-c*(c+1)*y^2"
    if hy: "?M dvd y-snd(consecutive_power c n)" for n
  proof -
    let ?a="fst(consecutive_power c n)" and ?b="snd(consecutive_power c n)"
    obtain j where j: "y-?b=?M*j" using hy by (auto elim: dvdE)
    obtain p where p: "?a-c*?b=2*p" using consecutive_branch_parity[of c n] unfolding dvd_def by blast
    note norm=consecutive_product_norm[of c n]
    have eq: "x*(x+1)-c*(c+1)*y^2=(x-?a)*(x+?a+1)-?M*(c*(c+1)*j*(y+?b))"
    proof -
      have "?M*(c*(c+1)*j*(y+?b))=c*(c+1)*(?M*j)*(y+?b)" by algebra
      also have "...=c*(c+1)*(y-?b)*(y+?b)" by (simp only: j)
      finally show ?thesis using norm by (simp add: algebra_simps power2_eq_square; linarith)
    qed
    have adjust: "c*(y-?b)=2*(c*(2^k)*j)" by (simp only: j power_Suc; algebra)
    show ?thesis
    proof
      assume "?M dvd x-?a" then obtain w where w: "x-?a=?M*w" by (auto elim: dvdE)
      have "x-c*y=2*(2^k*w+p-c*2^k*j)" using w p adjust by (simp add: algebra_simps; linarith)
      moreover have "x*(x+1)-c*(c+1)*y^2=?M*(w*(x+?a+1)-c*(c+1)*j*(y+?b))"
        by (simp only: eq w; algebra)
      ultimately show "2 dvd x-c*y \<and> ?M dvd x*(x+1)-c*(c+1)*y^2" unfolding dvd_def by blast
    next
      assume "2 dvd x-c*y \<and> ?M dvd x*(x+1)-c*(c+1)*y^2"
      then obtain q r where q: "x-c*y=2*q" and r: "x*(x+1)-c*(c+1)*y^2=?M*r" unfolding dvd_def by blast
      have par: "x-?a=2*(q-p+c*2^k*j)" using q p adjust by (simp add: algebra_simps; linarith)
      have dif: "x*(x+1)-?a*(?a+1)=?M*(r+c*(c+1)*j*(y+?b))" using r eq by (simp add: algebra_simps power2_eq_square; linarith)
      show "?M dvd x-?a" by (rule dyadic_root_separation; use par dif in \<open>simp only: dvd_def; blast\<close>)
    qed
  qed
  show ?thesis using transfer consecutive_multiplier_phase[where c=c and y=y and k="Suc k"] by blast
qed

definition quadratic_lift_step :: "int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int" where
  "quadratic_lift_step A p = (let x = fst p - snd p*(fst p*(fst p+1)-A)
    in (x,snd p*(2-snd p*(2*x+1))))"

fun quadratic_lift :: "int \<Rightarrow> nat \<Rightarrow> int \<times> int" where
  "quadratic_lift A 0 = (0,1)"
| "quadratic_lift A (Suc r) = quadratic_lift_step A (quadratic_lift A r)"

lemma quadratic_lift_double:
  fixes A M x b :: int
  assumes hf: "M dvd x*(x+1)-A" and hi: "M dvd 1-b*(2*x+1)"
  defines "p \<equiv> quadratic_lift_step A (x,b)"
  shows "M^2 dvd fst p*(fst p+1)-A \<and> M^2 dvd 1-snd p*(2*fst p+1) \<and> M dvd fst p-x"
proof -
  obtain f i where f: "x*(x+1)-A=M*f" and i: "1-b*(2*x+1)=M*i" using hf hi unfolding dvd_def by blast
  let ?u="x-b*(x*(x+1)-A)"
  have eu: "?u*(?u+1)-A=(x*(x+1)-A)*((1-b*(2*x+1))+b^2*(x*(x+1)-A))" by algebra
  have ei: "1-b*(2*?u+1)=(1-b*(2*x+1))+2*b^2*(x*(x+1)-A)" by algebra
  have inv: "1-b*(2-b*(2*?u+1))*(2*?u+1)=(1-b*(2*?u+1))^2" by algebra
  have root: "?u*(?u+1)-A=M^2*(f*(i+b^2*f))" by (subst eu; simp only: f i; algebra)
  have deriv: "1-b*(2-b*(2*?u+1))*(2*?u+1)=M^2*(i+2*b^2*f)^2" by (subst inv; subst ei; simp only: i f; algebra)
  have delta: "?u-x=M*(-b*f)" by (simp only: f; algebra)
  show ?thesis unfolding p_def quadratic_lift_step_def Let_def fst_conv snd_conv dvd_def using root deriv delta by blast
qed

lemma quadratic_lift_precision:
  fixes A :: int assumes ha: "2 dvd A"
  shows "2^(2^r) dvd fst(quadratic_lift A r)*(fst(quadratic_lift A r)+1)-A \<and>
    2^(2^r) dvd 1-snd(quadratic_lift A r)*(2*fst(quadratic_lift A r)+1) \<and> 2 dvd fst(quadratic_lift A r)"
proof (induction r)
  case 0 then show ?case using ha by simp
next
  case (Suc r)
  obtain x b where p: "quadratic_lift A r=(x,b)" by (cases "quadratic_lift A r"; blast)
  let ?M="(2::int)^(2^r)"
  let ?q="quadratic_lift_step A (x,b)"
  have df: "?M^2 dvd fst ?q*(fst ?q+1)-A" and di: "?M^2 dvd 1-snd ?q*(2*fst ?q+1)" and dx: "?M dvd fst ?q-x"
    using quadratic_lift_double[of ?M x A b] Suc.IH unfolding p fst_conv snd_conv by blast+
  have two: "(2::int) dvd ?M" by simp
  have hx: "even x" using Suc.IH[unfolded p fst_conv] by blast
  have par: "2 dvd fst ?q" using dvd_trans[OF two dx] hx by simp
  have eq: "(2::int)^(2^Suc r)=?M^2" by (simp add: power_mult[symmetric] mult.commute)
  show ?case using df di par by (simp only: quadratic_lift.simps p eq)
qed

lemma quadratic_lift_branch:
  fixes A x s :: int
  assumes ha: "2 dvd A" and hk: "k \<le> 2^r" and hp: "2 dvd x-s" and hit: "2^k dvd x*(x+1)-A"
  defines "e \<equiv> fst(quadratic_lift A r)"
  shows "2^k dvd x-(if even s then e else -1-e)"
proof -
  have hf: "(2::int)^(2^r) dvd e*(e+1)-A" and he: "2 dvd e"
    using quadratic_lift_precision[OF ha, of r] unfolding e_def by blast+
  have sm: "2^k dvd e*(e+1)-A" using dvd_trans[OF le_imp_power_dvd[OF hk] hf] .
  have eq: "x*(x+1)-e*(e+1)=(x*(x+1)-A)-(e*(e+1)-A)" by algebra
  have d: "2^k dvd x*(x+1)-e*(e+1)" unfolding eq using dvd_diff[OF hit sm] .
  show ?thesis
  proof (cases "even s")
    case True
    have "2 dvd x-e" using True hp he by presburger
    then show ?thesis using dyadic_root_separation[OF _ d] True by simp
  next
    case False
    have par: "2 dvd x-(-1-e)" using False hp he by presburger
    have fac: "(-1-e)*(-1-e+1)=e*(e+1)" by algebra
    have "2^k dvd x-(-1-e)" by (rule dyadic_root_separation[OF par]; simp only: fac d)
    then show ?thesis using False by simp
  qed
qed

lemma consecutive_dyadic_root_recovery:
  fixes c y :: int and n :: nat
  assumes hk: "k \<le> 2^r"
  defines "u \<equiv> fst(consecutive_power c n)" and "y \<equiv> snd(consecutive_power c n)"
    and "e \<equiv> fst(quadratic_lift (c*(c+1)*y^2) r)"
  shows "2^k dvd u-(if even (c*y) then e else -1-e)"
proof -
  have even: "2 dvd c*(c+1)*y^2" by simp
  have par: "2 dvd u-c*y" unfolding u_def y_def by (rule consecutive_branch_parity)
  have norm: "2^k dvd u*(u+1)-c*(c+1)*y^2" unfolding u_def y_def by (simp only: consecutive_product_norm diff_self dvd_0_right)
  show ?thesis unfolding e_def by (rule quadratic_lift_branch[OF even hk par norm])
qed

lemma consecutive_lower_fiber:
  fixes c y :: int and n :: nat
  defines "u \<equiv> fst(consecutive_power c n)" and "v \<equiv> snd(consecutive_power c n)"
  shows "(\<exists>j<2^Suc k. (2::int)^Suc k dvd u-fst(consecutive_power c j) \<and> (2::int)^Suc k dvd y-snd(consecutive_power c j))
    \<longleftrightarrow> 2 dvd c*(y-v) \<and> (2::int)^Suc k dvd c*(c+1)*(y^2-v^2)"
proof -
  have norm: "u*(u+1)=c*(c+1)*v^2" unfolding u_def v_def by (rule consecutive_product_norm)
  have par: "2 dvd u-c*v" unfolding u_def v_def by (rule consecutive_branch_parity)
  have pe: "c*(y-v)=(u-c*v)-(u-c*y)" by algebra
  have de: "u*(u+1)-c*(c+1)*y^2= -(c*(c+1)*(y^2-v^2))" unfolding norm by algebra
  show ?thesis by (simp only: consecutive_dyadic_orbit pe dvd_diff_right_iff[OF par] de dvd_minus_iff)
qed

lemma dyadic_square_descent:
  fixes M T y :: int
  shows "4^e*M dvd y^2-4^e*T \<longleftrightarrow> (\<exists>z::int. y=2^e*z \<and> M dvd z^2-T)"
proof (induction e arbitrary: y)
  case 0 then show ?case by auto
next
  case (Suc e)
  let ?B="(4::int)^e"
  show ?case
  proof
    assume "4^Suc e*M dvd y^2-4^Suc e*T"
    then obtain h where hh: "y^2-4^Suc e*T=(4^Suc e*M)*h" unfolding dvd_def by blast
    have ev: "even (y^2)" using hh by (simp add: algebra_simps; presburger)
    then obtain w where w: "y=2*w" by (simp; auto elim: evenE)
    have "w^2-?B*T=(?B*M)*h" using hh[unfolded w] by (simp add: power2_eq_square algebra_simps; linarith)
    then have "?B*M dvd w^2-?B*T" unfolding dvd_def by blast
    then obtain z where wz: "w=2^e*z" and dz: "M dvd z^2-T" using Suc.IH[of w] by blast
    show "\<exists>z. y=2^Suc e*z \<and> M dvd z^2-T" using dz by (intro exI[of _ z]; simp add: w wz mult.assoc)
  next
    assume "\<exists>z. y=2^Suc e*z \<and> M dvd z^2-T"
    then obtain z where yz: "y=2^Suc e*z" and dz: "M dvd z^2-T" by blast
    have "?B*M dvd (2^e*z)^2-?B*T" using Suc.IH[of "2^e*z"] dz by blast
    then obtain h where hh: "(2^e*z)^2-?B*T=(?B*M)*h" unfolding dvd_def by blast
    show "4^Suc e*M dvd y^2-4^Suc e*T" unfolding dvd_def by (rule exI[of _ h]; unfold yz; use hh in \<open>simp add: power2_eq_square algebra_simps; linarith\<close>)
  qed
qed

lemma dyadic_odd_square_fiber:
  fixes b y :: int defines "R \<equiv> 2*b+1"
  shows "4*2^k dvd y^2-R^2 \<longleftrightarrow> 2*2^k dvd y-R \<or> 2*2^k dvd y+R"
proof
  assume "4*2^k dvd y^2-R^2"
  then obtain h where hh: "y^2-R^2=(4*2^k)*h" unfolding dvd_def by blast
  have eq: "y^2=R^2+(4*2^k)*h" using hh by linarith
  have "odd (y^2)" by (simp add: eq R_def)
  then obtain w where w: "y=2*w+1" by (simp; auto elim: oddE)
  have "w*(w+1)-b*(b+1)=2^k*h" using hh unfolding w R_def by (simp add: power2_eq_square algebra_simps; linarith)
  then have hit: "2^k dvd w*(w+1)-b*(b+1)" unfolding dvd_def by blast
  show "2*2^k dvd y-R \<or> 2*2^k dvd y+R"
  proof (cases "even (w-b)")
    case True
    obtain j where j: "w-b=2^k*j" using dyadic_root_separation[OF True hit] unfolding dvd_def by blast
    have "y-R=(2*2^k)*j" using j unfolding w R_def by (simp add: algebra_simps; linarith)
    then show ?thesis unfolding dvd_def by blast
  next
    case False then have par: "2 dvd w-(-1-b)" by presburger
    have f: "(-1-b)*(-1-b+1)=b*(b+1)" by algebra
    have "2^k dvd w-(-1-b)" by (rule dyadic_root_separation[OF par]; simp only: f hit)
    then obtain j where j: "w-(-1-b)=2^k*j" unfolding dvd_def by blast
    have "y+R=(2*2^k)*j" using j unfolding w R_def by (simp add: algebra_simps; linarith)
    then show ?thesis unfolding dvd_def by blast
  qed
next
  assume "2*2^k dvd y-R \<or> 2*2^k dvd y+R"
  then consider (plus) j where "y-R=(2*2^k)*j" | (minus) j where "y+R=(2*2^k)*j" unfolding dvd_def by blast
  then show "4*2^k dvd y^2-R^2"
  proof cases
    case (plus j) then have eq: "y=R+(2*2^k)*j" by linarith
    show ?thesis unfolding eq dvd_def by (rule exI[of _ "j*(R+2^k*j)"]; algebra)
  next
    case (minus j) then have eq: "y= -R+(2*2^k)*j" by linarith
    show ?thesis unfolding eq dvd_def by (rule exI[of _ "j*(-R+2^k*j)"]; algebra)
  qed
qed

lemma dyadic_square_lift_fiber:
  fixes A y :: int assumes ha: "2 dvd A" and hk: "k \<le> 2^r"
  defines "R \<equiv> 2*fst(quadratic_lift A r)+1"
  shows "4*2^k dvd y^2-(4*A+1) \<longleftrightarrow> 2*2^k dvd y-R \<or> 2*2^k dvd y+R"
proof -
  let ?e="fst(quadratic_lift A r)"
  have "(2::int)^(2^r) dvd ?e*(?e+1)-A" using quadratic_lift_precision[OF ha, of r] by blast
  then have "2^k dvd ?e*(?e+1)-A" using le_imp_power_dvd[OF hk, of "2::int"] dvd_trans by blast
  then obtain h where hh: "?e*(?e+1)-A=2^k*h" unfolding dvd_def by blast
  have delta: "R^2-(4*A+1)=(4*2^k)*h" using hh unfolding R_def by (simp add: algebra_simps power2_eq_square; linarith)
  have dv: "4*2^k dvd R^2-(4*A+1)" unfolding delta by simp
  have eq: "y^2-R^2=(y^2-(4*A+1))-(R^2-(4*A+1))" by algebra
  have iff: "(4*2^k dvd y^2-R^2) \<longleftrightarrow> (4*2^k dvd y^2-(4*A+1))" unfolding eq by (rule dvd_diff_left_iff[OF dv])
  show ?thesis using iff dyadic_odd_square_fiber[where b="?e" and y=y and k=k] unfolding R_def by blast
qed

lemma dyadic_square_zero_fiber:
  fixes y :: int
  shows "(4^e dvd y^2 \<longleftrightarrow> 2^e dvd y) \<and> (4^e*2 dvd y^2 \<longleftrightarrow> 2^e*2 dvd y)"
proof -
  have a: "(4^e dvd y^2) \<longleftrightarrow> (\<exists>z::int. y=2^e*z)" using dyadic_square_descent[where M=1 and T=0 and y=y and e=e] by simp
  have b: "(4^e*2 dvd y^2) \<longleftrightarrow> (\<exists>z::int. y=2^e*z \<and> even z)" using dyadic_square_descent[where M=2 and T=0 and y=y and e=e] by simp
  have eq: "(\<exists>z::int. y=2^e*z \<and> even z) \<longleftrightarrow> 2^e*2 dvd y"
  proof
    assume "\<exists>z::int. y=2^e*z \<and> even z"
    then obtain w where "y=2^e*(2*w)" unfolding dvd_def by blast
    then show "2^e*2 dvd y" unfolding dvd_def by (metis mult.assoc)
  next
    assume "2^e*2 dvd y" then obtain w where w: "y=(2^e*2)*w" unfolding dvd_def by blast
    show "\<exists>z::int. y=2^e*z \<and> even z" by (intro exI[of _ "2*w"]; simp add: w mult.assoc)
  qed
  show ?thesis using a b eq unfolding dvd_def by blast
qed

lemma dyadic_odd_square_existence:
  fixes T :: int shows "(\<exists>w::int. 8*2^k dvd (2*w+1)^2-T) \<longleftrightarrow> 8 dvd T-1"
proof
  assume "\<exists>w::int. 8*2^k dvd (2*w+1)^2-T"
  then obtain w j where hh: "(2*w+1)^2-T=(8*2^k)*j" unfolding dvd_def by blast
  have "even (w*(w+1))" by simp
  then obtain v where v: "w*(w+1)=2*v" unfolding dvd_def by blast
  show "8 dvd T-1" unfolding dvd_def by (rule exI[of _ "v-2^k*j"]; use hh v in \<open>simp add: power2_eq_square algebra_simps; linarith\<close>)
next
  assume "8 dvd T-1" then obtain a where a: "T-1=8*a" unfolding dvd_def by blast
  let ?e="fst(quadratic_lift (2*a) (Suc k))"
  have "(2::int)^(2^Suc k) dvd ?e*(?e+1)-2*a" using quadratic_lift_precision[where A="2*a" and r="Suc k"] by simp
  then have "(2::int)^Suc k dvd ?e*(?e+1)-2*a" using le_imp_power_dvd[of "Suc k" "2^Suc k" "2::int"] less_imp_le[OF less_exp, of "Suc k"] dvd_trans by blast
  then obtain j where j: "?e*(?e+1)-2*a=2^Suc k*j" unfolding dvd_def by blast
  show "\<exists>w::int. 8*2^k dvd (2*w+1)^2-T" unfolding dvd_def
    by (intro exI[of _ ?e] exI[of _ j]; use j a in \<open>simp add: power2_eq_square algebra_simps; linarith\<close>)
qed

lemma weighted_square_reduction:
  fixes g M d i X y :: int assumes inv: "M dvd d*i-1"
  shows "g*M dvd g*d*y^2-X \<longleftrightarrow> (\<exists>U. X=g*U \<and> M dvd y^2-i*U)"
proof -
  obtain b where b: "d*i-1=M*b" using inv unfolding dvd_def by blast
  show ?thesis
  proof
    assume "g*M dvd g*d*y^2-X" then obtain h where h: "g*d*y^2-X=g*M*h" unfolding dvd_def by blast
    have x: "X=g*(d*y^2-M*h)" using h by (simp add: algebra_simps; linarith)
    have eq: "y^2-i*(d*y^2-M*h)=M*(i*h-b*y^2)" using arg_cong[OF b, of "\<lambda>z. z*y^2"] by (simp add: algebra_simps; linarith)
    show "\<exists>U. X=g*U \<and> M dvd y^2-i*U" using x eq unfolding dvd_def by blast
  next
    assume "\<exists>U. X=g*U \<and> M dvd y^2-i*U"
    then obtain U j where u: "X=g*U" and j: "y^2-i*U=M*j" unfolding dvd_def by blast
    have "g*d*y^2-X=(g*M)*(d*j+b*U)" unfolding u using arg_cong[OF b, of "\<lambda>z. g*U*z"] arg_cong[OF j, of "\<lambda>z. g*d*z"]
      by (simp add: algebra_simps; linarith)
    then show "g*M dvd g*d*y^2-X" unfolding dvd_def by blast
  qed
qed

lemma consecutive_product_subtract:
  fixes c :: int and m n :: nat
  defines "a \<equiv> consecutive_power c m" and "b \<equiv> consecutive_power c (m+n)"
  shows "fst(consecutive_power c n)=fst b+fst a+2*fst b*fst a-2*c*(c+1)*snd b*snd a \<and>
    snd(consecutive_power c n)=(2*fst a+1)*snd b-(2*fst b+1)*snd a"
proof -
  note norm=consecutive_product_norm[of c m]
  show ?thesis unfolding a_def b_def consecutive_product_add consecutive_join_def fst_conv snd_conv
    using arg_cong[OF norm, of \<open>\<lambda>z. (2*fst(consecutive_power c n)+1)*z\<close>]
      arg_cong[OF norm, of \<open>\<lambda>z. snd(consecutive_power c n)*z\<close>]
    by (simp add: algebra_simps power2_eq_square; intro conjI; linarith)
qed

lemma consecutive_reflected_return:
  assumes ret: "(2::int)^k dvd int m+int n"
  shows "2^k dvd fst(consecutive_power c n)-fst(consecutive_power c m) \<and>
    2^k dvd snd(consecutive_power c n)+snd(consecutive_power c m)"
proof -
  let ?M="(2::int)^k" and ?a="consecutive_power c m"
  obtain p q where p: "fst(consecutive_power c (m+n))=?M*p" and q: "snd(consecutive_power c (m+n))=?M*q"
    using ret consecutive_dyadic_return_iff[where k=k and c=c and n="m+n"] by (simp only: of_nat_add dvd_def; blast)
  have u: "fst(consecutive_power c n)-fst ?a=?M*((1+2*fst ?a)*p-2*c*(c+1)*q*snd ?a)"
    using consecutive_product_subtract[where c=c and m=m and n=n, unfolded p q] by (simp add: algebra_simps; linarith)
  have v: "snd(consecutive_power c n)+snd ?a=?M*((2*fst ?a+1)*q-2*p*snd ?a)"
    using consecutive_product_subtract[where c=c and m=m and n=n, unfolded p q] by (simp add: algebra_simps; linarith)
  show ?thesis using u v unfolding dvd_def by blast
qed

lemma consecutive_multiplier_difference:
  "(2::int)^k dvd snd(consecutive_power c n)-snd(consecutive_power c m) \<longleftrightarrow> 2^k dvd int n-int m"
proof -
  have f: "2^k dvd snd(consecutive_power c b)-snd(consecutive_power c a) \<longleftrightarrow> (2::int)^k dvd int b-int a"
    if "a\<le>b" for a b :: nat
    using consecutive_multiplier_isometry[where c=c and m=a and h="b-a" and k=k] that by (simp add: of_nat_diff)
  show ?thesis
  proof (cases "m\<le>n")
    case True then show ?thesis by (rule f)
  next
    case False then have rev: "n\<le>m" by simp
    have neg: "x-y= -(y-x)" for x y :: int by simp
    from f[OF rev] show ?thesis by (simp only: neg[of "snd(consecutive_power c n)" "snd(consecutive_power c m)"] neg[of "int n" "int m"] dvd_minus_iff)
  qed
qed

lemma consecutive_multiplier_reflection:
  "(2::int)^k dvd snd(consecutive_power c n)+snd(consecutive_power c m) \<longleftrightarrow> 2^k dvd int n+int m"
proof
  let ?M="(2::int)^k" and ?p="((2::nat)^k-1)*m"
  assume hit: "?M dvd snd(consecutive_power c n)+snd(consecutive_power c m)"
  have eq: "int m+int ?p=?M*int m" by (simp add: of_nat_diff algebra_simps)
  have ret: "?M dvd int m+int ?p" unfolding eq by simp
  have mirror: "?M dvd snd(consecutive_power c ?p)+snd(consecutive_power c m)"
    using consecutive_reflected_return[where c=c, OF ret] by blast
  have diff: "?M dvd snd(consecutive_power c n)-snd(consecutive_power c ?p)" using dvd_diff[OF hit mirror] by simp
  have idx: "?M dvd int n-int ?p" using diff consecutive_multiplier_difference by blast
  show "?M dvd int n+int m" using dvd_add[OF idx ret] by (simp add: algebra_simps)
next
  assume "(2::int)^k dvd int n+int m"
  then show "2^k dvd snd(consecutive_power c n)+snd(consecutive_power c m)"
    using consecutive_reflected_return[where m=m and n=n and k=k and c=c] by (simp add: add.commute)
qed

fun consecutive_phase :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat" where
  "consecutive_phase c y 0=0"
| "consecutive_phase c y (Suc k)=(let a=consecutive_phase c y k in
    if (2::int)^Suc k dvd y-snd(consecutive_power c a) then a else a+2^k)"

lemma consecutive_phase_decode:
  "consecutive_phase c y k < 2^k \<and> (2::int)^k dvd y-snd(consecutive_power c (consecutive_phase c y k))"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  let ?a="consecutive_phase c y k" and ?M="(2::int)^k"
  have ha: "?a<2^k" using Suc.IH by blast
  obtain q where hq: "y-snd(consecutive_power c ?a)=?M*q" using Suc.IH unfolding dvd_def by blast
  show ?case
  proof (cases "(2::int)^Suc k dvd y-snd(consecutive_power c ?a)")
    case True then show ?thesis using ha by (simp add: Let_def)
  next
    case False
    have "odd q" using False unfolding hq by simp
    then obtain j where j: "q=2*j+1" by (auto elim: oddE)
    obtain z where hz: "snd(consecutive_power c (?a+2^k))-snd(consecutive_power c ?a)=?M*(2*z+1)"
      using consecutive_multiplier_shift[where c=c and m="?a" and e=k and t=0] by auto
    have eq: "y-snd(consecutive_power c (?a+2^k))=2^Suc k*(j-z)"
      using hq[unfolded j] hz by (simp add: algebra_simps; linarith)
    have dv: "(2::int)^Suc k dvd y-snd(consecutive_power c (?a+2^k))" unfolding eq by simp
    from ha dv False show ?thesis by (simp only: consecutive_phase.simps Let_def if_False; simp)
  qed
qed

lemma consecutive_signed_phase_class:
  fixes c y :: int and k :: nat defines "a \<equiv> consecutive_phase c y k"
  shows "((2::int)^k dvd snd(consecutive_power c n)-y \<longleftrightarrow> 2^k dvd int n-int a) \<and>
    ((2::int)^k dvd snd(consecutive_power c n)+y \<longleftrightarrow> 2^k dvd int n+int a)"
proof -
  let ?v="snd(consecutive_power c a)" and ?w="snd(consecutive_power c n)"
  have d: "(2::int)^k dvd y-?v" using consecutive_phase_decode[of c y k] unfolding a_def by blast
  have minus: "?w-?v=(?w-y)+(y-?v)" by algebra
  have plus: "?w+y=(?w+?v)+(y-?v)" by algebra
  have dm: "((2::int)^k dvd ?w-?v) \<longleftrightarrow> 2^k dvd ?w-y" by (subst minus; rule dvd_add_left_iff[OF d])
  have dp: "((2::int)^k dvd ?w+y) \<longleftrightarrow> 2^k dvd ?w+?v" by (subst plus; rule dvd_add_left_iff[OF d])
  show ?thesis using dm dp consecutive_multiplier_difference[where c=c and n=n and m=a and k=k]
    consecutive_multiplier_reflection[where c=c and n=n and m=a and k=k] by blast
qed

lemma residue_pair_first_hit:
  fixes S t a b :: int assumes hs: "0<S"
  defines "f \<equiv> t+min ((a-t) mod S) ((b-t) mod S)"
  shows "t\<le>f \<and> (S dvd f-a \<or> S dvd f-b) \<and> (\<forall>j. t\<le>j \<longrightarrow> (S dvd j-a \<or> S dvd j-b) \<longrightarrow> f\<le>j)"
proof -
  have hit: "S dvd t+(x-t) mod S-x" for x
  proof -
    have "t+(x-t) mod S-x = S*(-((x-t) div S))" using div_mult_mod_eq[of "x-t" S] by (simp add: algebra_simps; linarith)
    then show ?thesis unfolding dvd_def by blast
  qed
  have low: "(x-t) mod S\<le>j-t" if jt: "t\<le>j" and dj: "S dvd j-x" for x j
  proof -
    obtain q where q: "j-x=S*q" using dj unfolding dvd_def by blast
    have eq: "x-t=(j-t)+(-q)*S" using q by (simp add: algebra_simps; linarith)
    have rem: "(x-t) mod S=(j-t) mod S" by (subst eq; rule mod_mult_self1)
    show ?thesis unfolding rem using jt by (intro zmod_le_nonneg_dividend; linarith)
  qed
  have "t\<le>f" unfolding f_def using hs by simp
  moreover have "S dvd f-a \<or> S dvd f-b" unfolding f_def using hit[of a] hit[of b] by (auto simp: min_def)
  moreover have "f\<le>j" if "t\<le>j" "S dvd j-a \<or> S dvd j-b" for j
    using that low[where j=j and x=a] low[where j=j and x=b] unfolding f_def by (auto simp: min_def; linarith)
  ultimately show ?thesis by blast
qed

definition lower_window :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
 "lower_window c M m h \<longleftrightarrow> M dvd fst(consecutive_power c (m+h))-fst(consecutive_power c m) \<and>
   M dvd fst(consecutive_power c (Suc (m+h)))-fst(consecutive_power c (Suc m))"

lemma consecutive_lower_recurrence:
 "fst(consecutive_power c (Suc (Suc n)))+fst(consecutive_power c n)=2*(2*c+1)*fst(consecutive_power c (Suc n))+2*c"
 by (cases "consecutive_power c n"; simp add: algebra_simps)

lemma consecutive_lower_window_shift:
 "lower_window c M m h \<longleftrightarrow> lower_window c M 0 h"
proof (induction m)
  case 0 show ?case by simp
next
  case (Suc m)
  let ?d="\<lambda>j. fst(consecutive_power c (j+h))-fst(consecutive_power c j)"
  have eq: "?d (Suc (Suc m))=2*(2*c+1)*?d (Suc m)-?d m"
    using consecutive_lower_recurrence[of c "m+h"] consecutive_lower_recurrence[of c m]
    by (simp only: add_Suc; simp only: algebra_simps; linarith)
  have step: "(M dvd ?d (Suc m) \<and> M dvd ?d (Suc (Suc m))) \<longleftrightarrow> (M dvd ?d m \<and> M dvd ?d (Suc m))"
  proof
    assume "M dvd ?d (Suc m) \<and> M dvd ?d (Suc (Suc m))"
    then obtain p q where p: "?d (Suc m)=M*p" and q: "?d (Suc (Suc m))=M*q" unfolding dvd_def by blast
    have "?d m=M*(2*(2*c+1)*p-q)" using eq[unfolded p q] by (simp add: algebra_simps; linarith)
    then show "M dvd ?d m \<and> M dvd ?d (Suc m)" using p unfolding dvd_def by blast
  next
    assume "M dvd ?d m \<and> M dvd ?d (Suc m)"
    then obtain p q where p: "?d m=M*p" and q: "?d (Suc m)=M*q" unfolding dvd_def by blast
    have "?d (Suc (Suc m))=M*(2*(2*c+1)*q-p)" by (simp only: eq p q; algebra)
    then show "M dvd ?d (Suc m) \<and> M dvd ?d (Suc (Suc m))" using q unfolding dvd_def by blast
  qed
  show ?case using step Suc.IH by (simp only: lower_window_def add_Suc)
qed

lemma consecutive_lower_window_origin:
 "lower_window c M 0 h \<longleftrightarrow> M dvd fst(consecutive_power c h) \<and> M dvd 2*c*(c+1)*snd(consecutive_power c h)"
proof -
  obtain u v where p: "consecutive_power c h=(u,v)" by (cases "consecutive_power c h"; blast)
  have shift: "(M dvd u \<and> M dvd (2*c+1)*u+2*c*(c+1)*v) \<longleftrightarrow> (M dvd u \<and> M dvd 2*c*(c+1)*v)"
    by (cases "M dvd u"; simp add: dvd_add_right_iff)
  show ?thesis using shift by (simp add: lower_window_def p)
qed

lemma dyadic_odd_factor_cancel:
  fixes x a :: int shows "2^k dvd x*(2*a+1) \<longleftrightarrow> 2^k dvd x"
  by (rule coprime_dvd_mult_left_iff; simp)

lemma consecutive_weighted_multiplier:
  "(2::int)^k dvd w*snd(consecutive_power c n) \<longleftrightarrow> 2^k dvd w*int n"
proof (cases "n=0")
  case True then show ?thesis by simp
next
  case False
  obtain e t where nh: "n=2^e*(2*t+1)" using pell_positive_dyadic_index[of n] False by blast
  obtain z where z: "snd(consecutive_power c n)=(2::int)^e*(2*z+1)" unfolding nh using consecutive_multiplier_twos[of c e t] by blast
  have cast: "int n=(2::int)^e*(2*int t+1)" by (simp add: nh algebra_simps)
  show ?thesis unfolding z cast by (simp only: mult.assoc[symmetric] dyadic_odd_factor_cancel)
qed

lemma consecutive_lower_even_window:
 "lower_window c (2^k) 0 (2*s) \<longleftrightarrow> (2::int)^k dvd 4*c*(c+1)*int s"
proof -
  let ?u="fst(consecutive_power c s)" and ?v="snd(consecutive_power c s)"
  have lo: "fst(consecutive_power c (2*s))=(4*c*(c+1)*?v)*?v"
  proof -
    have "fst(consecutive_power c (2*s))=4*(?u*(?u+1))" by (simp only: mult_2 consecutive_product_double fst_conv; algebra)
    also have "...=4*(c*(c+1)*?v^2)" by (simp only: consecutive_product_norm)
    also have "...=(4*c*(c+1)*?v)*?v" by algebra
    finally show ?thesis .
  qed
  have hi: "2*c*(c+1)*snd(consecutive_power c (2*s))=(4*c*(c+1)*?v)*(2*?u+1)"
    by (simp only: mult_2 consecutive_product_double snd_conv; algebra)
  show ?thesis unfolding consecutive_lower_window_origin lo hi dyadic_odd_factor_cancel
    using consecutive_weighted_multiplier[of k "4*c*(c+1)" c s] by (metis dvd_mult2)
qed

lemma consecutive_lower_window_period:
 "lower_window c (2^k) m h \<longleftrightarrow> (2::int)^k dvd c \<or> (2 dvd int h \<and> 2^k dvd 2*c*(c+1)*int h)"
proof (cases "even h")
  case True then obtain s where h: "h=2*s" by (auto elim: evenE)
  have eq: "2*c*(c+1)*int h=4*c*(c+1)*int s" unfolding h by (simp add: algebra_simps)
  have d: "(2::int)^k dvd 4*c*(c+1)*int s" if "2^k dvd c"
    by (rule dvd_mult2, rule dvd_mult2, rule dvd_mult, fact)
  show ?thesis using d by (simp only: consecutive_lower_window_shift[of c _ m] eq h consecutive_lower_even_window; auto simp: mult.assoc)
next
  case False then obtain s where h: "h=2*s+1" by (auto elim: oddE)
  obtain a b where hu: "fst(consecutive_power c h)=c*(2*a+1)^2" and "fst(consecutive_power c h)+1=(c+1)*(2*b+1)^2"
    unfolding h using consecutive_odd_dyadic_factors[of c s] by blast
  have lo: "((2::int)^k dvd fst(consecutive_power c h)) \<longleftrightarrow> 2^k dvd c"
    unfolding hu by (simp only: power2_eq_square mult.assoc[symmetric] dyadic_odd_factor_cancel)
  have hi: "(2::int)^k dvd 2*c*(c+1)*snd(consecutive_power c h)" if "2^k dvd c"
    by (rule dvd_mult2, rule dvd_mult2, rule dvd_mult, fact)
  show ?thesis using lo hi False by (simp only: consecutive_lower_window_shift[of c _ m] consecutive_lower_window_origin; auto)
qed

lemma consecutive_scaled_divisor:
  fixes N w s :: int assumes pos: "0<N"
  shows "0<N div gcd N w \<and> (N dvd w*s \<longleftrightarrow> (N div gcd N w) dvd s)"
proof -
  let ?g="gcd N w"
  have nz: "?g \<noteq> 0" using pos by simp
  have gp: "0<?g" using nz le_less[of 0 ?g] by auto
  have gl: "?g\<le>N" using dvd_imp_le_int[of N ?g] pos by simp
  have positive: "0<N div ?g" using pos_imp_zdiv_pos_iff[OF gp] gl by simp
  have cp: "coprime (N div ?g) (w div ?g)" using nz by (intro div_gcd_coprime) auto
  have cancel: "?g*u dvd ?g*v \<longleftrightarrow> u dvd v" for u v :: int
    by (simp only: dvd_mult_cancel_left; use nz in blast)
  have "N dvd w*s \<longleftrightarrow> ?g*(N div ?g) dvd ?g*((w div ?g)*s)"
    by (simp add: mult.assoc[symmetric])
  also have "... \<longleftrightarrow> (N div ?g) dvd s" by (simp only: cancel coprime_dvd_mult_right_iff[OF cp])
  finally show ?thesis using positive by simp
qed

definition lower_trace_period :: "int \<Rightarrow> nat \<Rightarrow> int" where
 "lower_trace_period c k = (if 2^k dvd c then 1 else 2*((2^k) div gcd (2^k) (4*c*(c+1))))"

lemma consecutive_lower_window_exact_period:
 "lower_window c (2^k) m h \<longleftrightarrow> lower_trace_period c k dvd int h"
proof (cases "(2::int)^k dvd c")
  case True then show ?thesis by (simp add: consecutive_lower_window_period lower_trace_period_def)
next
  case False
  let ?N="(2::int)^k" and ?w="4*c*(c+1)"
  let ?q="?N div gcd ?N ?w"
  have red: "?N dvd 2*c*(c+1)*(2*s) \<longleftrightarrow> ?q dvd s" for s :: int
    using consecutive_scaled_divisor[of ?N ?w s] by (simp add: algebra_simps)
  have eq: "(2 dvd j \<and> ?N dvd 2*c*(c+1)*j) \<longleftrightarrow> 2*?q dvd j" for j :: int
  proof
    assume "2 dvd j \<and> ?N dvd 2*c*(c+1)*j"
    then obtain s where j: "j=2*s" and d: "?N dvd 2*c*(c+1)*j" by (auto elim: dvdE)
    have "?q dvd s" using d unfolding j red .
    then show "2*?q dvd j" unfolding j by simp
  next
    assume "2*?q dvd j" then obtain t where j: "j=2*(?q*t)" unfolding dvd_def by (auto simp: mult.assoc)
    show "2 dvd j \<and> ?N dvd 2*c*(c+1)*j" unfolding j red by simp
  qed
  show ?thesis using eq[of "int h"] by (simp only: consecutive_lower_window_period lower_trace_period_def False if_False; blast)
qed

lemma consecutive_lower_window_least_return:
 "0<lower_trace_period c k \<and> lower_window c (2^k) m (nat (lower_trace_period c k)) \<and>
 (\<forall>h. 0<h \<longrightarrow> lower_window c (2^k) m h \<longrightarrow> lower_trace_period c k \<le> int h)"
proof -
  have pos: "0<lower_trace_period c k" using consecutive_scaled_divisor[of "(2::int)^k" "4*c*(c+1)" 0]
    by (simp add: lower_trace_period_def)
  have le: "lower_trace_period c k \<le> int h" if "0<h" "lower_trace_period c k dvd int h" for h
    using dvd_imp_le_int[of "int h" "lower_trace_period c k"] that pos by simp
  show ?thesis using pos le by (simp add: consecutive_lower_window_exact_period)
qed

lemma consecutive_lower_window_lift:
 "(lower_window c (2^(Suc k)) m h \<longrightarrow> lower_window c (2^k) m h) \<and>
  (lower_window c (2^k) m h \<longrightarrow> lower_window c (2^(Suc k)) m (2*h))"
proof (intro conjI impI)
  assume hit: "lower_window c (2^(Suc k)) m h"
  have d: "(2::int)^k dvd 2^Suc k" by simp
  show "lower_window c (2^k) m h" using hit d unfolding lower_window_def by (meson dvd_trans)
next
  assume hit: "lower_window c (2^k) m h"
  let ?N="(2::int)^k" and ?b="2*c*(c+1)"
  have d: "?N dvd ?b*int h"
  proof (cases "?N dvd c")
    case True show ?thesis by (rule dvd_mult2, rule dvd_mult2, rule dvd_mult, rule True)
  next
    case False then show ?thesis using hit by (simp add: consecutive_lower_window_period)
  qed
  have factor: "?b*int (2*h)=2*(?b*int h)" by (simp add: algebra_simps)
  have "2^Suc k dvd ?b*int (2*h)" using mult_dvd_mono[OF dvd_refl[of "2::int"] d] by (simp only: factor power_Suc)
  then show "lower_window c (2^Suc k) m (2*h)" unfolding consecutive_lower_window_period
    by (intro disjI2 conjI; assumption | simp)
qed

lemma consecutive_lower_period_lift:
 "lower_trace_period c (Suc k)=lower_trace_period c k \<or> lower_trace_period c (Suc k)=2*lower_trace_period c k"
proof -
  let ?p="lower_trace_period c k" and ?q="lower_trace_period c (Suc k)"
  have p: "0<?p" and wp: "lower_window c (2^k) 0 (nat ?p)" using consecutive_lower_window_least_return[of c k 0] by auto
  have q: "0<?q" and wq: "lower_window c (2^Suc k) 0 (nat ?q)" and least:
    "\<And>h. 0<h \<Longrightarrow> lower_window c (2^Suc k) 0 h \<Longrightarrow> ?q\<le>int h"
    using consecutive_lower_window_least_return[of c "Suc k" 0] by auto
  have "?p dvd ?q" using consecutive_lower_window_lift[of c k 0 "nat ?q"] wq q
    by (simp only: consecutive_lower_window_exact_period; simp)
  then obtain j where eq: "?q=?p*j" unfolding dvd_def by blast
  have w: "lower_window c (2^Suc k) 0 (2*nat ?p)" using consecutive_lower_window_lift[of c k 0 "nat ?p"] wp by blast
  have upper: "?q\<le>2*?p" using least[of "2*nat ?p"] w p by simp
  have "0<j" using q[unfolded eq] p by (simp add: zero_less_mult_iff)
  moreover have "j\<le>2" using upper[unfolded eq] p by (simp add: mult.commute)
  ultimately have "j=1 \<or> j=2" by linarith
  then show ?thesis using eq by auto
qed

lemma consecutive_lower_period_power:
 "\<exists>r::nat. lower_trace_period c k=2^r"
proof (induction k)
  case 0 show ?case by (rule exI[of _ 0]; simp add: lower_trace_period_def)
next
  case (Suc k) then obtain r where r: "lower_trace_period c k=2^r" by blast
  show ?case using consecutive_lower_period_lift[of c k] unfolding r by (metis power_Suc)
qed

lemma consecutive_lower_power_return:
 "lower_trace_period c k dvd (2::int)^(Suc j) \<longleftrightarrow> (2::int)^k dvd 4*c*(c+1)*2^j"
proof -
  have "lower_trace_period c k dvd int (2*2^j) \<longleftrightarrow> (2::int)^k dvd 4*c*(c+1)*int (2^j)"
    using consecutive_lower_window_exact_period[of c k 0 "2*2^j"] consecutive_lower_even_window[of c k "2^j"] by blast
  then show ?thesis by simp
qed

lemma consecutive_lower_period_one:
 "lower_trace_period c k=1 \<longleftrightarrow> (2::int)^k dvd c"
proof -
  have neq: "2*q\<noteq>1" for q :: int by presburger
  show ?thesis by (simp add: lower_trace_period_def neq)
qed

lemma consecutive_lower_period_two:
 "lower_trace_period c k=2 \<longleftrightarrow> \<not> (2::int)^k dvd c \<and> 2^k dvd 4*c*(c+1)"
proof -
  let ?p="lower_trace_period c k"
  have d: "?p dvd 2 \<longleftrightarrow> (2::int)^k dvd 4*c*(c+1)" using consecutive_lower_power_return[of c k 0] by simp
  have pos: "0<?p" using consecutive_lower_window_least_return[of c k 0] by blast
  have le: "?p\<le>2" if "?p dvd 2" using dvd_imp_le_int[of 2 ?p] that pos by simp
  show ?thesis unfolding consecutive_lower_period_one[of c k,symmetric] d[symmetric] using pos le by auto
qed

lemma consecutive_lower_precision_preimage:
  fixes c z :: int assumes factor: "4*c*(c+1)=2^e*(2*z+1)"
  shows "lower_trace_period c k=2^(Suc (Suc j)) \<longleftrightarrow> k=e+j+1"
proof -
  obtain r where r: "lower_trace_period c k=2^r" using consecutive_lower_period_power by blast
  have powers: "((2::int)^a dvd 2^b) \<longleftrightarrow> a\<le>b" for a b :: nat
    using dyadic_odd_divisibility[of a b 0] by simp
  have cut: "r\<le>Suc t \<longleftrightarrow> k\<le>e+t" for t
  proof -
    have expand: "(2::int)^e*(2*z+1)*2^t=2^(e+t)*(2*z+1)" by (simp add: power_add algebra_simps)
    show ?thesis by (simp only: powers[symmetric] r[symmetric] consecutive_lower_power_return factor expand dyadic_odd_divisibility)
  qed
  have ord: "(2::int)^r=2^(Suc (Suc j)) \<longleftrightarrow> r=Suc (Suc j)" proof
    assume eq: "(2::int)^r=2^(Suc (Suc j))"
    have "r\<le>Suc (Suc j)" using powers[of r "Suc (Suc j)"] eq dvd_refl by metis
    moreover have "Suc (Suc j)\<le>r" using powers[of "Suc (Suc j)" r] eq dvd_refl by metis
    ultimately show "r=Suc (Suc j)" by simp
  next
    assume "r=Suc (Suc j)" then show "(2::int)^r=2^(Suc (Suc j))" by simp
  qed
  show ?thesis using cut[of j] cut[of "Suc j"] unfolding r ord by presburger
qed

lemma consecutive_lower_precision_plateaus:
  fixes c x z :: int assumes seed: "c=2^a*(2*x+1)" and weight: "4*c*(c+1)=2^e*(2*z+1)"
  shows "(lower_trace_period c k=1 \<longleftrightarrow> k\<le>a) \<and>
    (lower_trace_period c k=2 \<longleftrightarrow> a<k \<and> k\<le>e)"
proof -
  have cc: "((2::int)^k dvd c) \<longleftrightarrow> k\<le>a" unfolding seed by (rule dyadic_odd_divisibility)
  have dd: "((2::int)^k dvd 4*c*(c+1)) \<longleftrightarrow> k\<le>e" unfolding weight by (rule dyadic_odd_divisibility)
  show ?thesis by (simp only: consecutive_lower_period_one consecutive_lower_period_two cc dd; presburger)
qed

lemma consecutive_lower_precision_degenerate:
 "lower_trace_period 0 k=1 \<and> lower_trace_period (-1) (Suc k)=2"
proof -
  have odd: "\<not> (2::int)^Suc k dvd -1" using dyadic_odd_divisibility[of "Suc k" 0 "-1"] by simp
  show ?thesis by (simp only: consecutive_lower_period_one consecutive_lower_period_two; use odd in simp)
qed

lemma signed_dyadic_factor:
  fixes w :: int assumes nw: "w\<noteq>0"
  shows "\<exists>(e::nat) (z::int). w=2^e*(2*z+1)"
proof -
  let ?n="nat (abs w)"
  have "0<?n" using nw by simp
  then obtain e t where f: "?n=2^e*(2*t+1)" using pell_positive_dyadic_index[of ?n] by blast
  have a: "abs w=(2::int)^e*(2*int t+1)" using arg_cong[OF f, of int] by (simp add: algebra_simps)
  show ?thesis
  proof (cases "0\<le>w")
    case True then show ?thesis using a by (intro exI[of _ e] exI[of _ "int t"]; simp add: algebra_simps)
  next
    case False then have eq: "-w=(2::int)^e*(2*int t+1)" using a by simp
    show ?thesis by (rule exI[of _ e], rule exI[of _ "-int t-1"]; use eq in \<open>simp add: algebra_simps; linarith\<close>)
  qed
qed

lemma consecutive_lower_period_spectrum:
  fixes c p :: int assumes hc: "c\<noteq>0" and hn: "c\<noteq> -1"
  shows "(\<exists>k. lower_trace_period c k=p) \<longleftrightarrow> (\<exists>r::nat. p=2^r)"
proof
  assume "\<exists>k. lower_trace_period c k=p" then show "\<exists>r::nat. p=2^r" using consecutive_lower_period_power by blast
next
  assume "\<exists>r::nat. p=2^r" then obtain r::nat where r: "p=2^r" by blast
  obtain e z where f: "4*c*(c+1)=2^e*(2*z+1)" using signed_dyadic_factor[of "4*c*(c+1)"] hc hn by auto
  have four: "lower_trace_period c k=4 \<longleftrightarrow> k=Suc e" for k
    using consecutive_lower_precision_preimage[OF f, of k 0] by simp
  show "\<exists>k. lower_trace_period c k=p"
  proof (cases r)
    case 0 then show ?thesis unfolding r by (rule_tac x=0 in exI; simp add: lower_trace_period_def)
  next
    case (Suc t) note rt=this
    show ?thesis
    proof (cases t)
      case 0
      have a: "lower_trace_period c (Suc e)=4" using four[of "Suc e"] by simp
      have b: "lower_trace_period c e\<noteq>4" using four[of e] by simp
      have "lower_trace_period c e=2" using consecutive_lower_period_lift[of c e] a b by linarith
      then show ?thesis unfolding r rt 0 by (rule_tac x=e in exI; simp)
    next
      case (Suc j) then show ?thesis unfolding r rt using consecutive_lower_precision_preimage[OF f, of "e+j+1" j] by auto
    qed
  qed
qed

lemma dyadic_neighbor_divides:
  fixes c :: int shows "2^d dvd c*(c+1) \<longleftrightarrow> 2^d dvd c \<or> 2^d dvd c+1"
proof
  assume hit: "2^d dvd c*(c+1)"
  show "2^d dvd c \<or> 2^d dvd c+1"
  proof (cases "even c")
    case True then obtain t where eq: "c=2*t" by (auto elim: evenE)
    have "2^d dvd c*(2*t+1)" using hit eq by simp
    then show ?thesis using dyadic_odd_factor_cancel[of d c t] by blast
  next
    case False then obtain t where eq: "c=2*t+1" by (auto elim: oddE)
    have "2^d dvd (c+1)*(2*t+1)" using hit by (simp only: eq; simp add: mult.commute)
    then show ?thesis using dyadic_odd_factor_cancel[of d "c+1" t] by blast
  qed
next
  assume "2^d dvd c \<or> 2^d dvd c+1" then show "2^d dvd c*(c+1)" by auto
qed

lemma consecutive_lower_parameter_cut:
 "lower_trace_period c (d+j+2) dvd (2::int)^Suc j \<longleftrightarrow> 2^d dvd c \<or> 2^d dvd c+1"
proof -
  have lhs: "(2::int)^(d+j+2)=(4*2^j)*2^d" by (simp add: power_add algebra_simps)
  have rhs: "4*c*(c+1)*2^j=(4*2^j)*(c*(c+1))" by algebra
  show ?thesis by (simp only: consecutive_lower_power_return lhs rhs dvd_mult_cancel_left; simp add: dyadic_neighbor_divides)
qed

lemma consecutive_lower_parameter_two:
 "lower_trace_period c (d+2)=2 \<longleftrightarrow> \<not>(2::int)^(d+2) dvd c \<and> (2^d dvd c \<or> 2^d dvd c+1)"
proof -
  have eq: "(2::int)^(d+2) dvd 4*c*(c+1) \<longleftrightarrow> 2^d dvd c \<or> 2^d dvd c+1"
    using consecutive_lower_parameter_cut[of c d 0] by (simp only: add_0_right consecutive_lower_power_return power_0 mult_1_right)
  show ?thesis by (simp only: consecutive_lower_period_two eq)
qed

lemma consecutive_lower_parameter_exact:
 "lower_trace_period c (d+j+3)=(2::int)^Suc(Suc j) \<longleftrightarrow>
 (2^d dvd c \<or> 2^d dvd c+1) \<and> \<not>(2^Suc d dvd c \<or> 2^Suc d dvd c+1)"
proof -
  let ?k="d+j+3"
  obtain r where r: "lower_trace_period c ?k=2^r" using consecutive_lower_period_power by blast
  have powers: "((2::int)^a dvd 2^b) \<longleftrightarrow> a\<le>b" for a b :: nat
    using dyadic_odd_divisibility[of a b 0] by simp
  have kh: "d+Suc j+2=?k" by arith
  have kl: "Suc d+j+2=?k" by arith
  have hi: "r\<le>Suc(Suc j) \<longleftrightarrow> (2::int)^d dvd c \<or> 2^d dvd c+1"
    using consecutive_lower_parameter_cut[of c d "Suc j"] by (simp only: kh r powers)
  have lo: "r\<le>Suc j \<longleftrightarrow> (2::int)^Suc d dvd c \<or> 2^Suc d dvd c+1"
    using consecutive_lower_parameter_cut[of c "Suc d" j] by (simp only: kl r powers)
  have eq: "((2::int)^r=2^Suc(Suc j)) \<longleftrightarrow> r=Suc(Suc j)"
    using powers[of r "Suc(Suc j)"] powers[of "Suc(Suc j)" r] dvd_refl by (metis order_antisym)
  show ?thesis unfolding r eq hi[symmetric] lo[symmetric] by presburger
qed

lemma consecutive_lower_parameter_cap:
 "lower_trace_period c (j+3) dvd (2::int)^Suc j"
proof -
  have eq: "1+j+2=j+3" by arith
  have "even c \<or> even (c+1)" by simp
  then show ?thesis using consecutive_lower_parameter_cut[of c 1 j] unfolding eq by simp
qed

lemma dyadic_half_class:
  fixes x :: int shows "(2^d dvd x \<and> \<not> 2^Suc d dvd x) \<longleftrightarrow> (\<exists>i. x=2^d*(2*i+1))"
proof
  assume h: "2^d dvd x \<and> \<not> 2^Suc d dvd x"
  then obtain v where v: "x=2^d*v" unfolding dvd_def by blast
  have "\<not> even v"
  proof
    assume "even v" then obtain i where "v=2*i" by (auto elim: evenE)
    then have "x=2^Suc d*i" unfolding v by (simp add: algebra_simps)
    then show False using h unfolding dvd_def by blast
  qed
  then obtain i where "v=2*i+1" by (auto elim: oddE)
  then show "\<exists>i. x=2^d*(2*i+1)" using v by blast
next
  assume "\<exists>i. x=2^d*(2*i+1)" then obtain i where x: "x=2^d*(2*i+1)" by blast
  have hi: "\<not> (2::int)^Suc d dvd x" unfolding x by (simp only: dyadic_odd_divisibility; simp)
  show "2^d dvd x \<and> \<not> 2^Suc d dvd x" using hi x by simp
qed

lemma consecutive_lower_parameter_blocks:
 "lower_trace_period c (t+j+4)=(2::int)^Suc(Suc j) \<longleftrightarrow>
  (\<exists>i. c=2^Suc t*(2*i+1)) \<or> (\<exists>i. c+1=2^Suc t*(2*i+1))"
proof -
  let ?m="(2::int)^Suc t"
  have two: "2 dvd ?m" by simp
  have excl: "\<not> (?m dvd c \<and> ?m dvd c+1)"
  proof
    assume h: "?m dvd c \<and> ?m dvd c+1"
    have "even c \<and> even (c+1)" using h two by (meson dvd_trans)
    then show False by simp
  qed
  have step: "?m dvd 2^Suc(Suc t)" by simp
  have eq: "t+j+4=Suc t+j+3" by arith
  show ?thesis unfolding eq consecutive_lower_parameter_exact dyadic_half_class[symmetric]
    using excl dvd_trans[OF step] by blast
qed

lemma adjacent_block_index:
  fixes H i b q :: int assumes hp: "0<H" and bit: "b=0 \<or> b=1"
  shows "(H*(2*i+1)-b) div (2*H)=i \<and> ((0\<le>H*(2*i+1)-b \<and> H*(2*i+1)-b<2*H*q) \<longleftrightarrow> (0\<le>i \<and> i<q))"
proof -
  have hb: "0\<le>b \<and> b\<le>1" using bit by auto
  have pack: "H*(2*i+1)-b=(2*H)*i+(H-b)" by algebra
  have pos: "0\<le>2*H" using hp by simp
  have cut: "2*H*v\<le>H*(2*i+1)-b \<longleftrightarrow> v\<le>i" for v
  proof (cases "v\<le>i")
    case True
    have "(2*H)*v\<le>(2*H)*i" by (rule mult_left_mono[OF True pos])
    then show ?thesis unfolding pack using True hp hb by linarith
  next
    case False
    then have v: "i+1\<le>v" by linarith
    have "(2*H)*(i+1)\<le>(2*H)*v" by (rule mult_left_mono[OF v pos])
    then have gap: "2*H*i+2*H\<le>2*H*v" by (simp only: distrib_left mult_1_right)
    have "\<not> 2*H*v\<le>2*H*i+(H-b)" using gap hp hb by linarith
    then show ?thesis unfolding pack using False by blast
  qed
  have eq: "H*(2*i+1)-b=(H-b)+i*(2*H)" by algebra
  have div: "(H-b) div (2*H)=0" using hp hb by (intro div_pos_pos_trivial; linarith)
  have index: "(H*(2*i+1)-b) div (2*H)=i" unfolding eq using hp div by simp
  show ?thesis using index cut[of 0] cut[of q] by auto
qed

lemma consecutive_lower_parameter_enumeration:
 "let H=(2::int)^Suc t; p=(2::int)^Suc(Suc j); i=c div (2*H) in
  (0\<le>c \<and> c<2^(t+j+4) \<and> lower_trace_period c (t+j+4)=p) \<longleftrightarrow>
  0\<le>i \<and> i<p \<and> (c=H*(2*i+1) \<or> c+1=H*(2*i+1))"
proof -
  let ?H="(2::int)^Suc t" and ?p="(2::int)^Suc(Suc j)"
  let ?i="c div (2*?H)"
  have hp: "0<?H" by simp
  have size: "(2::int)^(t+j+4)=2*?H*?p" by (simp add: power_add algebra_simps)
  have dec0: "?i=n \<and> ((0\<le>c \<and> c<2*?H*?p) \<longleftrightarrow> (0\<le>n \<and> n<?p))" if eq: "c=?H*(2*n+1)" for n
    using adjacent_block_index[of ?H 0 n ?p] eq hp by (metis diff_zero)
  have dec1: "?i=n \<and> ((0\<le>c \<and> c<2*?H*?p) \<longleftrightarrow> (0\<le>n \<and> n<?p))" if eq: "c+1=?H*(2*n+1)" for n
  proof -
    have "c=?H*(2*n+1)-1" using eq by linarith
    then show ?thesis using adjacent_block_index[of ?H 1 n ?p] hp by metis
  qed
  show ?thesis unfolding Let_def size consecutive_lower_parameter_blocks using dec0 dec1 by metis
qed

end
