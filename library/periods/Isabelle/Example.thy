theory Example imports Main begin

primrec orbit :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "orbit f x 0 = x" | "orbit f x (Suc n) = f (orbit f x n)"
lemma orbit_add: "orbit f x (m+n) = orbit f (orbit f x m) n"
  by (induction n) simp_all
lemma return_shift: "orbit f x p = x \<Longrightarrow> orbit f x (p+n) = orbit f x n"
  by (simp add: orbit_add)
lemma return_multiple: "orbit f x p = x \<Longrightarrow> orbit f x (p*k) = x"
  by (induction k) (simp_all add: orbit_add)
lemma reduce_index:
  assumes h: "orbit f x p = x"
  shows "orbit f x n = orbit f x (n mod p)"
proof -
  have "n = p*(n div p)+n mod p" by simp
  then have "orbit f x n = orbit f x (p*(n div p)+n mod p)" by simp
  also have "... = orbit f x (n mod p)" by (simp only: orbit_add return_multiple[OF h])
  finally show ?thesis .
qed

type_synonym coords = "nat \<times> nat"
definition advance :: "coords \<Rightarrow> coords" where "advance x = (snd x, fst x+snd x)"
definition residue :: "nat \<Rightarrow> coords \<Rightarrow> coords" where "residue d x = (fst x mod d,snd x mod d)"
definition step where "step d x = residue d (advance x)"
lemma residue_orbit: "residue d (orbit advance x n) = orbit (step d) (residue d x) n"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have commute: "residue d (advance y) = step d (residue d y)" for y
    by (simp add: step_def residue_def advance_def mod_add_eq)
  show ?case by (simp only: orbit.simps commute Suc.IH)

qed
primrec fibs :: "nat \<Rightarrow> coords" where
  "fibs 0 = (0,1)" | "fibs (Suc j) = advance (fibs j)"
definition fib where "fib n = fst (fibs n)"
lemma fib_pair: "orbit advance (0,1) n = (fib n,fib (Suc n))"
proof -
  have "orbit advance (0,1) n = fibs n" by (induction n) simp_all
  then show ?thesis by (simp add: fib_def advance_def)
qed
lemma fib_residue: "fst (orbit (step d) (residue d (0,1)) j) = fib j mod d"
  by (subst residue_orbit[symmetric], subst fib_pair, simp add: residue_def)
lemma fib_period:
  assumes h: "orbit (step d) (residue d (0,1)) p = residue d (0,1)"
  shows "fib n mod d = fib (n mod p) mod d"
proof -
  show ?thesis using arg_cong[where f=fst, OF reduce_index[OF h, of n]]
    by (simp only: fib_residue)
qed

lemma fib_mod_two: "fib n mod 2 = fib (n mod 3) mod 2" by (rule fib_period) code_simp
lemma fib_mod_five: "fib n mod 5 = fib (n mod 20) mod 5" by (rule fib_period) code_simp
lemma fib_last_digit: "fib n mod 10 = fib (n mod 60) mod 10" by (rule fib_period) code_simp
lemma fib_even_iff: "(fib n mod 2 = 0) \<longleftrightarrow> (n mod 3 = 0)"
proof -
  have finite: "list_all (\<lambda>r. (fst (orbit (step 2) (residue 2 (0,1)) r) = 0)
    \<longleftrightarrow> (r=0)) [0..<3]" by code_simp
  have table: "\<forall>r\<in>set [0..<3]. (fib r mod 2 = 0) \<longleftrightarrow> (r=0)"
    using finite by (simp only: list_all_iff fib_residue)
  have idx: "n mod 3 \<in> set [0..<3]" by simp
  from bspec[OF table idx] fib_mod_two[of n] show ?thesis by arith
qed
lemma fib_five_iff: "(fib n mod 5 = 0) \<longleftrightarrow> (n mod 5 = 0)"
proof -
  have finite: "list_all (\<lambda>r. (fst (orbit (step 5) (residue 5 (0,1)) r) = 0)
    \<longleftrightarrow> (r mod 5=0)) [0..<20]" by code_simp
  have table: "\<forall>r\<in>set [0..<20]. (fib r mod 5 = 0) \<longleftrightarrow> (r mod 5=0)"
    using finite by (simp only: list_all_iff fib_residue)
  have idx: "n mod 20 mod 5 = n mod 5" by (rule mod_mod_cancel) simp
  have bound: "n mod 20 \<in> set [0..<20]" by simp
  from bspec[OF table bound] fib_mod_five[of n] idx show ?thesis by arith
qed

lemma residue_step_injective:
  assumes "x \<in> {..<d} \<times> {..<d}" "y \<in> {..<d} \<times> {..<d}" "step d x = step d y"
  shows "x = y"
proof -
  obtain a b where x: "x=(a,b)" by (cases x)
  obtain c e where y: "y=(c,e)" by (cases y)
  have bounds: "a<d" "b<d" "c<d" "e<d" using assms(1,2) by (simp_all add: x y)
  have pair_eq: "(b, (a+b) mod d) = (e, (c+e) mod d)"
    using assms(3) bounds by (simp only: x y step_def residue_def advance_def fst_conv snd_conv mod_less)
  have same: "b=e" "(a+b) mod d = (c+e) mod d" using pair_eq by (metis prod.inject)+
  have h: "((a+b) mod d + (d-b)) mod d = ((c+b) mod d + (d-b)) mod d"
    using same by simp
  have strip: "(a+b+(d-b)) mod d = (c+b+(d-b)) mod d"
    using h by (simp only: mod_add_left_eq)
  have left: "a+b+(d-b) = a+d" and right: "c+b+(d-b) = c+d" using bounds by arith+
  have "a=c" using strip by (simp only: left right mod_add_self2 mod_less[OF bounds(1)] mod_less[OF bounds(3)])
  with same show ?thesis by (simp add: x y)
qed

lemma bounded_pair_return:
  fixes d :: nat
  assumes d: "0<d"
  shows "\<exists>p. 0<p \<and> p\<le>d*d \<and> orbit (step d) (residue d x) p = residue d x"
proof -
  let ?f = "orbit (step d) (residue d x)"
  let ?S = "{..<d} \<times> {..<d}"
  have inside: "?f k \<in> ?S" for k
    by (subst residue_orbit[symmetric]) (simp add: residue_def d)
  have limit: "card (?f ` {..d*d}) \<le> d*d"
  proof -
    have "?f ` {..d*d} \<subseteq> ?S" using inside by blast
    then have "card (?f ` {..d*d}) \<le> card ?S" by (rule card_mono[rotated]) simp
    then show ?thesis by simp
  qed
  have "\<not> inj_on ?f {..d*d}" by (rule pigeonhole) (use limit in simp)
  then obtain i j where "i\<le>d*d" "j\<le>d*d" "i\<noteq>j" "?f i = ?f j" by (auto simp: inj_on_def)
  then obtain a b where earlier: "a<b" and small: "b\<le>d*d" and repeated: "?f a = ?f b"
    by (metis less_linear)
  define p where "p = b-a"
  have cancel: "?f k = ?f (k+p) \<Longrightarrow> ?f 0 = ?f p" for k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have "step d (?f k) = step d (?f (k+p))" using Suc.prems by simp
    then show ?case using residue_step_injective[OF inside inside] Suc.IH by blast
  qed
  have "?f a = ?f (a+p)" using repeated earlier by (simp add: p_def)
  from cancel[OF this] earlier small show ?thesis
    by (intro exI[where x=p]) (simp add: p_def)
qed

lemma positive_return:
  assumes "0<d"
  shows "\<exists>p. 0<p \<and> p\<le>d*d \<and> d dvd fib p"
proof -
  obtain p where hp: "0<p" "p\<le>d*d" and ret: "orbit (step d) (residue d (0,1)) p = residue d (0,1)"
    using bounded_pair_return[OF assms, of "(0,1)"] by blast
  have "fib p mod d = fst (residue d (0,1))" by (subst fib_residue[symmetric], subst ret, rule refl)
  then have "fib p mod d = 0" by (simp add: residue_def)
  with hp show ?thesis by (auto intro!: exI[where x=p] simp: dvd_eq_mod_eq_0)
qed
lemma bounded_index_reduction:
  assumes "0<d"
  shows "\<exists>p. 0<p \<and> p\<le>d*d \<and> (\<forall>n. fib n mod d = fib (n mod p) mod d)"
  using bounded_pair_return[OF assms, of "(0,1)"] fib_period by blast

lemma bounded_first_hit:
  assumes "0<d"
  shows "\<exists>r. 0<r \<and> r\<le>d*d \<and> d dvd fib r \<and> (\<forall>k. 0<k \<longrightarrow> d dvd fib k \<longrightarrow> r\<le>k)"
proof -
  obtain p where hp: "0<p" "p\<le>d*d" "d dvd fib p" using positive_return[OF assms] by blast
  let ?hit = "\<lambda>k. 0<k \<and> d dvd fib k"
  have witness: "?hit p" using hp by simp
  have good: "?hit (Least ?hit)" by (rule LeastI[where P="?hit" and k=p, OF witness])
  have bound: "Least ?hit \<le> d*d" using Least_le[where P="?hit" and k=p, OF witness] hp(2) by arith
  from good bound show ?thesis by (intro exI[where x="Least ?hit"]) (auto intro: Least_le)
qed

lemma return_iff_multiple:
  assumes pos: "0<p" and hit: "orbit f x p = x"
    and least: "\<And>k. 0<k \<Longrightarrow> orbit f x k = x \<Longrightarrow> p\<le>k"
  shows "orbit f x n = x \<longleftrightarrow> p dvd n"
proof
  assume "orbit f x n = x"
  then have "orbit f x (n mod p) = x" using reduce_index[OF hit, of n] by simp
  then have "n mod p = 0" using least[of "n mod p"] pos by (metis mod_less_divisor not_le zero_less_iff_neq_zero)
  then show "p dvd n" by (simp add: dvd_eq_mod_eq_0)
next
  assume "p dvd n"
  then obtain k where "n=p*k" by auto
  with hit show "orbit f x n = x" by (simp add: return_multiple)
qed

lemma bounded_exact_period:
  assumes d: "0<d"
  shows "\<exists>p. 0<p \<and> p\<le>d*d \<and> (\<forall>n. orbit (step d) (residue d x) n = residue d x \<longleftrightarrow> p dvd n)"
proof -
  let ?f = "orbit (step d) (residue d x)"
  let ?P = "\<lambda>k. 0<k \<and> ?f k = residue d x"
  obtain q where witness: "?P q" and size: "q\<le>d*d" using bounded_pair_return[OF d, of x] by blast
  let ?p = "Least ?P"
  have good: "?P ?p" by (rule LeastI[where P="?P", OF witness])
  have bound: "?p\<le>d*d" using Least_le[where P="?P", OF witness] size by arith
  have iff: "?f n = residue d x \<longleftrightarrow> ?p dvd n" for n
    by (rule return_iff_multiple) (use good in auto, rule Least_le, simp)
  from good bound iff show ?thesis by blast
qed

definition returns where "returns d x n \<longleftrightarrow> orbit (step d) (residue d x) n = residue d x"
definition exact_period where "exact_period d x p \<longleftrightarrow> 0<p \<and> (\<forall>n. returns d x n \<longleftrightarrow> p dvd n)"

lemma returns_coords: "returns d x n \<longleftrightarrow>
    fst (orbit advance x n) mod d = fst x mod d \<and>
    snd (orbit advance x n) mod d = snd x mod d"
  unfolding returns_def by (subst residue_orbit[symmetric], simp add: residue_def)

lemma return_project:
  assumes "a dvd b" "returns b x n"
  shows "returns a x n"
proof -
  have proj: "u mod b = v mod b \<Longrightarrow> u mod a = v mod a" for u v :: nat
    using assms(1) by (simp only: mod_eq_iff_dvd_symdiff_nat; meson dvd_trans)
  from assms(2) show ?thesis
    by (simp only: returns_coords; blast intro: proj)
qed
lemma return_lcm: "returns (lcm a b) x n \<longleftrightarrow> returns a x n \<and> returns b x n"
proof -
  have combine: "(u mod lcm a b = v mod lcm a b) \<longleftrightarrow> (u mod a = v mod a \<and> u mod b = v mod b)"
    for u v :: nat by (simp only: mod_eq_iff_dvd_symdiff_nat lcm_least_iff)
  show ?thesis by (simp only: returns_coords combine; blast)
qed
lemma exact_period_unique: "exact_period d x p \<Longrightarrow> exact_period d x q \<Longrightarrow> p=q"
  unfolding exact_period_def by (meson dvd_refl dvd_antisym)
lemma exact_period_mono: "a dvd b \<Longrightarrow> exact_period a x p \<Longrightarrow> exact_period b x q \<Longrightarrow> p dvd q"
  unfolding exact_period_def by (meson return_project dvd_refl)
lemma exact_period_lcm:
  assumes "exact_period a x p" "exact_period b x q"
  shows "exact_period (lcm a b) x (lcm p q)"
proof -
  have hp: "0<p" "\<And>n. returns a x n \<longleftrightarrow> p dvd n" and hq: "0<q" "\<And>n. returns b x n \<longleftrightarrow> q dvd n"
    using assms unfolding exact_period_def by blast+
  show ?thesis by (simp only: exact_period_def return_lcm hp(2) hq(2) lcm_least_iff lcm_pos_nat[OF hp(1) hq(1)]; simp)
qed

lemma exact_period_certificate: "exact_period d x p \<longleftrightarrow>
    0<p \<and> returns d x p \<and> list_all (\<lambda>k. \<not>returns d x k) [1..<p]"
proof
  assume h: "exact_period d x p"
  have hits: "returns d x n \<longleftrightarrow> p dvd n" for n using h unfolding exact_period_def by blast
  have early: "\<not> returns d x k" if "k \<in> set [1..<p]" for k
  proof
    assume hit: "returns d x k"
    have lower: "0<k" and upper: "k<p" using that by simp_all
    have "p dvd k" by (rule hits[THEN iffD1, OF hit])
    from dvd_imp_le[OF this lower] upper show False by arith
  qed
  show "0<p \<and> returns d x p \<and> list_all (\<lambda>k. \<not> returns d x k) [1..<p]"
    using h early unfolding list_all_iff exact_period_def by (meson dvd_refl)
next
  assume h: "0<p \<and> returns d x p \<and> list_all (\<lambda>k. \<not> returns d x k) [1..<p]"
  have least: "p\<le>k" if pk: "0<k" and hit: "returns d x k" for k
  proof -
    have "k\<notin>set [1..<p]" using h hit unfolding list_all_iff by blast
    with pk show ?thesis by simp
  qed
  have "returns d x n \<longleftrightarrow> p dvd n" for n
    unfolding returns_def by (rule return_iff_multiple) (use h least in \<open>auto simp only: returns_def\<close>)
  with h show "exact_period d x p" unfolding exact_period_def by blast
qed

lemma pisano_two: "exact_period 2 (0,1) 3" by (subst exact_period_certificate) code_simp
lemma pisano_three: "exact_period 3 (0,1) 8" by (subst exact_period_certificate) code_simp
lemma pisano_four: "exact_period 4 (0,1) 6" by (subst exact_period_certificate) code_simp
lemma pisano_five: "exact_period 5 (0,1) 20" by (subst exact_period_certificate) code_simp
lemma pisano_six: "exact_period 6 (0,1) 24"
proof -
  have "lcm (2::nat) 3 = 6" "lcm (3::nat) 8 = 24" by code_simp+
  with exact_period_lcm[OF pisano_two pisano_three] show ?thesis by simp
qed
lemma pisano_ten: "exact_period 10 (0,1) 60"
proof -
  have "lcm (2::nat) 5 = 10" "lcm (3::nat) 20 = 60" by code_simp+
  with exact_period_lcm[OF pisano_two pisano_five] show ?thesis by simp
qed
lemma pisano_twelve: "exact_period 12 (0,1) 24"
proof -
  have "lcm (4::nat) 6 = 12" "lcm (6::nat) 24 = 24" by code_simp+
  with exact_period_lcm[OF pisano_four pisano_six] show ?thesis by simp
qed

lemma orbit_commutes:
  assumes commute: "\<And>z. f (g z) = g (f z)"
  shows "orbit f (g x) n = g (orbit f x n)"
  by (induction n) (simp_all add: commute)

lemma return_advance_iff: "returns d (advance x) n \<longleftrightarrow> returns d x n"
proof -
  have move: "orbit advance (advance x) n = advance (orbit advance x n)"
    by (rule orbit_commutes) simp
  have commute: "residue d (advance y) = step d (residue d y)" for y
    by (simp add: step_def residue_def advance_def mod_add_eq)
  have cancel: "step d (residue d u) = step d (residue d v) \<longleftrightarrow> residue d u = residue d v" for u v
  proof (cases "d=0")
    case True then show ?thesis by (cases u; cases v; auto simp: step_def residue_def advance_def)
  next
    case False
    then have bounded: "residue d z \<in> {..<d} \<times> {..<d}" for z by (simp add: residue_def)
    show ?thesis by (rule iffI, rule residue_step_injective[OF bounded bounded], assumption, simp)
  qed
  show ?thesis by (simp only: returns_def residue_orbit[symmetric], simp only: move commute cancel)
qed

lemma exact_period_advance: "exact_period d (advance x) p \<longleftrightarrow> exact_period d x p"
  by (simp only: exact_period_def return_advance_iff)

definition seed_action :: "coords \<Rightarrow> coords \<Rightarrow> coords" where
  "seed_action x y = (fst x*fst y + snd x*snd y, snd x*fst y + (fst x+snd x)*snd y)"
lemma seed_superposition: "orbit advance (seed_action x y) n = seed_action x (orbit advance y n)"
  by (rule orbit_commutes) (simp add: advance_def seed_action_def algebra_simps)

lemma return_seed_action:
  assumes "returns d y n"
  shows "returns d (seed_action x y) n"
proof -
  have first: "fst (orbit advance y n) mod d = fst y mod d"
    and second: "snd (orbit advance y n) mod d = snd y mod d"
    using assms unfolding returns_coords by blast+
  show ?thesis
    by (simp only: returns_coords seed_superposition, simp only: seed_action_def fst_conv snd_conv;
        intro conjI; rule mod_add_cong; (rule mod_mult_cong[OF refl first] | rule mod_mult_cong[OF refl second]))
qed

lemma fib_return_universal: "returns d (0,1) n \<longleftrightarrow> (\<forall>x. returns d x n)"
proof
  assume hit: "returns d (0,1) n"
  have "seed_action x (0,1) = advance x" for x by (simp add: advance_def seed_action_def)
  then show "\<forall>x. returns d x n" using return_seed_action[OF hit] return_advance_iff by metis
qed simp

lemma seed_period_divides_pisano: "exact_period d (0,1) p \<Longrightarrow> exact_period d x q \<Longrightarrow> q dvd p"
  unfolding exact_period_def by (meson fib_return_universal dvd_refl)

lemma universal_return_times: "exact_period d (0,1) p \<Longrightarrow> (\<forall>x. returns d x n) \<longleftrightarrow> p dvd n"
  unfolding exact_period_def by (simp only: fib_return_universal[symmetric]; blast)

lemma lucas_decimal_period: "exact_period 10 (2,1) 12"
  by (subst exact_period_certificate) code_simp

lemma block_coefficients:
  assumes hd: "1<d" and hit: "returns d (0,1) p"
  shows "\<exists>a b. orbit advance (1,0) p=(1+d*a,d*b)"
proof -
  obtain x y where xy: "orbit advance (1,0) p=(x,y)" by (cases "orbit advance (1,0) p")
  have "returns d (1,0) p" using fib_return_universal hit by blast
  then have rem: "x mod d=1" "y mod d=0" using hd xy by (simp_all add: returns_coords)
  have "x=1+d*(x div d)" "y=d*(y div d)"
    using div_mult_mod_eq[of x d] div_mult_mod_eq[of y d] rem by (simp_all add: algebra_simps)
  with xy show ?thesis by metis
qed

lemma block_expansion:
  assumes block: "orbit advance (1,0) p=(1+d*a,d*b)"
  shows "\<exists>r s. orbit advance (1,0) (p*k)=(1+k*d*a+d*d*r,k*d*b+d*d*s)"
proof (induction k)
  case 0 show ?case by (rule exI[of _ 0], rule exI[of _ 0], simp)
next
  case (Suc k)
  obtain r s where eq: "orbit advance (1,0) (p*k)=(1+k*d*a+d*d*r,k*d*b+d*d*s)" using Suc.IH by blast
  let ?x="(1+k*d*a+d*d*r,k*d*b+d*d*s)"
  have id: "seed_action ?x (1,0)=?x" by (simp add: seed_action_def)
  have product: "orbit advance ?x p=seed_action ?x (1+d*a,d*b)"
    using seed_superposition[of ?x "(1,0)" p] by (simp only: id block)
  have idx: "p*Suc k=p*k+p" by simp
  show ?case
    by (rule exI[of _ "r+a*(k*a+d*r)+b*(k*b+d*s)"],
        rule exI[of _ "s+b*(k*a+d*r)+(a+b)*(k*b+d*s)"],
        simp only: idx orbit_add eq product, simp add: seed_action_def algebra_simps)
qed
lemma return_lift:
  assumes hd: "1<d" and factor: "t dvd d" and hit: "returns d (0,1) p"
  shows "returns (d*t) (0,1) (p*t)"
proof -
  obtain a b where block: "orbit advance (1,0) p=(1+d*a,d*b)" using block_coefficients[OF hd hit] by blast
  obtain r s where eq: "orbit advance (1,0) (p*t)=(1+t*d*a+d*d*r,t*d*b+d*d*s)"
    using block_expansion[OF block, of t] by blast
  obtain c where hc: "d=t*c" using factor by (elim dvdE)
  have x: "1+t*d*a+d*d*r=1+(a+c*r)*(d*t)" and y: "t*d*b+d*d*s=(b+c*s)*(d*t)"
    by (simp_all add: hc algebra_simps)
  have "returns (d*t) (1,0) (p*t)" by (simp only: returns_coords eq fst_conv snd_conv x y mod_mult_self1; simp)
  then show ?thesis using return_advance_iff[of "d*t" "(1,0)" "p*t"] by (simp add: advance_def)
qed
lemma return_lift_power:
  assumes hd: "1<d" and ht: "0<t" and factor: "t dvd d" and hit: "returns d (0,1) p"
  shows "returns (d*t^j) (0,1) (p*t^j)"
proof (induction j)
  case 0 then show ?case using hit by simp
next
  case (Suc j)
  have lower: "1\<le>t^j" using ht by simp
  have scaled: "d*1\<le>d*t^j" by (rule mult_le_mono2[OF lower])
  have pos: "1<d*t^j" by (rule less_le_trans[OF hd scaled[simplified mult_1_right]])
  have div: "t dvd d*t^j" using factor by simp
  from return_lift[OF pos div Suc.IH] show ?case by (simp add: power_Suc ac_simps)
qed
lemma period_lift_bounds:
  assumes hd: "1<d" and factor: "t dvd d" and small: "exact_period d (0,1) p"
    and large: "exact_period (d*t) (0,1) q"
  shows "p dvd q \<and> q dvd p*t"
proof -
  have lower: "p dvd q" by (rule exact_period_mono[OF _ small large]) simp
  have hit: "returns d (0,1) p" using small unfolding exact_period_def by simp
  have "q dvd p*t" using return_lift[OF hd factor hit] large unfolding exact_period_def by blast
  with lower show ?thesis by blast
qed
definition prime_factor where "prime_factor (t::nat) \<longleftrightarrow> 1<t \<and> (\<forall>k. k dvd t \<longrightarrow> k=1 \<or> k=t)"
lemma prime_period_lift:
  assumes hd: "1<d" and prime: "prime_factor t" and factor: "t dvd d"
    and small: "exact_period d (0,1) p" and large: "exact_period (d*t) (0,1) q"
  shows "q=p \<or> q=p*t"
proof -
  obtain k where k: "q=p*k" using period_lift_bounds[OF hd factor small large] by (meson dvdE)
  have pos: "0<p" using small unfolding exact_period_def by simp
  have "p*k dvd p*t" using period_lift_bounds[OF hd factor small large] k by simp
  then have "k dvd t" using pos by simp
  then have "k=1 \<or> k=t" using prime unfolding prime_factor_def by blast
  with k show ?thesis by auto
qed
lemma prime_lift_test:
  assumes hd: "1<d" and prime: "prime_factor t" and factor: "t dvd d"
    and small: "exact_period d (0,1) p" and miss: "\<not>returns (d*t) (0,1) p"
  shows "exact_period (d*t) (0,1) (p*t)"
proof -
  have tpos: "1<t" using prime unfolding prime_factor_def by blast
  have pos: "0<d*t" using hd tpos by simp
  obtain q where qpos: "0<q" and hits: "\<forall>n. returns (d*t) (0,1) n \<longleftrightarrow> q dvd n"
    using bounded_exact_period[OF pos, of "(0,1)"] unfolding returns_def by (elim exE conjE)
  have large: "exact_period (d*t) (0,1) q" unfolding exact_period_def using qpos hits by blast
  have at_q: "returns (d*t) (0,1) q" using hits[rule_format, of q] by simp
  have eq: "q=p*t" using prime_period_lift[OF hd prime factor small large] at_q miss by metis
  show ?thesis using large by (simp only: eq)
qed
lemma prime_factor_two: "prime_factor 2"
proof (unfold prime_factor_def, intro conjI allI impI)
  show "1<(2::nat)" by simp
  fix k :: nat assume h: "k dvd 2"
  have "k\<le>2" using dvd_imp_le[OF h] by simp
  then consider "k=0" | "k=1" | "k=2" by linarith
  then show "k=1 \<or> k=2" using h by cases auto
qed
lemma prime_factor_five: "prime_factor 5"
proof (unfold prime_factor_def, intro conjI allI impI)
  show "1<(5::nat)" by simp
  fix k :: nat assume h: "k dvd 5"
  have "k\<le>5" using dvd_imp_le[OF h] by simp
  then consider "k=0" | "k=1" | "k=2" | "k=3" | "k=4" | "k=5" by linarith
  then show "k=1 \<or> k=5" using h by cases auto
qed
lemma pisano_eight: "exact_period 8 (0,1) 12"
proof -
  have miss: "\<not>returns (4*2) (0,1) 6" unfolding returns_def by code_simp
  from prime_lift_test[OF _ prime_factor_two _ pisano_four miss] show ?thesis by simp
qed
lemma pisano_twenty_five: "exact_period 25 (0,1) 100"
proof -
  have miss: "\<not>returns (5*5) (0,1) 20" unfolding returns_def by code_simp
  from prime_lift_test[OF _ prime_factor_five _ pisano_five miss] show ?thesis by simp
qed
lemma pisano_hundred: "exact_period 100 (0,1) 300"
proof -
  have moduli: "lcm (4::nat) 25=100" and periods: "lcm (6::nat) 100=300" by (simp_all add: lcm_nat_def gcd_non_0_nat)
  show ?thesis using exact_period_lcm[OF pisano_four pisano_twenty_five] by (simp only: moduli periods)
qed

lemma pisano_one_twenty_five: "exact_period 125 (0,1) 500"
proof -
  have miss: "\<not>returns (25*5) (0,1) 100" unfolding returns_def by code_simp
  from prime_lift_test[OF _ prime_factor_five _ pisano_twenty_five miss] show ?thesis by simp
qed
lemma pisano_thousand: "exact_period 1000 (0,1) 1500"
proof -
  have moduli: "lcm (8::nat) 125=1000" and periods: "lcm (12::nat) 500=1500" by (simp_all add: lcm_nat_def gcd_non_0_nat)
  show ?thesis using exact_period_lcm[OF pisano_eight pisano_one_twenty_five] by (simp only: moduli periods)
qed
lemma decimal_power_return: "returns (1000*10^j) (0,1) (1500*10^j)"
proof -
  have hit: "returns 1000 (0,1) 1500" using pisano_thousand unfolding exact_period_def by simp
  show ?thesis by (rule return_lift_power[OF _ _ _ hit]) simp_all
qed
lemma decimal_index_reduction: "fib n mod (1000*10^j)=fib (n mod (1500*10^j)) mod (1000*10^j)"
  using fib_period[OF decimal_power_return[unfolded returns_def]] .

lemma period_retained_iff:
  assumes factor: "a dvd b" and old: "exact_period a x p"
  shows "exact_period b x p \<longleftrightarrow> returns b x p"
proof
  assume "exact_period b x p" then show "returns b x p" unfolding exact_period_def by simp
next
  assume hit: "returns b x p"
  have criterion: "returns b x n \<longleftrightarrow> p dvd n" for n
  proof
    assume "returns b x n"
    with return_project[OF factor] old show "p dvd n" unfolding exact_period_def by blast
  next
    assume "p dvd n" then obtain k where "n=p*k" by (elim dvdE)
    with return_multiple[OF hit[unfolded returns_def], of k] show "returns b x n" unfolding returns_def by simp
  qed
  from old criterion show "exact_period b x p" unfolding exact_period_def by blast
qed
lemma prime_lift_decision:
  assumes "1<d" "prime_factor t" "t dvd d" "exact_period d (0,1) p"
  shows "exact_period (d*t) (0,1) (if returns (d*t) (0,1) p then p else p*t)"
proof (cases "returns (d*t) (0,1) p")
  case True
  have "d dvd d*t" by simp
  from period_retained_iff[OF this assms(4)] True show ?thesis by simp
next
  case False from prime_lift_test[OF assms False] False show ?thesis by simp
qed

definition scale_pair :: "nat \<Rightarrow> coords \<Rightarrow> coords" where "scale_pair s x=(s*fst x,s*snd x)"
lemma scale_orbit: "orbit advance (scale_pair s x) n=scale_pair s (orbit advance x n)"
  by (rule orbit_commutes) (simp add: advance_def scale_pair_def algebra_simps)
lemma fib_step: "fib (Suc (Suc n))=fib n+fib (Suc n)" by (simp add: fib_def advance_def)
lemma cassini_even_odd:
  "fib (Suc (2*k))^2=fib (2*k)*fib (Suc (Suc (2*k)))+1 \<and>
   fib (Suc (2*k))*fib (Suc (Suc (Suc (2*k))))=fib (Suc (Suc (2*k)))^2+1"
proof (induction k)
  case 0 show ?case by (simp add: fib_def advance_def)
next
  case (Suc k)
  let ?n="2*k"
  have neg: "fib (Suc ?n)*fib (Suc (Suc (Suc ?n)))=fib (Suc (Suc ?n))^2+1" using Suc.IH by blast
  have pos: "fib (Suc (Suc (Suc ?n)))^2=fib (Suc (Suc ?n))*fib (Suc (Suc (Suc (Suc ?n))))+1"
    using neg by (simp only: fib_step power2_eq_square algebra_simps; linarith)
  have neg2: "fib (Suc (Suc (Suc ?n)))*fib (Suc (Suc (Suc (Suc (Suc ?n)))))=fib (Suc (Suc (Suc (Suc ?n))))^2+1"
    using pos by (simp only: fib_step power2_eq_square algebra_simps; linarith)
  show ?case using pos neg2 by simp
qed
lemma cassini_unit:
  "fib (Suc n)^2=fib n*fib (Suc (Suc n))+1 \<or> fib n*fib (Suc (Suc n))=fib (Suc n)^2+1"
proof (induction n)
  case 0 then show ?case by (simp add: fib_def advance_def)
next
  case (Suc n)
  then show ?case by (simp only: fib_step power2_eq_square algebra_simps; linarith)
qed
lemma zero_fourth_power:
  assumes hit: "d dvd fib r" shows "fib (Suc r)^4 mod d=1 mod d"
proof -
  let ?x="fib r*fib (Suc (Suc r))" and ?y="fib (Suc r)"
  have eq: "?y^4+?x*?x=1+2*?y^2*?x"
  proof (cases "?y^2=?x+1")
    case True
    have sq: "?y^4=(?y^2)^2" by (simp add: power_mult)
    show ?thesis by (simp only: sq True; simp add: power2_eq_square algebra_simps)
  next
    case False
    with cassini_unit[of r] have "?x=?y^2+1" by blast
    moreover have sq: "?y^4=(?y^2)^2" by (simp add: power_mult)
    ultimately show ?thesis by (simp add: sq algebra_simps power2_eq_square)
  qed
  obtain w where hit': "fib r=d*w" using hit by (elim dvdE)
  have x: "?x=(w*fib (Suc (Suc r)))*d" by (simp only: hit'; simp add: ac_simps)
  have l: "?x*?x=(?x*(w*fib (Suc (Suc r))))*d" using x by (metis mult.assoc)
  have h: "2*?y^2*?x=(2*?y^2*(w*fib (Suc (Suc r))))*d" using x by (metis mult.assoc)
  from arg_cong[where f="\<lambda>z. z mod d", OF eq] show ?thesis by (simp only: l h mod_mult_self1)
qed
lemma zero_shift:
  assumes hit: "d dvd fib r"
  shows "residue d (orbit advance (0,1) (r+n))=residue d (scale_pair (fib (Suc r)) (orbit advance (0,1) n))"
proof -
  have start: "residue d (orbit advance (0,1) r)=residue d (scale_pair (fib (Suc r)) (0,1))"
    using hit by (simp only: fib_pair residue_def scale_pair_def fst_conv snd_conv; simp add: dvd_eq_mod_eq_0)
  show ?thesis by (simp only: orbit_add scale_orbit[symmetric] residue_orbit[of d _ n] start)
qed
lemma zero_multiple_state:
  assumes hit: "d dvd fib r"
  shows "residue d (orbit advance (0,1) (r*k))=residue d (0,fib (Suc r)^k)"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  let ?y="orbit advance (0,1) (r*k)" and ?s="fib (Suc r)"
  have l: "fst ?y mod d=0 mod d" and h: "snd ?y mod d=?s^k mod d"
    using Suc.IH by (simp_all add: residue_def)
  have first: "(?s*fst ?y) mod d=(?s*0) mod d" by (rule mod_mult_cong[OF refl l])
  have second: "(?s*snd ?y) mod d=(?s*?s^k) mod d" by (rule mod_mult_cong[OF refl h])
  have idx: "r*Suc k=r+(r*k)" by simp
  show ?case by (subst idx, subst zero_shift[OF hit], simp only: residue_def scale_pair_def
    fst_conv snd_conv first second power_Suc; simp)
qed
lemma zero_block_return:
  assumes hit: "d dvd fib r" shows "returns d (0,1) (r*k) \<longleftrightarrow> fib (Suc r)^k mod d=1 mod d"
  unfolding returns_def by (simp only: residue_orbit[symmetric] zero_multiple_state[OF hit]; simp add: residue_def)
lemma four_blocks_return: "d dvd fib r \<Longrightarrow> returns d (0,1) (r*4)"
  using zero_block_return zero_fourth_power by blast

definition first_hit where "first_hit d r \<longleftrightarrow> 0<r \<and> d dvd fib r \<and> (\<forall>k. 0<k \<longrightarrow> d dvd fib k \<longrightarrow> r\<le>k)"
lemma rank_divides_return:
  assumes first: "first_hit d r" and ret: "returns d (0,1) p" shows "r dvd p"
proof (rule ccontr)
  assume "\<not>r dvd p"
  then have nz: "p mod r\<noteq>0" by (simp add: dvd_eq_mod_eq_0)
  have pos: "0<r" and hit: "d dvd fib r" and least: "\<And>k. 0<k \<Longrightarrow> d dvd fib k \<Longrightarrow> r\<le>k"
    using first unfolding first_hit_def by blast+
  let ?k="r-p mod r"
  have rem: "p mod r<r" using pos by simp
  have decomp: "r*(p div r)+p mod r=p" by (simp add: mult.commute)
  have eq: "p+?k=r*(p div r+1)" using decomp rem by (simp only: distrib_left mult_1_right; arith)
  have shift: "residue d (orbit advance (0,1) (p+?k))=residue d (orbit advance (0,1) ?k)"
    using return_shift[OF ret[unfolded returns_def], of ?k] by (simp only: residue_orbit)
  have zero: "residue d (orbit advance (0,1) (p+?k))=residue d (0,fib (Suc r)^(p div r+1))"
    by (subst eq, rule zero_multiple_state[OF hit])
  have pair: "residue d (orbit advance (0,1) ?k)=residue d (0,fib (Suc r)^(p div r+1))"
    using shift zero by metis
  have "d dvd fib ?k" using arg_cong[where f=fst, OF pair]
    by (simp only: fib_pair residue_def fst_conv snd_conv; simp add: dvd_eq_mod_eq_0)
  from least[OF _ this] rem nz show False by linarith
qed
lemma rank_period_options:
  assumes first: "first_hit d r" and period: "exact_period d (0,1) p"
  shows "p=r \<or> p=r*2 \<or> p=r*4"
proof -
  have pos: "0<r" and hit: "d dvd fib r" using first unfolding first_hit_def by blast+
  have ret: "returns d (0,1) p" using period unfolding exact_period_def by simp
  obtain q where eq: "p=r*q" using rank_divides_return[OF first ret] by (elim dvdE)
  have "p dvd r*4" using period four_blocks_return[OF hit] unfolding exact_period_def by blast
  then have dv: "q dvd 4" using eq pos by simp
  have "q\<le>4" using dvd_imp_le[OF dv] by simp
  then consider "q=0" | "q=1" | "q=2" | "q=3" | "q=4" by linarith
  then show ?thesis using eq dv by cases auto
qed
lemma rank_period_decision:
  assumes first: "first_hit d r" and period: "exact_period d (0,1) p"
  shows "p=(if returns d (0,1) r then r else if returns d (0,1) (r*2) then r*2 else r*4)"
proof -
  have pos: "0<r" using first unfolding first_hit_def by blast
  have ret: "returns d (0,1) p" using period unfolding exact_period_def by simp
  have le: "p\<le>n" if "0<n" "returns d (0,1) n" for n
    using that period unfolding exact_period_def by (meson dvd_imp_le)
  from rank_period_options[OF first period] show ?thesis
    using pos ret le[of r] le[of "r*2"] by (auto split: if_splits)
qed

lemma period_from_rank:
  assumes hd: "0<d" and first: "first_hit d r"
  shows "exact_period d (0,1) (if returns d (0,1) r then r else if returns d (0,1) (r*2) then r*2 else r*4)"
proof -
  obtain p where pp: "0<p" and hits: "\<forall>n. returns d (0,1) n \<longleftrightarrow> p dvd n"
    using bounded_exact_period[OF hd, of "(0,1)"] unfolding returns_def by (elim exE conjE)
  have per: "exact_period d (0,1) p" unfolding exact_period_def using pp hits by blast
  show ?thesis by (subst rank_period_decision[OF first per, symmetric], rule per)
qed
lemma return_from_rank:
  assumes first: "first_hit d r"
  shows "returns d (0,1) n \<longleftrightarrow> r dvd n \<and> fib (Suc r)^(n div r) mod d=1 mod d"
proof -
  have pos: "0<r" and hit: "d dvd fib r" using first unfolding first_hit_def by blast+
  show ?thesis
  proof (cases "r dvd n")
    case True
    then obtain k where eq: "n=r*k" by (elim dvdE)
    have div: "n div r=k" using pos eq by simp
    have criterion: "returns d (0,1) n \<longleftrightarrow> fib (Suc r)^k mod d=1 mod d"
      by (subst eq, rule zero_block_return[OF hit])
    show ?thesis by (simp only: criterion True div; blast)
  next
    case False then show ?thesis using rank_divides_return[OF first, of n] by blast
  qed
qed
lemma even_hit_double_return:
  assumes hit: "d dvd fib (2*k)" shows "returns d (0,1) ((2*k)*2)"
proof -
  have div: "d dvd fib (2*k)*fib (Suc (Suc (2*k)))" using hit by simp
  then obtain w where eq: "fib (2*k)*fib (Suc (Suc (2*k)))=d*w" by (elim dvdE)
  have mod: "fib (Suc (2*k))^2 mod d=1 mod d" by (simp only: cassini_even_odd[of k, THEN conjunct1] eq mod_mult_self4)
  show ?thesis using zero_block_return[OF hit, of 2] mod by blast
qed
lemma odd_hit_double_obstruction:
  assumes hit: "d dvd fib (Suc (2*k))" and ret: "returns d (0,1) (Suc (2*k)*2)"
  shows "d dvd 2"
proof -
  have one: "fib (Suc (Suc (2*k)))^2 mod d=1 mod d" using zero_block_return[OF hit, of 2] ret by blast
  have div: "d dvd fib (Suc (2*k))*fib (Suc (Suc (Suc (2*k))))" using hit by simp
  have zero: "(fib (Suc (Suc (2*k)))^2+1) mod d=0"
    using div by (simp only: cassini_even_odd[of k, THEN conjunct2] dvd_eq_mod_eq_0)
  have "(fib (Suc (Suc (2*k)))^2+1) mod d=(1+1) mod d" by (rule mod_add_cong[OF one refl])
  with zero have "(1+1) mod d=0" by metis
  then show ?thesis unfolding dvd_eq_mod_eq_0 by (simp only: one_add_one)
qed
lemma odd_rank_period:
  assumes hd: "2<d" and first: "first_hit d (Suc (2*k))" and period: "exact_period d (0,1) p"
  shows "p=Suc (2*k)*4"
proof -
  have hit: "d dvd fib (Suc (2*k))" using first unfolding first_hit_def by blast
  have miss: "\<not>returns d (0,1) (Suc (2*k)*2)"
    using odd_hit_double_obstruction[OF hit] dvd_imp_le[of d 2] hd by auto
  have nd: "\<not>p dvd Suc (2*k)*2" using period miss unfolding exact_period_def by blast
  have one: "Suc (2*k) dvd Suc (2*k)*2" by (rule dvd_triv_left)
  from rank_period_options[OF first period] nd one dvd_refl show ?thesis by metis
qed

lemma period_from_multiplier:
  assumes hd: "0<d" and first: "first_hit d r"
  shows "exact_period d (0,1) (if fib (Suc r) mod d=1 mod d then r
    else if fib (Suc r)^2 mod d=1 mod d then r*2 else r*4)"
proof -
  have hit: "d dvd fib r" using first unfolding first_hit_def by blast
  have one: "returns d (0,1) r \<longleftrightarrow> fib (Suc r) mod d=1 mod d"
    using zero_block_return[OF hit, of 1] by (simp only: mult_1_right power_one_right)
  from period_from_rank[OF hd first] show ?thesis by (simp only: one zero_block_return[OF hit, of 2])
qed
lemma bounded_rank_period:
  assumes hd: "0<d"
  shows "\<exists>r p. first_hit d r \<and> exact_period d (0,1) p \<and> r\<le>d*d \<and> p\<le>d*d \<and> (p=r \<or> p=r*2 \<or> p=r*4)"
proof -
  obtain r where hr: "0<r" "r\<le>d*d" "d dvd fib r" "\<And>k. 0<k \<Longrightarrow> d dvd fib k \<Longrightarrow> r\<le>k"
    using bounded_first_hit[OF hd] by blast
  obtain p where hp: "0<p" "p\<le>d*d" "\<forall>n. returns d (0,1) n \<longleftrightarrow> p dvd n"
    using bounded_exact_period[OF hd, of "(0,1)"] unfolding returns_def by (elim exE conjE)
  have first: "first_hit d r" unfolding first_hit_def using hr by blast
  have period: "exact_period d (0,1) p" unfolding exact_period_def using hp by blast
  show ?thesis using rank_period_options[OF first period] first period hr(2) hp(2) by blast
qed


lemma seed_scaled_divides:
  fixes d s z :: nat
  assumes "0<d"
  shows "d dvd s*z \<longleftrightarrow> (d div gcd d s) dvd z"
proof -
  let ?g="gcd d s"
  have nz: "?g\<noteq>0" using assms by simp
  have cp: "coprime (d div ?g) (s div ?g)" using assms by (intro div_gcd_coprime) simp
  have cancel: "?g*u dvd ?g*v \<longleftrightarrow> u dvd v" for u v :: nat
    using nz by (auto intro: dvd_mult_cancel[of ?g] mult_dvd_mono)
  have "d dvd s*z \<longleftrightarrow> ?g*(d div ?g) dvd ?g*((s div ?g)*z)"
    by (simp add: mult.assoc[symmetric])
  also have "\<dots> \<longleftrightarrow> (d div ?g) dvd z" by (simp only: cancel coprime_dvd_mult_right_iff[OF cp])
  finally show ?thesis .
qed

lemma seed_scaled_mod:
  fixes d s a b :: nat
  assumes hd: "0<d"
  shows "(s*a) mod d=(s*b) mod d \<longleftrightarrow> a mod (d div gcd d s)=b mod (d div gcd d s)"
proof -
  have ord: "(s*u) mod d=(s*v) mod d \<longleftrightarrow> u mod (d div gcd d s)=v mod (d div gcd d s)"
    if "v\<le>u" for u v :: nat
    using that by (simp only: mod_eq_dvd_iff_nat[OF mult_le_mono2[OF that]]
      mod_eq_dvd_iff_nat[OF that] diff_mult_distrib2[symmetric] seed_scaled_divides[OF hd])
  show ?thesis using ord[of a b] ord[of b a] by (cases "b\<le>a") auto
qed

lemma return_scaled_seed:
  "0<d \<Longrightarrow> returns d (scale_pair s x) n \<longleftrightarrow> returns (d div gcd d s) x n"
  by (simp only: returns_coords scale_orbit; simp only: scale_pair_def fst_conv snd_conv seed_scaled_mod)

lemma exact_period_scaled_seed:
  "0<d \<Longrightarrow> exact_period d (scale_pair s x) p \<longleftrightarrow> exact_period (d div gcd d s) x p"
  by (simp add: exact_period_def return_scaled_seed)

lemma exact_period_scaled_fibonacci:
  "0<d \<Longrightarrow> exact_period d (0,s) p \<longleftrightarrow> exact_period (d div gcd d s) (0,1) p"
  using exact_period_scaled_seed[of d s "(0,1)" p] by (simp add: scale_pair_def)

lemma exact_period_primitive_seed:
  "0<d \<Longrightarrow> exact_period d (a,b) p \<longleftrightarrow>
     exact_period (d div gcd d (gcd a b)) (a div gcd a b,b div gcd a b) p"
  using exact_period_scaled_seed[of d "gcd a b" "(a div gcd a b,b div gcd a b)" p]
  by (simp add: scale_pair_def)

lemma scaled_fibonacci_period_spectrum:
  assumes hd: "0<d"
  shows "(\<exists>s. exact_period d (0,s) p) \<longleftrightarrow> (\<exists>m. m dvd d \<and> exact_period m (0,1) p)"
proof
  assume "\<exists>s. exact_period d (0,s) p"
  then obtain s where h: "exact_period (d div gcd d s) (0,1) p"
    using exact_period_scaled_fibonacci[OF hd] by blast
  have "d div gcd d s dvd d" unfolding dvd_def by (intro exI[of _ "gcd d s"]) simp
  with h show "\<exists>m. m dvd d \<and> exact_period m (0,1) p" by blast
next
  assume "\<exists>m. m dvd d \<and> exact_period m (0,1) p"
  then obtain m s where eq: "d=m*s" and h: "exact_period m (0,1) p" unfolding dvd_def by blast
  have "s>0" using hd eq by auto
  then have "d div gcd d s=m" by (simp add: eq)
  with h have "exact_period d (0,s) p" using exact_period_scaled_fibonacci[OF hd, of s p] by simp
  then show "\<exists>s. exact_period d (0,s) p" by blast
qed


lemma lucas_return_reduced:
  assumes hd: "0<d" and hit: "returns d (2,1) n"
  shows "returns (d div gcd d 5) (0,1) n"
proof -
  have id: "seed_action (2,1) (2,1) = advance (scale_pair 5 (0,1))"
    by (simp add: seed_action_def advance_def scale_pair_def)
  have "returns d (advance (scale_pair 5 (0,1))) n" using return_seed_action[OF hit, of "(2,1)"] id by simp
  then show ?thesis using return_advance_iff return_scaled_seed[OF hd] by blast
qed

lemma lucas_return_coprime_five:
  assumes hd: "0<d" and cop: "coprime d 5"
  shows "returns d (2,1) n \<longleftrightarrow> returns d (0,1) n"
proof
  assume "returns d (2,1) n"
  from lucas_return_reduced[OF hd this] cop show "returns d (0,1) n" by (simp add: coprime_iff_gcd_eq_1)
next
  assume "returns d (0,1) n"
  then show "returns d (2,1) n" using fib_return_universal by blast
qed

lemma lucas_period_coprime_five:
  "0<d \<Longrightarrow> coprime d 5 \<Longrightarrow> exact_period d (2,1) p \<longleftrightarrow> exact_period d (0,1) p"
  by (simp only: exact_period_def lucas_return_coprime_five)

lemma lucas_period_bounds:
  assumes hd: "0<d" and small: "exact_period (d div gcd d 5) (0,1) p"
    and luc: "exact_period d (2,1) q" and large: "exact_period d (0,1) t"
  shows "p dvd q \<and> q dvd t"
proof -
  have "returns d (2,1) q" using luc unfolding exact_period_def by simp
  then have "p dvd q" using lucas_return_reduced[OF hd] small unfolding exact_period_def by blast
  then show ?thesis using seed_period_divides_pisano[OF large luc] by blast
qed

lemma lucas_period_five: "exact_period 5 (2,1) 4"
  by (subst exact_period_certificate) code_simp

definition seed_sum :: "coords \<Rightarrow> coords \<Rightarrow> coords" where
  "seed_sum x y = (fst x+fst y,snd x+snd y)"

lemma seed_sum_orbit: "orbit advance (seed_sum x y) n = seed_sum (orbit advance x n) (orbit advance y n)"
  by (induction n) (simp_all add: seed_sum_def advance_def algebra_simps)

lemma seed_cancel_mod:
  fixes u v c e d :: nat
  assumes h: "c mod d=e mod d"
  shows "(u+c) mod d=(v+e) mod d \<longleftrightarrow> u mod d=v mod d"
proof -
  have "(v+e) mod d=(v+c) mod d" by (metis mod_add_right_eq h)
  moreover have "(u+c) mod d=(v+c) mod d \<longleftrightarrow> u mod d=v mod d"
    by (simp only: mod_eq_iff_dvd_symdiff_nat of_nat_add; simp add: algebra_simps)
  ultimately show ?thesis by simp
qed

lemma return_seed_sum_cancel:
  assumes hy: "returns d y n"
  shows "returns d (seed_sum x y) n \<longleftrightarrow> returns d x n"
proof -
  from hy have a: "fst (orbit advance y n) mod d=fst y mod d"
    and b: "snd (orbit advance y n) mod d=snd y mod d" unfolding returns_coords by blast+
  show ?thesis by (simp only: returns_coords seed_sum_orbit,
    simp only: seed_sum_def fst_conv snd_conv seed_cancel_mod[OF a] seed_cancel_mod[OF b])
qed

definition seed_det :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seed_det a b=(a*(a+b)-b*b)+(b*b-a*(a+b))"

lemma seed_determinant_advance: "seed_det b (a+b)=seed_det a b"
proof -
  have "b*(b+(a+b))+a*(a+b)=(a+b)*(a+b)+b*b" by (simp add: algebra_simps)
  then show ?thesis unfolding seed_det_def by arith
qed

lemma seed_determinant_orbit:
  "seed_det (fst (orbit advance x n)) (snd (orbit advance x n))=seed_det (fst x) (snd x)"
  by (induction n) (simp_all add: advance_def seed_determinant_advance)

lemma seed_gap:
  assumes "u\<le>v" "returns d (u,z) n" "returns d (v,z) n"
  shows "returns d (v-u,0) n"
  using return_seed_sum_cancel[OF assms(2), of "(v-u,0)"] assms by (simp add: seed_sum_def)

lemma seed_return_reduced:
  assumes hd: "0<d" and hit: "returns d (a,b) n"
  shows "returns (d div gcd d (seed_det a b)) (0,1) n"
proof -
  have l: "returns d (a*(a+b),(a+b)*b) n" using return_seed_action[OF hit, of "(a+b,0)"]
    by (simp add: seed_action_def ac_simps)
  have r: "returns d (b*b,(a+b)*b) n" using return_seed_action[OF hit, of "(0,b)"]
    by (simp add: seed_action_def algebra_simps)
  have gap: "returns d (seed_det a b,0) n"
  proof (cases "a*(a+b)\<le>b*b")
    case True then show ?thesis using seed_gap[OF True l r] by (simp add: seed_det_def)
  next
    case False then have le: "b*b\<le>a*(a+b)" by simp
    then show ?thesis using seed_gap[OF le r l] by (simp add: seed_det_def)
  qed
  have "returns d (advance (seed_det a b,0)) n" using gap return_advance_iff by blast
  then have "returns d (scale_pair (seed_det a b) (0,1)) n" by (simp add: scale_pair_def advance_def)
  then show ?thesis using return_scaled_seed[OF hd] by blast
qed

lemma seed_return_coprime_determinant:
  assumes hd: "0<d" and cop: "coprime d (seed_det a b)"
  shows "returns d (a,b) n \<longleftrightarrow> returns d (0,1) n"
proof
  assume "returns d (a,b) n"
  from seed_return_reduced[OF hd this] cop show "returns d (0,1) n" by (simp add: coprime_iff_gcd_eq_1)
next
  assume "returns d (0,1) n" then show "returns d (a,b) n" using fib_return_universal by blast
qed

lemma seed_period_coprime_determinant:
  "0<d \<Longrightarrow> coprime d (seed_det a b) \<Longrightarrow>
     exact_period d (a,b) p \<longleftrightarrow> exact_period d (0,1) p"
  by (simp only: exact_period_def seed_return_coprime_determinant)

lemma seed_period_determinant_bounds:
  assumes hd: "0<d" and small: "exact_period (d div gcd d (seed_det a b)) (0,1) p"
    and seed: "exact_period d (a,b) q" and large: "exact_period d (0,1) t"
  shows "p dvd q \<and> q dvd t"
proof -
  have "returns d (a,b) q" using seed unfolding exact_period_def by simp
  then have "p dvd q" using seed_return_reduced[OF hd] small unfolding exact_period_def by blast
  then show ?thesis using seed_period_divides_pisano[OF large seed] by blast
qed

lemma seed_root_determinant:
  "d dvd seed_det 1 s \<longleftrightarrow> (s*s) mod d=(1+s) mod d"
proof (cases "s*s\<le>1+s")
  case True then show ?thesis using mod_eq_dvd_iff_nat[OF True, of d]
    by (auto simp add: seed_det_def)
next
  case False then have le: "1+s\<le>s*s" by simp
  then show ?thesis using mod_eq_dvd_iff_nat[OF le, of d] by (auto simp add: seed_det_def)
qed

lemma geometric_seed_orbit:
  assumes root: "(s*s) mod d=(1+s) mod d"
  shows "orbit (step d) (residue d (1,s)) n=residue d (s^n,s^(Suc n))"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have "(s^n*(1+s)) mod d=(s^n*(s*s)) mod d" by (metis root mod_mult_right_eq)
  then have sum: "(s^n+s^(Suc n)) mod d=s^(Suc (Suc n)) mod d" by (simp add: algebra_simps)
  show ?case by (simp only: orbit.simps Suc.IH; simp add: step_def residue_def advance_def mod_add_eq sum del: power_Suc)
qed

lemma geometric_seed_return:
  assumes root: "(s*s) mod d=(1+s) mod d"
  shows "returns d (1,s) n \<longleftrightarrow> s^n mod d=1 mod d"
proof -
  have pow_next: "s^n mod d=1 mod d \<Longrightarrow> s^(Suc n) mod d=s mod d"
    by (metis mod_mult_right_eq power_Suc mult_1_right)
  show ?thesis using pow_next by (simp only: returns_def geometric_seed_orbit[OF root]; auto simp add: residue_def)
qed

lemma geometric_seed_period:
  assumes root: "(s*s) mod d=(1+s) mod d"
  shows "exact_period d (1,s) p \<longleftrightarrow> 0<p \<and> s^p mod d=1 mod d \<and>
    (\<forall>k. 0<k \<longrightarrow> s^k mod d=1 mod d \<longrightarrow> p\<le>k)"
proof
  assume h: "exact_period d (1,s) p"
  then show "0<p \<and> s^p mod d=1 mod d \<and> (\<forall>k. 0<k \<longrightarrow> s^k mod d=1 mod d \<longrightarrow> p\<le>k)"
    unfolding exact_period_def using geometric_seed_return[OF root] by (meson dvd_refl dvd_imp_le)
next
  assume h: "0<p \<and> s^p mod d=1 mod d \<and> (\<forall>k. 0<k \<longrightarrow> s^k mod d=1 mod d \<longrightarrow> p\<le>k)"
  then have pos: "0<p" and hit: "returns d (1,s) p"
    and least: "\<And>k. 0<k \<Longrightarrow> returns d (1,s) k \<Longrightarrow> p\<le>k" using geometric_seed_return[OF root] by blast+
  from return_iff_multiple[OF pos hit[unfolded returns_def] least[unfolded returns_def]] pos
  show "exact_period d (1,s) p" unfolding exact_period_def returns_def by blast
qed

lemma prime_seed_return_test:
  assumes pr: "prime_factor d"
  shows "returns d (1,s) n \<longleftrightarrow> (if (s*s) mod d=(1+s) mod d then s^n mod d=1 mod d else returns d (0,1) n)"
proof (cases "(s*s) mod d=(1+s) mod d")
  case True then show ?thesis using geometric_seed_return by simp
next
  case False
  then have miss: "\<not>d dvd seed_det 1 s" by (meson seed_root_determinant)
  have "gcd d (seed_det 1 s)=1 \<or> gcd d (seed_det 1 s)=d"
    using pr gcd_dvd1[of d "seed_det 1 s"] unfolding prime_factor_def by blast
  with miss have "gcd d (seed_det 1 s)=1" using gcd_dvd2[of d "seed_det 1 s"] by metis
  then have cop: "coprime d (seed_det 1 s)" by (simp only: coprime_iff_gcd_eq_1)
  have pos: "0<d" using pr unfolding prime_factor_def by auto
  show ?thesis using False seed_return_coprime_determinant[OF pos cop, of n] by simp
qed

lemma mod_eleven_seed_periods:
  "exact_period 11 (1,4) 5 \<and> exact_period 11 (1,8) 10 \<and> exact_period 11 (0,1) 10"
  by (simp only: exact_period_certificate; code_simp)

lemma seed_return_same_residues:
  "residue d x=residue d y \<Longrightarrow> returns d x n \<longleftrightarrow> returns d y n"
  by (simp only: returns_def)

lemma seed_slope_unique:
  fixes d a b :: nat
  assumes hd: "1<d" and unit: "coprime d a"
  shows "\<exists>!s. s<d \<and> (a*s) mod d=b mod d"
proof -
  have g: "gcd d a=1" using unit by (simp only: coprime_iff_gcd_eq_1)
  have ap: "a\<noteq>0"
  proof
    assume zero: "a=0"
    have "d=1" using g by (simp only: zero gcd_0_nat)
    with hd show False by simp
  qed
  from bezout_nat[OF ap, of d] obtain k j where id: "a*k=d*j+1"
    using g by (metis gcd.commute)
  let ?s="(k*b) mod d"
  have lt: "?s<d" using hd by simp
  have prod: "a*(k*b)=(j*b)*d+b" using arg_cong[OF id, of "\<lambda>t. t*b"] by (simp add: algebra_simps)
  have slope: "(a*?s) mod d=b mod d" by (simp only: mod_mult_right_eq prod; simp)
  show ?thesis
  proof (rule ex1I[of _ ?s])
    show "?s<d \<and> (a*?s) mod d=b mod d" using lt slope by blast
  next
    fix t assume h: "t<d \<and> (a*t) mod d=b mod d"
    have pos: "0<d" using hd by simp
    have "t mod (d div gcd d a)=?s mod (d div gcd d a)" using seed_scaled_mod[OF pos, of a t ?s] h slope by metis
    then show "t=?s" using h g by simp
  qed
qed

lemma seed_slope_return:
  assumes hd: "0<d" and unit: "coprime d a" and slope: "(a*s) mod d=b mod d"
  shows "returns d (a,b) n \<longleftrightarrow> returns d (1,s) n"
proof -
  have eq: "residue d (a,b)=residue d (scale_pair a (1,s))" using slope by (simp add: residue_def scale_pair_def)
  from seed_return_same_residues[OF eq, of n] return_scaled_seed[OF hd, of a "(1,s)" n] unit
  show ?thesis by (simp only: coprime_iff_gcd_eq_1; simp)
qed

lemma seed_return_zero_first:
  assumes hd: "0<d" and zero: "d dvd a"
  shows "returns d (a,b) n \<longleftrightarrow> returns (d div gcd d b) (0,1) n"
proof -
  have eq: "residue d (a,b)=residue d (scale_pair b (0,1))" using zero by (simp add: residue_def scale_pair_def)
  show ?thesis using seed_return_same_residues[OF eq, of n] return_scaled_seed[OF hd, of b "(0,1)" n] by blast
qed

lemma prime_pair_return_test:
  assumes pr: "prime_factor d"
  shows "returns d (a,b) n \<longleftrightarrow> (if d dvd a then returns (d div gcd d b) (0,1) n else
    (\<exists>s. s<d \<and> (a*s) mod d=b mod d \<and>
    (if (s*s) mod d=(1+s) mod d then s^n mod d=1 mod d else returns d (0,1) n)))"
proof -
  have size: "1<d" using pr unfolding prime_factor_def by blast
  have pos: "0<d" using size by simp
  show ?thesis
  proof (cases "d dvd a")
    case True then show ?thesis using seed_return_zero_first[OF pos True, of b n] by simp
  next
    case False
    have "gcd d a=1 \<or> gcd d a=d" using pr gcd_dvd1[of d a] unfolding prime_factor_def by blast
    then have "gcd d a=1" using False gcd_dvd2[of d a] by metis
    then have unit: "coprime d a" by (simp only: coprime_iff_gcd_eq_1)
    obtain s where witness: "s<d" "(a*s) mod d=b mod d" using seed_slope_unique[OF size unit, of b] by blast
    have test: "returns d (a,b) n \<longleftrightarrow> (if (t*t) mod d=(1+t) mod d then t^n mod d=1 mod d else returns d (0,1) n)"
      if "(a*t) mod d=b mod d" for t
      using seed_slope_return[OF pos unit that, of n] prime_seed_return_test[OF pr, of t n] by blast
    show ?thesis using False test witness by (simp only: if_False; blast)
  qed
qed

definition scalar_order :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "scalar_order d s q \<longleftrightarrow> 0<q \<and> s^q mod d=1 mod d \<and>
     (\<forall>k. 0<k \<longrightarrow> s^k mod d=1 mod d \<longrightarrow> q\<le>k)"

lemma seed_period_one_iff: "exact_period d (a,b) 1 \<longleftrightarrow> d dvd a \<and> d dvd b"
proof -
  have cancel: "(a+b) mod d=b mod d \<longleftrightarrow> a mod d=0"
    using seed_cancel_mod[of b d b a 0] by simp
  have step: "orbit advance (a,b) 1=(b,a+b)" by (simp add: advance_def)
  have coords: "returns d (a,b) 1 \<longleftrightarrow> b mod d=a mod d \<and> a mod d=0"
    by (simp only: returns_coords step fst_conv snd_conv cancel)
  have fixed: "returns d (a,b) 1 \<longleftrightarrow> d dvd a \<and> d dvd b"
    using coords by (auto simp only: dvd_eq_mod_eq_0)
  have all: "returns d (a,b) n" if "returns d (a,b) 1" for n
    using return_multiple[OF that[unfolded returns_def], of n] by (simp add: returns_def)
  show ?thesis unfolding exact_period_def using fixed all by auto
qed

lemma spec_prime_unit:
  assumes pr: "prime_factor d" and miss: "\<not>d dvd a"
  shows "coprime d a"
proof -
  have "gcd d a=1 \<or> gcd d a=d" using pr gcd_dvd1[of d a] unfolding prime_factor_def by blast
  then have "gcd d a=1" using miss gcd_dvd2[of d a] by metis
  then show ?thesis by (simp only: coprime_iff_gcd_eq_1)
qed

lemma prime_seed_period_alternatives:
  assumes pr: "prime_factor d" and nz: "\<not>(d dvd a \<and> d dvd b)" and h: "exact_period d (a,b) q"
  shows "exact_period d (0,1) q \<or> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
proof -
  have size: "1<d" using pr unfolding prime_factor_def by blast
  have pos: "0<d" using size by simp
  show ?thesis
  proof (cases "d dvd a")
    case True
    with nz have miss: "\<not>d dvd b" by blast
    have g: "gcd d b=1" using spec_prime_unit[OF pr miss] by (simp only: coprime_iff_gcd_eq_1)
    have "returns d (a,b) n \<longleftrightarrow> returns d (0,1) n" for n
      using seed_return_zero_first[OF pos True, of b n] by (simp only: g div_by_1)
    with h show ?thesis unfolding exact_period_def by blast
  next
    case False
    from spec_prime_unit[OF pr False] have unit: "coprime d a" .
    obtain s where lt: "s<d" and eq: "(a*s) mod d=b mod d" using seed_slope_unique[OF size unit, of b] by blast
    have norm: "exact_period d (1,s) q" using h seed_slope_return[OF pos unit eq] unfolding exact_period_def by blast
    show ?thesis
    proof (cases "(s*s) mod d=(1+s) mod d")
      case True
      then have "scalar_order d s q" using norm geometric_seed_period[OF True, of q] unfolding scalar_order_def by blast
      with lt True show ?thesis by blast
    next
      case False
      have "returns d (1,s) n \<longleftrightarrow> returns d (0,1) n" for n
        using prime_seed_return_test[OF pr, of s n] False by simp
      with norm show ?thesis unfolding exact_period_def by blast
    qed
  qed
qed

lemma prime_nonzero_period_spectrum:
  assumes pr: "prime_factor d"
  shows "(\<exists>a b. \<not>(d dvd a \<and> d dvd b) \<and> exact_period d (a,b) q) \<longleftrightarrow>
    exact_period d (0,1) q \<or> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
proof
  assume "\<exists>a b. \<not>(d dvd a \<and> d dvd b) \<and> exact_period d (a,b) q"
  then show "exact_period d (0,1) q \<or> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
    using prime_seed_period_alternatives[OF pr] by blast
next
  have "\<not>d dvd 1" using pr dvd_imp_le[of 1 d] unfolding prime_factor_def by auto
  moreover assume "exact_period d (0,1) q \<or> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
  ultimately show "\<exists>a b. \<not>(d dvd a \<and> d dvd b) \<and> exact_period d (a,b) q"
    using geometric_seed_period unfolding scalar_order_def by metis
qed

lemma prime_period_spectrum:
  assumes pr: "prime_factor d"
  shows "(\<exists>a b. exact_period d (a,b) q) \<longleftrightarrow>
    q=1 \<or> exact_period d (0,1) q \<or> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
proof -
  have zero: "exact_period d (0,0) 1" by (simp only: seed_period_one_iff; simp)
  show ?thesis using zero prime_nonzero_period_spectrum[OF pr, of q] seed_period_one_iff exact_period_unique by metis
qed

lemma rootless_prime_period:
  assumes pr: "prime_factor d" and nz: "\<not>(d dvd a \<and> d dvd b)"
    and none: "\<And>s. s<d \<Longrightarrow> (s*s) mod d\<noteq>(1+s) mod d" and fib: "exact_period d (0,1) q"
  shows "exact_period d (a,b) q"
proof -
  have pos: "0<d" using pr unfolding prime_factor_def by auto
  obtain t where h: "exact_period d (a,b) t" using bounded_exact_period[OF pos, of "(a,b)"]
    unfolding exact_period_def returns_def by blast
  have "exact_period d (0,1) t" using prime_seed_period_alternatives[OF pr nz h] none by blast
  with fib h show ?thesis using exact_period_unique by metis
qed

lemma mod_eleven_period_spectrum:
  "(\<exists>a b. exact_period 11 (a,b) q) \<longleftrightarrow> q=1 \<or> q=5 \<or> q=10"
proof -
  have checks: "(\<forall>k\<in>set [0..<12::nat]. k dvd 11 \<longrightarrow> k=1 \<or> k=11) \<and>
    (\<forall>s\<in>set [0..<11::nat]. (s*s) mod 11=(1+s) mod 11 \<longrightarrow> s=4 \<or> s=8)" by code_simp
  have pr: "prime_factor 11" unfolding prime_factor_def
  proof (intro conjI allI impI)
    show "1<(11::nat)" by simp
    fix k :: nat assume div: "k dvd 11"
    have "k\<le>11" using div dvd_imp_le by auto
    with checks div show "k=1 \<or> k=11" by auto
  qed
  have roots: "s=4 \<or> s=8" if "s<11" "(s*s) mod 11=(1+s) mod 11" for s :: nat using checks that by auto
  have zero: "exact_period 11 (0,0) 1" by (simp only: seed_period_one_iff; simp)
  show ?thesis
  proof
    assume "\<exists>a b. exact_period 11 (a,b) q"
    then have "q=1 \<or> exact_period 11 (0,1) q \<or> (\<exists>s<11. (s*s) mod 11=(1+s) mod 11 \<and> scalar_order 11 s q)"
      using prime_period_spectrum[OF pr] by blast
    then show "q=1 \<or> q=5 \<or> q=10" using roots geometric_seed_period mod_eleven_seed_periods exact_period_unique
      unfolding scalar_order_def by metis
  next
    assume "q=1 \<or> q=5 \<or> q=10"
    then show "\<exists>a b. exact_period 11 (a,b) q" using zero mod_eleven_seed_periods by metis
  qed
qed

definition pair_det :: "coords \<Rightarrow> coords \<Rightarrow> nat" where
  "pair_det x y=(fst x*snd y - snd x*fst y)+(snd x*fst y - fst x*snd y)"

lemma pair_determinant_advance: "pair_det (advance x) (advance y)=pair_det x y"
proof -
  have "snd x*(fst y+snd y)+fst x*snd y=(fst x+snd x)*snd y+snd x*fst y" by (simp add: algebra_simps)
  then show ?thesis unfolding pair_det_def advance_def by (simp only: fst_conv snd_conv; arith)
qed

lemma pair_determinant_orbit: "pair_det (orbit advance x n) (orbit advance y n)=pair_det x y"
  by (induction n) (simp_all add: pair_determinant_advance)

lemma basis_scale:
  assumes "returns d x n"
  shows "returns d (scale_pair s x) n"
  using return_seed_action[OF assms, of "(s,0)"] by (simp add: seed_action_def scale_pair_def)

lemma basis_vertical_gap:
  assumes "u\<le>v" "returns d (z,u) n" "returns d (z,v) n"
  shows "returns d (0,v-u) n"
  using return_seed_sum_cancel[OF assms(2), of "(0,v-u)"] assms by (simp add: seed_sum_def)

lemma pair_return_reduced:
  assumes hd: "0<d" and hx: "returns d x n" and hy: "returns d y n"
  shows "returns (d div gcd d (pair_det x y)) (0,1) n"
proof -
  obtain a b where x: "x=(a,b)" by (cases x) simp
  obtain c e where y: "y=(c,e)" by (cases y) simp
  have l: "returns d (a*c,b*c) n" using basis_scale[OF hx, of c] by (simp add: x scale_pair_def mult.commute)
  have r: "returns d (a*c,a*e) n" using basis_scale[OF hy, of a] by (simp add: y scale_pair_def)
  have gap: "returns d (0,pair_det x y) n"
  proof (cases "b*c\<le>a*e")
    case True with basis_vertical_gap[OF True l r] show ?thesis by (simp add: x y pair_det_def)
  next
    case False then have le: "a*e\<le>b*c" by simp
    with basis_vertical_gap[OF le r l] show ?thesis by (simp add: x y pair_det_def)
  qed
  then have "returns d (scale_pair (pair_det x y) (0,1)) n" by (simp add: scale_pair_def)
  then show ?thesis using return_scaled_seed[OF hd] by blast
qed

lemma basis_return_test:
  assumes hd: "0<d" and unit: "coprime d (pair_det x y)"
  shows "returns d (0,1) n \<longleftrightarrow> returns d x n \<and> returns d y n"
proof
  assume "returns d (0,1) n" then show "returns d x n \<and> returns d y n" using fib_return_universal by blast
next
  assume "returns d x n \<and> returns d y n"
  then have "returns (d div gcd d (pair_det x y)) (0,1) n" using pair_return_reduced[OF hd] by blast
  with unit show "returns d (0,1) n" by (simp add: coprime_iff_gcd_eq_1)
qed

lemma basis_period_lcm:
  assumes hd: "0<d" and unit: "coprime d (pair_det x y)" and px: "exact_period d x p" and qy: "exact_period d y q"
  shows "exact_period d (0,1) (lcm p q)"
proof -
  have hp: "0<p" "\<And>n. returns d x n \<longleftrightarrow> p dvd n" and hq: "0<q" "\<And>n. returns d y n \<longleftrightarrow> q dvd n"
    using px qy unfolding exact_period_def by blast+
  show ?thesis by (simp only: exact_period_def basis_return_test[OF hd unit] hp(2) hq(2) lcm_least_iff lcm_pos_nat[OF hp(1) hq(1)]; simp)
qed

lemma split_root_return:
  assumes hd: "0<d" and le: "s\<le>t" and unit: "coprime d (t-s)"
    and rs: "(s*s) mod d=(1+s) mod d" and rt: "(t*t) mod d=(1+t) mod d"
  shows "returns d (0,1) n \<longleftrightarrow> s^n mod d=1 mod d \<and> t^n mod d=1 mod d"
proof -
  have det: "coprime d (pair_det (1,s) (1,t))" using le unit by (simp add: pair_det_def)
  show ?thesis by (simp only: basis_return_test[OF hd det] geometric_seed_return[OF rs] geometric_seed_return[OF rt])
qed

lemma split_root_period_lcm:
  assumes hd: "0<d" and le: "s\<le>t" and unit: "coprime d (t-s)"
    and rs: "(s*s) mod d=(1+s) mod d" and rt: "(t*t) mod d=(1+t) mod d"
    and os: "scalar_order d s p" and ot: "scalar_order d t q"
  shows "exact_period d (0,1) (lcm p q)"
proof -
  have det: "coprime d (pair_det (1,s) (1,t))" using le unit by (simp add: pair_det_def)
  have ps: "exact_period d (1,s) p" and qt: "exact_period d (1,t) q"
    using geometric_seed_period[OF rs, of p] os geometric_seed_period[OF rt, of q] ot unfolding scalar_order_def by blast+
  show ?thesis using basis_period_lcm[OF hd det ps qt] .
qed

lemma prime_split_period_lcm:
  assumes pr: "prime_factor d" and lt: "s<t" and upper: "t<d"
    and rs: "(s*s) mod d=(1+s) mod d" and rt: "(t*t) mod d=(1+t) mod d"
    and os: "scalar_order d s p" and ot: "scalar_order d t q"
  shows "exact_period d (0,1) (lcm p q)"
proof -
  have pd: "0<d" using pr unfolding prime_factor_def by auto
  have miss: "\<not>d dvd t-s" using lt upper dvd_imp_le[of d "t-s"] by arith
  show ?thesis using split_root_period_lcm[OF pd less_imp_le[OF lt] spec_prime_unit[OF pr miss] rs rt os ot] .
qed

lemma nonunit_root_gap_example:
  "(43*43) mod 95=(1+43::nat) mod 95 \<and> (53*53) mod 95=(1+53::nat) mod 95 \<and>
   gcd 95 (53-43::nat)=5 \<and> returns 95 (1,43) 36 \<and> returns 95 (1,53) 36 \<and> \<not>returns 95 (0,1) 36"
  by code_simp

lemma split_root_sum:
  fixes s t d :: nat
  assumes le: "s\<le>t" and unit: "coprime d (t-s)" and rs: "(s*s) mod d=(1+s) mod d" and rt: "(t*t) mod d=(1+t) mod d"
  shows "(s+t) mod d=1 mod d"
proof -
  obtain k where eq: "t=s+k" using le by (auto simp: le_iff_add)
  have diff: "(t-s)*(s+t)+s*s=t*t" by (simp add: eq algebra_simps)
  have lin: "(t-s)*1+(1+s)=1+t" using le by arith
  have m: "((t-s)*(s+t)) mod d=((t-s)*1) mod d"
    by (rule iffD1[OF seed_cancel_mod[OF rs]]; simp only: diff lin rt)
  have g: "gcd d (t-s)=1" using unit by (simp only: coprime_iff_gcd_eq_1)
  show ?thesis
  proof (cases "d=0")
    case True then have "t-s=1" using g by simp
    with m show ?thesis by simp
  next
    case False then have pos: "0<d" by simp
    show ?thesis using iffD1[OF seed_scaled_mod[OF pos] m] by (simp only: g div_by_1)
  qed
qed

lemma conjugate_root_product:
  fixes s t d :: nat
  assumes rs: "(s*s) mod d=(1+s) mod d" and sum: "(s+t) mod d=1 mod d"
  shows "(s*t+1) mod d=0 mod d"
proof -
  have "(s*(s+t)) mod d=(s*1) mod d" using sum by (metis mod_mult_right_eq)
  then have "(s*t+s*s) mod d=s mod d" by (simp add: algebra_simps)
  then have "(s*t+(1+s)) mod d=s mod d" using rs by (metis mod_add_right_eq)
  then have "((s*t+1)+s) mod d=(0+s) mod d" by (simp add: add.assoc)
  then show ?thesis by (rule iffD1[OF seed_cancel_mod[of s d s "s*t+1" 0, OF refl]])
qed

lemma negative_unit_powers:
  fixes d u k :: nat
  assumes neg: "(u+1) mod d=0 mod d"
  shows "u^(2*k) mod d=1 mod d \<and> u^(2*k+1) mod d=u mod d"
proof -
  have "(u*(u+1)) mod d=(u*0) mod d" using neg by (metis mod_mult_right_eq)
  with neg have "(u^2+u) mod d=(1+u) mod d" by (simp add: power2_eq_square algebra_simps)
  then have sq: "u^2 mod d=1 mod d" using seed_cancel_mod[of u d u "u^2" 1] by blast
  have "((u^2)^k) mod d=(1^k) mod d" using sq by (metis power_mod)
  then have even: "u^(2*k) mod d=1 mod d" by (simp add: power_mult)
  then have "(u*u^(2*k)) mod d=(u*1) mod d" by (metis mod_mult_right_eq)
  with even show ?thesis by simp
qed

lemma negative_unit_power_test:
  fixes d u n :: nat
  assumes hd: "2<d" and neg: "(u+1) mod d=0 mod d"
  shows "u^n mod d=1 mod d \<longleftrightarrow> 2 dvd n"
proof
  assume ret: "u^n mod d=1 mod d"
  show "2 dvd n"
  proof (rule ccontr)
    assume "\<not>2 dvd n"
    then obtain k where idx: "n=2*k+1" by (auto elim: oddE)
    from ret negative_unit_powers[OF neg, of k] have one: "u mod d=1 mod d" by (simp only: idx; blast)
    have "(1+1) mod d=(u+1) mod d" using one by (metis mod_add_left_eq)
    with neg hd show False by simp
  qed
next
  assume "2 dvd n" then obtain k where "n=2*k" by (elim dvdE)
  with negative_unit_powers[OF neg, of k] show "u^n mod d=1 mod d" by simp
qed

lemma split_one_root_return:
  assumes hd: "2<d" and unit: "coprime d (pair_det (1,s) (1,t))"
    and rs: "(s*s) mod d=(1+s) mod d" and rt: "(t*t) mod d=(1+t) mod d"
  shows "returns d (0,1) n \<longleftrightarrow> 2 dvd n \<and> s^n mod d=1 mod d"
proof -
  have sum: "(s+t) mod d=1 mod d"
  proof (cases "s\<le>t")
    case True then have "coprime d (t-s)" using unit by (simp add: pair_det_def)
    then show ?thesis using split_root_sum[OF True _ rs rt] by blast
  next
    case False then have le: "t\<le>s" by simp
    then have "coprime d (s-t)" using unit by (simp add: pair_det_def)
    then show ?thesis using split_root_sum[OF le _ rt rs] by (metis add.commute)
  qed
  have par: "(s^n*t^n) mod d=1 mod d \<longleftrightarrow> 2 dvd n"
    using negative_unit_power_test[OF hd conjugate_root_product[OF rs sum], of n] by (simp only: power_mult_distrib)
  have collapse: "(s^n*t^n) mod d=t^n mod d" if "s^n mod d=1 mod d"
    using that by (metis mod_mult_left_eq mult_1)
  have pos: "0<d" using hd by simp
  show ?thesis using basis_return_test[OF pos unit, of n] geometric_seed_return[OF rs, of n]
    geometric_seed_return[OF rt, of n] collapse par by metis
qed

lemma split_one_root_period:
  assumes hd: "2<d" and unit: "coprime d (pair_det (1,s) (1,t))"
    and rs: "(s*s) mod d=(1+s) mod d" and rt: "(t*t) mod d=(1+t) mod d" and ord: "scalar_order d s q"
  shows "exact_period d (0,1) (lcm 2 q)"
proof -
  have per: "exact_period d (1,s) q" using geometric_seed_period[OF rs] ord unfolding scalar_order_def by blast
  then have pos: "0<q" and test: "\<And>n. s^n mod d=1 mod d \<longleftrightarrow> q dvd n"
    unfolding exact_period_def using geometric_seed_return[OF rs] by blast+
  have positive: "0<lcm 2 q" using lcm_pos_nat[of 2 q] pos by simp
  show ?thesis by (simp only: exact_period_def split_one_root_return[OF hd unit rs rt] test lcm_least_iff positive; simp)
qed

definition companion_root :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "companion_root d s=(1+(d-1)*s) mod d"

lemma companion_root_sum:
  assumes hd: "0<d"
  shows "(s+companion_root d s) mod d=1 mod d"
proof -
  obtain k where eq: "d=Suc k" using hd by (cases d) auto
  have add: "s+(1+(d-1)*s)=1+d*s" by (simp add: eq algebra_simps)
  have z: "(d*s) mod d=0" by simp
  have "(s+companion_root d s) mod d=(1+d*s) mod d" by (simp only: companion_root_def mod_add_right_eq add)
  also have "...=(1+((d*s) mod d)) mod d" by (simp only: mod_add_right_eq)
  also have "...=1 mod d" by (simp only: z add_0_right)
  finally show ?thesis .
qed

lemma companion_root_equation:
  assumes hd: "0<d" and rs: "(s*s) mod d=(1+s) mod d"
  shows "(companion_root d s*companion_root d s) mod d=(1+companion_root d s) mod d"
proof -
  let ?t="companion_root d s"
  have sum: "(s+?t) mod d=1 mod d" using companion_root_sum[OF hd] .
  have neg: "(s*?t+1) mod d=0 mod d" using conjugate_root_product[OF rs sum] .
  have m: "((s+?t)*?t) mod d=(1*?t) mod d" by (metis sum mod_mult_left_eq)
  have "(?t*?t) mod d=(?t*?t+(s*?t+1)) mod d" using neg by (metis mod_add_right_eq add_0_right)
  also have "...=((s+?t)*?t+1) mod d" by (simp add: algebra_simps)
  also have "...=(1*?t+1) mod d" using m by (metis mod_add_left_eq)
  finally show ?thesis by (simp add: add.commute)
qed

lemma disc_gap_square:
  "pair_det (1,s) (1,t)^2+4*s*t=(s+t)^2"
proof -
  have aux: "(y-x)^2+4*x*y=(x+y)^2" if "x\<le>y" for x y :: nat
  proof -
    have poly: "k^2+4*x*(x+k)=(x+(x+k))^2" for k by (simp add: power2_eq_square algebra_simps)
    have cancel: "x+(y-x)=y" using that by arith
    show ?thesis using poly[of "y-x"] by (simp only: cancel)
  qed
  show ?thesis
  proof (cases "s\<le>t")
    case True then show ?thesis using aux[OF True] by (simp add: pair_det_def)
  next
    case False then have le: "t\<le>s" by simp
    then show ?thesis using aux[OF le] by (simp add: pair_det_def algebra_simps)
  qed
qed

lemma root_gap_discriminant:
  assumes rs: "(s*s) mod d=(1+s) mod d" and sum: "(s+t) mod d=1 mod d"
  shows "pair_det (1,s) (1,t)^2 mod d=5 mod d"
proof -
  let ?g="pair_det (1,s) (1,t)"
  have neg: "(s*t+1) mod d=0 mod d" using conjugate_root_product[OF rs sum] .
  have m: "(4*(s*t+1)) mod d=(4*0) mod d" by (metis neg mod_mult_right_eq)
  have sq: "(s+t)^2 mod d=1^2 mod d" by (metis sum power_mod)
  have "?g^2 mod d=(?g^2+4*(s*t+1)) mod d" using m by (metis mult_zero_right mod_add_right_eq add_0_right)
  also have "...=(?g^2+4*s*t+4) mod d" by (simp add: algebra_simps)
  also have "...=((s+t)^2+4) mod d" by (simp only: disc_gap_square)
  also have "...=(1^2+4) mod d" by (metis mod_add_left_eq sq)
  finally show ?thesis by simp
qed

lemma root_gap_unit_iff:
  assumes rs: "(s*s) mod d=(1+s) mod d" and sum: "(s+t) mod d=1 mod d"
  shows "coprime d (pair_det (1,s) (1,t)) \<longleftrightarrow> coprime d 5"
proof -
  let ?g="pair_det (1,s) (1,t)"
  have eq: "gcd (?g^2) d=gcd 5 d" using root_gap_discriminant[OF rs sum] gcd_red_nat[of "?g^2" d] gcd_red_nat[of 5 d] by metis
  have "coprime d (?g^2) \<longleftrightarrow> coprime d 5" using eq by (simp only: coprime_iff_gcd_eq_1; metis gcd.commute)
  then show ?thesis by simp
qed

lemma single_root_return:
  assumes hd: "2<d" and five: "coprime d 5" and rs: "(s*s) mod d=(1+s) mod d"
  shows "returns d (0,1) n \<longleftrightarrow> 2 dvd n \<and> s^n mod d=1 mod d"
proof -
  have pos: "0<d" using hd by simp
  have unit: "coprime d (pair_det (1,s) (1,companion_root d s))"
    using root_gap_unit_iff[OF rs companion_root_sum[OF pos, of s]] five by blast
  show ?thesis using split_one_root_return[OF hd unit rs companion_root_equation[OF pos rs]] .
qed

lemma single_root_period:
  assumes hd: "2<d" and five: "coprime d 5" and rs: "(s*s) mod d=(1+s) mod d" and ord: "scalar_order d s q"
  shows "exact_period d (0,1) (lcm 2 q)"
proof -
  have pos: "0<d" using hd by simp
  have unit: "coprime d (pair_det (1,s) (1,companion_root d s))"
    using root_gap_unit_iff[OF rs companion_root_sum[OF pos, of s]] five by blast
  show ?thesis using split_one_root_period[OF hd unit rs companion_root_equation[OF pos rs] ord] .
qed

lemma ramified_five_example:
  "(3*3) mod 5=(1+3::nat) mod 5 \<and> scalar_order 5 3 4 \<and> exact_period 5 (0,1) 20"
proof -
  have rs: "(3*3) mod 5=(1+3::nat) mod 5" by simp
  have per: "exact_period 5 (1,3) 4" by (subst exact_period_certificate) code_simp
  from geometric_seed_period[OF rs, of 4] per rs pisano_five show ?thesis unfolding scalar_order_def by blast
qed

definition cycle_states :: "nat \<Rightarrow> coords \<Rightarrow> nat \<Rightarrow> coords list" where
  "cycle_states d x p=map (orbit (step d) (residue d x)) [0..<p]"

lemma exact_period_same_residues:
  "residue d x=residue d y \<Longrightarrow> exact_period d x p \<longleftrightarrow> exact_period d y p"
  by (simp only: exact_period_def returns_def)

lemma exact_period_orbit: "exact_period d (orbit advance x k) p \<longleftrightarrow> exact_period d x p"
  by (induction k) (simp_all only: orbit.simps exact_period_advance)

lemma exact_period_cycle_member:
  assumes mem: "residue d y \<in> set (cycle_states d x m)"
  shows "exact_period d y p \<longleftrightarrow> exact_period d x p"
proof -
  obtain k where eq: "residue d y=orbit (step d) (residue d x) k"
    using mem unfolding cycle_states_def by auto
  have "residue d y=residue d (orbit advance x k)" by (simp only: eq residue_orbit)
  from exact_period_same_residues[OF this, of p] show ?thesis by (simp only: exact_period_orbit)
qed

lemma cycle_phase_collision:
  assumes per: "exact_period d x p"
  shows "orbit (step d) (residue d x) (j+n)=orbit (step d) (residue d x) j \<longleftrightarrow> p dvd n"
proof -
  have "exact_period d (orbit advance x j) p" using per by (simp only: exact_period_orbit)
  then have "returns d (orbit advance x j) n \<longleftrightarrow> p dvd n" unfolding exact_period_def by blast
  then show ?thesis by (simp only: returns_def residue_orbit orbit_add)
qed

lemma cycle_phase_distinct:
  assumes per: "exact_period d x p" and lt: "i<j" and bound: "j<p"
  shows "orbit (step d) (residue d x) i \<noteq> orbit (step d) (residue d x) j"
proof
  assume eq: "orbit (step d) (residue d x) i=orbit (step d) (residue d x) j"
  have "p dvd j-i" using cycle_phase_collision[OF per, of i "j-i"] eq lt by simp
  then have "p\<le>j-i" using lt by (intro dvd_imp_le) auto
  with bound show False by arith
qed

lemma cycle_phase_unique:
  assumes per: "exact_period d x p" and mem: "y\<in>set (cycle_states d x p)"
  shows "\<exists>!k. k<p \<and> orbit (step d) (residue d x) k=y"
proof -
  obtain k where lt: "k<p" and eq: "orbit (step d) (residue d x) k=y"
    using mem unfolding cycle_states_def by auto
  show ?thesis
  proof (rule ex1I[of _ k])
    show "k<p \<and> orbit (step d) (residue d x) k=y" using lt eq by blast
  next
    fix j assume h: "j<p \<and> orbit (step d) (residue d x) j=y"
    have "\<not>j<k" using cycle_phase_distinct[OF per, of j k] h lt eq by metis
    moreover have "\<not>k<j" using cycle_phase_distinct[OF per, of k j] h eq by metis
    ultimately show "j=k" by arith
  qed
qed

definition five_class :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_class a b=(if a=0 \<and> b=0 then 1 else if b=(3*a) mod 5 then 4 else 20)"
definition five_representative :: "nat \<Rightarrow> coords" where
  "five_representative p=(if p=1 then (0,0) else if p=4 then (1,3) else (0,1))"

lemma mod_five_cycle_cover:
  "residue 5 (a,b) \<in> set (cycle_states 5 (five_representative (five_class (a mod 5) (b mod 5)))
    (five_class (a mod 5) (b mod 5)))"
proof -
  have table: "list_all (\<lambda>i. list_all (\<lambda>j. List.member (cycle_states 5
    (five_representative (five_class i j)) (five_class i j)) (i,j)) [0..<5]) [0..<5]" by code_simp
  have a: "a mod 5\<in>set [0..<5]" and b: "b mod 5\<in>set [0..<5]" by simp_all
  from table a b show ?thesis by (auto simp only: list_all_iff List.member_iff residue_def fst_conv snd_conv)
qed

lemma mod_five_seed_period:
  "exact_period 5 (a,b) (five_class (a mod 5) (b mod 5))"
proof -
  have zero: "exact_period 5 (0,0) 1" by (subst exact_period_certificate) code_simp
  have short: "exact_period 5 (1,3) 4" by (subst exact_period_certificate) code_simp
  let ?p="five_class (a mod 5) (b mod 5)"
  have "exact_period 5 (five_representative ?p) ?p"
    using zero short pisano_five by (simp add: five_representative_def five_class_def)
  with exact_period_cycle_member[OF mod_five_cycle_cover[of a b], of "?p"] show ?thesis by blast
qed

lemma mod_five_unique_phase:
  fixes a b :: nat
  defines "p \<equiv> five_class (a mod 5) (b mod 5)"
  shows "\<exists>!k. k<p \<and> orbit (step 5) (five_representative p) k=residue 5 (a,b)"
proof -
  have mem: "residue 5 (a,b)\<in>set (cycle_states 5 (five_representative p) p)"
    unfolding p_def by (rule mod_five_cycle_cover)
  have per: "exact_period 5 (five_representative p) p"
    using exact_period_cycle_member[OF mem] mod_five_seed_period[of a b, folded p_def] by blast
  have red: "residue 5 (five_representative p)=five_representative p"
    by (simp add: five_representative_def residue_def)
  show ?thesis using cycle_phase_unique[OF per mem] by (simp only: red)
qed

lemma mod_five_seed_return:
  "returns 5 (a,b) n \<longleftrightarrow> five_class (a mod 5) (b mod 5) dvd n"
  using mod_five_seed_period[of a b] unfolding exact_period_def by blast

lemma mod_five_period_spectrum:
  "(\<exists>a b. exact_period 5 (a,b) q) \<longleftrightarrow> q=1 \<or> q=4 \<or> q=20"
proof
  assume "\<exists>a b. exact_period 5 (a,b) q"
  then obtain a b where h: "exact_period 5 (a,b) q" by blast
  have "q=five_class (a mod 5) (b mod 5)" using exact_period_unique[OF h mod_five_seed_period] .
  then show "q=1 \<or> q=4 \<or> q=20" by (auto simp: five_class_def split: if_splits)
next
  assume "q=1 \<or> q=4 \<or> q=20"
  with mod_five_seed_period[of 0 0] mod_five_seed_period[of 1 3] pisano_five show "\<exists>a b. exact_period 5 (a,b) q"
    by (auto simp: five_class_def)
qed

definition five_class_count :: "nat \<Rightarrow> nat" where
  "five_class_count p=length (filter ((=) p) (concat (map (\<lambda>a. map (five_class a) [0..<5]) [0..<5])))"

lemma mod_five_cycle_counts: "five_class_count 1=1 \<and> five_class_count 4=4 \<and> five_class_count 20=20"
  by code_simp

lemma block_return_test:
  assumes hd: "0<d" and block: "orbit advance (1,0) p=(1+d*a,d*b)"
  shows "returns (d*t) (0,1) p \<longleftrightarrow> t dvd a \<and> t dvd b"
proof -
  have rot: "returns (d*t) (0,1) p \<longleftrightarrow> returns (d*t) (1,0) p"
    using return_advance_iff[of "d*t" "(1,0)" p] by (simp add: advance_def)
  have first: "(1+d*a) mod (d*t)=1 mod (d*t) \<longleftrightarrow> (d*t) dvd d*a"
    by (subst mod_eq_dvd_iff_nat) simp_all
  have nz: "d\<noteq>0" using hd by arith
  have second: "(d*b) mod (d*t)=0 mod (d*t) \<longleftrightarrow> (d*t) dvd d*b" by (simp add: dvd_eq_mod_eq_0)
  have "returns (d*t) (1,0) p \<longleftrightarrow> t dvd a \<and> t dvd b"
    by (simp only: returns_coords block fst_conv snd_conv first second; simp add: nz)
  with rot show ?thesis by blast
qed

lemma lift_return_equivalence:
  assumes hd: "1<d" and ht: "0<t" and square: "t*t dvd d" and hit: "returns d (0,1) n"
  shows "returns (d*t*t) (0,1) (n*t) \<longleftrightarrow> returns (d*t) (0,1) n"
proof -
  obtain a b where block: "orbit advance (1,0) n=(1+d*a,d*b)" using block_coefficients[OF hd hit] by blast
  obtain r s where eq: "orbit advance (1,0) (n*t)=(1+t*d*a+d*d*r,t*d*b+d*d*s)"
    using block_expansion[OF block, of t] by blast
  obtain h where dh: "d=t*t*h" using square by (elim dvdE)
  have next_block: "orbit advance (1,0) (n*t)=(1+(d*t)*(a+t*(h*r)),(d*t)*(b+t*(h*s)))"
    by (simp only: eq dh; simp add: algebra_simps)
  have pos: "0<d" "0<d*t" using hd ht by auto
  have keep: "t dvd u+t*v \<longleftrightarrow> t dvd u" for u v by (rule dvd_add_left_iff) simp
  have hi: "returns (d*t*t) (0,1) (n*t) \<longleftrightarrow> t dvd a \<and> t dvd b"
    using block_return_test[OF pos(2) next_block, of t] by (simp only: keep)
  from hi block_return_test[OF pos(1) block, of t] show ?thesis by blast
qed

lemma full_lift_step:
  assumes hd: "1<d" and ht: "0<t" and square: "t*t dvd d" and old: "exact_period d (0,1) p"
    and lifted: "exact_period (d*t) (0,1) (p*t)"
  shows "exact_period (d*t*t) (0,1) (p*t*t)"
proof -
  have bigger: "1<d*t" using hd ht by (cases t) (simp_all add: mult_Suc_right)
  have start: "returns (d*t) (0,1) (p*t)" using lifted unfolding exact_period_def by simp
  have hit: "returns (d*t*t) (0,1) (p*t*t)" by (rule return_lift[OF bigger _ start]) simp
  have test: "returns (d*t*t) (0,1) n \<longleftrightarrow> p*t*t dvd n" for n
  proof
    assume hn: "returns (d*t*t) (0,1) n"
    have low: "returns (d*t) (0,1) n" by (rule return_project[OF _ hn]) simp
    then have "p*t dvd n" using lifted unfolding exact_period_def by blast
    then obtain k where eq: "n=p*t*k" by (elim dvdE)
    have idx: "n=p*k*t" using eq by (simp add: mult_ac)
    have base: "returns d (0,1) (p*k)" using old unfolding exact_period_def by simp
    have mid: "returns (d*t) (0,1) (p*k)" using lift_return_equivalence[OF hd ht square base] hn idx by simp
    then have "p*t dvd p*k" using lifted unfolding exact_period_def by blast
    then show "p*t*t dvd n" by (simp add: idx ht)
  next
    assume "p*t*t dvd n" then obtain k where eq: "n=(p*t*t)*k" by (elim dvdE)
    show "returns (d*t*t) (0,1) n" unfolding eq returns_def using return_multiple[OF hit[unfolded returns_def]] .
  qed
  have "0<p*t*t" using lifted ht unfolding exact_period_def by simp
  then show ?thesis unfolding exact_period_def using test by blast
qed

lemma full_lift_tower:
  assumes hd: "1<d" and ht: "0<t" and square: "t*t dvd d" and old: "exact_period d (0,1) p"
    and lifted: "exact_period (d*t) (0,1) (p*t)"
  shows "exact_period (d*t^j) (0,1) (p*t^j)"
proof -
  have chain: "exact_period (d*t^k) (0,1) (p*t^k) \<and> exact_period (d*t^k*t) (0,1) (p*t^k*t)" for k
  proof (induction k)
    case 0 then show ?case using old lifted by simp
  next
    case (Suc k)
    have lower: "1<d*t^k" using hd ht by (cases "t^k") (simp_all add: mult_Suc_right)
    have fac: "t*t dvd d*t^k" using square by simp
    note high = full_lift_step[OF lower ht fac Suc.IH[THEN conjunct1] Suc.IH[THEN conjunct2]]
    show ?case using Suc.IH high by (simp add: power_Suc mult_ac)
  qed
  from chain show ?thesis by blast
qed

lemma pisano_nine: "exact_period 9 (0,1) 24" by (subst exact_period_certificate) code_simp
lemma pisano_twenty_seven: "exact_period 27 (0,1) 72" by (subst exact_period_certificate) code_simp

lemma pisano_two_powers: "exact_period (2^(j+1)) (0,1) (3*2^j)"
proof (cases j)
  case 0 then show ?thesis using pisano_two by simp
next
  case (Suc k)
  have tower: "exact_period (4*2^k) (0,1) (6*2^k)"
    by (rule full_lift_tower[where t=2]) (use pisano_four pisano_eight in simp_all)
  show ?thesis using tower by (simp add: Suc power_Suc mult_ac)
qed

lemma pisano_three_powers: "exact_period (3^(j+1)) (0,1) (8*3^j)"
proof (cases j)
  case 0 then show ?thesis using pisano_three by simp
next
  case (Suc k)
  have tower: "exact_period (9*3^k) (0,1) (24*3^k)"
    by (rule full_lift_tower[where t=3]) (use pisano_nine pisano_twenty_seven in simp_all)
  show ?thesis using tower by (simp add: Suc power_Suc mult_ac)
qed

lemma pisano_five_powers: "exact_period (5^(j+1)) (0,1) (20*5^j)"
proof (cases j)
  case 0 then show ?thesis using pisano_five by simp
next
  case (Suc k)
  have tower: "exact_period (25*5^k) (0,1) (100*5^k)"
    by (rule full_lift_tower[where t=5]) (use pisano_twenty_five pisano_one_twenty_five in simp_all)
  show ?thesis using tower by (simp add: Suc power_Suc mult_ac)
qed

lemma pisano_ten_thousand: "exact_period 10000 (0,1) 15000"
  using exact_period_lcm[OF pisano_two_powers[of 3] pisano_five_powers[of 3]]
  by (simp add: lcm_nat_def gcd_non_0_nat)

lemma decimal_power_exact: "exact_period (10^(j+3)) (0,1) (1500*10^j)"
proof -
  have tower: "exact_period (1000*10^j) (0,1) (1500*10^j)"
    by (rule full_lift_tower[where t=10]) (use pisano_thousand pisano_ten_thousand in simp_all)
  then show ?thesis by (simp add: power_add mult_ac)
qed
lemma fib_sequence_shift_iff:
  "(\<forall>n. fib (s+n) mod d=fib n mod d) \<longleftrightarrow> returns d (0,1) s"
proof
  assume shift: "\<forall>n. fib (s+n) mod d=fib n mod d"
  from shift[rule_format, of 0] shift[rule_format, of 1] show "returns d (0,1) s"
    by (simp only: returns_coords fib_pair fst_conv snd_conv; simp add: fib_def advance_def)
next
  assume ret: "returns d (0,1) s"
  show "\<forall>n. fib (s+n) mod d=fib n mod d"
  proof
    fix n
    from arg_cong[where f=fst, OF return_shift[OF ret[unfolded returns_def], of n]]
    show "fib (s+n) mod d=fib n mod d" by (simp only: fib_residue)
  qed
qed

fun decimal_period :: "nat \<Rightarrow> nat" where
  "decimal_period 0=1" | "decimal_period (Suc 0)=60" | "decimal_period (Suc (Suc 0))=300"
  | "decimal_period (Suc (Suc (Suc j)))=1500*10^j"

lemma decimal_width_exact: "exact_period (10^w) (0,1) (decimal_period w)"
proof (cases w rule: decimal_period.cases)
  case 1 then show ?thesis by (simp only: decimal_period.simps power_0 exact_period_certificate; code_simp)
next
  case 2 then show ?thesis using pisano_ten by simp
next
  case 3 then show ?thesis using pisano_hundred by simp
next
  case (4 j) then show ?thesis using decimal_power_exact[of j] by (simp add: power_add mult_ac)
qed

lemma decimal_digit_shift:
  "(\<forall>n. fib (s+n) mod (10^w)=fib n mod (10^w)) \<longleftrightarrow> decimal_period w dvd s"
  using decimal_width_exact[of w] by (simp only: fib_sequence_shift_iff exact_period_def; blast)

lemma seed_block_return_test:
  assumes hd: "0<d" and block: "orbit advance (1,0) n=(1+d*a,d*b)"
  shows "returns (d*t) (u,v) n \<longleftrightarrow> t dvd u*a+v*b \<and> t dvd v*a+(u+v)*b"
proof -
  have id: "seed_action (u,v) (1,0)=(u,v)" by (simp add: seed_action_def)
  have state: "orbit advance (u,v) n=(u+d*(u*a+v*b),v+d*(v*a+(u+v)*b))"
    using seed_superposition[of "(u,v)" "(1,0)" n] by (simp only: id block; simp add: seed_action_def algebra_simps)
  have nz: "d\<noteq>0" using hd by arith
  have cancel: "(c+d*z) mod (d*t)=c mod (d*t) \<longleftrightarrow> t dvd z" for c z
    by (subst mod_eq_dvd_iff_nat) (simp_all add: nz)
  show ?thesis by (simp only: returns_coords state fst_conv snd_conv cancel)
qed

lemma seed_lift_return_equivalence:
  assumes hd: "1<d" and ht: "0<t" and factor: "t*m dvd d" and base: "returns d (0,1) n"
  shows "returns (d*t*m) (u,v) (n*t) \<longleftrightarrow> returns (d*m) (u,v) n"
proof -
  obtain a b where block: "orbit advance (1,0) n=(1+d*a,d*b)" using block_coefficients[OF hd base] by blast
  obtain r s where eq: "orbit advance (1,0) (n*t)=(1+t*d*a+d*d*r,t*d*b+d*d*s)"
    using block_expansion[OF block, of t] by blast
  obtain h where dh: "d=t*m*h" using factor by (elim dvdE)
  have lifted: "orbit advance (1,0) (n*t)=(1+(d*t)*(a+m*(h*r)),(d*t)*(b+m*(h*s)))"
    by (simp only: eq dh; simp add: algebra_simps)
  have keep: "m dvd z+m*w \<longleftrightarrow> m dvd z" for z w by (rule dvd_add_left_iff) simp
  have linear: "m dvd i*(a+m*(h*r))+j*(b+m*(h*s)) \<longleftrightarrow> m dvd i*a+j*b" for i j
  proof -
    have "i*(a+m*(h*r))+j*(b+m*(h*s))=i*a+j*b+m*(i*h*r+j*h*s)" by (simp add: algebra_simps)
    then show ?thesis by (simp only: keep)
  qed
  have pos: "0<d" "0<d*t" using hd ht by auto
  have hi: "returns (d*t*m) (u,v) (n*t) \<longleftrightarrow> m dvd u*a+v*b \<and> m dvd v*a+(u+v)*b"
    using seed_block_return_test[OF pos(2) lifted, of m u v] by (simp only: linear)
  from hi seed_block_return_test[OF pos(1) block, of m u v] show ?thesis by blast
qed

lemma seed_return_tower:
  assumes hd: "1<d" and ht: "0<t" and factor: "t*m dvd d" and base: "returns d (0,1) n"
  shows "returns (d*t^j*m) (u,v) (n*t^j) \<longleftrightarrow> returns (d*m) (u,v) n"
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  have divides: "t dvd d" by (rule dvd_trans[OF _ factor]) simp
  have lower: "1<d*t^j" using hd ht by (cases "t^j") (simp_all add: mult_Suc_right)
  have fac: "t*m dvd d*t^j" using factor by simp
  have eq: "returns (d*t^j*t*m) (u,v) (n*t^j*t) \<longleftrightarrow> returns (d*t^j*m) (u,v) (n*t^j)"
    by (rule seed_lift_return_equivalence[OF lower ht fac return_lift_power[OF hd ht divides base]])
  then show ?case using Suc.IH by (simp add: power_Suc mult_ac)
qed

lemma lucas_fivefold_period:
  assumes hd: "0<d" and old: "exact_period d (0,1) p" and hit: "returns (d*5) (2,1) p"
  shows "exact_period (d*5) (2,1) p"
proof -
  have test: "returns (d*5) (2,1) n \<longleftrightarrow> p dvd n" for n
  proof
    assume hn: "returns (d*5) (2,1) n"
    have pos: "0<d*5" using hd by simp
    have "returns d (0,1) n" using lucas_return_reduced[OF pos hn] by simp
    then show "p dvd n" using old unfolding exact_period_def by blast
  next
    assume "p dvd n" then obtain k where eq: "n=p*k" by (elim dvdE)
    show "returns (d*5) (2,1) n" unfolding eq returns_def using return_multiple[OF hit[unfolded returns_def]] .
  qed
  from test old show ?thesis unfolding exact_period_def by blast
qed

lemma lucas_five_powers: "exact_period (5^(j+1)) (2,1) (4*5^j)"
proof (cases j)
  case 0 then show ?thesis using lucas_period_five by simp
next
  case (Suc i) note j=Suc
  show ?thesis
  proof (cases i)
    case 0
    have hit: "returns (5*5) (2,1) 20" unfolding returns_def by code_simp
    show ?thesis using lucas_fivefold_period[OF _ pisano_five hit] j 0 by simp
  next
    case (Suc k)
    have base: "returns 25 (0,1) 100" using pisano_twenty_five unfolding exact_period_def by simp
    have initial: "returns (25*5) (2,1) 100" unfolding returns_def by code_simp
    have hit: "returns (25*5^k*5) (2,1) (100*5^k)"
      using seed_return_tower[OF _ _ _ base, where t=5 and m=5 and j=k and u=2 and v=1] initial by simp
    have old: "exact_period (25*5^k) (0,1) (100*5^k)"
      by (rule full_lift_tower[where t=5]) (use pisano_twenty_five pisano_one_twenty_five in simp_all)
    have pos: "0<(25::nat)*5^k" by simp
    show ?thesis using lucas_fivefold_period[OF pos old hit] by (simp add: j Suc power_Suc mult_ac)
  qed
qed

lemma lucas_decimal_power_exact: "exact_period (10^(j+3)) (2,1) (300*10^j)"
proof -
  have small: "exact_period 200 (0,1) 300" using exact_period_lcm[OF pisano_eight pisano_twenty_five]
    by (simp add: lcm_nat_def gcd_non_0_nat)
  have large: "exact_period 2000 (0,1) 3000" using exact_period_lcm[OF pisano_two_powers[of 3] pisano_one_twenty_five]
    by (simp add: lcm_nat_def gcd_non_0_nat)
  have old: "exact_period (200*10^j) (0,1) (300*10^j)"
    by (rule full_lift_tower[where t=10]) (use small large in simp_all)
  have base: "returns 200 (0,1) 300" using small unfolding exact_period_def by simp
  have fib8: "returns 8 (0,1) 300" using pisano_eight unfolding exact_period_def by simp
  have eight: "returns 8 (2,1) 300" using fib_return_universal[of 8 300] fib8 by blast
  have five: "returns 125 (2,1) 300" using lucas_five_powers[of 2] unfolding exact_period_def by simp
  have moduli: "lcm (8::nat) 125=1000" by (simp add: lcm_nat_def gcd_non_0_nat)
  have initial: "returns (200*5) (2,1) 300"
    using return_lcm[of 8 125 "(2,1)" 300] eight five by (simp only: moduli; simp)
  have hit: "returns (200*10^j*5) (2,1) (300*10^j)"
    using seed_return_tower[OF _ _ _ base, where t=10 and m=5 and j=j and u=2 and v=1] initial by simp
  have pos: "0<(200::nat)*10^j" by simp
  show ?thesis using lucas_fivefold_period[OF pos old hit] by (simp add: power_add mult_ac)
qed

definition seed_term where "seed_term x n=fst (orbit advance x n)"

lemma seed_sequence_shift_iff:
  "(\<forall>n. seed_term x (s+n) mod d=seed_term x n mod d) \<longleftrightarrow> returns d x s"
proof
  assume shifts: "\<forall>n. seed_term x (s+n) mod d=seed_term x n mod d"
  show "returns d x s" using shifts[rule_format, of 0] shifts[rule_format, of 1]
    by (simp add: seed_term_def returns_coords advance_def)
next
  assume ret: "returns d x s"
  show "\<forall>n. seed_term x (s+n) mod d=seed_term x n mod d"
  proof
    fix n
    from arg_cong[where f=fst, OF return_shift[OF ret[unfolded returns_def], of n]]
    show "seed_term x (s+n) mod d=seed_term x n mod d"
      by (simp only: residue_orbit[symmetric]; simp only: residue_def fst_conv seed_term_def)
  qed
qed

lemma lucas_decimal_width_exact: "exact_period (10^(j+1)) (2,1) (decimal_period (j+1) div 5)"
proof (cases j)
  case 0 then show ?thesis using lucas_decimal_period by simp
next
  case (Suc i) note j=Suc
  show ?thesis
  proof (cases i)
    case 0
    have four: "exact_period 4 (2,1) 6" using lucas_period_coprime_five[of 4 6] pisano_four by (simp add: coprime_iff_gcd_eq_1 gcd_non_0_nat)
    show ?thesis using exact_period_lcm[OF four lucas_five_powers[of 1]] by (simp add: j 0 lcm_nat_def gcd_non_0_nat)
  next
    case (Suc k)
    have scale: "(1500::nat)*10^k=(300*10^k)*5" by (simp add: mult_ac)
    have div: "(1500::nat)*10^k div 5=300*10^k" by (simp only: scale; simp)
    show ?thesis using lucas_decimal_power_exact[of k] by (simp add: j Suc div power_add mult_ac)
  qed
qed

lemma lucas_decimal_shift:
  "(\<forall>n. seed_term (2,1) (s+n) mod (10^(j+1))=seed_term (2,1) n mod (10^(j+1))) \<longleftrightarrow> decimal_period (j+1) div 5 dvd s"
  using lucas_decimal_width_exact[of j] by (simp only: seed_sequence_shift_iff exact_period_def; blast)

definition return_gcd where "return_gcd n=gcd (fib n) (fib (Suc n)-1)"

lemma delay_fib_pos: "0<fib (Suc n)"
proof -
  have "0<snd (fibs k)" for k by (induction k) (auto simp: advance_def)
  then show ?thesis by (simp add: fib_def advance_def)
qed

lemma return_gcd_test: "returns d (0,1) n \<longleftrightarrow> d dvd return_gcd n"
proof -
  have cmp: "fib (Suc n) mod d=1 mod d \<longleftrightarrow> d dvd fib (Suc n)-1"
    by (rule mod_eq_dvd_iff_nat) (use delay_fib_pos[of n] in arith)
  show ?thesis by (simp only: returns_coords fib_pair fst_conv snd_conv cmp return_gcd_def;
    simp add: dvd_eq_mod_eq_0[symmetric])
qed

lemma return_gcd_positive: "0<n \<Longrightarrow> 0<return_gcd n"
  by (cases n) (simp_all add: return_gcd_def delay_fib_pos gr_implies_not_zero)

fun division_depth :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "division_depth t 0 q=0"
  | "division_depth t (Suc fuel) q=(if t dvd q then Suc (division_depth t fuel (q div t)) else 0)"

lemma power_depth_test:
  assumes ht: "1<t" and hq: "0<q"
  shows "t^k dvd q \<longleftrightarrow> k\<le>division_depth t q q"
proof -
  have aux: "0<x \<Longrightarrow> x\<le>fuel \<Longrightarrow> t^j dvd x \<longleftrightarrow> j\<le>division_depth t fuel x" for fuel x j
  proof (induction fuel arbitrary: x j)
    case 0 then show ?case by simp
  next
    case (Suc fuel)
    show ?case
    proof (cases "t dvd x")
      case True
      have eq: "t*(x div t)=x" using True by simp
      have pos: "0<x div t" using eq Suc.prems by (cases "x div t") auto
      have lt: "x div t<x" by (rule div_less_dividend[OF ht Suc.prems(1)])
      have bound: "x div t\<le>fuel" using lt Suc.prems by arith
      have nz: "t\<noteq>0" using ht by arith
      have same: "t*(t^i) dvd x \<longleftrightarrow> t^i dvd x div t" for i
        proof -
          have "(t*t^i dvd t*(x div t)) = (t^i dvd x div t)" using nz by simp
          then show ?thesis by (simp only: eq)
        qed
      show ?thesis using Suc.IH[OF pos bound] by (cases j) (simp_all add: True same power_Suc)
    next
      case False
      have no: "\<not>t^(Suc i) dvd x" for i using False dvd_trans[of t "t^(Suc i)" x] by (simp add: power_Suc; blast)
      show ?thesis by (cases j) (simp_all add: False no[unfolded power_Suc])
    qed
  qed
  show ?thesis by (rule aux[OF hq order_refl])
qed

definition retention_cutoff where "retention_cutoff d t p=division_depth t (return_gcd p div d) (return_gcd p div d)"

lemma tower_retention_test:
  assumes hd: "0<d" and ht: "1<t" and old: "exact_period d (0,1) p"
  shows "returns (d*t^j) (0,1) p \<longleftrightarrow> j\<le>retention_cutoff d t p"
proof -
  have hit: "returns d (0,1) p" using old unfolding exact_period_def by simp
  have div: "d dvd return_gcd p" using hit return_gcd_test by blast
  have eq: "d*(return_gcd p div d)=return_gcd p" using div by simp
  have positive: "0<return_gcd p" using old return_gcd_positive unfolding exact_period_def by blast
  have pos: "0<return_gcd p div d" using positive eq by (cases "return_gcd p div d") auto
  have same: "d*t^j dvd return_gcd p \<longleftrightarrow> t^j dvd return_gcd p div d"
    proof -
      have "(d*t^j dvd d*(return_gcd p div d)) = (t^j dvd return_gcd p div d)" using hd by simp
      then show ?thesis by (simp only: eq)
    qed
  show ?thesis by (simp only: return_gcd_test same retention_cutoff_def power_depth_test[OF ht pos])
qed

lemma tower_period_from_cutoff:
  assumes hd: "1<d" and prime: "prime_factor t" and square: "t*t dvd d" and old: "exact_period d (0,1) p"
    and last: "returns (d*t^e) (0,1) p" and miss: "\<not>returns (d*t^e*t) (0,1) p"
  shows "exact_period (d*t^j) (0,1) (p*t^(j-e))"
proof -
  have kept: "exact_period (d*t^e) (0,1) p" using period_retained_iff[OF _ old, of "d*t^e"] last by simp
  show ?thesis
  proof (cases "j\<le>e")
    case True
    have fac: "d*t^j dvd d*t^e" using le_imp_power_dvd[OF True, of t] by simp
    have hit: "returns (d*t^j) (0,1) p" by (rule return_project[OF fac last])
    show ?thesis using period_retained_iff[OF _ old, of "d*t^j"] hit True by simp
  next
    case False
    have ht: "0<t" using prime unfolding prime_factor_def by arith
    have lower: "1<d*t^e" using hd ht by (cases "t^e") (simp_all add: mult_Suc_right)
    have sq: "t*t dvd d*t^e" using square by simp
    have fac: "t dvd d*t^e" by (rule dvd_trans[OF _ sq]) simp
    note next_period = prime_lift_test[OF lower prime fac kept miss]
    have eq: "d*t^e*t^(j-e)=d*t^j" using False by (simp only: mult.assoc power_add[symmetric]; simp)
    show ?thesis using full_lift_tower[OF lower ht sq kept next_period, of "j-e"] by (simp only: eq)
  qed
qed

lemma prime_tower_period:
  assumes hd: "1<d" and prime: "prime_factor t" and square: "t*t dvd d" and old: "exact_period d (0,1) p"
  shows "exact_period (d*t^j) (0,1) (p*t^(j-retention_cutoff d t p))"
proof -
  let ?e="retention_cutoff d t p"
  have pos: "0<d" and ht: "1<t" using hd prime unfolding prime_factor_def by auto
  have hit: "returns (d*t^?e) (0,1) p" using tower_retention_test[OF pos ht old, of ?e] by simp
  have miss: "\<not>returns (d*t^?e*t) (0,1) p"
    using tower_retention_test[OF pos ht old, of "Suc ?e"] by (simp add: power_Suc mult_ac)
  show ?thesis by (rule tower_period_from_cutoff[OF hd prime square old hit miss])
qed

lemma retention_cutoff_unique:
  assumes hd: "0<d" and ht: "1<t" and old: "exact_period d (0,1) p"
  shows "(returns (d*t^e) (0,1) p \<and> \<not>returns (d*t^(Suc e)) (0,1) p) \<longleftrightarrow> e=retention_cutoff d t p"
  by (simp only: tower_retention_test[OF hd ht old]; arith)

lemma prime_power_tail:
  assumes prime: "prime_factor t" and old: "exact_period (t*t) (0,1) p"
  shows "exact_period (t^(j+2)) (0,1) (p*t^(j-retention_cutoff (t*t) t p))"
proof -
  have gt: "1<t" using prime unfolding prime_factor_def by blast
  have hd: "1<t*t" using gt by (cases t) (simp_all add: mult_Suc_right)
  show ?thesis using prime_tower_period[OF hd prime dvd_refl old, of j] by (simp add: power_add power2_eq_square mult_ac)
qed

lemma delayed_doubling_certificate: "return_gcd 24=144 \<and> retention_cutoff 12 2 24=2"
proof -
  have four: "fibs (n+4)=(2*a+3*b,3*a+5*b)" if "fibs n=(a,b)" for n a b
  proof -
    have "n+4=Suc (Suc (Suc (Suc n)))" by simp
    then show ?thesis using that by (simp only: fibs.simps advance_def fst_conv snd_conv; simp add: algebra_simps)
  qed
  have f0: "fibs 0=(0,1)" by simp
  have f4: "fibs 4=(3,5)" using four[OF f0] by simp
  have f8: "fibs 8=(21,34)" using four[OF f4] by simp
  have f12: "fibs 12=(144,233)" using four[OF f8] by simp
  have f16: "fibs 16=(987,1597)" using four[OF f12] by simp
  have f20: "fibs 20=(6765,10946)" using four[OF f16] by simp
  have f24: "fibs 24=(46368,75025)" using four[OF f20] by simp
  have g: "return_gcd 24=144"
    by (simp only: return_gcd_def fib_def fibs.simps(2) advance_def f24 fst_conv snd_conv; simp add: gcd_non_0_nat)
  show ?thesis by (simp only: g retention_cutoff_def; code_simp)
qed

lemma delayed_doubling_example: "exact_period (12*2^j) (0,1) (24*2^(j-2))"
proof -
  have hd: "1<(12::nat)" by simp
  have square: "(2::nat)*2 dvd 12" by simp
  show ?thesis using prime_tower_period[OF hd prime_factor_two square pisano_twelve, of j] delayed_doubling_certificate by simp
qed

lemma seed_return_gcd:
  assumes hd: "0<d"
  shows "returns d x (gcd m n) \<longleftrightarrow> returns d x m \<and> returns d x n"
proof -
  obtain p where test: "\<forall>k. returns d x k \<longleftrightarrow> p dvd k" using bounded_exact_period[OF hd, of x] unfolding returns_def by blast
  show ?thesis by (simp only: test[rule_format] gcd_greatest_iff)
qed

lemma return_gcd_index_divides:
  assumes div: "m dvd n"
  shows "return_gcd m dvd return_gcd n"
proof -
  obtain k where eq: "n=m*k" using div by (elim dvdE)
  have ret: "returns (return_gcd m) (0,1) m" by (simp only: return_gcd_test dvd_refl)
  have "returns (return_gcd m) (0,1) (m*k)" unfolding returns_def by (rule return_multiple[OF ret[unfolded returns_def]])
  then show ?thesis by (simp only: eq return_gcd_test)
qed

lemma return_gcd_strong: "return_gcd (gcd m n)=gcd (return_gcd m) (return_gcd n)"
proof (rule dvd_antisym)
  show "return_gcd (gcd m n) dvd gcd (return_gcd m) (return_gcd n)"
    by (rule gcd_greatest; rule return_gcd_index_divides; simp)
  let ?d="gcd (return_gcd m) (return_gcd n)"
  show "?d dvd return_gcd (gcd m n)"
  proof (cases "0<?d")
    case True
    have "returns ?d (0,1) m \<and> returns ?d (0,1) n" by (simp only: return_gcd_test; simp)
    then show ?thesis using seed_return_gcd[OF True, of "(0,1)" m n] return_gcd_test by blast
  next
    case False
    have zero: "return_gcd k=0 \<Longrightarrow> k=0" for k using return_gcd_positive[of k] by arith
    have "?d=0" using False by simp
    then have "m=0" "n=0" using zero by auto
    then show ?thesis by simp
  qed
qed

lemma odd_return_gcd: "return_gcd (Suc (2*k))=(if 3 dvd Suc (2*k) then 2 else 1)"
proof -
  let ?n="Suc (2*k)"
  let ?g="return_gcd ?n"
  have pos: "0<?g" by (rule return_gcd_positive) simp
  have factor: "?g dvd fib ?n" by (simp add: return_gcd_def)
  have ret: "returns ?g (0,1) ?n" by (simp only: return_gcd_test; simp)
  have dbl: "returns ?g (0,1) (?n*2)" unfolding returns_def by (rule return_multiple[OF ret[unfolded returns_def]])
  have bound: "?g\<le>2" by (rule dvd_imp_le[OF odd_hit_double_obstruction[OF factor dbl]]) simp
  have two: "2 dvd ?g \<longleftrightarrow> 3 dvd ?n" using pisano_two[unfolded exact_period_def] by (simp only: return_gcd_test; blast)
  show ?thesis
  proof (cases "3 dvd ?n")
    case True
    then have "2 dvd ?g" using two by blast
    then have "2\<le>?g" using dvd_imp_le[OF _ pos] by blast
    then show ?thesis using bound True by simp
  next
    case False
    then have "?g\<noteq>2" using two by auto
    then show ?thesis using False pos bound by (simp only: if_False; arith)
  qed
qed

lemma divisor_cover_period_test:
  fixes cut :: "nat \<Rightarrow> bool"
  assumes hd: "0<d" and hp: "0<p"
    and small: "\<And>k. cut k \<Longrightarrow> 0<k \<and> k<p"
    and cover: "\<And>r. r dvd p \<Longrightarrow> r<p \<Longrightarrow> \<exists>k. cut k \<and> r dvd k"
  shows "exact_period d x p \<longleftrightarrow> returns d x p \<and> (\<forall>k. cut k \<longrightarrow> \<not>returns d x k)"
proof
  assume per: "exact_period d x p"
  have test: "returns d x k \<longleftrightarrow> p dvd k" for k using per unfolding exact_period_def by blast
  show "returns d x p \<and> (\<forall>k. cut k \<longrightarrow> \<not>returns d x k)"
    using small dvd_imp_le by (simp only: test; fastforce)
next
  assume h: "returns d x p \<and> (\<forall>k. cut k \<longrightarrow> \<not>returns d x k)"
  obtain r where hr: "0<r" and test: "\<forall>k. returns d x k \<longleftrightarrow> r dvd k"
    using bounded_exact_period[OF hd, of x] unfolding returns_def by blast
  have fac: "r dvd p" using h test by blast
  have "r\<le>p" by (rule dvd_imp_le[OF fac hp])
  moreover have "\<not>r<p" using cover[OF fac] test h by blast
  ultimately have "r=p" by arith
  then show "exact_period d x p" using hr test unfolding exact_period_def by blast
qed

lemma inverse_prime_divisor:
  assumes hs: "1<(s::nat)"
  shows "\<exists>t. prime_factor t \<and> t dvd s"
proof -
  let ?P="\<lambda>k. 1<k \<and> k dvd s"
  let ?t="Least ?P"
  have "?P s" using hs by simp
  then have good: "?P ?t" by (rule LeastI)
  have prime: "prime_factor ?t"
  proof (unfold prime_factor_def, intro conjI allI impI)
    show "1<?t" using good by blast
    fix k assume div: "k dvd ?t"
    have pos: "0<k" using div good by (cases k) auto
    have bound: "k\<le>?t" by (rule dvd_imp_le[OF div]) (use good in arith)
    have "1<k \<Longrightarrow> ?t\<le>k" by (rule Least_le) (use div good in \<open>blast intro: dvd_trans\<close>)
    with bound pos show "k=1 \<or> k=?t" by arith
  qed
  show ?thesis using prime good by blast
qed

lemma prime_index_period_test:
  assumes hd: "0<d" and hp: "0<p"
  shows "exact_period d x p \<longleftrightarrow> returns d x p \<and> (\<forall>k t. prime_factor t \<longrightarrow> p=k*t \<longrightarrow> \<not>returns d x k)"
proof -
  let ?cut="\<lambda>k. \<exists>t. prime_factor t \<and> p=k*t"
  have small: "0<k \<and> k<p" if "?cut k" for k
  proof -
    from that obtain t where pr: "prime_factor t" and eq: "p=k*t" by blast
    have gt: "1<t" using pr unfolding prime_factor_def by blast
    have pos: "0<k" using eq hp by (cases k) auto
    have "k*1<k*t" using pos gt by simp
    then show ?thesis using eq pos by simp
  qed
  have cover: "\<exists>k. ?cut k \<and> r dvd k" if "r dvd p" "r<p" for r
  proof -
    from that(1) obtain s where eq: "p=r*s" by (elim dvdE)
    have gt: "1<s" using eq that(2) by (cases s) auto
    obtain t where pr: "prime_factor t" and ts: "t dvd s" using inverse_prime_divisor[OF gt] by blast
    from ts obtain w where fac: "s=t*w" by (elim dvdE)
    have "p=r*w*t" by (simp add: eq fac mult_ac)
    then show ?thesis using pr by (rule_tac x="r*w" in exI; auto)
  qed
  show ?thesis by (simp only: divisor_cover_period_test[OF hd hp small cover]; blast)
qed

lemma inverse_period_sieve:
  assumes hd: "0<d" and hp: "0<p"
  shows "exact_period d (0,1) p \<longleftrightarrow> d dvd return_gcd p \<and> (\<forall>k t. prime_factor t \<longrightarrow> p=k*t \<longrightarrow> \<not>d dvd return_gcd k)"
  by (simp only: prime_index_period_test[OF hd hp] return_gcd_test)

lemma period_modulus_interval:
  assumes per: "exact_period a (0,1) p" and ab: "a dvd b" and upper: "b dvd return_gcd p"
  shows "exact_period b (0,1) p"
  by (simp only: period_retained_iff[OF ab per] return_gcd_test upper)

lemma maximal_period_modulus:
  assumes per: "exact_period d (0,1) p"
  shows "d dvd return_gcd p \<and> exact_period (return_gcd p) (0,1) p"
proof -
  have hit: "returns d (0,1) p" using per unfolding exact_period_def by simp
  then have fac: "d dvd return_gcd p" by (simp only: return_gcd_test)
  show ?thesis by (rule conjI[OF fac period_modulus_interval[OF per fac dvd_refl]])
qed

lemma realizable_period_test:
  assumes hp: "0<p"
  shows "(\<exists>d. 0<d \<and> exact_period d (0,1) p) \<longleftrightarrow>
    (\<forall>k t. prime_factor t \<longrightarrow> p=k*t \<longrightarrow> return_gcd k\<noteq>return_gcd p)"
proof -
  have pos: "0<return_gcd p" by (rule return_gcd_positive[OF hp])
  note crit=inverse_period_sieve[OF pos hp]
  show ?thesis
  proof
    assume "\<exists>d. 0<d \<and> exact_period d (0,1) p"
    then have "exact_period (return_gcd p) (0,1) p" using maximal_period_modulus by blast
    then have no: "\<not>return_gcd p dvd return_gcd k" if "prime_factor t" "p=k*t" for k t using crit that by blast
    show "\<forall>k t. prime_factor t \<longrightarrow> p=k*t \<longrightarrow> return_gcd k\<noteq>return_gcd p" using no by (metis dvd_refl)
  next
    assume diff: "\<forall>k t. prime_factor t \<longrightarrow> p=k*t \<longrightarrow> return_gcd k\<noteq>return_gcd p"
    have strict: "\<not>return_gcd p dvd return_gcd k" if "prime_factor t" "p=k*t" for k t
    proof -
      have "k dvd p" using that(2) by simp
      then have "return_gcd k dvd return_gcd p" by (rule return_gcd_index_divides)
      then show ?thesis using diff that dvd_antisym by blast
    qed
    have all: "\<forall>k t. prime_factor t \<longrightarrow> p=k*t \<longrightarrow> \<not>return_gcd p dvd return_gcd k"
      using strict by blast
    have "exact_period (return_gcd p) (0,1) p" using crit all dvd_refl[of "return_gcd p"] by blast
    then show "\<exists>d. 0<d \<and> exact_period d (0,1) p" using pos by blast
  qed
qed

lemma period_24_seed_test:
  assumes hd: "0<d"
  shows "exact_period d x 24 \<longleftrightarrow> returns d x 24 \<and> \<not>returns d x 12 \<and> \<not>returns d x 8"
proof -
  let ?cut="\<lambda>k::nat. k=12 \<or> k=8"
  have small: "?cut k \<Longrightarrow> 0<k \<and> k<24" for k by arith
  have cert: "list_all (\<lambda>r::nat. r dvd 24 \<longrightarrow> r dvd 12 \<or> r dvd 8) [0..<24]" by code_simp
  have cover: "\<exists>k. ?cut k \<and> r dvd k" if "r dvd 24" "r<24" for r
    using cert[unfolded list_all_iff] that by auto
  show ?thesis by (simp only: divisor_cover_period_test[OF hd _ small cover]; auto)
qed

lemma period_24_divisors:
  assumes hd: "0<d"
  shows "exact_period d (0,1) 24 \<longleftrightarrow> d dvd 144 \<and> \<not>d dvd 8 \<and> \<not>d dvd 3"
proof -
  have vals: "return_gcd 12=8 \<and> return_gcd 8=3" by code_simp
  show ?thesis by (simp only: period_24_seed_test[OF hd] return_gcd_test delayed_doubling_certificate[THEN conjunct1]
    vals[THEN conjunct1] vals[THEN conjunct2])
qed

lemma period_24_classification:
  assumes hd: "0<d"
  shows "exact_period d (0,1) 24 \<longleftrightarrow> d\<in>set [6,9,12,16,18,24,36,48,72,144]"
proof -
  let ?keep="\<lambda>i::nat. i dvd 144 \<and> \<not>i dvd 8 \<and> \<not>i dvd 3"
  have table: "filter ?keep [1..<145]=[6,9,12,16,18,24,36,48,72,144]" by code_simp
  have bound: "d dvd 144 \<Longrightarrow> d\<le>144" by (rule dvd_imp_le) simp_all
  show ?thesis using bound hd by (simp only: period_24_divisors[OF hd] table[symmetric] set_filter;
    auto)
qed

lemma odd_period_pairs:
  assumes hd: "0<d"
  shows "exact_period d (0,1) (Suc (2*k)) \<longleftrightarrow> (d=1 \<and> k=0) \<or> (d=2 \<and> k=1)"
proof -
  have one: "exact_period 1 (0,1) 1" by (simp only: seed_period_one_iff; simp)
  show ?thesis
  proof
    assume per: "exact_period d (0,1) (Suc (2*k))"
    have fac: "d dvd return_gcd (Suc (2*k))" using maximal_period_modulus[OF per] by blast
    have bound: "d\<le>return_gcd (Suc (2*k))" by (rule dvd_imp_le[OF fac return_gcd_positive]) simp
    have cases: "d=1 \<or> d=2" using hd bound by (auto simp only: odd_return_gcd split: if_splits; arith)
    show "(d=1 \<and> k=0) \<or> (d=2 \<and> k=1)"
    proof (cases "d=1")
      case True
      have "Suc (2*k)=1" using exact_period_unique[OF per] True one by blast
      then show ?thesis using True by arith
    next
      case False
      then have two: "d=2" using cases by blast
      have "Suc (2*k)=3" using exact_period_unique[OF per] two pisano_two by blast
      then show ?thesis using two by arith
    qed
  next
    assume "(d=1 \<and> k=0) \<or> (d=2 \<and> k=1)"
    then show "exact_period d (0,1) (Suc (2*k))" using one pisano_two by auto
  qed
qed

lemma half_fib_le: "fib n\<le>fib (Suc n)"
  by (cases n) (simp_all add: fib_step fib_def advance_def)

lemma half_seed_state: "orbit advance x n=seed_action x (fib (Suc n)-fib n,fib n)"
proof -
  have basis: "orbit advance (1,0) n=(fib (Suc n)-fib n,fib n)"
  proof (cases n)
    case 0 then show ?thesis by (simp add: fib_def advance_def)
  next
    case (Suc m)
    have eq: "orbit advance (1,0) (1+m)=orbit advance (0,1) m"
      by (simp only: orbit_add; simp add: advance_def)
    have step: "Suc m=1+m" by simp
    show ?thesis by (simp only: Suc fib_step; subst step; simp only: eq fib_pair; simp)
  qed
  have id: "seed_action x (1,0)=x" by (simp add: seed_action_def)
  show ?thesis using seed_superposition[of x "(1,0)" n] by (simp only: id basis)
qed

lemma lucas_half_trace: "fst (orbit advance (2,1) n)=2*fib (Suc n)-fib n"
  using half_fib_le[of n] by (simp only: half_seed_state seed_action_def fst_conv snd_conv; arith)

lemma doubling_coordinates:
  "fib (2*n)=fib n*fst (orbit advance (2,1) n) \<and> fib (Suc (2*n))=fib (Suc n)^2+fib n^2"
proof -
  let ?a="fib n" and ?b="fib (Suc n)"
  obtain c where more: "?b=?a+c" using half_fib_le[of n] by (auto simp: le_iff_add)
  have idx: "2*n=n+n" by simp
  have eq: "(fib (2*n),fib (Suc (2*n)))=seed_action (?a,?b) (?b-?a,?a)"
    using fib_pair[of "n+n", symmetric] by (simp only: idx orbit_add fib_pair[of n] half_seed_state[of "(?a,?b)"])
  have left: "fib (2*n)=?a*(?b-?a)+?b*?a" and right: "fib (Suc (2*n))=?b*(?b-?a)+(?a+?b)*?a"
    using eq unfolding seed_action_def by simp_all
  have val: "2*?b-?a=?a+2*c" using more by arith
  show ?thesis by (simp only: lucas_half_trace val left right more; simp add: power2_eq_square algebra_simps)
qed

lemma half_coprime: "gcd (fib n) (fib (Suc n))=1"
  proof (induction n)
  case 0 then show ?case by (simp add: fib_def advance_def)
next
  case (Suc n)
  have "gcd (fib (Suc n)) (fib n+fib (Suc n))=gcd (fib n) (fib (Suc n))"
    by (subst gcd.commute; simp only: gcd_add1)
  then show ?case using Suc.IH by (simp only: fib_step)
qed

lemma half_even_factor:
  fixes a b :: nat
  assumes ab: "a\<le>b" and cass: "b^2=a*(a+b)+1"
  shows "gcd (2*b-a) (b+2*a)=1"
proof -
  let ?g="gcd (2*b-a) (b+2*a)"
  obtain c where more: "b=a+c" using ab by (auto simp: le_iff_add)
  have v: "2*b-a=a+2*c" using more by arith
  have eq: "(b-a)*(b+2*a)=a*(2*b-a)+1" using cass
    by (simp only: v more; simp add: power2_eq_square algebra_simps; linarith)
  have x: "?g dvd a*(2*b-a)" by simp
  have y: "?g dvd (b-a)*(b+2*a)" by simp
  have "?g dvd 1" using y x by (simp only: eq dvd_add_right_iff)
  then show ?thesis by simp
qed

lemma return_gcd_four_mul: "return_gcd (2*(2*k))=fib (2*k)"
proof -
  let ?n="2*k" and ?a="fib (2*k)" and ?b="fib (Suc (2*k))"
  have cass: "?b^2=?a*(?a+?b)+1" using cassini_even_odd[of k] by (simp only: fib_step; blast)
  have eq: "?b^2+?a^2-1=?a*(?b+2*?a)" using cass by (simp add: power2_eq_square algebra_simps; arith)
  show ?thesis by (simp only: return_gcd_def doubling_coordinates[of ?n, THEN conjunct1]
    doubling_coordinates[of ?n, THEN conjunct2] lucas_half_trace eq gcd_mult_distrib_nat[symmetric]
    half_even_factor[OF half_fib_le cass] mult_1_right)
qed

lemma return_gcd_four_plus_two: "return_gcd (2*Suc (2*k))=fst (orbit advance (2,1) (Suc (2*k)))"
proof -
  let ?n="Suc (2*k)" and ?a="fib (Suc (2*k))" and ?b="fib (Suc (Suc (2*k)))"
  have cass: "?a*(?a+?b)=?b^2+1" using cassini_even_odd[of k, THEN conjunct2] by (simp only: fib_step[of ?n])
  obtain c where more: "?b=?a+c" using half_fib_le[of ?n] by (auto simp: le_iff_add)
  have v: "2*?b-?a=?a+2*c" using more by arith
  have eq: "?b^2+?a^2-1=?b*(2*?b-?a)" using cass
    by (simp only: v more; simp add: power2_eq_square algebra_simps; arith)
  have common: "gcd (?a*l) (?b*l)=l" for l
    using gcd_mult_distrib_nat[of l ?a ?b] by (simp add: half_coprime mult.commute)
  show ?thesis by (simp only: return_gcd_def doubling_coordinates[of ?n, THEN conjunct1]
    doubling_coordinates[of ?n, THEN conjunct2] lucas_half_trace eq common)
qed

definition half_return_factor where
  "half_return_factor n=(if n mod 2=1 then (if 3 dvd n then 2 else 1)
     else if (n div 2) mod 2=0 then fib (n div 2) else fst (orbit advance (2,1) (n div 2)))"

lemma return_gcd_closed_form: "return_gcd n=half_return_factor n"
proof (cases "n mod 2=1")
  case True
  have eq: "n=Suc (2*(n div 2))" using True by presburger
  have got: "return_gcd n=(if 3 dvd n then 2 else 1)" using odd_return_gcd[of "n div 2"] by (simp only: eq[symmetric])
  show ?thesis using got True by (simp only: half_return_factor_def; simp)
next
  case False note even=False
  show ?thesis
  proof (cases "(n div 2) mod 2=0")
    case True
    have eq: "2*(2*(n div 4))=n" and h: "2*(n div 4)=n div 2" using False True by presburger+
    have val: "return_gcd n=fib (n div 2)" using return_gcd_four_mul[of "n div 4"] by (simp only: eq; simp only: h)
    show ?thesis by (simp only: half_return_factor_def if_not_P[OF even] if_P[OF True] val)
  next
    case h: False
    have eq: "2*Suc (2*(n div 4))=n" and half: "Suc (2*(n div 4))=n div 2" using even h by presburger+
    have val: "return_gcd n=fst (orbit advance (2,1) (n div 2))" using return_gcd_four_plus_two[of "n div 4"] by (simp only: eq; simp only: half)
    show ?thesis by (simp only: half_return_factor_def if_not_P[OF even] if_not_P[OF h] val)
  qed
qed

lemma half_index_return_test: "returns d (0,1) n \<longleftrightarrow> d dvd half_return_factor n"
  by (simp only: return_gcd_test return_gcd_closed_form)

lemma first_half_period_test:
  assumes hd: "0<d" and hn: "0<n" and hit: "returns d x (2*n)"
    and miss: "\<And>r. 0<r \<Longrightarrow> r\<le>n \<Longrightarrow> \<not>returns d x r"
  shows "exact_period d x (2*n)"
proof -
  obtain r where pos: "0<r" and test: "\<forall>j. returns d x j \<longleftrightarrow> r dvd j"
    using bounded_exact_period[OF hd, of x] unfolding returns_def by blast
  have "r dvd 2*n" using test hit by blast
  then obtain q where eq: "2*n=r*q" by (elim dvdE)
  have same: "r=2*n"
  proof (rule ccontr)
    assume ne: "r\<noteq>2*n"
    have nz: "q\<noteq>0" using eq hn by (intro notI; simp_all)
    have nu: "q\<noteq>1" using eq ne by (intro notI; simp_all)
    have "2\<le>q" using nz nu by arith
    then have "r*2\<le>r*q" by simp
    then have bound: "r\<le>n" using eq by arith
    have ret: "returns d x r" using test[rule_format, of r] by simp
    show False using miss[OF pos bound] ret by contradiction
  qed
  show ?thesis by (simp only: same[symmetric] exact_period_def pos test simp_thms)
qed

lemma half_fib_mono: "i\<le>j \<Longrightarrow> fib i\<le>fib j"
  by (induction j; auto simp: le_Suc_eq intro: order_trans[OF _ half_fib_le])

lemma half_fib_divides: "returns d (0,1) r \<Longrightarrow> d dvd fib r"
  by (simp only: return_gcd_test return_gcd_def; blast intro: dvd_trans gcd_dvd1)

lemma fibonacci_half_exact_period:
  assumes hk: "2\<le>k"
  shows "exact_period (fib (2*k)) (0,1) (2*(2*k))"
proof -
  let ?n="2*k"
  have "\<exists>m. ?n=Suc (Suc (Suc (Suc m)))" by (rule exI[of _ "?n-4"]) (use hk in arith)
  then obtain m where eq: "?n=Suc (Suc (Suc (Suc m)))" by blast
  let ?h="Suc (Suc (Suc m))"
  have prev: "2\<le>fib ?h"
  proof -
    have "fib 3\<le>fib ?h" by (rule half_fib_mono) arith
    then show ?thesis by (simp add: fib_def advance_def numeral_eq_Suc)
  qed
  have strict: "fib ?h<fib ?n" using delay_fib_pos[of "Suc m"] by (simp only: eq fib_step[of "Suc (Suc m)"]; arith)
  have hit: "returns (fib ?n) (0,1) (2*?n)" by (simp only: return_gcd_test return_gcd_four_mul dvd_refl)
  show ?thesis
  proof (rule first_half_period_test[OF _ _ hit])
    show "0<fib ?n" using strict by arith
    show "0<?n" using hk by arith
    fix r assume hr: "0<r" and le: "r\<le>?n"
    show "\<not>returns (fib ?n) (0,1) r"
    proof
      assume ret: "returns (fib ?n) (0,1) r"
      have pos: "0<fib r" using hr delay_fib_pos by (cases r) auto
      have ge: "fib ?n\<le>fib r" by (rule dvd_imp_le[OF half_fib_divides[OF ret] pos])
      have same: "r=?n" using ge strict half_fib_mono[of r ?h] le eq by arith
      have fac: "fib ?n dvd fib (Suc ?n)-1" using ret by (simp only: same return_gcd_test return_gcd_def; blast intro: dvd_trans gcd_dvd2)
      have rec: "fib (Suc ?n)-1=fib ?n+(fib ?h-1)" using prev by (simp only: eq fib_step[of ?h]; arith)
      have dv: "fib ?n dvd fib ?h-1" using fac by (simp only: rec dvd_add_right_iff dvd_refl)
      have "fib ?n\<le>fib ?h-1" by (rule dvd_imp_le[OF dv]) (use prev in arith)
      with strict show False by arith
    qed
  qed
qed

lemma lucas_half_exact_period:
  assumes hk: "1\<le>k"
  shows "exact_period (fst (orbit advance (2,1) (Suc (2*k)))) (0,1) (2*Suc (2*k))"
proof -
  let ?n="Suc (2*k)" and ?d="fst (orbit advance (2,1) (Suc (2*k)))"
  have pos: "0<fib (2*k)" using hk delay_fib_pos by (cases "2*k") auto
  have grow: "fib ?n<fib (Suc ?n)" using pos by (simp only: fib_step[of "2*k"]; arith)
  have big: "fib ?n<?d" using grow by (simp only: lucas_half_trace; arith)
  have hit: "returns ?d (0,1) (2*?n)" by (simp only: return_gcd_test return_gcd_four_plus_two dvd_refl)
  show ?thesis
  proof (rule first_half_period_test[OF _ _ hit])
    show "0<?d" using big by arith
    show "0<?n" by simp
    fix r assume hr: "0<r" and le: "r\<le>?n"
    have positive: "0<fib r" using hr delay_fib_pos by (cases r) auto
    have upper: "fib r\<le>fib ?n" by (rule half_fib_mono[OF le])
    show "\<not>returns ?d (0,1) r" using dvd_imp_le[OF _ positive] half_fib_divides[of ?d r] big upper by fastforce
  qed
qed

lemma fibonacci_period_spectrum:
  "(\<exists>d. 0<d \<and> exact_period d (0,1) p) \<longleftrightarrow> p=1 \<or> p=3 \<or> (6\<le>p \<and> 2 dvd p)"
proof -
  have one: "exact_period 1 (0,1) 1" by (simp only: seed_period_one_iff; simp)
  show ?thesis
  proof
    assume "\<exists>d. 0<d \<and> exact_period d (0,1) p"
    then obtain d where hd: "0<d" and per: "exact_period d (0,1) p" by blast
    have hp: "0<p" using per unfolding exact_period_def by blast
    show "p=1 \<or> p=3 \<or> (6\<le>p \<and> 2 dvd p)"
    proof (cases "2 dvd p")
      case False
      have eq: "p=Suc (2*(p div 2))" using False by presburger
      have "exact_period d (0,1) (Suc (2*(p div 2)))" using eq per by metis
      then show ?thesis using odd_period_pairs[OF hd, of "p div 2"] eq by arith
    next
      case True
      have unit: "return_gcd p=1 \<Longrightarrow> p=1"
      proof -
        assume h: "return_gcd p=1"
        have "d dvd return_gcd p" using maximal_period_modulus[OF per] by blast
        then have "d=1" using h by simp
        with one per show "p=1" by (metis exact_period_unique)
      qed
      have a: "return_gcd 2=1" and b: "return_gcd 4=1" by code_simp+
      have "p\<noteq>2" "p\<noteq>4" using unit a b by auto
      then show ?thesis using True hp by presburger
    qed
  next
    assume "p=1 \<or> p=3 \<or> (6\<le>p \<and> 2 dvd p)"
    then consider "p=1" | "p=3" | (even) "6\<le>p" "2 dvd p" by blast
    then show "\<exists>d. 0<d \<and> exact_period d (0,1) p"
    proof cases
      case 1 then show ?thesis using one by (rule_tac x=1 in exI; simp)
    next
      case 2 then show ?thesis using pisano_two by (rule_tac x=2 in exI; simp)
    next
      case even
      let ?k="p div 4"
      show ?thesis
      proof (cases "p mod 4=0")
        case True
        have eq: "2*(2*?k)=p" and hk: "2\<le>?k" using even True by presburger+
        have pos: "0<fib (2*?k)" using hk delay_fib_pos by (cases "2*?k") auto
        show ?thesis using fibonacci_half_exact_period[OF hk] pos by (simp only: eq; blast)
      next
        case False
        have eq: "2*Suc (2*?k)=p" and hk: "1\<le>?k" using even False by presburger+
        have pos: "0<return_gcd (2*Suc (2*?k))" by (rule return_gcd_positive) simp
        have positive: "0<fst (orbit advance (2,1) (Suc (2*?k)))" using pos by (simp only: return_gcd_four_plus_two)
        have per: "exact_period (fst (orbit advance (2,1) (Suc (2*?k)))) (0,1) p" using lucas_half_exact_period[OF hk] by (simp only: eq)
        show ?thesis using positive per by blast
      qed
    qed
  qed
qed

lemma lucas_return_off_four:
  assumes hd: "0<d" and off: "\<not>4 dvd n"
  shows "returns d (2,1) n \<longleftrightarrow> returns d (0,1) n"
proof
  assume hit: "returns d (2,1) n"
  have miss: "\<not>5 dvd d"
  proof
    assume "5 dvd d"
    then have "returns 5 (2,1) n" by (rule return_project[OF _ hit])
    then show False using lucas_period_five off unfolding exact_period_def by blast
  qed
  have "gcd d 5=1 \<or> gcd d 5=5" using prime_factor_five gcd_dvd2[of d 5] unfolding prime_factor_def by blast
  then have "coprime d 5" using miss gcd_dvd1[of d 5] by (auto simp only: coprime_iff_gcd_eq_1)
  then show "returns d (0,1) n" using lucas_return_coprime_five[OF hd] hit by blast
next
  assume "returns d (0,1) n" then show "returns d (2,1) n" using fib_return_universal by blast
qed

lemma lucas_four_step_coordinates:
  "orbit advance (2,1) (4*k)=(2+5*fib (2*k)*fib (2*k),1+5*fib (2*k)*fib (Suc (2*k)))"
proof (induction k)
  case 0 then show ?case by (simp add: fib_def)
next
  case (Suc k)
  let ?a="fib (2*k)" and ?b="fib (Suc (2*k))"
  have cass: "?b^2=?a*(?a+?b)+1" using cassini_even_odd[of k, THEN conjunct1] by (simp only: fib_step)
  have four: "4*Suc k=4*k+4" and two: "2*Suc k=Suc (Suc (2*k))" by simp_all
  have step: "orbit advance (x,y) 4=(2*x+3*y,3*x+5*y)" for x y
    by (simp add: numeral_eq_Suc advance_def algebra_simps)
  show ?case using cass by (simp only: four orbit_add Suc.IH step two fib_step;
    simp add: power2_eq_square algebra_simps; linarith)
qed

lemma lucas_return_at_four: "returns d (2,1) (4*k) \<longleftrightarrow> d dvd 5*fib (2*k)"
proof -
  let ?a="fib (2*k)" and ?b="fib (Suc (2*k))"
  have gap: "(c+z) mod d=c mod d \<longleftrightarrow> d dvd z" for c z
    by (subst mod_eq_dvd_iff_nat; simp)
  have common: "gcd (5*?a*?a) (5*?a*?b)=5*?a"
    by (simp only: gcd_mult_distrib_nat[symmetric] half_coprime mult_1_right)
  show ?thesis by (simp only: returns_coords lucas_four_step_coordinates fst_conv snd_conv gap
    gcd_greatest_iff[symmetric] common)
qed

definition lucas_return_factor where "lucas_return_factor n=(if 4 dvd n then 5*return_gcd n else return_gcd n)"

lemma lucas_return_factor_test:
  assumes hd: "0<d"
  shows "returns d (2,1) n \<longleftrightarrow> d dvd lucas_return_factor n"
proof (cases "4 dvd n")
  case True
  then obtain k where eq: "n=4*k" by (elim dvdE)
  have g: "return_gcd n=fib (2*k)" using return_gcd_four_mul[of k] by (simp only: eq; simp add: mult.assoc[symmetric])
  have val: "lucas_return_factor n=5*fib (2*k)" by (simp only: lucas_return_factor_def if_P[OF True] g)
  show ?thesis by (simp only: val; simp only: eq lucas_return_at_four)
next
  case False show ?thesis by (simp only: lucas_return_factor_def if_not_P[OF False]
    lucas_return_off_four[OF hd False] return_gcd_test)
qed

lemma lucas_fivefold_return_iff:
  assumes ha: "0<a"
  shows "returns (5*a) (2,1) n \<longleftrightarrow> 4 dvd n \<and> returns a (0,1) n"
proof (cases "4 dvd n")
  case True
  have pos: "0<5*a" using ha by simp
  show ?thesis by (simp only: lucas_return_factor_test[OF pos] lucas_return_factor_def if_P[OF True] return_gcd_test True; simp)
next
  case False
  have miss: "\<not>returns (5*a) (2,1) n"
  proof
    assume hit: "returns (5*a) (2,1) n"
    have "returns 5 (2,1) n" by (rule return_project[OF _ hit]) simp
    then show False using lucas_period_five False unfolding exact_period_def by blast
  qed
  show ?thesis using miss False by simp
qed

lemma lucas_fivefold_period_formula:
  assumes ha: "0<a" and per: "exact_period a (0,1) p"
  shows "exact_period (5*a) (2,1) (lcm 4 p)"
proof -
  have test: "returns a (0,1) n \<longleftrightarrow> p dvd n" for n using per unfolding exact_period_def by blast
  have pos: "0<p" using per unfolding exact_period_def by blast
  have lc: "0<lcm 4 p" by (rule lcm_pos_nat[OF _ pos]) simp
  show ?thesis by (simp only: exact_period_def lucas_fivefold_return_iff[OF ha] test lcm_least_iff lc; simp)
qed

lemma lucas_period_off_four:
  assumes hd: "0<d" and off: "\<not>4 dvd p"
  shows "exact_period d (2,1) p \<longleftrightarrow> exact_period d (0,1) p"
proof -
  obtain q where fibp: "exact_period d (0,1) q" using bounded_exact_period[OF hd, of "(0,1)"]
    unfolding exact_period_def returns_def by blast
  obtain r where lucp: "exact_period d (2,1) r" using bounded_exact_period[OF hd, of "(2,1)"]
    unfolding exact_period_def returns_def by blast
  have div: "r dvd q" by (rule seed_period_divides_pisano[OF fibp lucp])
  have same: "q=r" if miss: "\<not>4 dvd r"
  proof -
    have hit: "returns d (2,1) r" using lucp unfolding exact_period_def by simp
    have "returns d (0,1) r" using hit lucas_return_off_four[OF hd miss] by blast
    then have "q dvd r" using fibp unfolding exact_period_def by blast
    then show ?thesis using div by (rule dvd_antisym)
  qed
  show ?thesis
  proof
    assume "exact_period d (2,1) p"
    then have eq: "r=p" using exact_period_unique[OF lucp] by blast
    show "exact_period d (0,1) p" using same off eq fibp by blast
  next
    assume "exact_period d (0,1) p"
    then have eq: "q=p" using exact_period_unique[OF fibp] by blast
    have "\<not>4 dvd r" using eq off div dvd_trans by blast
    then show "exact_period d (2,1) p" using same eq lucp by blast
  qed
qed

lemma lucas_inverse_period_sieve:
  assumes hd: "0<d" and hp: "0<p"
  shows "exact_period d (2,1) p \<longleftrightarrow> d dvd lucas_return_factor p \<and> (\<forall>k t. prime_factor t \<longrightarrow> p=k*t \<longrightarrow> \<not>d dvd lucas_return_factor k)"
  by (simp only: prime_index_period_test[OF hd hp] lucas_return_factor_test[OF hd])

lemma lucas_fourfold_witness:
  assumes hk: "2\<le>k"
  shows "exact_period (5*fib (2*k)) (2,1) (4*k)"
proof -
  have pos: "0<fib (2*k)" using hk delay_fib_pos by (cases "2*k") auto
  have per: "exact_period (5*fib (2*k)) (2,1) (lcm 4 (2*(2*k)))"
    by (rule lucas_fivefold_period_formula[OF pos fibonacci_half_exact_period[OF hk]])
  have eq: "2*(2*k)=4*k" by simp
  show ?thesis using per by (simp only: eq; simp)
qed

lemma lucas_period_spectrum:
  "(\<exists>d. 0<d \<and> exact_period d (2,1) p) \<longleftrightarrow> p=1 \<or> p=3 \<or> (4\<le>p \<and> 2 dvd p)"
proof (cases "4 dvd p")
  case True then obtain k where eq: "p=4*k" by (elim dvdE)
  show ?thesis
  proof
    assume "\<exists>d. 0<d \<and> exact_period d (2,1) p"
    then have "0<p" unfolding exact_period_def by blast
    then show "p=1 \<or> p=3 \<or> (4\<le>p \<and> 2 dvd p)" using eq by presburger
  next
    assume ok: "p=1 \<or> p=3 \<or> (4\<le>p \<and> 2 dvd p)"
    show "\<exists>d. 0<d \<and> exact_period d (2,1) p"
    proof (cases "k=1")
      case True then have "p=4" using eq by simp
      then show ?thesis using lucas_period_five by (rule_tac x=5 in exI; simp)
    next
      case False then have hk: "2\<le>k" using ok eq by presburger
      have pos: "0<fib (2*k)" using hk delay_fib_pos by (cases "2*k") auto
      show ?thesis using lucas_fourfold_witness[OF hk] eq pos by (rule_tac x="5*fib (2*k)" in exI; simp)
    qed
  qed
next
  case False
  have eq: "(\<exists>d. 0<d \<and> exact_period d (2,1) p) \<longleftrightarrow> (\<exists>d. 0<d \<and> exact_period d (0,1) p)"
    using lucas_period_off_four[OF _ False] by blast
  show ?thesis using eq fibonacci_period_spectrum[of p] False by presburger
qed

lemma lucas_period_24_divisors:
  assumes hd: "0<d"
  shows "exact_period d (2,1) 24 \<longleftrightarrow> d dvd 720 \<and> \<not>d dvd 40 \<and> \<not>d dvd 15"
proof -
  have g: "return_gcd 12=8 \<and> return_gcd 8=3" by code_simp
  have vals: "lucas_return_factor 24=720 \<and> lucas_return_factor 12=40 \<and> lucas_return_factor 8=15"
    using delayed_doubling_certificate g by (simp add: lucas_return_factor_def)
  show ?thesis by (simp only: period_24_seed_test[OF hd] lucas_return_factor_test[OF hd] vals[THEN conjunct1]
    vals[THEN conjunct2, THEN conjunct1] vals[THEN conjunct2, THEN conjunct2])
qed

lemma lucas_period_24_classification:
  assumes hd: "0<d"
  shows "exact_period d (2,1) 24 \<longleftrightarrow> d\<in>set [6,9,12,16,18,24,30,36,45,48,60,72,80,90,120,144,180,240,360,720]"
proof -
  let ?keep="\<lambda>i::nat. i dvd 720 \<and> \<not>i dvd 40 \<and> \<not>i dvd 15"
  let ?small="filter (\<lambda>x::nat. x dvd 720) [1..<27]"
  let ?all="?small @ map (\<lambda>x::nat. 720 div x) ?small"
  have complete: "d\<in>set ?all" if dv: "d dvd 720"
  proof -
    from dv obtain w where eq: "720=d*w" by (elim dvdE)
    have pw: "0<w" using eq by (cases w) auto
    have fw: "w dvd 720" unfolding dvd_def by (rule exI[of _ d]) (use eq in \<open>simp add: mult.commute\<close>)
    show ?thesis
    proof (cases "d<27")
      case True then show ?thesis using hd dv by simp
    next
      case False
      have bw: "w<27"
      proof (rule ccontr)
        assume "\<not>w<27"
        then have lo: "27\<le>w" by arith
        have "27*27\<le>d*w" by (rule mult_mono) (use False lo in auto)
        then show False using eq by arith
      qed
      have member: "w\<in>set ?small" using fw pw bw by simp
      have quot: "720 div w=d" using pw eq by (metis nonzero_mult_div_cancel_right gr_implies_not_zero)
      have "(720 div w)\<in>set ?all" using member by auto
      then show ?thesis by (simp only: quot)
    qed
  qed
  have table: "sort (filter ?keep ?all)=[6,9,12,16,18,24,30,36,45,48,60,72,80,90,120,144,180,240,360,720]"
    by code_simp
  show ?thesis by (simp only: lucas_period_24_divisors[OF hd] table[symmetric] set_sort set_filter; use complete in auto)
qed

definition seed_content :: "coords \<Rightarrow> nat" where "seed_content x=gcd (fst x) (snd x)"

lemma seed_content_orbit: "seed_content (orbit advance x n)=seed_content x"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have "seed_content (advance y)=seed_content y" for y
    unfolding seed_content_def advance_def by (simp only: fst_conv snd_conv; subst gcd.commute; simp only: gcd_add1)
  then show ?case using Suc.IH by simp
qed

definition seed_weight :: "coords \<Rightarrow> nat" where "seed_weight x=gcd (fst x+3*snd x) (5*snd x)"

lemma content_lucas_action: "seed_content (seed_action (2,1) (a,b))=seed_weight (a,b)"
proof -
  have eq: "(2*a+b)+5*b=2*(a+3*b)" by (simp add: algebra_simps)
  have div: "(d dvd (2*a+b) \<and> d dvd (a+3*b)) \<longleftrightarrow> (d dvd (a+3*b) \<and> d dvd 5*b)" for d
  proof -
    have "d dvd (a+3*b) \<Longrightarrow> d dvd (2*a+b)+5*b" by (simp only: eq; meson dvd_mult)
    then show ?thesis by (meson dvd_add_right_iff dvd_add_left_iff)
  qed
  show ?thesis unfolding seed_content_def seed_action_def seed_weight_def
    by (simp; rule dvd_antisym; simp; metis div gcd_dvd1 gcd_dvd2)+
qed

lemma seed_double_odd_identity:
  assumes cass: "v*v=u*(u+v)+1"
  shows "seed_action (seed_action (a,b) (u,v)) (u,v) =
    seed_sum (a,b) (scale_pair (2*u+v) (seed_action (a,b) (u,v)))"
  using arg_cong[OF cass, of "(\<lambda>t. a*t)"] arg_cong[OF cass, of "(\<lambda>t. b*t)"]
  by (simp add: seed_action_def seed_sum_def scale_pair_def algebra_simps; arith)

lemma seed_double_even_identity:
  assumes cass: "u*(u+v)=v*v+1"
  shows "advance (seed_action (seed_action (a,b) (u,v)) (u,v)) =
    seed_sum (advance (a,b)) (scale_pair v (seed_action (seed_action (2,1) (a,b)) (u,v)))"
  using arg_cong[OF cass, of "(\<lambda>t. a*t)"] arg_cong[OF cass, of "(\<lambda>t. b*t)"]
  by (simp add: advance_def seed_action_def seed_sum_def scale_pair_def algebra_simps; arith)

lemma seed_shift_return:
  assumes state: "orbit advance x n=seed_sum x (scale_pair s z)"
  shows "returns d x n \<longleftrightarrow> d dvd s*seed_content z"
proof -
  have cancel: "(c+s*v) mod d=c mod d \<longleftrightarrow> d dvd s*v" for c v
    by (subst mod_eq_dvd_iff_nat; simp)
  show ?thesis by (simp only: returns_coords state seed_sum_def scale_pair_def seed_content_def
    fst_conv snd_conv cancel gcd_mult_distrib_nat gcd_greatest_iff)
qed

lemma seed_return_four_plus_two:
  "returns d x (2*Suc (2*k)) \<longleftrightarrow> d dvd fst (orbit advance (2,1) (Suc (2*k)))*seed_content x"
proof -
  obtain a b where x: "x=(a,b)" by (cases x)
  let ?m="Suc (2*k)" and ?v="fib (Suc (2*k))"
  obtain u where add: "fib (Suc ?m)=u+?v" using half_fib_le[of ?m] by (auto simp: le_iff_add add.commute)
  have diff: "fib (Suc ?m)-?v=u" using add by arith
  have double: "2*?m=?m+?m" by simp
  have cass: "?v*?v=u*(u+?v)+1" using cassini_even_odd[of k, THEN conjunct2]
    by (simp only: fib_step[of ?m] add; simp add: power2_eq_square algebra_simps; arith)
  have trace: "fst (orbit advance (2,1) ?m)=2*u+?v" using add by (simp only: lucas_half_trace; arith)
  have state: "orbit advance (a,b) (2*?m)=seed_sum (a,b) (scale_pair (2*u+?v) (orbit advance (a,b) ?m))"
    by (simp only: double orbit_add half_seed_state diff seed_double_odd_identity[OF cass])
  show ?thesis by (simp only: x trace seed_shift_return[OF state] seed_content_orbit)
qed

lemma seed_return_four_mul:
  "returns d x (2*(2*k)) \<longleftrightarrow> d dvd fib (2*k)*seed_weight x"
proof -
  obtain a b where x: "x=(a,b)" by (cases x)
  let ?m="2*k" and ?v="fib (2*k)"
  obtain u where add: "fib (Suc ?m)=u+?v" using half_fib_le[of ?m] by (auto simp: le_iff_add add.commute)
  have diff: "fib (Suc ?m)-?v=u" using add by arith
  have double: "2*?m=?m+?m" by simp
  have cass: "u*(u+?v)=?v*?v+1" using cassini_even_odd[of k, THEN conjunct1]
    by (simp only: fib_step[of ?m] add; simp add: power2_eq_square algebra_simps; arith)
  have move: "orbit advance (advance y) n=advance (orbit advance y n)" for y n by (rule orbit_commutes) simp
  have state: "orbit advance (advance (a,b)) (2*?m)=seed_sum (advance (a,b))
    (scale_pair ?v (orbit advance (seed_action (2,1) (a,b)) ?m))"
    by (subst move; simp only: double orbit_add half_seed_state diff seed_double_even_identity[OF cass])
  show ?thesis using seed_shift_return[OF state, of d]
    by (simp only: x return_advance_iff seed_content_orbit content_lucas_action)
qed

lemma seed_weight_divides: "seed_weight (a,b) dvd 5*gcd a b"
proof -
  let ?w="seed_weight (a,b)"
  have l: "?w dvd a+3*b" and r: "?w dvd 5*b" by (simp_all add: seed_weight_def)
  have eq: "3*(5*b)+5*a=5*(a+3*b)" by (simp add: algebra_simps)
  have "?w dvd 3*(5*b)+5*a" by (simp only: eq; meson l dvd_mult)
  moreover have "?w dvd 3*(5*b)" by (meson r dvd_mult)
  ultimately have "?w dvd 5*a" by (meson dvd_add_right_iff)
  with r show ?thesis by (simp only: gcd_mult_distrib_nat gcd_greatest_iff)
qed

lemma seed_weight_five_iff: "5 dvd seed_weight (a,b) \<longleftrightarrow> a mod 5=(2*b) mod 5"
proof -
  have sum: "2*b+3*b=5*b" by arith
  have cmp: "(a+3*b) mod 5=(2*b+3*b) mod 5 \<longleftrightarrow> a mod 5=(2*b) mod 5"
    by (rule seed_cancel_mod) simp
  show ?thesis using cmp by (simp only: seed_weight_def fst_conv snd_conv gcd_greatest_iff sum;
    simp add: dvd_eq_mod_eq_0)
qed

lemma primitive_seed_weight:
  assumes cop: "gcd a b=1"
  shows "seed_weight (a,b)=(if a mod 5=(2*b) mod 5 then 5 else 1)"
proof -
  have "seed_weight (a,b) dvd 5" using seed_weight_divides[of a b] by (simp only: cop mult_1_right)
  then have "seed_weight (a,b)=1 \<or> seed_weight (a,b)=5" using prime_factor_five unfolding prime_factor_def by blast
  then show ?thesis by (elim disjE; simp add: seed_weight_five_iff[symmetric])
qed

lemma seed_period_24_divisors:
  assumes "0<d"
  shows "exact_period d x 24 \<longleftrightarrow> d dvd 144*seed_weight x \<and> \<not>d dvd 8*seed_weight x \<and> \<not>d dvd 3*seed_weight x"
proof -
  have vals: "fib 12=144 \<and> fib 6=8 \<and> fib 4=3" by code_simp
  have a: "returns d x 24 \<longleftrightarrow> d dvd fib 12*seed_weight x" using seed_return_four_mul[where d=d and x=x and k=6] by simp
  have b: "returns d x 12 \<longleftrightarrow> d dvd fib 6*seed_weight x" using seed_return_four_mul[where d=d and x=x and k=3] by simp
  have c: "returns d x 8 \<longleftrightarrow> d dvd fib 4*seed_weight x" using seed_return_four_mul[where d=d and x=x and k=2] by simp
  show ?thesis using vals by (simp only: period_24_seed_test[OF assms] a b c; simp)
qed

lemma seed_period_24_largest:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0"
  shows "exact_period (144*seed_weight (a,b)) (a,b) 24 \<and>
    (\<forall>d. 0<d \<longrightarrow> exact_period d (a,b) 24 \<longrightarrow> d\<le>144*seed_weight (a,b))"
proof -
  let ?w="seed_weight (a,b)"
  have pos: "0<?w" using nz by (auto simp: seed_weight_def)
  have big: "0<144*?w" using pos by simp
  have top: "exact_period (144*?w) (a,b) 24"
    using pos by (simp only: seed_period_24_divisors[OF big]; simp)
  show ?thesis using top dvd_imp_le[OF _ big] seed_period_24_divisors by blast
qed

lemma primitive_even_returns:
  assumes cop: "gcd a b=1"
  shows "returns d (a,b) (2*j) \<longleftrightarrow> returns d (if a mod 5=(2*b) mod 5 then (2,1) else (0,1)) (2*j)"
proof (cases "even j")
  case True
  then obtain k where idx: "j=2*k" by (elim evenE)
  have common: "gcd (3::nat) 5=1" by code_simp
  show ?thesis by (cases "a mod 5=(2*b) mod 5"; simp only: idx seed_return_four_mul primitive_seed_weight[OF cop]
    if_True if_False; simp add: seed_weight_def common)
next
  case False
  then obtain k where "j=2*k+1" by (elim oddE)
  then have idx: "j=Suc (2*k)" by simp
  show ?thesis by (cases "a mod 5=(2*b) mod 5"; simp only: idx seed_return_four_plus_two if_True if_False;
    simp add: seed_content_def cop)
qed

lemma fourfold_period_from_even_returns:
  assumes hd: "0<d" and same: "\<And>j. returns d x (2*j) \<longleftrightarrow> returns d y (2*j)"
  shows "exact_period d x (4*k) \<longleftrightarrow> exact_period d y (4*k)"
proof -
  have transfer: "exact_period d v (4*k)" if agree: "\<And>j. returns d u (2*j) \<longleftrightarrow> returns d v (2*j)"
    and old: "exact_period d u (4*k)" for u v
  proof -
    obtain q where pos: "0<q" and test: "\<And>n. returns d v n \<longleftrightarrow> q dvd n"
      using bounded_exact_period[OF hd, of v] unfolding returns_def by blast
    have id: "4*k=2*(2*k)" by simp
    have hit: "returns d u (4*k)" using old unfolding exact_period_def by simp
    have div: "q dvd 4*k" using hit by (simp only: id agree test)
    have "returns d v (2*q)" by (simp only: test; simp)
    then have twice: "4*k dvd 2*q" using old agree unfolding exact_period_def by blast
    obtain s where val: "2*q=4*k*s" using twice unfolding dvd_def by blast
    have index: "q=2*(k*s)" using val by (simp add: ac_simps)
    have "returns d v q" by (simp only: test dvd_refl)
    then have "returns d u q" using agree[of "k*s"] by (simp only: index[symmetric])
    then have full: "4*k dvd q" using old unfolding exact_period_def by blast
    have "q=4*k" using div full by (rule dvd_antisym)
    with pos test show ?thesis unfolding exact_period_def by blast
  qed
  show ?thesis using transfer same by blast
qed

lemma primitive_fourfold_period:
  assumes "0<d" "gcd a b=1"
  shows "exact_period d (a,b) (4*k) \<longleftrightarrow> exact_period d (if a mod 5=(2*b) mod 5 then (2,1) else (0,1)) (4*k)"
  by (rule fourfold_period_from_even_returns[OF assms(1)]; rule primitive_even_returns[OF assms(2)])

definition sampled_period :: "nat \<Rightarrow> coords \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sampled_period d x s q \<longleftrightarrow> 0<q \<and> (\<forall>j. returns d x (s*j) \<longleftrightarrow> q dvd j)"

lemma orbit_stride: "orbit (\<lambda>y. orbit f y s) x j=orbit f x (s*j)"
proof (induction j)
  case 0 show ?case by simp
next
  case (Suc j)
  have idx: "s*Suc j=s*j+s" by simp
  show ?case by (simp only: orbit.simps Suc.IH idx orbit_add)
qed

lemma sampled_return_times:
  assumes per: "exact_period d x p"
  shows "returns d x (s*j) \<longleftrightarrow> (p div gcd p s) dvd j"
  using per seed_scaled_divides[of p s j] unfolding exact_period_def by blast

lemma sampled_period_formula:
  assumes per: "exact_period d x p"
  shows "sampled_period d x s q \<longleftrightarrow> q=p div gcd p s"
proof -
  have pos: "0<p" using per unfolding exact_period_def by blast
  have nz: "0<p div gcd p s" using pos gcd_dvd1[of p s]
    by (metis dvd_mult_div_cancel mult_zero_right not_gr_zero)
  have eq: "(\<forall>j. (p div gcd p s) dvd j \<longleftrightarrow> q dvd j) \<longleftrightarrow> q=p div gcd p s"
    by (meson dvd_antisym dvd_refl)
  show ?thesis using nz by (simp only: sampled_period_def sampled_return_times[OF per] eq; auto)
qed

lemma sampled_period_spectrum:
  assumes per: "exact_period d x p"
  shows "(\<exists>s. 0<s \<and> sampled_period d x s q) \<longleftrightarrow> q dvd p"
proof
  assume "\<exists>s. 0<s \<and> sampled_period d x s q"
  then obtain s where "q=p div gcd p s" using sampled_period_formula[OF per] by blast
  then show "q dvd p" by (metis dvd_triv_right dvd_mult_div_cancel gcd_dvd1)
next
  assume "q dvd p"
  then obtain s where eq: "p=q*s" unfolding dvd_def by blast
  have pos: "0<s" using eq per unfolding exact_period_def by auto
  have g: "gcd p s=s" by (simp add: eq)
  have "sampled_period d x s q" using eq pos by (simp only: sampled_period_formula[OF per] g; simp)
  with pos show "\<exists>s. 0<s \<and> sampled_period d x s q" by blast
qed

definition reference_seed :: "nat \<Rightarrow> nat \<Rightarrow> coords" where
  "reference_seed a b=(if a mod 5=(2*b) mod 5 then (2,1) else (0,1))"

lemma primitive_reference_return:
  assumes hd: "0<d" and cop: "gcd a b=1" and hit: "returns d (reference_seed a b) n"
  shows "returns d (a,b) n"
proof (cases "even n")
  case True
  then obtain j where idx: "n=2*j" by (elim evenE)
  show ?thesis using hit by (simp only: idx primitive_even_returns[OF cop] reference_seed_def)
next
  case False
  then have off: "\<not>4 dvd n" by presburger
  have "returns d (0,1) n" using hit lucas_return_off_four[OF hd off]
    unfolding reference_seed_def by (auto split: if_splits)
  then show ?thesis using fib_return_universal by blast
qed

lemma primitive_period_bounds:
  assumes hd: "0<d" and cop: "gcd a b=1" and per: "exact_period d (a,b) p"
    and ref: "exact_period d (reference_seed a b) q"
  shows "p dvd q \<and> q dvd 2*p"
proof -
  have upper: "p dvd q" using primitive_reference_return[OF hd cop] per ref
    unfolding exact_period_def by (meson dvd_refl)
  have "returns d (a,b) (2*p)" using per unfolding exact_period_def by simp
  then have "returns d (reference_seed a b) (2*p)"
    by (simp only: primitive_even_returns[OF cop] reference_seed_def)
  with upper ref show ?thesis unfolding exact_period_def by blast
qed

lemma primitive_period_dichotomy:
  assumes hd: "0<d" and cop: "gcd a b=1" and per: "exact_period d (a,b) p"
    and ref: "exact_period d (reference_seed a b) q"
  shows "p=q \<or> (q=2*p \<and> p mod 2=1)"
proof -
  have pos: "0<p" using per unfolding exact_period_def by blast
  have bounds: "p dvd q" "q dvd 2*p" using primitive_period_bounds[OF assms] by blast+
  obtain t where eq: "q=p*t" using bounds(1) unfolding dvd_def by blast
  have "t dvd 2" using bounds(2) pos by (simp only: eq; subst (asm) mult.commute[of 2 p]; simp)
  then have "t=1 \<or> t=2" using prime_factor_two unfolding prime_factor_def by blast
  then show ?thesis
  proof
    assume "t=1" with eq show ?thesis by simp
  next
    assume "t=2" with eq have dbl: "q=2*p" by (simp add: mult.commute)
    have "odd p"
    proof
      assume "even p"
      then obtain j where idx: "p=2*j" by (elim evenE)
      have "returns d (a,b) p" using per unfolding exact_period_def by simp
      then have "returns d (reference_seed a b) p"
        by (simp only: idx primitive_even_returns[OF cop] reference_seed_def)
      then have "q dvd p" using ref unfolding exact_period_def by blast
      then have "q\<le>p" by (rule dvd_imp_le[OF _ pos])
      with dbl pos show False by arith
    qed
    with dbl show ?thesis by (simp add: odd_iff_mod_2_eq_one)
  qed
qed

definition midpoint_period :: "nat \<Rightarrow> coords \<Rightarrow> nat \<Rightarrow> nat" where
  "midpoint_period d x q=(if q mod 4=2 \<and> returns d x (q div 2) then q div 2 else q)"

lemma primitive_midpoint_period:
  assumes hd: "0<d" and cop: "gcd a b=1" and ref: "exact_period d (reference_seed a b) q"
  shows "exact_period d (a,b) (midpoint_period d (a,b) q)"
proof -
  obtain p where per: "exact_period d (a,b) p" using bounded_exact_period[OF hd, of "(a,b)"]
    unfolding exact_period_def returns_def by blast
  then have pos: "0<p" unfolding exact_period_def by blast
  consider (full) "p=q" | (half) "q=2*p" "p mod 2=1" using primitive_period_dichotomy[OF hd cop per ref] by blast
  then show ?thesis
  proof cases
    case full
    have miss: "\<not>(q mod 4=2 \<and> returns d (a,b) (q div 2))"
    proof
      assume h: "q mod 4=2 \<and> returns d (a,b) (q div 2)"
      then have div: "p dvd q div 2" using per unfolding exact_period_def by blast
      have "q mod 4=2" using h by blast
      then have "0<q div 2" by arith
      then have "p\<le>q div 2" by (rule dvd_imp_le[OF div])
      with full pos show False by arith
    qed
    show ?thesis using per by (simp only: midpoint_period_def if_not_P[OF miss] full)
  next
    case half
    have two: "q mod 4=2" using half by presburger
    have hit: "returns d (a,b) p" using per unfolding exact_period_def by simp
    have cut: "q div 2=p" by (simp add: half(1))
    have cond: "q mod 4=2 \<and> returns d (a,b) (q div 2)" using cut two hit by simp
    show ?thesis using per by (simp only: midpoint_period_def if_P[OF cond]; simp only: cut)
  qed
qed

lemma normalized_midpoint_period:
  assumes hd: "0<d" and nz: "a\<noteq>0 \<or> b\<noteq>0"
    and ref: "exact_period (d div gcd d (gcd a b)) (reference_seed (a div gcd a b) (b div gcd a b)) q"
  shows "exact_period d (a,b) (midpoint_period d (a,b) q)"
proof -
  let ?g="gcd a b" and ?m="d div gcd d (gcd a b)"
  let ?x="(a div ?g,b div ?g)"
  have pos: "0<?m" using hd gcd_dvd1[of d ?g] by (metis dvd_mult_div_cancel mult_zero_right not_gr_zero)
  have cop: "gcd (a div ?g) (b div ?g)=1" using nz
    by (simp only: coprime_iff_gcd_eq_1[symmetric]; rule div_gcd_coprime; auto)
  have step: "returns d (a,b) (q div 2) \<longleftrightarrow> returns ?m ?x (q div 2)"
    using return_scaled_seed[OF hd, of ?g ?x "q div 2"] by (simp add: scale_pair_def)
  show ?thesis using primitive_midpoint_period[OF pos cop ref]
    by (simp only: exact_period_primitive_seed[OF hd, of a b] midpoint_period_def step)
qed

lemma reference_period_off_four:
  assumes "0<d" "\<not>4 dvd q"
  shows "exact_period d (reference_seed a b) q \<longleftrightarrow> exact_period d (0,1) q"
  using lucas_period_off_four[OF assms] by (simp add: reference_seed_def)

lemma primitive_period_candidates:
  assumes hd: "0<d" and cop: "gcd a b=1" and per: "exact_period d (a,b) p"
    and fibp: "exact_period d (0,1) f" and luc: "exact_period d (2,1) l"
  shows "p=f \<or> p=l \<or> (f=2*p \<and> p mod 2=1)"
proof -
  obtain q where ref: "exact_period d (reference_seed a b) q" using bounded_exact_period[OF hd, of "reference_seed a b"]
    unfolding exact_period_def returns_def by blast
  consider (full) "p=q" | (half) "q=2*p" "p mod 2=1" using primitive_period_dichotomy[OF hd cop per ref] by blast
  then show ?thesis
  proof cases
    case full
    have "q=f \<or> q=l" using ref fibp luc exact_period_unique
      unfolding reference_seed_def by (cases "a mod 5=(2*b) mod 5"; auto)
    with full show ?thesis by blast
  next
    case half
    have off: "\<not>4 dvd q" using half by presburger
    have "exact_period d (0,1) q" using reference_period_off_four[OF hd off] ref by blast
    then have "f=q" by (rule exact_period_unique[OF fibp])
    with half show ?thesis by simp
  qed
qed

lemma primitive_odd_period_test:
  assumes hd: "0<d" and cop: "gcd a b=1" and odd: "r mod 2=1"
  shows "exact_period d (a,b) r \<longleftrightarrow> returns d (a,b) r \<and>
    (exact_period d (0,1) r \<or> exact_period d (0,1) (2*r))"
proof -
  have off: "\<not>4 dvd r" "\<not>4 dvd (2*r)" using odd by presburger+
  show ?thesis
  proof
    assume per: "exact_period d (a,b) r"
    obtain q where ref: "exact_period d (reference_seed a b) q" using bounded_exact_period[OF hd, of "reference_seed a b"]
      unfolding exact_period_def returns_def by blast
    have "q=r \<or> q=2*r" using primitive_period_dichotomy[OF hd cop per ref] by blast
    then have "exact_period d (0,1) r \<or> exact_period d (0,1) (2*r)"
      using ref reference_period_off_four[OF hd off(1)] reference_period_off_four[OF hd off(2)] by blast
    with per show "returns d (a,b) r \<and> (exact_period d (0,1) r \<or> exact_period d (0,1) (2*r))"
      unfolding exact_period_def by simp
  next
    assume h: "returns d (a,b) r \<and> (exact_period d (0,1) r \<or> exact_period d (0,1) (2*r))"
    have hit: "returns d (a,b) r" using h by blast
    consider (same) "exact_period d (0,1) r" | (double) "exact_period d (0,1) (2*r)" using h by blast
    then show "exact_period d (a,b) r"
    proof cases
      case same
      have ref: "exact_period d (reference_seed a b) r" using reference_period_off_four[OF hd off(1)] same by blast
      have "r mod 4\<noteq>2" using odd by presburger
      then show ?thesis using primitive_midpoint_period[OF hd cop ref] by (simp add: midpoint_period_def)
    next
      case double
      have ref: "exact_period d (reference_seed a b) (2*r)" using reference_period_off_four[OF hd off(2)] double by blast
      have "(2*r) mod 4=2" using odd by presburger
      then show ?thesis using primitive_midpoint_period[OF hd cop ref] hit by (simp add: midpoint_period_def)
    qed
  qed
qed

lemma midpoint_eleven_family:
  assumes pos: "0<s"
  shows "exact_period (11*s) (s,4*s) 5 \<and> exact_period (11*s) (s,8*s) 10"
proof -
  have hd: "0<11*s" using pos by simp
  have reduce: "exact_period (11*s) (s,b*s) q \<longleftrightarrow> exact_period 11 (1,b) q" for b q
    using exact_period_scaled_seed[OF hd, of s "(1,b)" q] pos by (simp add: scale_pair_def mult.commute)
  show ?thesis using mod_eleven_seed_periods by (simp only: reduce; blast)
qed

definition odd_primitive_factor :: "nat \<Rightarrow> nat" where
  "odd_primitive_factor n=fst (orbit advance (2,1) n) div return_gcd n"

lemma seed_return_displacements:
  "returns d (a,b) n \<longleftrightarrow> d dvd a*fib n+b*(fib (Suc n)-1) \<and> d dvd b*fib n+(a+b)*(fib (Suc n)-1)"
proof -
  let ?f="fib n" and ?c="fib (Suc n)-1"
  have succ: "fib (Suc n)=?c+1" using delay_fib_pos[of n] by arith
  have move: "seed_action (a,b) (0,1)=advance (a,b)" by (simp add: seed_action_def advance_def)
  have state: "orbit advance (advance (a,b)) n=seed_sum (advance (a,b)) (scale_pair 1 (seed_action (a,b) (?f,?c)))"
  proof -
    have raw: "orbit advance (advance (a,b)) n=seed_action (a,b) (?f,fib (Suc n))"
      using seed_superposition[of "(a,b)" "(0,1)" n] by (simp only: move fib_pair)
    obtain c where add: "fib (Suc n)=c+1" using succ by blast
    show ?thesis by (simp only: raw add; simp add: seed_action_def advance_def seed_sum_def scale_pair_def algebra_simps)
  qed
  show ?thesis using seed_shift_return[OF state, of d] by (simp only: return_advance_iff; simp add: seed_action_def seed_content_def)
qed

lemma odd_displacement_determinant:
  "fib (Suc (2*k))*(fib (Suc (2*k))+(fib (Suc (Suc (2*k)))-1))=
    (fib (Suc (Suc (2*k)))-1)*(fib (Suc (Suc (2*k)))-1)+fst (orbit advance (2,1) (Suc (2*k)))"
proof -
  let ?n="Suc (2*k)" and ?f="fib (Suc (2*k))"
  obtain c where add: "fib (Suc ?n)=c+1" using delay_fib_pos[of ?n] by (cases "fib (Suc ?n)") auto
  have cass: "?f*(?f+(c+1))=(c+1)^2+1" using cassini_even_odd[of k, THEN conjunct2]
    by (simp only: fib_step[of ?n] add)
  have trace: "(2*(c+1)-?f)+?f=2*(c+1)" using half_fib_le[of ?n] add by arith
  show ?thesis using cass trace by (simp only: lucas_half_trace add; simp add: power2_eq_square algebra_simps; arith)
qed

lemma primitive_matrix_upper:
  fixes a b g u v h d :: nat
  assumes cop: "gcd a b=1" and det: "u*(u+v)=v*v+h"
    and l: "d dvd g*(u*a+v*b)" and r: "d dvd g*(v*a+(u+v)*b)"
  shows "d dvd g*h"
proof -
  have ea: "(u+v)*(g*(u*a+v*b))=v*(g*(v*a+(u+v)*b))+g*h*a"
    using arg_cong[OF det, of "\<lambda>t. g*a*t"] by (simp add: algebra_simps)
  have eb: "u*(g*(v*a+(u+v)*b))=v*(g*(u*a+v*b))+g*h*b"
    using arg_cong[OF det, of "\<lambda>t. g*b*t"] by (simp add: algebra_simps)
  have da: "d dvd g*h*a" using dvd_mult[OF l, of "u+v"] by (simp only: ea dvd_add_right_iff[OF dvd_mult[OF r, of v]])
  have db: "d dvd g*h*b" using dvd_mult[OF r, of u] by (simp only: eb dvd_add_right_iff[OF dvd_mult[OF l, of v]])
  have "d dvd g*h*gcd a b" by (simp only: gcd_mult_distrib_nat gcd_greatest_iff da db; simp)
  then show ?thesis by (simp add: cop)
qed

lemma primitive_matrix_witness:
  fixes g u v h :: nat
  assumes gp: "0<g" and hp: "0<h" and cop: "gcd u v=1" and det: "u*(u+v)=v*v+h"
  shows "\<exists>a b. gcd a b=1 \<and> g*h dvd g*(u*a+v*b) \<and> g*h dvd g*(v*a+(u+v)*b)"
proof -
  let ?a="u+v" and ?b="g*h*(u+v)-v"
  have ge: "1\<le>g*h" using gp hp by simp
  have "v\<le>g*h*?a" using mult_le_mono1[OF ge, of ?a] by (simp only: mult_1_left; arith)
  then have sum: "?b+v=g*h*?a" by arith
  have unit: "gcd ?a v=1" by (simp add: cop)
  have dv: "gcd ?a ?b dvd v"
  proof -
    have "gcd ?a ?b dvd ?b+v" by (simp only: sum; meson gcd_dvd1 dvd_mult)
    then show ?thesis using gcd_dvd2[of ?a ?b] by (meson dvd_add_right_iff)
  qed
  have "gcd ?a ?b dvd gcd ?a v" by (rule gcd_greatest[OF gcd_dvd1 dv])
  then have ab: "gcd ?a ?b=1" by (simp only: unit; simp)
  have left: "g*(u*?a+v*?b)=(g*h)*(1+v*g*?a)" using arg_cong[OF det, of "\<lambda>t. g*t"] arg_cong[OF sum, of "\<lambda>t. g*v*t"]
    by (simp add: algebra_simps; arith)
  have right: "g*(v*?a+?a*?b)=(g*h)*(g*?a*?a)" using arg_cong[OF sum, of "\<lambda>t. g*?a*t"]
    by (simp add: algebra_simps)
  show ?thesis by (intro exI[of _ ?a] exI[of _ ?b]; simp only: ab left right; simp)
qed

lemma odd_matrix_data:
  "\<exists>u v h. 0<return_gcd (Suc (2*k)) \<and> 0<h \<and> gcd u v=1 \<and>
    fib (Suc (2*k))=return_gcd (Suc (2*k))*u \<and> fib (Suc (Suc (2*k)))-1=return_gcd (Suc (2*k))*v \<and>
    u*(u+v)=v*v+h \<and> fst (orbit advance (2,1) (Suc (2*k)))=return_gcd (Suc (2*k))*(return_gcd (Suc (2*k))*h) \<and>
    odd_primitive_factor (Suc (2*k))=return_gcd (Suc (2*k))*h"
proof -
  let ?n="Suc (2*k)" and ?g="return_gcd (Suc (2*k))"
  let ?f="fib ?n" and ?c="fib (Suc ?n)-1" and ?l="fst (orbit advance (2,1) ?n)"
  define u where "u=?f div ?g"
  define v where "v=?c div ?g"
  have gp: "0<?g" by (rule return_gcd_positive) simp
  have fu: "?f=?g*u" and cv: "?c=?g*v" by (simp_all add: u_def v_def return_gcd_def)
  have unit: "gcd u v=1" unfolding u_def v_def return_gcd_def coprime_iff_gcd_eq_1[symmetric]
    using delay_fib_pos[of "2*k"] by (intro div_gcd_coprime) auto
  have lp: "0<?l" using half_fib_le[of ?n] delay_fib_pos[of ?n] by (simp only: lucas_half_trace; arith)
  have bal: "(?g*?g)*(u*(u+v))=(?g*?g)*(v*v)+?l" using odd_displacement_determinant[of k]
    by (simp only: fu cv; simp add: algebra_simps)
  have lt: "v*v<u*(u+v)"
  proof (rule ccontr)
    assume "\<not>v*v<u*(u+v)"
    then have bad: "u*(u+v)\<le>v*v" by simp
    have "(?g*?g)*(u*(u+v))\<le>(?g*?g)*(v*v)" by (rule mult_le_mono2[OF bad])
    with bal lp show False by arith
  qed
  obtain h where det: "u*(u+v)=v*v+h" using lt by (meson le_iff_add less_imp_le)
  have hp: "0<h" using det lt by arith
  have eb: "(?g*?g)*(v*v+h)=(?g*?g)*(v*v)+?l" using bal by (simp only: det)
  have norm: "(?g*?g)*(v*v+h)=(?g*?g)*(v*v)+?g*(?g*h)" by (simp add: algebra_simps)
  have lh: "?l=?g*(?g*h)" using eb norm by arith
  have val: "odd_primitive_factor ?n=?g*h" unfolding odd_primitive_factor_def by (simp only: lh; simp add: gp)
  show ?thesis by (intro exI[of _ u] exI[of _ v] exI[of _ h] conjI; fact)
qed

lemma odd_primitive_return_moduli:
  "(\<exists>a b. gcd a b=1 \<and> returns d (a,b) (Suc (2*k))) \<longleftrightarrow> d dvd odd_primitive_factor (Suc (2*k))"
proof -
  let ?n="Suc (2*k)" and ?g="return_gcd (Suc (2*k))"
  obtain u v h where gp: "0<?g" and hp: "0<h" and unit: "gcd u v=1" and fu: "fib ?n=?g*u"
    and cv: "fib (Suc ?n)-1=?g*v" and det: "u*(u+v)=v*v+h" and val: "odd_primitive_factor ?n=?g*h"
    using odd_matrix_data[of k] by metis
  have test: "returns d (a,b) ?n \<longleftrightarrow> d dvd ?g*(u*a+v*b) \<and> d dvd ?g*(v*a+(u+v)*b)" for a b
    by (simp only: seed_return_displacements fu cv; simp add: algebra_simps)
  show ?thesis
  proof (simp only: test val; intro iffI)
    assume "\<exists>a b. gcd a b=1 \<and> d dvd ?g*(u*a+v*b) \<and> d dvd ?g*(v*a+(u+v)*b)"
    then show "d dvd ?g*h" by (metis primitive_matrix_upper[OF _ det])
  next
    assume div: "d dvd ?g*h"
    obtain a b where cop: "gcd a b=1" and l: "?g*h dvd ?g*(u*a+v*b)" and r: "?g*h dvd ?g*(v*a+(u+v)*b)"
      using primitive_matrix_witness[OF gp hp unit det] by metis
    show "\<exists>a b. gcd a b=1 \<and> d dvd ?g*(u*a+v*b) \<and> d dvd ?g*(v*a+(u+v)*b)"
      using cop dvd_trans[OF div l] dvd_trans[OF div r] by metis
  qed
qed

lemma odd_primitive_factor_product: "return_gcd (Suc (2*k))*odd_primitive_factor (Suc (2*k)) =
  fst (orbit advance (2,1) (Suc (2*k)))"
  using odd_matrix_data[of k] by (elim exE conjE; simp)

lemma odd_primitive_factor_closed: "odd_primitive_factor (Suc (2*k))=(if 3 dvd Suc (2*k) then
  fst (orbit advance (2,1) (Suc (2*k))) div 2 else fst (orbit advance (2,1) (Suc (2*k))))"
  by (simp add: odd_primitive_factor_def odd_return_gcd)

lemma odd_primitive_exact_moduli:
  assumes hd: "0<d"
  shows "(\<exists>a b. gcd a b=1 \<and> exact_period d (a,b) (Suc (2*k))) \<longleftrightarrow>
    d dvd odd_primitive_factor (Suc (2*k)) \<and>
    (exact_period d (0,1) (Suc (2*k)) \<or> exact_period d (0,1) (2*Suc (2*k)))"
proof -
  have odd: "Suc (2*k) mod 2=1" by simp
  show ?thesis using primitive_odd_period_test[OF hd _ odd] odd_primitive_return_moduli[of d k] by metis
qed

lemma odd_lucas_growth: "2*fst (orbit advance (2,1) (Suc (2*k))) < fst (orbit advance (2,1) (Suc (2*Suc k)))"
proof -
  have fs: "fst (orbit advance (2,1) (Suc j))=snd (orbit advance (2,1) j)" for j by (simp add: advance_def)
  have ss: "snd (orbit advance (2,1) (Suc j))=fst (orbit advance (2,1) j)+snd (orbit advance (2,1) j)" for j by (simp add: advance_def)
  have grow: "0<fst (orbit advance (2,1) (Suc n)) \<and>
    fst (orbit advance (2,1) (Suc n))<snd (orbit advance (2,1) (Suc n))" for n
  proof (induction n)
    case 0 then show ?case by (simp add: advance_def)
  next
    case (Suc n) then show ?case by (simp only: fs[of "Suc n"] ss[of "Suc n"]; arith)
  qed
  have idx: "Suc (2*Suc k)=Suc (Suc (Suc (2*k)))" by simp
  show ?thesis using grow[of "2*k"] by (simp only: idx fs[of "Suc (Suc (2*k))"] ss[of "Suc (2*k)"]; arith)
qed

lemma odd_primitive_factor_increasing:
  assumes "i<j"
  shows "odd_primitive_factor (Suc (2*i))<odd_primitive_factor (Suc (2*j))"
proof -
  have step: "odd_primitive_factor (Suc (2*k))<odd_primitive_factor (Suc (2*Suc k))" for k
    using odd_primitive_factor_product[of k] odd_primitive_factor_product[of "Suc k"] odd_lucas_growth[of k]
    by (cases "3 dvd Suc (2*k)"; cases "3 dvd Suc (2*Suc k)"; simp only: odd_return_gcd if_True if_False; simp_all; arith)
  have "strict_mono (\<lambda>k. odd_primitive_factor (Suc (2*k)))" by (simp only: strict_mono_Suc_iff; rule allI; rule step)
  then show ?thesis using assms unfolding strict_mono_def by blast
qed

lemma odd_maximum_exact_period:
  "0<odd_primitive_factor (Suc (2*k)) \<and>
    (\<exists>a b. gcd a b=1 \<and> exact_period (odd_primitive_factor (Suc (2*k))) (a,b) (Suc (2*k)))"
proof -
  let ?n="Suc (2*k)" and ?d="odd_primitive_factor (Suc (2*k))"
  have pos: "0<odd_primitive_factor (Suc (2*j))" for j using odd_matrix_data[of j] by (elim exE conjE; simp)
  obtain a b where cop: "gcd a b=1" and hit: "returns ?d (a,b) ?n"
    using odd_primitive_return_moduli[of ?d k] by auto
  obtain p where per: "exact_period ?d (a,b) p" using bounded_exact_period[OF pos[of k], where x="(a,b)"]
    unfolding exact_period_def returns_def by blast
  have div: "p dvd ?n" using per hit unfolding exact_period_def by blast
  have small: "p\<le>?n" using dvd_imp_le[OF div] by simp
  have odd: "odd p"
  proof
    assume "even p" then have "2 dvd ?n" using div by (rule dvd_trans)
    then show False by simp
  qed
  have idx: "p=Suc (2*(p div 2))" using odd by presburger
  have self: "returns ?d (a,b) p" using per unfolding exact_period_def by simp
  have other: "returns ?d (a,b) (Suc (2*(p div 2)))" using self by (simp only: idx[symmetric])
  have fac: "?d dvd odd_primitive_factor (Suc (2*(p div 2)))" using cop other odd_primitive_return_moduli[of ?d "p div 2"] by metis
  have bound: "?d\<le>odd_primitive_factor (Suc (2*(p div 2)))" by (rule dvd_imp_le[OF fac pos])
  have "p=?n"
  proof (rule ccontr)
    assume "p\<noteq>?n" then have "p div 2<k" using small idx by arith
    then have "odd_primitive_factor (Suc (2*(p div 2)))<?d" by (rule odd_primitive_factor_increasing)
    with bound show False by arith
  qed
  with per pos[of k] cop show ?thesis by metis
qed

lemma no_seed_period_two: "\<not>exact_period d (a,b) 2"
proof
  assume per: "exact_period d (a,b) 2"
  then have hit: "returns d (a,b) 2" unfolding exact_period_def by simp
  have "d dvd gcd a b" using seed_return_four_plus_two[where d=d and x="(a,b)" and k=0] hit
    by (simp add: seed_content_def advance_def)
  then have "exact_period d (a,b) 1" by (simp only: seed_period_one_iff gcd_greatest_iff)
  then have "(2::nat)=1" by (rule exact_period_unique[OF per])
  then show False by simp
qed

lemma primitive_period_spectrum:
  "(\<exists>d a b. 0<d \<and> gcd a b=1 \<and> exact_period d (a,b) p) \<longleftrightarrow> p=1 \<or> 3\<le>p"
proof
  assume "\<exists>d a b. 0<d \<and> gcd a b=1 \<and> exact_period d (a,b) p"
  then obtain d a b where per: "exact_period d (a,b) p" by blast
  have pos: "0<p" using per unfolding exact_period_def by blast
  have "p\<noteq>2" using per no_seed_period_two by blast
  with pos show "p=1 \<or> 3\<le>p" by arith
next
  assume allowed: "p=1 \<or> 3\<le>p"
  show "\<exists>d a b. 0<d \<and> gcd a b=1 \<and> exact_period d (a,b) p"
  proof (cases "even p")
    case True
    then have "4\<le>p" using allowed by presburger
    then obtain d where "0<d" "exact_period d (2,1) p" using lucas_period_spectrum[of p] True by blast
    then show ?thesis by (intro exI[of _ d] exI[of _ 2] exI[of _ 1]; simp)
  next
    case False then have idx: "Suc (2*(p div 2))=p" by presburger
    let ?d="odd_primitive_factor (Suc (2*(p div 2)))"
    obtain a b where pos: "0<?d" and cop: "gcd a b=1" and per: "exact_period ?d (a,b) (Suc (2*(p div 2)))"
      using odd_maximum_exact_period[of "p div 2"] by metis
    have exact: "exact_period ?d (a,b) p" using per idx by metis
    show ?thesis by (rule exI[of _ ?d], rule exI[of _ a], rule exI[of _ b], intro conjI; fact)
  qed
qed

lemma all_seed_period_spectrum:
  "(\<exists>d a b. 0<d \<and> exact_period d (a,b) p) \<longleftrightarrow> p=1 \<or> 3\<le>p"
proof
  assume "\<exists>d a b. 0<d \<and> exact_period d (a,b) p"
  then obtain d a b where per: "exact_period d (a,b) p" by blast
  have pos: "0<p" using per unfolding exact_period_def by blast
  have "p\<noteq>2" using per no_seed_period_two by blast
  with pos show "p=1 \<or> 3\<le>p" by arith
next
  assume "p=1 \<or> 3\<le>p" then show "\<exists>d a b. 0<d \<and> exact_period d (a,b) p"
    using primitive_period_spectrum[of p] by blast
qed

lemma primitive_period_nine_moduli:
  assumes hd: "0<d"
  shows "(\<exists>a b. gcd a b=1 \<and> exact_period d (a,b) 9) \<longleftrightarrow> d=19 \<or> d=38"
proof -
  have val: "odd_primitive_factor 9=38" by code_simp
  have test: "(\<exists>a b. gcd a b=1 \<and> exact_period d (a,b) 9) \<longleftrightarrow>
    d dvd 38 \<and> (exact_period d (0,1) 9 \<or> exact_period d (0,1) 18)"
    using odd_primitive_exact_moduli[OF hd, of 4] by (simp add: val)
  have one: "exact_period 1 (0,1) 1" by (subst seed_period_one_iff; simp)
  have p19: "exact_period 19 (0,1) 18" by (simp only: exact_period_certificate; code_simp)
  have vals: "lcm (2::nat) 19=38" "lcm (3::nat) 18=18" by code_simp+
  have p38: "exact_period 38 (0,1) 18" using exact_period_lcm[OF pisano_two p19]
    by (simp only: vals)
  have table: "list_all (\<lambda>i::nat. i dvd 38 \<longrightarrow> i=1 \<or> i=2 \<or> i=19 \<or> i=38) [0..<39]" by code_simp
  show ?thesis
  proof (simp only: test; intro iffI)
    assume h: "d dvd 38 \<and> (exact_period d (0,1) 9 \<or> exact_period d (0,1) 18)"
    have "d\<le>38" using h dvd_imp_le[of d 38] by simp
    then have "d=1 \<or> d=2 \<or> d=19 \<or> d=38" using h table[unfolded list_all_iff] by auto
    moreover have "d\<noteq>1" "d\<noteq>2" using h exact_period_unique[OF one, of 9] exact_period_unique[OF one, of 18] exact_period_unique[OF pisano_two, of 9] exact_period_unique[OF pisano_two, of 18] by auto
    ultimately show "d=19 \<or> d=38" by blast
  next
    assume "d=19 \<or> d=38" then show "d dvd 38 \<and> (exact_period d (0,1) 9 \<or> exact_period d (0,1) 18)"
      using p19 p38 by auto
  qed
qed

lemma period_nine_witnesses: "exact_period 19 (1,5) 9 \<and> exact_period 38 (1,24) 9"
  by (simp only: exact_period_certificate; code_simp)

definition residue_sum :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "residue_sum d f = (\<Sum>i<d. f (Suc i))"

definition grid_sum :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "grid_sum d f = residue_sum d (\<lambda>b. residue_sum d (\<lambda>a. f a b))"

definition return_population where
  "return_population d n = grid_sum d (\<lambda>a b. if returns d (a,b) n then 1 else 0)"

lemma quotient_telescope: "residue_sum n (\<lambda>a. if q dvd t+a then 1 else 0) + t div q = (t+n) div q"
proof (induction n)
  case 0 then show ?case by (simp add: residue_sum_def)
next
  case (Suc n)
  show ?case using Suc.IH by (simp only: residue_sum_def sum.lessThan_Suc add_Suc_right;
    subst div_Suc; auto simp: dvd_eq_mod_eq_0)
qed

lemma shifted_multiple_count:
  assumes hd: "0<d"
  shows "residue_sum d (\<lambda>a. if d dvd s*(t+a) then 1 else 0) = gcd d s"
proof -
  let ?g="gcd d s" and ?q="d div gcd d s"
  have prod: "?g*?q=d" by simp
  have nz: "0<?q" using prod hd by (cases "?q"; simp)
  have shift: "(t+d) div ?q=t div ?q+?g"
    using div_mult_self1[of ?q t ?g] nz by (simp only: prod; simp add: add.commute)
  have eq: "residue_sum d (\<lambda>a. if ?q dvd t+a then 1 else 0) + t div ?q = t div ?q+?g"
    using quotient_telescope[of d ?q t] by (simp only: shift)
  show ?thesis using eq by (simp only: seed_scaled_divides[OF hd]; arith)
qed

lemma shifted_grid_population:
  assumes hd: "0<d"
  shows "grid_sum d (\<lambda>a b. if d dvd s*(shift b+a) \<and> d dvd u*b then 1 else 0) = gcd d s*gcd d u"
proof -
  have row: "residue_sum d (\<lambda>a. if d dvd s*(shift b+a) \<and> d dvd u*b then 1 else 0) =
    gcd d s*(if d dvd u*b then 1 else 0)" for b
    by (cases "d dvd u*b"; simp add: shifted_multiple_count[OF hd] residue_sum_def[symmetric]; simp add: residue_sum_def)
  have col: "residue_sum d (\<lambda>b. if d dvd u*b then 1 else 0) = gcd d u"
    using shifted_multiple_count[OF hd, of u 0] by simp
  show ?thesis unfolding grid_sum_def by (simp only: row; simp only: residue_sum_def sum_distrib_left[symmetric] col[unfolded residue_sum_def])
qed

lemma return_population_four_plus_two:
  assumes hd: "0<d"
  shows "return_population d (2*Suc (2*k))=(gcd d (fst (orbit advance (2,1) (Suc (2*k)))))^2"
  using shifted_grid_population[OF hd, of "fst (orbit advance (2,1) (Suc (2*k)))" "\<lambda>_. 0" "fst (orbit advance (2,1) (Suc (2*k)))"]
  by (simp only: return_population_def seed_return_four_plus_two seed_content_def fst_conv snd_conv
    gcd_mult_distrib_nat gcd_greatest_iff add_0 power2_eq_square)

lemma return_population_four_mul:
  assumes hd: "0<d"
  shows "return_population d (2*(2*k))=gcd d (fib (2*k))*gcd d (5*fib (2*k))"
  using shifted_grid_population[OF hd, of "fib (2*k)" "\<lambda>b. 3*b" "5*fib (2*k)"]
  by (simp only: return_population_def seed_return_four_mul seed_weight_def fst_conv snd_conv
    gcd_mult_distrib_nat gcd_greatest_iff; simp add: algebra_simps)

lemma return_population_twenty_four:
  assumes hd: "0<d"
  shows "return_population d 24=gcd d 144*gcd d 720"
proof -
  have f: "fib (2*6)=144" by code_simp
  show ?thesis using return_population_four_mul[OF hd, of 6] by (simp only: f; simp)
qed

definition exact_population where
  "exact_population d n = grid_sum d (\<lambda>a b. if 0<n \<and> returns d (a,b) n \<and>
    list_all (\<lambda>k. \<not>returns d (a,b) k) [1..<n] then 1 else 0)"

lemma grid_add:
  "grid_sum d f+grid_sum d h=grid_sum d (\<lambda>a b. f a b+h a b)"
  by (simp add: grid_sum_def residue_sum_def sum.distrib)

lemma exact_population_twenty_four_balance:
  assumes hd: "0<d"
  shows "exact_population d 24+return_population d 12+return_population d 8=
    return_population d 24+return_population d 4"
proof -
  have g: "gcd (12::nat) 8=4" by code_simp
  have inter: "returns d x 4 \<longleftrightarrow> returns d x 12 \<and> returns d x 8" for x
    using seed_return_gcd[OF hd, of x 12 8] by (simp only: g)
  have lift: "returns d x 12 \<Longrightarrow> returns d x 24" "returns d x 8 \<Longrightarrow> returns d x 24" for x
    unfolding returns_def using return_multiple[where f="step d" and x="residue d x" and k=2 and p=12]
      return_multiple[where f="step d" and x="residue d x" and k=3 and p=8] by simp_all
  have point: "(if exact_period d x 24 then 1 else 0)+(if returns d x 12 then 1 else 0)+
    (if returns d x 8 then 1 else 0)=(if returns d x 24 then 1 else 0)+(if returns d x 4 then 1 else (0::nat))" for x
    by (cases "returns d x 12"; cases "returns d x 8"; cases "returns d x 24";
      simp_all only: period_24_seed_test[OF hd] inter; auto dest: lift)
  show ?thesis by (simp only: exact_population_def return_population_def grid_add exact_period_certificate[symmetric] point)
qed

lemma exact_population_twenty_four:
  assumes hd: "0<d"
  shows "exact_population d 24=gcd d 144*gcd d 720+gcd d 5-(gcd d 8*gcd d 40+gcd d 3*gcd d 15)"
proof -
  have nums: "fib (2*1)=1" "fib (2*2)=3" "fib (2*3)=8" by code_simp+
  have four: "return_population d 4=gcd d 5" using return_population_four_mul[OF hd, of 1] by (simp only: nums; simp)
  have eight: "return_population d 8=gcd d 3*gcd d 15" using return_population_four_mul[OF hd, of 2] by (simp only: nums; simp)
  have twelve: "return_population d 12=gcd d 8*gcd d 40" using return_population_four_mul[OF hd, of 3] by (simp only: nums; simp)
  show ?thesis using exact_population_twenty_four_balance[OF hd] by (simp only: return_population_twenty_four[OF hd] four eight twelve; arith)
qed

lemma population_mod_twenty_four:
  "return_population 24 24=576 \<and> exact_population 24 24=504"
  by (simp add: return_population_twenty_four exact_population_twenty_four; code_simp)

definition seed_return_factor :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seed_return_factor a b n = gcd (a*fib n+b*(fib (Suc n)-1))
    (b*fib n+(a+b)*(fib (Suc n)-1))"

lemma seed_return_factor_test: "returns d (a,b) n \<longleftrightarrow> d dvd seed_return_factor a b n"
  by (simp only: seed_return_displacements seed_return_factor_def gcd_greatest_iff)

lemma seed_return_factor_positive:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0" and hn: "0<n"
  shows "0<seed_return_factor a b n"
proof -
  obtain j where n: "n=Suc j" using hn by (cases n) auto
  have "fib n\<noteq>0" using delay_fib_pos[of j] by (simp only: n; arith)
  then show ?thesis using nz by (auto simp: seed_return_factor_def)
qed

lemma seed_prime_preimage:
  assumes hd: "0<d" and hn: "0<n"
  shows "exact_period d (a,b) n \<longleftrightarrow> d dvd seed_return_factor a b n \<and>
    (\<forall>k t. prime_factor t \<longrightarrow> n=k*t \<longrightarrow> \<not>d dvd seed_return_factor a b k)"
  by (simp only: prime_index_period_test[OF hd hn] seed_return_factor_test)

lemma seed_maximum_preimage:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0" and per: "exact_period d (a,b) n"
  shows "d dvd seed_return_factor a b n \<and> d\<le>seed_return_factor a b n \<and>
    exact_period (seed_return_factor a b n) (a,b) n"
proof -
  have hn: "0<n" and self: "returns d (a,b) n" using per unfolding exact_period_def by simp_all
  have hit: "d dvd seed_return_factor a b n" using self by (simp only: seed_return_factor_test)
  have le: "d\<le>seed_return_factor a b n" by (rule dvd_imp_le[OF hit seed_return_factor_positive[OF nz hn]])
  have big: "exact_period (seed_return_factor a b n) (a,b) n"
    by (simp only: period_retained_iff[OF hit per] seed_return_factor_test dvd_refl)
  show ?thesis using hit le big by simp
qed

lemma seed_preimage_exists:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0" and hn: "0<n"
  shows "(\<exists>d. 0<d \<and> exact_period d (a,b) n) \<longleftrightarrow>
    (\<forall>k t. prime_factor t \<longrightarrow> n=k*t \<longrightarrow> \<not>seed_return_factor a b n dvd seed_return_factor a b k)"
proof -
  let ?g="seed_return_factor a b n"
  have pos: "0<?g" by (rule seed_return_factor_positive[OF nz hn])
  have atmax: "exact_period ?g (a,b) n \<longleftrightarrow> (\<forall>k t. prime_factor t \<longrightarrow> n=k*t \<longrightarrow> \<not>?g dvd seed_return_factor a b k)"
    by (simp only: seed_prime_preimage[OF pos hn] dvd_refl simp_thms)
  show ?thesis using atmax pos seed_maximum_preimage[OF nz] by metis
qed

definition seed_moduli_with_cuts where
  "seed_moduli_with_cuts a b n cuts = filter
    (\<lambda>d. d dvd seed_return_factor a b n \<and> list_all (\<lambda>k. \<not>d dvd seed_return_factor a b k) cuts)
    [1..<Suc (seed_return_factor a b n)]"

lemma seed_preimage_sieve:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0" and hn: "0<n"
    and earlier: "\<And>k. k\<in>set cuts \<Longrightarrow> 0<k \<and> k<n"
    and cover: "\<And>k t. prime_factor t \<Longrightarrow> n=k*t \<Longrightarrow> k\<in>set cuts"
  shows "d\<in>set (seed_moduli_with_cuts a b n cuts) \<longleftrightarrow> 0<d \<and> exact_period d (a,b) n"
proof
  let ?g="seed_return_factor a b n"
  assume member: "d\<in>set (seed_moduli_with_cuts a b n cuts)"
  then have hd: "0<d" and hit: "d dvd ?g" and miss: "\<And>k. k\<in>set cuts \<Longrightarrow> \<not>d dvd seed_return_factor a b k"
    by (auto simp: seed_moduli_with_cuts_def list_all_iff)
  show "0<d \<and> exact_period d (a,b) n" using cover hit miss hd unfolding seed_prime_preimage[OF hd hn] by metis
next
  assume "0<d \<and> exact_period d (a,b) n"
  then have hd: "0<d" and per: "exact_period d (a,b) n" by auto
  have hit: "d dvd seed_return_factor a b n" and le: "d\<le>seed_return_factor a b n"
    using seed_maximum_preimage[OF nz per] by auto
  have miss: "\<not>d dvd seed_return_factor a b k" if inside: "k\<in>set cuts" for k
  proof
    assume "d dvd seed_return_factor a b k"
    then have "returns d (a,b) k" by (simp only: seed_return_factor_test)
    then have "n dvd k" using per unfolding exact_period_def by blast
    then have "n\<le>k" using earlier[OF inside] dvd_imp_le by blast
    then show False using earlier[OF inside] by arith
  qed
  show "d\<in>set (seed_moduli_with_cuts a b n cuts)" using miss hd hit le
    by (simp only: seed_moduli_with_cuts_def set_filter mem_Collect_eq set_upt atLeastLessThan_iff less_Suc_eq_le list_all_iff; auto)
qed

definition seed_period_moduli where
  "seed_period_moduli a b n=seed_moduli_with_cuts a b n (filter (\<lambda>k. k dvd n) [1..<n])"

lemma seed_period_moduli_complete:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0" and hn: "0<n"
  shows "d\<in>set (seed_period_moduli a b n) \<longleftrightarrow> 0<d \<and> exact_period d (a,b) n"
proof (unfold seed_period_moduli_def; rule seed_preimage_sieve[OF nz hn])
  fix k assume "k\<in>set (filter (\<lambda>j. j dvd n) [1..<n])"
  then show "0<k \<and> k<n" by simp
next
  fix k t assume ht: "prime_factor t" and eq: "n=k*t"
  have kp: "0<k" using eq hn by (cases k) simp_all
  have tp: "1<t" using ht by (simp add: prime_factor_def)
  have lt: "k<n" using mult_strict_left_mono[OF tp kp] by (simp only: eq mult_1_right)
  show "k\<in>set (filter (\<lambda>j. j dvd n) [1..<n])" using kp lt eq by simp
qed

lemma seed_period_fifteen_examples:
  "seed_period_moduli 1 4 15=[22] \<and> seed_period_moduli 1 5 15=[]"
proof -
  have cuts: "filter (\<lambda>k::nat. k dvd 15) [1..<15]=[1,3,5]" by code_simp
  have f: "fib 1=1" "fib (Suc 1)=1" "fib 3=2" "fib (Suc 3)=3" "fib 5=5" "fib (Suc 5)=8" "fib 15=610" "fib (Suc 15)=987" by code_simp+
  have coeff: "seed_return_factor 1 4 1=1" "seed_return_factor 1 4 3=2" "seed_return_factor 1 4 5=11" "seed_return_factor 1 4 15=22"
    "seed_return_factor 1 5 1=1" "seed_return_factor 1 5 3=2" "seed_return_factor 1 5 5=1" "seed_return_factor 1 5 15=2"
    by (simp only: seed_return_factor_def f; simp; code_simp)+
  show ?thesis by (simp only: seed_period_moduli_def cuts seed_moduli_with_cuts_def list_all_Nil_iff list_all_Cons_iff coeff; code_simp)
qed

lemma zero_seed_preimage: "exact_period d (0,0) n \<longleftrightarrow> n=1"
proof -
  have one: "exact_period d (0,0) 1" by (subst seed_period_one_iff; simp)
  show ?thesis using one exact_period_unique by metis
qed

definition seed_divisors :: "nat \<Rightarrow> nat list" where
  "seed_divisors n = filter (\<lambda>d. d dvd n) [1..<Suc n]"

lemma seed_divisors_spec:
  assumes "0<n"
  shows "d \<in> set (seed_divisors n) \<longleftrightarrow> 0<d \<and> d dvd n"
  using assms dvd_imp_le by (auto simp: seed_divisors_def)

lemma seed_return_moduli_partition:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0" and hn: "0<n"
  shows "(\<Union>k\<in> set (seed_divisors n). set (seed_period_moduli a b k)) =
    set (seed_divisors (seed_return_factor a b n))"
proof (rule set_eqI)
  fix d
  have gp: "0<seed_return_factor a b n" by (rule seed_return_factor_positive[OF nz hn])
  show "(d \<in> (\<Union>k\<in> set (seed_divisors n). set (seed_period_moduli a b k))) \<longleftrightarrow>
    d \<in> set (seed_divisors (seed_return_factor a b n))"
  proof
    assume "d \<in> (\<Union>k\<in> set (seed_divisors n). set (seed_period_moduli a b k))"
    then obtain k where k: "k \<in> set (seed_divisors n)" "d \<in> set (seed_period_moduli a b k)" by blast
    then have kp: "0<k" and div: "k dvd n" by (simp_all add: seed_divisors_spec[OF hn])
    have hd: "0<d" and per: "exact_period d (a,b) k" using k(2) seed_period_moduli_complete[OF nz kp] by blast+
    have "returns d (a,b) n" using per div by (auto simp: exact_period_def)
    then show "d \<in> set (seed_divisors (seed_return_factor a b n))"
      using hd by (simp add: seed_divisors_spec[OF gp] seed_return_factor_test)
  next
    assume "d \<in> set (seed_divisors (seed_return_factor a b n))"
    then have hd: "0<d" and ret: "returns d (a,b) n" by (simp_all add: seed_divisors_spec[OF gp] seed_return_factor_test)
    obtain k where kp: "0<k" and per: "exact_period d (a,b) k"
      using bounded_exact_period[OF hd, of "(a,b)"] unfolding returns_def exact_period_def by blast
    have "k dvd n" using ret per unfolding exact_period_def by blast
    then show "d \<in> (\<Union>k\<in> set (seed_divisors n). set (seed_period_moduli a b k))"
      using hd kp per seed_period_moduli_complete[OF nz kp] seed_divisors_spec[OF hn] by blast
  qed
qed

lemma seed_modulus_count_sum:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0" and hn: "0<n"
  shows "sum (\<lambda>k. length (seed_period_moduli a b k)) (set (seed_divisors n)) =
    length (seed_divisors (seed_return_factor a b n))"
proof -
  let ?I="set (seed_divisors n)"
  let ?A="\<lambda>k. set (seed_period_moduli a b k)"
  have dis: "?A i \<inter> ?A j = {}" if i: "i \<in> ?I" and j: "j \<in> ?I" and ne: "i\<noteq>j" for i j
  proof -
    have ip: "0<i" and jp: "0<j" using i j by (simp_all add: seed_divisors_spec[OF hn])
    show ?thesis using seed_period_moduli_complete[OF nz ip] seed_period_moduli_complete[OF nz jp]
      exact_period_unique ne by blast
  qed
  have h: "card (\<Union>k\<in> ?I. ?A k) = sum (\<lambda>k. card (?A k)) ?I" by (rule card_UN_disjoint; simp add: dis)
  have rows: "distinct (seed_period_moduli a b k)" for k
    by (simp add: seed_period_moduli_def seed_moduli_with_cuts_def)
  have ds: "distinct (seed_divisors k)" for k by (simp add: seed_divisors_def)
  show ?thesis using h by (simp add: seed_return_moduli_partition[OF nz hn] distinct_card[OF rows] distinct_card[OF ds])
qed

lemma seed_modulus_count_24_formula:
  assumes nz: "a\<noteq>0 \<or> b\<noteq>0"
  shows "length (seed_period_moduli a b 24) + length (seed_divisors (seed_return_factor a b 12)) +
    length (seed_divisors (seed_return_factor a b 8)) =
    length (seed_divisors (seed_return_factor a b 24)) + length (seed_divisors (seed_return_factor a b 4))"
proof -
  have lists: "seed_divisors 4=[1,2,4]" "seed_divisors 8=[1,2,4,8]"
    "seed_divisors 12=[1,2,3,4,6,12]" "seed_divisors 24=[1,2,3,4,6,8,12,24]" by code_simp+
  have count: "sum (\<lambda>k. length (seed_period_moduli a b k)) (set (seed_divisors n)) =
    length (seed_divisors (seed_return_factor a b n))" if "0<n" for n by (rule seed_modulus_count_sum[OF nz that])
  show ?thesis using count[of 4] count[of 8] count[of 12] count[of 24] by (simp add: lists; arith)
qed

lemma seed_modulus_count_twenty_four:
  "length (seed_period_moduli 0 1 24) = 10 \<and> length (seed_period_moduli 2 1 24) = 20"
proof -
  have length_eq: "length (seed_period_moduli a b 24)=length ds" if nz: "a\<noteq>0 \<or> b\<noteq>0"
    and table: "\<And>d. 0<d \<Longrightarrow> exact_period d (a,b) 24 \<longleftrightarrow> d \<in> set ds"
    and pos: "\<not>0 \<in> set ds" and distinct: "distinct ds" for a b ds
  proof -
    have eq: "set (seed_period_moduli a b 24)=set ds"
    proof (rule set_eqI)
      fix d
      show "d \<in> set (seed_period_moduli a b 24) \<longleftrightarrow> d \<in> set ds"
        using seed_period_moduli_complete[OF nz, of 24 d] table[of d] pos by (cases d) auto
    qed
    have "distinct (seed_period_moduli a b 24)" by (simp add: seed_period_moduli_def seed_moduli_with_cuts_def)
    then show ?thesis using eq distinct by (metis distinct_card)
  qed
  note f = length_eq[OF _ period_24_classification]
  note l = length_eq[OF _ lucas_period_24_classification]
  show ?thesis using f l by simp
qed

lemma odd_power_return_test:
  assumes hd: "2<d" and odd: "coprime d 2" and hit: "returns d (0,1) n"
  shows "returns (d^j) (0,1) n \<longleftrightarrow> d^j dvd fib n"
proof -
  let ?c="fib (Suc n)-1"
  have step: "fib (Suc n)=?c+1" using delay_fib_pos[of n] by arith
  have dc: "d dvd ?c" and df: "d dvd fib n"
    using hit[unfolded return_gcd_test return_gcd_def] by simp_all
  have product: "?c*(?c+2)=fib n*fib (Suc (Suc n))"
  proof -
    from cassini_unit[of n] have "(?c+1)^2=fib n*fib (Suc (Suc n))+1 \<or>
      fib n*fib (Suc (Suc n))=(?c+1)^2+1" using step by metis
    then show ?thesis
    proof
      assume "(?c+1)^2=fib n*fib (Suc (Suc n))+1"
      then show ?thesis by (simp add: power2_eq_square algebra_simps)
    next
      assume "fib n*fib (Suc (Suc n))=(?c+1)^2+1"
      then have bad: "?c*(?c+2)+2=fib n*fib (Suc (Suc n))" by (simp add: power2_eq_square algebra_simps)
      have "d dvd ?c*(?c+2)+2" by (subst bad) (use df in simp)
      moreover have "d dvd ?c*(?c+2)" using dc by simp
      ultimately have "d dvd 2" by (metis dvd_add_right_iff)
      from dvd_imp_le[OF this] hd show ?thesis by simp
    qed
  qed
  obtain k where c: "?c=k*d" using dc unfolding dvd_def by (metis mult.commute)
  have "coprime d (?c+2)" using odd by (simp only: c coprime_iff_gcd_eq_1 gcd_add_mult)
  then have cop: "coprime (d^j) (?c+2)" by simp
  have "d^j dvd ?c" if "d^j dvd fib n"
  proof -
    have "d^j dvd ?c*(?c+2)" unfolding product using that by simp
    then show ?thesis using coprime_dvd_mult_left_iff[OF cop] by blast
  qed
  then show ?thesis unfolding return_gcd_test return_gcd_def by auto
qed

lemma odd_power_period_retained:
  assumes "2<d" "coprime d 2" "exact_period d (0,1) q"
  shows "exact_period (d^(Suc j)) (0,1) q \<longleftrightarrow> d^(Suc j) dvd fib q"
proof -
  have hit: "returns d (0,1) q" using assms(3) unfolding exact_period_def by simp
  have factor: "d dvd d^(Suc j)" by simp
  show ?thesis using period_retained_iff[OF factor assms(3)] odd_power_return_test[OF assms(1,2) hit] by blast
qed

lemma wall_sun_sun_square_test:
  assumes hp: "2<p" and prime: "prime_factor p" and old: "exact_period p (0,1) q"
  shows "exact_period (p^2) (0,1) q \<longleftrightarrow> p^2 dvd fib q"
proof -
  have "gcd p 2=1 \<or> gcd p 2=p" using prime unfolding prime_factor_def by blast
  moreover have "gcd p 2\<le>2" by (rule dvd_imp_le) simp_all
  ultimately have "coprime p 2" using hp by (auto simp: coprime_iff_gcd_eq_1)
  from odd_power_period_retained[OF hp this old, of 1] show ?thesis by (simp add: power2_eq_square)
qed

lemma reference_return_difference:
  assumes hd: "0<d" and cop: "gcd a b=1" and per: "exact_period d (a,b) p"
    and ref: "exact_period d (reference_seed a b) q"
  shows "(returns d (a,b) n \<and> \<not> returns d (reference_seed a b) n) \<longleftrightarrow>
    p\<noteq>q \<and> odd n \<and> p dvd n"
proof
  assume h: "returns d (a,b) n \<and> \<not> returns d (reference_seed a b) n"
  have ne: "p\<noteq>q" using h per ref unfolding exact_period_def by blast
  have "odd n"
  proof
    assume "even n"
    then obtain j where "n=2*j" by (elim evenE)
    with h primitive_even_returns[OF cop, of d j] show False unfolding reference_seed_def by blast
  qed
  with ne h per show "p\<noteq>q \<and> odd n \<and> p dvd n" unfolding exact_period_def by blast
next
  assume h: "p\<noteq>q \<and> odd n \<and> p dvd n"
  then have q: "q=2*p" using primitive_period_dichotomy[OF assms] by blast
  have "\<not> q dvd n" using h q by (metis dvd_mult_left dvd_trans)
  with h per ref show "returns d (a,b) n \<and> \<not> returns d (reference_seed a b) n"
    unfolding exact_period_def by blast
qed

lemma sampled_reference_difference:
  assumes hd: "0<d" and cop: "gcd a b=1" and per: "exact_period d (a,b) p"
    and ref: "exact_period d (reference_seed a b) q"
  shows "(\<exists>j. returns d (a,b) (s*j) \<and> \<not> returns d (reference_seed a b) (s*j)) \<longleftrightarrow>
    p\<noteq>q \<and> odd s"
proof -
  have hp: "p\<noteq>q \<Longrightarrow> odd p" using primitive_period_dichotomy[OF assms] by (auto simp: odd_iff_mod_2_eq_one)
  show ?thesis
    unfolding reference_return_difference[OF assms]
    using hp by (auto intro!: exI[where x=p])
qed

lemma first_distinguishing_observation:
  fixes t :: nat
  assumes hd: "0<d" and cop: "gcd a b=1" and per: "exact_period d (a,b) p"
    and ref: "exact_period d (reference_seed a b) q" and shorter: "p\<noteq>q" and stride: "odd s"
  defines "t \<equiv> p div gcd p s"
  shows "0<t \<and> returns d (a,b) (s*t) \<and> \<not> returns d (reference_seed a b) (s*t) \<and>
    (\<forall>j. 0<j \<longrightarrow> returns d (a,b) (s*j) \<longrightarrow> t\<le>j)"
proof -
  have sampled: "sampled_period d (a,b) s t" by (simp add: sampled_period_formula[OF per] t_def)
  have dt: "t dvd p" using sampled per unfolding sampled_period_def exact_period_def by (meson dvd_triv_right)
  have "odd p" using primitive_period_dichotomy[OF hd cop per ref] shorter by (auto simp: odd_iff_mod_2_eq_one)
  with dt have odd: "odd t" by (meson dvd_trans)
  have hit: "returns d (a,b) (s*t)" using sampled unfolding sampled_period_def by simp
  then have "p dvd s*t" using per unfolding exact_period_def by blast
  with stride odd shorter have miss: "\<not> returns d (reference_seed a b) (s*t)"
    using reference_return_difference[OF hd cop per ref, of "s*t"] by simp
  show ?thesis using sampled hit miss unfolding sampled_period_def by (meson dvd_imp_le)
qed

lemma lcm_four_residue:
  "lcm 4 p = (if p mod 4=0 then p else if p mod 4=2 then 2*p else 4*p)" for p :: nat
proof -
  have bal: "4*p=gcd (p mod 4) 4 * lcm 4 p"
    using prod_gcd_lcm_nat[of 4 p] gcd_red_nat[of p 4] gcd.commute[of p 4] gcd.commute[of "p mod 4" 4] by argo
  have "p mod 4=0 \<or> p mod 4=1 \<or> p mod 4=2 \<or> p mod 4=3" by presburger
  with bal show ?thesis by (elim disjE; simp_all add: gcd_non_0_nat; presburger)
qed

lemma lucas_fivefold_period_by_residue:
  assumes ha: "0<a" and fibp: "exact_period a (0,1) p"
  shows "exact_period (5*a) (2,1) n \<longleftrightarrow> n=(if p mod 4=0 then p else if p mod 4=2 then 2*p else 4*p)"
  using lucas_fivefold_period_formula[OF ha fibp] exact_period_unique
  by (metis lcm_four_residue)

lemma eightfold_arithmetic:
  "(8*k=(if p mod 4=0 then p else if p mod 4=2 then 2*p else 4*p)) \<longleftrightarrow> 8*k=p" for p k :: nat
  by (auto split: if_splits; presburger)

lemma odd_quarter_arithmetic:
  "(4*(2*k+1)=(if p mod 4=0 then p else if p mod 4=2 then 2*p else 4*p)) \<longleftrightarrow>
   (2*k+1=p \<or> 2*(2*k+1)=p \<or> 4*(2*k+1)=p)" for p k :: nat
  by (auto split: if_splits; presburger)

lemma lucas_eightfold_preimage:
  assumes ha: "0<a"
  shows "exact_period (5*a) (2,1) (8*k) \<longleftrightarrow> exact_period a (0,1) (8*k)"
proof -
  obtain p where fibp: "exact_period a (0,1) p" using bounded_exact_period[OF ha, of "(0,1)"]
    unfolding exact_period_def returns_def by blast
  have labels: "exact_period a (0,1) n \<longleftrightarrow> n=p" for n using exact_period_unique[OF _ fibp, of n] fibp by auto
  show ?thesis by (simp only: lucas_fivefold_period_by_residue[OF ha fibp] labels eightfold_arithmetic)
qed

lemma lucas_odd_quarter_preimage:
  assumes ha: "0<a"
  shows "let t=2*k+1 in exact_period (5*a) (2,1) (4*t) \<longleftrightarrow>
    exact_period a (0,1) t \<or> exact_period a (0,1) (2*t) \<or> exact_period a (0,1) (4*t)"
proof -
  obtain p where fibp: "exact_period a (0,1) p" using bounded_exact_period[OF ha, of "(0,1)"]
    unfolding exact_period_def returns_def by blast
  have labels: "exact_period a (0,1) n \<longleftrightarrow> n=p" for n using exact_period_unique[OF _ fibp, of n] fibp by auto
  show ?thesis by (simp only: Let_def lucas_fivefold_period_by_residue[OF ha fibp] labels odd_quarter_arithmetic)
qed

lemma lucas_eightfold_modulus_test:
  assumes hd: "0<d"
  shows "exact_period d (2,1) (8*k) \<longleftrightarrow> exact_period (d div gcd d 5) (0,1) (8*k)"
proof (cases "5 dvd d")
  case True
  then obtain a where da: "d=5*a" by auto
  have a: "0<a" using hd da by simp
  show ?thesis using lucas_eightfold_preimage[OF a, of k] by (simp add: da)
next
  case False
  have "gcd d 5=1 \<or> gcd d 5=5" using prime_factor_five gcd_dvd2[of d 5] unfolding prime_factor_def by blast
  then have cop: "coprime d 5" using False gcd_dvd1[of d 5] by (auto simp only: coprime_iff_gcd_eq_1)
  show ?thesis using lucas_period_coprime_five[OF hd cop, of "8*k"] cop by (simp add: coprime_iff_gcd_eq_1)
qed

lemma zero_shift_iff:
  assumes hit: "d dvd fib r"
  shows "d dvd fib (r+n) \<longleftrightarrow> d dvd fib n"
proof -
  have forward: "d dvd fib (r+m)" if "d dvd fib m" for m
  proof -
    have eq: "fib (r+m) mod d = (fib (Suc r)*fib m) mod d"
      using arg_cong[where f=fst, OF zero_shift[OF hit, of m]]
      by (simp only: fib_pair residue_def scale_pair_def fst_conv snd_conv)
    from that have "d dvd fib (Suc r)*fib m" by simp
    with eq show ?thesis by (simp add: dvd_eq_mod_eq_0)
  qed
  have eq: "fib (r*4+n) mod d=fib n mod d"
    using fib_sequence_shift_iff four_blocks_return[OF hit] by blast
  show ?thesis
  proof
    assume "d dvd fib (r+n)"
    then have "d dvd fib (r+(r+(r+(r+n))))" by (rule forward[OF forward[OF forward]])
    then have "d dvd fib (r*4+n)" using mult_2_right[of r] by (simp add: numeral_eq_Suc algebra_simps)
    with eq show "d dvd fib n" by (simp add: dvd_eq_mod_eq_0)
  qed (rule forward)
qed

lemma first_hit_zero_iff:
  assumes first: "first_hit d r"
  shows "d dvd fib n \<longleftrightarrow> r dvd n"
proof -
  have pos: "0<r" and hit: "d dvd fib r" and least: "\<And>i. 0<i \<Longrightarrow> d dvd fib i \<Longrightarrow> r\<le>i"
    using first unfolding first_hit_def by blast+
  have blocks: "d dvd fib (r*k+t) \<longleftrightarrow> d dvd fib t" for k t
    by (induction k) (simp_all add: add.assoc add.left_commute zero_shift_iff[OF hit])
  have eq: "d dvd fib n \<longleftrightarrow> d dvd fib (n mod r)" using blocks[of "n div r" "n mod r"] by simp
  have bound: "n mod r<r" using pos by simp
  have rem: "d dvd fib (n mod r) \<longleftrightarrow> n mod r=0"
  proof
    assume z: "d dvd fib (n mod r)"
    show "n mod r=0" using least[OF _ z] bound by arith
  next
    assume "n mod r=0"
    then show "d dvd fib (n mod r)" by (simp add: fib_def)
  qed
  from eq rem show ?thesis by (meson dvd_eq_mod_eq_0)
qed

definition zero_count where
  "zero_count d t h=residue_sum h (\<lambda>j. if d dvd fib (t+j) then 1 else 0)"

lemma zero_window_count:
  assumes first: "first_hit d r"
  shows "zero_count d t h=(t+h) div r-t div r"
  using quotient_telescope[of h r t] by (simp only: zero_count_def first_hit_zero_iff[OF first]; arith)

lemma zero_cycle_count:
  assumes first: "first_hit d r" and per: "exact_period d (0,1) p"
  shows "zero_count d t p=p div r"
proof -
  have hit: "returns d (0,1) p" using per unfolding exact_period_def by simp
  obtain k where eq: "p=r*k" using rank_divides_return[OF first hit] by (elim dvdE)
  have pos: "0<r" using first unfolding first_hit_def by blast
  show ?thesis by (simp add: zero_window_count[OF first] eq pos)
qed

lemma zero_cycle_multiplicity:
  assumes first: "first_hit d r" and per: "exact_period d (0,1) p"
  shows "zero_count d t p=1 \<or> zero_count d t p=2 \<or> zero_count d t p=4"
  unfolding zero_cycle_count[OF first per]
  using rank_period_options[OF first per] first by (elim disjE; simp add: first_hit_def)

lemma rank_single_test:
  assumes hd: "2<d" and first: "first_hit d r"
  shows "exact_period d (0,1) (if r mod 2=1 then 4*r else if fib (Suc r) mod d=1 mod d then r else 2*r)"
proof (cases "r mod 2=1")
  case True
  have "\<exists>k. r=Suc(2*k)" by (rule exI[of _ "r div 2"]; use True in presburger)
  then obtain k where eq: "r=Suc(2*k)" by blast
  have pos: "0<d" using hd by simp
  obtain p where per: "exact_period d (0,1) p" using bounded_exact_period[OF pos, of "(0,1)"]
    unfolding exact_period_def returns_def by blast
  have "p=r*4" using odd_rank_period[OF hd first[unfolded eq] per] by (simp add: eq)
  with per True show ?thesis by (simp add: mult.commute)
next
  case False
  have "\<exists>k. r=2*k" by (rule exI[of _ "r div 2"]; use False in presburger)
  then obtain k where eq: "r=2*k" by blast
  have hit: "d dvd fib r" using first unfolding first_hit_def by simp
  have dbl: "returns d (0,1) (r*2)" using even_hit_double_return[OF hit[unfolded eq]] by (simp add: eq)
  have square: "fib (Suc r)^2 mod d=1 mod d" using dbl zero_block_return[OF hit, of 2] by blast
  have pos: "0<d" using hd by simp
  show ?thesis using period_from_multiplier[OF pos first]
    by (simp only: False if_False square refl if_True mult.commute[of 2 r])
qed

lemma split_lcm_two: "lcm 2 q = (if q mod 2=1 then 2*q else q)" for q :: nat
proof -
  have bal: "2*q=gcd (q mod 2) 2 * lcm 2 q"
    using prod_gcd_lcm_nat[of 2 q] gcd_red_nat[of q 2] gcd.commute[of q 2] gcd.commute[of "q mod 2" 2] by argo
  have "q mod 2=0 \<or> q mod 2=1" by presburger
  with bal show ?thesis by (elim disjE; simp_all add: gcd_non_0_nat; presburger)
qed

lemma prime_nonzero_period_dichotomy:
  assumes pr: "prime_factor d" and hd: "2<d" and five: "coprime d 5" and nz: "\<not>(d dvd a \<and> d dvd b)"
    and seed: "exact_period d (a,b) q" and full: "exact_period d (0,1) p"
  shows "q=p \<or> (q mod 2=1 \<and> p=2*q)"
proof -
  consider "exact_period d (0,1) q" | s where "(s*s) mod d=(1+s) mod d" "scalar_order d s q"
    using prime_seed_period_alternatives[OF pr nz seed] by blast
  then show ?thesis
  proof cases
    case 1 then show ?thesis using full exact_period_unique by blast
  next
    case 2 then have "p=lcm 2 q" using full single_root_period[OF hd five] exact_period_unique by blast
    thus ?thesis by (auto simp: split_lcm_two split: if_splits)
  qed
qed

lemma prime_short_period_iff:
  assumes pr: "prime_factor d" and hd: "2<d" and five: "coprime d 5"
    and full: "exact_period d (0,1) p" and short: "q<p"
  shows "(\<exists>a b. \<not>(d dvd a \<and> d dvd b) \<and> exact_period d (a,b) q) \<longleftrightarrow>
    q mod 2=1 \<and> p=2*q \<and> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
proof
  assume "\<exists>a b. \<not>(d dvd a \<and> d dvd b) \<and> exact_period d (a,b) q"
  then obtain a b where nz: "\<not>(d dvd a \<and> d dvd b)" and seed: "exact_period d (a,b) q" by blast
  have "q\<noteq>p" using short by simp
  then show "q mod 2=1 \<and> p=2*q \<and> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
    using prime_nonzero_period_dichotomy[OF pr hd five nz seed full]
      prime_seed_period_alternatives[OF pr nz seed] exact_period_unique full by blast
next
  assume "q mod 2=1 \<and> p=2*q \<and> (\<exists>s<d. (s*s) mod d=(1+s) mod d \<and> scalar_order d s q)"
  then show "\<exists>a b. \<not>(d dvd a \<and> d dvd b) \<and> exact_period d (a,b) q"
    using prime_nonzero_period_spectrum[OF pr] by blast
qed

lemma prime_period_four_rigidity:
  assumes pr: "prime_factor d" and hd: "2<d" and five: "coprime d 5" and nz: "\<not>(d dvd a \<and> d dvd b)"
    and full: "exact_period d (0,1) p" and four: "4 dvd p"
  shows "exact_period d (a,b) p"
proof -
  have pos: "0<d" using hd by arith
  obtain q where seed: "exact_period d (a,b) q" using bounded_exact_period[OF pos, of "(a,b)"]
    unfolding exact_period_def returns_def by blast
  have "q=p" using prime_nonzero_period_dichotomy[OF pr hd five nz seed full] four by presburger
  thus ?thesis using seed by simp
qed

lemma prime_odd_root_spectrum:
  assumes pr: "prime_factor d" and hd: "2<d" and five: "coprime d 5"
    and root: "(s*s) mod d=(1+s) mod d" and ord: "scalar_order d s q" and odd: "q mod 2=1"
  shows "(\<exists>a b. exact_period d (a,b) k) \<longleftrightarrow> k=1 \<or> k=q \<or> k=2*q"
proof -
  have full: "exact_period d (0,1) (2*q)" using single_root_period[OF hd five root ord] odd by (simp add: split_lcm_two)
  show ?thesis
  proof
    assume "\<exists>a b. exact_period d (a,b) k"
    then obtain a b where seed: "exact_period d (a,b) k" by blast
    show "k=1 \<or> k=q \<or> k=2*q"
    proof (cases "d dvd a \<and> d dvd b")
      case True then have "k=1" using seed_period_one_iff seed exact_period_unique by blast
      thus ?thesis by simp
    next
      case False show ?thesis using prime_nonzero_period_dichotomy[OF pr hd five False seed full] by presburger
    qed
  next
    have zero: "exact_period d (0,0) 1" by (rule seed_period_one_iff[THEN iffD2]; simp)
    have slope: "exact_period d (1,s) q" using geometric_seed_period[OF root] ord unfolding scalar_order_def by blast
    assume "k=1 \<or> k=q \<or> k=2*q"
    thus "\<exists>a b. exact_period d (a,b) k" using zero slope full by blast
  qed
qed

lemma odd_maximum_seed_test:
  fixes k a b d :: nat
  assumes hd: "0<d" and cop: "gcd a b=1"
    and hit: "returns (odd_primitive_factor (Suc (2*k))) (a,b) (Suc (2*k))"
  shows "exact_period d (a,b) (Suc (2*k)) \<longleftrightarrow>
    (\<exists>u v. gcd u v=1 \<and> exact_period d (u,v) (Suc (2*k)))"
proof -
  have odd: "Suc (2*k) mod 2=1" by simp
  show ?thesis using primitive_odd_period_test[OF hd cop odd] odd_primitive_exact_moduli[OF hd, of k]
    return_project[where a=d and b="odd_primitive_factor (Suc (2*k))", OF _ hit] cop by metis
qed

lemma odd_universal_seed:
  "\<exists>a b. gcd a b=1 \<and> (\<forall>d. 0<d \<longrightarrow> (exact_period d (a,b) (Suc (2*k)) \<longleftrightarrow>
    (\<exists>u v. gcd u v=1 \<and> exact_period d (u,v) (Suc (2*k)))))"
proof -
  let ?n="Suc (2*k)"
  obtain a b where cop: "gcd a b=1" and hit: "returns (odd_primitive_factor ?n) (a,b) ?n"
    using odd_primitive_return_moduli[of "odd_primitive_factor ?n" k] by auto
  show ?thesis using cop odd_maximum_seed_test[OF _ cop hit] by metis
qed

lemma coprime_row_coefficients:
  fixes u v m :: nat assumes hu: "0<u" and hm: "0<m" and cop: "gcd u v=1"
  shows "\<exists>x y l. x*u+y*v=1+m*l"
proof -
  have nz: "u \<noteq> 0" using hu by simp
  obtain x t where id: "u*x=v*t+1" using bezout_nat[OF nz, of v] cop by metis
  obtain n where m: "m=Suc n" using hm by (cases m; auto)
  show ?thesis by (rule exI[of _ x], rule exI[of _ "n*t"], rule exI[of _ "t*v"]; use id in \<open>simp add: m algebra_simps; arith\<close>)
qed

lemma displacement_row_reduction:
  fixes d g u v h x y l a b :: nat
  assumes det: "u*(u+v)=v*v+h" and coeff: "x*u+y*v=1+h*l"
  shows "(d dvd g*(u*a+v*b) \<and> d dvd g*(v*a+(u+v)*b)) \<longleftrightarrow>
    (d dvd g*((x*v+y*(u+v))*b+a) \<and> d dvd (g*h)*b)"
proof -
  let ?A="g*(u*a+v*b)" and ?B="g*(v*a+(u+v)*b)" and ?C="g*((x*v+y*(u+v))*b+a)"
  let ?D="(g*h)*b" and ?W="(g*h)*a"
  have wa: "?W+v*?B=(u+v)*?A" using arg_cong[OF det, of "\<lambda>n. g*a*n"] by (simp add: algebra_simps; arith)
  have db: "?D+v*?A=u*?B" using arg_cong[OF det, of "\<lambda>n. g*b*n"] by (simp add: algebra_simps; arith)
  have cf: "?C+l*?W=x*?A+y*?B" using arg_cong[OF coeff, of "\<lambda>n. g*a*n"] by (simp add: algebra_simps; arith)
  have af: "?A+(v*l+y)*?D=u*?C" using arg_cong[OF coeff, of "\<lambda>n. g*b*v*n"] arg_cong[OF det, of "\<lambda>n. g*b*y*n"]
    by (simp add: algebra_simps; arith)
  have bf: "?B+((u+v)*l)*?D=v*?C+x*?D" using arg_cong[OF coeff, of "\<lambda>n. g*b*(u+v)*n"] arg_cong[OF det, of "\<lambda>n. g*b*x*n"]
    by (simp add: algebra_simps; arith)
  have strip: "d dvd n" if "n+m=z" "d dvd m" "d dvd z" for n m z using that dvd_add_left_iff[of d m n] by metis
  show ?thesis
  proof
    assume hit: "d dvd ?A \<and> d dvd ?B"
    have w: "d dvd ?W" by (rule strip[OF wa]; use hit in auto)
    have dc: "d dvd ?C" by (rule strip[OF cf]; use hit w in auto)
    have dd: "d dvd ?D" by (rule strip[OF db]; use hit in auto)
    show "d dvd ?C \<and> d dvd ?D" using dc dd by blast
  next
    assume hit: "d dvd ?C \<and> d dvd ?D"
    have da: "d dvd ?A" by (rule strip[OF af]; use hit in auto)
    have dy: "d dvd ?B" by (rule strip[OF bf]; use hit in auto)
    show "d dvd ?A \<and> d dvd ?B" using da dy by blast
  qed
qed

lemma odd_return_grid_test:
 "\<exists>s. \<forall>d a b. returns d (a,b) (Suc (2*k)) \<longleftrightarrow>
    d dvd return_gcd (Suc (2*k))*(s*b+a) \<and> d dvd odd_primitive_factor (Suc (2*k))*b"
proof -
  let ?n="Suc (2*k)" and ?g="return_gcd (Suc (2*k))"
  obtain u v h where hp: "0<h" and unit: "gcd u v=1" and fu: "fib ?n=?g*u"
    and cv: "fib (Suc ?n)-1=?g*v" and det: "u*(u+v)=v*v+h" and val: "odd_primitive_factor ?n=?g*h"
    using odd_matrix_data[of k] by metis
  have up: "0<u" using det hp by (cases u; auto)
  obtain x y l where coeff: "x*u+y*v=1+h*l" using coprime_row_coefficients[OF up hp unit] by blast
  show ?thesis
  proof (rule exI[of _ "x*v+y*(u+v)"]; intro allI)
    fix d a b :: nat
    have test: "returns d (a,b) ?n \<longleftrightarrow> d dvd ?g*(u*a+v*b) \<and> d dvd ?g*(v*a+(u+v)*b)"
      by (simp only: seed_return_displacements fu cv; simp add: algebra_simps)
    show "returns d (a,b) ?n \<longleftrightarrow> d dvd ?g*((x*v+y*(u+v))*b+a) \<and> d dvd odd_primitive_factor ?n*b"
      unfolding test val by (rule displacement_row_reduction[OF det coeff])
  qed
qed

lemma return_population_odd:
  assumes hd: "0<d"
  shows "return_population d (Suc (2*k))=gcd d (return_gcd (Suc (2*k)))*gcd d (odd_primitive_factor (Suc (2*k)))"
proof -
  let ?n="Suc (2*k)"
  obtain s where test: "\<And>a b. returns d (a,b) ?n \<longleftrightarrow> d dvd return_gcd ?n*(s*b+a) \<and> d dvd odd_primitive_factor ?n*b"
    using odd_return_grid_test[of k] by blast
  show ?thesis using shifted_grid_population[OF hd, of "return_gcd ?n" "\<lambda>b. s*b" "odd_primitive_factor ?n"]
    by (simp only: return_population_def test)
qed

definition fixed_pair_count where
  "fixed_pair_count d n = (if n mod 2 = 1 then gcd d (return_gcd n)*gcd d (odd_primitive_factor n)
    else if (n div 2) mod 2 = 1 then (gcd d (fst (orbit advance (2,1) (n div 2))))^2
    else gcd d (fib (n div 2))*gcd d (5*fib (n div 2)))"

lemma return_population_formula:
  assumes hd: "0<d"
  shows "return_population d n=fixed_pair_count d n"
proof (cases "n mod 2=1")
  case True
  have eq: "Suc (2*(n div 2))=n" using True by presburger
  show ?thesis using return_population_odd[OF hd, of "n div 2"] by (simp only: fixed_pair_count_def refl True if_True eq)
next
  case False
  note outer = False
  have even: "2*(n div 2)=n" using False by presburger
  show ?thesis
  proof (cases "(n div 2) mod 2=1")
    case True
    have eq: "Suc (2*(n div 4))=n div 2" using True by presburger
    show ?thesis using return_population_four_plus_two[OF hd, of "n div 4"]
      by (simp only: fixed_pair_count_def refl False True if_False if_True eq even)
  next
    case False
    have eq: "2*(n div 4)=n div 2" using False by presburger
    show ?thesis using return_population_four_mul[OF hd, of "n div 4"]
      by (simp only: fixed_pair_count_def refl outer False if_False eq even)
  qed
qed

definition excluded_population where
  "excluded_population d n ks = grid_sum d (\<lambda>a b. if returns d (a,b) n \<and>
    (\<forall>j\<in>set ks. \<not> returns d (a,b) j) then 1 else 0)"

fun exclusion_count :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "exclusion_count d n [] = fixed_pair_count d n"
| "exclusion_count d n (k#ks) = exclusion_count d n ks - exclusion_count d (gcd n k) ks"

lemma return_exclusion_balance:
  assumes hd: "0<d"
  shows "excluded_population d n (k#ks) + excluded_population d (gcd n k) ks =
    excluded_population d n ks"
proof -
  have point: "(if returns d x n \<and> (\<forall>j\<in>set (k#ks). \<not>returns d x j) then 1 else 0) +
      (if returns d x (gcd n k) \<and> (\<forall>j\<in>set ks. \<not>returns d x j) then 1 else 0) =
      (if returns d x n \<and> (\<forall>j\<in>set ks. \<not>returns d x j) then 1 else (0::nat))" for x
    by (simp add: seed_return_gcd[OF hd]; auto)
  show ?thesis by (simp only: excluded_population_def grid_add point)
qed

lemma return_exclusion_count:
  assumes hd: "0<d"
  shows "exclusion_count d n ks=excluded_population d n ks"
proof (induction ks arbitrary: n)
  case Nil then show ?case by (simp add: return_population_formula[OF hd, symmetric] excluded_population_def return_population_def)
next
  case (Cons k ks)
  show ?case using return_exclusion_balance[OF hd, of n k ks] by (simp only: exclusion_count.simps Cons.IH; arith)
qed

lemma exact_population_sieve:
  assumes hd: "0<d" and hn: "0<n"
    and cuts: "\<And>k. k\<in>set ks \<longleftrightarrow> (\<exists>t. prime_factor t \<and> n=k*t)"
  shows "exact_population d n = exclusion_count d n ks"
proof -
  have test: "exact_period d x n \<longleftrightarrow> returns d x n \<and> (\<forall>j\<in>set ks. \<not>returns d x j)" for x
    by (simp only: prime_index_period_test[OF hd hn] Ball_def cuts; blast)
  show ?thesis by (simp only: exact_population_def exact_period_certificate[symmetric] return_exclusion_count[OF hd] excluded_population_def test)
qed

definition population_factors :: "nat \<Rightarrow> nat \<times> nat" where
  "population_factors n = (if n mod 2=1 then (return_gcd n,odd_primitive_factor n)
    else if (n div 2) mod 2=1 then (let l=fst (orbit advance (2,1) (n div 2)) in (l,l))
    else (fib (n div 2),5*fib (n div 2)))"

lemma return_population_factors:
  assumes hd: "0<d"
  shows "return_population d n=gcd d (fst (population_factors n))*gcd d (snd (population_factors n))"
  by (simp add: return_population_formula[OF hd] fixed_pair_count_def population_factors_def
    Let_def power2_eq_square split: if_splits)

lemma gcd_modulus_lift:
  fixes d s t :: nat assumes hd: "0<d"
  shows "gcd (d*t) s=gcd d s*gcd t (s div gcd d s)"
proof -
  let ?g="gcd d s"
  have cp: "coprime (s div ?g) (d div ?g)" using div_gcd_coprime[of d s] hd coprime_commute by auto
  have da: "?g*(d div ?g)=d" and sb: "?g*(s div ?g)=s" by simp_all
  have "gcd (d*t) s=gcd (?g*((d div ?g)*t)) (?g*(s div ?g))"
    by (simp only: mult.assoc[symmetric] da sb)
  also have "...=?g*gcd t (s div ?g)"
    by (simp only: gcd_mult_distrib_nat[symmetric] gcd_mult_left_left_cancel[OF cp])
  finally show ?thesis .
qed

lemma return_population_lift:
  assumes hd: "0<d" and ht: "0<t"
  shows "return_population (d*t) n=return_population d n*
    (gcd t (fst (population_factors n) div gcd d (fst (population_factors n)))*
     gcd t (snd (population_factors n) div gcd d (snd (population_factors n))))"
  by (simp only: return_population_factors[OF mult_pos_pos[OF hd ht]] return_population_factors[OF hd]
    gcd_modulus_lift[OF hd]; simp add: ac_simps)

lemma return_population_coprime_product:
  assumes hd: "0<d" and ht: "0<t" and unit: "coprime d t"
  shows "return_population (d*t) n=return_population d n*return_population t n"
proof -
  have split: "gcd (d*t) s=gcd d s*gcd t s" for s
  proof -
    let ?g="gcd d s"
    have cp: "coprime t ?g" using unit by (metis coprime_commute coprime_divisors dvd_refl gcd_dvd1)
    have eq: "gcd t (?g*(s div ?g))=gcd t (s div ?g)"
      by (rule gcd_mult_right_left_cancel[OF cp])
    have "gcd t s=gcd t (s div ?g)" using eq by simp
    then show ?thesis using gcd_modulus_lift[OF hd, of t s] by argo
  qed
  show ?thesis by (simp only: return_population_factors[OF mult_pos_pos[OF hd ht]]
    return_population_factors[OF hd] return_population_factors[OF ht] split; simp add: ac_simps)
qed

lemma return_population_prime_multiplier:
  assumes hd: "0<d" and prime: "prime_factor p"
  shows "return_population (d*p) n=return_population d n \<or>
    return_population (d*p) n=return_population d n*p \<or>
    return_population (d*p) n=return_population d n*p^2"
proof -
  have hp: "0<p" using prime unfolding prime_factor_def by arith
  have f: "gcd p x=1 \<or> gcd p x=p" for x using prime unfolding prime_factor_def by simp
  show ?thesis using f[of "fst (population_factors n) div gcd d (fst (population_factors n))"]
    f[of "snd (population_factors n) div gcd d (snd (population_factors n))"]
    by (auto simp: return_population_lift[OF hd hp] power2_eq_square)
qed

lemma population_factors_ordered:
  assumes hn: "0<n"
  shows "0<fst (population_factors n) \<and> 0<snd (population_factors n) \<and>
    fst (population_factors n) dvd snd (population_factors n)"
proof (cases "n mod 2=1")
  case True
  have ix: "Suc (2*(n div 2))=n" using True by presburger
  obtain h where h: "0<return_gcd n" "0<h" "odd_primitive_factor n=return_gcd n*h"
    using odd_matrix_data[of "n div 2", unfolded ix] by blast
  then show ?thesis by (simp add: population_factors_def True)
next
  case False
  have pos: "0<n div 2" using False hn by presburger
  have fp: "0<fib (n div 2)" using pos delay_fib_pos by (cases "n div 2"; auto)
  have lp: "0<fst (orbit advance (2,1) (n div 2))" unfolding lucas_half_trace
    using delay_fib_pos[of "n div 2"] half_fib_le[of "n div 2"] by arith
  show ?thesis unfolding population_factors_def
    by (simp only: if_not_P[OF False]; use fp lp in \<open>auto simp: Let_def\<close>)
qed

lemma population_count_square:
  fixes x s :: nat assumes hx: "0<x"
  shows "gcd (x*gcd x s) (s*s)=gcd x s*gcd x s"
proof -
  let ?g="gcd x s" and ?a="x div gcd x s" and ?b="s div gcd x s"
  have unit: "coprime ?a ?b" using div_gcd_coprime[of x s] hx by auto
  have xa: "?g*?a=x" and sb: "?g*?b=s" by simp_all
  have left: "x*?g=(?g*?g)*?a" by (simp only: mult.assoc xa; simp add: ac_simps)
  have right: "s*s=(?g*?g)*(?b*?b)"
    using sb by (metis mult.assoc mult.left_commute)
  show ?thesis by (simp only: left right gcd_mult_distrib_nat[symmetric]; simp add: unit)
qed

lemma return_population_signature:
  assumes hd: "0<d" and hn: "0<n"
  shows "gcd (return_population d n) (fst (population_factors n)*fst (population_factors n)) =
    gcd d (fst (population_factors n))*gcd d (fst (population_factors n))"
proof -
  let ?s="fst (population_factors n)" and ?u="snd (population_factors n)"
  have nested: "gcd (gcd d ?u) ?s=gcd d ?s" using population_factors_ordered[OF hn]
    by (simp add: gcd.assoc)
  have pos: "0<gcd d ?u" using hd by simp
  show ?thesis using population_count_square[OF pos, of ?s]
    by (simp only: nested return_population_factors[OF hd]; simp add: mult.commute)
qed

lemma return_population_equal_iff:
  assumes hd: "0<d" and he: "0<e" and hn: "0<n"
  shows "return_population d n=return_population e n \<longleftrightarrow>
    gcd d (snd (population_factors n))=gcd e (snd (population_factors n))"
proof -
  let ?s="fst (population_factors n)" and ?u="snd (population_factors n)"
  have nested: "gcd (gcd k ?u) ?s=gcd k ?s" for k using population_factors_ordered[OF hn]
    by (simp add: gcd.assoc)
  show ?thesis
  proof
    assume eq: "return_population d n=return_population e n"
    have sq: "(gcd d ?s)^2=(gcd e ?s)^2" using return_population_signature[OF hd hn]
      return_population_signature[OF he hn] eq by (simp only: power2_eq_square; argo)
    have small: "gcd d ?s=gcd e ?s" using sq by simp
    show "gcd d ?u=gcd e ?u" using eq hd he by (simp add: return_population_factors small)
  next
    assume eq: "gcd d ?u=gcd e ?u"
    have small: "gcd d ?s=gcd e ?s" using nested eq by metis
    show "return_population d n=return_population e n"
      by (simp only: return_population_factors[OF hd] return_population_factors[OF he] eq small)
  qed
qed

lemma return_population_maximum:
  assumes hd: "0<d" and hn: "0<n"
  shows "return_population d n \<le> fst (population_factors n)*snd (population_factors n) \<and>
    (return_population d n=fst (population_factors n)*snd (population_factors n) \<longleftrightarrow> snd (population_factors n) dvd d)"
proof -
  let ?s="fst (population_factors n)" and ?u="snd (population_factors n)"
  have ord: "0<?s" "0<?u" "?s dvd ?u" using population_factors_ordered[OF hn] by auto
  have peak: "return_population ?u n=?s*?u" by (simp add: return_population_factors ord)
  have bound: "return_population d n\<le>?s*?u" by (simp only: return_population_factors[OF hd]; rule mult_mono; simp add: ord gcd_le2_nat)
  have iff: "gcd d ?u=?u \<longleftrightarrow> ?u dvd d" using gcd_dvd1[of d ?u] by (auto; argo)
  show ?thesis using return_population_equal_iff[OF hd ord(2) hn] bound peak iff by auto
qed

lemma return_population_modulus_period:
  assumes hn: "0<n"
  shows "(\<forall>d>0. return_population (d+h) n=return_population d n) \<longleftrightarrow> snd (population_factors n) dvd h"
proof -
  let ?u="snd (population_factors n)"
  have hu: "0<?u" using population_factors_ordered[OF hn] by simp
  show ?thesis
  proof
    assume all: "\<forall>d>0. return_population (d+h) n=return_population d n"
    have hit: "return_population (?u+h) n=return_population ?u n" using all hu by blast
    have pos: "0<?u+h" using hu by arith
    have "gcd (?u+h) ?u=?u" using hit return_population_equal_iff[OF pos hu hn] by simp
    then have "?u dvd (?u+h)" using gcd_dvd1[of "?u+h" ?u] by argo
    then show "?u dvd h" by simp
  next
    assume dvd: "?u dvd h"
    obtain k where k: "h=?u*k" using dvd unfolding dvd_def by blast
    have shift: "gcd (d+h) ?u=gcd d ?u" for d
      using gcd_add_mult[of ?u k d] by (simp only: k; metis add.commute gcd.commute mult.commute)
    show "\<forall>d>0. return_population (d+h) n=return_population d n"
      by (intro allI impI; subst return_population_equal_iff; simp add: hn shift)
  qed
qed

lemma return_population_inverse_class:
  assumes hd: "0<d" and he: "0<e" and hn: "0<n" and dv: "e dvd snd (population_factors n)"
  shows "return_population d n=e*gcd e (fst (population_factors n)) \<longleftrightarrow> gcd d (snd (population_factors n))=e"
proof -
  have reduced: "return_population e n=e*gcd e (fst (population_factors n))"
    by (simp add: return_population_factors[OF he] dv mult.commute)
  show ?thesis using return_population_equal_iff[OF hd he hn] reduced dv by simp
qed

end
