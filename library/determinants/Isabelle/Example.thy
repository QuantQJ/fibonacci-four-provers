theory Example imports Main begin

definition follows :: "int \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> bool" where
  "follows p q u \<longleftrightarrow> (\<forall>n. u (Suc (Suc n)) = p*u (Suc n) + q*u n)"
definition det :: "(nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> int" where
  "det u v n = u n*v (Suc n) - u (Suc n)*v n"

locale common_recurrence =
  fixes p q :: int and u v :: "nat \<Rightarrow> int"
  assumes hu: "follows p q u" and hv: "follows p q v"
begin

lemma det_step: "det u v (Suc n) = -q * det u v n"
  using hu hv by (simp add: follows_def det_def algebra_simps)
lemma det_shift: "det u v (n+k) = (-q)^k * det u v n"
  by (induction k) (simp_all add: det_step power_Suc ac_simps)
lemma det_initial: "det u v n = (-q)^n * (u 0*v 1-u 1*v 0)"
  using det_shift[where n=0 and k=n] by (simp add: det_def)
lemma det_zero_persists: "det u v n = 0 \<Longrightarrow> det u v (n+k) = 0"
  by (simp add: det_shift)
end

lemma cassini_general:
  assumes h: "follows p q u"
  shows "u n*u (Suc (Suc n)) - u (Suc n)^2 = (-q)^n * (u 0*u 2-u 1^2)"
proof -
  interpret C: common_recurrence p q u "\<lambda>i. u (Suc i)"
    using h by unfold_locales (auto simp: follows_def)
  from C.det_initial[where n=n] show ?thesis
    by (simp add: det_def power2_eq_square numeral_eq_Suc)
qed

lemma quadratic_invariant:
  assumes h: "follows p q u"
  shows "u (Suc n)^2-p*u n*u (Suc n)-q*(u n)^2 =
    (-q)^n*(u 1^2-p*u 0*u 1-q*(u 0)^2)"
proof -
  have rec: "u (Suc (Suc j)) = p*u (Suc j)+q*u j" for j
    using h by (simp add: follows_def)
  have init: "u 2 = p*u 1+q*u 0" using rec[of 0] by (simp add: numeral_eq_Suc)
  from cassini_general[OF h, of n] show ?thesis
    by (simp only: rec init; simp add: algebra_simps power2_eq_square)
qed

fun seq :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "seq a b 0 = a"
| "seq a b (Suc 0) = b"
| "seq a b (Suc (Suc n)) = seq a b n + seq a b (Suc n)"
abbreviation fib where "fib \<equiv> seq 0 1"
abbreviation lucas where "lucas \<equiv> seq 2 1"

lemma seq_follows: "follows 1 1 (seq a b)" by (simp add: follows_def add.commute)
lemma fib_cassini: "fib n*fib (Suc (Suc n))-fib (Suc n)^2 = -((-1::int)^n)"
  using cassini_general[OF seq_follows[of 0 1], of n] by (simp add: numeral_eq_Suc)
lemma lucas_cassini: "lucas n*lucas (Suc (Suc n))-lucas (Suc n)^2 = 5*(-1::int)^n"
  using cassini_general[OF seq_follows[of 2 1], of n] by (simp add: numeral_eq_Suc)
lemma fib_lucas_det: "det fib lucas n = -2*(-1::int)^n"
proof -
  interpret C: common_recurrence 1 1 fib lucas by unfold_locales (rule seq_follows)+
  from C.det_initial[of n] show ?thesis by (simp add: mult.commute)
qed
lemma docagne: "fib (m+n)*fib (Suc n)-fib (Suc (m+n))*fib n = (-1::int)^n*fib m"
proof -
  interpret C: common_recurrence 1 1 "\<lambda>i. fib (m+i)" fib
    by unfold_locales (simp_all add: follows_def add.commute)
  from C.det_initial[of n] show ?thesis by (simp add: det_def)
qed
lemma det_gap:
  assumes hu: "follows 1 1 u" and hv: "follows 1 1 v"
  shows "u n*v (n+r)-u (n+r)*v n = fib r*det u v n"
proof -
  let ?D = "\<lambda>k. u n*v (n+k)-u (n+k)*v n"
  have step: "?D (Suc (Suc k)) = ?D k + ?D (Suc k)" for k
    using hu hv by (simp add: follows_def algebra_simps)
  have pair: "?D r = fib r*det u v n \<and> ?D (Suc r) = fib (Suc r)*det u v n"
  proof (induction r)
    case 0 then show ?case by (simp add: det_def)
  next
    case (Suc r)
    have a: "?D r = fib r*det u v n" and b: "?D (Suc r) = fib (Suc r)*det u v n"
      using Suc.IH by blast+
    have c: "?D (Suc (Suc r)) = fib (Suc (Suc r))*det u v n"
      by (subst step, simp only: a b seq.simps distrib_right)
    from b c show ?case by blast
  qed
  from pair show ?thesis by simp
qed
lemma vajda: "fib (n+i)*fib (n+j)-fib n*fib (n+i+j) = (-1::int)^n*fib i*fib j"
proof -
  have shift: "follows 1 1 (\<lambda>k. fib (i+k))" by (simp add: follows_def add.commute)
  from det_gap[OF shift seq_follows[of 0 1], of n j] docagne[of i n] show ?thesis
    by (simp add: det_def add.assoc add.left_commute add.commute mult.commute mult.left_commute mult.assoc)
qed
lemma catalan: "fib (n+r)^2-fib n*fib (n+2*r) = (-1::int)^n*(fib r)^2"
  using vajda[of n r r] by (simp add: power2_eq_square mult_2 add.assoc mult.assoc)

definition cross :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where "cross a b c d = b*c-a*d"
definition inside where "inside a b p q c d \<longleftrightarrow> 0<cross a b p q \<and> 0<cross p q c d"
definition between where "between a b p q c d \<longleftrightarrow> inside a b p q c d \<or> inside c d p q a b"

lemma neighbor_coordinates:
  assumes unit: "cross a b c d=1"
  shows "p=a*cross p q c d+c*cross a b p q \<and> q=b*cross p q c d+d*cross a b p q"
proof -
  have "a*cross p q c d+c*cross a b p q=p*cross a b c d"
    "b*cross p q c d+d*cross a b p q=q*cross a b c d" by (simp_all add: cross_def algebra_simps)
  with unit show ?thesis by simp
qed
lemma neighbor_inverse:
  assumes unit: "cross a b c d=1"
  shows "cross (a*u+c*v) (b*u+d*v) c d=u \<and> cross a b (a*u+c*v) (b*u+d*v)=v"
proof -
  have "cross (a*u+c*v) (b*u+d*v) c d=u*cross a b c d"
    "cross a b (a*u+c*v) (b*u+d*v)=v*cross a b c d" by (simp_all add: cross_def algebra_simps)
  with unit show ?thesis by simp
qed
lemma interval_parameterization:
  assumes unit: "cross a b c d=1"
  shows "inside a b p q c d \<longleftrightarrow> (\<exists>u v. 0<u \<and> 0<v \<and> p=a*u+c*v \<and> q=b*u+d*v)"
proof
  assume "inside a b p q c d"
  with neighbor_coordinates[OF unit, of p q] show "\<exists>u v. 0<u \<and> 0<v \<and> p=a*u+c*v \<and> q=b*u+d*v"
    unfolding inside_def by blast
next
  assume "\<exists>u v. 0<u \<and> 0<v \<and> p=a*u+c*v \<and> q=b*u+d*v"
  then obtain u v where uv: "0<u" "0<v" "p=a*u+c*v" "q=b*u+d*v" by blast
  show "inside a b p q c d" using neighbor_inverse[OF unit, of u v] uv by (simp add: inside_def)
qed
lemma mediant_children:
  "cross a b (a+c) (b+d)=cross a b c d \<and> cross (a+c) (b+d) c d=cross a b c d"
  by (simp add: cross_def algebra_simps)
lemma mediant_compare: "cross (a+c) (b+d) p q=cross a b p q-cross p q c d"
  by (simp add: cross_def algebra_simps)

lemma neighbor_minimum:
  assumes hb: "0<b" and hd: "0<d" and unit: "cross a b c d=1" and gap: "inside a b p q c d"
  shows "b+d\<le>q \<and> (q=b+d \<longrightarrow> p=a+c)"
proof -
  obtain u v where uv: "0<u" "0<v" "p=a*u+c*v" "q=b*u+d*v"
    using interval_parameterization[OF unit] gap by blast
  have u: "1\<le>u" and v: "1\<le>v" using uv by linarith+
  have bu: "b\<le>b*u" and dv: "d\<le>d*v"
    using mult_left_mono[OF u, of b] mult_left_mono[OF v, of d] hb hd by simp_all
  show ?thesis
  proof (intro conjI impI)
    show "b+d\<le>q" using uv bu dv by linarith
    assume eq: "q=b+d"
    then have "b*u=b" "d*v=d" using uv bu dv by linarith+
    then have "b*(u-1)=0" "d*(v-1)=0" by (simp_all add: algebra_simps)
    then have "u=1" "v=1" using hb hd by auto
    then show "p=a+c" using uv by simp
  qed
qed
lemma oriented:
  assumes "0<b" "0<d" "0<q" "inside a b p q c d"
  shows "0<cross a b c d"
proof -
  have eq: "q*cross a b c d=b*cross p q c d+d*cross a b p q" by (simp add: cross_def algebra_simps)
  have "0<b*cross p q c d" "0<d*cross a b p q" using assms unfolding inside_def
    by (auto intro!: mult_pos_pos)
  then have "0<q*cross a b c d" unfolding eq by linarith
  with assms show ?thesis by (simp add: zero_less_mult_iff)
qed
lemma unsigned_minimum:
  assumes hb: "0<b" and hd: "0<d" and hq: "0<q" and unit: "cross a b c d=1 \<or> cross a b c d= -1"
    and gap: "between a b p q c d"
  shows "b+d\<le>q \<and> (q=b+d \<longrightarrow> p=a+c)"
proof -
  from gap consider (fw) "inside a b p q c d" | (bw) "inside c d p q a b" unfolding between_def by blast
  then show ?thesis
  proof cases
    case fw
    have "cross a b c d=1" using unit oriented[OF hb hd hq fw] by linarith
    from neighbor_minimum[OF hb hd this fw] show ?thesis .
  next
    case bw
    have swap: "cross c d a b= -cross a b c d" by (simp add: cross_def algebra_simps)
    have "cross c d a b=1" using unit oriented[OF hd hb hq bw] swap by linarith
    from neighbor_minimum[OF hd hb this bw] show ?thesis by (simp add: add.commute)
  qed
qed
lemma fib_positive: "0<fib (Suc n)"
proof -
  have "0<fib (Suc n) \<and> 0<fib (Suc (Suc n))" by (induction n) auto
  then show ?thesis by simp
qed
lemma fib_fraction_unit:
  "cross (fib (Suc (Suc n))) (fib (Suc n)) (fib (Suc (Suc (Suc n)))) (fib (Suc (Suc n)))=(-1::int)^n"
  using fib_cassini[of "Suc n"] by (simp only: cross_def power2_eq_square power_Suc; simp)
lemma unit_sign: "(-1::int)^n=1 \<or> (-1::int)^n= -1" by (induction n) auto
definition fib_gap where
  "fib_gap n p q \<longleftrightarrow> between (fib (Suc (Suc n))) (fib (Suc n)) p q (fib (Suc (Suc (Suc n)))) (fib (Suc (Suc n)))"
lemma fib_mediant_inside: "fib_gap n (fib (Suc (Suc (Suc (Suc n))))) (fib (Suc (Suc (Suc n))))"
proof -
  let ?a = "fib (Suc (Suc n))" and ?b = "fib (Suc n)" and ?c = "fib (Suc (Suc (Suc n)))"
  have det: "cross ?a ?b ?c ?a = 1 \<or> cross ?a ?b ?c ?a = -1" using fib_fraction_unit unit_sign by metis
  have swap: "cross x y z w= -cross z w x y" for x y z w by (simp add: cross_def algebra_simps)
  have "between ?a ?b (?a+?c) (?b+?a) ?c ?a"
    using mediant_children[of ?a ?b ?c ?a] det swap[of ?c ?a "?a+?c" "?b+?a"] swap[of "?a+?c" "?b+?a" ?a ?b]
    unfolding between_def inside_def by linarith
  then show ?thesis unfolding fib_gap_def by (simp only: seq.simps)
qed
lemma fib_fraction_minimum:
  assumes hq: "0<q" and gap: "fib_gap n p q"
  shows "fib (Suc (Suc (Suc n)))\<le>q \<and> (q=fib (Suc (Suc (Suc n))) \<longrightarrow> p=fib (Suc (Suc (Suc (Suc n)))))"
proof -
  have unit: "cross (fib (Suc (Suc n))) (fib (Suc n)) (fib (Suc (Suc (Suc n)))) (fib (Suc (Suc n)))=1 \<or>
    cross (fib (Suc (Suc n))) (fib (Suc n)) (fib (Suc (Suc (Suc n)))) (fib (Suc (Suc n)))= -1"
    by (simp only: fib_fraction_unit unit_sign)
  from unsigned_minimum[OF fib_positive fib_positive hq unit gap[unfolded fib_gap_def]]
  show ?thesis unfolding seq.simps by blast
qed
lemma fib_fraction_threshold:
  "(\<exists>p q. 0<q \<and> q\<le>cap \<and> fib_gap n p q) \<longleftrightarrow> fib (Suc (Suc (Suc n)))\<le>cap"
proof
  assume "\<exists>p q. 0<q \<and> q\<le>cap \<and> fib_gap n p q"
  then obtain p q where h: "0<q" "q\<le>cap" "fib_gap n p q" by blast
  then show "fib (Suc (Suc (Suc n)))\<le>cap" using fib_fraction_minimum[OF h(1,3)] by linarith
next
  assume "fib (Suc (Suc (Suc n)))\<le>cap"
  with fib_mediant_inside[of n] fib_positive[of "Suc (Suc n)"]
  show "\<exists>p q. 0<q \<and> q\<le>cap \<and> fib_gap n p q" by blast
qed

lemma denominator_spectrum:
  assumes unit: "cross a b c d=1"
  shows "(\<exists>p. inside a b p q c d) \<longleftrightarrow> (\<exists>i j. 0\<le>i \<and> 0\<le>j \<and> q=b+d+b*i+d*j)"
proof
  assume "\<exists>p. inside a b p q c d"
  then obtain u v where pos: "0<u" "0<v" and eq: "q=b*u+d*v"
    using interval_parameterization[OF unit] by blast
  have "0\<le>u-1" "0\<le>v-1" using pos by linarith+
  moreover have "q=b+d+b*(u-1)+d*(v-1)" using eq by (simp add: algebra_simps)
  ultimately show "\<exists>i j. 0\<le>i \<and> 0\<le>j \<and> q=b+d+b*i+d*j" by blast
next
  assume "\<exists>i j. 0\<le>i \<and> 0\<le>j \<and> q=b+d+b*i+d*j"
  then obtain i j where pos: "0\<le>i" "0\<le>j" and eq: "q=b+d+b*i+d*j" by blast
  have "0<i+1" "0<j+1" using pos by linarith+
  moreover have "q=b*(i+1)+d*(j+1)" using eq by (simp add: algebra_simps)
  ultimately show "\<exists>p. inside a b p q c d" using interval_parameterization[OF unit] by metis
qed
lemma coordinate_divisors:
  assumes unit: "cross a b c d=1"
  shows "(k dvd a*u+c*v \<and> k dvd b*u+d*v) \<longleftrightarrow> (k dvd u \<and> k dvd v)"
proof
  assume h: "k dvd a*u+c*v \<and> k dvd b*u+d*v"
  let ?p="a*u+c*v" and ?q="b*u+d*v"
  have "k dvd cross ?p ?q c d" "k dvd cross a b ?p ?q" using h
    unfolding cross_def by (auto intro: dvd_diff dvd_mult2 dvd_mult)
  with neighbor_inverse[OF unit, of u v] show "k dvd u \<and> k dvd v" by simp
next
  assume "k dvd u \<and> k dvd v"
  then show "k dvd a*u+c*v \<and> k dvd b*u+d*v" by (auto intro: dvd_add dvd_mult)
qed
lemma second_denominator:
  assumes hb: "0<b" and hd: "0<d" and unit: "cross a b c d=1"
  shows "(\<exists>p. inside a b p (b+d+min b d) c d) \<and>
    (\<forall>p q. inside a b p q c d \<longrightarrow> b+d<q \<longrightarrow> b+d+min b d\<le>q)"
proof
  have repr: "\<exists>i j. (0::int)\<le>i \<and> 0\<le>j \<and> b+d+min b d=b+d+b*i+d*j"
  proof (cases "b\<le>d")
    case True show ?thesis by (rule exI[of _ 1], rule exI[of _ 0], simp add: True)
  next
    case False show ?thesis by (rule exI[of _ 0], rule exI[of _ 1], simp add: False min_def)
  qed
  then show "\<exists>p. inside a b p (b+d+min b d) c d" using denominator_spectrum[OF unit] by blast
  show "\<forall>p q. inside a b p q c d \<longrightarrow> b+d<q \<longrightarrow> b+d+min b d\<le>q"
  proof (intro allI impI)
    fix p q assume gap: "inside a b p q c d" and more: "b+d<q"
    obtain i j where hi: "0\<le>i" and hj: "0\<le>j" and eq: "q=b+d+b*i+d*j"
      using denominator_spectrum[OF unit, of q] gap by blast
    show "b+d+min b d\<le>q"
    proof (cases "i=0")
      case True
      have "j\<noteq>0" using more eq True by auto
      then have "1\<le>j" using hj by linarith
      then have "d\<le>d*j" using mult_left_mono[of 1 j d] hd by simp
      with True eq show ?thesis by simp
    next
      case False
      then have "1\<le>i" using hi by linarith
      then have "b\<le>b*i" using mult_left_mono[of 1 i b] hb by simp
      moreover have "0\<le>d*j" using hd hj by (simp add: mult_nonneg_nonneg)
      ultimately show ?thesis using eq min.cobounded1[of b d] by linarith
    qed
  qed
qed

fun weights :: "bool list \<Rightarrow> int \<times> int" where
  "weights [] = (1,1)"
| "weights (side#rest) = (let u=fst (weights rest); v=snd (weights rest)
    in if side then (u,u+v) else (u+v,v))"
fun search :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool list" where
  "search 0 u v = []"
| "search (Suc n) u v = (if v<u then False # search n (u-v) v
    else if u<v then True # search n u (v-u) else [])"
fun walk :: "bool list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<times> int" where
  "walk [] a b c d = (a+c,b+d)"
| "walk (side#rest) a b c d = (if side then walk rest (a+c) (b+d) c d else walk rest a b (a+c) (b+d))"
definition primitive where "primitive (p::int) q \<longleftrightarrow> (\<forall>k. 0<k \<longrightarrow> k dvd p \<longrightarrow> k dvd q \<longrightarrow> k=1)"

lemma weights_positive: "0<fst (weights path) \<and> 0<snd (weights path)"
  by (induction path) (auto simp: Let_def split: if_splits)
lemma search_weights:
  assumes "length path\<le>fuel"
  shows "search fuel (fst (weights path)) (snd (weights path))=path"
using assms proof (induction path arbitrary: fuel)
  case Nil then show ?case by (cases fuel) auto
next
  case (Cons side rest)
  obtain n where f: "fuel=Suc n" using Cons.prems by (cases fuel) auto
  have recover: "search n (fst (weights rest)) (snd (weights rest))=rest"
    using Cons.IH Cons.prems f by simp
  show ?case using weights_positive[of rest] by (cases side; simp add: f Let_def recover)
qed
lemma weights_injective:
  assumes "weights x=weights y" shows "x=y"
proof -
  let ?n="length x+length y"
  have "x=search ?n (fst (weights x)) (snd (weights x))" by (rule sym, rule search_weights) simp
  also have "...=search ?n (fst (weights y)) (snd (weights y))" by (simp only: assms)
  also have "...=y" by (rule search_weights) simp
  finally show ?thesis .
qed
lemma search_reconstruct:
  assumes "0<u" "0<v" "primitive u v" "u+v\<le>int fuel+1"
  shows "weights (search fuel u v)=(u,v)"
using assms proof (induction fuel arbitrary: u v)
  case 0 then show ?case by simp
next
  case (Suc n)
  consider (L) "v<u" | (R) "u<v" | (E) "u=v" by linarith
  then show ?case
  proof cases
    case L
    have prim: "primitive (u-v) v"
    proof (unfold primitive_def, intro allI impI)
      fix k assume k: "0<k" "k dvd u-v" "k dvd v"
      have "k dvd (u-v)+v" using k by (intro dvd_add) auto
      with k Suc.prems show "k=1" unfolding primitive_def by auto
    qed
    have "weights (search n (u-v) v)=(u-v,v)" using Suc.IH[of "u-v" v] Suc.prems L prim by auto
    with L show ?thesis by (simp add: Let_def)
  next
    case R
    have prim: "primitive u (v-u)"
    proof (unfold primitive_def, intro allI impI)
      fix k assume k: "0<k" "k dvd u" "k dvd v-u"
      have "k dvd (v-u)+u" using k by (intro dvd_add) auto
      with k Suc.prems show "k=1" unfolding primitive_def by auto
    qed
    have "weights (search n u (v-u))=(u,v-u)" using Suc.IH[of u "v-u"] Suc.prems R prim by auto
    with R show ?thesis by (simp add: Let_def)
  next
    case E
    have "u=1" using Suc.prems(3)[unfolded primitive_def, rule_format, of u] Suc.prems E by simp
    with E show ?thesis by simp
  qed
qed
lemma weights_primitive: "primitive (fst (weights path)) (snd (weights path))"
proof (induction path)
  case Nil then show ?case by (auto simp: primitive_def)
next
  case (Cons side rest)
  have cancel: "k dvd y" if "k dvd x+y" "k dvd x" for k x y :: int
  proof -
    have "k dvd (x+y)-x" using that by (intro dvd_diff) auto
    then show ?thesis by simp
  qed
  show ?case using Cons.IH unfolding primitive_def
    by (cases side; simp only: weights.simps Let_def if_True if_False fst_conv snd_conv;
        metis cancel add.commute)
qed
lemma walk_coordinates: "walk path a b c d =
  (a*fst (weights path)+c*snd (weights path),b*fst (weights path)+d*snd (weights path))"
  by (induction path arbitrary: a b c d) (auto simp: Let_def algebra_simps)
definition fraction_path where "fraction_path a b p q c d =
  (let u=cross p q c d; v=cross a b p q in search (nat (u+v)) u v)"
lemma fraction_search:
  assumes unit: "cross a b c d=1" and gap: "inside a b p q c d" and red: "primitive p q"
  shows "walk (fraction_path a b p q c d) a b c d=(p,q)"
proof -
  let ?u="cross p q c d" and ?v="cross a b p q"
  have hp: "p=a*?u+c*?v" and hq: "q=b*?u+d*?v" using neighbor_coordinates[OF unit, of p q] by blast+
  have prim: "primitive ?u ?v" unfolding primitive_def
  proof (intro allI impI)
    fix k assume hk: "0<k" "k dvd ?u" "k dvd ?v"
    have "k dvd p \<and> k dvd q" using hp hq coordinate_divisors[OF unit, of k ?u ?v] hk by metis
    with red hk show "k=1" unfolding primitive_def by blast
  qed
  have pos: "0<?u" "0<?v" using gap by (simp_all add: inside_def)
  have recovered: "weights (search (nat (?u+?v)) ?u ?v)=(?u,?v)" by (rule search_reconstruct[OF pos prim]) simp
  show ?thesis by (simp only: fraction_path_def Let_def walk_coordinates recovered fst_conv snd_conv hp[symmetric] hq[symmetric])
qed
lemma walk_injective:
  assumes unit: "cross a b c d=1" and same: "walk x a b c d=walk y a b c d"
  shows "x=y"
proof -
  obtain u v where x: "weights x=(u,v)" by (cases "weights x")
  obtain s t where y: "weights y=(s,t)" by (cases "weights y")
  have eq: "a*u+c*v=a*s+c*t" "b*u+d*v=b*s+d*t" using same by (simp_all add: walk_coordinates x y)
  have "u=s \<and> v=t" using neighbor_inverse[OF unit, of u v] neighbor_inverse[OF unit, of s t] eq by metis
  with x y show ?thesis by (intro weights_injective) simp
qed
lemma walk_range:
  assumes unit: "cross a b c d=1"
  shows "(\<exists>path. walk path a b c d=(p,q)) \<longleftrightarrow> inside a b p q c d \<and> primitive p q"
proof
  assume "\<exists>path. walk path a b c d=(p,q)"
  then obtain path where path: "walk path a b c d=(p,q)" by blast
  obtain u v where w: "weights path=(u,v)" by (cases "weights path")
  have hp: "p=a*u+c*v" and hq: "q=b*u+d*v" using path by (simp_all add: walk_coordinates w)
  have pos: "0<u" "0<v" using weights_positive[of path] w by simp_all
  have gap: "inside a b p q c d" using interval_parameterization[OF unit] hp hq pos by blast
  have prim: "primitive u v" using weights_primitive[of path] w by simp
  have "primitive p q" unfolding primitive_def using prim[unfolded primitive_def] coordinate_divisors[OF unit] hp hq by metis
  with gap show "inside a b p q c d \<and> primitive p q" by blast
next
  assume "inside a b p q c d \<and> primitive p q"
  with fraction_search[OF unit, of p q] show "\<exists>path. walk path a b c d=(p,q)" by blast
qed

fun zigzag :: "nat \<Rightarrow> bool \<Rightarrow> bool list" where
  "zigzag 0 side=[]" | "zigzag (Suc n) side=side # zigzag n (\<not>side)"
lemma zigzag_weights:
  "weights (zigzag n True)=(fib (Suc n),fib (Suc (Suc n))) \<and>
   weights (zigzag n False)=(fib (Suc (Suc n)),fib (Suc n))"
  by (induction n) (auto simp: Let_def add.commute)
lemma zigzag_fractions:
  "walk (zigzag n True) 1 1 2 1=(fib (Suc (Suc (Suc (Suc n)))),fib (Suc (Suc (Suc n))))"
  using zigzag_weights[of n] by (simp add: walk_coordinates algebra_simps)

lemma zigzag_length: "length (zigzag n side)=n" by (induction n arbitrary: side) auto
lemma weights_envelope:
  "fst (weights path)\<le>fib (Suc (Suc (length path))) \<and> snd (weights path)\<le>fib (Suc (Suc (length path))) \<and>
   fst (weights path)+snd (weights path)\<le>fib (Suc (Suc (Suc (length path))))"
proof (induction path)
  case Nil then show ?case by simp
next
  case (Cons side rest)
  show ?case using Cons.IH weights_positive[of rest]
    by (cases side; simp only: weights.simps length_Cons Let_def if_True if_False fst_conv snd_conv seq.simps; linarith)
qed
definition peak where "peak n b d=min b d*fib (Suc n)+max b d*fib (Suc (Suc n))"
lemma walk_denominator_bound:
  assumes hb: "0\<le>b" and hd: "0\<le>d"
  shows "snd (walk path a b c d)\<le>peak (length path) b d"
proof -
  let ?n="length path" and ?u="fst (weights path)" and ?v="snd (weights path)"
  let ?x="fib (Suc ?n)" and ?y="fib (Suc (Suc ?n))"
  have u: "?u\<le>?y" and v: "?v\<le>?y" using weights_envelope[of path] by blast+
  have sum: "?u+?v\<le>?x+?y" using weights_envelope[of path] by (simp only: seq.simps; blast)
  show ?thesis
  proof (cases "b\<le>d")
    case True
    have total: "b*(?u+?v)\<le>b*(?x+?y)" using mult_left_mono[OF sum hb] .
    have extra: "(d-b)*?v\<le>(d-b)*?y" by (rule mult_left_mono[OF v]) (use True in simp)
    show ?thesis using total extra True by (simp add: peak_def walk_coordinates algebra_simps; linarith)
  next
    case False
    have total: "d*(?u+?v)\<le>d*(?x+?y)" using mult_left_mono[OF sum hd] .
    have extra: "(b-d)*?u\<le>(b-d)*?y" by (rule mult_left_mono[OF u]) (use False in simp)
    show ?thesis using total extra False by (simp add: peak_def walk_coordinates algebra_simps min_def max_def; linarith)
  qed
qed
lemma walk_denominator_maximum:
  assumes hb: "0\<le>b" and hd: "0\<le>d"
  shows "(\<exists>path. length path=n \<and> snd (walk path a b c d)=peak n b d) \<and>
    (\<forall>path. length path=n \<longrightarrow> snd (walk path a b c d)\<le>peak n b d)"
proof
  show "\<exists>path. length path=n \<and> snd (walk path a b c d)=peak n b d"
  proof (cases "b\<le>d")
    case True
    show ?thesis by (rule exI[of _ "zigzag n True"], simp add: zigzag_length walk_coordinates zigzag_weights[of n, THEN conjunct1] peak_def True)
  next
    case False
    show ?thesis by (rule exI[of _ "zigzag n False"], simp add: zigzag_length walk_coordinates zigzag_weights[of n, THEN conjunct2] peak_def min_def max_def False add.commute)
  qed
  show "\<forall>path. length path=n \<longrightarrow> snd (walk path a b c d)\<le>peak n b d"
    using walk_denominator_bound[OF hb hd, of _ a c] by blast
qed

lemma pell_bracket_errors:
  fixes d x y :: int assumes unit: "x^2-d*y^2=1"
  shows "cross (d*y) x x y=1 \<and> (d*y)^2-d*x^2= -d"
proof -
  have "(d*y)^2-d*x^2= -d*(x^2-d*y^2)" by (simp add: power2_eq_square algebra_simps)
  with unit show ?thesis by (simp add: cross_def power2_eq_square algebra_simps)
qed

lemma pell_bracket_norm:
  fixes d x y u v :: int assumes unit: "x^2-d*y^2=1"
  shows "(d*y*u+x*v)^2-d*(x*u+y*v)^2=v^2-d*u^2"
proof -
  have "(d*y*u+x*v)^2-d*(x*u+y*v)^2=(v^2-d*u^2)*(x^2-d*y^2)" by (simp add: power2_eq_square algebra_simps)
  with unit show ?thesis by simp
qed

lemma pell_bracket_parameterization:
  assumes unit: "x^2-d*y^2=1"
  shows "(inside (d*y) x p q x y \<and> p^2-d*q^2=r) \<longleftrightarrow>
    (\<exists>u v. 0<u \<and> 0<v \<and> p=d*y*u+x*v \<and> q=x*u+y*v \<and> v^2-d*u^2=r)"
  using interval_parameterization[OF pell_bracket_errors[OF unit, THEN conjunct1], of p q]
    pell_bracket_norm[OF unit] by metis

lemma pell_bracket_minimum:
  assumes hx: "0<x" and hy: "0<y" and unit: "x^2-d*y^2=1"
  shows "inside (d*y) x (d*y+x) (x+y) x y \<and>
    (\<forall>p q. inside (d*y) x p q x y \<longrightarrow> x+y\<le>q \<and> (q=x+y \<longrightarrow> p=d*y+x))"
proof -
  have det: "cross (d*y) x x y=1" using pell_bracket_errors[OF unit] by blast
  have "inside (d*y) x (d*y+x) (x+y) x y" using mediant_children[of "d*y" x x y] det by (simp add: inside_def)
  with neighbor_minimum[OF hx hy det] show ?thesis by blast
qed

lemma pell_bracket_spectrum:
  assumes unit: "x^2-d*y^2=1"
  shows "(\<exists>p. inside (d*y) x p q x y) \<longleftrightarrow> (\<exists>i j. 0\<le>i \<and> 0\<le>j \<and> q=x+y+x*i+y*j)"
  by (rule denominator_spectrum[OF pell_bracket_errors[OF unit, THEN conjunct1]])

lemma pell_bracket_refine:
  assumes hd: "0<d" and hx: "0<x" and hy: "0<y" and unit: "x^2-d*y^2=1"
  defines "X \<equiv> x^2+d*y^2" and "Y \<equiv> 2*x*y"
  shows "X^2-d*Y^2=1 \<and> inside (d*y) x (d*Y) X x y \<and> inside (d*y) x X Y x y"
proof -
  have det: "cross (d*y) x x y=1" using pell_bracket_errors[OF unit] by blast
  have "X^2-d*Y^2=(x^2-d*y^2)^2" by (simp add: X_def Y_def power2_eq_square algebra_simps)
  then have norm: "X^2-d*Y^2=1" by (simp add: unit)
  have left: "inside (d*y) x (d*Y) X x y"
    unfolding interval_parameterization[OF det]
    by (intro exI[of _ x] exI[of _ "d*y"] conjI; simp add: hx hy hd mult_pos_pos X_def Y_def power2_eq_square algebra_simps)
  have right: "inside (d*y) x X Y x y"
    unfolding interval_parameterization[OF det]
    by (intro exI[of _ y] exI[of _ x] conjI; simp add: hx hy X_def Y_def power2_eq_square algebra_simps)
  from norm left right show ?thesis by blast
qed

fun fundamental :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "fundamental p q 0=0" | "fundamental p q (Suc 0)=1"
| "fundamental p q (Suc (Suc n))=p*fundamental p q (Suc n)+q*fundamental p q n"

lemma general_gap:
  assumes hu: "follows p q u" and hv: "follows p q v"
  shows "u n*v (n+r)-u (n+r)*v n=fundamental p q r*det u v n"
proof -
  let ?D="\<lambda>r. u n*v (n+r)-u (n+r)*v n"
  have step: "?D (Suc (Suc k))=p*?D (Suc k)+q*?D k" for k
    using hu hv by (simp add: follows_def algebra_simps)
  have "?D k=fundamental p q k*det u v n \<and> ?D (Suc k)=fundamental p q (Suc k)*det u v n" for k
  proof (induction k)
    case 0 show ?case by (simp add: det_def)
  next
    case (Suc k)
    have a: "?D k=fundamental p q k*det u v n" and b: "?D (Suc k)=fundamental p q (Suc k)*det u v n"
      using Suc.IH by blast+
    have "?D (Suc (Suc k))=fundamental p q (Suc (Suc k))*det u v n"
      by (subst step; simp only: a b fundamental.simps; simp add: algebra_simps)
    with b show ?case by blast
  qed
  then show ?thesis by blast
qed

lemma shifted_minor:
  assumes hu: "follows p q u" and hv: "follows p q v"
  shows "u (i+n)*v (n+j)-u (i+n+j)*v n =
    (-q)^n*fundamental p q j*(u i*v 1-u (Suc i)*v 0)"
proof -
  have shift: "follows p q (\<lambda>k. u (i+k))" using hu by (simp add: follows_def)
  interpret C: common_recurrence p q "\<lambda>k. u (i+k)" v using shift hv by unfold_locales
  show ?thesis using general_gap[OF shift hv, of n j]
    by (simp only: C.det_initial; simp add: add.assoc mult.commute mult.left_commute mult.assoc)
qed

lemma recurrence_vajda:
  assumes hu: "follows p q u"
  shows "u (n+i)*u (n+j)-u n*u (n+i+j) =
    (-q)^n*fundamental p q i*fundamental p q j*(u 1^2-u 0*u 2)"
proof -
  have shift: "follows p q (\<lambda>k. u (Suc k))" using hu by (simp add: follows_def)
  have base: "u i*u 1-u (Suc i)*u 0=fundamental p q i*(u 1^2-u 0*u 2)"
    using general_gap[OF hu shift, of 0 i] by (simp add: det_def power2_eq_square numeral_eq_Suc algebra_simps)
  note h = shifted_minor[OF hu hu, of i n j]
  show ?thesis using h by (simp only: base; simp add: ac_simps)
qed

lemma recurrence_catalan:
  assumes hu: "follows p q u"
  shows "u (n+r)^2-u n*u (n+2*r)=(-q)^n*fundamental p q r^2*(u 1^2-u 0*u 2)"
  using recurrence_vajda[OF hu, of n r r] by (simp add: power2_eq_square mult_2 add.assoc mult.assoc)
end
