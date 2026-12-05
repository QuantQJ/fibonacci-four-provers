theory Example imports Main begin

type_synonym coords = "int \<times> int"
definition mul :: "coords \<Rightarrow> coords \<Rightarrow> coords" where
  "mul x y = (fst x*fst y + snd x*snd y, fst x*snd y + snd x*fst y + snd x*snd y)"
definition conj :: "coords \<Rightarrow> coords" where "conj x = (fst x+snd x, -snd x)"
definition norm :: "coords \<Rightarrow> int" where "norm x = (fst x)^2 + fst x*snd x - (snd x)^2"
definition trace :: "coords \<Rightarrow> int" where "trace x = 2*fst x + snd x"
primrec pow_pair :: "coords \<Rightarrow> nat \<Rightarrow> coords" where
  "pow_pair x 0 = (1,0)"
| "pow_pair x (Suc n) = mul (pow_pair x n) x"

lemma mul_one: "mul x (1,0) = x" by (simp add: mul_def)
lemma mul_comm: "mul x y = mul y x" by (simp add: mul_def algebra_simps)
lemma mul_assoc: "mul (mul x y) z = mul x (mul y z)" by (simp add: mul_def algebra_simps)
lemma conj_involution: "conj (conj x) = x" by (simp add: conj_def)
lemma conj_product: "conj (mul x y) = mul (conj x) (conj y)"
  by (simp add: conj_def mul_def algebra_simps)
lemma norm_conjugate: "mul x (conj x) = (norm x,0)"
  by (simp add: conj_def mul_def norm_def algebra_simps power2_eq_square)
lemma norm_product: "norm (mul x y) = norm x*norm y"
  by (simp add: norm_def mul_def algebra_simps power2_eq_square)
lemma discriminant: "(trace x)^2 - 4*norm x = 5*(snd x)^2"
  by (simp add: trace_def norm_def power2_eq_square algebra_simps)
lemma trace_square: "trace (mul x x) = (trace x)^2-2*norm x"
  by (simp add: trace_def mul_def norm_def power2_eq_square algebra_simps)
lemma trace_cube: "trace (mul (mul x x) x) = (trace x)^3 - 3*norm x*trace x"
  by (simp add: trace_def mul_def norm_def power3_eq_cube power2_eq_square algebra_simps)

lemma power_add: "pow_pair x (m+n) = mul (pow_pair x m) (pow_pair x n)"
  by (induction n) (simp_all add: mul_one mul_assoc)
lemma power_double: "pow_pair x (2*n) = mul (pow_pair x n) (pow_pair x n)"
  using power_add[of x n n] by (simp add: mult_2)
lemma power_odd: "pow_pair x (Suc (2*n)) = mul (mul (pow_pair x n) (pow_pair x n)) x"
  by (simp add: power_double)
lemma norm_power: "norm (pow_pair x n) = (norm x)^n"
proof (induction n)
  case 0 then show ?case by (simp add: norm_def)
next
  case (Suc n) then show ?case by (simp only: pow_pair.simps norm_product power_Suc mult.commute)
qed
fun fib :: "nat \<Rightarrow> int" where
  "fib 0 = 0" | "fib (Suc 0) = 1" | "fib (Suc (Suc n)) = fib n + fib (Suc n)"
lemma phi_power: "pow_pair (0,1) (Suc n) = (fib n, fib (Suc n))"
proof (induction n)
  case 0 then show ?case by (simp add: mul_def)
next
  case (Suc n)
  have "pow_pair (0,1) (Suc (Suc n)) = mul (pow_pair (0,1) (Suc n)) (0,1)" by simp
  with Suc show ?case by (simp only: fib.simps mul_def fst_conv snd_conv; simp)
qed

primrec digit_value :: "bool list \<Rightarrow> nat" where
  "digit_value [] = 0"
| "digit_value (b#bs) = (if b then Suc (2*digit_value bs) else 2*digit_value bs)"

lemma digit_value_bound: "digit_value bs < 2^length bs"
  by (induction bs) (auto simp: power_Suc split: if_splits)

fun binary_digits :: "nat \<Rightarrow> bool list" where
  "binary_digits n = (if n=0 then [] else odd n # binary_digits (n div 2))"
declare binary_digits.simps[simp del]

lemma decode_bits: "digit_value (binary_digits n) = n"
proof (induction n rule: less_induct)
  case (less n)
  show ?case
  proof (cases "n=0")
    case True then show ?thesis by (simp add: binary_digits.simps[of 0])
  next
    case False
    have smaller: "n div 2 < n" using False by simp
    have decoded: "digit_value (binary_digits (n div 2)) = n div 2" by (rule less.IH[OF smaller])
    show ?thesis by (subst binary_digits.simps, simp add: False decoded; presburger)
  qed
qed

lemma binary_width:
  assumes "0<n"
  shows "(2::nat)^length (binary_digits n) \<le> 2*n \<and> n < 2^length (binary_digits n)"
proof -
  have lower: "0<k \<Longrightarrow> (2::nat)^length (binary_digits k) \<le> 2*k" for k
  proof (induction k rule: less_induct)
    case (less k)
    have pos: "k \<noteq> 0" using less.prems by simp
    show ?case
    proof (cases "k div 2 = 0")
      case True with pos have "k=1" by presburger
      then show ?thesis by (rule ssubst, code_simp)
    next
      case False
      have ih: "(2::nat)^length (binary_digits (k div 2)) \<le> 2*(k div 2)"
        by (rule less.IH) (use pos False in auto)
      show ?thesis by (subst binary_digits.simps, simp add: pos power_Suc; use ih in presburger)
    qed
  qed
  show ?thesis using lower[OF assms] digit_value_bound[of "binary_digits n"] by (simp add: decode_bits)
qed

primrec binary_power :: "coords \<Rightarrow> bool list \<Rightarrow> coords" where
  "binary_power x [] = (1,0)"
| "binary_power x (b#bs) = (let half = binary_power x bs; square = mul half half
    in if b then mul square x else square)"

lemma binary_power_correct: "binary_power x bs = pow_pair x (digit_value bs)"
  by (induction bs) (auto simp: Let_def power_double split: if_splits)

definition fast_power where "fast_power x n = binary_power x (binary_digits n)"
lemma fast_power_correct: "fast_power x n = pow_pair x n"
  by (simp add: fast_power_def binary_power_correct decode_bits)

definition fast_fib_pair where "fast_fib_pair n =
  (let z = fast_power (0,1) n in (snd z, fst z + snd z))"
lemma fast_fib_pair_correct: "fast_fib_pair n = (fib n, fib (Suc n))"
  using phi_power[of n] by (simp add: fast_fib_pair_def Let_def fast_power_correct mul_def)

lemma fib_hundred: "(fib 100, fib 101) = (354224848179261915075, 573147844013817084101)"
proof -
  have "fast_fib_pair 100 = (354224848179261915075, 573147844013817084101)" by code_simp
  moreover have "(101::nat) = Suc 100" by simp
  ultimately show ?thesis by (simp only: fast_fib_pair_correct)
qed

lemma phi_coefficient: "snd (pow_pair (0,1) n) = fib n"
  by (cases n) (simp_all only: phi_power pow_pair.simps(1) fib.simps(1) snd_conv)
lemma phi_norm_sign: "norm (pow_pair (0,1) n) = (-1)^n"
  by (simp only: norm_power; simp add: norm_def)
lemma phi_trace_identity:
  "trace (pow_pair (0,1) n)^2 - 5*(fib n)^2 = 4*(-1)^n"
  using discriminant[of "pow_pair (0,1) n"] by (simp only: phi_norm_sign phi_coefficient; linarith)
lemma signs: "(-1::int)^n=1 \<or> (-1::int)^n= -1"
  by (induction n) (auto simp: power_Suc)
lemma phi_coordinates: "0\<le>fst (pow_pair (0,1) n) \<and> 0\<le>snd (pow_pair (0,1) n) \<and>
  0<fst (pow_pair (0,1) n)+snd (pow_pair (0,1) n)"
  proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n) then show ?case by (simp only: pow_pair.simps mul_def fst_conv snd_conv; simp; linarith)
qed
definition height :: "coords \<Rightarrow> int" where "height z = fst z+2*snd z"
lemma phi_height_strict: "strict_mono (\<lambda>n. height (pow_pair (0,1) n))"
proof -
  have "height (pow_pair (0,1) n) < height (pow_pair (0,1) (Suc n))" for n
    using phi_coordinates[of n] by (simp add: height_def mul_def; linarith)
  then show ?thesis by (subst strict_mono_Suc_iff) blast
qed

lemma golden_descent:
  assumes "0\<le>a" "0<b" "norm (a,b)=1 \<or> norm (a,b)= -1"
  shows "0\<le>b-a \<and> height (b-a,a) < height (a,b) \<and> norm (b-a,a)= -norm (a,b) \<and> mul (b-a,a) (0,1)=(a,b)"
proof -
  have le: "a\<le>b"
  proof (rule ccontr)
    assume "\<not>a\<le>b"
    then have gap: "0<(a-b)*(a+b)" and prod: "0<a*b"
      using assms by (intro mult_pos_pos; linarith)+
    from gap prod assms show False by (elim disjE; simp_all add: norm_def algebra_simps power2_eq_square; linarith)
  qed
  from le assms(2) show ?thesis by (simp add: height_def norm_def mul_def power2_eq_square algebra_simps)
qed

lemma reach_unit: "0\<le>a \<Longrightarrow> 0\<le>b \<Longrightarrow> norm (a,b)=1 \<or> norm (a,b)= -1 \<Longrightarrow> \<exists>n. pow_pair (0,1) n=(a,b)"
proof (induction "nat (height (a,b))" arbitrary: a b rule: less_induct)
  case less
  show ?case
  proof (cases "b=0")
    case True
    have "a=1" using less.prems True mult_nonneg_nonneg[OF less.prems(1) less.prems(1)]
      by (auto simp: norm_def power2_eq_square zmult_eq_1_iff; linarith)
    with True show ?thesis by (intro exI[where x=0]) simp
  next
    case False
    have pos: "0<b" using less.prems False by simp
    from golden_descent[OF less.prems(1) pos less.prems(3)]
    have lo: "0\<le>b-a" and small: "height (b-a,a)<height (a,b)"
      and flip: "norm (b-a,a)= -norm (a,b)" and recover: "mul (b-a,a) (0,1)=(a,b)" by auto
    have size: "nat (height (b-a,a)) < nat (height (a,b))" using lo small less.prems(1)
      by (simp add: height_def; linarith)
    have sign: "norm (b-a,a)=1 \<or> norm (b-a,a)= -1" using flip less.prems by linarith
    obtain n where hn: "pow_pair (0,1) n=(b-a,a)"
      using less.hyps[OF size lo less.prems(1) sign] by blast
    show ?thesis by (intro exI[where x="Suc n"]) (simp only: pow_pair.simps hn recover)
  qed
qed

lemma golden_units: "(0\<le>a \<and> 0\<le>b \<and> (norm (a,b)=1 \<or> norm (a,b)= -1)) \<longleftrightarrow> (\<exists>!n. pow_pair (0,1) n=(a,b))"
proof
  assume "0\<le>a \<and> 0\<le>b \<and> (norm (a,b)=1 \<or> norm (a,b)= -1)"
  then obtain n where hn: "pow_pair (0,1) n=(a,b)" using reach_unit by blast
  have inj: "inj (\<lambda>k. height (pow_pair (0,1) k))" by (rule strict_mono_on_imp_inj_on[OF phi_height_strict])
  with hn show "\<exists>!n. pow_pair (0,1) n=(a,b)" by (metis injD)
next
  assume "\<exists>!n. pow_pair (0,1) n=(a,b)"
  then obtain n where hn: "pow_pair (0,1) n=(a,b)" by blast
  from phi_coordinates[of n] phi_norm_sign[of n] signs[of n] show
    "0\<le>a \<and> 0\<le>b \<and> (norm (a,b)=1 \<or> norm (a,b)= -1)" by (simp only: hn fst_conv snd_conv; blast)
qed

lemma trace_lift:
  fixes x y :: int
  assumes "0\<le>x" "0\<le>y" "y^2-5*x^2=4 \<or> y^2-5*x^2= -4"
  shows "\<exists>a. 0\<le>a \<and> y=2*a+x \<and> (norm (a,x)=1 \<or> norm (a,x)= -1)"
proof -
  have parity4: "even (4::int)" "even (-4::int)" by simp_all
  have par: "even (y^2-5*x^2)" using parity4 assms(3) by metis
  then have same: "even y \<longleftrightarrow> even x" by simp
  have le: "x\<le>y"
  proof (rule ccontr)
    assume bad: "\<not>x\<le>y"
    have one: "(1::int)^2 \<le> x^2" by (rule power_mono) (use bad assms(2) in linarith)+
    from bad have "0<(x-y)*(x+y)" using assms by (intro mult_pos_pos; linarith)
    with assms one show False
      by (elim disjE; simp_all add: power2_eq_square algebra_simps; linarith)
  qed
  let ?a = "(y-x) div 2"
  have eqn: "y=2*?a+x" using same by presburger
  have disc: "(2*?a+x)^2-4*norm (?a,x)=5*x^2" using discriminant[of "(?a,x)"] by (simp add: trace_def)
  have nonneg: "0\<le>?a" using le by simp
  show ?thesis using assms(3) disc[unfolded eqn[symmetric]] eqn nonneg by (intro exI[where x="?a"]; linarith)
qed

lemma square_witness_classification:
  assumes "0\<le>x" "0\<le>y"
  shows "(y^2-5*x^2=4 \<or> y^2-5*x^2= -4) \<longleftrightarrow> (\<exists>n. fib n=x \<and> trace (pow_pair (0,1) n)=y)"
proof
  assume h: "y^2-5*x^2=4 \<or> y^2-5*x^2= -4"
  obtain a where ha: "0\<le>a" "y=2*a+x" "norm (a,x)=1 \<or> norm (a,x)= -1"
    using trace_lift[OF assms h] by blast
  obtain n where hn: "pow_pair (0,1) n=(a,x)" using reach_unit[OF ha(1) assms(1) ha(3)] by blast
  show "\<exists>n. fib n=x \<and> trace (pow_pair (0,1) n)=y" using phi_coefficient[of n] hn ha(2)
    by (intro exI[where x=n]) (simp add: trace_def)
next
  assume "\<exists>n. fib n=x \<and> trace (pow_pair (0,1) n)=y"
  then obtain n where eq: "fib n=x" "trace (pow_pair (0,1) n)=y" by blast
  from phi_trace_identity[of n, unfolded eq] signs[of n] show "y^2-5*x^2=4 \<or> y^2-5*x^2= -4" by linarith
qed

lemma fibonacci_square_test:
  assumes "0\<le>x"
  shows "(\<exists>n. fib n=x) \<longleftrightarrow> (\<exists>y::int. y^2=5*x^2+4 \<or> y^2=5*x^2-4)"
proof
  assume "\<exists>n. fib n=x" then obtain n where eq: "fib n=x" by blast
  from signs[of n] phi_trace_identity[of n, unfolded eq] show "\<exists>y::int. y^2=5*x^2+4 \<or> y^2=5*x^2-4"
    by (intro exI[where x="trace (pow_pair (0,1) n)"]; linarith)
next
  assume "\<exists>y::int. y^2=5*x^2+4 \<or> y^2=5*x^2-4"
  then obtain y::int where eq: "y^2=5*x^2+4 \<or> y^2=5*x^2-4" by blast
  have test: "(abs y)^2-5*x^2=4 \<or> (abs y)^2-5*x^2= -4" using eq by (simp only: power2_abs; linarith)
  from square_witness_classification[OF assms abs_ge_zero, of y] test show "\<exists>n. fib n=x" by blast
qed

lemma square_tests_overlap:
  fixes x :: int
  assumes "0\<le>x"
  shows "((\<exists>u::int. u^2=5*x^2+4) \<and> (\<exists>v::int. v^2=5*x^2-4)) \<longleftrightarrow> x=1"
proof
  assume "(\<exists>u::int. u^2=5*x^2+4) \<and> (\<exists>v::int. v^2=5*x^2-4)"
  then obtain u v::int where eq: "u^2=5*x^2+4" "v^2=5*x^2-4" by blast
  let ?u = "abs u" and ?v = "abs v"
  have squares: "?u^2=5*x^2+4" "?v^2=5*x^2-4" using eq by simp_all
  show "x=1"
  proof (rule ccontr)
    assume "x\<noteq>1" then have two: "2\<le>x" using assms eq(2) zero_le_power2[of v]
      by (cases "x=0"; simp_all; linarith)
    have four: "4\<le>?v"
    proof (rule ccontr)
      assume "\<not> 4\<le>?v"
      then have "0\<le>(3-?v)*(3+?v)" by (intro mult_nonneg_nonneg; linarith)
      with two squares(2) zero_le_power2[of "x-2"] show False
        by (simp only: power2_eq_square algebra_simps; linarith)
    qed
    have lt: "?v < ?u"
    proof (rule ccontr)
      assume "\<not> ?v < ?u"
      then have "0\<le>(?v-?u)*(?v+?u)" by (intro mult_nonneg_nonneg; linarith)
      with squares show False by (simp only: power2_eq_square algebra_simps; linarith)
    qed
    have "0\<le>(?u-?v-1)*(?u+?v+1)" using lt by (intro mult_nonneg_nonneg; linarith)
    with squares four show False by (simp only: power2_eq_square algebra_simps; linarith)
  qed
next
  assume eq: "x=1"
  have a: "(3::int)^2=5*x^2+4" and b: "(1::int)^2=5*x^2-4" by (simp_all add: eq)
  from a b show "(\<exists>u::int. u^2=5*x^2+4) \<and> (\<exists>v::int. v^2=5*x^2-4)"
    by blast
qed

function square_search :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "square_search z lo hi = (if hi\<le>lo then False else
    let m = (lo+hi) div 2 in if m^2=z then True else
    if m^2<z then square_search z (m+1) hi else square_search z lo m)"
  by pat_completeness auto
termination
  apply (relation "measure (\<lambda>(z,lo,hi). nat (hi-lo))")
  apply (rule wf_measure)
  apply (simp_all add: nat_mono_iff)
  done
declare square_search.simps[simp del]

lemma search_spec: "0\<le>lo \<Longrightarrow> square_search z lo hi \<longleftrightarrow> (\<exists>r. lo\<le>r \<and> r<hi \<and> r^2=z)"
proof (induction z lo hi rule: square_search.induct)
  case (1 z lo hi)
  let ?m = "(lo+hi) div 2"
  show ?case
  proof (cases "hi\<le>lo")
    case True then show ?thesis by (subst square_search.simps) auto
  next
    case False
    then have mid: "lo\<le>?m" "?m<hi" by presburger+
    have nonneg: "0\<le>?m" using mid "1.prems" by arith
    show ?thesis
    proof (cases "?m^2=z")
      case True with False mid show ?thesis by (subst square_search.simps) (auto simp: Let_def)
    next
      case miss: False
      show ?thesis
      proof (cases "?m^2<z")
        case True
        have cut: "?m<r" if "r^2=z" "lo\<le>r" for r by (rule power2_less_imp_less) (use True that "1.prems" in linarith)+
        have ih: "square_search z (?m+1) hi \<longleftrightarrow> (\<exists>r. ?m+1\<le>r \<and> r<hi \<and> r^2=z)"
          by (rule "1.IH"(1)) (use False True miss nonneg in auto)
        have step: "square_search z lo hi = square_search z (?m+1) hi"
          by (subst square_search.simps) (simp only: False True miss Let_def if_False if_True)
        have lower: "?m+1\<le>r" if "r^2=z" "lo\<le>r" for r using cut[OF that] by arith
        have relax: "lo\<le>r" if "?m+1\<le>r" for r using mid that by arith
        show ?thesis unfolding step ih
        proof
          assume "\<exists>r. ?m+1\<le>r \<and> r<hi \<and> r^2=z"
          then obtain r where h: "?m+1\<le>r" "r<hi" "r^2=z" by blast
          from relax[OF h(1)] h show "\<exists>r. lo\<le>r \<and> r<hi \<and> r^2=z" by blast
        next
          assume "\<exists>r. lo\<le>r \<and> r<hi \<and> r^2=z"
          then obtain r where h: "lo\<le>r" "r<hi" "r^2=z" by blast
          from lower[OF h(3) h(1)] h show "\<exists>r. ?m+1\<le>r \<and> r<hi \<and> r^2=z" by blast
        qed
      next
        case ge: False
        have cut: "r<?m" if "r^2=z" for r by (rule power2_less_imp_less) (use miss ge that nonneg in linarith)+
        have ih: "square_search z lo ?m \<longleftrightarrow> (\<exists>r. lo\<le>r \<and> r<?m \<and> r^2=z)"
          by (rule "1.IH"(2)) (use False ge miss "1.prems" in auto)
        have step: "square_search z lo hi = square_search z lo ?m"
          by (subst square_search.simps) (simp only: False ge miss Let_def if_False)
        have relax: "r<hi" if "r<?m" for r using mid that by arith
        show ?thesis unfolding step ih
        proof
          assume "\<exists>r. lo\<le>r \<and> r<?m \<and> r^2=z"
          then obtain r where h: "lo\<le>r" "r<?m" "r^2=z" by blast
          from relax[OF h(2)] h show "\<exists>r. lo\<le>r \<and> r<hi \<and> r^2=z" by blast
        next
          assume "\<exists>r. lo\<le>r \<and> r<hi \<and> r^2=z"
          then obtain r where h: "lo\<le>r" "r<hi" "r^2=z" by blast
          from cut[OF h(3)] h show "\<exists>r. lo\<le>r \<and> r<?m \<and> r^2=z" by blast
        qed
      qed
    qed
  qed
qed

definition square_check where "square_check z = (0\<le>z \<and> square_search z 0 (z+1))"
lemma square_check_spec: "square_check z \<longleftrightarrow> (\<exists>y::int. y^2=z)"
proof
  assume "square_check z" then show "\<exists>y::int. y^2=z" by (auto simp: square_check_def search_spec)
next
  assume "\<exists>y::int. y^2=z" then obtain y::int where eq: "y^2=z" by blast
  let ?r = "abs y"
  have sq: "?r^2=z" by (simp add: eq)
  have bound: "?r\<le>z"
  proof (cases "?r=0")
    case True with sq show ?thesis by simp
  next
    case False then have "0\<le>?r*(?r-1)" by (intro mult_nonneg_nonneg; linarith)
    with sq show ?thesis by (simp only: power2_eq_square algebra_simps; linarith)
  qed
  have ex: "\<exists>r::int. 0\<le>r \<and> r<z+1 \<and> r^2=z"
    by (intro exI[where x="?r"]) (use sq bound in simp)
  have pos: "0\<le>z" using zero_le_power2[of y] eq by linarith
  have spec: "square_search z 0 (z+1) \<longleftrightarrow> (\<exists>r::int. 0\<le>r \<and> r<z+1 \<and> r^2=z)"
    by (rule search_spec) simp
  from ex pos spec show "square_check z" unfolding square_check_def by blast
qed

definition fibonacci_check where "fibonacci_check x = (0\<le>x \<and> (square_check (5*x^2+4) \<or> square_check (5*x^2-4)))"
lemma fibonacci_check_spec: "fibonacci_check x \<longleftrightarrow> (\<exists>n. fib n=x)"
proof -
  have pos: "0\<le>fib n" for n using phi_coordinates[of n] phi_coefficient[of n] by linarith
  show ?thesis using pos fibonacci_square_test[of x] by (auto simp: fibonacci_check_def square_check_spec; blast)
qed
lemma square_check_example: "fibonacci_check 144 \<and> \<not>fibonacci_check 145" by code_simp
fun lucas :: "nat \<Rightarrow> int" where
  "lucas 0 = 2" | "lucas (Suc 0) = 1" | "lucas (Suc (Suc n)) = lucas n + lucas (Suc n)"
lemma trace_lucas: "trace (pow_pair (0,1) n) = lucas n"
proof (induction n rule: lucas.induct)
  case (3 n)
  then show ?case by (simp only: lucas.simps; simp only: "3.IH"[symmetric] pow_pair.simps trace_def mul_def fst_conv snd_conv; simp add: algebra_simps)
qed (simp_all add: trace_def mul_def)
lemma lucas_fib_classification:
  "0\<le>x \<Longrightarrow> 0\<le>y \<Longrightarrow> (y^2-5*x^2=4 \<or> y^2-5*x^2= -4) \<longleftrightarrow> (\<exists>n. fib n=x \<and> lucas n=y)"
  using square_witness_classification[of x y] by (simp only: trace_lucas)

definition companion_square :: "int \<Rightarrow> int" where
  "companion_square y = y^2 div 5 + (if y^2 mod 5=1 then 1 else 0)"

lemma lucas_companion_test:
  assumes "0\<le>x" "0\<le>y"
  shows "(\<exists>n. fib n=x \<and> lucas n=y) \<longleftrightarrow> ((y^2 mod 5=1 \<or> y^2 mod 5=4) \<and> x^2=companion_square y)"
  unfolding lucas_fib_classification[OF assms, symmetric] companion_square_def
  by (cases "y^2 mod 5=1"; presburger)

lemma golden_nonnegative: "0\<le>fib n \<and> 0\<le>lucas n"
  using phi_coordinates[of n] phi_coefficient[of n] trace_lucas[of n] unfolding trace_def by arith

lemma lucas_companion_unique: "lucas m=lucas n \<Longrightarrow> fib m=fib n"
proof -
  have sq: "(fib j)^2=companion_square (lucas j)" for j
    using lucas_companion_test[of "fib j" "lucas j"] golden_nonnegative[of j] by metis
  assume "lucas m=lucas n"
  then have "(fib m)^2=(fib n)^2" using sq[of m] sq[of n] by simp
  thus "fib m=fib n" using golden_nonnegative[of m] golden_nonnegative[of n] by (auto simp: power2_eq_iff; arith)
qed

lemma lucas_index_unique:
  assumes same: "lucas m=lucas n"
  shows "m=n"
proof -
  have eq: "height (pow_pair (0,1) m)=height (pow_pair (0,1) n)"
    using lucas_companion_unique[OF same] same phi_coefficient[of m] phi_coefficient[of n]
      trace_lucas[of m] trace_lucas[of n] unfolding trace_def height_def by arith
  have inj: "inj (\<lambda>j. height (pow_pair (0,1) j))" by (rule strict_mono_on_imp_inj_on[OF phi_height_strict])
  from inj eq show ?thesis by (metis injD)
qed

definition lucas_check where "lucas_check y = (0\<le>y \<and> (y^2 mod 5=1 \<or> y^2 mod 5=4) \<and> square_check (companion_square y))"
lemma lucas_check_spec: "lucas_check y \<longleftrightarrow> (\<exists>n. lucas n=y)"
proof
  assume "lucas_check y"
  then obtain z where hy: "0\<le>y" and r: "y^2 mod 5=1 \<or> y^2 mod 5=4" and sq: "z^2=companion_square y"
    unfolding lucas_check_def square_check_spec by blast
  have "\<exists>n. fib n=abs z \<and> lucas n=y"
    using lucas_companion_test[of "abs z" y] hy r sq by simp
  thus "\<exists>n. lucas n=y" by blast
next
  assume "\<exists>n. lucas n=y" then obtain n where eq: "lucas n=y" by blast
  have "\<exists>j. fib j=fib n \<and> lucas j=y" using eq by blast
  thus "lucas_check y" using lucas_companion_test[of "fib n" y] golden_nonnegative[of n] eq
    unfolding lucas_check_def square_check_spec by metis
qed
lemma lucas_check_example: "lucas_check 123 \<and> companion_square 123=55^2 \<and> \<not>lucas_check 124"
  by code_simp

end
