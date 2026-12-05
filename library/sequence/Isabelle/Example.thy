theory Example imports Complex_Main begin

fun seq :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seq a b 0 = a"
| "seq a b (Suc 0) = b"
| "seq a b (Suc (Suc n)) = seq a b n + seq a b (Suc n)"

abbreviation fib where "fib \<equiv> seq 0 1"
abbreviation lucas where "lucas \<equiv> seq 2 1"

locale additive_sequence =
  fixes u :: "nat \<Rightarrow> nat"
  assumes step: "\<And>n. u (Suc (Suc n)) = u n + u (Suc n)"
begin

lemma window_sum: "(\<Sum>i<k. u (n+i)) + u (Suc n) = u (Suc (n+k))"
  by (induction k) (simp_all add: step ac_simps)

lemma stride_sum: "(\<Sum>i<k. u (Suc (n+2*i))) + u n = u (n+2*k)"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "n+2*Suc k = Suc (Suc (n+2*k))" by simp
  with Suc show ?case by (simp only: sum.lessThan_Suc step; presburger)
qed

lemma square_sum:
  "(\<Sum>i<k. u (Suc (n+i))^2) + u n*u (Suc n) = u (n+k)*u (Suc (n+k))"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  then show ?case by (simp only: sum.lessThan_Suc add_Suc_right step power2_eq_square;
    simp add: algebra_simps)
qed

lemma ten_terms: "(\<Sum>i<10. u (n+i)) = 11*u (n+6)"
proof -
  have expand: "u (n+11) = 11*u (n+6) + u (Suc n)"
  proof -
    have end_index: "n+11 = Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (n)))))))))))" by arith
    have mid_index: "n+6 = Suc (Suc (Suc (Suc (Suc (Suc (n))))))" by arith
    show ?thesis by (simp only: end_index mid_index step; arith)
  qed
  have endpoint: "(\<Sum>i<10. u (n+i)) + u (Suc n) = u (n+11)"
    using window_sum[where k=10 and n=n] by (simp add: numeral_eq_Suc)
  from endpoint expand show ?thesis by arith
qed

lemma addition: "u (Suc (n+k)) = fib k*u n + fib (Suc k)*u (Suc n)"
proof -
  have pair: "u (Suc (n+k)) = fib k*u n + fib (Suc k)*u (Suc n) \<and>
    u (Suc (Suc (n+k))) = fib (Suc k)*u n + fib (Suc (Suc k))*u (Suc n)"
  proof (induction k)
    case 0 then show ?case by (simp add: step)
  next
    case (Suc k)
    from Suc.IH show ?case
      by (simp only: add_Suc_right; elim conjE; intro conjI; assumption |
        (subst step, simp only: seq.simps, simp add: algebra_simps))+
  qed
  from pair show ?thesis by simp
qed
lemma gcd_shift: "gcd (u (n+k)) (u (Suc (n+k))) = gcd (u n) (u (Suc n))"
  proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have move: "gcd b (a+b) = gcd a b" for a b :: nat
    by (subst gcd.commute, rule gcd_add1)
  from Suc show ?case by (simp add: step move)
qed
lemma common_divisor:
  "(d dvd u (n+k) \<and> d dvd u (Suc (n+k))) \<longleftrightarrow> (d dvd u n \<and> d dvd u (Suc n))"
  by (metis gcd_greatest_iff gcd_shift)

end

interpretation F: additive_sequence fib by unfold_locales simp
interpretation L: additive_sequence lucas by unfold_locales simp

lemmas fib_ten = F.ten_terms
lemmas lucas_ten = L.ten_terms
lemma odd_double: "fib (Suc (n+n)) = fib n^2 + fib (Suc n)^2"
  using F.addition[of n n] by (simp only: power2_eq_square)
lemma even_double: "fib (Suc (Suc (n+n))) = fib (Suc n)*(fib n+fib (Suc (Suc n)))"
  using F.addition[of "Suc n" n] by (simp only: add_Suc; simp add: algebra_simps)
lemma lucas_from_fib: "lucas (Suc n) = 2*fib n + fib (Suc n)"
  using L.addition[of 0 n] by simp
lemma fib_coprime: "gcd (fib n) (fib (Suc n)) = 1"
  using F.gcd_shift[where n=0 and k=n] by simp
lemma lucas_coprime: "gcd (lucas n) (lucas (Suc n)) = 1"
  using L.gcd_shift[where n=0 and k=n] by simp
lemma fib_gcd_add: "gcd (fib m) (fib (n+m)) = gcd (fib m) (fib n)"
proof (cases n)
  case 0 then show ?thesis by simp
next
  case (Suc k)
  have expand: "fib (Suc k+m) = fib k*fib m + fib (Suc k)*fib (Suc m)"
    using F.addition[of m k] by (simp add: add.commute)
  have cop: "coprime (fib m) (fib (Suc m))" by (simp only: coprime_iff_gcd_eq_1 fib_coprime)
  from Suc show ?thesis by (simp only: expand gcd_add_mult gcd_mult_right_right_cancel[OF cop])
qed

lemma fib_gcd_remainder: "gcd (fib m) (fib (n mod m)) = gcd (fib m) (fib n)"
proof -
  have shift: "gcd (fib m) (fib (r+k*m)) = gcd (fib m) (fib r)" for k r
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have "r+Suc k*m = (r+k*m)+m" by (simp add: ac_simps)
    with Suc show ?case by (simp only: fib_gcd_add)
  qed
  from shift[where k="n div m" and r="n mod m"] show ?thesis by (simp add: add.commute)
qed

lemma fib_gcd: "gcd (fib m) (fib n) = fib (gcd m n)"
proof (induction m n rule: gcd_nat_induct)
  case (base m) then show ?case by simp
next
  case (step m n)
  have "gcd (fib m) (fib n) = gcd (fib n) (fib (m mod n))"
    using fib_gcd_remainder[of n m] by (simp add: gcd.commute)
  also have "... = fib (gcd n (m mod n))" using step by simp
  also have "... = fib (gcd m n)" using step by (simp add: gcd_non_0_nat)
  finally show ?case .
qed

lemma fib_dvd_of_index: "m dvd n \<Longrightarrow> fib m dvd fib n"
  proof -
  assume "m dvd n"
  then have "gcd m n = m" by (rule gcd_proj1_if_dvd_nat)
  then show ?thesis using fib_gcd[of m n] gcd_dvd2[of "fib m" "fib n"] by simp
qed
lemma fib_shared_divisor: "d dvd fib (gcd m n) \<longleftrightarrow> (d dvd fib m \<and> d dvd fib n)"
  by (simp only: fib_gcd[symmetric] gcd_greatest_iff)

definition first_zero_index where
  "first_zero_index d r \<longleftrightarrow> 0<r \<and> d dvd fib r \<and> (\<forall>k. 0<k \<longrightarrow> d dvd fib k \<longrightarrow> r\<le>k)"
lemma fib_rank_test:
  assumes first: "first_zero_index d r"
  shows "d dvd fib n \<longleftrightarrow> r dvd n"
proof
  assume hit: "d dvd fib n"
  have pos: "0 < gcd r n" using first by (auto simp: first_zero_index_def)
  have "d dvd fib (gcd r n)" using hit first by (meson fib_shared_divisor first_zero_index_def)
  then have "r \<le> gcd r n" using first pos by (auto simp: first_zero_index_def)
  moreover have "gcd r n \<le> r" using first by (auto intro: dvd_imp_le simp: first_zero_index_def)
  ultimately have "gcd r n = r" by simp
  then show "r dvd n" by (metis gcd_dvd2)
next
  assume "r dvd n" then show "d dvd fib n" using first
    by (meson first_zero_index_def fib_dvd_of_index dvd_trans)
qed
lemma simultaneous_ranks:
  assumes "first_zero_index a r" "first_zero_index b s"
  shows "(a dvd fib n \<and> b dvd fib n) \<longleftrightarrow> lcm r s dvd n"
  by (simp only: fib_rank_test[OF assms(1)] fib_rank_test[OF assms(2)] lcm_least_iff)
lemma fib_index_rank:
  assumes m: "3 \<le> m"
  shows "first_zero_index (fib m) m"
proof -
  have pos: "0 < fib (Suc k)" for k by (induction k) simp_all
  have mono: "mono fib"
    proof (rule monoI)
    fix i j :: nat assume "i \<le> j"
    moreover have "fib k \<le> fib (Suc k)" for k by (cases k) simp_all
    ultimately show "fib i \<le> fib j" by (metis lift_Suc_mono_le)
  qed
  have least: "m \<le> k" if k: "0 < k" and hit: "fib m dvd fib k" for k
  proof (rule ccontr)
    assume "\<not> m \<le> k"
    then have upper: "fib k \<le> fib (m-1)" by (intro monoD[OF mono]) arith
    define j where "j = m-3"
    have mj: "m = Suc (Suc (Suc j))" using m by (simp add: j_def)
    have strict: "fib (m-1) < fib m" using pos[of j] by (simp add: mj)
    have "0 < fib k" using k pos by (cases k) auto
    then have "fib m \<le> fib k" by (rule dvd_imp_le[OF hit])
    with upper strict show False by arith
  qed
  with m show ?thesis by (auto simp: first_zero_index_def)
qed
lemma fib_dvd_iff_index: "3 \<le> m \<Longrightarrow> (fib m dvd fib n) \<longleftrightarrow> (m dvd n)"
  by (rule fib_rank_test[OF fib_index_rank])
lemma rank_certificate:
  "first_zero_index d r \<longleftrightarrow> 0 < r \<and> d dvd fib r \<and> list_all (\<lambda>k. \<not> d dvd fib k) [1..<r]"
proof -
  have bounds: "(\<forall>k. 0<k \<longrightarrow> d dvd fib k \<longrightarrow> r\<le>k) \<longleftrightarrow>
      (\<forall>k\<in>set [1..<r]. \<not> d dvd fib k)"
  proof
    assume least: "\<forall>k. 0<k \<longrightarrow> d dvd fib k \<longrightarrow> r\<le>k"
    show "\<forall>k\<in>set [1..<r]. \<not> d dvd fib k"
    proof (intro ballI notI)
      fix k assume inside: "k\<in>set [1..<r]" and hit: "d dvd fib k"
      have "0<k" and "k<r" using inside by simp_all
      with least hit show False by (meson leD)
    qed
  next
    assume early: "\<forall>k\<in>set [1..<r]. \<not> d dvd fib k"
    show "\<forall>k. 0<k \<longrightarrow> d dvd fib k \<longrightarrow> r\<le>k"
    proof (intro allI impI)
      fix k assume pos: "0<k" and hit: "d dvd fib k"
      have "k\<notin>set [1..<r]" using early hit by blast
      with pos show "r\<le>k" by simp
    qed
  qed
  show ?thesis by (simp only: first_zero_index_def list_all_iff bounds)
qed
lemma rank_twelve: "first_zero_index 12 12"
  by (subst rank_certificate) code_simp
lemma rank_seven: "first_zero_index 7 8"
  by (subst rank_certificate) code_simp
lemma seven_and_twelve: "(7 dvd fib n \<and> 12 dvd fib n) \<longleftrightarrow> 24 dvd n"
proof -
  have common_multiple: "lcm (8::nat) 12 = 24" by code_simp
  from simultaneous_ranks[OF rank_seven rank_twelve, of n] show ?thesis by (simp only: common_multiple)
qed

lemma mixed_window_sum:
  fixes u v :: "nat \<Rightarrow> nat"
  assumes hu: "\<And>n. u (Suc (Suc n))=u n+u (Suc n)" and hv: "\<And>n. v (Suc (Suc n))=v n+v (Suc n)"
  shows "2*(\<Sum>i<k. u (Suc (a+i))*v (Suc (b+i)))+u a*v (Suc b)+u (Suc a)*v b =
    u (a+k)*v (Suc (b+k))+u (Suc (a+k))*v (b+k)"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  then show ?case by (simp only: sum.lessThan_Suc add_Suc_right hu hv; simp add: algebra_simps)
qed

definition response :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "response f n=(\<Sum>i<n. f i*fib (n-i))"

lemma response_step: "response f (Suc (Suc n))=response f n+response f (Suc n)+f (Suc n)"
proof -
  have point: "f i*fib (Suc (Suc n)-i)=f i*fib (n-i)+f i*fib (Suc n-i)" if "i<Suc n" for i
  proof -
    have "Suc (Suc n)-i=Suc (Suc (n-i))" and "Suc n-i=Suc (n-i)" using that by arith+
    then show ?thesis by (simp add: algebra_simps)
  qed
  have split: "(\<Sum>i<Suc n. f i*fib (Suc (Suc n)-i))=
    (\<Sum>i<Suc n. f i*fib (n-i))+(\<Sum>i<Suc n. f i*fib (Suc n-i))"
    by (subst sum.distrib[symmetric], rule sum.cong, rule refl, rule point, simp)
  show ?thesis unfolding response_def
    by (subst sum.lessThan_Suc, subst split; simp add: add.assoc)
qed

lemma convolution_induct [case_names zero one more]:
  assumes base: "P 0" "P (Suc 0)" and step: "\<And>k. P k \<Longrightarrow> P (Suc k) \<Longrightarrow> P (Suc (Suc k))"
  shows "P (n::nat)"
proof -
  have "P n \<and> P (Suc n)" by (induction n) (use base step in blast)+
  then show ?thesis by blast
qed

lemma forced_solution:
  fixes z f :: "nat \<Rightarrow> nat"
  assumes step: "\<And>n. z (Suc (Suc n))=z n+z (Suc n)+f n"
  shows "z (Suc n)=fib n*z 0+fib (Suc n)*z 1+response f n"
proof (induction n rule: convolution_induct)
  case zero then show ?case by (simp add: response_def)
next
  case one then show ?case by (simp add: response_def step)
next
  case (more n)
  show ?case by (simp only: step[of "Suc n"] more response_step seq.simps; simp add: algebra_simps)
qed

lemma forced_unique:
  fixes z w f :: "nat \<Rightarrow> nat"
  assumes z: "\<And>n. z (Suc (Suc n))=z n+z (Suc n)+f n"
    and w: "\<And>n. w (Suc (Suc n))=w n+w (Suc n)+f n"
    and base: "z 0=w 0" "z 1=w 1"
  shows "z n=w n"
  by (cases n) (simp_all only: base forced_solution[where z=z and f=f, OF z] forced_solution[where z=w and f=f, OF w])

lemma lucas_convolution: "response lucas n=Suc n*fib n"
proof (induction n rule: convolution_induct)
  case zero then show ?case by (simp add: response_def)
next
  case one then show ?case by (simp add: response_def)
next
  case (more n)
  show ?case by (simp only: response_step more lucas_from_fib seq.simps; simp add: algebra_simps)
qed

lemma convolution_trace: "lucas n+fib n=2*fib (Suc n)" proof (cases n)
    case 0 then show ?thesis by simp
  next
    case (Suc j)
    then show ?thesis using lucas_from_fib[of j] by (simp only: seq.simps(3); arith)
  qed

lemma fib_convolution: "5*response fib n+fib n=n*lucas n"
proof (induction n rule: convolution_induct)
  case zero then show ?case by (simp add: response_def)
next
  case one then show ?case by (simp add: response_def)
next
  case (more n)
  have bal: "2*lucas n+lucas (Suc n)=5*fib (Suc n)" using convolution_trace[of n] lucas_from_fib[of n] by arith
  show ?case using more bal by (simp only: response_step seq.simps; simp add: algebra_simps; arith)
qed

lemma response_superposition: "response (\<lambda>i. a*f i+b*g i) n=a*response f n+b*response g n"
  by (simp add: response_def sum.distrib sum_distrib_left algebra_simps)

lemma impulse_response: "response (\<lambda>i. if i=m then a else 0) n=a*fib (n-m)"
proof -
  have summand: "(if i=m then a else 0)*fib (n-i)=(if i=m then a*fib (n-m) else 0)" for i by simp
  show ?thesis by (simp only: response_def summand sum.delta; cases "m<n"; simp)
qed

lemma lucas_kernel: "(\<Sum>i<Suc n. f i*lucas (n-i))+response f n=2*response f (Suc n)"
proof -
  have point: "f i*lucas (n-i)+f i*fib (n-i)=2*(f i*fib (Suc n-i))" if "i<Suc n" for i
  proof -
    have idx: "Suc n-i=Suc (n-i)" using that by arith
    have eq: "f i*(lucas (n-i)+fib (n-i))=f i*(2*fib (Suc (n-i)))"
      by (rule arg_cong[where f="\<lambda>v. f i*v"], rule convolution_trace)
    with idx show ?thesis by (simp add: algebra_simps)
  qed
  have "(\<Sum>i<Suc n. f i*lucas (n-i)+f i*fib (n-i))=(\<Sum>i<Suc n. 2*(f i*fib (Suc n-i)))"
    by (rule sum.cong, rule refl, rule point, simp)
  then show ?thesis by (simp only: sum.distrib sum_distrib_left[symmetric] response_def; simp)
qed

lemma lucas_self_convolution: "(\<Sum>i<Suc n. lucas i*lucas (n-i))+Suc n*fib n=2*(Suc(Suc n)*fib (Suc n))"
  using lucas_kernel[of lucas n] by (simp only: lucas_convolution)

lemma fib_double_lucas: "fib (2*n)=fib n*lucas n"
proof (cases n)
  case 0 then show ?thesis by simp
next
  case (Suc j)
  have "2*n=Suc(Suc(j+j))" using Suc by arith
  then show ?thesis using even_double[of j] lucas_from_fib[of j] Suc
    by (simp only: seq.simps(3); simp add: algebra_simps)
qed

lemma fib_lucas_gcd: "gcd (fib n) (lucas n)=gcd (fib n) 2"
proof (cases n)
  case 0 then show ?thesis by simp
next
  case (Suc j)
  have cop: "coprime (fib (Suc j)) (fib j)" by (metis coprime_iff_gcd_eq_1 gcd.commute fib_coprime)
  have "gcd (fib (Suc j)) (2*fib j)=gcd (fib (Suc j)) 2"
    using gcd_mult_right_right_cancel[OF cop, of 2] by (simp add: mult.commute)
  then show ?thesis using Suc lucas_from_fib[of j] by (metis gcd_add2 add.commute)
qed

lemma lucas_size: "2\<le>n \<Longrightarrow> fib n<lucas n \<and> 2<lucas n"
proof -
  assume h: "2\<le>n"
  define j where "j=n-2"
  have n: "n=Suc (Suc j)" using h by (simp add: j_def)
  have pos: "0<fib (Suc k)" for k by (induction k) simp_all
  show ?thesis using lucas_from_fib[of "Suc j"] pos[of j] pos[of "Suc j"] by (simp only: n; arith)
qed

lemma lucas_index_rank:
  assumes h: "2\<le>n" shows "first_zero_index (lucas n) (2*n)"
proof -
  have hit: "lucas n dvd fib (2*n)" by (simp only: fib_double_lucas; simp)
  have least: "2*n\<le>k" if k: "0<k" and hk: "lucas n dvd fib k" for k
  proof (rule ccontr)
    let ?g = "gcd (2*n) k"
    assume early: "\<not> 2*n\<le>k"
    have pos: "0<?g" using k by simp
    have small: "?g<2*n" using gcd_dvd2[of "2*n" k] k early by (meson dvd_imp_le le_less_trans not_le)
    obtain s where eq: "2*n=?g*s" by (meson gcd_dvd1 dvdE)
    have two: "2\<le>s" using eq small h by (cases "s=0"; cases "s=1"; simp_all; arith)
    have "?g*2\<le>?g*s" by (rule mult_left_mono[OF two]; simp)
    then have half: "?g\<le>n" using eq by arith
    have mono: "mono fib"
    proof (rule monoI)
      fix i j :: nat assume "i\<le>j"
      moreover have "fib k\<le>fib (Suc k)" for k by (cases k) simp_all
      ultimately show "fib i\<le>fib j" by (metis lift_Suc_mono_le)
    qed
    have "lucas n dvd fib ?g" using hit hk by (simp only: fib_shared_divisor)
    moreover have "0<fib ?g" using pos
    proof -
      have "0<fib (Suc j)" for j by (induction j) simp_all
      with pos show ?thesis by (cases ?g) auto
    qed
    ultimately have "lucas n\<le>fib ?g" by (rule dvd_imp_le)
    with monoD[OF mono half] lucas_size[OF h] show False by arith
  qed
  with h hit show ?thesis by (auto simp: first_zero_index_def)
qed

lemma lucas_dvd_fib_iff: "2\<le>n \<Longrightarrow> (lucas n dvd fib m) \<longleftrightarrow> (2*n dvd m)"
  by (rule fib_rank_test[OF lucas_index_rank])

lemma divisor_shift:
  assumes step: "\<And>i. u (Suc(Suc i))=u i+u (Suc i)" and hr: "d dvd fib r" and hj: "d dvd u (Suc j)"
  shows "d dvd u (Suc j+r)"
proof -
  interpret U: additive_sequence u by unfold_locales (rule step)
  show ?thesis using U.addition[of j r] hr hj by (simp only: add_Suc; auto intro: dvd_add)
qed

lemma lucas_odd_multiple: "lucas n dvd lucas (n*(2*k+1))"
proof (cases n)
  case 0 then show ?thesis by simp
next
  case (Suc j)
  have hit: "lucas n dvd fib (2*n)" by (simp only: fib_double_lucas; simp)
  show ?thesis
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    let ?a = "n*(2*k)+j"
    have idx: "n*(2*k+1)=Suc ?a" using \<open>n=Suc j\<close> by (simp add: algebra_simps)
    have idx2: "n*(2*Suc k+1)=Suc ?a+2*n" using \<open>n=Suc j\<close> by (simp add: algebra_simps)
    have prev: "lucas n dvd lucas (Suc ?a)" using Suc.IH idx by metis
    show ?case unfolding idx2 by (rule divisor_shift[where u=lucas and j="?a", OF _ hit prev]; simp)
  qed
qed

lemma lucas_dvd_lucas_iff:
  assumes h: "2\<le>n" shows "(lucas n dvd lucas m) \<longleftrightarrow> (\<exists>k. m=n*(2*k+1))"
proof
  assume hit: "lucas n dvd lucas m"
  then have "lucas n dvd fib (2*m)" by (simp only: fib_double_lucas; simp)
  then have "2*n dvd 2*m" using lucas_dvd_fib_iff[OF h] by blast
  then obtain s where ms: "m=n*s" by auto
  have odd: "s mod 2=1"
  proof (rule ccontr)
    assume "\<not> s mod 2=1"
    then have even: "s=2*(s div 2)" by presburger
    have "m=(2*n)*(s div 2)" using ms even by (metis mult.commute mult.left_commute)
    then have "2*n dvd m" by auto
    then have "lucas n dvd fib m" using lucas_dvd_fib_iff[OF h] by blast
    with hit have "lucas n dvd gcd (fib m) (lucas m)" by simp
    then have "lucas n dvd 2" by (simp only: fib_lucas_gcd; meson gcd_dvd2 dvd_trans)
    with lucas_size[OF h] show False by (meson dvd_imp_le not_less zero_less_numeral)
  qed
  have "s=2*(s div 2)+1" using odd by presburger
  with ms show "\<exists>k. m=n*(2*k+1)" by metis
next
  assume "\<exists>k. m=n*(2*k+1)"
  then show "lucas n dvd lucas m" using lucas_odd_multiple by blast
qed

lemma two_lucas_hits: "2\<le>a \<Longrightarrow> 2\<le>b \<Longrightarrow>
  ((lucas a dvd fib m) \<and> (lucas b dvd fib m)) \<longleftrightarrow> (lcm (2*a) (2*b) dvd m)"
  by (rule simultaneous_ranks[OF lucas_index_rank lucas_index_rank])

lemma lucas_fib_even_index: "(2 dvd fib m) \<longleftrightarrow> (3 dvd m)"
proof -
  have first: "first_zero_index 2 3" by (subst rank_certificate) code_simp
  show ?thesis by (rule fib_rank_test[OF first])
qed

lemma lucas_even_iff: "(2 dvd lucas m) \<longleftrightarrow> (3 dvd m)"
  unfolding lucas_fib_even_index[symmetric]
  by (cases m) (simp only: seq.simps(1) lucas_from_fib; presburger)+

lemma fib_lucas_gcd_exact: "gcd (fib m) (lucas m)=(if 3 dvd m then 2 else 1)"
proof -
  have eq: "gcd (fib m) 2=gcd (2::nat) (fib m mod 2)" by (rule gcd_non_0_nat; simp)
  show ?thesis
  proof (cases "3 dvd m")
    case True then have "fib m mod 2=0" using lucas_fib_even_index[of m] by presburger
    then show ?thesis by (simp only: fib_lucas_gcd eq if_P[OF True]; simp)
  next
    case False then have "fib m mod 2=1" using lucas_fib_even_index[of m] by presburger
    then show ?thesis by (simp only: fib_lucas_gcd eq if_not_P[OF False]; simp)
  qed
qed

lemma lucas_dvd_fib_all: "(lucas n dvd fib m) \<longleftrightarrow>
    ((n=0 \<and> 3 dvd m) \<or> n=1 \<or> (2\<le>n \<and> 2*n dvd m))"
proof (cases "2\<le>n")
  case True then show ?thesis using lucas_dvd_fib_iff[OF True, of m] by arith
next
  case False then have "n=0 \<or> n=1" by arith
  then show ?thesis using lucas_fib_even_index[of m] by (elim disjE; simp)
qed

lemma lucas_dvd_lucas_all: "(lucas n dvd lucas m) \<longleftrightarrow>
    ((n=0 \<and> 3 dvd m) \<or> n=1 \<or> (2\<le>n \<and> (\<exists>k. m=n*(2*k+1))))"
proof (cases "2\<le>n")
  case True
  then have "n\<noteq>0" "n\<noteq>1" by arith+
  with True lucas_dvd_lucas_iff[OF True, of m] show ?thesis by blast
next
  case False then have "n=0 \<or> n=1" by arith
  then show ?thesis using lucas_even_iff[of m] by (elim disjE; simp)
qed

definition term_prime :: "nat \<Rightarrow> bool" where
  "term_prime p \<longleftrightarrow> 1<p \<and> (\<forall>d. d dvd p \<longrightarrow> d=1 \<or> d=p)"

lemma proper_quotient:
  fixes a b :: nat assumes "a<b" "a dvd b"
  shows "\<exists>q. 2\<le>q \<and> b=a*q"
proof -
  obtain q where eq: "b=a*q" using assms by (elim dvdE)
  have "q\<noteq>0" "q\<noteq>1" using eq assms by auto
  with eq show ?thesis by (intro exI[of _ q]; arith)
qed

lemma fib_factor_witness:
  assumes ha: "3\<le>a" and hb: "2\<le>b"
  shows "2\<le>fib a \<and> (\<exists>q. 2\<le>q \<and> fib (a*b)=fib a*q)"
proof -
  have pos: "0<fib (Suc i)" for i by (induction i) simp_all
  have step: "fib k\<le>fib (Suc k)" for k by (cases k) simp_all
  have mono: "fib i\<le>fib j" if "i\<le>j" for i j by (rule lift_Suc_mono_le[where f=fib, OF step that])
  have big: "2\<le>fib a" using mono[OF ha] by (simp add: numeral_eq_Suc)
  have "a*2\<le>a*b" by (rule mult_left_mono[OF hb]; simp)
  then have "Suc a\<le>a*b" using ha by arith
  moreover have "fib a<fib (Suc a)"
  proof -
    define j where "j=a-2"
    have "a=Suc (Suc j)" using ha by (simp add: j_def)
    then show ?thesis using pos[of j] by simp
  qed
  ultimately have "fib a<fib (a*b)" using mono by (meson less_le_trans)
  moreover have "fib a dvd fib (a*b)" by (rule fib_dvd_of_index; simp)
  ultimately show ?thesis using big proper_quotient by blast
qed

lemma lucas_factor_witness:
  assumes ha: "2\<le>a" and hk: "0<k"
  shows "2\<le>lucas a \<and> (\<exists>q. 2\<le>q \<and> lucas (a*(2*k+1))=lucas a*q)"
proof -
  have pos: "0<lucas j" for j by (induction j rule: convolution_induct) simp_all
  have strict: "strict_mono (\<lambda>j. lucas (Suc j))" proof (subst strict_mono_Suc_iff, intro allI)
    fix i show "lucas (Suc i)<lucas (Suc (Suc i))" using pos[of i] by (simp only: seq.simps(3); arith)
  qed
  have "a<a*(2*k+1)" using ha hk by (simp add: algebra_simps)
  then have lt: "a-1<a*(2*k+1)-1" using ha by arith
  have "lucas a<lucas (a*(2*k+1))" using strict_monoD[OF strict lt] ha hk by simp
  then show ?thesis using proper_quotient lucas_odd_multiple[of a k] lucas_size[OF ha] by force
qed

lemma prime_blocks_product:
  fixes p x q :: nat assumes "term_prime p" "2\<le>x" "2\<le>q" "p=x*q" shows False
proof -
  have "x dvd p" using assms by simp
  then have "x=1 \<or> x=p" using assms unfolding term_prime_def by blast
  moreover have "x*2\<le>x*q" by (rule mult_left_mono[OF assms(3)]; simp)
  ultimately show False using assms by arith
qed

lemma fib_prime_index:
  assumes prime: "term_prime (fib n)" shows "term_prime n \<or> n=4"
proof (cases "n=4")
  case True then show ?thesis by simp
next
  case False
  have hn: "1<n" using prime by (cases "n=0"; cases "n=1"; simp_all add: term_prime_def; arith)
  have block: False if "3\<le>x" "2\<le>y" "n=x*y" for x y
    using fib_factor_witness[OF that(1,2)] prime prime_blocks_product that(3) by blast
  have "d=1 \<or> d=n" if dvd: "d dvd n" for d
  proof (rule ccontr)
    assume bad: "\<not>(d=1 \<or> d=n)"
    have hd: "2\<le>d" using dvd hn bad by (cases "d=0"; simp_all; arith)
    have "d<n" using dvd_imp_le[OF dvd] hn bad by arith
    then obtain b where hb: "2\<le>b" and eq: "n=d*b" using proper_quotient[OF _ dvd] by blast
    have "3\<le>d \<or> 3\<le>b" using False hd hb eq by (cases "d=2"; cases "b=2"; simp_all; arith)
    with block[of d b] block[of b d] hd hb eq show False by (auto simp: mult.commute)
  qed
  with hn show ?thesis unfolding term_prime_def by blast
qed

lemma binary_odd_part: "0<n \<Longrightarrow> \<exists>e k. n=(2::nat)^e*(2*k+1)"
proof (induction n rule: less_induct)
  case (less n)
  show ?case
  proof (cases "even n")
    case True
    then have eq: "n=2*(n div 2)" by presburger
    have "n div 2<n" "0<n div 2" using eq less.prems by arith+
    then obtain e k where h: "n div 2=2^e*(2*k+1)" using less.IH by blast
    have "n=2^(Suc e)*(2*k+1)" using eq h by (simp only: power_Suc; arith)
    then show ?thesis by blast
  next
    case False then have "n=2^0*(2*(n div 2)+1)" by (simp; presburger)
    then show ?thesis by blast
  qed
qed

lemma odd_cofactor_sieve:
  assumes hn: "2\<le>n" and exclude: "\<And>a k. 2\<le>a \<Longrightarrow> 0<k \<Longrightarrow> n\<noteq>a*(2*k+1)"
  shows "term_prime n \<or> (\<exists>e. n=2^e)"
proof -
  obtain e k where eq: "n=2^e*(2*k+1)" using binary_odd_part[of n] hn by auto
  consider "k=0" | "0<k" "0<e" | "e=0" by arith
  then show ?thesis
  proof cases
    case 1 with eq show ?thesis by auto
  next
    case 2
    then have "2\<le>(2::nat)^e" by (cases e; simp)
    with 2 exclude eq show ?thesis by blast
  next
    case 3 then have odd: "odd n" using eq by simp
    have "d=1 \<or> d=n" if dvd: "d dvd n" for d
    proof (rule ccontr)
      assume bad: "\<not>(d=1 \<or> d=n)"
      have hd: "2\<le>d" using dvd hn bad by (cases "d=0"; simp_all; arith)
      have "d<n" using dvd_imp_le[OF dvd] hn bad by arith
      then obtain b where hb: "2\<le>b" and ab: "n=d*b" using proper_quotient[OF _ dvd] by blast
      have "odd b" using odd ab by auto
      then have "b=2*(b div 2)+1" by presburger
      moreover have "0<b div 2" using hb by arith
      ultimately show False using exclude[of d "b div 2"] hd ab by metis
    qed
    with hn show ?thesis unfolding term_prime_def by auto
  qed
qed

lemma lucas_prime_index:
  assumes prime: "term_prime (lucas n)" shows "n=0 \<or> term_prime n \<or> (\<exists>e. n=2^e)"
proof (cases "2\<le>n")
  case True
  have block: "n\<noteq>a*(2*k+1)" if "2\<le>a" "0<k" for a k
    using lucas_factor_witness[OF that] prime prime_blocks_product by blast
  from odd_cofactor_sieve[OF True block] show ?thesis by blast
next
  case False then have "n=0 \<or> n=1" by arith
  then show ?thesis by (auto intro: exI[of _ "0::nat"])
qed

lemma term_prime_check:
  assumes "2\<le>p" "list_all (\<lambda>d. p mod d \<noteq> 0) [2..<p]"
  shows "term_prime p"
proof -
  have "d=1 \<or> d=p" if dvd: "d dvd p" for d
  proof (rule ccontr)
    assume bad: "\<not>(d=1 \<or> d=p)"
    have "d\<in>set [2..<p]" using bad dvd assms(1) dvd_imp_le[OF dvd] by (cases "d=0"; simp_all; arith)
    then have "p mod d \<noteq> 0" using assms(2) unfolding list_all_iff by blast
    with dvd show False by simp
  qed
  with assms(1) show ?thesis unfolding term_prime_def by auto
qed

fun eval_term :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "eval_term 0 a b=a"
| "eval_term (Suc n) a b=eval_term n b (a+b)"

lemma eval_term_correct: "eval_term n (seq a b i) (seq a b (Suc i))=seq a b (i+n)"
proof (induction n arbitrary: i)
  case 0 then show ?case by simp
next
  case (Suc n) then show ?case using Suc.IH[of "Suc i"] by simp
qed

lemma prime_index_examples:
  "fib 4=3 \<and> term_prime (fib 4) \<and> fib 19=37*113 \<and> lucas 23=139*461 \<and> lucas 8=47 \<and> term_prime (lucas 8)"
proof -
  have small: "term_prime 3" "term_prime 47" by (rule term_prime_check; code_simp)+
  have eval_eq: "seq a b n=eval_term n a b" for a b n
    using eval_term_correct[of n a b 0] by simp
  have eval_num: "eval_term (numeral m) a b = eval_term (pred_numeral m) b (a+b)" for m a b
    by (subst numeral_eq_Suc, rule eval_term.simps)
  have eval_one: "eval_term 1 a b=b" for a b by simp
  have computed: "fib 4=3 \<and> fib 19=37*113 \<and> lucas 23=139*461 \<and> lucas 8=47" by (simp only: eval_eq; simp add: eval_num eval_one)
  from computed small show ?thesis by metis
qed

lemma fib_dyadic_product: "fib (2^k) = (\<Prod>i<k. lucas (2^i))"
  by (induction k) (simp, simp only: power_Suc prod.lessThan_Suc fib_double_lucas)

lemma fib_dyadic_coprime_at_index: "gcd (fib (2^j)) (lucas (2^j))=1"
proof -
  have "coprime (3::nat) 2" by code_simp
  then have cp: "coprime (3::nat) (2^j)" by simp
  have exc: "\<not>3 dvd (2::nat)^j"
  proof
    assume "3 dvd (2::nat)^j"
    then have "(3::nat) dvd 1" using cp by (metis coprime_iff_gcd_eq_1 gcd_greatest dvd_refl)
    then show False by simp
  qed
  show ?thesis by (simp only: fib_lucas_gcd_exact if_not_P[OF exc])
qed

lemma lucas_dyadic_coprime:
  assumes "i<j"
  shows "gcd (lucas (2^i)) (lucas (2^j))=1"
proof -
  have first: "lucas (2^i) dvd fib (2^j)" unfolding fib_dyadic_product
    by (rule dvd_prodI; simp add: assms)
  note cop=fib_dyadic_coprime_at_index[of j]
  have "gcd (lucas (2^i)) (lucas (2^j)) dvd gcd (fib (2^j)) (lucas (2^j))"
    by (meson first dvd_trans gcd_dvd1 gcd_dvd2 gcd_greatest)
  with cop show ?thesis by simp
qed

lemma term_has_prime:
  assumes "1<m"
  shows "\<exists>p. term_prime p \<and> p dvd m"
proof -
  let ?d="LEAST d. 1<d \<and> d dvd m"
  have witness: "1<m \<and> m dvd m" using assms dvd_refl[of m] by blast
  have pick: "1<?d \<and> ?d dvd m" by (rule LeastI[where P="\<lambda>d. 1<d \<and> d dvd m" and k=m, OF witness])
  have only: "e=1 \<or> e=?d" if div: "e dvd ?d" for e
  proof (cases "e=1")
    case False
    have "e\<noteq>0"
    proof
      assume "e=0" with div have "?d=0" by simp
      with pick show False by arith
    qed
    then have big: "1<e" using False by arith
    have ed: "e dvd m" using div pick dvd_trans by blast
    have "?d\<le>e" by (rule Least_le; rule conjI[OF big ed])
    moreover have "e\<le>?d" by (rule dvd_imp_le[OF div]; use pick in arith)
    ultimately show ?thesis by arith
  qed simp
  show ?thesis using only pick unfolding term_prime_def by blast
qed

lemma lucas_dyadic_new_prime:
  assumes "0<j"
  shows "\<exists>p. term_prime p \<and> p dvd lucas (2^j) \<and> (\<forall>i<j. \<not>p dvd lucas (2^i))"
proof -
  have "2\<le>(2::nat)^j" using assms by (cases j; simp add: power_Suc2)
  then obtain p where pp: "term_prime p" and hit: "p dvd lucas (2^j)"
    using lucas_size[of "2^j"] term_has_prime[of "lucas (2^j)"] by auto
  have "\<not>p dvd lucas (2^i)" if "i<j" for i
  proof
    assume "p dvd lucas (2^i)"
    with hit have "p dvd gcd (lucas (2^i)) (lucas (2^j))" by simp
    then have "p dvd 1" by (simp only: lucas_dyadic_coprime[OF that])
    with pp show False by (simp add: term_prime_def)
  qed
  with hit pp show ?thesis by blast
qed

lemma lucas_dyadic_primes_unbounded:
  "\<exists>j p. B<p \<and> term_prime p \<and> p dvd lucas (2^j)"
proof -
  have "\<forall>k. \<exists>p. term_prime p \<and> p dvd lucas (2^Suc k) \<and> (\<forall>i<Suc k. \<not>p dvd lucas (2^i))"
    using lucas_dyadic_new_prime by blast
  then obtain f where pick: "\<And>k. term_prime (f k) \<and> f k dvd lucas (2^Suc k) \<and> (\<forall>i<Suc k. \<not>f k dvd lucas (2^i))"
    by metis
  have sep: "f a\<noteq>f b" if "a<b" for a b
    using pick[of a] pick[of b] that by auto
  have "inj f" using sep unfolding inj_def by (metis linorder_neqE_nat)
  then have inf: "infinite (range f)" by (metis finite_imageD infinite_UNIV_nat inj_on_def inj_def)
  have "\<exists>k. B<f k"
  proof (rule ccontr)
    assume "\<not>(\<exists>k. B<f k)"
    then have "range f \<subseteq> {..B}" by (auto simp: not_less)
    then have "finite (range f)" by (rule finite_subset; simp)
    with inf show False by contradiction
  qed
  then obtain k where "B<f k" by blast
  with pick[of k] show ?thesis by blast
qed

lemma prime_power_step:
  assumes pp: "term_prime p" and div: "g dvd p^Suc k"
  shows "g=p^Suc k \<or> g dvd p^k"
proof -
  obtain q where eq: "p^Suc k=g*q" using div by (rule dvdE)
  have pp0: "0<p" using pp unfolding term_prime_def by arith
  have cases: "gcd q p=1 \<or> gcd q p=p" using pp gcd_dvd2[of q p] unfolding term_prime_def by blast
  then show ?thesis
  proof
    assume "gcd q p=1"
    then have cp: "coprime q (p^Suc k)" by (simp only: coprime_power_right_iff; simp add: coprime_iff_gcd_eq_1)
    have "q dvd p^Suc k" using eq by simp
    then have "gcd q (p^Suc k)=q" by (rule gcd_proj1_if_dvd_nat)
    with cp have "q=1" by (simp only: coprime_iff_gcd_eq_1)
    with eq show ?thesis by simp
  next
    assume "gcd q p=p"
    then have "p dvd q" using gcd_dvd1[of q p] by metis
    then obtain s where qs: "q=p*s" by (rule dvdE)
    have "p*(p^k)=p*(g*s)" using eq by (simp only: power_Suc qs ac_simps)
    then have "p^k=g*s" using pp0 by simp
    then show ?thesis by auto
  qed
qed

lemma prime_power_rank_iff:
  assumes pp: "term_prime p"
  shows "first_zero_index d (p^Suc k) \<longleftrightarrow> (d dvd fib (p^Suc k) \<and> \<not>d dvd fib (p^k))"
proof -
  have big: "1<p" using pp unfolding term_prime_def by blast
  have pos: "0<p^k" using big by simp
  have grow: "p^k<p^Suc k" using big by simp
  show ?thesis
  proof
    assume "first_zero_index d (p^Suc k)"
    with grow pos show "d dvd fib (p^Suc k) \<and> \<not>d dvd fib (p^k)" unfolding first_zero_index_def by (meson not_le)
  next
    assume layer: "d dvd fib (p^Suc k) \<and> \<not>d dvd fib (p^k)"
    have minimal: "p^Suc k\<le>m" if hm: "0<m" and hit: "d dvd fib m" for m
    proof -
      let ?g="gcd (p^Suc k) m"
      have shared: "d dvd fib ?g" using layer hit fib_shared_divisor by blast
      from prime_power_step[OF pp gcd_dvd1, of k m] show ?thesis
      proof
        assume "?g=p^Suc k" then show ?thesis using dvd_imp_le[OF gcd_dvd2 hm, of "p^Suc k"] by simp
      next
        assume "?g dvd p^k" then have "fib ?g dvd fib (p^k)" by (rule fib_dvd_of_index)
        with shared layer show ?thesis using dvd_trans by blast
      qed
    qed
    with layer grow show "first_zero_index d (p^Suc k)" unfolding first_zero_index_def by auto
  qed
qed

lemma dyadic_divisor_rank:
  assumes big: "1<d" and div: "d dvd lucas (2^j)"
  shows "first_zero_index d (2^Suc j)"
proof -
  have two: "term_prime 2" by (rule term_prime_check; code_simp)
  have hit: "lucas (2^j) dvd fib (2^Suc j)" by (simp only: power_Suc fib_double_lucas; simp)
  have miss: "\<not>d dvd fib (2^j)"
  proof
    assume "d dvd fib (2^j)"
    then have "d dvd gcd (fib (2^j)) (lucas (2^j))" using div by simp
    then have "d dvd 1" by (simp only: fib_dyadic_coprime_at_index)
    with big show False by simp
  qed
  show ?thesis using div hit miss prime_power_rank_iff[OF two] dvd_trans by blast
qed

lemma dyadic_divisor_hits:
  assumes "1<d" "d dvd lucas (2^j)"
  shows "d dvd fib m \<longleftrightarrow> 2^Suc j dvd m"
  by (rule fib_rank_test[OF dyadic_divisor_rank[OF assms]])

lemma dyadic_fib_gcd: "gcd (lucas (2^j)) (fib m)=(if 2^Suc j dvd m then lucas (2^j) else 1)"
proof (cases "2^Suc j dvd m")
  case True
  have "lucas (2^j) dvd fib (2^Suc j)" by (simp only: power_Suc fib_double_lucas; simp)
  then have "lucas (2^j) dvd fib m" using fib_dvd_of_index[OF True] dvd_trans by blast
  then show ?thesis using True gcd_proj1_if_dvd_nat by metis
next
  case False
  let ?g="gcd (lucas (2^j)) (fib m)"
  have lp: "0<lucas n" for n by (induction n rule: convolution_induct) simp_all
  have pos: "0<?g" using lp[of "2^j"] by simp
  have "\<not>1<?g"
  proof
    assume big: "1<?g"
    have first: "?g dvd lucas (2^j)" by simp
    have second: "?g dvd fib m" by simp
    from dyadic_divisor_hits[OF big first, of m] second False show False by blast
  qed
  then have "?g=1" using pos by arith
  then show ?thesis using False by simp
qed

lemma dyadic_prime_rank_exists: "0<j \<Longrightarrow> \<exists>p. term_prime p \<and> p dvd lucas (2^j) \<and> first_zero_index p (2^Suc j)"
  using lucas_dyadic_new_prime[of j] dyadic_divisor_rank[of _ j] unfolding term_prime_def by blast

lemma dyadic_lucas_hits:
  assumes big: "1<d" and div: "d dvd lucas (2^j)"
  shows "d dvd lucas m \<longleftrightarrow> (2^j dvd m \<and> \<not>2^Suc j dvd m)"
proof
  assume hit: "d dvd lucas m"
  have "d dvd fib (2*m)" using hit by (simp only: fib_double_lucas; simp)
  then have "2^Suc j dvd 2*m" using dyadic_divisor_hits[OF big div] by blast
  then have base: "2^j dvd m" by (simp only: power_Suc; simp)
  have "\<not>2^Suc j dvd m"
  proof
    assume "2^Suc j dvd m" then have f: "d dvd fib m" using dyadic_divisor_hits[OF big div] by blast
    with hit have "d dvd gcd (fib m) (lucas m)" by simp
    then have "d dvd gcd (fib m) 2" by (simp only: fib_lucas_gcd)
    then have "d dvd 2" by simp
    then have two: "d=2" using dvd_imp_le[of d 2] big by arith
    have evenL: "2 dvd lucas (2^j)" using div two by blast
    have evenF: "2 dvd fib (2^j)" using evenL lucas_even_iff lucas_fib_even_index by blast
    have "2 dvd gcd (fib (2^j)) (lucas (2^j))" using evenF evenL by simp
    then have "(2::nat) dvd 1" by (simp only: fib_dyadic_coprime_at_index)
    then show False by simp
  qed
  with base show "2^j dvd m \<and> \<not>2^Suc j dvd m" by blast
next
  assume idx: "2^j dvd m \<and> \<not>2^Suc j dvd m"
  then obtain s where eq: "m=2^j*s" by (meson dvdE)
  have odd: "odd s"
  proof
    assume "even s"
    then obtain t where "s=2*t" by (meson dvdE)
    then have "m=2^Suc j*t" using eq by (simp add: power_Suc ac_simps)
    with idx show False by auto
  qed
  then obtain t where "s=2*t+1" by (auto elim: oddE)
  then have hit: "lucas (2^j) dvd lucas m" using eq lucas_odd_multiple[of "2^j" t] by simp
  from dvd_trans[OF div hit] show "d dvd lucas m" .
qed

lemma dyadic_lucas_gcd:
  "gcd (lucas (2^j)) (lucas m)=(if 2^j dvd m \<and> \<not>2^Suc j dvd m then lucas (2^j) else 1)"
proof -
  let ?a="lucas (2^j)"
  let ?g="gcd ?a (lucas m)"
  have lp: "0<lucas n" for n by (induction n rule: convolution_induct) simp_all
  have pos: "0<?a" by (rule lp)
  show ?thesis
  proof (cases "2^j dvd m \<and> \<not>2^Suc j dvd m")
    case True
    have "?a dvd lucas m" using dyadic_lucas_hits[of ?a j m] True pos
      by (cases "?a=1"; simp_all; arith)
    then show ?thesis using True gcd_proj1_if_dvd_nat by metis
  next
    case False
    have gp: "0<?g" using pos by simp
    have "\<not>1<?g"
    proof
      assume big: "1<?g"
      have first: "?g dvd ?a" by simp
      have second: "?g dvd lucas m" by simp
      from dyadic_lucas_hits[OF big first, of m] second False show False by blast
    qed
    then have "?g=1" using gp by arith
    then show ?thesis by (simp only: if_not_P[OF False])
  qed
qed


lemma trace_flip:
  "lucas n*fib (Suc n)+lucas (Suc n)*fib (Suc(Suc n))=
   (fib n^2+fib (Suc n)^2)+(fib (Suc n)^2+fib (Suc(Suc n))^2)"
proof -
  note balance= arg_cong[where f="\<lambda>v. v * fib (Suc n)", OF convolution_trace[of n]]
  show ?thesis using balance by (simp only: lucas_from_fib seq.simps(3); simp add: algebra_simps power2_eq_square; arith)
qed

lemma lucas_signed_double:
  "lucas (2*k)*fib (Suc(2*k))=fib (Suc(2*(2*k)))+1 \<and>
   lucas (Suc(2*k))*fib (Suc(Suc(2*k)))+1=fib (Suc(2*Suc(2*k)))"
proof -
  have dbl: "fib (Suc(2*n))=fib n^2+fib (Suc n)^2" for n using odd_double[of n] by (simp only: mult_2)
  have pair: "lucas (2*k)*fib (Suc(2*k))=(fib (2*k)^2+fib (Suc(2*k))^2)+1 \<and>
    lucas (Suc(2*k))*fib (Suc(Suc(2*k)))+1=fib (Suc(2*k))^2+fib (Suc(Suc(2*k)))^2"
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have ix: "2*Suc k=Suc(Suc(2*k))" by simp
    show ?case using Suc.IH trace_flip[of "Suc(2*k)"] trace_flip[of "Suc(Suc(2*k))"]
      by (simp only: ix; presburger)
  qed
  from pair show ?thesis by (simp only: dbl[of "2*k"] dbl[of "Suc(2*k)"])
qed

lemma dyadic_negative_multiplier:
  assumes "0<j" "d dvd lucas(2^j)"
  shows "d dvd fib (Suc(2^Suc j))+1"
proof -
  obtain k where j: "j=Suc k" using assms(1) by (cases j; auto)
  have eq: "lucas (2^j)*fib (Suc(2^j))=fib (Suc(2^Suc j))+1"
    using lucas_signed_double[of "2^k"] by (simp only: j power_Suc; blast)
  show ?thesis by (subst eq[symmetric]; rule dvd_mult2[OF assms(2)])
qed

definition fib_return :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fib_return d t \<longleftrightarrow> d dvd fib t \<and> fib (Suc t) mod d=1 mod d"
definition least_fib_period where
  "least_fib_period d t \<longleftrightarrow> 0<t \<and> fib_return d t \<and> (\<forall>m. 0<m \<longrightarrow> fib_return d m \<longrightarrow> t\<le>m)"

lemma fib_sign_reversal:
  assumes hit: "d dvd fib r" and neg: "d dvd fib (Suc r)+1"
  shows "d dvd fib (r+n)+fib n"
proof (induction n rule: convolution_induct)
  case zero then show ?case using hit by simp
next
  case one then show ?case using neg by simp
next
  case (more n)
  then have "d dvd (fib (r+n)+fib n)+(fib (r+Suc n)+fib (Suc n))" by (rule dvd_add)
  then show ?case by (simp add: ac_simps)
qed

lemma positive_rank_period:
  assumes "first_zero_index d r" "fib (Suc r) mod d=1 mod d"
  shows "least_fib_period d r"
  using assms unfolding first_zero_index_def least_fib_period_def fib_return_def by blast

lemma double_sign_return:
  assumes big: "2<d" and hit: "d dvd fib t" and neg: "d dvd fib (Suc t)+1"
  shows "fib_return d (2*t) \<and> \<not>fib_return d t"
proof -
  have twice: "d dvd fib (2*t)" by (simp only: fib_double_lucas; rule dvd_mult2[OF hit])
  have rev: "d dvd fib (Suc(2*t))+fib (Suc t)" using fib_sign_reversal[OF hit neg, of "Suc t"] by (simp only: mult_2 add_Suc_right)
  have diff: "d dvd fib (Suc(2*t))-1" using dvd_diff_nat[OF rev neg] by simp
  obtain q where eq: "fib (Suc(2*t))-1=d*q" using diff by (rule dvdE)
  have lp: "0<fib (Suc n)" for n by (induction n) simp_all
  have value_eq: "fib (Suc(2*t))=1+d*q" using eq lp[of "2*t"] by arith
  have returned: "fib_return d (2*t)" unfolding fib_return_def by (simp only: twice value_eq mod_mult_self2 simp_thms)
  have "\<not>fib_return d t"
  proof
    assume "fib_return d t" then have rem: "fib (Suc t) mod d=1 mod d" unfolding fib_return_def by blast
    have "(fib (Suc t)+1) mod d=(1+1) mod d" by (metis rem mod_add_left_eq)
    then show False using big neg by simp
  qed
  with returned show ?thesis by blast
qed

lemma negative_rank_period:
  assumes big: "2<d" and first: "first_zero_index d r" and neg: "d dvd fib (Suc r)+1"
  shows "least_fib_period d (2*r)"
proof -
  have pos: "0<r" and hit: "d dvd fib r" using first unfolding first_zero_index_def by blast+
  from double_sign_return[OF big hit neg] have returned: "fib_return d (2*r)" and miss: "\<not>fib_return d r" by blast+
  have minimal: "2*r\<le>m" if hm: "0<m" and ret: "fib_return d m" for m
  proof -
    have "r dvd m" using ret fib_rank_test[OF first, of m] unfolding fib_return_def by blast
    then obtain s where eq: "m=r*s" by (rule dvdE)
    have "s\<noteq>1" using eq ret miss by (intro notI; simp_all)
    then have "2\<le>s" using hm eq by (cases s; simp_all; arith)
    then show ?thesis using mult_left_mono[of 2 s r] eq by (simp add: ac_simps)
  qed
  show ?thesis using pos returned minimal unfolding least_fib_period_def by auto
qed

lemma lucas_modulus_period:
  assumes "2\<le>n" shows "least_fib_period (lucas n) (if even n then 4*n else 2*n)"
proof (cases "even n")
  case True
  then obtain k where eq: "n=2*k" by (meson dvdE)
  have "lucas n dvd fib (Suc(2*n))+1" using lucas_signed_double[of k] eq by (metis dvd_triv_left)
  from negative_rank_period[OF _ lucas_index_rank[OF assms] this] lucas_size[OF assms] True
  show ?thesis by simp
next
  case False
  then obtain k where eq: "n=Suc(2*k)" by (auto elim: oddE)
  have "fib (Suc(2*n))=lucas n*fib (Suc n)+1" using lucas_signed_double[of k] by (simp only: eq; arith)
  then have returned: "fib (Suc(2*n)) mod lucas n=1 mod lucas n" by (simp only: mod_mult_self4)
  show ?thesis using positive_rank_period[OF lucas_index_rank[OF assms] returned] False by simp
qed

lemma dyadic_divisor_period:
  assumes pos: "0<j" and big: "1<d" and div: "d dvd lucas (2^j)"
  shows "least_fib_period d (2^Suc(Suc j))"
proof -
  have "d\<noteq>2"
  proof
    assume "d=2" then have ev: "2 dvd lucas (2^j)" using div by blast
    then have "2 dvd fib (2^j)" using lucas_fib_even_index lucas_even_iff by blast
    with ev have "2 dvd gcd (fib (2^j)) (lucas (2^j))" by simp
    then have "(2::nat) dvd 1" by (simp only: fib_dyadic_coprime_at_index)
    then show False by simp
  qed
  then have "2<d" using big by arith
  from negative_rank_period[OF this dyadic_divisor_rank[OF big div] dyadic_negative_multiplier[OF pos div]]
  show ?thesis by (simp only: power_Suc)
qed

lemma fib_return_shift:
  assumes ret: "fib_return d t"
  shows "fib (t+n) mod d=fib n mod d"
proof (induction n rule: convolution_induct)
  case zero then show ?case using ret unfolding fib_return_def by simp
next
  case one then show ?case using ret unfolding fib_return_def by simp
next
  case (more n)
  have "(fib (t+n)+fib (t+Suc n)) mod d=(fib n+fib (Suc n)) mod d"
    using more by (metis mod_add_eq)
  then show ?case by simp
qed

lemma fib_period_test:
  assumes per: "least_fib_period d t"
  shows "fib_return d m \<longleftrightarrow> t dvd m"
proof -
  have pos: "0<t" and ret: "fib_return d t" using per unfolding least_fib_period_def by blast+
  have shift: "fib (t*k+n) mod d=fib n mod d" for k n
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have eq: "t*Suc k+n=t+(t*k+n)" by (simp add: ac_simps)
    from Suc.IH fib_return_shift[OF ret, of "t*k+n"] show ?case by (simp only: eq)
  qed
  let ?a="m mod t"
  have eq: "t*(m div t)+?a=m" by simp
  have f: "fib m mod d=fib ?a mod d" using shift[of "m div t" ?a] by (simp only: eq)
  have g: "fib (Suc m) mod d=fib (Suc ?a) mod d" using shift[of "m div t" "Suc ?a"] by (simp only: add_Suc_right eq)
  have red: "fib_return d m \<longleftrightarrow> fib_return d ?a"
    unfolding fib_return_def using f g by (metis mod_0_imp_dvd dvd_imp_mod_0)
  show ?thesis
  proof
    assume h: "fib_return d m"
    have "?a=0"
    proof (rule ccontr)
      assume "?a\<noteq>0"
      with h red per have "t\<le>?a" unfolding least_fib_period_def by auto
      with mod_less_divisor[OF pos, of m] show False by arith
    qed
    then show "t dvd m" by (rule mod_0_imp_dvd)
  next
    assume "t dvd m" then have "?a=0" by simp
    with red show "fib_return d m" by (simp add: fib_return_def)
  qed
qed

lemma lucas_modulus_period_all:
  "least_fib_period (lucas n) (if n=0 then 3 else if n=1 then 1 else if even n then 4*n else 2*n)"
proof (cases "n=0")
  case True
  have first: "first_zero_index 2 3" by (subst rank_certificate) code_simp
  have unit: "fib (Suc 3) mod 2=1 mod 2" by code_simp
  have "least_fib_period 2 3" by (rule positive_rank_period[OF first unit])
  then show ?thesis using True by simp
next
  case False
  show ?thesis
  proof (cases "n=1")
    case True
    have "least_fib_period 1 1" unfolding least_fib_period_def fib_return_def by auto
    then show ?thesis using True by simp
  next
    case no: False
    with False have "2\<le>n" by arith
    from lucas_modulus_period[OF this] no False show ?thesis by simp
  qed
qed


lemma period_from_return:
  assumes pos: "0<t" and ret: "fib_return d t"
  shows "\<exists>q. least_fib_period d q \<and> q dvd t"
proof -
  let ?P="\<lambda>q. 0<q \<and> fib_return d q"
  let ?q="LEAST q. ?P q"
  have exists: "?P t" using pos ret by blast
  have chosen: "?P ?q" by (rule LeastI[where P="\<lambda>q. 0<q \<and> fib_return d q" and k=t, OF exists])
  have least: "?q\<le>m" if "?P m" for m by (rule Least_le; rule that)
  have per: "least_fib_period d ?q" using chosen least unfolding least_fib_period_def by blast
  have "?q dvd t" using ret fib_period_test[OF per, of t] by blast
  with per show ?thesis by blast
qed

lemma prime_power_period_certificate:
  assumes first: "first_zero_index d r" and pp: "term_prime p"
  shows "least_fib_period d (r*p^Suc k) \<longleftrightarrow> fib_return d (r*p^Suc k) \<and> \<not>fib_return d (r*p^k)"
proof -
  have hr: "0<r" using first unfolding first_zero_index_def by blast
  have big: "1<p" using pp unfolding term_prime_def by blast
  have lo: "0<r*p^k" using hr big by simp
  have grow: "r*p^k<r*p^Suc k" using hr big by simp
  show ?thesis
  proof
    assume "least_fib_period d (r*p^Suc k)"
    with lo grow show "fib_return d (r*p^Suc k) \<and> \<not>fib_return d (r*p^k)" unfolding least_fib_period_def by (meson not_le)
  next
    assume layer: "fib_return d (r*p^Suc k) \<and> \<not>fib_return d (r*p^k)"
    have high: "0<r*p^Suc k" using grow by arith
    obtain q where per: "least_fib_period d q" and div: "q dvd r*p^Suc k" using layer period_from_return[OF high] by blast
    have "d dvd fib q" using per unfolding least_fib_period_def fib_return_def by blast
    then have "r dvd q" using fib_rank_test[OF first, of q] by blast
    then obtain b where eq: "q=r*b" by (rule dvdE)
    have sub: "b dvd p^Suc k" using div hr by (simp add: eq)
    from prime_power_step[OF pp sub] show "least_fib_period d (r*p^Suc k)"
    proof
      assume "b=p^Suc k" with eq per show ?thesis by simp
    next
      assume "b dvd p^k" then have "q dvd r*p^k" using eq by simp
      with fib_period_test[OF per, of "r*p^k"] layer show ?thesis by blast
    qed
  qed
qed

lemma double_balance:
  "fib n*lucas (Suc n)+lucas n*fib (Suc n)=2*fib (Suc(2*n))"
proof -
  note balance=arg_cong[where f="\<lambda>v. v*fib (Suc n)", OF convolution_trace[of n]]
  show ?thesis using balance by (simp only: mult_2 odd_double lucas_from_fib; simp add: algebra_simps power2_eq_square; arith)
qed

lemma fib_signed_double:
  "fib (Suc(2*(2*k)))=fib (2*k)*lucas (Suc(2*k))+1 \<and>
   fib (Suc(2*Suc(2*k)))+1=fib (Suc(2*k))*lucas (Suc(Suc(2*k)))"
  using lucas_signed_double[of k] double_balance[of "2*k"] double_balance[of "Suc(2*k)"] by presburger

lemma fib_first_hit_successor:
  assumes "4\<le>n"
  shows "fib (Suc n) mod fib n=fib (n-1) \<and> 1<fib (n-1) \<and> fib (n-1)<fib n"
proof -
  have pos: "0<fib (Suc k)" for k by (induction k) simp_all
  have inc: "fib (Suc(Suc k))<fib (Suc(Suc(Suc k)))" for k using pos[of k] by (simp only: seq.simps(3); arith)
  have big: "1<fib (Suc(Suc(Suc k)))" for k by (induction k) (simp, use inc in fastforce)
  define k where "k=n-4"
  have eq: "n=Suc(Suc(Suc(Suc k)))" using assms unfolding k_def by arith
  have lt: "fib (n-1)<fib n" using inc[of "Suc k"] by (simp only: eq; simp)
  have l: "1<fib (n-1)" using big[of k] by (simp only: eq; simp)
  have step: "fib (Suc n)=fib (n-1)+fib n" using eq by (cases n; simp)
  show ?thesis using lt l by (simp only: step mod_add_self2 mod_add_self1 mod_less lt simp_thms; simp add: lt l)
qed

lemma fib_modulus_period:
  assumes hn: "4\<le>n"
  shows "least_fib_period (fib n) (if even n then 2*n else 4*n)"
proof -
  have first: "first_zero_index (fib n) n" by (rule fib_index_rank; use hn in arith)
  have two: "term_prime 2" by (rule term_prime_check; code_simp)
  have twice: "fib n dvd fib (2*n)" by (rule fib_dvd_of_index; simp)
  note bounds=fib_first_hit_successor[OF hn]
  show ?thesis
  proof (cases "even n")
    case True
    then obtain k where eq: "n=2*k" by (meson dvdE)
    have value_eq: "fib (Suc(2*n))=fib n*lucas (Suc n)+1" using fib_signed_double[of k] by (simp only: eq; blast)
    have yes: "fib_return (fib n) (2*n)" unfolding fib_return_def by (simp only: twice value_eq mod_mult_self4 simp_thms)
    have no: "\<not>fib_return (fib n) n" using bounds unfolding fib_return_def by (auto simp: mod_less)
    note cert= prime_power_period_certificate[OF first two, of 0]
    have e1: "n*2^Suc 0=2*n" by (simp add: mult.commute)
    have e0: "n*2^0=n" by simp
    show ?thesis using cert yes no by (simp only: e1 e0 if_P[OF True]; blast)
  next
    case False
    then obtain k where eq: "n=Suc(2*k)" by (auto elim: oddE)
    have neg: "fib n dvd fib (Suc(2*n))+1" using fib_signed_double[of k] eq by (metis dvd_triv_left)
    have large: "2<fib n" using bounds by arith
    have pair: "fib_return (fib n) (2*(2*n)) \<and> \<not>fib_return (fib n) (2*n)" by (rule double_sign_return[OF large twice neg])
    note cert=prime_power_period_certificate[OF first two, of 1]
    have e2: "n*2^Suc 1=4*n" by (simp add: mult.commute)
    have e1: "n*2^1=2*n" by (simp add: mult.commute)
    have e4: "2*(2*n)=4*n" by simp
    show ?thesis using cert pair by (simp only: e2 e1 e4 if_not_P[OF False]; blast)
  qed
qed

lemma fib_modulus_period_all:
  "least_fib_period (fib n) t \<longleftrightarrow> 0<n \<and> t=(if n\<le>2 then 1 else if n=3 then 3 else if even n then 2*n else 4*n)"
proof (cases "n=0")
  case True
  have pos: "0<fib (Suc k)" for k by (induction k) simp_all
  have "\<not>least_fib_period 0 t" using pos unfolding least_fib_period_def fib_return_def by (cases t; auto)
  then show ?thesis using True by simp
next
  case False
  let ?p="if n\<le>2 then 1 else if n=3 then 3 else if even n then 2*n else 4*n"
  have per: "least_fib_period (fib n) ?p"
  proof (cases "n\<le>2")
    case True
    with False have "n=1 \<or> n=2" by arith
    then show ?thesis using lucas_modulus_period_all[of 1] by (elim disjE; simp add: numeral_eq_Suc)
  next
    case large: False
    show ?thesis
    proof (cases "n=3")
      case True then show ?thesis using lucas_modulus_period_all[of 0] by (simp add: numeral_eq_Suc)
    next
      case False with large have "4\<le>n" by arith
      then show ?thesis using fib_modulus_period[of n] False large by simp
    qed
  qed
  have unique: "a=b" if "least_fib_period (fib n) a" "least_fib_period (fib n) b" for a b
    using that unfolding least_fib_period_def by (intro le_antisym; blast)
  have nt: "0<n" using False by arith
  show ?thesis using unique[OF _ per, of t] per nt by blast
qed

lemma lucas_fib_add_coordinates:
  "2*lucas (m+n)=lucas m*lucas n+5*fib m*fib n \<and>
   2*fib (m+n)=fib m*lucas n+lucas m*fib n"
proof (induction n rule: convolution_induct)
  case zero then show ?case by simp
next
  case one then show ?case using convolution_trace[of m] lucas_from_fib[of m] by simp
next
  case (more n) then show ?case
    by (simp only: add_Suc_right seq.simps(3) distrib_left distrib_right; arith)
qed

lemma fib_multiple_expansion:
  "\<exists>a b. 2^Suc k*lucas (m*Suc k)=2*lucas m^Suc k+fib m^2*a \<and>
         2^Suc k*fib (m*Suc k)=2*Suc k*fib m*lucas m^k+fib m^3*b"
proof (induction k)
  case 0 then show ?case by (intro exI[of _ 0]; simp)
next
  case (Suc k)
  let ?c="2^Suc k::nat" and ?f="fib m" and ?z="lucas m"
  let ?x="lucas (m*Suc k)" and ?y="fib (m*Suc k)"
  obtain a b where la: "?c*?x=2*?z^Suc k+?f^2*a" and fb: "?c*?y=2*Suc k*?f*?z^k+?f^3*b"
    using Suc.IH by blast
  have combine: "c*(x*z+5*y*f)=c*x*z+5*(c*y)*f" "c*(y*z+x*f)=c*y*z+(c*x)*f"
    for c x z y f :: nat by (simp_all add: algebra_simps)
  have shift: "m*Suc(Suc k)=m*Suc k+m" by simp
  have dbl: "2^Suc(Suc k)*v=?c*(2*v)" for v by simp
  show ?case
    apply (rule exI[of _ "?z*a+5*(2*Suc k*?z^k+?f^2*b)"])
    apply (rule exI[of _ "a+?z*b"])
    by (simp only: shift dbl lucas_fib_add_coordinates[of "m*Suc k" m, THEN conjunct1] lucas_fib_add_coordinates[of "m*Suc k" m, THEN conjunct2] ; simp only: combine(1); simp only: combine(2); simp only: la fb; simp add: algebra_simps power2_eq_square power3_eq_cube)
qed

lemma fib_quotient_square_test:
  assumes prime: "term_prime p" and hp: "2<p" and hm: "0<m" and hit: "p dvd fib m" and dh: "h dvd p^2"
  shows "h dvd fib (m*k) div fib m \<longleftrightarrow> h dvd k"
proof (cases k)
  case 0 then show ?thesis by simp
next
  case (Suc i)
  let ?f="fib m" and ?z="lucas m" and ?q="fib (m*Suc i) div fib m"
  have pos0: "0<fib (Suc j)" for j by (induction j) simp_all
  obtain j where mj: "m=Suc j" using hm by (cases m) auto
  have pos: "0<?f" unfolding mj by (rule pos0)
  have eq: "?q*?f=fib (m*Suc i)" using fib_dvd_of_index[of m "m*Suc i"] by simp
  obtain b where hb: "2^Suc i*fib (m*Suc i)=2*Suc i*?f*?z^i+?f^3*b"
    using fib_multiple_expansion[where m=m and k=i] by blast
  have "(2^Suc i*?q)*?f=(2*Suc i*?z^i+?f^2*b)*?f"
  proof -
    have "(2^Suc i*?q)*?f=2^Suc i*fib (m*Suc i)" by (simp only: mult.assoc eq)
    also have "...=(2*Suc i*?z^i+?f^2*b)*?f" unfolding hb by (simp add: algebra_simps power2_eq_square power3_eq_cube)
    finally show ?thesis .
  qed
  then have scaled: "2^Suc i*?q=2*Suc i*?z^i+?f^2*b" using pos by simp
  have cop: "coprime h z" if miss: "\<not>p dvd z" for z
  proof -
    let ?g="gcd h z"
    have g: "?g dvd p^2" by (rule dvd_trans[OF gcd_dvd1 dh])
    have "\<not>p dvd ?g" using miss by (meson dvd_trans gcd_dvd2)
    moreover have "?g = p^2 \<or> ?g dvd p" using prime_power_step[OF prime, of ?g 1] g by (simp add: power2_eq_square)
    moreover have "p dvd p^2" by (simp add: power2_eq_square)
    ultimately have "?g=1" using prime unfolding term_prime_def by metis
    then show ?thesis by (simp add: coprime_iff_gcd_eq_1)
  qed
  have cp: "coprime h 2" using hp by (intro cop) (auto dest: dvd_imp_le)
  have cz: "coprime h ?z"
  proof (rule cop, rule notI)
    assume "p dvd ?z"
    then have "p dvd gcd ?f ?z" using hit by simp
    then have "p dvd 2" unfolding fib_lucas_gcd by simp
    with hp show False by (auto dest: dvd_imp_le)
  qed
  have err: "h dvd ?f^2*b" using dvd_trans[OF dh dvd_power_same[OF hit, of 2]] by simp
  have "h dvd ?q \<longleftrightarrow> h dvd 2^Suc i*?q" using cp by (simp add: coprime_dvd_mult_right_iff)
  also have "... \<longleftrightarrow> h dvd 2*Suc i*?z^i+?f^2*b" unfolding scaled by simp
  also have "... \<longleftrightarrow> h dvd Suc i"
  proof -
    have czp: "coprime h (?z^i)" using cz by simp
    show ?thesis
    by (simp only: dvd_add_left_iff[OF err] coprime_dvd_mult_left_iff[OF czp] coprime_dvd_mult_right_iff[OF cp])
  qed
  finally show ?thesis by (simp only: Suc)
qed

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

definition valuation where "valuation p x=division_depth p x x"

lemma valuation_test: "1<p \<Longrightarrow> 0<x \<Longrightarrow> p^e dvd x \<longleftrightarrow> e\<le>valuation p x"
  unfolding valuation_def by (rule power_depth_test)

lemma valuation_parts:
  assumes hp: "1<p" and hx: "0<x"
  obtains u where "x=p^(valuation p x)*u" "\<not>p dvd u"
proof -
  let ?e="valuation p x"
  have "p^?e dvd x" using valuation_test[OF hp hx, of ?e] by simp
  then obtain u where xu: "x=p^?e*u" by (rule dvdE)
  have "\<not>p dvd u"
  proof
    assume "p dvd u"
    then obtain w where "u=p*w" by (rule dvdE)
    with xu have "p^Suc ?e dvd x" unfolding dvd_def by (intro exI[of _ w]) (simp add: algebra_simps)
    then show False using valuation_test[OF hp hx, of "Suc ?e"] by simp
  qed
  then show thesis by (rule that[OF xu])
qed

lemma valuation_unit_factor:
  assumes hp: "1<p" and unit: "\<not>p dvd u"
  shows "valuation p (p^e*u)=e"
proof -
  have nz: "0<p^e" using hp by simp
  have pos: "0<p^e*u" using unit nz by (cases u) simp_all
  have lo: "p^e dvd p^e*u" by simp
  have hi: "\<not>p^Suc e dvd p^e*u" using nz unit by (simp only: power_Suc2; simp)
  show ?thesis using valuation_test[OF hp pos, of e] valuation_test[OF hp pos, of "Suc e"] lo hi by arith
qed

lemma valuation_product:
  assumes prime: "term_prime p" and hx: "0<x" and hy: "0<y"
  shows "valuation p (x*y)=valuation p x+valuation p y"
proof -
  let ?a="valuation p x" and ?b="valuation p y"
  have hp: "1<p" using prime unfolding term_prime_def by simp
  obtain u where xu: "x=p^?a*u" and nu: "\<not>p dvd u" by (rule valuation_parts[OF hp hx])
  obtain v where yv: "y=p^?b*v" and nv: "\<not>p dvd v" by (rule valuation_parts[OF hp hy])
  have cp: "coprime p u"
  proof -
    have "gcd p u=1 \<or> gcd p u=p" using prime unfolding term_prime_def by blast
    with gcd_dvd2[of p u] nu show ?thesis by (auto simp only: coprime_iff_gcd_eq_1)
  qed
  have uv: "\<not>p dvd u*v" using nv by (simp only: coprime_dvd_mult_right_iff[OF cp]; blast)
  have form: "x*y=p^(?a+?b)*(u*v)" using arg_cong2[OF xu yv, of "times"] by (simp only: power_add; simp add: ac_simps)
  show ?thesis by (subst form) (rule valuation_unit_factor[OF hp uv])
qed

lemma fib_odd_prime_lte:
  assumes prime: "term_prime p" and hp: "2<p" and hm: "0<m" and hk: "0<k" and hit: "p dvd fib m"
  shows "valuation p (fib (m*k))=valuation p (fib m)+valuation p k"
proof -
  have big: "1<p" using hp by arith
  have pos0: "0<fib (Suc j)" for j by (induction j) simp_all
  have pos: "0<fib a" if "0<a" for a
  proof -
    have eq: "Suc (a-1)=a" using that by arith
    from pos0[of "a-1"] show ?thesis by (simp only: eq)
  qed
  have local_step: "valuation p (fib (a*b))=valuation p (fib a)+valuation p b"
    if ha: "0<a" and hb: "0<b" and div: "p dvd fib a" and short: "\<not>p^2 dvd b" for a b
  proof -
    let ?q="fib (a*b) div fib a"
    have fac: "?q*fib a=fib (a*b)" using fib_dvd_of_index[of a "a*b"] by simp
    have full: "0<fib (a*b)" by (rule pos) (use ha hb in simp)
    have qp: "0<?q*fib a" by (simp only: fac full)
    have qpos: "0<?q"
    proof (rule ccontr)
      assume "\<not>0<?q" then have z: "?q=0" by arith
      from qp show False by (simp only: z mult_zero_left less_irrefl)
    qed
    have cert: "e\<le>valuation p ?q \<longleftrightarrow> e\<le>valuation p b" if "e\<le>2" for e
      using valuation_test[OF big qpos, of e] valuation_test[OF big hb, of e]
        fib_quotient_square_test[OF prime hp ha div le_imp_power_dvd[OF that, of p]] by blast
    have hi: "\<not>2\<le>valuation p b" using short valuation_test[OF big hb, of 2] by blast
    have same: "valuation p ?q=valuation p b" using cert[of 1] cert[of 2] hi by arith
    from valuation_product[OF prime qpos pos[OF ha]] show ?thesis by (simp only: fac same add.commute)
  qed
  from hm hk hit show ?thesis
  proof (induction k arbitrary: m rule: less_induct)
    case (less k)
    show ?case
    proof (cases "p^2 dvd k")
      case False then show ?thesis by (rule local_step[OF less.prems])
    next
      case True
      have "p dvd k" using dvd_trans[OF _ True, of p] by (simp add: power2_eq_square)
      then obtain t where eq: "k=p*t" by (rule dvdE)
      have ht: "0<t" using eq less.prems(2) by (cases t) simp_all
      have lt: "t<k" unfolding eq using ht hp by simp
      have short: "\<not>p^2 dvd p" using hp by (auto dest: dvd_imp_le simp: power2_eq_square)
      note init = local_step[OF less.prems(1) _ less.prems(3) short]
      have pp: "0<p" using hp by arith
      have hit2: "p dvd fib (m*p)" by (rule dvd_trans[OF less.prems(3) fib_dvd_of_index]) simp
      note nextstep = less.IH[OF lt _ ht hit2]
      note vk = valuation_product[OF prime pp ht]
      have mp: "0<m*p" using pp less.prems(1) by simp
      from nextstep[OF mp] init[OF pp] vk show ?thesis by (simp only: eq mult.assoc add.assoc)
    qed
  qed
qed

lemma fib_valuation_from_rank:
  assumes prime: "term_prime p" and hp: "2<p" and first: "first_zero_index p r" and hn: "0<n"
  shows "valuation p (fib n)=(if r dvd n then valuation p (fib r)+valuation p (n div r) else 0)"
proof (cases "r dvd n")
  case True
  have hr: "0<r" and hit: "p dvd fib r" using first unfolding first_zero_index_def by auto
  have eq: "r*(n div r)=n" using True by simp
  have pos: "0<n div r" using eq hn by (cases "n div r") auto
  from fib_odd_prime_lte[OF prime hp hr pos hit] True show ?thesis by (simp only: eq if_True)
next
  case False then have miss: "\<not>p dvd fib n" using fib_rank_test[OF first, of n] by simp
  from valuation_unit_factor[of p "fib n" 0] hp miss False show ?thesis by simp
qed

lemma lucas_valuation_from_rank:
  assumes prime: "term_prime p" and hp: "2<p" and first: "first_zero_index p r" and hn: "0<n"
  shows "valuation p (lucas n)=(if r dvd 2*n \<and> \<not>r dvd n then valuation p (fib r)+valuation p (2*n div r) else 0)"
proof -
  have miss: "valuation p x=0" if "\<not>p dvd x" for x using valuation_unit_factor[of p x 0] that hp by simp
  show ?thesis
  proof (cases "r dvd n")
    case True
    then have hit: "p dvd fib n" using fib_rank_test[OF first, of n] by simp
    have "\<not>p dvd lucas n"
    proof
      assume "p dvd lucas n"
      then have "p dvd gcd (fib n) (lucas n)" using hit by simp
      then have "p dvd 2" unfolding fib_lucas_gcd by simp
      with hp show False by (auto dest: dvd_imp_le)
    qed
    with True miss show ?thesis by simp
  next
    case False
    then have z: "valuation p (fib n)=0" using fib_rank_test[OF first, of n] by (intro miss) auto
    have lpos: "0<lucas j" for j by (induction j rule: convolution_induct) simp_all
    have fpos: "0<fib (Suc j)" for j by (induction j) simp_all
    obtain j where nj: "n=Suc j" using hn by (cases n) auto
    have fp: "0<fib n" unfolding nj by (rule fpos)
    have pos: "0<2*n" using hn by simp
    note dbl = fib_valuation_from_rank[OF prime hp first pos]
    from dbl[unfolded fib_double_lucas valuation_product[OF prime fp lpos] z] False
    show ?thesis by simp
  qed
qed

lemma six_step_mod_eight:
  assumes step: "additive_sequence u"
  shows "u (n+6) mod 8=(5*u n) mod 8"
proof -
  interpret U: additive_sequence u by (rule step)
  have pos: "Suc(n+5)=n+6" by arith
  have f: "fib 5=5" "fib (Suc 5)=8" by code_simp+
  have block: "u(n+6)=5*u n+8*u(Suc n)" using U.addition[of n 5] by (simp only: pos f)
  show ?thesis by (simp only: block mod_mult_self2)
qed

lemma dyadic_seed_residues:
  "fib (6*k+3) mod 8=2 \<and> lucas (6*k+3) mod 8=4 \<and> lucas (6*k) mod 8=2"
proof (induction k)
  case 0 then show ?case by code_simp
next
  case (Suc k)
  have recF: "additive_sequence fib" and recL: "additive_sequence lucas"
    by (unfold_locales; simp)+
  have a: "6*Suc k+3=(6*k+3)+6" and b: "6*Suc k=6*k+6" by arith+
  have reduce: "(5*x) mod 8=(5*(x mod 8)) mod 8" for x::nat by (simp add: mod_mult_right_eq)
  show ?case
    apply (simp only: a six_step_mod_eight[OF recF, of "6*k+3"] six_step_mod_eight[OF recL, of "6*k+3"])
    apply (simp only: b six_step_mod_eight[OF recL, of "6*k"])
    using Suc.IH reduce[of "fib (6*k+3)"] reduce[of "lucas (6*k+3)"] reduce[of "lucas (6*k)"] by auto
qed

lemma dyadic_small_order:
  assumes hx: "0<x"
  shows "(x mod 8=2 \<longrightarrow> valuation 2 x=1) \<and> (x mod 8=4 \<longrightarrow> valuation 2 x=2)"
proof -
  have test: "2^j dvd x \<longleftrightarrow> j\<le>valuation 2 x" for j by (rule valuation_test[OF _ hx]) simp
  have nums: "(2::nat)^2=4" "(2::nat)^3=8" by simp_all
  have lo: "(2 dvd x)=(1\<le>valuation 2 x)" using test[of 1] by simp
  have mid: "(4 dvd x)=(2\<le>valuation 2 x)" using test[of 2] by (simp only: nums)
  have hi: "(8 dvd x)=(3\<le>valuation 2 x)" using test[of 3] by (simp only: nums)
  have rem: "x=8*(x div 8)+ x mod 8" by simp
  have two: "x mod 8=2 \<Longrightarrow> 2 dvd x \<and> \<not>4 dvd x" and four: "x mod 8=4 \<Longrightarrow> 4 dvd x \<and> \<not>8 dvd x"
    using rem by presburger+
  from lo mid hi two four show ?thesis by arith
qed

lemma lucas_two_valuation:
  "valuation 2 (lucas n)=(if 6 dvd n then 1 else if 3 dvd n then 2 else 0)"
proof -
  have pos: "0<lucas i" for i by (induction i rule: convolution_induct) simp_all
  note bounds = dyadic_small_order[OF pos, of n]
  show ?thesis
  proof (cases "6 dvd n")
    case True then obtain k where eq: "n=6*k" by (rule dvdE)
    have "lucas n mod 8=2" using dyadic_seed_residues[of k] unfolding eq by blast
    with bounds True show ?thesis by simp
  next
    case False
    show ?thesis
    proof (cases "3 dvd n")
      case True
      have eq: "6*(n div 6)+3=n" using True False by presburger
      have "lucas n mod 8=4" using dyadic_seed_residues[of "n div 6"] by (simp only: eq; blast)
      with bounds True False show ?thesis by simp
    next
      case neg: False then have miss: "\<not>2 dvd lucas n" using lucas_even_iff[of n] by simp
      from valuation_unit_factor[of 2 "lucas n" 0] False neg miss show ?thesis by simp
    qed
  qed
qed

lemma fib_two_valuation:
  assumes "0<n"
  shows "valuation 2 (fib n)=(if 6 dvd n then valuation 2 n+2 else if 3 dvd n then 1 else 0)"
using assms proof (induction n rule: less_induct)
  case (less n)
  have fp: "0<fib (Suc j)" for j by (induction j) simp_all
  have pos: "0<fib i" if hi: "0<i" for i
  proof -
    have eq: "Suc (i-1)=i" using hi by arith
    from fp[of "i-1"] show ?thesis by (simp only: eq)
  qed
  show ?case
  proof (cases "6 dvd n")
    case six: True
    let ?t="n div 2"
    have eq: "2*?t=n" and ht: "0<?t" and lt: "?t<n" and three: "3 dvd ?t" using six less.prems by presburger+
    have prime: "term_prime 2" by (rule term_prime_check; code_simp)
    have lp: "0<lucas i" for i by (induction i rule: convolution_induct) simp_all
    have dbl: "valuation 2 (fib n)=valuation 2 (fib ?t)+valuation 2 (lucas ?t)"
      using valuation_product[OF prime pos[OF ht] lp[of ?t]] by (simp only: fib_double_lucas[symmetric] eq)
    have two: "valuation 2 2=1" by (simp add: valuation_def eval_nat_numeral)
    have two_pos: "0<(2::nat)" by simp
    have scale: "valuation 2 n=1+valuation 2 ?t"
      using valuation_product[OF prime two_pos ht] by (simp only: eq two)
    note prev = less.IH[OF lt ht]
    show ?thesis
    proof (cases "6 dvd ?t")
      case True
      with dbl scale six prev lucas_two_valuation[of ?t] show ?thesis by simp
    next
      case False
      have odd: "\<not>2 dvd ?t" using False three by presburger
      have z: "valuation 2 ?t=0" using valuation_unit_factor[of 2 ?t 0] odd by simp
      from dbl scale six prev lucas_two_valuation[of ?t] False three z show ?thesis by simp
    qed
  next
    case six: False
    show ?thesis
    proof (cases "3 dvd n")
      case True
      have eq: "6*(n div 6)+3=n" using True six by presburger
      have res: "fib n mod 8=2" using dyadic_seed_residues[of "n div 6"] by (simp only: eq; blast)
      with dyadic_small_order[OF pos[OF less.prems]] six True show ?thesis by simp
    next
      case False
      have rank: "first_zero_index 2 3" by (subst rank_certificate) code_simp
      have miss: "\<not>2 dvd fib n" using False fib_rank_test[OF rank, of n] by simp
      from valuation_unit_factor[of 2 "fib n" 0] miss six False show ?thesis by simp
    qed
  qed
qed

lemma first_from_divisibility:
  assumes hr: "0<r" and test: "\<And>n. 0<n \<Longrightarrow> d dvd fib n \<longleftrightarrow> r dvd n"
  shows "first_zero_index d r"
  using hr test[of r] test unfolding first_zero_index_def by (meson dvd_refl dvd_imp_le)

lemma dyadic_fib_positive: assumes h: "0<n" shows "0<fib n"
proof -
  have p: "0<fib (Suc i)" for i by (induction i) simp_all
  show ?thesis using p h by (cases n) auto
qed

lemma two_power_rank:
  "first_zero_index (2^(Suc j)) (if j=0 then 3 else 6*2^(j-2))"
proof (cases j)
  case 0
  have base: "first_zero_index 2 3" by (subst rank_certificate; code_simp)
  from base 0 show ?thesis by simp
next
  case (Suc i)
  let ?e="Suc i-2"
  have prime: "term_prime 2" by (rule term_prime_check; code_simp)
  have six: "valuation 2 6=1" by code_simp
  have rank: "first_zero_index (2^(Suc(Suc i))) (6*2^?e)"
  proof (rule first_from_divisibility)
    show "0<(6::nat)*2^?e" by simp
    fix n::nat assume hn: "0<n"
    have test: "(2^Suc(Suc i) dvd fib n)=(Suc(Suc i)\<le>valuation 2 (fib n))"
      by (rule valuation_test[OF _ dyadic_fib_positive[OF hn]]) simp
    show "2^Suc(Suc i) dvd fib n \<longleftrightarrow> 6*2^?e dvd n"
    proof (cases "6 dvd n")
      case True then obtain k where eq: "n=6*k" by (rule dvdE)
      have hk: "0<k" using eq hn by auto
      have val: "valuation 2 n=1+valuation 2 k" unfolding eq using valuation_product[OF prime _ hk, of 6] by (simp only: six; simp)
      have rhs: "(6*2^?e dvd n)=(?e\<le>valuation 2 k)" unfolding eq using valuation_test[OF _ hk, of 2 ?e] by simp
      show ?thesis by (simp only: test rhs fib_two_valuation[OF hn] True if_True val; arith)
    next
      case False
      have miss: "\<not>6*2^?e dvd n" using False by (meson dvd_mult2 dvd_refl dvd_trans)
      from test fib_two_valuation[OF hn] False miss show ?thesis by (auto split: if_splits)
    qed
  qed
  with Suc show ?thesis by simp
qed

lemma odd_prime_power_rank:
  assumes prime: "term_prime p" and hp: "2<p" and first: "first_zero_index p r"
  shows "first_zero_index (p^Suc j) (r*p^(Suc j-valuation p (fib r)))"
proof (rule first_from_divisibility)
  let ?e="Suc j-valuation p (fib r)"
  have hr: "0<r" using first unfolding first_zero_index_def by simp
  show "0<r*p^?e" using hp hr by simp
  fix n::nat assume hn: "0<n"
  have big: "1<p" using hp by simp
  have test: "(p^Suc j dvd fib n)=(Suc j\<le>valuation p (fib n))" by (rule valuation_test[OF big dyadic_fib_positive[OF hn]])
  note val = fib_valuation_from_rank[OF prime hp first hn]
  show "p^Suc j dvd fib n \<longleftrightarrow> r*p^?e dvd n"
  proof (cases "r dvd n")
    case True then obtain k where eq: "n=r*k" by (rule dvdE)
    have hk: "0<k" using eq hn by auto
    have quotient: "n div r=k" using hr unfolding eq by simp
    have rhs: "(r*p^?e dvd n)=(?e\<le>valuation p k)" unfolding eq using valuation_test[OF big hk, of ?e] hr by simp
    show ?thesis by (simp only: test rhs val True if_True quotient; arith)
  next
    case False
    have miss: "\<not>r*p^?e dvd n" using False by (meson dvd_mult2 dvd_refl dvd_trans)
    from test val False miss show ?thesis by simp
  qed
qed

lemma rank_prime_factor_test:
  assumes hn: "0<n"
  shows "first_zero_index d n \<longleftrightarrow> d dvd fib n \<and> (\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> \<not>d dvd fib k)"
proof
  assume first: "first_zero_index d n"
  have miss: "\<not>d dvd fib k" if pr: "term_prime q" and eq: "n=k*q" for k q
  proof -
    have hk: "0<k" using hn eq by (cases k) auto
    have gt: "1<q" using pr unfolding term_prime_def by blast
    have "k*1<k*q" using hk gt by simp
    with first eq hk show ?thesis unfolding first_zero_index_def by (metis mult.right_neutral not_le)
  qed
  with first show "d dvd fib n \<and> (\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> \<not>d dvd fib k)" unfolding first_zero_index_def by blast
next
  assume rhs: "d dvd fib n \<and> (\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> \<not>d dvd fib k)"
  have least: "n\<le>m" if hm: "0<m" and other: "d dvd fib m" for m
  proof (rule ccontr)
    assume early: "\<not>n\<le>m"
    let ?g="gcd n m"
    have small: "?g<n" using dvd_imp_le[OF gcd_dvd2 hm, of n] early by arith
    obtain s where eq: "n=?g*s" using gcd_dvd1[of n m] by (elim dvdE)
    have gt: "1<s" using eq small by (cases "s=0"; cases "s=1"; simp_all; arith)
    obtain q w where pr: "term_prime q" and fac: "s=q*w" using term_has_prime[OF gt] by (meson dvdE)
    have nk: "n=(?g*w)*q" using eq fac by (metis mult.assoc mult.commute)
    have shared: "d dvd fib ?g" using rhs other fib_shared_divisor by blast
    have "fib ?g dvd fib (?g*w)" by (rule fib_dvd_of_index; simp)
    with rhs pr nk shared show False by (meson dvd_trans)
  qed
  with hn rhs show "first_zero_index d n" unfolding first_zero_index_def by blast
qed

lemma semiprime_rank_iff:
  assumes pa: "term_prime a" and pb: "term_prime b"
  shows "first_zero_index d (a*b) \<longleftrightarrow> d dvd fib (a*b) \<and> \<not>d dvd fib a \<and> \<not>d dvd fib b"
proof -
  have pos: "0<a*b" using pa pb unfolding term_prime_def by simp
  have classify: "k=a \<or> k=b" if pr: "term_prime q" and eq: "a*b=k*q" for k q
  proof -
    have gt: "1<q" and choices: "gcd q a=1 \<or> gcd q a=q" using pr gcd_dvd1[of q a] unfolding term_prime_def by blast+
    have div: "q dvd a*b" by (simp only: eq; simp)
    have "q dvd a \<or> q dvd b"
    using choices proof
      assume "gcd q a=1" then have "coprime q a" by (simp add: coprime_iff_gcd_eq_1)
      then have "(q dvd a*b)=(q dvd b)" by (rule coprime_dvd_mult_right_iff)
      with div show ?thesis by blast
    next
      assume eqg: "gcd q a=q"
      have "q dvd a" using gcd_dvd2[of q a] by (simp only: eqg)
      then show ?thesis by blast
    qed
    then have "q=a \<or> q=b" using gt pa pb unfolding term_prime_def by auto
    with eq gt show ?thesis by (auto simp: mult.commute)
  qed
  show ?thesis
    by (simp only: rank_prime_factor_test[OF pos]; metis pa pb classify mult.commute)
qed

lemma prime_index_divisor_rank:
  assumes pr: "term_prime n" and big: "1<d" and hit: "d dvd fib n"
  shows "first_zero_index d n"
  using prime_power_rank_iff[OF pr, of d 0] big hit by simp

lemma prime_index_primitive_exists:
  assumes pr: "term_prime n" and hn: "3\<le>n"
  shows "\<exists>p. term_prime p \<and> first_zero_index p n"
proof -
  have "1<fib n" using fib_factor_witness[OF hn, of 2] by simp
  then obtain p where pp: "term_prime p" and hit: "p dvd fib n" using term_has_prime by blast
  then have "first_zero_index p n" using prime_index_divisor_rank[OF pr] unfolding term_prime_def by blast
  with pp show ?thesis by blast
qed

lemma twice_prime_lucas_rank:
  assumes pr: "term_prime n" and big: "2<d" and hit: "d dvd lucas n"
  shows "first_zero_index d (2*n)"
proof -
  have two: "term_prime 2" by (rule term_prime_check; code_simp)
  have f2: "fib 2=1" by code_simp
  have miss: "\<not>d dvd fib n"
  proof
    assume "d dvd fib n"
    then have "d dvd gcd (fib n) (lucas n)" using hit by simp
    then have "d dvd 2" using fib_lucas_gcd[of n] gcd_dvd2 dvd_trans by metis
    with big show False using dvd_imp_le by force
  qed
  have full: "d dvd fib (2*n)" by (simp only: fib_double_lucas; use hit in simp)
  have small: "\<not>d dvd fib 2" using big by (simp only: f2; simp)
  from semiprime_rank_iff[OF two pr, of d] full small miss show ?thesis by blast
qed

lemma twice_prime_primitive_exists:
  assumes pr: "term_prime n" and hn: "3<n"
  shows "\<exists>p. term_prime p \<and> p dvd lucas n \<and> first_zero_index p (2*n)"
proof -
  have "1<lucas n" using lucas_size[of n] hn by arith
  then obtain p where pp: "term_prime p" and hit: "p dvd lucas n" using term_has_prime by blast
  have "\<not>3 dvd n" using pr hn unfolding term_prime_def by auto
  then have "p\<noteq>2" using hit lucas_even_iff[of n] by blast
  with pp have "2<p" unfolding term_prime_def by arith
  from twice_prime_lucas_rank[OF pr this hit] hit pp show ?thesis by blast
qed

lemma fib_quotient_expansion:
  "\<exists>u v. fib (Suc s*Suc k)=fib (Suc s)*(Suc k*fib s^k+fib (Suc s)*u) \<and>
     fib (Suc (Suc s*Suc k))=fib s^Suc k+fib (Suc s)*v"
proof (induction k)
  case 0 show ?case by (rule exI[of _ 0], rule exI[of _ 1], simp)
next
  case (Suc k)
  let ?t="Suc s*Suc k" and ?a="fib s" and ?f="fib (Suc s)"
  from Suc.IH obtain u v where h: "fib ?t=?f*(Suc k*?a^k+?f*u)" and g: "fib (Suc ?t)=?a^Suc k+?f*v" by blast
  have eq: "Suc s*Suc(Suc k)=Suc(?t+s)" by simp
  have shift: "Suc(Suc(?t+s))=Suc(?t+Suc s)" by simp
  have one: "fib (Suc (Suc s))=?a+?f" by simp
  show ?case
    apply (rule exI[of _ "?a*u+v"], rule exI[of _ "fib ?t+?a*v+fib (Suc ?t)"], intro conjI)
    subgoal by (simp only: eq F.addition[of ?t s] h g power_Suc; simp add: algebra_simps)
    subgoal by (simp only: eq shift F.addition[of ?t "Suc s"] one g power_Suc; simp add: algebra_simps)
    done
qed

lemma fib_quotient_divisor_test:
  assumes hm: "0<m" and base: "d dvd fib m"
  shows "d dvd fib (m*k) div fib m \<longleftrightarrow> d dvd k"
proof (cases k)
  case 0 then show ?thesis by simp
next
  case (Suc j)
  obtain s where eq: "m=Suc s" using hm by (cases m) auto
  let ?f="fib m" and ?a="fib s"
  obtain u where raw: "fib (m*Suc j)=?f*(Suc j*?a^j+?f*u)"
    using fib_quotient_expansion[of s j] unfolding eq by blast
  have fp: "0<?f" by (rule dyadic_fib_positive[OF hm])
  have div: "fib (m*k) div ?f=Suc j*?a^j+?f*u" by (simp only: Suc raw; use fp in simp)
  have cop: "coprime ?f ?a" using fib_coprime[of s] eq by (metis coprime_iff_gcd_eq_1 gcd.commute)
  have "gcd d ?a dvd gcd ?f ?a" using base gcd_dvd1[of d ?a] gcd_dvd2[of d ?a] by (meson dvd_trans gcd_greatest)
  with cop have cd: "coprime d ?a" by (simp add: coprime_iff_gcd_eq_1)
  have cp: "coprime d (?a^j)" using cd by simp
  have err: "d dvd ?f*u" using base by simp
  have "(d dvd fib (m*k) div ?f)=(d dvd Suc j)" by (simp only: div dvd_add_left_iff[OF err] coprime_dvd_mult_left_iff[OF cp])
  with Suc show ?thesis by blast
qed

lemma fib_quotient_gcd:
  assumes hm: "0<m"
  shows "gcd (fib m) (fib (m*k) div fib m)=gcd (fib m) k"
  by (rule dvd_antisym; rule gcd_greatest; (rule gcd_dvd1 | metis fib_quotient_divisor_test[OF hm] gcd_dvd1 gcd_dvd2)+)

lemma fib_block_growth:
  assumes hm: "3\<le>m"
  shows "(2*k+1)*fib m\<le>fib (m*Suc k)"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  let ?t="m*Suc k"
  have step: "fib i\<le>fib (Suc i)" for i by (cases i) simp_all
  have mono: "fib i\<le>fib j" if "i\<le>j" for i j by (rule lift_Suc_mono_le[where f=fib, OF step that])
  have h: "m\<le>?t" by simp
  have low: "fib m\<le>fib (Suc ?t)" by (rule mono; use h in arith)
  have hi: "fib (Suc(Suc(Suc ?t)))\<le>fib (m*Suc(Suc k))" by (rule mono; use hm in simp)
  have block: "fib (Suc(Suc(Suc ?t)))=fib ?t+2*fib (Suc ?t)" by simp
  from hi low Suc.IH show ?case by (simp only: block; simp only: mult_Suc_right add_mult_distrib; arith)
qed

lemma prime_multiplier_new_divisor:
  assumes hm: "3\<le>m" and pr: "term_prime q" and hq: "2<q"
  shows "\<exists>p. term_prime p \<and> p dvd fib (m*q) div fib m \<and> \<not>p dvd fib m"
proof (rule ccontr)
  let ?x="fib (m*q) div fib m"
  assume none: "\<not>(\<exists>p. term_prime p \<and> p dvd ?x \<and> \<not>p dvd fib m)"
  have mpos: "0<m" using hm by arith
  have fp: "0<fib m" by (rule dyadic_fib_positive[OF mpos])
  have div: "fib m dvd fib (m*q)" by (rule fib_dvd_of_index; simp)
  have fac: "fib m*?x=fib (m*q)" using div by simp
  have pred: "Suc(q-1)=q" using hq by arith
  have le: "(2*(q-1)+1)*fib m\<le>?x*fib m"
    using fib_block_growth[OF hm, of "q-1"] fac by (simp only: pred mult.commute[of ?x "fib m"] fac)
  have raw: "2*(q-1)+1\<le>?x" by (rule mp[OF mult_le_cancel2[THEN iffD1, OF le] fp])
  have big: "q<?x" using raw hq by arith
  have old: "p=q" if pp: "term_prime p" and d: "p dvd ?x" for p
  proof -
    have base: "p dvd fib m" using none pp d by blast
    have "p dvd q" using fib_quotient_divisor_test[OF mpos base] d by blast
    with pp pr show ?thesis unfolding term_prime_def by auto
  qed
  have "1<?x" using big hq by arith
  then obtain p where pp: "term_prime p" and px: "p dvd ?x" using term_has_prime by blast
  have qx: "q dvd ?x" using old[OF pp px] px by simp
  obtain y where eq: "?x=q*y" using qx by (elim dvdE)
  have high: "1<y" using eq big by (cases "y=0"; cases "y=1"; simp_all; arith)
  obtain z where zp: "term_prime z" and zy: "z dvd y" using term_has_prime[OF high] by blast
  have zx: "z dvd ?x" using eq zy by simp
  have qy: "q dvd y" using old[OF zp zx] zy by simp
  have sq: "q^2 dvd ?x" using eq qy by (simp only: eq power2_eq_square; simp)
  have base: "q dvd fib m" using none pr qx by blast
  have impossible: "q^2 dvd q" using fib_quotient_square_test[OF pr hq mpos base dvd_refl, of q] sq by blast
  have "q^2\<le>q" using impossible hq by (intro dvd_imp_le; simp)
  moreover have "q^1<q^2" by (rule power_strict_increasing; use hq in simp)
  ultimately show False by simp
qed

lemma prime_power_primitive_exists:
  assumes pr: "term_prime q" and big: "3\<le>q^Suc k"
  shows "\<exists>p. term_prime p \<and> first_zero_index p (q^Suc k)"
proof (cases k)
  case 0 with big prime_index_primitive_exists[OF pr] show ?thesis by simp
next
  case (Suc j)
  show ?thesis
  proof (cases "q=2")
    case True with Suc dyadic_prime_rank_exists[of "Suc j"] show ?thesis by auto
  next
    case False
    have hq: "2<q" using pr False unfolding term_prime_def by arith
    let ?m="q^Suc j"
    have "q\<le>?m" by (rule self_le_power; use hq in simp)
    with hq have hm: "3\<le>?m" by arith
    obtain p where pp: "term_prime p" and d: "p dvd fib (?m*q) div fib ?m" and miss: "\<not>p dvd fib ?m"
      using prime_multiplier_new_divisor[OF hm pr hq] by blast
    have factor: "fib ?m dvd fib (?m*q)" by (rule fib_dvd_of_index; simp)
    have "p dvd fib (?m*q)" using d factor by (metis dvd_mult2 dvd_mult_div_cancel mult.commute)
    then have hit: "p dvd fib (q^Suc(Suc j))" by (simp only: power_Suc2)
    have "first_zero_index p (q^Suc(Suc j))" using prime_power_rank_iff[OF pr] hit miss by blast
    with pp Suc show ?thesis by blast
  qed
qed

fun strip_common :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "strip_common 0 x a=x"
| "strip_common (Suc i) x a=(let g=gcd x a in if g=1 then x else strip_common i (x div g) g)"

fun fib_sieve :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "fib_sieve [] x=x"
| "fib_sieve (k#ks) x=fib_sieve ks (strip_common x x (fib k))"

definition prime_cuts where
  "prime_cuts n ks \<longleftrightarrow> (\<forall>k. k \<in> set ks \<longleftrightarrow> (\<exists>q. term_prime q \<and> n=k*q))"

lemma strip_common_step:
  fixes x a d :: nat
  shows "(d dvd x div gcd x a \<and> coprime d (gcd x a)) \<longleftrightarrow> d dvd x \<and> coprime d a"
proof -
  let ?g="gcd x a"
  have fac: "x div ?g * ?g = x" by simp
  have same: "coprime d ?g = coprime d a" if "d dvd x"
    using gcd_proj1_if_dvd_nat[OF that] by (simp only: coprime_iff_gcd_eq_1 gcd.assoc[symmetric])
  have cancel: "(d dvd (x div ?g)) = (d dvd x)" if "coprime d ?g"
    using coprime_dvd_mult_left_iff[OF that, of "x div ?g"] fac by metis
  show ?thesis using same cancel by blast
qed

lemma strip_common_spec:
  assumes "0<x" "x\<le>fuel"
  shows "d dvd strip_common fuel x a \<longleftrightarrow> d dvd x \<and> coprime d a"
  using assms
proof (induction fuel arbitrary: x a)
  case 0 then show ?case by simp
next
  case (Suc i)
  let ?g="gcd x a"
  show ?case
  proof (cases "?g=1")
    case True
    have "coprime d a" if "d dvd x" using True that
      by (metis coprime_iff_gcd_eq_1 gcd.assoc gcd_proj1_if_dvd_nat gcd_1_nat)
    with True show ?thesis by (simp add: Let_def; blast)
  next
    case False
    have pos: "0<?g" using Suc.prems by simp
    have big: "1<?g" using pos False by arith
    have fac: "x div ?g * ?g=x" by simp
    have yp: "0<x div ?g" using fac Suc.prems by (cases "x div ?g"; auto)
    have less: "x div ?g < x" by (rule div_less_dividend; use Suc.prems big in simp)
    have bd: "x div ?g \<le> i" using less Suc.prems by arith
    show ?thesis using Suc.IH[OF yp bd, of ?g] strip_common_step[of d x a] False by (simp add: Let_def)
  qed
qed

lemma fib_sieve_divisors:
  assumes "0<x"
  shows "d dvd fib_sieve ks x \<longleftrightarrow> d dvd x \<and> (\<forall>k \<in> set ks. coprime d (fib k))"
  using assms
proof (induction ks arbitrary: x)
  case Nil then show ?case by simp
next
  case (Cons k ks)
  let ?y="strip_common x x (fib k)"
  have spec: "h dvd ?y \<longleftrightarrow> h dvd x \<and> coprime h (fib k)" for h
    by (rule strip_common_spec; use Cons.prems in simp)
  have yp: "0<?y" using spec[of 0] Cons.prems by (cases "?y"; simp_all)
  show ?case using Cons.IH[OF yp] spec[of d] by auto
qed

lemma primitive_part_spec:
  assumes hn: "0<n" and cuts: "prime_cuts n ks"
  shows "d dvd fib_sieve ks (fib n) \<longleftrightarrow> d dvd fib n \<and> (\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime d (fib j))"
  unfolding fib_sieve_divisors[OF dyadic_fib_positive[OF hn]]
proof
  assume h: "d dvd fib n \<and> (\<forall>k\<in>set ks. coprime d (fib k))"
  have clean: "coprime d (fib j)" if hj: "0<j" "j<n" for j
  proof (rule ccontr)
    let ?g="gcd d (fib j)"
    assume bad: "\<not>coprime d (fib j)"
    have "0<?g" using dyadic_fib_positive[OF hj(1)] by simp
    then have "1<?g" using bad unfolding coprime_iff_gcd_eq_1 by arith
    then obtain p where pp: "term_prime p" and pg: "p dvd ?g" using term_has_prime by blast
    have pd: "p dvd d" and pj: "p dvd fib j" using pg by (meson dvd_trans gcd_dvd1 gcd_dvd2)+
    have miss: "\<not>p dvd fib k" if "term_prime q" "n=k*q" for k q
    proof
      assume hit: "p dvd fib k"
      have "k\<in>set ks" using that cuts unfolding prime_cuts_def by blast
      then have "gcd d (fib k)=1" using h by (simp add: coprime_iff_gcd_eq_1)
      then have "p dvd 1" using gcd_greatest[OF pd hit] by simp
      with pp show False by (simp add: term_prime_def)
    qed
    have "first_zero_index p n" using rank_prime_factor_test[OF hn, of p] miss pd h dvd_trans by blast
    then have "n\<le>j" using hj(1) pj unfolding first_zero_index_def by blast
    with hj show False by arith
  qed
  with h show "d dvd fib n \<and> (\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime d (fib j))" by blast
next
  assume h: "d dvd fib n \<and> (\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime d (fib j))"
  have "coprime d (fib k)" if mem: "k\<in>set ks" for k
  proof -
    have criterion: "k\<in>set ks \<longleftrightarrow> (\<exists>q. term_prime q \<and> n=k*q)"
      by (rule spec[OF cuts[unfolded prime_cuts_def]])
    obtain q where pq: "term_prime q" and eq: "n=k*q" using iffD1[OF criterion mem] by blast
    have kp: "0<k" using eq hn by (cases k; auto)
    have "1<q" using pq unfolding term_prime_def by blast
    then have "k*1<k*q" using kp by (rule mult_strict_left_mono)
    then have "k<n" using eq by simp
    with h kp show ?thesis by blast
  qed
  with h show "d dvd fib n \<and> (\<forall>k\<in>set ks. coprime d (fib k))" by blast
qed

lemma primitive_part_prime_powers:
  assumes hn: "0<n" and cuts: "prime_cuts n ks" and pp: "term_prime p"
  shows "p^Suc e dvd fib_sieve ks (fib n) \<longleftrightarrow> p^Suc e dvd fib n \<and> first_zero_index p n"
proof -
  have base: "p dvd p^Suc e" by simp
  have equivalence: "(\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime (p^Suc e) (fib j)) \<longleftrightarrow> first_zero_index p n" if full: "p^Suc e dvd fib n"
  proof
    assume clean: "\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime (p^Suc e) (fib j)"
    have "n\<le>j" if hj: "0<j" and hit: "p dvd fib j" for j
    proof (rule ccontr)
      assume "\<not>n\<le>j"
      then have "gcd (p^Suc e) (fib j)=1" using hj clean by (auto simp: coprime_iff_gcd_eq_1)
      then have "p dvd 1" using gcd_greatest[OF base hit] by simp
      with pp show False by (simp add: term_prime_def)
    qed
    with base full hn show "first_zero_index p n" unfolding first_zero_index_def by (meson dvd_trans)
  next
    assume first: "first_zero_index p n"
    have "coprime (p^Suc e) (fib j)" if "0<j" "j<n" for j
    proof -
      have anti: "\<not>n\<le>j" using that by arith
      have miss: "\<not>p dvd fib j" using first that anti unfolding first_zero_index_def by blast
      have "gcd p (fib j)=1" using pp gcd_dvd1[of p "fib j"] gcd_dvd2[of p "fib j"] miss
        unfolding term_prime_def by metis
      then have "coprime p (fib j)" by (rule coprime_iff_gcd_eq_1[THEN iffD2])
      then show ?thesis by simp
    qed
    then show "\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime (p^Suc e) (fib j)" by blast
  qed
  show ?thesis using primitive_part_spec[OF hn cuts, of "p^Suc e"] equivalence by blast
qed

lemma primitive_part_unit_iff:
  assumes hn: "0<n" and cuts: "prime_cuts n ks"
  shows "fib_sieve ks (fib n)=1 \<longleftrightarrow> \<not>(\<exists>p. term_prime p \<and> first_zero_index p n)"
proof -
  let ?r="fib_sieve ks (fib n)"
  have test: "p dvd ?r \<longleftrightarrow> first_zero_index p n" if "term_prime p" for p
    using primitive_part_prime_powers[OF hn cuts that, of 0] unfolding first_zero_index_def by auto
  have pos: "0<?r" using primitive_part_spec[OF hn cuts, of 0] dyadic_fib_positive[OF hn] by (cases "?r"; auto)
  have "\<exists>p. term_prime p \<and> first_zero_index p n" if "?r\<noteq>1"
  proof -
    have "1<?r" using pos that by arith
    then show ?thesis using term_has_prime[of ?r] test by blast
  qed
  moreover have "\<not>(\<exists>p. term_prime p \<and> first_zero_index p n)" if "?r=1" using test that by (auto simp: term_prime_def)
  ultimately show ?thesis by blast
qed

definition primitive_part where
  "primitive_part n=fib_sieve (filter (\<lambda>k. k dvd n) [1..<n]) (fib n)"

lemma divisor_index_gcd:
  assumes hit: "d dvd fib n"
  shows "gcd d (fib (gcd n j)) = gcd d (fib j)"
  by (simp only: fib_gcd[symmetric] gcd.assoc[symmetric] gcd_proj1_if_dvd_nat[OF hit])

lemma proper_divisor_sieve_spec:
  assumes hn: "0<n"
  shows "d dvd primitive_part n \<longleftrightarrow> d dvd fib n \<and> (\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime d (fib j))"
proof -
  have sieve: "d dvd primitive_part n \<longleftrightarrow> d dvd fib n \<and> (\<forall>k. 0<k \<longrightarrow> k<n \<longrightarrow> k dvd n \<longrightarrow> coprime d (fib k))"
    unfolding primitive_part_def fib_sieve_divisors[OF dyadic_fib_positive[OF hn]] by auto
  have clean: "coprime d (fib j)" if hit: "d dvd fib n" and
    tests: "\<forall>k. 0<k \<longrightarrow> k<n \<longrightarrow> k dvd n \<longrightarrow> coprime d (fib k)" and hj: "0<j" "j<n" for j
  proof -
    have "gcd n j\<le>j" using hj by (intro dvd_imp_le; simp)
    then have "gcd n j<n" using hj by arith
    moreover have "0<gcd n j" using hn by simp
    ultimately have "coprime d (fib (gcd n j))" using tests gcd_dvd1 by blast
    then show ?thesis using divisor_index_gcd[OF hit, of j] by (simp add: coprime_iff_gcd_eq_1)
  qed
  show ?thesis using sieve clean by blast
qed

lemma proper_divisor_sieve_prime:
  assumes hn: "0<n" and pp: "term_prime p"
  shows "p dvd primitive_part n \<longleftrightarrow> first_zero_index p n"
proof -
  have test: "coprime p v \<longleftrightarrow> \<not>p dvd v" for v
  proof -
    have "gcd p v=1 \<or> gcd p v=p" using pp gcd_dvd1[of p v] unfolding term_prime_def by blast
    moreover have "p\<noteq>1" using pp unfolding term_prime_def by arith
    ultimately show ?thesis using gcd_dvd2[of p v] gcd_proj1_if_dvd_nat[of p v]
      unfolding coprime_iff_gcd_eq_1 by metis
  qed
  show ?thesis unfolding proper_divisor_sieve_spec[OF hn] first_zero_index_def test
    using hn by (meson not_le)
qed

lemma proper_divisor_sieve_detects:
  assumes hn: "0<n"
  shows "primitive_part n\<noteq>1 \<longleftrightarrow> (\<exists>p. term_prime p \<and> first_zero_index p n)"
proof
  have pos: "0<primitive_part n" using proper_divisor_sieve_spec[OF hn, of 0] dyadic_fib_positive[OF hn]
    by (cases "primitive_part n"; auto)
  assume "primitive_part n\<noteq>1"
  with pos have "1<primitive_part n" by arith
  then obtain p where pp: "term_prime p" and hit: "p dvd primitive_part n" using term_has_prime by blast
  with proper_divisor_sieve_prime[OF hn pp] show "\<exists>p. term_prime p \<and> first_zero_index p n" by blast
next
  assume "\<exists>p. term_prime p \<and> first_zero_index p n"
  then obtain p where pp: "term_prime p" and first: "first_zero_index p n" by blast
  have "p dvd primitive_part n" using first proper_divisor_sieve_prime[OF hn pp] by blast
  with pp show "primitive_part n\<noteq>1" by (auto simp: term_prime_def)
qed


lemma range_fib_step: "i+2=k \<Longrightarrow> i+1=j \<Longrightarrow> fib i=a \<Longrightarrow> fib j=b \<Longrightarrow> a+b=c \<Longrightarrow> fib k=c"
  using seq.simps(3)[of 0 1 i] by simp

lemma range_witness:
  assumes hn: "0<n" and bound: "n<17*17" and wbig: "1<w" and hit: "w dvd fib n" and
    tests: "list_all (\<lambda>k. k<n \<and> k dvd n \<longrightarrow> coprime w (fib k) \<and> coprime w (fib (n div k))) [2..<17]"
  shows "primitive_part n\<noteq>1"
proof -
  have clean: "coprime w (fib j)" if hj: "1\<le>j" "j<n" and jd: "j dvd n" for j
  proof (cases "j=1")
    case True then show ?thesis by simp
  next
    case False
    let ?k="n div j"
    have eq: "j*?k=n" using jd by simp
    have kp: "1<?k" using hj eq by (cases "?k=0"; cases "?k=1"; simp_all; arith)
    have small: "j<17 \<or> ?k<17"
    proof (rule ccontr)
      assume "\<not>(j<17 \<or> ?k<17)"
      then have "(17::nat)*17 \<le> j*?k" by (intro mult_mono; simp)
      with eq bound show False by arith
    qed
    have tests': "coprime w (fib k) \<and> coprime w (fib (n div k))"
      if "2\<le>k" "k<17" "k<n" "k dvd n" for k
      using tests that unfolding list_all_iff set_upt by auto
    show ?thesis
    proof (cases "j<17")
      case True with hj False jd tests'[of j] show ?thesis by auto
    next
      case False
      have jl: "1<j" using False by arith
      have "1*?k<j*?k" by (rule mult_strict_right_mono; use kp jl in auto)
      then have kl: "?k<n" using eq by simp
      have kd: "?k dvd n" using eq by (metis dvd_triv_right)
      have nz: "?k\<noteq>0" using kp by arith
      have j: "n div ?k=j" using nonzero_mult_div_cancel_right[OF nz, of j] eq by metis
      show ?thesis using False small kp kl kd j tests'[of ?k] by auto
    qed
  qed
  have "w dvd primitive_part n" unfolding primitive_part_def fib_sieve_divisors[OF dyadic_fib_positive[OF hn]]
    using clean hit by auto
  with wbig show ?thesis by auto
qed

lemma range_coprime_cert:
  fixes a b u v :: nat assumes "a*u=b*v+1" shows "coprime a b"
proof -
  have left: "gcd a b dvd a*u" and right: "gcd a b dvd b*v" by simp_all
  have "gcd a b dvd b*v+1" using left assms by argo
  then have "gcd a b dvd 1" by (simp only: dvd_add_right_iff[OF right])
  then show ?thesis by (simp add: coprime_iff_gcd_eq_1)
qed

lemma range_divides_cert: "a*b=(c::nat) \<Longrightarrow> a dvd c" by auto
ML \<open>
local
  fun nat n = HOLogic.mk_number HOLogic.natT n
  val ctxt = @{context}
  fun instantiate th args = Drule.infer_instantiate ctxt
    (map (fn (v,i) => ((v,0),Thm.cterm_of ctxt (nat i))) args) th
  fun arithmetic prop = Goal.prove ctxt [] [] prop (fn {context,...} => simp_tac context 1)
  (* Store both the integer and the theorem proving its Fibonacci value. *)
  val fib_table = Unsynchronized.ref (Inttab.empty: (int*thm) Inttab.table)
  fun fib_value i =
    (case Inttab.lookup (!fib_table) i of SOME pair => pair | NONE =>
      let
        val result = if i<2 then (i, arithmetic (HOLogic.mk_Trueprop
          (HOLogic.mk_eq (@{term "fib"} $ nat i,nat i)))) else
          let
            val (a,ha) = fib_value (i-2)
            val (b,hb) = fib_value (i-1)
            val step = instantiate @{thm range_fib_step}
              [("i",i-2),("j",i-1),("k",i),("a",a),("b",b),("c",a+b)]
            val [ij,jk,_,_,sum] = Thm.prems_of step
          in (a+b,step OF [arithmetic ij,arithmetic jk,ha,hb,arithmetic sum]) end
        val _ = fib_table := Inttab.update (i,result) (!fib_table)
      in result end)
  (* The proposed divisor and Bezout coefficients are checked by arithmetic equalities. *)
  fun bezout a 0 = (1,0)
    | bezout a b = let val (s,t) = bezout b (a mod b) in (t,s-(a div b)*t) end
  fun igcd a 0 = a | igcd a b = igcd b (a mod b)
  fun strip x a = let val g=igcd x a in if g=1 then x else strip (x div g) g end
  fun certificate i =
    let
      val ns = filter (fn k => i mod k = 0) (1 upto (i-1))
      val pairs = map fib_value (i::ns)
      val w = fold (fn (a,_) => fn x => strip x a) (tl pairs) (fst (hd pairs))
      fun cop (a,_) =
        if a=1 then [] else
        let
          val u = fst (bezout w a) mod a
          val v = (w*u-1) div a
          val rule = instantiate @{thm range_coprime_cert} [("a",w),("b",a),("u",u),("v",v)]
        in [rule OF [arithmetic (hd (Thm.prems_of rule))]] end
      val fnat = fst (hd pairs)
      val div_rule = instantiate @{thm range_divides_cert} [("a",w),("b",fnat div w),("c",fnat)]
      val hit = div_rule OF [arithmetic (hd (Thm.prems_of div_rule))]
      val inst = instantiate @{thm range_witness} [("n",i),("w",w)]
      val facts = hit :: maps cop (tl pairs) @ map snd pairs
      val ss = ctxt delsimps @{thms One_nat_def} addsimps
        (@{thms One_nat_def[symmetric] list_all_Nil_iff list_all_Cons_iff upt_rec} @ facts)
    in Simplifier.full_simplify ss inst end
  fun checked i =
    let val th = certificate i
    in if Thm.nprems_of th=0 then th else error ("Unverified case " ^ Int.toString i) end
in
  val range_checked_cases = map checked (filter_out (member (op =) [1,2,6,12]) (1 upto 256))
end
\<close>

lemma primitive_divisors_through_256:
  assumes pos: "0<n" and bound: "n\<le>256"
  shows "(\<exists>p. term_prime p \<and> first_zero_index p n) \<longleftrightarrow> n\<noteq>1 \<and> n\<noteq>2 \<and> n\<noteq>6 \<and> n\<noteq>12"
proof -
  have exceptions: "primitive_part 1=1" "primitive_part 2=1" "primitive_part 6=1" "primitive_part 12=1"
    by code_simp+
  have grid: "filter (\<lambda>k. primitive_part k=1) [1..<257]=[1,2,6,12]"
    by (tactic \<open>
      simp_tac (@{context} delsimps @{thms One_nat_def} addsimps
        (@{thms One_nat_def[symmetric] exceptions upt_rec} @ range_checked_cases)) 1\<close>)
  have "n\<in>set (filter (\<lambda>k. primitive_part k=1) [1..<257]) \<longleftrightarrow> n\<in>set [1,2,6,12]" by (simp only: grid)
  with pos bound proper_divisor_sieve_detects[OF pos] show ?thesis by auto
qed

lemma proper_divisor_sieve_agrees:
  assumes hn: "0<n" and cuts: "prime_cuts n ks"
  shows "primitive_part n=fib_sieve ks (fib n)"
proof -
  have same: "d dvd primitive_part n \<longleftrightarrow> d dvd fib_sieve ks (fib n)" for d
    by (simp only: proper_divisor_sieve_spec[OF hn] primitive_part_spec[OF hn cuts])
  show ?thesis using same dvd_refl by (intro dvd_antisym; blast)
qed

lemma old_prime_power_lift:
  assumes pr: "term_prime p" and hm: "0<m" and hk: "0<k" and hit: "p dvd fib m" and power: "p^e dvd fib (m*k)"
  shows "p^e dvd fib m*(2*k)"
proof -
  have big: "1<p" using pr unfolding term_prime_def by blast
  have fm: "0<fib m" using dyadic_fib_positive[OF hm] .
  have mk: "0<m*k" using hm hk by simp
  have ek: "e\<le>valuation p (fib (m*k))" using power valuation_test[OF big dyadic_fib_positive[OF mk]] by blast
  have val: "e\<le>valuation p (fib m)+ (valuation p 2+valuation p k)"
  proof (cases "p=2")
    case True
    have one: "1\<le>valuation 2 (fib m)" using valuation_test[OF _ fm, of 2 1] hit True by simp
    have v: "valuation 2 2=1" by code_simp
    have prod: "valuation 2 (m*k)=valuation 2 m+valuation 2 k" using valuation_product[OF pr hm hk] True by simp
    show ?thesis
    proof (cases "6 dvd m*k")
      case True
      have b: "e\<le>valuation 2 m+valuation 2 k+2" using ek fib_two_valuation[OF mk] \<open>p=2\<close> prod True by simp
      show ?thesis
      proof (cases "2 dvd m")
        case True
        have "3 dvd m" using one fib_two_valuation[OF hm] by (auto split: if_splits; presburger)
        then have "6 dvd m" using True by presburger
        with b fib_two_valuation[OF hm] \<open>p=2\<close> v show ?thesis by simp
      next
        case False
        have "valuation 2 m=0" using valuation_unit_factor[of 2 m 0] False by simp
        with b one \<open>p=2\<close> v show ?thesis by simp
      qed
    next
      case False
      with ek one \<open>p=2\<close> v fib_two_valuation[OF mk] show ?thesis by (auto split: if_splits)
    qed
  next
    case False
    then have gt: "2<p" using big by arith
    show ?thesis using ek fib_odd_prime_lte[OF pr gt hm hk hit] by arith
  qed
  have pos: "0<2*k" using hk by simp
  have two: "0<(2::nat)" by simp
  from val valuation_test[OF big mult_pos_pos[OF fm pos], of e]
    valuation_product[OF pr fm pos] valuation_product[OF pr two hk] show ?thesis by simp
qed

lemma cut_power_divisibility:
  fixes x y :: nat
  assumes hx: "0<x" and powers: "\<And>p e. term_prime p \<Longrightarrow> p^e dvd x \<Longrightarrow> p^e dvd y"
  shows "x dvd y"
proof -
  let ?g="gcd x y"
  obtain z where eq: "x=z*?g" using gcd_dvd1[of x y] by (metis dvdE mult.commute)
  have gp: "0<?g" using hx by simp
  have zp: "0<z" using hx eq by (cases z) auto
  show ?thesis
  proof (cases "z=1")
    case True
    then have "x=?g" using eq by simp
    then show ?thesis by (metis gcd_dvd2)
  next
    case False
    obtain p where pp: "term_prime p" and div: "p dvd z" using term_has_prime[of z] False zp by auto
    have hp: "1<p" using pp unfolding term_prime_def by blast
    let ?v="valuation p x"
    have xe: "p^?v dvd x" using valuation_test[OF hp hx] by simp
    have ge: "p^?v dvd ?g" using xe powers[OF pp xe] by simp
    then have bound: "?v\<le>valuation p ?g" using valuation_test[OF hp gp] by blast
    have "1\<le>valuation p z" using valuation_test[OF hp zp, of 1] div by simp
    moreover have "?v=valuation p z+valuation p ?g" using arg_cong[OF eq, of "valuation p"] valuation_product[OF pp zp gp] by arith
    ultimately show ?thesis using bound by arith
  qed
qed

lemma primitive_cut_obstruction:
  assumes hn: "0<n" and cuts: "\<And>k q. term_prime q \<Longrightarrow> n=k*q \<Longrightarrow> fib k dvd d"
    and absent: "\<not>(\<exists>p. term_prime p \<and> first_zero_index p n)"
  shows "fib n dvd d*(2*n)"
proof (rule cut_power_divisibility[OF dyadic_fib_positive[OF hn]])
  fix p e assume prime: "term_prime p" and pow: "p^e dvd fib n"
  show "p^e dvd d*(2*n)"
  proof (cases e)
    case 0 then show ?thesis by simp
  next
    case (Suc i)
    then have "p dvd p^e" by simp
    then have "p dvd fib n" using pow dvd_trans by blast
    then obtain k q where pq: "term_prime q" and eq: "n=k*q" and old: "p dvd fib k"
      using absent prime rank_prime_factor_test[OF hn, of p] by blast
    have kp: "0<k" and qp: "0<q" using eq hn by auto
    have pw: "p^e dvd fib (k*q)" using pow eq by simp
    have bound: "p^e dvd fib k*(2*q)" by (rule old_prime_power_lift[OF prime kp qp old pw])
    have "2*q dvd 2*n" unfolding eq by auto
    then show ?thesis by (rule dvd_trans[OF bound mult_dvd_mono[OF cuts[OF pq eq]]])
  qed
qed

lemma primitive_cut_growth:
  assumes hn: "0<n" and hd: "0<d" and cuts: "\<And>k q. term_prime q \<Longrightarrow> n=k*q \<Longrightarrow> fib k dvd d"
    and growth: "d*(2*n)<fib n"
  shows "\<exists>p. term_prime p \<and> first_zero_index p n"
proof (rule ccontr)
  assume absent: "\<not>(\<exists>p. term_prime p \<and> first_zero_index p n)"
  have bound: "fib n dvd d*(2*n)" by (rule primitive_cut_obstruction; fact)
  have "fib n\<le>d*(2*n)" by (rule dvd_imp_le[OF bound]; simp add: hn hd)
  with growth show False by simp
qed

lemma cut_fib_mono: "a\<le>b \<Longrightarrow> fib a\<le>fib b"
proof -
  assume ab: "a\<le>b"
  have "fib i\<le>fib (Suc i)" for i by (cases i) simp_all
  then show ?thesis by (rule lift_Suc_mono_le[OF _ ab])
qed

lemma cut_fib_product: "fib a*fib b\<le>fib (a+b)"
proof (cases b)
  case 0 then show ?thesis by simp
next
  case (Suc i)
  have step: "fib a*fib (Suc i)\<le>fib (Suc i)*fib (Suc a)"
    using mult_right_mono[OF cut_fib_mono[of a "Suc a"], of "fib (Suc i)"] by (simp add: mult.commute)
  have add: "fib (a+b)=fib i*fib a+fib (Suc i)*fib (Suc a)" using F.addition[of a i] by (simp only: Suc add_Suc_right)
  show ?thesis using step add by (simp only: Suc; arith)
qed

lemma cut_fib_lower: "12*(16+t)+12<fib (16+t)"
proof (induction t)
  case 0 show ?case by code_simp
next
  case (Suc t)
  have "fib 15\<le>fib (15+t)" by (intro cut_fib_mono; simp)
  moreover have "12\<le>fib 15" by code_simp
  moreover have "fib (16+Suc t)=fib (15+t)+fib (16+t)"
    using F.step[of "15+t"] by (simp add: numeral_eq_Suc)
  ultimately show ?case using Suc by arith
qed

lemma two_cut_size_bound:
  assumes large: "96\<le>n" and ha: "0<a" and hb: "0<b" and space: "a+b+n div 6\<le>n"
  shows "fib a*fib b*(2*n)<fib n"
proof -
  have eq: "16+(n div 6-16)=n div 6" using large by presburger
  have grown: "2*n<fib (n div 6)" using cut_fib_lower[of "n div 6-16", unfolded eq] by presburger
  have "fib a*fib b*(2*n)<fib a*fib b*fib (n div 6)"
    using dyadic_fib_positive[OF ha] dyadic_fib_positive[OF hb] grown by simp
  also have "\<dots>\<le>fib (a+b)*fib (n div 6)" by (rule mult_right_mono[OF cut_fib_product]; simp)
  also have "\<dots>\<le>fib (a+b+n div 6)" by (rule cut_fib_product)
  also have "\<dots>\<le>fib n" by (rule cut_fib_mono[OF space])
  finally show ?thesis .
qed

lemma two_prime_support_primitive:
  assumes hn: "12<n" and pp: "term_prime p" and pq: "term_prime q" and lt: "p<q" and dp: "p dvd n" and dq: "q dvd n"
    and support: "\<And>s. term_prime s \<Longrightarrow> s dvd n \<Longrightarrow> s=p \<or> s=q"
  shows "\<exists>s. term_prime s \<and> first_zero_index s n"
proof (cases "n\<le>256")
  case True then show ?thesis using hn primitive_divisors_through_256[of n] by auto
next
  case False
  have np: "0<n" using hn by simp
  have hp: "2\<le>p" and hq: "3\<le>q" using pp lt unfolding term_prime_def by arith+
  have a: "0<n div p" and b: "0<n div q" using dvd_imp_le[OF dp np] dvd_imp_le[OF dq np] hp hq by (simp_all add: div_greater_zero_iff)
  have cuts: "fib k dvd fib (n div p)*fib (n div q)" if pr: "term_prime s" and eq: "n=k*s" for k s
  proof -
    have "s dvd n" unfolding eq by simp
    then have "s=p \<or> s=q" using support[OF pr] by blast
    then show ?thesis using eq hp hq by (elim disjE; simp)
  qed
  have "n div p \<le> n div 2" using div_le_mono2[OF _ hp] by simp
  moreover have "n div q \<le> n div 3" using div_le_mono2[OF _ hq] by simp
  moreover have "n div 2*2\<le>n" "n div 3*3\<le>n" "n div 6*6\<le>n" by simp_all
  ultimately have space: "n div p+n div q+n div 6\<le>n" by arith
  have big: "96\<le>n" using False by simp
  have pos: "0<fib (n div p)*fib (n div q)" by (rule mult_pos_pos[OF dyadic_fib_positive[OF a] dyadic_fib_positive[OF b]])
  note growth = two_cut_size_bound[OF big a b space]
  show ?thesis by (rule primitive_cut_growth[where d="fib (n div p)*fib (n div q)"]; fact)
qed

lemma two_prime_power_product_primitive:
  assumes pp: "term_prime p" and pq: "term_prime q" and lt: "p<q" and hn: "12<p^Suc a*q^Suc b"
  shows "\<exists>s. term_prime s \<and> first_zero_index s (p^Suc a*q^Suc b)"
proof (rule two_prime_support_primitive[OF hn pp pq lt])
  show "p dvd p^Suc a*q^Suc b" by simp
  show "q dvd p^Suc a*q^Suc b" by simp
next
  fix s assume pr: "term_prime s" and div: "s dvd p^Suc a*q^Suc b"
  have cop: "coprime s t" if pt: "term_prime t" and ne: "s\<noteq>t" for t
  proof -
    have h: "gcd s t=1 \<or> gcd s t=s" using pr gcd_dvd1[of s t] unfolding term_prime_def by blast
    have "\<not>s dvd t" using pt pr ne unfolding term_prime_def by auto
    then have "gcd s t\<noteq>s" using gcd_dvd2[of s t] by metis
    with h show ?thesis unfolding coprime_iff_gcd_eq_1 by blast
  qed
  show "s=p \<or> s=q"
  proof (rule ccontr)
    assume "\<not>(s=p \<or> s=q)"
    then have "coprime s (p^Suc a*q^Suc b)" using cop[OF pp] cop[OF pq] by simp
    then have "s=1" using div by (simp add: coprime_iff_gcd_eq_1)
    with pr show False unfolding term_prime_def by simp
  qed
qed

lemma primitive_quotient_certificate:
  assumes hn: "0<n" and hd: "0<d" and cuts: "\<And>k s. term_prime s \<Longrightarrow> n=k*s \<Longrightarrow> fib k dvd d"
    and factor: "fib n=d*q" and test: "\<not>q dvd 2*n"
  shows "\<exists>p. term_prime p \<and> first_zero_index p n"
proof (rule ccontr)
  assume absent: "\<not>(\<exists>p. term_prime p \<and> first_zero_index p n)"
  have full: "fib n dvd d*(2*n)" by (rule primitive_cut_obstruction; fact)
  have "d*q dvd d*(2*n)" using full by (simp only: factor)
  then have "q dvd 2*n" using hd by simp
  with test show False by contradiction
qed

primrec prefix_lcm :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "prefix_lcm u 0 = 1"
| "prefix_lcm u (Suc t) = lcm (prefix_lcm u t) (u (Suc t))"

definition lcm_factor :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "lcm_factor u k = u k div gcd (u k) (prefix_lcm u (k-1))"

primrec divisor_factor_product :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "divisor_factor_product u n 0 = 1"
| "divisor_factor_product u n (Suc t) = divisor_factor_product u n t *
     (if Suc t dvd n then lcm_factor u (Suc t) else 1)"

lemma prefix_lcm_pos:
  assumes pos: "\<And>i. 0<i \<Longrightarrow> 0<u i" shows "0<prefix_lcm u t"
  by (induction t) (simp_all add: lcm_pos_nat pos)

lemma prefix_lcm_multiple:
  assumes hi: "0<i" and le: "i\<le>t"
  shows "u i dvd prefix_lcm u t"
  using le hi by (induction t) (auto simp: le_Suc_eq intro: dvd_lcmI1)

lemma prefix_val_gcd:
  assumes pr: "term_prime p" and ha: "0<a" and hb: "0<b"
  shows "valuation p (gcd a b)=min (valuation p a) (valuation p b)"
proof -
  have big: "1<p" using pr unfolding term_prime_def by blast
  have pos: "0<gcd a b" using ha by simp
  have spec: "(e\<le>valuation p (gcd a b))=(e\<le>valuation p a \<and> e\<le>valuation p b)" for e
    using valuation_test[OF big pos, of e] valuation_test[OF big ha, of e] valuation_test[OF big hb, of e]
    by (simp only: gcd_greatest_iff; blast)
  from spec[of "valuation p (gcd a b)"] spec[of "min (valuation p a) (valuation p b)"] show ?thesis by (auto simp: min_def)
qed

lemma prefix_val_lcm:
  assumes pr: "term_prime p" and ha: "0<a" and hb: "0<b"
  shows "valuation p (lcm a b)=max (valuation p a) (valuation p b)"
proof -
  have gp: "0<gcd a b" and lp: "0<lcm a b" using ha hb by (simp_all add: lcm_pos_nat)
  have eq: "valuation p (a*b)=valuation p (gcd a b*lcm a b)" using prod_gcd_lcm_nat[of a b] by argo
  from eq valuation_product[OF pr ha hb] valuation_product[OF pr gp lp] prefix_val_gcd[OF pr ha hb]
    show ?thesis by (simp add: min_def max_def; arith)
qed

lemma prefix_gcd_lcm:
  fixes a b c :: nat
  assumes ha: "0<a" and hb: "0<b" and hc: "0<c"
  shows "gcd a (lcm b c)=lcm (gcd a b) (gcd a c)"
proof -
  let ?x="gcd a (lcm b c)" and ?y="lcm (gcd a b) (gcd a c)"
  have xp: "0<?x" and yp: "0<?y" using ha hb hc by (simp_all add: lcm_pos_nat)
  have eq: "valuation p ?x=valuation p ?y" if pr: "term_prime p" for p
    using ha hb hc by (simp add: prefix_val_gcd[OF pr] prefix_val_lcm[OF pr] lcm_pos_nat min_max_distrib1)
  have powers: "(p^e dvd ?x)=(p^e dvd ?y)" if pr: "term_prime p" for p e
  proof -
    have big: "1<p" using pr unfolding term_prime_def by blast
    show ?thesis using valuation_test[OF big xp, of e] valuation_test[OF big yp, of e] eq[OF pr] by argo
  qed
  have xy: "?x dvd ?y" by (rule cut_power_divisibility[OF xp]; use powers in blast)
  have yx: "?y dvd ?x" by (rule cut_power_divisibility[OF yp]; use powers in blast)
  show ?thesis using xy yx by (rule dvd_antisym)
qed

lemma prefix_lcm_expand:
  fixes a b :: nat shows "lcm a b=a*(b div gcd b a)"
  by (simp add: lcm_gcd div_mult_swap gcd.commute)

lemma lcm_factor_step: "prefix_lcm u (Suc t)=prefix_lcm u t*lcm_factor u (Suc t)"
  by (simp add: lcm_factor_def prefix_lcm_expand)

lemma strong_divisibility_factor_step:
  assumes pos: "\<And>i. 0<i \<Longrightarrow> 0<u i" and strong: "\<And>i j. 0<i \<Longrightarrow> 0<j \<Longrightarrow> gcd (u i) (u j)=u (gcd i j)" and hn: "0<n"
  shows "gcd (u n) (prefix_lcm u (Suc t)) = gcd (u n) (prefix_lcm u t)*
    (if Suc t dvd n then lcm_factor u (Suc t) else 1)"
proof -
  let ?l="prefix_lcm u t" and ?k="Suc t"
  have up: "0<u ?k" using pos[of ?k] by simp
  have dist: "gcd (u n) (prefix_lcm u ?k)=lcm (gcd (u n) ?l) (gcd (u n) (u ?k))"
    using prefix_gcd_lcm[OF pos[OF hn] prefix_lcm_pos[where u=u and t=t, OF pos] up] by simp
  have shared: "gcd (u n) (u ?k)=u (gcd n ?k)" using strong[OF hn, of ?k] by simp
  show ?thesis
  proof (cases "Suc t dvd n")
    case True
    then have eq: "gcd (u n) (u ?k)=u ?k" using shared by simp
    have inner: "gcd (u ?k) (gcd (u n) ?l)=gcd (gcd (u n) (u ?k)) ?l" by (simp only: gcd.assoc gcd.left_commute gcd.commute)
    show ?thesis using dist eq inner True by (simp add: prefix_lcm_expand lcm_factor_def)
  next
    case False
    have gp: "0<gcd n ?k" using hn by simp
    have le: "gcd n ?k\<le>?k" by (rule dvd_imp_le; simp)
    have "gcd n ?k \<noteq> ?k" using False gcd_dvd1[of n ?k] by metis
    with le have "gcd n ?k\<le>t" by arith
    then have "u (gcd n ?k) dvd ?l" by (rule prefix_lcm_multiple[OF gp])
    then have "gcd (u n) (u ?k) dvd ?l" by (simp only: shared)
    then have "gcd (u n) (u ?k) dvd gcd (u n) ?l" by simp
    then show ?thesis by (simp only: dist False if_False mult_1_right; simp)
  qed
qed

lemma strong_divisibility_prefix_product:
  assumes pos: "\<And>i. 0<i \<Longrightarrow> 0<u i" and strong: "\<And>i j. 0<i \<Longrightarrow> 0<j \<Longrightarrow> gcd (u i) (u j)=u (gcd i j)" and hn: "0<n"
  shows "gcd (u n) (prefix_lcm u t)=divisor_factor_product u n t"
  by (induction t) (simp_all only: prefix_lcm.simps(1) divisor_factor_product.simps gcd_1_nat strong_divisibility_factor_step[OF pos strong hn])

lemma strong_divisibility_factorization:
  assumes pos: "\<And>i. 0<i \<Longrightarrow> 0<u i" and strong: "\<And>i j. 0<i \<Longrightarrow> 0<j \<Longrightarrow> gcd (u i) (u j)=u (gcd i j)" and hn: "0<n"
  shows "u n=divisor_factor_product u n n"
  using strong_divisibility_prefix_product[OF pos strong hn, of n] prefix_lcm_multiple[OF hn order_refl, of u] by simp

lemma fib_lcm_factorization:
  assumes hn: "0<n" shows "fib n=divisor_factor_product fib n n"
  apply (rule strong_divisibility_factorization[where u=fib, OF _ _ hn])
   apply (erule dyadic_fib_positive)
  apply (simp only: fib_gcd)
  done

lemma fib_cofactor_lcm_spec:
  assumes hn: "0<n"
  shows "gcd (fib n) (prefix_lcm fib (n-1)) dvd d \<longleftrightarrow> (\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> fib k dvd d)"
proof
  assume bound: "gcd (fib n) (prefix_lcm fib (n-1)) dvd d"
  have cut: "fib k dvd d" if pr: "term_prime q" and eq: "n=k*q" for k q
  proof -
    have hk: "0<k" using hn eq by (cases k) auto
    have gt: "1<q" using pr unfolding term_prime_def by blast
    have "k*1<k*q" using hk gt by simp
    then have lt: "k<n" by (simp only: eq mult.right_neutral)
    have a: "fib k dvd fib n" by (rule fib_dvd_of_index; simp add: eq)
    have b: "fib k dvd prefix_lcm fib (n-1)" by (rule prefix_lcm_multiple[OF hk]; use lt in arith)
    show ?thesis using a b bound by (meson gcd_greatest dvd_trans)
  qed
  show "\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> fib k dvd d" using cut by blast
next
  assume cuts: "\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> fib k dvd d"
  have upto: "t<n \<Longrightarrow> gcd (fib n) (prefix_lcm fib t) dvd d" for t
  proof (induction t)
    case 0 show ?case by simp
  next
    case (Suc t)
    let ?g="gcd (fib n) (fib (Suc t))"
    have div: "?g dvd d"
    proof (rule ccontr)
      assume miss: "\<not>?g dvd d"
      have first: "first_zero_index ?g n"
        using rank_prime_factor_test[OF hn, of ?g] gcd_dvd1[of "fib n" "fib (Suc t)"] cuts miss dvd_trans by blast
      have "n\<le>Suc t" using first gcd_dvd2[of "fib n" "fib (Suc t)"] unfolding first_zero_index_def by blast
      with Suc.prems show False by simp
    qed
    have prev: "gcd (fib n) (prefix_lcm fib t) dvd d" using Suc.IH Suc.prems by simp
    have pos: "0<fib (Suc t)" by (rule dyadic_fib_positive; simp)
    have pp: "0<prefix_lcm fib t" by (rule prefix_lcm_pos; erule dyadic_fib_positive)
    show ?case unfolding prefix_lcm.simps(2) prefix_gcd_lcm[OF dyadic_fib_positive[OF hn] pp pos] by (rule lcm_least[OF prev div])
  qed
  show "gcd (fib n) (prefix_lcm fib (n-1)) dvd d" by (rule upto; use hn in arith)
qed

lemma fib_lcm_factor_certificate:
  assumes hn: "0<n" and test: "\<not>lcm_factor fib n dvd 2*n"
  shows "\<exists>p. term_prime p \<and> first_zero_index p n"
proof -
  let ?d="gcd (fib n) (prefix_lcm fib (n-1))"
  have hd: "0<?d" using dyadic_fib_positive[OF hn] by simp
  have cuts: "term_prime q \<Longrightarrow> n=k*q \<Longrightarrow> fib k dvd ?d" for k q
    using fib_cofactor_lcm_spec[OF hn, of ?d] dvd_refl[of ?d] by blast
  have factor: "fib n=?d*lcm_factor fib n" by (simp add: lcm_factor_def)
  show ?thesis by (rule primitive_quotient_certificate[OF hn hd cuts factor test])
qed

definition first_lucas_index where
  "first_lucas_index p n \<longleftrightarrow> 0<n \<and> p dvd lucas n \<and> (\<forall>k. k<n \<longrightarrow> \<not>p dvd lucas k)"

definition first_positive_lucas_index where
  "first_positive_lucas_index p n \<longleftrightarrow> 0<n \<and> p dvd lucas n \<and> (\<forall>k. 0<k \<longrightarrow> k<n \<longrightarrow> \<not>p dvd lucas k)"

lemma lucas_cancel_prime:
  assumes pp: "term_prime p" and no: "\<not>p dvd a" and hit: "p dvd a*b"
  shows "p dvd b"
proof -
  have "gcd p a=1 \<or> gcd p a=p" using pp unfolding term_prime_def by blast
  with gcd_dvd2[of p a] no have cp: "coprime p a" by (auto simp only: coprime_iff_gcd_eq_1)
  show ?thesis using hit by (simp only: coprime_dvd_mult_right_iff[OF cp])
qed

lemma lucas_hit_from_rank:
  assumes pp: "term_prime p" and odd: "\<not>p dvd 2" and first: "first_zero_index p r"
  shows "p dvd lucas m \<longleftrightarrow> r dvd 2*m \<and> \<not>r dvd m"
proof -
  have excl: "\<not>(p dvd fib m \<and> p dvd lucas m)"
    using fib_lucas_gcd[of m] odd by (metis gcd_greatest_iff)
  show ?thesis unfolding fib_rank_test[OF first, symmetric] fib_double_lucas
    using excl lucas_cancel_prime[OF pp, of "fib m" "lucas m"] by auto
qed

lemma lucas_primitive_rank:
  assumes pp: "term_prime p" and hn: "0<n"
  shows "first_lucas_index p n \<longleftrightarrow> first_zero_index p (2*n)"
proof
  assume first: "first_lucas_index p n"
  then have hit: "p dvd lucas n" and early: "\<And>k. k<n \<Longrightarrow> \<not>p dvd lucas k"
    unfolding first_lucas_index_def by blast+
  have odd: "\<not>p dvd 2" using early[OF hn] by simp
  let ?P="\<lambda>r. 0<r \<and> p dvd fib r"
  let ?r="Least ?P"
  have ex: "?P (2*n)" using hn hit by (intro conjI; (simp only: fib_double_lucas)?; auto)
  have pick: "?P ?r" by (rule LeastI[where P="?P" and k="2*n", OF ex])
  have least: "first_zero_index p ?r" unfolding first_zero_index_def using pick Least_le[where P="?P"] by blast
  have div: "?r dvd 2*n" and miss: "\<not>?r dvd n" using lucas_hit_from_rank[OF pp odd least, of n] hit by blast+
  have "even ?r"
  proof (rule ccontr)
    assume "\<not>even ?r"
    then have cp: "coprime ?r 2" by simp
    have "?r dvd n" using div by (simp only: coprime_dvd_mult_right_iff[OF cp])
    with miss show False by contradiction
  qed
  then obtain t where rt: "?r=2*t" by (elim dvdE)
  have pos: "0<t" using pick rt by linarith
  have tn: "t dvd n" using div rt by simp
  have top: "t\<le>n" by (rule dvd_imp_le[OF tn hn])
  have no: "\<not>?r dvd t" using dvd_imp_le[of ?r t] pos rt by linarith
  have "p dvd lucas t" using lucas_hit_from_rank[OF pp odd least, of t] rt no by simp
  with early[of t] top have "t=n" by force
  with rt least show "first_zero_index p (2*n)" by simp
next
  assume first: "first_zero_index p (2*n)"
  have full: "p dvd fib (2*n)" and least: "\<And>k. 0<k \<Longrightarrow> p dvd fib k \<Longrightarrow> 2*n\<le>k" using first unfolding first_zero_index_def by blast+
  have no: "\<not>p dvd fib n" using least[OF hn] hn by linarith
  have hit: "p dvd lucas n" by (rule lucas_cancel_prime[OF pp no]) (use full in \<open>simp only: fib_double_lucas\<close>)
  have early: "\<not>p dvd lucas k" if lt: "k<n" for k
  proof
    assume hk: "p dvd lucas k"
    show False
    proof (cases "k=0")
      case True
      have "p dvd fib 3" using hk True by (simp add: numeral_eq_Suc)
      then have "2*n dvd 3" using fib_rank_test[OF first] by blast
      then have "(2::nat) dvd 3" by (meson dvd_mult2 dvd_refl dvd_trans mult.commute)
      then show False by simp
    next
      case False
      have "p dvd fib (2*k)" unfolding fib_double_lucas using hk by simp
      with least[of "2*k"] False lt show False by linarith
    qed
  qed
  show "first_lucas_index p n" unfolding first_lucas_index_def using hn hit early by blast
qed

lemma lucas_positive_primitive_rank:
  assumes pp: "term_prime p" and hn: "0<n"
  shows "first_positive_lucas_index p n \<longleftrightarrow> first_zero_index p (2*n) \<or> (p=2 \<and> n=3)"
proof (cases "p=2")
  case True
  have miss: "\<not>first_lucas_index p n" using hn True unfolding first_lucas_index_def by (metis seq.simps(1) dvd_refl)
  have first: "first_positive_lucas_index 2 n \<longleftrightarrow> n=3"
  proof
    assume h: "first_positive_lucas_index 2 n"
    have hit: "3 dvd n" and early: "\<And>k. 0<k \<Longrightarrow> k<n \<Longrightarrow> \<not>3 dvd k"
      using h unfolding first_positive_lucas_index_def lucas_even_iff by blast+
    have lower: "3\<le>n" by (rule dvd_imp_le[OF hit hn])
    have "\<not>3<n" using early[of 3] by auto
    with lower show "n=3" by linarith
  next
    assume "n=3"
    then show "first_positive_lucas_index 2 n" unfolding first_positive_lucas_index_def lucas_even_iff
      by (auto dest: dvd_imp_le)
  qed
  show ?thesis using True first miss lucas_primitive_rank[OF pp hn] by blast
next
  case False
  have odd: "\<not>p dvd 2" using dvd_imp_le[of p 2] False pp unfolding term_prime_def by auto
  have "first_positive_lucas_index p n \<longleftrightarrow> first_lucas_index p n"
    using odd unfolding first_positive_lucas_index_def first_lucas_index_def by (metis seq.simps(1) zero_less_iff_neq_zero)
  then show ?thesis using False lucas_primitive_rank[OF pp hn] by blast
qed

lemma lucas_primitive_part_divides:
  assumes hn: "0<n" shows "primitive_part (2*n) dvd lucas n"
proof -
  let ?d="primitive_part (2*n)"
  have pos: "0<2*n" using hn by simp
  have lt: "n<2*n" using hn by simp
  have spec: "?d dvd fib (2*n) \<and> (\<forall>j. 0<j \<longrightarrow> j<2*n \<longrightarrow> coprime ?d (fib j))"
    using proper_divisor_sieve_spec[OF pos, of ?d] by simp
  then have cp: "coprime ?d (fib n)" using hn lt by blast
  show ?thesis using spec unfolding fib_double_lucas coprime_dvd_mult_right_iff[OF cp] by blast
qed

lemma lucas_primitive_prime_powers:
  assumes hn: "0<n" and cuts: "prime_cuts (2*n) ks" and pp: "term_prime p"
  shows "p^Suc e dvd fib_sieve ks (fib (2*n)) \<longleftrightarrow> p^Suc e dvd lucas n \<and> first_lucas_index p n"
proof -
  have pos: "0<2*n" using hn by simp
  have spec: "p^Suc e dvd fib_sieve ks (fib (2*n)) \<longleftrightarrow> p^Suc e dvd fib (2*n) \<and> first_zero_index p (2*n)"
    by (rule primitive_part_prime_powers[OF pos cuts pp])
  have transfer: "fib_sieve ks (fib (2*n)) dvd lucas n" using proper_divisor_sieve_agrees[OF pos cuts] lucas_primitive_part_divides[OF hn] by simp
  show ?thesis
  proof
    assume h: "p^Suc e dvd fib_sieve ks (fib (2*n))"
    have hit: "p^Suc e dvd lucas n" by (rule dvd_trans[OF h transfer])
    have "first_zero_index p (2*n)" using spec h by blast
    with hit lucas_primitive_rank[OF pp hn] show "p^Suc e dvd lucas n \<and> first_lucas_index p n" by blast
  next
    assume h: "p^Suc e dvd lucas n \<and> first_lucas_index p n"
    then have hit: "p^Suc e dvd fib (2*n)" unfolding fib_double_lucas by (blast intro: dvd_mult)
    have "first_zero_index p (2*n)" using h lucas_primitive_rank[OF pp hn] by blast
    with hit spec show "p^Suc e dvd fib_sieve ks (fib (2*n))" by blast
  qed
qed

primrec initial_sum :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "initial_sum f 0=0"
| "initial_sum f (Suc t)=initial_sum f t + f (Suc t)"

definition unit_indicator :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "unit_indicator m x=(if coprime m x then 1 else 0)"

definition euler_totient where "euler_totient m=initial_sum (unit_indicator m) m"

lemma unit_count_blocks:
  "initial_sum (unit_indicator m) (a*m)=a*euler_totient m"
proof -
  have shift: "initial_sum (unit_indicator m) (k*m+t)=initial_sum (unit_indicator m) (k*m)+initial_sum (unit_indicator m) t" for k t
  proof (induction t)
    case (Suc t)
    have "unit_indicator m (Suc(k*m+t))=unit_indicator m (Suc t)"
      unfolding unit_indicator_def coprime_iff_gcd_eq_1 using gcd_add_mult[of m k "Suc t"] by simp
    with Suc show ?case by simp
  qed simp
  show ?thesis
  proof (induction a)
    case (Suc a)
    have eq: "Suc a*m=a*m+m" by simp
    show ?case by (simp only: eq shift Suc.IH; simp add: euler_totient_def)
  qed simp
qed

lemma sum_at_multiples:
  fixes f :: "nat \<Rightarrow> nat" assumes pos: "0<p"
  shows "initial_sum (\<lambda>x. if p dvd x then f x else 0) (j*p)=initial_sum (\<lambda>i. f (i*p)) j"
proof -
  let ?s="\<lambda>x. if p dvd x then f x else 0"
  have flat: "initial_sum ?s (a*p+t)=initial_sum ?s (a*p)" if "t<p" for a t
    using that
  proof (induction t)
    case (Suc t)
    have no: "\<not>p dvd Suc t" using Suc.prems dvd_imp_le[of p "Suc t"] by auto
    have mult: "p dvd a*p" by simp
    have shifted: "Suc (a*p+t)=a*p+Suc t" by simp
    have "\<not>p dvd Suc (a*p+t)" using no by (simp only: shifted dvd_add_right_iff[OF mult]; simp)
    with Suc show ?case by simp
  qed simp
  show ?thesis
  proof (induction j)
    case (Suc j)
    have endblock: "Suc j*p=Suc (j*p+(p-1))" using pos by (simp; arith)
    have before: "initial_sum ?s (j*p+(p-1))=initial_sum ?s (j*p)" by (rule flat) (use pos in \<open>simp\<close>)
    have endpoint: "?s (Suc(j*p+(p-1)))=f (Suc j*p)" by (simp only: endblock[symmetric] dvd_triv_right if_True)
    have "initial_sum ?s (Suc j*p)=initial_sum ?s (j*p)+f (Suc j*p)"
      by (subst endblock) (simp only: initial_sum.simps before endpoint)
    with Suc show ?case by simp
  qed simp
qed

lemma totient_prime_unit:
  assumes pp: "term_prime p" shows "coprime p a \<longleftrightarrow> \<not>p dvd a"
proof -
  have split: "gcd p a=1 \<or> gcd p a=p" using pp unfolding term_prime_def by blast
  have big: "1<p" using pp by (simp add: term_prime_def)
  have ab: "(gcd p a=p) \<longleftrightarrow> p dvd a" by (metis gcd_dvd2 gcd_nat.absorb1)
  have ne: "p\<noteq>1" using big by simp
  show ?thesis unfolding coprime_iff_gcd_eq_1 using split ab ne by metis
qed

lemma totient_prime_step:
  assumes pp: "term_prime p"
  shows "euler_totient (p*m)=(if p dvd m then p else p-1)*euler_totient m"
proof -
  let ?s="\<lambda>x. if p dvd x then unit_indicator m x else 0"
  have pos: "0<p" using pp by (simp add: term_prime_def)
  have split: "initial_sum (unit_indicator (p*m)) t+initial_sum ?s t=initial_sum (unit_indicator m) t" for t
  proof (induction t)
    case (Suc t)
    have point: "unit_indicator (p*m) (Suc t)+?s (Suc t)=unit_indicator m (Suc t)"
      unfolding unit_indicator_def by (simp add: totient_prime_unit[OF pp])
    with Suc show ?case by (simp only: initial_sum.simps; arith)
  qed simp
  have proj: "initial_sum ?s (p*m)=initial_sum (\<lambda>i. unit_indicator m (i*p)) m"
    by (subst mult.commute) (rule sum_at_multiples[OF pos])
  have eq: "euler_totient (p*m)+initial_sum (\<lambda>i. unit_indicator m (i*p)) m=p*euler_totient m"
    using split[of "p*m"] by (simp only: euler_totient_def[symmetric] proj unit_count_blocks)
  show ?thesis
  proof (cases "p dvd m")
    case True
    then have no: "\<not>coprime m p" using totient_prime_unit[OF pp, of m] by (simp add: coprime_commute)
    have "initial_sum (\<lambda>i. unit_indicator m (i*p)) j=0" for j
      by (induction j) (simp_all add: unit_indicator_def no)
    with eq True show ?thesis by simp
  next
    case False
    then have cp: "coprime m p" using totient_prime_unit[OF pp, of m] by (simp add: coprime_commute)
    have "unit_indicator m (i*p)=unit_indicator m i" for i by (simp add: unit_indicator_def cp)
    with eq have "euler_totient (p*m)+euler_totient m=p*euler_totient m" by (simp add: euler_totient_def)
    with False pos show ?thesis by (cases p; simp)
  qed
qed

definition totient_weight :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "totient_weight p w m=(if p dvd m then w else 1)"

lemma totient_weight_mono:
  assumes "1\<le>w" shows "totient_weight p w m\<le>totient_weight p w (k*m)"
  using assms by (auto simp: totient_weight_def)

lemma totient_cubic_bound: "n^2\<le>8*euler_totient n^3"
proof -
  let ?w="\<lambda>m. totient_weight 2 4 m * totient_weight 3 2 m"
  have strong: "m^2\<le>?w m * euler_totient m^3" for m
  proof (induction m rule: less_induct)
    case (less a)
    show ?case
    proof (cases "a\<le>1")
      case True
      then have "a=0 \<or> a=1" by linarith
      then show ?thesis by (auto simp: euler_totient_def unit_indicator_def totient_weight_def)
    next
      case False
      then obtain p where pp: "term_prime p" and pa: "p dvd a" using term_has_prime[of a] by auto
      obtain m where eq: "a=p*m" using pa by (elim dvdE)
      have hp: "1<p" using pp unfolding term_prime_def by simp
      have pos: "0<m" using False eq by (cases m; simp)
      have lt: "m<a" using mult_less_mono1[OF hp pos] by (simp only: eq mult_1_left)
      have ih: "m^2\<le>?w m * euler_totient m^3" by (rule less.IH[OF lt])
      let ?c="if p dvd m then p else p-1"
      have w2: "totient_weight 2 4 m\<le>totient_weight 2 4 (p*m)" by (rule totient_weight_mono) simp
      have w3: "totient_weight 3 2 m\<le>totient_weight 3 2 (p*m)" by (rule totient_weight_mono) simp
      have mono: "?w m\<le>?w (p*m)" by (rule mult_mono[OF w2 w3]) simp_all
      have seed: "p^2*?w m\<le>?c^3*?w (p*m)"
      proof (cases "p dvd m")
        case True
        have pow: "p^2\<le>p^3" using hp by (intro power_increasing) auto
        show ?thesis unfolding if_P[OF True] by (rule mult_mono[OF pow mono]) simp_all
      next
        case fresh: False
        show ?thesis
        proof (cases "p=2 \<or> p=3")
          case True
          from True show ?thesis
          proof
            assume two: "p=2"
            have a: "totient_weight 2 4 m=1" and b: "totient_weight 2 4 (p*m)=4" using fresh two by (simp_all add: totient_weight_def)
            have ps: "p^2=4" and cs: "?c^3=1" using fresh two by simp_all
            show ?thesis by (simp only: ps cs a b mult_1_left; use w3 in \<open>simp\<close>)
          next
            assume three: "p=3"
            have a: "totient_weight 3 2 m=1" and b: "totient_weight 3 2 (p*m)=2" using fresh three by (simp_all add: totient_weight_def)
            have ps: "p^2=9" and cs: "?c^3=8" using fresh three by simp_all
            show ?thesis by (simp only: ps cs a b mult_1_right; use w2 in \<open>linarith\<close>)
          qed
        next
          case False
          with hp have "4\<le>p" by linarith
          then obtain z where z: "p=4+z" by (metis le_iff_add)
          have pow: "p^2\<le>(p-1)^3" by (simp add: z power2_eq_square power3_eq_cube algebra_simps)
          show ?thesis unfolding if_not_P[OF fresh] by (rule mult_mono[OF pow mono]) simp_all
        qed
      qed
      have step: "euler_totient a=?c*euler_totient m" unfolding eq by (rule totient_prime_step[OF pp])
      have "p^2*m^2\<le>p^2*(?w m*euler_totient m^3)" by (rule mult_left_mono[OF ih]) simp
      also have "\<dots>=(p^2*?w m)*euler_totient m^3" by (simp add: mult.assoc)
      also have "\<dots>\<le>(?c^3*?w (p*m))*euler_totient m^3" by (rule mult_right_mono[OF seed]) simp
      finally show ?thesis by (subst step; simp only: eq power_mult_distrib ac_simps)
    qed
  qed
  show ?thesis using strong[of n] by (auto simp: totient_weight_def split: if_splits; linarith)
qed

lemma totient_growth_cutoff:
  assumes large: "256<n"
  shows "20\<le>euler_totient n \<and> n\<le>euler_totient n^2"
proof -
  let ?k="euler_totient n"
  note cubic=totient_cubic_bound[of n]
  have k: "20\<le>?k"
  proof (rule ccontr)
    assume "\<not>20\<le>?k"
    then have "?k^3\<le>19^3" by (intro power_mono) auto
    moreover have "(257::nat)^2\<le>n^2" using large by (intro power_mono) auto
    moreover have "(19::nat)^3=6859" "(257::nat)^2=66049" by (simp_all add: power2_eq_square power3_eq_cube)
    ultimately show False using cubic by linarith
  qed
  have "n^2\<le>(?k^2)^2"
  proof -
    have "8*?k^3\<le>?k*?k^3" using k by (intro mult_right_mono) auto
    also have "\<dots>=(?k^2)^2" by (simp add: power2_eq_square power3_eq_cube algebra_simps)
    finally show ?thesis using cubic by linarith
  qed
  then have sq: "n^Suc 1\<le>(?k^2)^Suc 1" by (simp only: numeral_2_eq_2 One_nat_def)
  have "n\<le>?k^2" by (rule power_le_imp_le_base[OF sq]) simp
  with k show ?thesis by blast
qed

lemma totient_exp_square:
  assumes "20\<le>k" shows "6*k^2*2^k<(3::nat)^k"
  using assms
proof (induction k rule: dec_induct)
  case base
  then show ?case by simp
next
  case (step k)
  have shape: "2*(Suc k)^2\<le>3*k^2"
  proof -
    obtain j where j: "k=20+j" using step.hyps by (meson le_iff_add)
    show ?thesis by (simp add: j power2_eq_square algebra_simps)
  qed
  have "(2*(Suc k)^2)*(6*2^k)\<le>(3*k^2)*(6*2^k)" by (rule mult_right_mono[OF shape]) simp
  also have "\<dots>=3*(6*k^2*2^k)" by (simp add: ac_simps)
  also have "\<dots><3*3^k" using step.IH by simp
  finally show ?case by (simp add: ac_simps)
qed

lemma totient_exponential_threshold:
  assumes large: "256<n" shows "6*n*2^(euler_totient n)<(3::nat)^(euler_totient n)"
proof -
  let ?k="euler_totient n"
  have k: "20\<le>?k" and top: "n\<le>?k^2" using totient_growth_cutoff[OF large] by blast+
  have "6*n*2^?k\<le>6*?k^2*2^?k" using top by (intro mult_right_mono mult_left_mono) auto
  also have "\<dots><3^?k" by (rule totient_exp_square[OF k])
  finally show ?thesis .
qed

fun signed_cofactor_product :: "(nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "signed_cofactor_product u [] n=(u n,1)"
| "signed_cofactor_product u (p#ps) n=
    (let (a,b)=signed_cofactor_product u ps n; (c,d)=signed_cofactor_product u ps (n div p)
     in (a*d,b*c))"

definition index_prime_list :: "nat \<Rightarrow> nat list" where
  "index_prime_list n=filter (\<lambda>p. term_prime p \<and> p dvd n) [2..<Suc n]"

definition moebius_quotient where
  "moebius_quotient u n=(let (a,b)=signed_cofactor_product u (index_prime_list n) n in a div b)"

definition prime_list_at where
  "prime_list_at ps n \<longleftrightarrow> distinct ps \<and> (\<forall>q\<in>set ps. term_prime q \<and> q dvd n)"

lemma index_prime_list_spec:
  assumes hn: "0<n"
  shows "p\<in>set (index_prime_list n) \<longleftrightarrow> term_prime p \<and> p dvd n"
  using dvd_imp_le[of p n] hn unfolding index_prime_list_def term_prime_def by auto

lemma cofactor_lists:
  assumes valid: "prime_list_at (p#ps) n" and hn: "0<n"
  shows "term_prime p \<and> 0<n div p \<and> n=p*(n div p) \<and> p\<notin>set ps \<and> prime_list_at ps n \<and> prime_list_at ps (n div p)"
proof -
  have pp: "term_prime p" and pn: "p dvd n" and fresh: "p\<notin>set ps" and rest: "prime_list_at ps n"
    using valid unfolding prime_list_at_def by auto
  have eq: "p*(n div p)=n" using pn by simp
  have pos: "0<n div p" using hn eq by (cases "n div p"; auto)
  have div: "q dvd n div p" if mem: "q\<in>set ps" for q
  proof -
    have qp: "term_prime q" and qn: "q dvd n" using rest mem unfolding prime_list_at_def by blast+
    have ne: "q\<noteq>p" using fresh mem by blast
    have no: "\<not>q dvd p" using pp qp ne unfolding term_prime_def by auto
    have cp: "coprime q p" using totient_prime_unit[OF qp, of p] no by blast
    have "q dvd p*(n div p)" using eq qn by simp
    then show ?thesis by (simp only: coprime_dvd_mult_right_iff[OF cp])
  qed
  show ?thesis using pp pn eq pos fresh rest div unfolding prime_list_at_def by auto
qed

definition passes_primes where "passes_primes ps b \<longleftrightarrow> (\<forall>q\<in>set ps. \<not>q dvd b)"

lemma passes_fresh_prime:
  assumes pp: "term_prime p" and primes: "\<And>q. q\<in>set ps \<Longrightarrow> term_prime q" and fresh: "p\<notin>set ps"
  shows "passes_primes ps (p*b)=passes_primes ps b"
proof -
  have eq: "(q dvd p*b)=(q dvd b)" if q: "q\<in>set ps" for q
  proof -
    have qp: "term_prime q" by (rule primes[OF q])
    have "q\<noteq>p" using q fresh by auto
    then have no: "\<not>q dvd p" using pp qp unfolding term_prime_def by auto
    have cp: "coprime q p" using totient_prime_unit[OF qp, of p] no by blast
    show ?thesis by (simp only: coprime_dvd_mult_right_iff[OF cp])
  qed
  show ?thesis using eq unfolding passes_primes_def by blast
qed

definition cofactor_term :: "(nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cofactor_term f ps n d=(if d dvd n \<and> passes_primes ps (n div d) then f d else 1)"

primrec cofactor_prefix :: "(nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cofactor_prefix f ps n 0=1"
| "cofactor_prefix f ps n (Suc j)=cofactor_prefix f ps n j*cofactor_term f ps n (Suc j)"

lemma cofactor_term_split:
  assumes hd: "0<d" and pp: "term_prime p" and primes: "\<And>q. q\<in>set ps \<Longrightarrow> term_prime q" and fresh: "p\<notin>set ps"
  shows "cofactor_term f ps (p*m) d=cofactor_term f (p#ps) (p*m) d*cofactor_term f ps m d"
proof -
  have cons: "passes_primes (p#ps) v \<longleftrightarrow> \<not>p dvd v \<and> passes_primes ps v" for v unfolding passes_primes_def by simp
  show ?thesis
  proof (cases "d dvd m")
    case True
    then obtain b where eq: "m=d*b" by (elim dvdE)
    have form: "p*m=d*(p*b)" by (simp add: eq ac_simps)
    have q1: "p*m div d=p*b" and q2: "m div d=b" using hd by (simp_all add: form eq)
    have mult: "d dvd p*m" using True by simp
    show ?thesis unfolding cofactor_term_def using cons[of "p*b"] True q1 q2 mult passes_fresh_prime[OF pp primes fresh, of b] by simp
  next
    case miss: False
    show ?thesis
    proof (cases "d dvd p*m")
      case False
      then show ?thesis using miss unfolding cofactor_term_def by simp
    next
      case True
      have eq: "d*(p*m div d)=p*m" using True by simp
      have hp: "0<p" using pp unfolding term_prime_def by simp
      have no: "\<not>p dvd p*m div d"
      proof
        assume "p dvd p*m div d"
        then obtain v where quot: "p*m div d=p*v" by (elim dvdE)
        have "p*(d*v)=p*m" using eq[unfolded quot] by (simp only: ac_simps)
        then have "m=d*v" using hp by simp
        with miss show False by simp
      qed
      show ?thesis using miss no cons[of "p*m div d"] unfolding cofactor_term_def by simp
    qed
  qed
qed

lemma cofactor_prefix_split:
  assumes pp: "term_prime p" and primes: "\<And>q. q\<in>set ps \<Longrightarrow> term_prime q" and fresh: "p\<notin>set ps"
  shows "cofactor_prefix f ps (p*m) t=cofactor_prefix f (p#ps) (p*m) t*cofactor_prefix f ps m t"
proof (induction t)
  case (Suc t)
  have point: "cofactor_term f ps (p*m) (Suc t)=cofactor_term f (p#ps) (p*m) (Suc t)*cofactor_term f ps m (Suc t)"
    by (rule cofactor_term_split[OF zero_less_Suc pp primes fresh])
  show ?case by (simp only: cofactor_prefix.simps Suc.IH point; simp add: ac_simps)
qed simp

lemma cofactor_prefix_padding:
  assumes hn: "0<n" and le: "n\<le>t" shows "cofactor_prefix f ps n t=cofactor_prefix f ps n n"
  using le
proof (induction t rule: dec_induct)
  case (step t)
  have "\<not>Suc t dvd n" using step.hyps dvd_imp_le[of "Suc t" n] hn by linarith
  with step show ?case by (simp add: cofactor_term_def)
qed simp

lemma cofactor_partial_inversion:
  assumes factor: "\<And>m. 0<m \<Longrightarrow> u m=cofactor_prefix f [] m m" and hn: "0<n" and valid: "prime_list_at ps n"
  shows "fst(signed_cofactor_product u ps n)=snd(signed_cofactor_product u ps n)*cofactor_prefix f ps n n"
  using hn valid
proof (induction ps arbitrary: n)
  case Nil
  then show ?case using factor[of n] by simp
next
  case (Cons p ps)
  from cofactor_lists[OF Cons.prems(2,1)] have pp: "term_prime p" and pos: "0<n div p" and
    eq: "p*(n div p)=n" and fresh: "p\<notin>set ps" and v: "prime_list_at ps n" and w: "prime_list_at ps (n div p)" by auto
  have primes: "\<And>q. q\<in>set ps \<Longrightarrow> term_prime q" using v unfolding prime_list_at_def by blast
  obtain a b where up: "signed_cofactor_product u ps n=(a,b)" by (cases "signed_cofactor_product u ps n")
  obtain c d where down: "signed_cofactor_product u ps (n div p)=(c,d)" by (cases "signed_cofactor_product u ps (n div p)")
  have top: "a=b*cofactor_prefix f ps n n" using Cons.IH[OF Cons.prems(1) v] by (simp only: up fst_conv snd_conv)
  have low: "c=d*cofactor_prefix f ps (n div p) (n div p)" using Cons.IH[OF pos w] by (simp only: down fst_conv snd_conv)
  have pad: "cofactor_prefix f ps (n div p) n=cofactor_prefix f ps (n div p) (n div p)"
    by (rule cofactor_prefix_padding[OF pos]) simp
  have split: "cofactor_prefix f ps n n=cofactor_prefix f (p#ps) n n*cofactor_prefix f ps (n div p) (n div p)"
    using cofactor_prefix_split[OF pp primes fresh, of f "n div p" n] by (simp only: eq pad)
  show ?case by (simp only: signed_cofactor_product.simps up down Let_def prod.case fst_conv snd_conv top low split ac_simps)
qed

lemma cofactor_complete:
  assumes hn: "0<n" shows "cofactor_prefix f (index_prime_list n) n n=f n"
proof -
  let ?ps="index_prime_list n"
  have none: "cofactor_term f ?ps n d=1" if pos: "0<d" and lt: "d<n" for d
  proof (cases "d dvd n")
    case False
    then show ?thesis by (simp add: cofactor_term_def)
  next
    case True
    have eq: "d*(n div d)=n" using True by simp
    have big: "1<n div d"
    proof (rule ccontr)
      assume "\<not>1<n div d"
      then have "n div d=0 \<or> n div d=1" by linarith
      with eq lt show False by auto
    qed
    obtain p where pp: "term_prime p" and pv: "p dvd n div d" using term_has_prime[OF big] by blast
    have "p dvd d*(n div d)" using pv by simp
    then have "p\<in>set ?ps" using eq pp index_prime_list_spec[OF hn, of p] by simp
    with pv show ?thesis unfolding cofactor_term_def passes_primes_def by auto
  qed
  have prefix: "cofactor_prefix f ?ps n t=1" if "t<n" for t using that
    by (induction t) (simp_all add: none)
  have unit: "passes_primes ?ps 1"
    using index_prime_list_spec[OF hn] unfolding passes_primes_def term_prime_def by auto
  obtain j where nj: "n=Suc j" using hn by (cases n) auto
  have pred: "cofactor_prefix f ?ps n j=1" using prefix[of j] nj by simp
  have last: "cofactor_term f ?ps n n=f n" using hn unit by (simp add: cofactor_term_def)
  show ?thesis using cofactor_prefix.simps(2)[of f ?ps n j] nj pred last by (metis mult_1_left)
qed

lemma signed_cofactor_pos:
  assumes pos: "\<And>i. 0<i \<Longrightarrow> 0<u i" and hn: "0<n" and valid: "prime_list_at ps n"
  shows "0<fst(signed_cofactor_product u ps n) \<and> 0<snd(signed_cofactor_product u ps n)"
  using hn valid
proof (induction ps arbitrary: n)
  case Nil
  then show ?case by (simp add: pos)
next
  case (Cons p ps)
  from cofactor_lists[OF Cons.prems(2,1)] have hm: "0<n div p" and v: "prime_list_at ps n" and w: "prime_list_at ps (n div p)" by blast+
  show ?case using Cons.IH[OF Cons.prems(1) v] Cons.IH[OF hm w] by (auto split: prod.splits)
qed

lemma cofactor_unfiltered: "cofactor_prefix (lcm_factor u) [] n t=divisor_factor_product u n t"
  by (induction t) (simp_all add: cofactor_term_def passes_primes_def)

definition divisor_product where "divisor_product f n=cofactor_prefix f [] n n"

lemma divisor_product_moebius:
  assumes pos: "\<And>m. 0<m \<Longrightarrow> 0<u m" and factor: "\<And>m. 0<m \<Longrightarrow> u m=divisor_product f m" and hn: "0<n"
  shows "moebius_quotient u n=f n"
proof -
  have valid: "prime_list_at (index_prime_list n) n" unfolding prime_list_at_def using index_prime_list_spec[OF hn]
    by (auto simp: index_prime_list_def)
  obtain a b where pair: "signed_cofactor_product u (index_prime_list n) n=(a,b)" by (cases "signed_cofactor_product u (index_prime_list n) n")
  have eq: "a=b*f n" using cofactor_partial_inversion[OF factor[unfolded divisor_product_def] hn valid]
    by (simp only: pair fst_conv snd_conv cofactor_complete[OF hn])
  have bp: "0<b" using signed_cofactor_pos[where u=u, OF pos hn valid] by (simp only: pair fst_conv snd_conv)
  show ?thesis using bp by (simp add: moebius_quotient_def pair eq)
qed

lemma strong_divisibility_factor_moebius:
  assumes pos: "\<And>i. 0<i \<Longrightarrow> 0<u i" and strong: "\<And>i j. 0<i \<Longrightarrow> 0<j \<Longrightarrow> gcd (u i) (u j)=u (gcd i j)" and hn: "0<n"
  shows "moebius_quotient u n=lcm_factor u n"
proof (rule divisor_product_moebius[where u=u and f="lcm_factor u", OF pos _ hn])
  fix m :: nat assume "0<m"
  then show "u m=divisor_product (lcm_factor u) m" using strong_divisibility_factorization[OF pos strong]
    by (simp only: divisor_product_def cofactor_unfiltered)
qed

lemma fib_lcm_factor_moebius:
  assumes hn: "0<n" shows "moebius_quotient fib n=lcm_factor fib n"
  apply (rule strong_divisibility_factor_moebius[where u=fib, OF _ _ hn])
   apply (erule dyadic_fib_positive)
  apply (simp only: fib_gcd)
  done

lemma initial_sum_add:
  "initial_sum (\<lambda>i. f i+g i) t=initial_sum f t+initial_sum g t"
  by (induction t) (simp_all add: ac_simps)

lemma initial_sum_zero [simp]: "initial_sum (\<lambda>_. 0) t=0"
  by (induction t) simp_all

lemma initial_sum_swap:
  "initial_sum (\<lambda>i. initial_sum (h i) b) a=initial_sum (\<lambda>j. initial_sum (\<lambda>i. h i j) a) b"
  by (induction a) (simp_all add: initial_sum_add)

lemma initial_sum_point:
  assumes "0<k" shows "initial_sum (\<lambda>i. if i=k then 1 else 0) t=(if k\<le>t then 1 else 0)"
  using assms by (induction t) (auto split: if_splits)

definition divisor_sum where "divisor_sum f n=initial_sum (\<lambda>d. if d dvd n then f d else 0) n"
definition denominator_class :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "denominator_class n d i=(if d dvd n \<and> gcd n i=n div d then 1 else 0)"

lemma denominator_class_row:
  assumes hn: "0<n" shows "initial_sum (\<lambda>d. denominator_class n d i) n=1"
proof -
  let ?g="gcd n i"
  have gp: "0<?g" using hn by simp
  obtain k where eq: "n=k*?g" using gcd_dvd1[of n i] by (metis dvdE mult.commute)
  have kp: "0<k" using eq hn by (cases k; auto)
  have kn: "k\<le>n" using eq hn by (metis dvd_imp_le dvd_triv_left)
  have point: "denominator_class n d i=(if d=k then 1 else 0)" for d
  proof (cases "d=k")
    case True
    have q: "n div k=?g" using arg_cong[OF eq, of "\<lambda>x. x div k"] kp by simp
    have "k dvd n" using eq by (metis dvd_triv_left)
    with True q show ?thesis unfolding denominator_class_def by simp
  next
    case ne: False
    have "\<not>(d dvd n \<and> ?g=n div d)"
    proof
      assume both: "d dvd n \<and> ?g=n div d"
      then have "d*?g=n" by simp
      then have "d*?g=k*?g" using eq by arith
      then show False using gp ne by simp
    qed
    with ne show ?thesis unfolding denominator_class_def by simp
  qed
  show ?thesis by (simp only: point initial_sum_point[OF kp] if_P[OF kn])
qed

lemma denominator_class_column:
  assumes hn: "0<n" shows "initial_sum (denominator_class n d) n=(if d dvd n then euler_totient d else 0)"
proof (cases "d dvd n")
  case False
  then show ?thesis unfolding denominator_class_def by simp
next
  case hit: True
  let ?g="n div d"
  have eq: "d*?g=n" using hit by simp
  have gp: "0<?g" using eq hn by (cases "n div d"; auto)
  have cut: "denominator_class n d x=(if ?g dvd x then denominator_class n d x else 0)" for x
    unfolding denominator_class_def by (auto split: if_splits; metis gcd_dvd2)
  have point: "denominator_class n d (i*?g)=unit_indicator d i" for i
  proof -
    have gc: "gcd n (i*?g)=gcd d i*?g" using gcd_mult_right[of d ?g i, unfolded eq] by (simp add: gcd.commute)
    have cancel: "(gcd d i*?g=?g)=(gcd d i=1)" using mult_right_cancel[of "gcd d i" ?g 1] gp by simp
    show ?thesis unfolding denominator_class_def unit_indicator_def coprime_iff_gcd_eq_1 by (simp only: gc hit cancel simp_thms)
  qed
  have projected: "initial_sum (\<lambda>x. if ?g dvd x then denominator_class n d x else 0) n=
        initial_sum (\<lambda>i. denominator_class n d (i*?g)) d"
    using sum_at_multiples[OF gp, of "denominator_class n d" d] by (simp only: eq)
  have first: "initial_sum (denominator_class n d) n=initial_sum (\<lambda>x. if ?g dvd x then denominator_class n d x else 0) n"
    by (rule arg_cong[where f="\<lambda>h. initial_sum h n"]; rule ext; rule cut)
  show ?thesis using first projected by (simp only: point euler_totient_def if_P[OF hit])
qed

lemma totient_divisor_sum:
  assumes hn: "0<n" shows "divisor_sum euler_totient n=n"
proof -
  have ones: "initial_sum (\<lambda>_. 1) t=t" for t by (induction t) simp_all
  show ?thesis unfolding divisor_sum_def
    by (simp only: denominator_class_column[OF hn, symmetric] initial_sum_swap[where h="denominator_class n"]
          denominator_class_row[OF hn] ones)
qed

fun signed_cofactor_sum :: "(nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "signed_cofactor_sum u [] n=(u n,0)"
| "signed_cofactor_sum u (p#ps) n=
     (let (a,b)=signed_cofactor_sum u ps n; (c,d)=signed_cofactor_sum u ps (n div p)
      in (a+d,b+c))"

lemma signed_cofactor_power:
  "signed_cofactor_product (\<lambda>i. 2^u i) ps n=(2^fst(signed_cofactor_sum u ps n), 2^snd(signed_cofactor_sum u ps n))"
  by (induction ps arbitrary: n) (auto simp: power_add split: prod.splits)

lemma cofactor_power_sum:
  "cofactor_prefix (\<lambda>i. 2^f i) [] n t=2^initial_sum (\<lambda>d. if d dvd n then f d else 0) t"
  by (induction t) (simp_all add: cofactor_term_def passes_primes_def power_add)

lemma divisor_sum_moebius:
  assumes factor: "\<And>m. 0<m \<Longrightarrow> u m=divisor_sum f m" and hn: "0<n"
  shows "fst(signed_cofactor_sum u (index_prime_list n) n)=snd(signed_cofactor_sum u (index_prime_list n) n)+f n"
proof -
  have valid: "prime_list_at (index_prime_list n) n" unfolding prime_list_at_def using index_prime_list_spec[OF hn]
    by (auto simp: index_prime_list_def)
  have powers: "2^u m=cofactor_prefix (\<lambda>i. 2^f i) [] m m" if "0<m" for m
    by (simp only: cofactor_power_sum factor[OF that] divisor_sum_def)
  have eq: "(2::nat)^fst(signed_cofactor_sum u (index_prime_list n) n)=2^(snd(signed_cofactor_sum u (index_prime_list n) n)+f n)"
    using cofactor_partial_inversion[OF powers hn valid]
    by (simp only: signed_cofactor_power cofactor_complete[OF hn] fst_conv snd_conv power_add)
  then show ?thesis by simp
qed

lemma totient_moebius_sum:
  assumes hn: "0<n"
  shows "fst(signed_cofactor_sum id (index_prime_list n) n)=snd(signed_cofactor_sum id (index_prime_list n) n)+euler_totient n"
  by (rule divisor_sum_moebius[OF _ hn]) (simp add: totient_divisor_sum)

lemma geometric_product_floor:
  fixes a b :: "nat \<Rightarrow> nat"
  assumes local_bound: "\<And>k. 0<k \<Longrightarrow> k\<le>n \<Longrightarrow> (5^k-2^k)*b k \<le> 5^k*a k"
  shows "(5^n+2*2^n)*(\<Prod>k=1..n. b k) \<le> 3*5^n*(\<Prod>k=1..n. a k)"
using local_bound
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  let ?x="5^n::nat" and ?y="2^n::nat"
  let ?a="\<Prod>k=1..n. a k" and ?b="\<Prod>k=1..n. b k"
  have prev: "(?x+2*?y)*?b \<le> 3*?x*?a" by (rule Suc.IH) (auto intro: Suc.prems)
  have step: "(5*?x-2*?y)*b (Suc n) \<le> (5*?x)*a (Suc n)" using Suc.prems[of "Suc n"] by simp
  have le: "?y\<le>?x" by (rule power_mono) auto
  obtain z where eq: "?x=?y+z" using le by (metis le_iff_add)
  have sub: "5*?x-2*?y=3*?y+5*z" using eq by arith
  have expand: "5*?x*(5*?x+4*?y) \<le> 5*(?x+2*?y)*(5*?x-2*?y)"
    by (simp only: sub eq; simp add: algebra_simps)
  note h1=mult_le_mono1[OF expand, of "?b*b (Suc n)"]
  note h2=mult_le_mono1[OF prev, of "5*(5*?x-2*?y)*b (Suc n)"]
  note h3=mult_le_mono1[OF step, of "15*?x*?a"]
  have "5*?x*((5*?x+4*?y)*(?b*b (Suc n))) \<le> 5*?x*(15*?x*(?a*a (Suc n)))"
    using h1 h2 h3 by (simp only: mult.assoc mult.left_commute mult.commute distrib_left distrib_right; arith)
  then have "(5*?x+4*?y)*(?b*b (Suc n)) \<le> 15*?x*(?a*a (Suc n))"
    by (simp only: mult_le_cancel1; simp)
  then show ?case by (simp add: algebra_simps)
qed

lemma signed_correction_product_floor:
  fixes a b :: "nat \<Rightarrow> nat" and inverse :: "nat \<Rightarrow> bool"
  assumes error: "\<And>k. 0<k \<Longrightarrow> k\<le>n \<Longrightarrow>
    (5^k-2^k)*b k \<le> 5^k*a k \<and> 5^k*a k \<le> (5^k+2^k)*b k"
  shows "(5^n+2*2^n)*(\<Prod>k=1..n. if inverse k then a k else b k) \<le>
    3*5^n*(\<Prod>k=1..n. if inverse k then b k else a k)"
proof (rule geometric_product_floor)
  fix k assume hk: "0<k" "k\<le>n"
  let ?x="5^k::nat" and ?y="2^k::nat"
  have le: "?y\<le>?x" by (rule power_mono) auto
  obtain z where eq: "?x=?y+z" using le by (metis le_iff_add)
  have square: "(?x-?y)*(?x+?y)\<le>?x*?x" by (simp only: eq; simp add: algebra_simps)
  have hi: "?x*a k\<le>(?x+?y)*b k" using error[OF hk] by blast
  have "?x*((?x-?y)*a k)\<le>?x*(?x*b k)"
    using mult_le_mono1[OF hi, of "?x-?y"] mult_le_mono1[OF square, of "b k"]
    by (simp only: ac_simps; arith)
  then show "(5^k-2^k)*(if inverse k then a k else b k)\<le>5^k*(if inverse k then b k else a k)"
    using error[OF hk] by (cases "inverse k"; simp)
qed

definition binet_denominator :: "nat \<Rightarrow> nat" where
  "binet_denominator k=fib (2*k)+2*fib (Suc (2*k))"

lemma binet_denominator_step: "2*binet_denominator (Suc k)=5*binet_denominator k+fib (2*k)"
  unfolding binet_denominator_def by (simp add: algebra_simps)

lemma binet_denominator_growth: "2*5^k\<le>2^k*binet_denominator k"
proof (induction k)
  case 0 show ?case by (simp add: binet_denominator_def)
next
  case (Suc k)
  have "5*(2*5^k)\<le>5*(2^k*binet_denominator k)" using Suc.IH by (simp add: mult.commute)
  moreover have "2^k*(2*binet_denominator (Suc k))=2^k*(5*binet_denominator k+fib (2*k))"
    by (simp only: binet_denominator_step)
  ultimately show ?case by (simp add: algebra_simps; arith)
qed

lemma binet_correction_product_floor:
  fixes a b :: "nat \<Rightarrow> nat" and inverse :: "nat \<Rightarrow> bool"
  assumes error: "\<And>k. 0<k \<Longrightarrow> k\<le>n \<Longrightarrow>
    binet_denominator k*b k\<le>binet_denominator k*a k+2*b k \<and>
    binet_denominator k*a k\<le>binet_denominator k*b k+2*b k"
  shows "(5^n+2*2^n)*(\<Prod>k=1..n. if inverse k then a k else b k) \<le>
    3*5^n*(\<Prod>k=1..n. if inverse k then b k else a k)"
proof (rule signed_correction_product_floor)
  fix k assume hk: "0<k" "k\<le>n"
  let ?d="binet_denominator k" and ?x="5^k::nat" and ?y="2^k::nat"
  from error[OF hk] have lo: "?d*b k\<le>?d*a k+2*b k" and hi: "?d*a k\<le>?d*b k+2*b k" by auto
  have dp: "?d\<noteq>0" using binet_denominator_growth[of k] by (cases "binet_denominator k"; simp)
  have le: "?y\<le>?x" by (rule power_mono) auto
  obtain z where eq: "?x=?y+z" using le by (metis le_iff_add)
  note growth=mult_le_mono1[OF binet_denominator_growth[of k], of "b k"]
  have delta: "?d*b k*?x=?d*b k*?y+?d*b k*z" by (simp only: eq distrib_left)
  have "?d*(z*b k)\<le>?d*(?x*a k)" "?d*(?x*a k)\<le>?d*((?x+?y)*b k)"
    using growth delta mult_le_mono1[OF lo, of ?x] mult_le_mono1[OF hi, of ?x]
    by (simp only: algebra_simps; arith)+
  then show "(5^k-2^k)*b k \<le> 5^k*a k \<and> 5^k*a k \<le> (5^k+2^k)*b k"
    using dp by (simp only: mult_le_cancel1; simp add: eq)
qed

definition binet_lower_denominator :: "nat \<Rightarrow> nat" where
  "binet_lower_denominator k=2*fib (2*k)+3*fib (Suc (2*k))"

lemma even_fib_norm: "fib (Suc (2*k))^2=fib (2*k)*fib (Suc (2*k))+fib (2*k)^2+1"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  show ?case using Suc.IH by (simp add: algebra_simps power2_eq_square; arith)
qed

lemma binet_root_bracket:
  "let f=fib (2*k); l=lucas (2*k); b=binet_denominator k; c=binet_lower_denominator k in
    2*l*b=b^2+4+f^2 \<and> c^2+9=3*l*c+f^2 \<and> 2*c=3*b+f"
proof -
  let ?f="fib (2*k)" and ?g="fib (Suc (2*k))"
  have t1: "(lucas (2*k)+?f)*?f=(2*?g)*?f" by (simp only: convolution_trace)
  have t2: "(lucas (2*k)+?f)*?g=(2*?g)*?g" by (simp only: convolution_trace)
  show ?thesis using t1 t2 even_fib_norm[of k]
    by (simp only: Let_def binet_denominator_def binet_lower_denominator_def power2_eq_square algebra_simps; arith)
qed

(* Binet factorization over the signed squarefree cofactors of the index. *)
definition golden_root :: real where "golden_root=(1+sqrt 5)/2"
definition golden_conjugate :: real where "golden_conjugate=(1-sqrt 5)/2"

lemma golden_bounds: "3/2<golden_root" "golden_root<5/3" "golden_conjugate<0"
proof -
  have low: "2<sqrt 5" by (rule real_less_rsqrt; simp)
  have high: "sqrt 5<7/3" by (rule real_less_lsqrt; simp add: power2_eq_square)
  show "3/2<golden_root" unfolding golden_root_def using low by (simp add: field_simps; linarith)
  show "golden_root<5/3" unfolding golden_root_def using high by (simp add: field_simps; linarith)
  show "golden_conjugate<0" unfolding golden_conjugate_def using low by (simp add: field_simps; linarith)
qed

lemma golden_equations: "golden_root^2=golden_root+1" "golden_conjugate^2=golden_conjugate+1"
proof -
  have sq: "sqrt 5*sqrt 5=5" by simp
  show "golden_root^2=golden_root+1" unfolding golden_root_def using sq by (simp add: power2_eq_square field_simps algebra_simps)
  show "golden_conjugate^2=golden_conjugate+1" unfolding golden_conjugate_def using sq by (simp add: power2_eq_square field_simps algebra_simps)
qed

lemma binet_fib_value: "real (fib k)*sqrt 5=golden_root^k-golden_conjugate^k"
proof (induction k rule: convolution_induct)
  case zero show ?case by simp
next
  case one show ?case by (simp add: golden_root_def golden_conjugate_def field_simps)
next
  case (more k)
  have root: "r^(Suc (Suc k))=r^k+r^(Suc k)" if "r^2=r+1" for r :: real
  proof -
    have "r^(Suc (Suc k))=r^k*r^2" by (simp add: power2_eq_square ac_simps)
    also have "\<dots>=r^k+r^(Suc k)" by (simp add: that algebra_simps)
    finally show ?thesis .
  qed
  show ?case using more by (simp only: seq.simps(3) of_nat_add distrib_right root[OF golden_equations(1)] root[OF golden_equations(2)]; arith)
qed

definition binet_error :: "nat \<Rightarrow> real" where "binet_error k=1-(golden_conjugate/golden_root)^k"

lemma fib_binet_split: "real (fib k)=(golden_root^k/sqrt 5)*binet_error k"
proof -
  have nz: "golden_root\<noteq>0" using golden_bounds(1) by auto
  have nzs: "sqrt 5\<noteq>0" by simp
  have alg: "(a/c)*(1-b/a)=(a-b)/c" if "a\<noteq>0" "c\<noteq>0" for a b c :: real
    using that by (simp add: field_simps algebra_simps)
  have "real (fib k)=(golden_root^k-golden_conjugate^k)/sqrt 5"
    using binet_fib_value[of k] nzs by (simp add: eq_divide_eq)
  moreover have "(golden_root^k/sqrt 5)*(1-golden_conjugate^k/golden_root^k)=(golden_root^k-golden_conjugate^k)/sqrt 5" by (rule alg; simp add: nz)
  ultimately show ?thesis by (simp only: binet_error_def power_divide)
qed

fun signed_indices :: "nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> bool) list" where
  "signed_indices [] n=[(n,False)]"
| "signed_indices (p#ps) n=signed_indices ps n @ map (\<lambda>(k,b). (k,\<not>b)) (signed_indices ps (n div p))"

declare signed_indices.simps[simp del]

definition signed_factors :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<times> bool) list \<Rightarrow> real" where
  "signed_factors f xs=prod_list (map (\<lambda>(k,b). if b then inverse (f k) else f k) xs)"

lemma signed_factors_step:
  "signed_factors f (signed_indices (p#ps) n)=signed_factors f (signed_indices ps n)/signed_factors f (signed_indices ps (n div p))"
proof -
  have flip: "signed_factors f (map (\<lambda>(k,b). (k,\<not>b)) xs)=inverse (signed_factors f xs)" for xs
    by (induction xs) (auto simp: signed_factors_def inverse_mult_distrib split: prod.splits)
  show ?thesis using flip[of "signed_indices ps (n div p)"]
    by (simp only: signed_indices.simps signed_factors_def map_append prod_list.append divide_inverse)
qed

lemma signed_factors_nil [simp]: "signed_factors f (signed_indices [] n)=f n"
  by (simp add: signed_indices.simps signed_factors_def)

lemma signed_factors_mul:
  "signed_factors (\<lambda>i. f i*g i) xs=signed_factors f xs*signed_factors g xs"
  by (induction xs) (auto simp: signed_factors_def inverse_mult_distrib ac_simps split: prod.splits)

lemma signed_factors_nat:
  "signed_factors (\<lambda>k. real (u k)) (signed_indices ps n)=
     real (fst (signed_cofactor_product u ps n))/real (snd (signed_cofactor_product u ps n))"
  by (induction ps arbitrary: n) (auto simp: signed_factors_step divide_inverse inverse_mult_distrib ac_simps split: prod.splits)

lemma signed_factors_power:
  assumes nonzero: "r\<noteq>0"
  shows "signed_factors (\<lambda>k. r^(u k)) (signed_indices ps n)=
      r^fst(signed_cofactor_sum u ps n)/r^snd(signed_cofactor_sum u ps n)"
  using nonzero by (induction ps arbitrary: n) (auto simp: signed_factors_step power_add divide_inverse inverse_mult_distrib ac_simps split: prod.splits)

lemma signed_factors_constant:
  assumes "ps\<noteq>[]" "c\<noteq>0"
  shows "signed_factors (\<lambda>_. c) (signed_indices ps n)=1"
using assms
proof (induction ps arbitrary: n)
  case (Cons p ps)
  then show ?case by (cases "ps=[]") (simp_all del: signed_indices.simps add: signed_factors_step)
qed simp

lemma fib_lcm_factor_binet:
  assumes big: "1<n"
  shows "real (lcm_factor fib n)=golden_root^(euler_totient n)*signed_factors binet_error (signed_indices (index_prime_list n) n)"
proof -
  let ?ps="index_prime_list n" and ?terms="signed_indices (index_prime_list n) n"
  have hn: "0<n" using big by simp
  have valid: "prime_list_at ?ps n" unfolding prime_list_at_def using index_prime_list_spec[OF hn] by (auto simp: index_prime_list_def)
  obtain p where prime: "term_prime p" "p dvd n" using term_has_prime[OF big] by blast
  have nonempty: "?ps\<noteq>[]" using index_prime_list_spec[OF hn, of p] prime by auto
  have fact: "fib m=cofactor_prefix (lcm_factor fib) [] m m" if "0<m" for m
    using fib_lcm_factorization[OF that] by (simp only: cofactor_unfiltered)
  have eq: "fst(signed_cofactor_product fib ?ps n)=snd(signed_cofactor_product fib ?ps n)*lcm_factor fib n"
    using cofactor_partial_inversion[OF fact hn valid] by (simp only: cofactor_complete[OF hn])
  have pos: "0<snd(signed_cofactor_product fib ?ps n)" by (rule conjunct2[OF signed_cofactor_pos[where u=fib, OF dyadic_fib_positive hn valid]])
  have nat: "signed_factors (\<lambda>k. real (fib k)) ?terms=real (lcm_factor fib n)" by (simp only: signed_factors_nat eq of_nat_mult; use pos in simp)
  have power: "signed_factors (\<lambda>k. golden_root^k) ?terms=golden_root^(euler_totient n)"
    using signed_factors_power[of golden_root id ?ps n] golden_bounds(1) totient_moebius_sum[OF hn]
    by (simp add: power_add)
  have const: "signed_factors (\<lambda>_. inverse (sqrt 5)) ?terms=1" by (rule signed_factors_constant[OF nonempty]; simp)
  show ?thesis using nat by (simp only: fib_binet_split divide_inverse signed_factors_mul power const mult_1_right)
qed

(* A prime omitted from the current list cannot divide the removed cofactor.
   This separates the two branches at the next prime. *)
lemma signed_indices_spec:
  assumes hn: "0<n" and valid: "prime_list_at ps n" and mem: "(k,b)\<in>set (signed_indices ps n)"
  shows "0<k \<and> k dvd n \<and> (\<forall>q. term_prime q \<longrightarrow> q\<notin>set ps \<longrightarrow> \<not> q dvd n div k)"
using hn valid mem
proof (induction ps arbitrary: n k b)
  case Nil
  then show ?case by (auto simp: term_prime_def signed_indices.simps)
next
  case (Cons p ps)
  from cofactor_lists[OF Cons.prems(2,1)] have pp: "term_prime p" and hm: "0<n div p" and eq: "n=p*(n div p)"
    and v: "prime_list_at ps n" and w: "prime_list_at ps (n div p)" by blast+
  show ?case
  proof (cases "(k,b)\<in>set (signed_indices ps n)")
    case True
    then show ?thesis using Cons.IH[OF Cons.prems(1) v True] by auto
  next
    case False
    then obtain c where h: "(k,c)\<in>set (signed_indices ps (n div p))" using Cons.prems(3) by (auto simp: signed_indices.simps split: prod.splits)
    obtain t where kt: "n div p=k*t" using Cons.IH[OF hm w h] by (metis dvdE mult.commute)
    have kp: "0<k" using Cons.IH[OF hm w h] by blast
    have nk: "n=k*(p*t)" using eq kt by (metis mult.left_commute)
    have clean: "\<not> q dvd n div k" if pr: "term_prime q" and fresh: "q\<notin>set (p#ps)" for q
    proof -
      have miss: "\<not>q dvd p" using pp pr fresh unfolding term_prime_def by auto
      have cp: "coprime q p" using totient_prime_unit[OF pr, of p] miss by blast
      have sub: "\<not>q dvd (n div p) div k" using Cons.IH[OF hm w h] pr fresh by auto
      then have "\<not>q dvd t" using kt kp by simp
      then show ?thesis using kp by (simp only: nk; simp add: coprime_dvd_mult_right_iff[OF cp])
    qed
    show ?thesis using kp nk clean by (auto intro: dvdI)
  qed
qed

lemma signed_indices_distinct:
  assumes hn: "0<n" and valid: "prime_list_at ps n"
  shows "distinct (map fst (signed_indices ps n))"
using hn valid
proof (induction ps arbitrary: n)
  case Nil show ?case by (simp add: signed_indices.simps)
next
  case (Cons p ps)
  from cofactor_lists[OF Cons.prems(2,1)] have pp: "term_prime p" and hm: "0<n div p" and eq: "n=p*(n div p)"
    and fresh: "p\<notin>set ps" and v: "prime_list_at ps n" and w: "prime_list_at ps (n div p)" by blast+
  have disj: "fst ` set (signed_indices ps n) \<inter> fst ` set (signed_indices ps (n div p))={}"
  proof (rule equals0I)
    fix k assume "k\<in>fst ` set (signed_indices ps n) \<inter> fst ` set (signed_indices ps (n div p))"
    then obtain b c where top: "(k,b)\<in>set (signed_indices ps n)" and bot: "(k,c)\<in>set (signed_indices ps (n div p))" by force
    have miss: "\<not>p dvd n div k" using signed_indices_spec[OF Cons.prems(1) v top] pp fresh by blast
    obtain t where kt: "n div p=k*t" using signed_indices_spec[OF hm w bot] by (metis dvdE mult.commute)
    have kp: "0<k" using signed_indices_spec[OF hm w bot] by blast
    have "n=k*(p*t)" using eq kt by (metis mult.left_commute)
    then have "p dvd n div k" using kp by simp
    with miss show False by contradiction
  qed
  have flip: "(fst \<circ> (\<lambda>(k,b). (k,\<not>b)))=fst" by auto
  show ?case using Cons.IH[OF Cons.prems(1) v] Cons.IH[OF hm w] disj by (simp add: signed_indices.simps flip)
qed

lemma binet_local_floor:
  assumes pos: "0<k" shows "1-(2/5::real)^k \<le> (if neg then inverse (binet_error k) else binet_error k)"
proof -
  let ?x="(golden_conjugate/golden_root)^k" and ?r="(2/5::real)^k"
  have sum: "golden_root+golden_conjugate=1" by (simp add: golden_root_def golden_conjugate_def field_simps)
  have rp: "0<golden_root" using golden_bounds(1) by (simp add: field_simps; linarith)
  have lim: "abs (golden_conjugate/golden_root)\<le>2/5"
    using golden_bounds(2) sum rp golden_bounds(3) by (simp add: abs_divide abs_of_neg field_simps; linarith)
  have abs: "abs ?x\<le>?r" unfolding power_abs by (rule power_mono[OF lim]; simp)
  have lo: "-?r\<le>?x" and hi: "?x\<le>?r" using abs by linarith+
  have small: "?r<1" using pos by (simp add: power_less_one_iff)
  have p: "0<1-?x" using hi small by linarith
  have mult: "(1-?r)*(1-?x)\<le>(1-?r)*(1+?r)" by (rule mult_left_mono; use lo small in linarith)
  have id: "(1-?r)*(1+?r)=1-?r*?r" by (simp add: algebra_simps)
  have sq: "0\<le>?r*?r" by simp
  have bound: "(1-?r)*(1-?x)\<le>1" using mult id sq by linarith
  have inv: "1-?r\<le>1/(1-?x)" using p bound by (simp add: le_divide_eq)
  show ?thesis using inv hi by (cases neg; simp add: binet_error_def inverse_eq_divide)
qed

(* Bound the loss in a product by the sum of the individual losses. *)
lemma binet_list_floor:
  assumes pos: "\<And>k b. (k,b)\<in>set xs \<Longrightarrow> 0<k"
  shows "1-sum_list (map (\<lambda>i. (2/5::real)^i) (map fst xs)) \<le> signed_factors binet_error xs
    \<and> 0\<le>signed_factors binet_error xs"
using pos
proof (induction xs)
  case Nil show ?case by (simp add: signed_factors_def)
next
  case (Cons h xs)
  obtain k b where h: "h=(k,b)" by (cases h)
  have kp: "0<k" using Cons.prems h by auto
  let ?s="sum_list (map (\<lambda>i. (2/5::real)^i) (map fst xs))" and ?r="(2/5::real)^k"
  let ?v="if b then inverse (binet_error k) else binet_error k" and ?p="signed_factors binet_error xs"
  have floor: "1-?r\<le>?v" by (rule binet_local_floor[OF kp])
  have r: "0\<le>1-?r" by (simp add: power_le_one)
  have v: "0\<le>?v" using floor r by linarith
  have ih: "1-?s\<le>?p \<and> 0\<le>?p" by (rule Cons.IH; auto intro: Cons.prems)
  have sum: "0\<le>?s" by (rule sum_list_nonneg; auto)
  have "1-(?r+?s)\<le>(1-?r)*(1-?s)" using mult_nonneg_nonneg[OF _ sum, of ?r] by (simp add: algebra_simps; linarith)
  also have "\<dots>\<le>(1-?r)*?p" by (rule mult_left_mono; use ih r in auto)
  also have "\<dots>\<le>?v*?p" by (rule mult_right_mono[OF floor]; use ih in auto)
  finally have result: "1-(?r+?s)\<le>?v*?p" .
  have "0\<le>?v*?p" by (rule mult_nonneg_nonneg[OF v]; use ih in auto)
  with result show ?case by (simp add: signed_factors_def h)
qed

lemma fib_lcm_factor_growth:
  assumes big: "1<n" shows "golden_root^(euler_totient n)/3\<le>real (lcm_factor fib n)"
proof -
  let ?ps="index_prime_list n" and ?xs="signed_indices (index_prime_list n) n" and ?r="2/5::real"
  have hn: "0<n" using big by simp
  have valid: "prime_list_at ?ps n" unfolding prime_list_at_def using index_prime_list_spec[OF hn] by (auto simp: index_prime_list_def)
  have between: "0<k \<and> k\<le>n" if "(k,b)\<in>set ?xs" for k b
    using signed_indices_spec[OF hn valid that] dvd_imp_le[OF _ hn] by blast
  have subset: "set (map fst ?xs) \<subseteq> {1..n}" using between by force
  have sum: "sum_list (map (\<lambda>i. ?r^i) (map fst ?xs))= (\<Sum>i\<in>set (map fst ?xs). ?r^i)"
    using sum.distinct_set_conv_list[OF signed_indices_distinct[OF hn valid], of "\<lambda>i. ?r^i"] by simp
  have geom: "(\<Sum>i=1..t. ?r^i)=(2/3)*(1-?r^t)" for t
    by (induction t) (simp_all add: algebra_simps)
  have upper: "(\<Sum>i\<in>set (map fst ?xs). ?r^i)\<le>(\<Sum>i=1..n. ?r^i)" by (rule sum_mono2[OF _ subset]; simp)
  have local: "1-sum_list (map (\<lambda>i. ?r^i) (map fst ?xs))\<le>signed_factors binet_error ?xs" using binet_list_floor[of ?xs] between by blast
  have pos: "0\<le>?r^n" by simp
  have coeff: "(2/3::real)*(1-x)\<le>2/3" if "0\<le>x" for x using that by (simp add: field_simps)
  have whole: "(\<Sum>i=1..n. ?r^i)\<le>2/3" by (simp only: geom; rule coeff[OF pos])
  have budget: "sum_list (map (\<lambda>i. ?r^i) (map fst ?xs))\<le>2/3" using sum upper whole by linarith
  have floor: "1/3\<le>signed_factors binet_error ?xs" using budget local by (simp add: field_simps; linarith)
  have power: "0\<le>golden_root^(euler_totient n)" by (rule zero_le_power; use golden_bounds(1) in auto)
  show ?thesis using mult_left_mono[OF floor power] by (simp only: fib_lcm_factor_binet[OF big]; simp)
qed

lemma fib_lcm_factor_gt_double:
  assumes hn: "256<n" shows "2*n<lcm_factor fib n"
proof -
  let ?k="euler_totient n"
  have thresh: "6*real n*(2::real)^?k < 3^?k" using of_nat_less_iff[where 'a=real, THEN iffD2, OF totient_exponential_threshold[OF hn]] by simp
  have "2*real n<(3/2::real)^?k/3" using thresh by (simp add: power_divide field_simps)
  also have "\<dots>\<le>golden_root^?k/3" using power_mono[of "3/2" golden_root ?k] golden_bounds(1) by simp
  also have "\<dots>\<le>real (lcm_factor fib n)" by (rule fib_lcm_factor_growth; use hn in arith)
  finally show ?thesis by linarith
qed

lemma fibonacci_carmichael:
  assumes hn: "12<n" shows "\<exists>p. term_prime p \<and> first_zero_index p n"
proof (cases "n\<le>256")
  case True show ?thesis using primitive_divisors_through_256[of n] hn True by auto
next
  case False then have large: "256<n" by simp
  have miss: "\<not> lcm_factor fib n dvd 2*n" using fib_lcm_factor_gt_double[OF large] dvd_imp_le[of "2*n" "lcm_factor fib n"] hn by auto
  show ?thesis by (rule fib_lcm_factor_certificate[OF _ miss]; use hn in arith)
qed

lemma fibonacci_primitive_iff:
  assumes hn: "0<n"
  shows "(\<exists>p. term_prime p \<and> first_zero_index p n) \<longleftrightarrow> n\<noteq>1 \<and> n\<noteq>2 \<and> n\<noteq>6 \<and> n\<noteq>12"
  using primitive_divisors_through_256[OF hn] fibonacci_carmichael[of n] by (cases "n\<le>256"; auto)

lemma primitive_sieve_exceptions:
  assumes hn: "0<n" and cuts: "prime_cuts n ks"
  shows "fib_sieve ks (fib n)=1 \<longleftrightarrow> n=1 \<or> n=2 \<or> n=6 \<or> n=12"
  by (simp only: proper_divisor_sieve_agrees[OF hn cuts, symmetric]; use proper_divisor_sieve_detects[OF hn] fibonacci_primitive_iff[OF hn] in blast)

lemma lucas_primitive_iff:
  assumes hn: "0<n" shows "(\<exists>p. term_prime p \<and> first_lucas_index p n) \<longleftrightarrow> n\<noteq>1 \<and> n\<noteq>3 \<and> n\<noteq>6"
  using lucas_primitive_rank[OF _ hn] fibonacci_primitive_iff[of "2*n"] hn by (auto; presburger)

lemma lucas_positive_primitive_iff:
  assumes hn: "0<n" shows "(\<exists>p. term_prime p \<and> first_positive_lucas_index p n) \<longleftrightarrow> n\<noteq>1 \<and> n\<noteq>6"
proof -
  have two: "term_prime 2" by (rule term_prime_check; code_simp)
  have ex: "(\<exists>p. term_prime p \<and> first_positive_lucas_index p n) \<longleftrightarrow> (\<exists>p. term_prime p \<and> first_zero_index p (2*n)) \<or> n=3"
    using lucas_positive_primitive_rank[OF _ hn] two by blast
  have pos: "0<2*n" using hn by simp
  show ?thesis by (simp only: ex fibonacci_primitive_iff[OF pos]; presburger)
qed

fun fib_list_lcm :: "nat list \<Rightarrow> nat" where
  "fib_list_lcm [] = 1"
| "fib_list_lcm (m#ms) = lcm (fib m) (fib_list_lcm ms)"

lemma fib_prime_power_rank_iff:
  "(\<exists>p e. term_prime p \<and> first_zero_index (p^Suc e) n) \<longleftrightarrow> 3\<le>n"
proof
  assume "\<exists>p e. term_prime p \<and> first_zero_index (p^Suc e) n"
  then obtain p e where pr: "term_prime p" and h: "first_zero_index (p^Suc e) n" by blast
  have pos: "0<n" and hit: "p^Suc e dvd fib n" using h unfolding first_zero_index_def by auto
  have big: "1<p^Suc e" by (rule one_less_power; insert pr; auto simp: term_prime_def)
  show "3\<le>n" using pos hit big by (cases "n=1"; cases "n=2"; auto simp: numeral_eq_Suc; arith)
next
  assume hn: "3\<le>n"
  have two: "term_prime 2" by (rule term_prime_check; code_simp)
  have six: "first_zero_index (2^Suc 2) 6" using two_power_rank[of 2] by simp
  have twelve: "first_zero_index (2^Suc 3) 12" using two_power_rank[of 3] by simp
  consider "n=6" | "n=12" | "n\<noteq>6" "n\<noteq>12" by blast
  then show "\<exists>p e. term_prime p \<and> first_zero_index (p^Suc e) n"
  proof cases
    case 1 then show ?thesis using six two by blast
  next
    case 2 then show ?thesis using twelve two by blast
  next
    case 3
    obtain p where pp: "term_prime p" and rank: "first_zero_index p n" using fibonacci_primitive_iff[of n] hn 3 by auto
    have "first_zero_index (p^Suc 0) n" using rank by simp
    with pp show ?thesis by blast
  qed
qed

lemma cover_power_lcm:
  assumes pr: "term_prime p" shows "p^e dvd lcm a b \<longleftrightarrow> p^e dvd a \<or> p^e dvd b"
proof (cases "a=0 \<or> b=0")
  case True then show ?thesis by auto
next
  case False then have pos: "0<a" "0<b" "0<lcm a b" by (auto simp: lcm_pos_nat)
  have big: "1<p" using pr unfolding term_prime_def by simp
  show ?thesis by (simp only: valuation_test[OF big pos(1)] valuation_test[OF big pos(2)]
    valuation_test[OF big pos(3)] prefix_val_lcm[OF pr pos(1,2)] le_max_iff_disj)
qed

lemma cover_power_list:
  assumes pr: "term_prime p"
  shows "p^Suc e dvd fib_list_lcm ms \<longleftrightarrow> (\<exists>m\<in>set ms. p^Suc e dvd fib m)"
proof -
  have big: "1<p^Suc e" by (rule one_less_power; insert pr; auto simp: term_prime_def)
  show ?thesis
  proof (induction ms)
    case Nil then show ?case using pr unfolding term_prime_def by auto
  next
    case (Cons m ms)
    show ?case by (simp only: fib_list_lcm.simps cover_power_lcm[OF pr] Cons.IH list.set; blast)
  qed
qed

lemma cover_member: "m\<in>set ms \<Longrightarrow> fib m dvd fib_list_lcm ms"
  by (induction ms) (auto intro: dvd_lcmI1 dvd_lcmI2)

lemma cover_zero: "fib_list_lcm ms=0 \<longleftrightarrow> 0\<in>set ms"
proof -
  have z: "fib k=0 \<longleftrightarrow> k=0" for k using dyadic_fib_positive[of k] by (cases k; auto)
  show ?thesis
  proof (induction ms)
    case Nil show ?case by simp
  next
    case (Cons m ms)
    show ?case by (simp only: fib_list_lcm.simps lcm_eq_0_iff z Cons.IH list.set; auto)
  qed
qed

lemma fib_dvd_list_lcm:
  "fib n dvd fib_list_lcm ms \<longleftrightarrow> n=1 \<or> n=2 \<or> (\<exists>m\<in>set ms. n dvd m)"
proof
  assume hit: "fib n dvd fib_list_lcm ms"
  consider "n=0" | "n=1 \<or> n=2" | "3\<le>n" by arith
  then show "n=1 \<or> n=2 \<or> (\<exists>m\<in>set ms. n dvd m)"
  proof cases
    case 1 then show ?thesis using hit cover_zero[of ms] by auto
  next
    case 2 then show ?thesis by auto
  next
    case 3
    obtain p e where pr: "term_prime p" and rank: "first_zero_index (p^Suc e) n" using fib_prime_power_rank_iff[of n] 3 by blast
    have "p^Suc e dvd fib_list_lcm ms" using hit rank unfolding first_zero_index_def by (meson dvd_trans)
    then show ?thesis using cover_power_list[OF pr, of e ms] fib_rank_test[OF rank] by blast
  qed
next
  assume "n=1 \<or> n=2 \<or> (\<exists>m\<in>set ms. n dvd m)"
  then show "fib n dvd fib_list_lcm ms" using cover_member fib_dvd_of_index by (auto simp: numeral_eq_Suc; meson dvd_trans)
qed

lemma fib_list_lcm_dvd_iff:
  "fib_list_lcm xs dvd fib_list_lcm ys \<longleftrightarrow> (\<forall>n\<in>set xs. n=1 \<or> n=2 \<or> (\<exists>m\<in>set ys. n dvd m))"
proof (induction xs)
  case Nil show ?case by simp
next
  case (Cons n xs)
  show ?case by (simp only: fib_list_lcm.simps lcm_least_iff fib_dvd_list_lcm Cons.IH list.set; blast)
qed

lemma fib_list_lcm_redundant:
  "fib_list_lcm (n#ms)=fib_list_lcm ms \<longleftrightarrow> n=1 \<or> n=2 \<or> (\<exists>m\<in>set ms. n dvd m)"
  by (simp only: fib_list_lcm.simps lcm_proj2_iff_nat fib_dvd_list_lcm)

lemma cover_prefix: "prefix_lcm fib n=fib_list_lcm [1..<Suc n]"
proof -
  have append: "fib_list_lcm (xs@ys)=lcm (fib_list_lcm xs) (fib_list_lcm ys)" for xs ys
    by (induction xs) (simp_all add: lcm.assoc)
  show ?thesis by (induction n) (simp_all add: append)
qed

lemma fib_prefix_lcm_strict: "prefix_lcm fib n<prefix_lcm fib (Suc n) \<longleftrightarrow> 2\<le>n"
proof -
  have none: "\<not>(\<exists>m\<in>set [1..<Suc n]. Suc n dvd m)" by (auto dest: dvd_imp_le)
  have miss: "fib (Suc n) dvd prefix_lcm fib n \<longleftrightarrow> n<2"
    by (simp only: cover_prefix fib_dvd_list_lcm; use none in arith)
  have pos: "0<prefix_lcm fib (Suc n)" by (rule prefix_lcm_pos[OF dyadic_fib_positive])
  have le: "prefix_lcm fib n\<le>prefix_lcm fib (Suc n)" by (rule dvd_imp_le[OF _ pos]; simp)
  have eq: "prefix_lcm fib (Suc n)=prefix_lcm fib n \<longleftrightarrow> n<2" using miss by (simp only: prefix_lcm.simps lcm_proj1_iff_nat)
  with le show ?thesis by arith
qed

definition reduced_fib_indices :: "nat list \<Rightarrow> bool" where
  "reduced_fib_indices xs \<longleftrightarrow> (\<forall>x\<in>set xs. x\<noteq>1 \<and> x\<noteq>2 \<and> (\<forall>z\<in>set xs. x dvd z \<longrightarrow> x=z))"

lemma fib_list_lcm_antichain_unique:
  assumes "reduced_fib_indices xs" "reduced_fib_indices ys"
  shows "fib_list_lcm xs=fib_list_lcm ys \<longleftrightarrow> set xs=set ys"
proof -
  have incl: "set a \<subseteq> set b" if ra: "reduced_fib_indices a" and rb: "reduced_fib_indices b"
    and ab: "fib_list_lcm a dvd fib_list_lcm b" and ba: "fib_list_lcm b dvd fib_list_lcm a" for a b
  proof
    fix x assume xm: "x\<in>set a"
    obtain y where ym: "y\<in>set b" and xy: "x dvd y"
      using xm ra ab unfolding reduced_fib_indices_def fib_list_lcm_dvd_iff by blast
    obtain z where zm: "z\<in>set a" and yz: "y dvd z"
      using ym rb ba unfolding reduced_fib_indices_def fib_list_lcm_dvd_iff by blast
    have "x=z" using ra xm zm dvd_trans[OF xy yz] unfolding reduced_fib_indices_def by blast
    hence "x=y" using xy yz by (simp add: dvd_antisym)
    thus "x\<in>set b" using ym by simp
  qed
  show ?thesis
  proof
    assume eq: "fib_list_lcm xs=fib_list_lcm ys"
    show "set xs=set ys" using incl[OF assms] incl[OF assms(2,1)] eq by auto
  next
    assume eq: "set xs=set ys"
    show "fib_list_lcm xs=fib_list_lcm ys" by (rule dvd_antisym; unfold fib_list_lcm_dvd_iff; use eq dvd_refl in blast)
  qed
qed

definition sampled_first :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sampled_first d s n \<longleftrightarrow> 0<n \<and> d dvd fib (s*n) \<and> (\<forall>k. 0<k \<longrightarrow> d dvd fib (s*k) \<longrightarrow> n\<le>k)"

lemma sampled_rank_hits:
  assumes first: "first_zero_index d r" and hs: "0<s" and eq: "s*t=lcm s r"
  shows "d dvd fib (s*k) \<longleftrightarrow> t dvd k"
proof -
  have "r dvd s*k \<longleftrightarrow> lcm s r dvd s*k" by simp
  also have "lcm s r dvd s*k \<longleftrightarrow> t dvd k" using hs by (simp add: eq[symmetric])
  finally show ?thesis using fib_rank_test[OF first, of "s*k"] by blast
qed

lemma sampled_rank_lcm:
  assumes first: "first_zero_index d r" and hs: "0<s"
  shows "sampled_first d s n \<longleftrightarrow> s*n=lcm s r"
proof -
  have "s dvd lcm s r" by simp
  then obtain t where eq: "s*t=lcm s r" unfolding dvd_def by metis
  have rp: "0<r" using first by (simp add: first_zero_index_def)
  have pos: "0<t" using eq hs rp by (cases t; auto)
  have hits: "\<And>k. d dvd fib (s*k) \<longleftrightarrow> t dvd k" by (rule sampled_rank_hits[OF first hs eq])
  show ?thesis
  proof
    assume sample: "sampled_first d s n"
    have "t dvd n" "0<n" using sample hits[of n] unfolding sampled_first_def by auto
    then have "t\<le>n" by (meson dvd_imp_le)
    moreover have "n\<le>t" using sample hits[of t] pos unfolding sampled_first_def by auto
    ultimately show "s*n=lcm s r" using eq by simp
  next
    assume "s*n=lcm s r"
    then have "s*n=s*t" using eq by simp
    then have "n=t" using hs by simp
    thus "sampled_first d s n" unfolding sampled_first_def hits using pos by (auto intro: dvd_imp_le)
  qed
qed

lemma sampled_primitive_ranks:
  assumes hs: "0<s" and hn: "0<n"
  shows "(\<exists>p. term_prime p \<and> sampled_first p s n) \<longleftrightarrow>
    (\<exists>r\<in>{1..s*n}. r\<noteq>1 \<and> r\<noteq>2 \<and> r\<noteq>6 \<and> r\<noteq>12 \<and> s*n=lcm s r)"
proof
  assume "\<exists>p. term_prime p \<and> sampled_first p s n"
  then obtain p where pp: "term_prime p" and sample: "sampled_first p s n" by blast
  let ?P="\<lambda>r. 0<r \<and> p dvd fib r"
  let ?r="Least ?P"
  have hit: "?P (s*n)" using hs hn sample by (simp add: sampled_first_def)
  have pick: "?P ?r" by (rule LeastI[where P="?P" and k="s*n", OF hit])
  have first: "first_zero_index p ?r" unfolding first_zero_index_def using pick Least_le[where P="?P"] by blast
  have allowed: "?r\<noteq>1 \<and> ?r\<noteq>2 \<and> ?r\<noteq>6 \<and> ?r\<noteq>12" by (rule iffD1[OF fibonacci_primitive_iff[OF conjunct1[OF pick]]]; use pp first in blast)
  have bound: "?r\<le>s*n" by (rule Least_le[where P="?P" and k="s*n", OF hit])
  show "\<exists>r\<in>{1..s*n}. r\<noteq>1 \<and> r\<noteq>2 \<and> r\<noteq>6 \<and> r\<noteq>12 \<and> s*n=lcm s r"
    using allowed bound pick sampled_rank_lcm[OF first hs, of n] sample by (intro bexI[of _ ?r]; auto)
next
  assume "\<exists>r\<in>{1..s*n}. r\<noteq>1 \<and> r\<noteq>2 \<and> r\<noteq>6 \<and> r\<noteq>12 \<and> s*n=lcm s r"
  then obtain r where mem: "r\<in>{1..s*n}" and hr: "r\<noteq>1" "r\<noteq>2" "r\<noteq>6" "r\<noteq>12" "s*n=lcm s r" by blast
  have rp: "0<r" using mem by simp
  obtain p where "term_prime p" "first_zero_index p r" using iffD2[OF fibonacci_primitive_iff[OF rp]] hr(1-4) by blast
  thus "\<exists>p. term_prime p \<and> sampled_first p s n" using sampled_rank_lcm[of p r s n] hs hr(5) by blast
qed

lemma sampled_primitive_iff:
  assumes hs: "0<s" and hn: "0<n"
  shows "(\<exists>p. term_prime p \<and> sampled_first p s n) \<longleftrightarrow>
    (s\<noteq>1 \<or> (n\<noteq>1 \<and> n\<noteq>2 \<and> n\<noteq>6 \<and> n\<noteq>12)) \<and> (s\<noteq>2 \<or> (n\<noteq>1 \<and> n\<noteq>6)) \<and> (s\<noteq>3 \<or> n\<noteq>2)"
proof (cases "s*n\<le>12")
  case True
  have le: "s\<le>s*n" "n\<le>s*n" by (rule dvd_imp_le; simp add: hs hn)+
  have table: "list_all (\<lambda>a. list_all (\<lambda>b. if a*b>12 then True else
    ((list_ex (\<lambda>r. r\<noteq>1 \<and> r\<noteq>2 \<and> r\<noteq>6 \<and> r\<noteq>12 \<and> a*b=lcm a r) [1..<Suc (a*b)]) \<longleftrightarrow>
    (a\<noteq>1 \<or> (b\<noteq>1 \<and> b\<noteq>2 \<and> b\<noteq>6 \<and> b\<noteq>12)) \<and> (a\<noteq>2 \<or> (b\<noteq>1 \<and> b\<noteq>6)) \<and> (a\<noteq>3 \<or> b\<noteq>2))) [1..<13]) [1..<13::nat]"
    by code_simp
  have mem: "s\<in>set [1..<13]" "n\<in>set [1..<13]" using hs hn True le by (simp only: set_upt atLeastLessThan_iff; linarith)+
  have range: "set [1..<Suc (s*n)]={1..s*n}" by (simp only: set_upt atLeastLessThanSuc_atLeastAtMost)
  note rows = table[unfolded list_all_iff list_ex_iff]
  have ng: "\<not>12<s*n" using True by simp
  show ?thesis using bspec[OF bspec[OF rows mem(1)] mem(2)]
    by (simp only: sampled_primitive_ranks[OF hs hn] ng if_False range)
next
  case False
  have witness: "s*n\<in>{1..s*n}" "s*n\<noteq>1" "s*n\<noteq>2" "s*n\<noteq>6" "s*n\<noteq>12" "s*n=lcm s (s*n)"
    using False hs hn by auto
  have good: "(s\<noteq>1 \<or> (n\<noteq>1 \<and> n\<noteq>2 \<and> n\<noteq>6 \<and> n\<noteq>12)) \<and> (s\<noteq>2 \<or> (n\<noteq>1 \<and> n\<noteq>6)) \<and> (s\<noteq>3 \<or> n\<noteq>2)"
    using False hs hn by auto
  show ?thesis unfolding sampled_primitive_ranks[OF hs hn] using good witness by blast
qed

definition sampled_sieve :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "sampled_sieve a n ks=fib_sieve (map (\<lambda>k. a*k) ks) (fib (a*n))"

lemma sampled_shared_divisor:
  "d dvd fib (a*gcd m n) \<longleftrightarrow> (d dvd fib (a*m) \<and> d dvd fib (a*n))"
  by (simp only: gcd_mult_distrib_nat fib_shared_divisor)

lemma sampled_rank_cofactor:
  assumes hn: "0<n"
  shows "sampled_first d a n \<longleftrightarrow> d dvd fib (a*n) \<and> (\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> \<not>d dvd fib (a*k))"
proof
  assume first: "sampled_first d a n"
  have miss: "\<not>d dvd fib (a*k)" if pr: "term_prime q" and eq: "n=k*q" for k q
  proof -
    have hk: "0<k" using hn eq by (cases k) auto
    have gt: "1<q" using pr unfolding term_prime_def by blast
    have "k*1<k*q" using hk gt by simp
    with first eq hk show ?thesis unfolding sampled_first_def by (metis mult.right_neutral not_le)
  qed
  with first show "d dvd fib (a*n) \<and> (\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> \<not>d dvd fib (a*k))" unfolding sampled_first_def by blast
next
  assume rhs: "d dvd fib (a*n) \<and> (\<forall>k q. term_prime q \<longrightarrow> n=k*q \<longrightarrow> \<not>d dvd fib (a*k))"
  have least: "n\<le>m" if hm: "0<m" and other: "d dvd fib (a*m)" for m
  proof (rule ccontr)
    assume early: "\<not>n\<le>m"
    let ?g="gcd n m"
    have small: "?g<n" using dvd_imp_le[OF gcd_dvd2 hm, of n] early by arith
    obtain s where eq: "n=?g*s" using gcd_dvd1[of n m] by (elim dvdE)
    have gt: "1<s" using eq small by (cases "s=0"; cases "s=1"; simp_all; arith)
    obtain q w where pr: "term_prime q" and fac: "s=q*w" using term_has_prime[OF gt] by (meson dvdE)
    have nk: "n=(?g*w)*q" using eq fac by (metis mult.assoc mult.commute)
    have shared: "d dvd fib (a*?g)" using rhs other sampled_shared_divisor[of d a n m] by blast
    have "fib (a*?g) dvd fib (a*(?g*w))" by (rule fib_dvd_of_index; simp add: mult.assoc[symmetric])
    with rhs pr nk shared show False by (meson dvd_trans)
  qed
  with hn rhs show "sampled_first d a n" unfolding sampled_first_def by blast
qed

lemma sampled_sieve_divisors:
  assumes ha: "0<a" and hn: "0<n" and cuts: "prime_cuts n ks"
  shows "d dvd sampled_sieve a n ks \<longleftrightarrow> d dvd fib (a*n) \<and> (\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime d (fib (a*j)))"
proof -
  have pos: "0<a*n" using ha hn by simp
  have sieve: "d dvd sampled_sieve a n ks \<longleftrightarrow> d dvd fib (a*n) \<and> (\<forall>k\<in>set ks. coprime d (fib (a*k)))"
    unfolding sampled_sieve_def fib_sieve_divisors[OF dyadic_fib_positive[OF pos]] by simp
  show ?thesis unfolding sieve
proof
  assume h: "d dvd fib (a*n) \<and> (\<forall>k\<in>set ks. coprime d (fib (a*k)))"
  have clean: "coprime d (fib (a*j))" if hj: "0<j" "j<n" for j
  proof (rule ccontr)
    let ?g="gcd d (fib (a*j))"
    assume bad: "\<not>coprime d (fib (a*j))"
    have "0<?g" using dyadic_fib_positive[of "a*j"] ha hj(1) by simp
    then have "1<?g" using bad unfolding coprime_iff_gcd_eq_1 by arith
    then obtain p where pp: "term_prime p" and pg: "p dvd ?g" using term_has_prime by blast
    have pd: "p dvd d" and pj: "p dvd fib (a*j)" using pg by (meson dvd_trans gcd_dvd1 gcd_dvd2)+
    have miss: "\<not>p dvd fib (a*k)" if "term_prime q" "n=k*q" for k q
    proof
      assume hit: "p dvd fib (a*k)"
      have "k\<in>set ks" using that cuts unfolding prime_cuts_def by blast
      then have "gcd d (fib (a*k))=1" using h by (simp add: coprime_iff_gcd_eq_1)
      then have "p dvd 1" using gcd_greatest[OF pd hit] by simp
      with pp show False by (simp add: term_prime_def)
    qed
    have "sampled_first p a n" using sampled_rank_cofactor[OF hn, of p a] miss pd h dvd_trans by blast
    then have "n\<le>j" using hj(1) pj unfolding sampled_first_def by blast
    with hj show False by arith
  qed
  with h show "d dvd fib (a*n) \<and> (\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime d (fib (a*j)))" by blast
next
  assume h: "d dvd fib (a*n) \<and> (\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime d (fib (a*j)))"
  have "coprime d (fib (a*k))" if mem: "k\<in>set ks" for k
  proof -
    have criterion: "k\<in>set ks \<longleftrightarrow> (\<exists>q. term_prime q \<and> n=k*q)"
      by (rule spec[OF cuts[unfolded prime_cuts_def]])
    obtain q where pq: "term_prime q" and eq: "n=k*q" using iffD1[OF criterion mem] by blast
    have kp: "0<k" using eq hn by (cases k; auto)
    have "1<q" using pq unfolding term_prime_def by blast
    then have "k*1<k*q" using kp by (rule mult_strict_left_mono)
    then have "k<n" using eq by simp
    with h kp show ?thesis by blast
  qed
  with h show "d dvd fib (a*n) \<and> (\<forall>k\<in>set ks. coprime d (fib (a*k)))" by blast
qed
qed

lemma sampled_sieve_prime_powers:
  assumes ha: "0<a" and hn: "0<n" and cuts: "prime_cuts n ks" and pp: "term_prime p"
  shows "p^Suc e dvd sampled_sieve a n ks \<longleftrightarrow> p^Suc e dvd fib (a*n) \<and> sampled_first p a n"
proof -
  have base: "p dvd p^Suc e" by simp
  have equivalence: "(\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime (p^Suc e) (fib (a*j))) \<longleftrightarrow> sampled_first p a n" if full: "p^Suc e dvd fib (a*n)"
  proof
    assume clean: "\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime (p^Suc e) (fib (a*j))"
    have "n\<le>j" if hj: "0<j" and hit: "p dvd fib (a*j)" for j
    proof (rule ccontr)
      assume "\<not>n\<le>j"
      then have "gcd (p^Suc e) (fib (a*j))=1" using hj clean by (auto simp: coprime_iff_gcd_eq_1)
      then have "p dvd 1" using gcd_greatest[OF base hit] by simp
      with pp show False by (simp add: term_prime_def)
    qed
    with base full hn show "sampled_first p a n" unfolding sampled_first_def by (meson dvd_trans)
  next
    assume first: "sampled_first p a n"
    have "coprime (p^Suc e) (fib (a*j))" if "0<j" "j<n" for j
    proof -
      have anti: "\<not>n\<le>j" using that by arith
      have miss: "\<not>p dvd fib (a*j)" using first that anti unfolding sampled_first_def by blast
      have "gcd p (fib (a*j))=1" using pp gcd_dvd1[of p "fib (a*j)"] gcd_dvd2[of p "fib (a*j)"] miss
        unfolding term_prime_def by metis
      then have "coprime p (fib (a*j))" by (rule coprime_iff_gcd_eq_1[THEN iffD2])
      then show ?thesis by simp
    qed
    then show "\<forall>j. 0<j \<longrightarrow> j<n \<longrightarrow> coprime (p^Suc e) (fib (a*j))" by blast
  qed
  show ?thesis using sampled_sieve_divisors[OF ha hn cuts, of "p^Suc e"] equivalence by blast
qed

lemma sampled_no_prime_unit:
  assumes ha: "0<a" and hn: "0<n" and cuts: "prime_cuts n ks"
  shows "sampled_sieve a n ks=1 \<longleftrightarrow> \<not>(\<exists>p. term_prime p \<and> sampled_first p a n)"
proof -
  let ?r="sampled_sieve a n ks"
  have test: "p dvd ?r \<longleftrightarrow> sampled_first p a n" if "term_prime p" for p
    using sampled_sieve_prime_powers[OF ha hn cuts that, of 0] unfolding sampled_first_def by auto
  have pos: "0<?r" using sampled_sieve_divisors[OF ha hn cuts, of 0] dyadic_fib_positive[of "a*n"] ha hn by (cases "?r"; auto)
  have "\<exists>p. term_prime p \<and> sampled_first p a n" if "?r\<noteq>1"
  proof -
    have "1<?r" using pos that by arith
    then show ?thesis using term_has_prime[of ?r] test by blast
  qed
  moreover have "\<not>(\<exists>p. term_prime p \<and> sampled_first p a n)" if "?r=1" using test that by (auto simp: term_prime_def)
  ultimately show ?thesis by blast
qed

lemma sampled_sieve_unit_iff:
  assumes ha: "0<a" and hn: "0<n" and cuts: "prime_cuts n ks"
  shows "sampled_sieve a n ks=1 \<longleftrightarrow>
    (a=1 \<and> (n=1 \<or> n=2 \<or> n=6 \<or> n=12)) \<or> (a=2 \<and> (n=1 \<or> n=6)) \<or> (a=3 \<and> n=2)"
  by (simp only: sampled_no_prime_unit[OF ha hn cuts] sampled_primitive_iff[OF ha hn]; blast)

lemma sampled_sieve_stride_multiple:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n"
      and fine: "prime_cuts (b*n) xs" and coarse: "prime_cuts n ys"
  shows "sampled_sieve a (b*n) xs dvd sampled_sieve (a*b) n ys"
proof -
  let ?d="sampled_sieve a (b*n) xs"
  have bn: "0<b*n" and ab: "0<a*b" using ha hb hn by simp_all
  have full: "?d dvd fib (a*(b*n))" and clean: "\<And>j. 0<j \<Longrightarrow> j<b*n \<Longrightarrow> coprime ?d (fib (a*j))"
    using iffD1[OF sampled_sieve_divisors[OF ha bn fine] dvd_refl[of ?d]] by blast+
  have "coprime ?d (fib ((a*b)*j))" if "0<j" "j<n" for j
    using clean[of "b*j"] that hb by (simp add: mult.assoc)
  thus ?thesis using full unfolding sampled_sieve_divisors[OF ab hn coarse] by (simp add: mult.assoc)
qed
lemma sampled_sieve_cofactors:
  assumes ha: "0<a" and hn: "0<n" and cuts: "prime_cuts n ks"
  shows "d dvd sampled_sieve a n ks \<longleftrightarrow> d dvd fib (a*n) \<and>
    (\<forall>q. term_prime q \<longrightarrow> q dvd n \<longrightarrow> coprime d (fib (a*n div q)))"
proof -
  have pos: "0<a*n" using ha hn by simp
  have sieve: "d dvd sampled_sieve a n ks \<longleftrightarrow> d dvd fib (a*n) \<and> (\<forall>k\<in>set ks. coprime d (fib (a*k)))"
    unfolding sampled_sieve_def fib_sieve_divisors[OF dyadic_fib_positive[OF pos]] by simp
  have index: "a*n div q=a*k" if pr: "term_prime q" and eq: "n=k*q" for q k
    using pr unfolding eq term_prime_def by (simp add: mult.assoc[symmetric])
  have cuts_at: "\<And>k. k\<in>set ks \<longleftrightarrow> (\<exists>q. term_prime q \<and> n=k*q)"
    using cuts unfolding prime_cuts_def by blast
  show ?thesis unfolding sieve using cuts_at index by (metis dvdE dvd_triv_right mult.commute)
qed

lemma sampled_sieve_same_support:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m"
    and cx: "prime_cuts n xs" and cy: "prime_cuts m ys" and target: "a*n=b*m"
    and support: "\<And>q. term_prime q \<Longrightarrow> (q dvd n \<longleftrightarrow> q dvd m)"
  shows "sampled_sieve a n xs=sampled_sieve b m ys"
proof -
  have test: "d dvd sampled_sieve a n xs \<longleftrightarrow> d dvd sampled_sieve b m ys" for d
    unfolding sampled_sieve_cofactors[OF ha hn cx] sampled_sieve_cofactors[OF hb hm cy] target using support by blast
  show ?thesis by (rule dvd_antisym; use test dvd_refl in blast)
qed

lemma sampled_sieve_gcd:
  assumes ha: "0<a" and hb: "0<b" and hc: "0<c" and hn: "0<n" and hm: "0<m"
    and cx: "prime_cuts n xs" and cy: "prime_cuts m ys" and cz: "prime_cuts (lcm n m) zs"
    and same: "a*n=b*m" and target: "a*n=c*lcm n m"
  shows "gcd (sampled_sieve a n xs) (sampled_sieve b m ys)=sampled_sieve c (lcm n m) zs"
proof -
  have pos: "0<lcm n m" using hn hm by (simp add: lcm_pos_nat)
  have support: "q dvd lcm n m \<longleftrightarrow> q dvd n \<or> q dvd m" if pp: "term_prime q" for q
    using cover_power_lcm[OF pp, of 1 n m] by simp
  have test: "d dvd gcd (sampled_sieve a n xs) (sampled_sieve b m ys) \<longleftrightarrow> d dvd sampled_sieve c (lcm n m) zs" for d
    unfolding gcd_greatest_iff sampled_sieve_cofactors[OF ha hn cx] sampled_sieve_cofactors[OF hb hm cy]
      sampled_sieve_cofactors[OF hc pos cz] same[symmetric] target[symmetric] using support by blast
  show ?thesis by (rule dvd_antisym; use test dvd_refl in blast)
qed

definition fib_rank_basis :: "nat \<Rightarrow> nat list" where
 "fib_rank_basis h = (if h=1 \<or> h=2 then [] else if h=6 then [3] else if h=12 then [3,4] else [h])"

lemma fib_rank_basis_witnesses:
  assumes hh: "0<h" and mem: "r\<in>set (fib_rank_basis h)"
  shows "r dvd h \<and> (\<exists>p. term_prime p \<and> first_zero_index p r)"
proof -
  have props: "r dvd h \<and> 0<r \<and> r\<noteq>1 \<and> r\<noteq>2 \<and> r\<noteq>6 \<and> r\<noteq>12"
    using hh mem by (auto simp: fib_rank_basis_def split: if_splits)
  then show ?thesis using fibonacci_primitive_iff[of r] by blast
qed

lemma fib_rank_basis_coprime:
  "coprime d (fib h) \<longleftrightarrow> (\<forall>r\<in>set (fib_rank_basis h). coprime d (fib r))"
proof -
  have vals: "fib 1=1" "fib 2=1" "fib 6=fib 3^3" "fib 12=fib 3^4*fib 4^2" by code_simp+
  have c2: "coprime d (fib 2)" by (simp only: vals; simp)
  have c6: "coprime d (fib 6) = coprime d (fib 3)" by (simp only: vals; simp)
  have c12: "coprime d (fib 12) = (coprime d (fib 3) \<and> coprime d (fib 4))" by (simp only: vals; simp add: coprime_mult_right_iff)
  show ?thesis using c2 c6 c12
    by (cases "h=1"; cases "h=2"; cases "h=6"; cases "h=12";
        simp_all add: fib_rank_basis_def vals coprime_mult_right_iff coprime_power_right_iff)
qed

lemma sampled_sieve_rank_cut:
  assumes ha: "0<a" and hn: "0<n" and cx: "prime_cuts n xs" and dv: "h dvd a*n"
      and witness: "\<exists>p. term_prime p \<and> first_zero_index p h"
  shows "coprime (sampled_sieve a n xs) (fib h) \<longleftrightarrow> lcm a h\<noteq>a*n"
proof -
  obtain p where pp: "term_prime p" and first: "first_zero_index p h" using witness by blast
  have hp: "0<h" and ph: "p dvd fib h" using first unfolding first_zero_index_def by blast+
  show ?thesis
  proof
    assume clean: "coprime (sampled_sieve a n xs) (fib h)"
    show "lcm a h\<noteq>a*n"
    proof
      assume "lcm a h=a*n"
      then have sample: "sampled_first p a n" using sampled_rank_lcm[OF first ha, of n] by simp
      have "p dvd sampled_sieve a n xs" using sampled_sieve_prime_powers[OF ha hn cx pp, of 0] sample unfolding sampled_first_def by auto
      then have "p dvd gcd (sampled_sieve a n xs) (fib h)" using ph by simp
      then have "p dvd 1" using clean by (metis coprime_iff_gcd_eq_1)
      with pp show False by (simp add: term_prime_def)
    qed
  next
    assume ne: "lcm a h\<noteq>a*n"
    have "a dvd lcm a h" by simp
    then obtain k where eq: "lcm a h=a*k" unfolding dvd_def by blast
    have "0<lcm a h" using ha hp by (simp add: lcm_pos_nat)
    then have kp: "0<k" using eq by (cases k; auto)
    have "lcm a h dvd a*n" using dv by simp
    then have "k dvd n" unfolding eq using ha by simp
    then have "k\<le>n" using hn by (meson dvd_imp_le)
    then have small: "k<n" using eq ne by auto
    have clean: "coprime (sampled_sieve a n xs) (fib (a*k))"
      using iffD1[OF sampled_sieve_divisors[OF ha hn cx] dvd_refl] kp small by blast
    have "h dvd a*k" using eq[symmetric] by simp
    then have fd: "fib h dvd fib (a*k)" by (rule fib_dvd_of_index)
    show "coprime (sampled_sieve a n xs) (fib h)" using clean fd by (meson coprime_common_divisor coprimeI dvd_trans)
  qed
qed

lemma sampled_sieve_coprime_test:
  assumes ha: "0<a" and hn: "0<n" and cx: "prime_cuts n xs" and hh: "0<h" and dv: "h dvd a*n"
  shows "coprime (sampled_sieve a n xs) (fib h) \<longleftrightarrow> (\<forall>r\<in>set (fib_rank_basis h). lcm a r\<noteq>a*n)"
proof -
  have test: "coprime (sampled_sieve a n xs) (fib r) \<longleftrightarrow> lcm a r\<noteq>a*n" if mem: "r\<in>set (fib_rank_basis h)" for r
    using fib_rank_basis_witnesses[OF hh mem] dv by (intro sampled_sieve_rank_cut[OF ha hn cx]; meson dvd_trans)
  show ?thesis using fib_rank_basis_coprime[of "sampled_sieve a n xs" h] test by blast
qed

definition sampled_inclusion :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
 "sampled_inclusion a n m \<longleftrightarrow> (\<forall>q. term_prime q \<longrightarrow> q dvd m \<longrightarrow> (\<forall>r\<in>set (fib_rank_basis (a*n div q)). lcm a r\<noteq>a*n))"

lemma sampled_sieve_dvd_test:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m" and cx: "prime_cuts n xs" and cy: "prime_cuts m ys"
      and target: "a*n=b*m"
  shows "sampled_sieve a n xs dvd sampled_sieve b m ys \<longleftrightarrow> sampled_inclusion a n m"
proof -
  have full: "sampled_sieve a n xs dvd fib (a*n)" using iffD1[OF sampled_sieve_divisors[OF ha hn cx] dvd_refl] by blast
  have test: "coprime (sampled_sieve a n xs) (fib (a*n div q)) \<longleftrightarrow>
      (\<forall>r\<in>set (fib_rank_basis (a*n div q)). lcm a r\<noteq>a*n)" if pp: "term_prime q" and qm: "q dvd m" for q
  proof -
    obtain k where mk: "m=k*q" using qm by (metis dvdE mult.commute)
    have pq: "0<q" using pp unfolding term_prime_def by auto
    have kp: "0<k" using hm mk by (cases k; auto)
    have fac: "a*n=(b*k)*q" using target mk by (simp add: mult.assoc)
    have idx: "a*n div q=b*k" using fac pq by simp
    show ?thesis by (rule sampled_sieve_coprime_test[OF ha hn cx]; simp only: idx fac; simp add: hb kp pq)
  qed
  show ?thesis unfolding sampled_sieve_cofactors[OF hb hm cy] target[symmetric] sampled_inclusion_def using full test by blast
qed

lemma sampled_sieve_eq_test:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m" and cx: "prime_cuts n xs" and cy: "prime_cuts m ys"
      and target: "a*n=b*m"
  shows "sampled_sieve a n xs=sampled_sieve b m ys \<longleftrightarrow> sampled_inclusion a n m \<and> sampled_inclusion b m n"
  unfolding sampled_sieve_dvd_test[OF ha hb hn hm cx cy target, symmetric]
    sampled_sieve_dvd_test[OF hb ha hm hn cy cx target[symmetric], symmetric] by (auto intro: dvd_antisym)

lemma lcm_prime_cofactor_eq:
  fixes a n q :: nat
  assumes ha: "0<a" and hn: "0<n" and pq: "term_prime q" and qd: "q dvd a*n"
  shows "lcm a (a*n div q) = a*n \<longleftrightarrow> \<not> q dvd n"
proof -
  obtain c where hc: "a*n=q*c" using qd by (auto simp: dvd_def)
  have qp: "1<q" using pq by (simp add: term_prime_def)
  have cp: "0<c" using ha hn hc by (cases c) auto
  have factor: "a*n div q=c" using qp unfolding hc by simp
  have ac: "a dvd c \<longleftrightarrow> q dvd n"
  proof
    assume "a dvd c" then obtain k where "c=a*k" by (auto simp: dvd_def)
    then have "a*n=a*(q*k)" using hc by (simp add: ac_simps)
    then show "q dvd n" using ha by auto
  next
    assume "q dvd n" then obtain k where "n=q*k" by (auto simp: dvd_def)
    then have "q*c=q*(a*k)" using hc by (metis mult.left_commute)
    then show "a dvd c" using qp by auto
  qed
  obtain t where ht: "lcm a c=c*t" using dvd_lcm2[of c a] by (auto simp: dvd_def)
  have cd: "c dvd a*n" unfolding hc by simp
  have ld: "lcm a c dvd a*n" by (intro lcm_least; simp add: cd)
  have "c*t dvd c*q" using ld by (simp only: ht hc mult.commute[of q c])
  then have td: "t dvd q" using cp by simp
  show ?thesis
  proof cases
    assume d: "q dvd n"
    then have "lcm a c = c" using ac by simp
    moreover have "c < q*c" using cp qp by simp
    ultimately show ?thesis using d hc factor by (metis less_irrefl)
  next
    assume d: "\<not> q dvd n"
    then have "t\<noteq>1" using dvd_lcm1[of a c] ht ac by auto
    then have "t=q" using td pq unfolding term_prime_def by blast
    then show ?thesis using d ht hc factor by (simp add: mult.commute)
  qed
qed

lemma sampled_sieve_regular_dvd:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m"
      and cx: "prime_cuts n xs" and cy: "prime_cuts m ys" and target: "a*n=b*m"
      and regular: "\<And>q. term_prime q \<Longrightarrow> q dvd m \<Longrightarrow> a*n div q \<notin> {1,2,6,12}"
  shows "sampled_sieve a n xs dvd sampled_sieve b m ys \<longleftrightarrow> (\<forall>q. term_prime q \<longrightarrow> q dvd m \<longrightarrow> q dvd n)"
proof -
  have test: "(\<forall>r\<in>set (fib_rank_basis (a*n div q)). lcm a r \<noteq> a*n) \<longleftrightarrow> q dvd n"
    if pp: "term_prime q" and qm: "q dvd m" for q
  proof -
    have qN: "q dvd a*n" using qm by (simp add: target)
    show ?thesis using regular[OF pp qm] lcm_prime_cofactor_eq[OF ha hn pp qN] by (auto simp: fib_rank_basis_def)
  qed
  show ?thesis unfolding sampled_sieve_dvd_test[OF ha hb hn hm cx cy target] sampled_inclusion_def using test by blast
qed

lemma sampled_sieve_regular_eq:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m"
      and cx: "prime_cuts n xs" and cy: "prime_cuts m ys" and target: "a*n=b*m"
      and regular: "\<And>q. term_prime q \<Longrightarrow> q dvd a*n \<Longrightarrow> a*n div q \<notin> {1,2,6,12}"
  shows "sampled_sieve a n xs=sampled_sieve b m ys \<longleftrightarrow> (\<forall>q. term_prime q \<longrightarrow> (q dvd n \<longleftrightarrow> q dvd m))"
proof -
  have left: "sampled_sieve a n xs dvd sampled_sieve b m ys \<longleftrightarrow> (\<forall>q. term_prime q \<longrightarrow> q dvd m \<longrightarrow> q dvd n)"
    by (rule sampled_sieve_regular_dvd[OF ha hb hn hm cx cy target]; rule regular; simp add: target)
  have right: "sampled_sieve b m ys dvd sampled_sieve a n xs \<longleftrightarrow> (\<forall>q. term_prime q \<longrightarrow> q dvd n \<longrightarrow> q dvd m)"
    by (rule sampled_sieve_regular_dvd[OF hb ha hm hn cy cx target[symmetric]]; subst target[symmetric]; rule regular; simp)
  show ?thesis using left right by (auto intro: dvd_antisym)
qed

lemma lcm_complement_product:
  fixes a n r t :: nat
  assumes hn: "0<n" and ht: "0<t" and same: "a*n=r*t"
  shows "lcm a r * gcd t n = a*n"
proof -
  have first: "(n*t)*a=(a*n)*t" by (simp add: ac_simps)
  have second: "(n*t)*r=(a*n)*n" using same by (simp add: ac_simps)
  have scaled: "(n*t)*lcm a r=(a*n)*lcm t n"
    using arg_cong2[OF first second, of lcm] by (simp add: lcm_mult_left)
  have "(n*t)*(lcm a r * gcd t n) = ((n*t)*lcm a r)*gcd t n" by (simp add: ac_simps)
  also have "... = (a*n)*(gcd t n*lcm t n)" by (simp only: scaled; simp add: ac_simps)
  also have "... = (n*t)*(a*n)" by (simp add: prod_gcd_lcm_nat[symmetric] ac_simps)
  finally show ?thesis using ht hn by simp
qed

lemma lcm_complement_full:
  fixes a n r t :: nat
  assumes ha: "0<a" and hn: "0<n" and ht: "0<t" and same: "a*n=r*t"
  shows "lcm a r = a*n \<longleftrightarrow> coprime t n"
proof -
  have product: "lcm a r*gcd t n=a*n" by (rule lcm_complement_product[OF hn ht same])
  have "gcd t n=1" if eq: "lcm a r=a*n"
  proof -
    have "(a*n)*gcd t n=(a*n)*1" using product eq by simp
    then show ?thesis using ha hn by simp
  qed
  with product show ?thesis unfolding coprime_iff_gcd_eq_1 by auto
qed

definition cut_covered :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
 "cut_covered n q h \<longleftrightarrow> q dvd n \<or> h=1 \<or> h=2 \<or>
     (h=6 \<and> 2 dvd n) \<or> (h=12 \<and> 2 dvd n \<and> 3 dvd n)"

lemma sampled_cut_covered_iff:
  assumes ha: "0<a" and hn: "0<n" and pq: "term_prime q" and same: "a*n=h*q"
  shows "(\<forall>r\<in>set (fib_rank_basis h). lcm a r \<noteq> a*n) \<longleftrightarrow> cut_covered n q h"
proof -
  have qp: "0<q" using pq by (simp add: term_prime_def)
  have two: "term_prime 2" and three: "term_prime 3" by (rule term_prime_check; code_simp)+
  have cp: "coprime q n \<longleftrightarrow> \<not>q dvd n" by (rule totient_prime_unit[OF pq])
  have c2: "coprime 2 n \<longleftrightarrow> \<not>2 dvd n" by (rule totient_prime_unit[OF two])
  have c3: "coprime 3 n \<longleftrightarrow> \<not>3 dvd n" by (rule totient_prime_unit[OF three])
  have c4: "coprime 4 n \<longleftrightarrow> \<not>2 dvd n" using coprime_mult_left_iff[of "2::nat" 2 n] c2 by simp
  consider "h=1" | "h=2" | "h=6" | "h=12" | "h\<notin>{1,2,6,12}" by auto
  then show ?thesis
  proof cases
    case 1 then show ?thesis by (simp add: fib_rank_basis_def cut_covered_def)
  next
    case 2 then show ?thesis by (simp add: fib_rank_basis_def cut_covered_def)
  next
    case 3
    have eq: "a*n=3*(2*q)" using same 3 by simp
    have test: "lcm a 3=a*n \<longleftrightarrow> coprime (2*q) n" by (rule lcm_complement_full[OF ha hn _ eq]; simp add: qp)
    show ?thesis using 3 by (auto simp: fib_rank_basis_def cut_covered_def test coprime_mult_left_iff cp c2)
  next
    case 4
    have eq3: "a*n=3*(2*(2*q))" and eq4: "a*n=4*(3*q)" using same 4 by simp_all
    have t3: "lcm a 3=a*n \<longleftrightarrow> coprime (2*(2*q)) n" by (rule lcm_complement_full[OF ha hn _ eq3]; simp add: qp)
    have t4: "lcm a 4=a*n \<longleftrightarrow> coprime (3*q) n" by (rule lcm_complement_full[OF ha hn _ eq4]; simp add: qp)
    show ?thesis using 4 by (auto simp: fib_rank_basis_def cut_covered_def t3 t4 coprime_mult_left_iff cp c2 c3 c4)
  next
    case 5 then show ?thesis using lcm_complement_full[OF ha hn qp same] cp by (auto simp: fib_rank_basis_def cut_covered_def)
  qed
qed

lemma sampled_sieve_complete_dvd:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m"
      and cx: "prime_cuts n xs" and cy: "prime_cuts m ys" and target: "a*n=b*m"
  shows "sampled_sieve a n xs dvd sampled_sieve b m ys \<longleftrightarrow>
    (\<forall>q. term_prime q \<longrightarrow> q dvd m \<longrightarrow> cut_covered n q (a*n div q))"
proof -
  have test: "(\<forall>r\<in>set (fib_rank_basis (a*n div q)). lcm a r \<noteq> a*n) \<longleftrightarrow> cut_covered n q (a*n div q)"
    if pq: "term_prime q" and qm: "q dvd m" for q
  proof -
    have d: "q dvd a*n" using qm by (simp add: target)
    show ?thesis by (rule sampled_cut_covered_iff[OF ha hn pq]; simp add: d)
  qed
  show ?thesis unfolding sampled_sieve_dvd_test[OF ha hb hn hm cx cy target] sampled_inclusion_def using test by blast
qed

lemma sampled_sieve_complete_eq:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m"
      and cx: "prime_cuts n xs" and cy: "prime_cuts m ys" and target: "a*n=b*m"
  shows "sampled_sieve a n xs=sampled_sieve b m ys \<longleftrightarrow>
    (\<forall>q. term_prime q \<longrightarrow> q dvd m \<longrightarrow> cut_covered n q (a*n div q)) \<and>
    (\<forall>q. term_prime q \<longrightarrow> q dvd n \<longrightarrow> cut_covered m q (b*m div q))"
  unfolding sampled_sieve_complete_dvd[OF ha hb hn hm cx cy target, symmetric]
    sampled_sieve_complete_dvd[OF hb ha hm hn cy cx target[symmetric], symmetric] by (auto intro: dvd_antisym)

lemma exceptional_cut_unique:
  assumes pp: "term_prime p" and pq: "term_prime q"
      and left: "N=p \<or> N=2*p \<or> N=6*p \<or> N=12*p"
      and right: "N=q \<or> N=2*q \<or> N=6*q \<or> N=12*q"
  shows "p=q"
proof -
  obtain h :: nat where H: "N=h*p" "h=1 \<or> h=2 \<or> h=6 \<or> h=12" using left by (metis mult_1_left)
  obtain k :: nat where K: "N=k*q" "k=1 \<or> k=2 \<or> k=6 \<or> k=12" using right by (metis mult_1_left)
  have chain: "h dvd k \<or> k dvd h" using H(2) K(2) by auto
  have cancel: "0<i \<Longrightarrow> i*x=j*y \<Longrightarrow> i dvd j \<Longrightarrow> y dvd x" for i j x y :: nat
  proof -
    assume hi: "0<i" and eq: "i*x=j*y" and ij: "i dvd j"
    obtain t where jt: "j=i*t" using ij by auto
    have "i*x=i*(t*y)" using eq by (simp add: jt mult.assoc)
    then have "x=t*y" using hi by simp
    then show "y dvd x" by simp
  qed
  have H0: "0<h" and K0: "0<k" using H(2) K(2) by auto
  have "p dvd q \<or> q dvd p" using chain cancel[OF H0, of p k q] cancel[OF K0, of q h p] H(1) K(1) by auto
  then show ?thesis using pp pq unfolding term_prime_def by auto
qed

lemma sampled_cut_coprime:
  assumes ha: "0<a" and hn: "0<n" and cx: "prime_cuts n xs" and pq: "term_prime q" and same: "a*n=h*q"
  shows "cut_covered n q h \<longleftrightarrow> coprime (sampled_sieve a n xs) (fib h)"
proof -
  have hh: "0<h" using ha hn same by (cases "h=0"; auto)
  have dv: "h dvd a*n" by (simp add: same)
  show ?thesis using sampled_sieve_coprime_test[OF ha hn cx hh dv] sampled_cut_covered_iff[OF ha hn pq same] by blast
qed

lemma sampled_sieve_signature_eq:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m" and cx: "prime_cuts n xs" and cy: "prime_cuts m ys" and target: "a*n=b*m"
  shows "sampled_sieve a n xs=sampled_sieve b m ys \<longleftrightarrow>
    (\<forall>q. term_prime q \<longrightarrow> q dvd a*n \<longrightarrow> (cut_covered n q (a*n div q) \<longleftrightarrow> cut_covered m q (a*n div q)))"
proof
  assume eq: "sampled_sieve a n xs=sampled_sieve b m ys"
  show "\<forall>q. term_prime q \<longrightarrow> q dvd a*n \<longrightarrow> (cut_covered n q (a*n div q) \<longleftrightarrow> cut_covered m q (a*n div q))"
  proof (intro allI impI)
    fix q assume pq: "term_prime q" and d: "q dvd a*n"
    have fact: "a*n=(a*n div q)*q" using d by simp
    show "cut_covered n q (a*n div q) \<longleftrightarrow> cut_covered m q (a*n div q)"
      using sampled_cut_coprime[OF ha hn cx pq fact] sampled_cut_coprime[OF hb hm cy pq trans[OF target[symmetric] fact]] eq by simp
  qed
next
  assume sig: "\<forall>q. term_prime q \<longrightarrow> q dvd a*n \<longrightarrow> (cut_covered n q (a*n div q) \<longleftrightarrow> cut_covered m q (a*n div q))"
  have own: "q dvd u \<Longrightarrow> cut_covered u q h" for q u h by (simp add: cut_covered_def)
  have dn: "q dvd n \<Longrightarrow> q dvd a*n" for q by simp
  have dm: "q dvd m \<Longrightarrow> q dvd a*n" for q by (simp add: target)
  show "sampled_sieve a n xs=sampled_sieve b m ys"
    unfolding sampled_sieve_complete_eq[OF ha hb hn hm cx cy target] target[symmetric]
    using sig dn dm own by blast
qed

fun sampled_signatures :: "bool list \<Rightarrow> bool \<Rightarrow> bool list list" where
  "sampled_signatures [] missed = (if missed then [[False],[True]] else [[True]])"
| "sampled_signatures (flag#fs) missed =
    map ((#) False) (sampled_signatures fs (missed \<or> flag)) @ map ((#) True) (sampled_signatures fs missed)"

lemma sampled_signature_count:
  "length (sampled_signatures fs True) = 2 * 2^length fs \<and>
   length (sampled_signatures fs False) + 2^length (filter Not fs) = 2 * 2^length fs"
  by (induction fs; simp; rename_tac flag fs; cases flag; simp add: power_Suc; arith)

lemma sampled_sieve_one_cut_eq:
  assumes ha: "0<a" and hb: "0<b" and hn: "0<n" and hm: "0<m" and cx: "prime_cuts n xs" and cy: "prime_cuts m ys"
      and target: "a*n=b*m" and pq: "term_prime q" and exc: "a*n=q \<or> a*n=2*q \<or> a*n=6*q \<or> a*n=12*q"
  shows "sampled_sieve a n xs=sampled_sieve b m ys \<longleftrightarrow>
    (cut_covered n q (a*n div q) \<longleftrightarrow> cut_covered m q (a*n div q)) \<and>
    (\<forall>p. term_prime p \<longrightarrow> p dvd a*n \<longrightarrow> p\<noteq>q \<longrightarrow> (p dvd n \<longleftrightarrow> p dvd m))"
proof -
  have dq: "q dvd a*n" using exc by auto
  have ordinary: "cut_covered u p (a*n div p) \<longleftrightarrow> p dvd u" if pp: "term_prime p" and d: "p dvd a*n" and ne: "p\<noteq>q" for p u
  proof -
    have fact: "a*n=(a*n div p)*p" using d by simp
    have reg: "a*n div p \<notin> {1,2,6,12}"
    proof
      assume "a*n div p \<in> {1,2,6,12}"
      then have "a*n=p \<or> a*n=2*p \<or> a*n=6*p \<or> a*n=12*p" using fact by auto
      then show False using exceptional_cut_unique[OF pp pq _ exc] ne by blast
    qed
    show ?thesis using reg unfolding cut_covered_def by auto
  qed
  show ?thesis unfolding sampled_sieve_signature_eq[OF ha hb hn hm cx cy target] using dq pq ordinary by metis
qed

fun stride_unrank :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "stride_unrank [] i=[]" | "stride_unrank (r#rs) i=i mod r # stride_unrank rs (i div r)"
fun stride_rank :: "nat list \<Rightarrow> nat list \<Rightarrow> nat" where
  "stride_rank (r#rs) (d#ds)=d+r*stride_rank rs ds" | "stride_rank _ _=0"
fun stride_digits :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "stride_digits [] []=True" | "stride_digits (r#rs) (d#ds)=(d<r \<and> stride_digits rs ds)" | "stride_digits _ _=False"

lemma stride_rank_unrank:
  assumes "i < prod_list rs"
  shows "stride_digits rs (stride_unrank rs i) \<and> stride_rank rs (stride_unrank rs i)=i"
  using assms
proof (induction rs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons r rs)
  have pos: "0<r" using Cons.prems by (cases r; simp_all)
  have tail: "i div r < prod_list rs" using Cons.prems pos by (simp add: div_less_iff_less_mult mult.commute)
  show ?case using Cons.IH[OF tail] pos by (simp add: mult.commute)
qed

lemma stride_unrank_rank:
  assumes "stride_digits rs ds"
  shows "stride_rank rs ds < prod_list rs \<and> stride_unrank rs (stride_rank rs ds)=ds"
  using assms
proof (induction rs arbitrary: ds)
  case Nil then show ?case by (cases ds; simp_all)
next
  case (Cons r rs)
  then obtain d tail where ds: "ds=d#tail" and small: "d<r" and legal: "stride_digits rs tail" by (cases ds; auto)
  have ih: "stride_rank rs tail<prod_list rs" "stride_unrank rs (stride_rank rs tail)=tail" using Cons.IH[OF legal] by auto
  have bound: "d+r*stride_rank rs tail < r*prod_list rs"
  proof -
    have "d+r*stride_rank rs tail < r*Suc (stride_rank rs tail)" using small by simp
    also have "... \<le> r*prod_list rs" using ih(1) by (intro mult_left_mono; simp)
    finally show ?thesis .
  qed
  have pos: "0<r" using small by simp
  show ?case using bound small pos by (simp add: ds ih)
qed

lemma cut_class_flexible:
  assumes two: "q\<noteq>2 \<Longrightarrow> (2 dvd n \<longleftrightarrow> 2 dvd m)" and three: "q\<noteq>3 \<Longrightarrow> (3 dvd n \<longleftrightarrow> 3 dvd m)"
  shows "(cut_covered n q h \<longleftrightarrow> cut_covered m q h) \<longleftrightarrow>
    ((q dvd n \<longleftrightarrow> q dvd m) \<or> h=1 \<or> h=2 \<or> (h=6 \<and> q\<noteq>2 \<and> 2 dvd n) \<or>
     (h=12 \<and> q\<noteq>2 \<and> q\<noteq>3 \<and> 2 dvd n \<and> 3 dvd n))"
  using two three by (cases "q=2"; cases "q=3"; auto simp: cut_covered_def)

fun stride_box :: "(nat \<times> nat) list \<Rightarrow> nat list list" where
  "stride_box []=[[]]" | "stride_box ((lo,w)#axes) = concat (map (\<lambda>d. map ((#) (lo+d)) (stride_box axes)) [0..<w])"

lemma stride_box_count: "length (stride_box axes)=prod_list (map snd axes)"
proof (induction axes)
  case Nil then show ?case by simp
next
  case (Cons axis axes)
  then show ?case by (cases axis; simp add: length_concat o_def sum_list_triv)
qed

fun stride_weights :: "(bool \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat list" where
  "stride_weights [] e missed = (if missed then [1,e] else [1+e])"
| "stride_weights ((req,c)#axes) e missed = stride_weights axes e (missed \<or> req) @ map (\<lambda>w. c*w) (stride_weights axes e missed)"
definition stride_moment :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "stride_moment k ws = sum_list (map (\<lambda>w. w^k) ws)"
fun stride_ordinary_mass :: "nat \<Rightarrow> (bool \<times> nat) list \<Rightarrow> nat" where
  "stride_ordinary_mass k []=1" | "stride_ordinary_mass k ((req,c)#axes) = (1+c^k)*stride_ordinary_mass k axes"
fun stride_required_mass :: "nat \<Rightarrow> (bool \<times> nat) list \<Rightarrow> nat" where
  "stride_required_mass k []=1" | "stride_required_mass k ((req,c)#axes) = (if req then c^k else 1+c^k)*stride_required_mass k axes"

lemma stride_moment_join: "stride_moment k (xs @ map (\<lambda>w. c*w) ys) = stride_moment k xs + c^k * stride_moment k ys"
proof -
  have "stride_moment k (map (\<lambda>w. c*w) ys)=c^k*stride_moment k ys"
    by (induction ys; simp add: stride_moment_def power_mult_distrib algebra_simps)
  then show ?thesis by (simp add: stride_moment_def)
qed

lemma stride_class_moments:
  "stride_moment k (stride_weights axes e True)=(1+e^k)*stride_ordinary_mass k axes \<and>
   stride_moment k (stride_weights axes e False)+(1+e^k)*stride_required_mass k axes=
   (1+e^k)*stride_ordinary_mass k axes+(1+e)^k*stride_required_mass k axes"
proof (induction axes)
  case Nil then show ?case by (simp add: stride_moment_def add.commute)
next
  case (Cons axis axes)
  obtain req c where axis: "axis=(req,c)" by (cases axis)
  let ?A = "1+e^k" and ?B = "(1+e)^k" and ?x = "c^k"
  let ?M = "stride_ordinary_mass k axes" and ?R = "stride_required_mass k axes"
  let ?U = "stride_moment k (stride_weights axes e False)"
  have full: "stride_moment k (stride_weights axes e True)=?A*?M" and bal: "?U+?A*?R=?A*?M+?B*?R" using Cons.IH by blast+
  have all: "?A*?M+?x*(?A*?M)=?A*((1+?x)*?M)" by (simp add: algebra_simps)
  have req: "?A*?M+?x*?U+?A*(?x*?R)=?A*((1+?x)*?M)+?B*(?x*?R)"
  proof -
    have "?A*?M+?x*?U+?A*(?x*?R)=?A*?M+?x*(?U+?A*?R)" by (simp add: algebra_simps)
    also have "...=?A*((1+?x)*?M)+?B*(?x*?R)" by (simp only: bal; simp add: algebra_simps)
    finally show ?thesis .
  qed
  have free: "?U+?x*?U+?A*((1+?x)*?R)=?A*((1+?x)*?M)+?B*((1+?x)*?R)"
  proof -
    have "?U+?x*?U+?A*((1+?x)*?R)=(1+?x)*(?U+?A*?R)" by (simp add: algebra_simps)
    also have "...=?A*((1+?x)*?M)+?B*((1+?x)*?R)" by (simp only: bal; simp add: algebra_simps)
    finally show ?thesis .
  qed
  show ?case unfolding axis by (cases req; simp only: stride_weights.simps stride_ordinary_mass.simps stride_required_mass.simps simp_thms if_True if_False stride_moment_join full all req free)

qed

lemma stride_pair_collisions:
  "stride_moment 2 (stride_weights axes e False)=(1+e^2)*stride_ordinary_mass 2 axes+2*e*stride_required_mass 2 axes"
  using stride_class_moments[of 2 axes e] by (simp add: power2_eq_square algebra_simps; arith)

fun stride_layouts :: "(bool \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (nat \<times> nat) list list" where
  "stride_layouts [] e missed=(if missed then [[(0,1)],[(1,e)]] else [[(0,1+e)]])"
| "stride_layouts ((req,c)#axes) e missed=map ((#) (0,1)) (stride_layouts axes e (missed \<or> req)) @ map ((#) (1,c)) (stride_layouts axes e missed)"

lemma stride_weights_box_sizes:
  "map (\<lambda>box. length (stride_box box)) (stride_layouts axes e missed)=stride_weights axes e missed"
proof (induction axes arbitrary: missed)
  case Nil then show ?case by (cases missed; simp add: stride_box_count)
next
  case (Cons axis axes)
  then show ?case by (cases axis; simp add: stride_box_count map_map o_def Cons.IH[symmetric])
qed

lemma stride_distinct_pairs:
  "sum_list (map (\<lambda>w. w*(w-1)) ws)+stride_moment 1 ws=stride_moment 2 ws"
proof (induction ws)
  case Nil then show ?case by (simp add: stride_moment_def)
next
  case (Cons w ws)
  have local_count: "w*(w-1)+w=w^2" by (cases w; simp add: power2_eq_square)
  show ?case using Cons.IH local_count by (simp add: stride_moment_def; arith)
qed

fun inverse_marker :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "inverse_marker N d []=1" | "inverse_marker N d (p#ps)=(if coprime d (fib (N div p)) then inverse_marker N d ps else p*inverse_marker N d ps)"
definition inverse_position where "inverse_position N d ps=strip_common N N (inverse_marker N d ps)"
definition inverse_stride where "inverse_stride N d ps=N div inverse_position N d ps"

lemma inverse_marker_prime:
  assumes pq: "term_prime q" and primes: "\<forall>p\<in>set ps. term_prime p"
  shows "q dvd inverse_marker N d ps \<longleftrightarrow> q\<in>set ps \<and> \<not>coprime d (fib (N div q))"
  using primes
proof (induction ps)
  case Nil then show ?case using pq by (auto simp: term_prime_def)
next
  case (Cons p ps)
  have pp: "term_prime p" using Cons.prems by auto
  have eq: "q dvd p \<longleftrightarrow> q=p" using pp pq unfolding term_prime_def by auto
  have prod: "q dvd p*x \<longleftrightarrow> q dvd p \<or> q dvd x" for x
    by (metis totient_prime_unit[OF pq] coprime_mult_right_iff)
  show ?case using Cons.IH Cons.prems by (cases "q=p"; auto simp: prod eq)
qed

lemma sampled_sieve_inverse_position:
  assumes ha: "0<a" and hn: "0<n" and cx: "prime_cuts n xs" and catalog: "\<And>q. q\<in>set ps \<longleftrightarrow> term_prime q \<and> q dvd a*n"
  shows "d dvd sampled_sieve a n xs \<longleftrightarrow> d dvd fib (a*n) \<and> n dvd inverse_position (a*n) d ps"
proof -
  let ?g="inverse_marker (a*n) d ps"
  have pos: "0<a*n" using ha hn by simp
  have primes: "\<forall>q\<in>set ps. term_prime q" using catalog by blast
  have mark: "q dvd ?g \<longleftrightarrow> \<not>coprime d (fib (a*n div q))" if pr: "term_prime q" and qn: "q dvd n" for q
    using inverse_marker_prime[OF pr primes, of "a*n" d] catalog[of q] pr qn by simp
  have criterion: "coprime n ?g \<longleftrightarrow> (\<forall>q. term_prime q \<longrightarrow> q dvd n \<longrightarrow> coprime d (fib (a*n div q)))"
  proof
    assume unit: "coprime n ?g"
    show "\<forall>q. term_prime q \<longrightarrow> q dvd n \<longrightarrow> coprime d (fib (a*n div q))"
    proof (intro allI impI)
      fix q assume pq: "term_prime q" and qn: "q dvd n"
      obtain t where nt: "n=q*t" using qn by auto
      have "coprime q ?g" using unit by (simp add: nt coprime_mult_left_iff)
      then show "coprime d (fib (a*n div q))" using mark[OF pq qn] totient_prime_unit[OF pq] by blast
    qed
  next
    assume clean: "\<forall>q. term_prime q \<longrightarrow> q dvd n \<longrightarrow> coprime d (fib (a*n div q))"
    show "coprime n ?g"
    proof (rule ccontr)
      assume bad: "\<not>coprime n ?g"
      have "0<gcd n ?g" using hn by simp
      then have "1<gcd n ?g" using bad by (auto simp: coprime_iff_gcd_eq_1; arith)
      then obtain q where pr: "term_prime q" and hit: "q dvd gcd n ?g" using term_has_prime by blast
      then show False using mark[OF pr] clean by simp
    qed
  qed
  show ?thesis unfolding sampled_sieve_cofactors[OF ha hn cx] inverse_position_def by (simp add: strip_common_spec[OF pos order_refl] criterion)
qed

lemma inverse_stride_factorization:
  assumes pos: "0<N"
  shows "0<inverse_position N d ps \<and> 0<inverse_stride N d ps \<and> inverse_stride N d ps * inverse_position N d ps=N"
proof -
  let ?m="inverse_position N d ps"
  have dv: "?m dvd N" using strip_common_spec[OF pos order_refl, of "?m" "inverse_marker N d ps"] unfolding inverse_position_def by simp
  have eq: "inverse_stride N d ps * ?m=N" using dv by (simp add: inverse_stride_def)
  then show ?thesis using pos by (cases "?m=0"; cases "inverse_stride N d ps=0"; auto)
qed

lemma complementary_stride_dvd:
  fixes a n b m :: nat assumes hb: "0<b" and hn: "0<n" and same: "a*n=b*m"
  shows "n dvd m \<longleftrightarrow> b dvd a"
proof
  assume "n dvd m" then obtain k where mk: "m=n*k" by auto
  have "a*n=(b*k)*n" using same by (simp add: mk ac_simps)
  then have "a=b*k" using hn by simp
  then show "b dvd a" by simp
next
  assume "b dvd a" then obtain k where ak: "a=b*k" by auto
  have "b*m=b*(k*n)" using same hb by (auto simp: ak ac_simps)
  then have "m=k*n" using hb by simp
  then show "n dvd m" by simp
qed

lemma sampled_sieve_inverse_stride:
  assumes ha: "0<a" and hn: "0<n" and cx: "prime_cuts n xs" and catalog: "\<And>q. q\<in>set ps \<longleftrightarrow> term_prime q \<and> q dvd a*n"
  shows "d dvd sampled_sieve a n xs \<longleftrightarrow> d dvd fib (a*n) \<and> inverse_stride (a*n) d ps dvd a"
proof -
  have fac: "0<inverse_stride (a*n) d ps" "a*n=inverse_stride (a*n) d ps*inverse_position (a*n) d ps"
    using inverse_stride_factorization[of "a*n" d ps] ha hn by auto
  show ?thesis unfolding sampled_sieve_inverse_position[OF ha hn cx catalog] complementary_stride_dvd[OF fac(1) hn fac(2)] by simp
qed

lemma sampled_sieve_stride_monotone:
  assumes ha: "0<a" and hn: "0<n" and hb: "0<b" and hm: "0<m" and cx: "prime_cuts n xs" and cy: "prime_cuts m ys"
      and same: "a*n=b*m" and dv: "b dvd a"
  shows "sampled_sieve b m ys dvd sampled_sieve a n xs"
  using sampled_sieve_cofactors[OF hb hm cy, of "sampled_sieve b m ys"] complementary_stride_dvd[OF hb hn same] dv
  unfolding sampled_sieve_cofactors[OF ha hn cx] same by (meson dvd_refl dvd_trans)

lemma sampled_sieve_inverse_image:
  assumes pos: "0<N" and catalog: "\<And>q. q\<in>set ps \<longleftrightarrow> term_prime q \<and> q dvd N" and cy: "prime_cuts (inverse_position N d ps) ys"
  shows "(\<exists>a n xs. 0<a \<and> 0<n \<and> a*n=N \<and> prime_cuts n xs \<and> sampled_sieve a n xs=d) \<longleftrightarrow>
          sampled_sieve (inverse_stride N d ps) (inverse_position N d ps) ys=d"
proof -
  let ?b="inverse_stride N d ps" and ?m="inverse_position N d ps"
  have hm: "0<?m" and hb: "0<?b" and fac: "?b*?m=N" using inverse_stride_factorization[OF pos, of d ps] by blast+
  have fixed: "sampled_sieve ?b ?m ys=d" if ha: "0<a" and hn: "0<n" and same: "a*n=N" and cx: "prime_cuts n xs" and hit: "sampled_sieve a n xs=d" for a n xs
  proof -
    have cat: "q\<in>set ps \<longleftrightarrow> term_prime q \<and> q dvd a*n" for q using catalog same by simp
    have catb: "q\<in>set ps \<longleftrightarrow> term_prime q \<and> q dvd ?b*?m" for q using catalog fac by simp
    have full: "d dvd fib N" and need: "?b dvd a" using sampled_sieve_inverse_stride[OF ha hn cx cat, of d] hit same by auto
    have above: "d dvd sampled_sieve ?b ?m ys" using sampled_sieve_inverse_stride[OF hb hm cy catb, of d] full fac by simp
    have below: "sampled_sieve ?b ?m ys dvd d" using sampled_sieve_stride_monotone[OF ha hn hb hm cx cy trans[OF same fac[symmetric]] need] hit by simp
    show ?thesis by (rule dvd_antisym[OF below above])
  qed
  show ?thesis using fixed hb hm fac cy by blast
qed

fun inverse_batch :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat" where
  "inverse_batch N ps [] = 1"
| "inverse_batch N ps (d#ds) = lcm (inverse_stride N d ps) (inverse_batch N ps ds)"

definition mixed_stride_test where
  "mixed_stride_test N ps required forbidden s \<longleftrightarrow>
    (\<forall>d\<in>set required. d dvd fib N) \<and> inverse_batch N ps required dvd s \<and>
    (\<forall>d\<in>set forbidden. d dvd fib N \<longrightarrow> \<not>inverse_stride N d ps dvd s)"

lemma inverse_batch_dvd:
  "inverse_batch N ps ds dvd s \<longleftrightarrow> (\<forall>d\<in>set ds. inverse_stride N d ps dvd s)"
  by (induction ds) (auto simp: lcm_least_iff)

lemma inverse_batch_target:
  assumes pos: "0<N"
  shows "inverse_batch N ps ds dvd N"
proof -
  have "inverse_stride N d ps dvd N" for d
    using inverse_stride_factorization[OF pos, of d ps] by (metis dvd_triv_left)
  then show ?thesis by (simp add: inverse_batch_dvd)
qed

lemma sampled_sieve_mixed_test:
  assumes ha: "0<a" and hn: "0<n" and cx: "prime_cuts n xs"
    and catalog: "\<And>q. q\<in>set ps \<longleftrightarrow> term_prime q \<and> q dvd a*n"
  shows "((\<forall>d\<in>set required. d dvd sampled_sieve a n xs) \<and>
      (\<forall>d\<in>set forbidden. \<not>d dvd sampled_sieve a n xs)) \<longleftrightarrow>
      mixed_stride_test (a*n) ps required forbidden a"
  unfolding mixed_stride_test_def inverse_batch_dvd sampled_sieve_inverse_stride[OF ha hn cx catalog] by blast

lemma inverse_batch_feasible:
  assumes pos: "0<N"
  shows "(\<exists>s. 0<s \<and> s dvd N \<and> mixed_stride_test N ps required forbidden s) \<longleftrightarrow>
     mixed_stride_test N ps required forbidden (inverse_batch N ps required)"
proof -
  have div: "inverse_batch N ps required dvd N" by (rule inverse_batch_target[OF pos])
  have nz: "0<inverse_batch N ps required" using div pos by (cases "inverse_batch N ps required=0"; auto)
  show ?thesis unfolding mixed_stride_test_def using nz div by (meson dvd_refl dvd_trans)
qed

definition stride_exclusions where
  "stride_exclusions N ps ban = map (\<lambda>d. inverse_stride N d ps) (filter (\<lambda>d. d dvd fib N) ban)"

definition stride_allowed where
  "stride_allowed b gs s \<longleftrightarrow> (b::nat) dvd s \<and> (\<forall>g\<in>set gs. \<not> g dvd s)"

lemma mixed_stride_exclusions:
  "mixed_stride_test N ps req ban s \<longleftrightarrow> (\<forall>d\<in>set req. d dvd fib N) \<and>
    stride_allowed (inverse_batch N ps req) (stride_exclusions N ps ban) s"
  by (auto simp: mixed_stride_test_def stride_allowed_def stride_exclusions_def)

definition stride_tally where "stride_tally b gs xs = length (filter (stride_allowed b gs) xs)"

fun stride_count :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "stride_count mass b [] = mass b"
| "stride_count mass b (g#gs) = stride_count mass b gs - stride_count mass (lcm b g) gs"

lemma stride_tally_split:
  "stride_tally b gs xs = stride_tally b (g#gs) xs + stride_tally (lcm b g) gs xs"
  unfolding stride_tally_def
  by (induction xs) (auto simp: stride_allowed_def lcm_least_iff)

lemma stride_exclusion_count:
  assumes base: "\<And>b. mass b = stride_tally b [] xs"
  shows "stride_count mass b gs = stride_tally b gs xs"
proof (induction gs arbitrary: b)
  case Nil then show ?case by (simp add: base)
next
  case (Cons g gs) then show ?case using stride_tally_split[of b gs xs g] by simp
qed

lemma stride_divisor_quotient:
  fixes b m s :: nat assumes pos: "0<b"
  shows "(b dvd s \<and> s dvd b*m) \<longleftrightarrow> (\<exists>!k. k dvd m \<and> s=b*k)"
proof
  assume H: "b dvd s \<and> s dvd b*m"
  obtain k where eq: "s=b*k" using H by (auto elim: dvdE)
  have hit: "k dvd m" using H pos by (simp add: eq)
  show "\<exists>!k. k dvd m \<and> s=b*k"
    by (rule ex1I[of _ k]) (use hit eq pos in auto)
next
  assume "\<exists>!k. k dvd m \<and> s=b*k"
  then obtain k where "k dvd m" "s=b*k" by blast
  then show "b dvd s \<and> s dvd b*m" by simp
qed

end
