theory Example
  imports Complex_Main
begin

text \<open>These are real cosine phase-selection and contradiction lemmas.
They use no Riemann hypothesis assumption and are not a full proof of RH.\<close>

lemma cosine_odd:
  fixes k :: nat
  shows "cos ((2 * real k + 1) * pi) = (-1::real)"
proof -
  have "cos (real (2 * k + 1) * pi) = (-1::real)"
    by (simp only: cos_npi power_add power_mult) simp
  then show ?thesis by (simp add: algebra_simps)
qed

lemma phase_exists:
  fixes omega S :: real
  assumes omega_pos: "0 < omega"
  shows "\<exists>s::real. S \<le> s \<and> cos (omega * s) = -1"
proof -
  obtain k :: nat where k: "omega * S / pi \<le> real k"
    using real_arch_simple by blast
  have "(0::real) \<le> real k" by simp
  with k have "omega * S / pi \<le> 2 * real k + 1" by linarith
  then have bound: "omega * S \<le> (2 * real k + 1) * pi"
    using pos_divide_le_eq[OF pi_gt_zero, of "omega * S" "2 * real k + 1"]
    by blast
  let ?s = "((2 * real k + 1) * pi) / omega"
  have lower: "S \<le> ?s"
    using bound pos_le_divide_eq[OF omega_pos, of S "(2 * real k + 1) * pi"]
    by (simp only: mult.commute)
  have "omega * ?s = (2 * real k + 1) * pi"
    using omega_pos by simp
  then have "cos (omega * ?s) = -1" using cosine_odd[of k] by simp
  with lower show ?thesis by blast
qed

lemma phase_contradiction:
  fixes omega S m :: real and q E :: "real \<Rightarrow> real"
  assumes omega_pos: "0 < omega"
    and m_ge: "1 \<le> m"
    and hE: "\<forall>s::real. S \<le> s \<longrightarrow> 0 < E s"
    and hq: "\<forall>s::real. S \<le> s \<longrightarrow> q s < 1"
    and hbound: "\<forall>s::real. S \<le> s \<longrightarrow>
      (-m * cos (omega * s)) * E s \<le> q s * E s"
  shows False
proof -
  obtain s :: real where lower: "S \<le> s" and phase: "cos (omega * s) = -1"
    using phase_exists[OF omega_pos, of S] by blast
  from hE lower have positive: "0 < E s" by blast
  from hq lower have small: "q s < 1" by blast
  from hbound lower phase have "m * E s \<le> q s * E s" by auto
  with positive have "m \<le> q s" by simp
  with m_ge small show False by linarith
qed

text \<open>These real exponential decay estimates discharge an analytic
dependency without any Riemann hypothesis assumption. They are not a full
proof of the Riemann hypothesis.\<close>

lemma decay_after:
  fixes A rate eta s :: real
  assumes "0 \<le> A" "0 < rate" "0 < eta" "(A / eta) / rate \<le> s"
  shows "A * exp (-(rate * s)) < eta"
proof -
  from assms(2,4) have "A / eta \<le> rate * s"
    using pos_divide_le_eq[OF assms(2), of "A / eta" s]
    by (simp only: mult.commute)
  with exp_ge_add_one_self[of "rate * s"] have "A / eta < exp (rate * s)"
    by linarith
  with assms(3) have "A < eta * exp (rate * s)"
    using pos_divide_less_eq[OF assms(3), of A "exp (rate * s)"]
    by (simp only: mult.commute)
  then show ?thesis
    by (simp add: exp_minus' pos_divide_less_eq)
qed

lemma two_term_decay:
  fixes A C r d eta :: real
  assumes "0 \<le> A" "0 \<le> C" "0 < r" "0 < d" "0 < eta"
  shows "\<exists>T::real. \<forall>s::real. T \<le> s \<longrightarrow>
    A * exp (-(r * s)) + C * exp (-(d * s)) < eta"
proof -
  let ?T = "max ((A / (eta / 2)) / r) ((C / (eta / 2)) / d)"
  have bound: "A * exp (-(r * s)) + C * exp (-(d * s)) < eta"
    if "?T \<le> s" for s :: real
  proof -
    from assms(5) have half: "0 < eta / 2" by simp
    from that have a: "(A / (eta / 2)) / r \<le> s"
      and c: "(C / (eta / 2)) / d \<le> s" by auto
    have "A * exp (-(r * s)) < eta / 2"
      by (rule decay_after[OF assms(1,3) half a])
    moreover have "C * exp (-(d * s)) < eta / 2"
      by (rule decay_after[OF assms(2,4) half c])
    ultimately show ?thesis by linarith
  qed
  show ?thesis using bound by blast
qed

lemma rh_normalized_small:
  fixes A C M eps :: real
  assumes "0 \<le> A" "0 \<le> C" "0 < M" "0 < eps"
  shows "\<exists>T::real. \<forall>s::real. T \<le> s \<longrightarrow>
    A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s)) < 1"
proof -
  from assms(3) have rate: "0 < M + 3 / 4" by linarith
  show ?thesis by (rule two_term_decay[OF assms(1,2,4) rate]) simp
qed

lemma tail_contradiction:
  fixes A C M eps :: real
  assumes "0 \<le> A" "0 \<le> C" "0 < M" "0 < eps"
  shows "\<exists>T::real. \<forall>s m E::real. T \<le> s \<longrightarrow> 1 \<le> m \<longrightarrow> 0 < E \<longrightarrow>
    m * E \<le> (A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s))) * E
    \<longrightarrow> False"
proof -
  obtain T :: real where small: "\<forall>s::real. T \<le> s \<longrightarrow>
    A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s)) < 1"
    using rh_normalized_small[OF assms] by blast
  have contradiction: False if "T \<le> s" "1 \<le> m" "0 < E"
    "m * E \<le> (A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s))) * E"
    for s m E :: real
  proof -
    from that(3,4) have "m \<le> A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s))"
      by simp
    moreover from small that(1) have
      "A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s)) < 1" by blast
    ultimately show False using that(2) by linarith
  qed
  show ?thesis using contradiction by blast
qed

lemma normalized_oscillation_impossible:
  fixes omega S m A C M eps :: real
  assumes omega_pos: "0 < omega" and m_ge: "1 \<le> m"
    and A_nonneg: "0 \<le> A" and C_nonneg: "0 \<le> C"
    and M_pos: "0 < M" and eps_pos: "0 < eps"
    and hbound: "\<forall>s::real. S \<le> s \<longrightarrow>
      (-m * cos (omega * s)) * exp (M * s) \<le>
      A * exp ((M - eps) * s) + C * exp (-(3 / 4) * s)"
  shows False
proof -
  let ?q = "\<lambda>s::real. A * exp (-(eps * s)) + C * exp (-((M + 3 / 4) * s))"
  obtain T :: real where small: "\<forall>s::real. T \<le> s \<longrightarrow> ?q s < 1"
    using rh_normalized_small[OF A_nonneg C_nonneg M_pos eps_pos] by blast
  obtain s :: real where lower: "max S T \<le> s" and phase: "cos (omega * s) = -1"
    using phase_exists[OF omega_pos, of "max S T"] by blast
  from lower have S: "S \<le> s" and T: "T \<le> s" by auto
  have first: "exp (-(eps * s)) * exp (M * s) = exp ((M - eps) * s)"
    by (simp only: exp_add[symmetric]) (simp add: algebra_simps)
  have second: "exp (-((M + 3 / 4) * s)) * exp (M * s) = exp (-(3 / 4) * s)"
    by (simp only: exp_add[symmetric]) (simp add: algebra_simps)
  have normalize: "?q s * exp (M * s) =
    A * exp ((M - eps) * s) + C * exp (-(3 / 4) * s)"
    by (subst distrib_right) (simp only: mult.assoc first second)
  from hbound S phase have "m * exp (M * s) \<le>
    A * exp ((M - eps) * s) + C * exp (-(3 / 4) * s)" by auto
  with normalize have "m * exp (M * s) \<le> ?q s * exp (M * s)" by simp
  then have "m \<le> ?q s" by simp
  moreover from small T have "?q s < 1" by blast
  ultimately show False using m_ge by linarith
qed

end
