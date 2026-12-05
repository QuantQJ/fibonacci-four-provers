theory Example
  imports Complex_Main
begin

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

end
