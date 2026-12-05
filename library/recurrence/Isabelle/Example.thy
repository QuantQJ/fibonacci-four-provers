theory Example imports Complex_Main begin
lemma recurrence_unique:
  fixes u v :: "nat \<Rightarrow> real" and P Q :: real
  assumes h0: "u 0 = v 0" and h1: "u 1 = v 1"
    and hu: "\<And>n. u (Suc (Suc n)) = P*u (Suc n)+Q*u n"
    and hv: "\<And>n. v (Suc (Suc n)) = P*v (Suc n)+Q*v n"
  shows "u n = v n"
proof -
  have "u n = v n \<and> u (Suc n) = v (Suc n)"
    by (induction n) (auto simp: h0 h1[simplified] hu hv)
  then show ?thesis by simp
qed
lemma zero_initial:
  fixes u :: "nat \<Rightarrow> real" and P Q :: real
  assumes h0: "u 0 = 0" and h1: "u 1 = 0"
    and hu: "\<And>n. u (Suc (Suc n)) = P*u (Suc n)+Q*u n"
  shows "u n = 0"
  by (rule recurrence_unique[where v="\<lambda>n. 0", OF h0 h1 hu]) simp
lemma scaled_solution:
  fixes u :: "nat \<Rightarrow> real" and P Q c :: real
  assumes hu: "\<And>n. u (Suc (Suc n)) = P*u (Suc n)+Q*u n"
  shows "c*u (Suc (Suc n)) = P*(c*u (Suc n))+Q*(c*u n)"
  by (simp only: hu; algebra)
end
