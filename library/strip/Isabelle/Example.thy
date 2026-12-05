theory Example
  imports Complex_Main
begin
lemma reflected_strip:
  fixes Z :: "real \<Rightarrow> bool" and b x :: real
  assumes symm: "\<And>y. Z y \<Longrightarrow> Z (1-y)"
    and upper: "\<And>y. Z y \<Longrightarrow> y \<le> b" and hx: "Z x"
  shows "1-b \<le> x \<and> x \<le> b"
  using upper[OF symm[OF hx]] upper[OF hx] by linarith
lemma quasi_strip:
  fixes Z :: "real \<Rightarrow> bool" and x :: real
  assumes symm: "\<And>y. Z y \<Longrightarrow> Z (1-y)"
    and upper: "\<And>y. Z y \<Longrightarrow> y \<le> 7/8" and hx: "Z x"
  shows "1/8 \<le> x \<and> x \<le> 7/8 \<and> abs (1/2-x) \<le> 3/8 \<and> abs (1/2-x) < 2/5"
proof -
  have bounds: "1-7/8 \<le> x \<and> x \<le> 7/8"
    by (rule reflected_strip[OF symm upper hx])
  then show ?thesis by (auto simp: abs_if; linarith)
qed
lemma decay_improvement:
  "1-(1/2::real)^2 = 3/4 \<and> 1-(2/5::real)^2 = 21/25 \<and> 1-(1/2::real)^2 < 1-(2/5::real)^2"
  by (simp add: power2_eq_square)
lemma off_line_example:
  "(\<forall>x::real. (x=1/8 \<or> x=7/8) \<longrightarrow> (1-x=1/8 \<or> 1-x=7/8)) \<and>
   (\<forall>x::real. (x=1/8 \<or> x=7/8) \<longrightarrow> x\<le>7/8) \<and> (7/8::real) \<noteq> 1/2"
  by auto
lemma centered_strip:
  fixes Z :: "real \<Rightarrow> bool" and b x :: real
  assumes symm: "\<And>y. Z y \<Longrightarrow> Z (1-y)"
    and upper: "\<And>y. Z y \<Longrightarrow> y \<le> b" and hx: "Z x"
  shows "abs (1/2-x) \<le> b-1/2"
  using reflected_strip[OF symm upper hx] by (auto simp: abs_if; linarith)
lemma three_quarters_strip:
  fixes Z :: "real \<Rightarrow> bool" and x :: real
  assumes symm: "\<And>y. Z y \<Longrightarrow> Z (1-y)"
    and upper: "\<And>y. Z y \<Longrightarrow> y \<le> 3/4" and hx: "Z x"
  shows "abs (1/2-x) \<le> 1/4"
  using centered_strip[OF symm upper hx] by linarith
end
