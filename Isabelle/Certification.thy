(*
  Isabelle/HOL Port of Certification.lean
  Core phi and Fibonacci theorems verified in Isabelle
  
  This demonstrates formal verification in Isabelle/HOL's
  higher-order logic framework.
*)

theory Certification
  imports Complex_Main
begin

section \<open>Golden Ratio and Conjugate\<close>

text \<open>Define the golden ratio phi = (1 + sqrt5) / 2\<close>
definition phi :: real where
  "phi = (1 + sqrt 5) / 2"

text \<open>Define the conjugate psi = (1 - sqrt5) / 2\<close>
definition psi :: real where
  "psi = (1 - sqrt 5) / 2"

text \<open>Basic property: sqrt5 squared equals 5\<close>
lemma sqrt5_sq: "(sqrt 5)\<^sup>2 = 5"
  by simp

text \<open>The golden ratio property: phi^2 = phi + 1\<close>
theorem phi_sq: "phi^2 = phi + 1"
  unfolding phi_def
  by (simp add: power2_eq_square field_simps)

text \<open>The conjugate property: psi^2 = psi + 1\<close>
theorem psi_sq: "psi^2 = psi + 1"
  unfolding psi_def
  by (simp add: power2_eq_square field_simps)

text \<open>Sum property: phi + psi = 1\<close>
theorem phi_add_psi: "phi + psi = 1"
  unfolding phi_def psi_def
  by (simp add: field_simps)

text \<open>Product property: phi * psi = -1\<close>
theorem phi_mul_psi: "phi * psi = -1"
  unfolding phi_def psi_def
  by (simp add: field_simps power2_eq_square)

text \<open>Difference property: phi - psi = sqrt5\<close>
theorem phi_sub_psi: "phi - psi = sqrt 5"
  unfolding phi_def psi_def
  by (simp add: field_simps)

section \<open>Fibonacci Sequence\<close>

text \<open>Fibonacci sequence definition\<close>
fun fib :: "nat \<Rightarrow> nat" where
  "fib 0 = 0"
| "fib (Suc 0) = 1"
| "fib (Suc (Suc n)) = fib (Suc n) + fib n"

text \<open>Fibonacci recurrence property\<close>
lemma fib_succ_succ: "fib (Suc (Suc n)) = fib (Suc n) + fib n"
  by simp

section \<open>Lucas Sequence\<close>

text \<open>Lucas sequence definition\<close>
fun lucas :: "nat \<Rightarrow> nat" where
  "lucas 0 = 2"
| "lucas (Suc 0) = 1"
| "lucas (Suc (Suc n)) = lucas (Suc n) + lucas n"

text \<open>Lucas recurrence property\<close>
lemma lucas_succ_succ: "lucas (Suc (Suc n)) = lucas (Suc n) + lucas n"
  by simp

section \<open>Power Recurrences\<close>

text \<open>phi satisfies the Fibonacci recurrence\<close>
lemma pow_recurrence_phi:
  "phi^(Suc (Suc n)) = phi^(Suc n) + phi^n"
proof -
  have "phi^(Suc (Suc n)) = phi * phi * phi^n"
    by (simp add: power_add)
  also have "... = (phi + 1) * phi^n"
    using phi_sq by (simp add: power2_eq_square)
  also have "... = phi^(Suc n) + phi^n"
    by (simp add: field_simps)
  finally show ?thesis .
qed

text \<open>psi satisfies the Fibonacci recurrence\<close>
lemma pow_recurrence_psi:
  "psi^(Suc (Suc n)) = psi^(Suc n) + psi^n"
proof -
  have "psi^(Suc (Suc n)) = psi * psi * psi^n"
    by (simp add: power_add)
  also have "... = (psi + 1) * psi^n"
    using psi_sq by (simp add: power2_eq_square)
  also have "... = psi^(Suc n) + psi^n"
    by (simp add: field_simps)
  finally show ?thesis .
qed


section \<open>Shared recurrence and Binet formulas\<close>

lemma rec_two_unique:
  fixes u v :: "nat \<Rightarrow> real"
  assumes z: "u 0 = v 0" and o: "u 1 = v 1"
    and u: "\<And>n. u (Suc (Suc n)) = u (Suc n) + u n"
    and v: "\<And>n. v (Suc (Suc n)) = v (Suc n) + v n"
  shows "u n = v n"
proof -
  have "u n = v n \<and> u (Suc n) = v (Suc n)"
    by (induction n) (auto simp: z o[simplified] u v)
  then show ?thesis by simp
qed

lemma sqrt5_nonzero: "sqrt (5::real) \<noteq> 0" by simp

theorem binet_formula:
  "real (fib n) = (phi^n - psi^n) / sqrt 5"
proof (rule rec_two_unique)
  show "real (fib 0) = (phi^0 - psi^0) / sqrt 5" by simp
  show "real (fib 1) = (phi^1 - psi^1) / sqrt 5"
    by (simp add: phi_sub_psi)
  show "\<And>n. real (fib (Suc (Suc n))) = real (fib (Suc n)) + real (fib n)"
    by simp
  show "\<And>n. (phi^(Suc (Suc n)) - psi^(Suc (Suc n))) / sqrt 5 =
      (phi^(Suc n) - psi^(Suc n)) / sqrt 5 + (phi^n - psi^n) / sqrt 5"
    by (simp only: pow_recurrence_phi pow_recurrence_psi; simp add: add_divide_distrib diff_divide_distrib; algebra)
qed

theorem lucas_binet:
  "real (lucas n) = phi^n + psi^n"
proof (rule rec_two_unique)
  show "real (lucas 0) = phi^0 + psi^0" by simp
  show "real (lucas 1) = phi^1 + psi^1" by (simp add: phi_add_psi)
  show "\<And>n. real (lucas (Suc (Suc n))) = real (lucas (Suc n)) + real (lucas n)"
    by simp
  show "\<And>n. phi^(Suc (Suc n)) + psi^(Suc (Suc n)) =
    (phi^(Suc n) + psi^(Suc n)) + (phi^n + psi^n)"
    by (simp only: pow_recurrence_phi pow_recurrence_psi; simp add: algebra_simps)
qed

lemma pell_algebra:
  fixes a b l f s t :: real
  assumes "l = a+b" "s*f = a-b" "s^2 = 5" "a*b = t"
  shows "l^2 - 5*f^2 = 4*t"
  using assms by algebra

lemma cassini_step:
  fixes a b c d t :: real
  assumes "c = b+a" "d = c+b" "c*a-b^2 = t"
  shows "d*b-c^2 = -t"
  using assms by algebra

theorem pell_lucas_identity:
  "(real (lucas n))^2 - 5 * (real (fib n))^2 = 4 * (-1::real)^n"
proof -
  have prod: "phi^n * psi^n = (-1::real)^n"
    by (metis power_mult_distrib phi_mul_psi)
  have sq: "(sqrt (5::real))^2 = 5" by simp
  have f: "sqrt 5 * real (fib n) = phi^n - psi^n"
    by (simp add: binet_formula)
  have l: "real (lucas n) = phi^n + psi^n" by (rule lucas_binet)
  show ?thesis by (rule pell_algebra[OF l f sq prod])
qed

theorem cassini_identity:
  "real (fib (Suc (Suc n))) * real (fib n) - (real (fib (Suc n)))^2 = (-1::real)^(Suc n)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have rec: "real (fib (Suc (Suc n))) = real (fib (Suc n)) + real (fib n)" by simp
  have rec2: "real (fib (Suc (Suc (Suc n)))) = real (fib (Suc (Suc n))) + real (fib (Suc n))" by simp
  have neg: "(-1::real)^(Suc (Suc n)) = -((-1::real)^(Suc n))" by simp
  show ?case using cassini_step[OF rec rec2 Suc.IH] neg by simp
qed

section \<open>The Fibonacci matrix and its eigenbasis\<close>

type_synonym real_matrix2 = "real \<times> real \<times> real \<times> real"

fun mat_mult :: "real_matrix2 \<Rightarrow> real_matrix2 \<Rightarrow> real_matrix2" where
  "mat_mult (a,b,c,d) (e,f,g,h) = (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)"

definition mat_id :: real_matrix2 where "mat_id=(1,0,0,1)"
definition fib_matrix :: real_matrix2 where "fib_matrix=(1,1,1,0)"
primrec matrix_power :: "nat \<Rightarrow> real_matrix2" where
  "matrix_power 0=mat_id"
| "matrix_power (Suc n)=mat_mult fib_matrix (matrix_power n)"

lemma mat_mult_assoc:
  "mat_mult (mat_mult a b) c=mat_mult a (mat_mult b c)"
proof -
  obtain a1 a2 a3 a4 where "a=(a1,a2,a3,a4)" by (metis prod.exhaust)
  moreover obtain b1 b2 b3 b4 where "b=(b1,b2,b3,b4)" by (metis prod.exhaust)
  moreover obtain c1 c2 c3 c4 where "c=(c1,c2,c3,c4)" by (metis prod.exhaust)
  ultimately show ?thesis by (simp add: algebra_simps)
qed

theorem q_matrix_fibonacci:
  "matrix_power (Suc n)=(real (fib (Suc (Suc n))),real (fib (Suc n)),
                        real (fib (Suc n)),real (fib n))"
  by (induction n) (simp_all add: mat_id_def fib_matrix_def)

definition spectral_basis :: real_matrix2 where "spectral_basis=(phi,psi,1,1)"
definition spectral_inverse :: real_matrix2 where
  "spectral_inverse=(1/(phi-psi),-psi/(phi-psi),-1/(phi-psi),phi/(phi-psi))"
definition spectral_diagonal :: "nat \<Rightarrow> real_matrix2" where
  "spectral_diagonal n=(phi^n,0,0,psi^n)"

theorem spectral_basis_inverse:
  "mat_mult spectral_basis spectral_inverse=mat_id \<and> mat_mult spectral_inverse spectral_basis=mat_id"
proof -
  have nz: "phi-psi \<noteq> 0" using phi_sub_psi sqrt5_nonzero by simp
  have inv: "(phi-psi)*inverse(phi-psi)=1" using nz by simp
  have rule: "mat_mult (a,b,1,1) (t,-b*t,-t,a*t)=(1,0,0,1) \<and>
              mat_mult (t,-b*t,-t,a*t) (a,b,1,1)=(1,0,0,1)" if "(a-b)*t=1" for a b t :: real
  proof -
    have linear: "a*t=1+b*t" using that by (simp add: algebra_simps)
    have cross: "b+b*(b*t)=a*(b*t)"
    proof -
      have "b+b*(b*t)=b*(1+b*t)" by (simp add: algebra_simps)
      also have "...=b*(a*t)" by (simp only: linear)
      also have "...=a*(b*t)" by (rule mult.left_commute)
      finally show ?thesis .
    qed
    show ?thesis using that apply (simp add: algebra_simps) using cross by blast
  qed
  show ?thesis using rule[OF inv] by (simp add: spectral_basis_def spectral_inverse_def mat_id_def divide_inverse)
qed

lemma spectral_action:
  "mat_mult fib_matrix (mat_mult spectral_basis (spectral_diagonal n)) =
   mat_mult spectral_basis (spectral_diagonal (Suc n))"
proof -
  have roots: "phi*phi=phi+1" "psi*psi=psi+1" using phi_sq psi_sq by (simp_all add: power2_eq_square)
  have step: "mat_mult fib_matrix spectral_basis=mat_mult spectral_basis (spectral_diagonal 1)"
    by (simp add: fib_matrix_def spectral_basis_def spectral_diagonal_def roots)
  have diag: "mat_mult (spectral_diagonal 1) (spectral_diagonal n)=spectral_diagonal (Suc n)"
    by (simp add: spectral_diagonal_def power_Suc mult.commute)
  show ?thesis by (metis mat_mult_assoc step diag)
qed

theorem spectral_power:
  "matrix_power n=mat_mult (mat_mult spectral_basis (spectral_diagonal n)) spectral_inverse"
proof (induction n)
  case 0
  have "mat_mult spectral_basis (spectral_diagonal 0)=spectral_basis"
    by (simp add: spectral_basis_def spectral_diagonal_def)
  with spectral_basis_inverse show ?case by simp
next
  case (Suc n)
  show ?case by (simp only: matrix_power.simps Suc.IH; subst mat_mult_assoc[symmetric]; rule arg_cong2[OF spectral_action refl])
qed

theorem spectral_root_bounds: "0<phi \<and> 1<phi"
proof -
  have h: "1<sqrt (5::real)" by simp
  have eq: "2*phi=1+sqrt 5" by (simp add: phi_def)
  show ?thesis using h eq by arith
qed

theorem spectral_numerals:
  "fib 1+fib 2+fib 3+fib 4+fib 5+fib 6+fib 7+fib 8+fib 9+fib 10=143 \<and>
   lucas 7=29 \<and> lucas 8=47"
  by code_simp

fun char_eval :: "real_matrix2 \<Rightarrow> real \<Rightarrow> real" where
  "char_eval (a,b,c,d) x=(x-a)*(x-d)-b*c"

lemma char_swap: "char_eval (mat_mult a b) x=char_eval (mat_mult b a) x"
proof -
  obtain a1 a2 a3 a4 where "a=(a1,a2,a3,a4)" by (metis prod.exhaust)
  moreover obtain b1 b2 b3 b4 where "b=(b1,b2,b3,b4)" by (metis prod.exhaust)
  ultimately show ?thesis by (simp add: algebra_simps)
qed

theorem spectral_factors: "char_eval (matrix_power n) x=(x-phi^n)*(x-psi^n)"
proof -
  have "char_eval (matrix_power n) x=char_eval (mat_mult (mat_mult spectral_inverse spectral_basis) (spectral_diagonal n)) x"
    by (metis char_swap mat_mult_assoc spectral_power)
  with spectral_basis_inverse show ?thesis by (simp add: mat_id_def spectral_diagonal_def)
qed

theorem spectral_polynomial: "char_eval (matrix_power n) x=x^2-real(lucas n)*x+(-1)^n"
proof -
  have mul: "phi^n*psi^n=(-1::real)^n" by (simp only: power_mult_distrib[symmetric] phi_mul_psi)
  show ?thesis by (simp only: spectral_factors lucas_binet mul[symmetric]; simp add: algebra_simps power2_eq_square)
qed

theorem spectral_roots: "char_eval (matrix_power n) x=0 \<longleftrightarrow> x=phi^n \<or> x=psi^n"
  by (simp add: spectral_factors)

theorem q_diagonalization:
  "\<exists>p r. mat_mult p r=mat_id \<and> mat_mult r p=mat_id \<and>
    fib_matrix=mat_mult (mat_mult p (spectral_diagonal 1)) r"
proof -
  have "matrix_power 1=fib_matrix" by (simp add: fib_matrix_def mat_id_def)
  with spectral_power[of 1] spectral_basis_inverse show ?thesis by metis
qed

theorem spectral_discriminant: "real(lucas n)^2-4*(-1)^n=5*real(fib n)^2"
  using pell_lucas_identity[of n] by arith

theorem spectral_collision: "phi^n=psi^n \<longleftrightarrow> n=0"
proof -
  have pos: "0<fib(Suc k)" for k by (induction k) simp_all
  have zero: "fib n=0 \<longleftrightarrow> n=0" using pos by (cases n) auto
  show ?thesis using binet_formula[of n] zero by (cases "phi^n=psi^n") auto
qed

theorem spectral_ten: "char_eval (matrix_power 10) x=x^2-123*x+1"
proof -
  have "lucas 10=123" by code_simp
  then show ?thesis by (simp add: spectral_polynomial)
qed

end
