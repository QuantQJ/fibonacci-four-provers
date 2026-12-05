theory Example imports Main begin

primrec fib_pair :: "nat \<Rightarrow> nat \<times> nat" where
  "fib_pair 0 = (0,1)"
| "fib_pair (Suc n) = (snd (fib_pair n), fst (fib_pair n) + snd (fib_pair n))"
definition fib where "fib n = fst (fib_pair n)"
lemma fib_base [simp]: "fib 0=0" "fib (Suc 0)=1" by (simp_all add: fib_def)
lemma fib_step: "fib (Suc (Suc n)) = fib n + fib (Suc n)" by (simp add: fib_def)
lemma fib_positive: "0 < fib (Suc n)" by (induction n) (simp_all add: fib_step)
lemma fib_le_next: "fib n \<le> fib (Suc n)" by (cases n) (simp_all add: fib_step)
lemma fib_mono: "p\<le>q \<Longrightarrow> fib p \<le> fib q"
  by (induction rule: inc_induct) (auto intro: order_trans[OF fib_le_next])

fun val_fib :: "nat list \<Rightarrow> nat" where
  "val_fib [] = 0" | "val_fib (i#xs) = fib i + val_fib xs"
fun bounded :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "bounded cap [] = True"
| "bounded cap (i#xs) = (2\<le>i \<and> i<cap \<and> bounded (i-1) xs)"
definition canonical where "canonical xs \<longleftrightarrow> (\<exists>cap. bounded cap xs)"

lemma widen: "bounded p xs \<Longrightarrow> p\<le>q \<Longrightarrow> bounded q xs" by (cases xs) auto
lemma tighten: "bounded p xs \<Longrightarrow> val_fib xs < fib q \<Longrightarrow> bounded q xs"
  by (cases xs; auto; meson add_lessD1 fib_mono leI leD less_le_trans)
lemma value_bound: "0<cap \<Longrightarrow> bounded cap xs \<Longrightarrow> val_fib xs < fib cap"
proof (induction xs arbitrary: cap)
  case Nil then show ?case by (cases cap) (simp_all add: fib_positive)
next
  case (Cons i xs)
  have lo: "2\<le>i" and hi: "i<cap" and tail: "bounded (i-1) xs" using Cons.prems by simp_all
  have bound: "val_fib xs < fib (i-1)" by (rule Cons.IH[OF _ tail]) (use lo in arith)
  have step: "fib (Suc i)=fib (i-1)+fib i" using lo by (cases i) (simp_all add: fib_step)
  have "fib (Suc i) \<le> fib cap" by (rule fib_mono) (use hi in simp)
  with bound step show ?case by simp
qed
lemma head_interval: "canonical (i#xs) \<Longrightarrow> fib i \<le> val_fib (i#xs) \<and> val_fib (i#xs) < fib (Suc i)"
proof -
  assume h: "canonical (i#xs)"
  have "bounded (Suc i) (i#xs)" using h unfolding canonical_def by auto
  with value_bound[where cap="Suc i" and xs="i#xs"] show ?thesis by simp
qed

primrec greedy :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "greedy 0 n = []"
| "greedy (Suc w) n = (if fib (Suc (Suc w)) \<le> n then
    Suc (Suc w) # greedy w (n-fib (Suc (Suc w))) else greedy w n)"

lemma greedy_bounded:
  "n < fib (Suc (Suc w)) \<Longrightarrow> bounded (Suc (Suc w)) (greedy w n) \<and> val_fib (greedy w n)=n"
proof (induction w arbitrary: n)
  case 0 then show ?case by (simp add: fib_step)
next
  case (Suc w)
  let ?weight = "fib (Suc (Suc w))"
  show ?case
  proof (cases "?weight \<le> n")
    case True
    let ?r = "n-?weight"
    have rem: "?r < fib (Suc w)" using Suc.prems True fib_step[of "Suc w"] by arith
    have "?r < ?weight" using rem fib_le_next[of "Suc w"] by arith
    from Suc.IH[OF this] have hb: "bounded (Suc (Suc w)) (greedy w ?r)" and hv: "val_fib (greedy w ?r)=?r" by auto
    have trim: "bounded (Suc w) (greedy w ?r)" using tighten[OF hb] rem hv by simp
    show ?thesis using True trim hv by simp
  next
    case False
    then have "n < ?weight" by simp
    from Suc.IH[OF this] False show ?thesis by (simp; meson widen le_SucI order_refl)
  qed
qed

primrec seek :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "seek 0 w a b n = w"
| "seek (Suc fuel) w a b n = (if n<a then w else seek fuel (Suc w) b (a+b) n)"
definition cutoff where "cutoff n = seek (Suc n) 0 1 2 n"

lemma seek_spec:
  assumes "n < fib (Suc (Suc w)) + fuel" "w=0 \<or> fib (Suc w)\<le>n"
  defines "c \<equiv> seek fuel w (fib (Suc (Suc w))) (fib (Suc (Suc (Suc w)))) n"
  shows "n<fib (Suc (Suc c)) \<and> (c=0 \<or> fib (Suc c)\<le>n)"
  using assms(1,2) unfolding c_def
proof (induction fuel arbitrary: w)
  case 0 then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "n < fib (Suc (Suc w))")
    case True then show ?thesis using Suc.prems by simp
  next
    case False
    have grow: "fib (Suc (Suc w)) < fib (Suc (Suc (Suc w)))"
      using fib_step[of "Suc w"] fib_positive[of w] by arith
    have enough: "n < fib (Suc (Suc (Suc w))) + fuel" using grow Suc.prems by arith
    have prev: "Suc w=0 \<or> fib (Suc (Suc w))\<le>n" using False by simp
    show ?thesis using Suc.IH[OF enough prev] False
      by (simp only: seek.simps if_False fib_step[of "Suc (Suc w)"])
  qed
qed
lemma cutoff_spec: "n<fib (Suc (Suc (cutoff n))) \<and> (cutoff n=0 \<or> fib (Suc (cutoff n))\<le>n)"
  proof -
  have a: "fib (Suc (Suc 0))=1" and b: "fib (Suc (Suc (Suc 0)))=2" by (simp_all add: fib_step)
  have h: "n < fib (Suc (Suc 0)) + Suc n" using a by simp
  have prev: "(0::nat)=0 \<or> fib (Suc 0)\<le>n" by simp
  from seek_spec[OF h prev] show ?thesis by (simp only: cutoff_def a b)
qed
definition encode where "encode n = greedy (cutoff n) n"
lemma value_encode: "val_fib (encode n) = n"
  unfolding encode_def using greedy_bounded cutoff_spec by blast
lemma encode_canonical: "canonical (encode n)"
  unfolding canonical_def encode_def using greedy_bounded cutoff_spec by blast

fun lex_less :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "lex_less [] [] = False" | "lex_less [] (j#ys) = True" | "lex_less (i#xs) [] = False"
| "lex_less (i#xs) (j#ys) = (i<j \<or> (i=j \<and> lex_less xs ys))"

lemma smaller_head: "canonical (i#xs) \<Longrightarrow> i<j \<Longrightarrow> val_fib (i#xs) < val_fib (j#ys)"
  using head_interval[of i xs] fib_mono[of "Suc i" j] by simp
lemma canonical_tail: "canonical (i#xs) \<Longrightarrow> canonical xs" unfolding canonical_def by auto
lemma lex_order: "canonical xs \<Longrightarrow> canonical ys \<Longrightarrow> lex_less xs ys \<longleftrightarrow> val_fib xs < val_fib ys"
proof (induction xs ys rule: lex_less.induct)
  case 1 then show ?case by simp
next
  case (2 j ys)
  have "0<fib j" using 2 unfolding canonical_def by (cases j) (auto simp: fib_positive)
  then show ?case by simp
next
  case (3 i xs) then show ?case by simp
next
  case (4 i xs j ys)
  have tail: "lex_less xs ys \<longleftrightarrow> val_fib xs < val_fib ys"
    using 4 canonical_tail by blast
  have fwd: "i<j \<Longrightarrow> val_fib (i#xs)<val_fib (j#ys)" by (rule smaller_head[OF "4.prems"(1)])
  have rev: "j<i \<Longrightarrow> val_fib (j#ys)<val_fib (i#xs)" by (rule smaller_head[OF "4.prems"(2)])
  show ?case using tail fwd rev by (cases "i=j"; cases "i<j"; simp_all; arith)
qed
lemma lex_total: "xs=ys \<or> lex_less xs ys \<or> lex_less ys xs"
  proof (induction xs ys rule: lex_less.induct)
  case (4 i xs j ys)
  then show ?case by (cases "i<j"; cases "i=j"; simp_all; arith)
qed simp_all
lemma value_injective: "canonical xs \<Longrightarrow> canonical ys \<Longrightarrow> val_fib xs=val_fib ys \<Longrightarrow> xs=ys"
  using lex_total[of xs ys] lex_order[of xs ys] lex_order[of ys xs] by auto
lemma encode_value: "canonical xs \<Longrightarrow> encode (val_fib xs)=xs"
  by (rule value_injective) (simp_all add: encode_canonical value_encode)
lemma zeckendorf_unique: "\<exists>!xs. canonical xs \<and> val_fib xs=n"
  using encode_canonical[of n] value_encode[of n] value_injective by metis
lemma encode_hundred: "encode 100 = [11,6,4]" by code_simp

lemma bounded_iff: "canonical xs \<Longrightarrow> 0<cap \<Longrightarrow> bounded cap xs \<longleftrightarrow> val_fib xs < fib cap"
  unfolding canonical_def using value_bound tighten by blast
lemma greedy_value: "bounded (Suc (Suc w)) xs \<Longrightarrow> greedy w (val_fib xs)=xs"
  using value_bound[of "Suc (Suc w)" xs] greedy_bounded[of "val_fib xs" w] value_injective
  unfolding canonical_def by fastforce

definition enumerate where "enumerate w = map encode [0..<fib (Suc (Suc w))]"
lemma enumeration_spec: "xs \<in> set (enumerate w) \<longleftrightarrow> bounded (Suc (Suc w)) xs"
proof
  assume "xs \<in> set (enumerate w)"
  then obtain n where xs: "xs=encode n" and small: "n<fib (Suc (Suc w))" unfolding enumerate_def by auto
  from bounded_iff[OF encode_canonical, of "Suc (Suc w)"] xs small show "bounded (Suc (Suc w)) xs"
    by (simp add: value_encode)
next
  assume h: "bounded (Suc (Suc w)) xs"
  have can: "canonical xs" unfolding canonical_def using h by blast
  have small: "val_fib xs < fib (Suc (Suc w))" by (rule value_bound[OF _ h]) simp
  show "xs \<in> set (enumerate w)" unfolding enumerate_def
    using encode_value[OF can] small by (auto intro!: image_eqI[where x="val_fib xs"])
qed
lemma enumeration_count: "distinct (enumerate w) \<and> length (enumerate w) = fib (Suc (Suc w))"
proof -
  have "inj encode" by (rule injI) (metis value_encode)
  then have "inj_on encode {0..<fib (Suc (Suc w))}" by (rule inj_on_subset) simp
  then show ?thesis by (simp add: enumerate_def distinct_map)
qed

lemma encode_prefix:
  assumes small: "n<fib (Suc w)"
  shows "encode (fib (Suc (Suc w))+n)=Suc (Suc w) # encode n"
proof -
  let ?i="Suc (Suc w)"
  have tail: "bounded (Suc w) (encode n)" using bounded_iff[OF encode_canonical, of "Suc w" n] small
    by (simp add: value_encode)
  have "bounded (Suc ?i) (?i # encode n)" using tail by simp
  then have "canonical (?i # encode n)" unfolding canonical_def by blast
  from encode_value[OF this] show ?thesis by (simp add: value_encode)
qed
lemma enumeration_split:
  "enumerate (Suc (Suc w))=enumerate (Suc w) @ map ((#) (Suc (Suc (Suc w)))) (enumerate w)"
proof -
  let ?i="Suc (Suc (Suc w))" and ?a="fib (Suc (Suc (Suc w)))" and ?b="fib (Suc (Suc w))"
  have cut: "[0..<?a+?b]=[0..<?a]@[?a..<?a+?b]" by (rule upt_add_eq_append) simp
  have shift: "map (\<lambda>n. ?a+n) [0..<?b]=[?a..<?a+?b]" using map_add_upt[of ?a ?b] by (simp add: add.commute)
  have top: "map (\<lambda>n. encode (?a+n)) [0..<?b]=map (\<lambda>n. ?i # encode n) [0..<?b]"
    by (rule map_cong[OF refl]; simp add: encode_prefix)
  have eq: "fib (Suc ?i)=?a+?b" by (subst fib_step) (simp only: add.commute)
  show ?thesis unfolding enumerate_def by (simp only: eq cut map_append shift[symmetric] map_map comp_def top)
qed
definition weight_count where "weight_count w k=length (filter (\<lambda>xs. length xs=k) (enumerate w))"
lemma weight_step: "weight_count (Suc (Suc w)) (Suc k)=weight_count (Suc w) (Suc k)+weight_count w k"
  by (simp add: weight_count_def enumeration_split filter_map comp_def)
lemma induction_two:
  assumes "P (0::nat)" "P (Suc 0)" "\<And>j. P j \<Longrightarrow> P (Suc j) \<Longrightarrow> P (Suc (Suc j))"
  shows "P w"
proof -
  have "P w \<and> P (Suc w)" by (induction w) (auto intro: assms)
  then show ?thesis by blast
qed
lemma weight_zero: "weight_count w 0=1"
proof (induction w rule: induction_two)
  case 1 show ?case unfolding weight_count_def enumerate_def by code_simp
next
  case 2 show ?case unfolding weight_count_def enumerate_def by code_simp
next
  case (3 w) then show ?case by (simp add: weight_count_def enumeration_split filter_map comp_def)
qed
lemma weight_binomial: "weight_count w k=(Suc w-k choose k)"
proof (induction w arbitrary: k rule: induction_two)
  case 1
  have e: "enumerate 0=[[]]" unfolding enumerate_def by code_simp
  show ?case by (cases k; simp add: e weight_count_def)
next
  case 2
  have e: "enumerate (Suc 0)=[[],[2]]" unfolding enumerate_def by code_simp
  show ?case by (cases k; simp add: e weight_count_def split: nat.splits)
next
  case (3 w)
  show ?case
  proof (cases k)
    case 0 then show ?thesis by (simp add: weight_zero)
  next
    case (Suc j)
    show ?thesis
    proof (cases "j\<le>Suc w")
      case True
      have a: "Suc (Suc (Suc w))-Suc j=Suc (Suc w-j)" using True by arith
      have b: "Suc (Suc w)-j=Suc (Suc w-j)" using True by arith
      show ?thesis by (simp only: Suc weight_step "3.IH" diff_Suc_Suc b binomial_Suc_Suc add.commute)
    next
      case False
      have a: "Suc (Suc (Suc w))-Suc j=0" "Suc (Suc w)-Suc j=0" "Suc w-j=0" "0<j" using False by arith+
      then show ?thesis by (simp add: Suc weight_step "3.IH" binomial_eq_0)
    qed
  qed
qed
lemma weight_possible: "0<weight_count w k \<longleftrightarrow> 2*k\<le>Suc w"
  by (simp add: weight_binomial zero_less_binomial_iff; arith)
definition total_weight where "total_weight w=sum_list (map length (enumerate w))"
lemma sum_successors: "sum_list (map Suc xs)=sum_list xs+length xs" by (induction xs) auto
lemma total_weight_step:
  "total_weight (Suc (Suc w))=total_weight (Suc w)+total_weight w+fib (Suc (Suc w))"
proof -
  have eq: "sum_list (map (\<lambda>xs. Suc (length xs)) (enumerate w))=total_weight w+fib (Suc (Suc w))"
    using sum_successors[of "map length (enumerate w)"] enumeration_count[of w]
    by (simp add: total_weight_def comp_def)
  show ?thesis using eq by (simp add: total_weight_def enumeration_split comp_def add.assoc)
qed
lemma total_weight_formula:
  "5*total_weight w=(2*w+2)*fib w+w*fib (Suc w)"
proof (induction w rule: induction_two)
  case 1 show ?case unfolding total_weight_def enumerate_def by code_simp
next
  case 2 show ?case unfolding total_weight_def enumerate_def by code_simp
next
  case (3 w)
  then show ?case by (simp only: total_weight_step fib_step; simp add: algebra_simps; linarith)
qed

definition cumulative where "cumulative n=sum_list (map (\<lambda>j. length (encode j)) [0..<n])"
lemma cumulative_block:
  assumes fits: "n\<le>fib (Suc w)"
  shows "cumulative (fib (Suc (Suc w))+n)=total_weight w+cumulative n+n"
proof -
  let ?a="fib (Suc (Suc w))" and ?f="\<lambda>j. length (encode j)"
  have cut: "[0..<?a+n]=[0..<?a]@[?a..<?a+n]" by (rule upt_add_eq_append) simp
  have shift: "map (\<lambda>j. ?a+j) [0..<n]=[?a..<?a+n]" using map_add_upt[of ?a n] by (simp add: add.commute)
  have top: "map (\<lambda>j. length (encode (?a+j))) [0..<n]=map (\<lambda>j. Suc (length (encode j))) [0..<n]"
    by (rule map_cong[OF refl]; use fits in \<open>simp add: encode_prefix less_le_trans\<close>)
  have counted: "sum_list (map (\<lambda>j. Suc (length (encode j))) [0..<n])=cumulative n+n"
    using sum_successors[of "map ?f [0..<n]"] by (simp add: cumulative_def comp_def)
  have low: "sum_list (map ?f [0..<?a])=total_weight w" by (simp add: total_weight_def enumerate_def comp_def)
  show ?thesis by (simp only: cumulative_def cut map_append shift[symmetric] map_map comp_def sum_list_append top
    counted low; simp add: cumulative_def add.assoc)
qed
fun digit_sum :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "digit_sum seen []=0"
| "digit_sum seen (i#xs)=(let w=i-2 in ((2*w+2)*fib w+w*fib (Suc w)) div 5 + seen*fib i + digit_sum (Suc seen) xs)"
lemma digit_sum_correct:
  assumes "canonical xs" shows "digit_sum seen xs=cumulative (val_fib xs)+seen*val_fib xs"
using assms proof (induction xs arbitrary: seen)
  case Nil then show ?case by (simp add: cumulative_def)
next
  case (Cons i xs)
  let ?w="i-2"
  have lo: "2\<le>i" and tail: "bounded (i-1) xs" using Cons.prems unfolding canonical_def by auto
  have idx: "Suc (Suc ?w)=i" using lo by arith
  have bnd: "val_fib xs<fib (i-1)" by (rule value_bound[OF _ tail]) (use lo in arith)
  have back_index: "Suc ?w=i-1" using lo by arith
  have fits: "val_fib xs\<le>fib (Suc ?w)" using bnd by (simp only: back_index; arith)
  have block: "cumulative (fib i+val_fib xs)=total_weight ?w+cumulative (val_fib xs)+val_fib xs"
    using cumulative_block[OF fits] by (simp only: idx)
  have sum: "digit_sum (Suc seen) xs=cumulative (val_fib xs)+Suc seen*val_fib xs"
    by (rule Cons.IH, rule canonical_tail[OF Cons.prems])
  show ?case by (simp only: digit_sum.simps Let_def total_weight_formula[symmetric] val_fib.simps sum block;
      simp add: algebra_simps)
qed
lemma cumulative_from_digits: "digit_sum 0 (encode n)=cumulative n"
  using digit_sum_correct[OF encode_canonical, of 0 n] by (simp add: value_encode)

lemma maximal_weight_counts:
  "weight_count (2*m) m=Suc m \<and> weight_count (Suc (2*m)) (Suc m)=1"
proof -
  have diag: "(Suc m choose m)=Suc m" by (induction m) simp_all
  have a: "Suc (2*m)-m=Suc m" and b: "Suc (Suc (2*m))-Suc m=Suc m" by arith+
  show ?thesis by (simp only: weight_binomial a b diag binomial_n_n; simp)
qed
lemma cumulative_hundred: "cumulative 100=261"
  by (subst cumulative_from_digits[symmetric], subst encode_hundred, code_simp)

definition evaluate :: "int \<Rightarrow> nat list list \<Rightarrow> int" where
  "evaluate z rows=sum_list (map (\<lambda>xs. z^(length xs)) rows)"
definition prefix_eval where "prefix_eval z n=evaluate z (map encode [0..<n])"
lemma eval_append: "evaluate z (a@b)=evaluate z a+evaluate z b" by (simp add: evaluate_def)
lemma eval_prepend: "evaluate z (map ((#) i) rows)=z*evaluate z rows"
  by (induction rows) (simp_all add: evaluate_def algebra_simps)
fun width_poly :: "int \<Rightarrow> nat \<Rightarrow> int" where
  "width_poly z 0=1" | "width_poly z (Suc 0)=1+z"
| "width_poly z (Suc (Suc w))=width_poly z (Suc w)+z*width_poly z w"
lemma width_polynomial: "evaluate z (enumerate w)=width_poly z w"
proof (induction w rule: induction_two)
  case 1 have e: "enumerate 0=[[]]" unfolding enumerate_def by code_simp
  show ?case by (simp add: e evaluate_def)
next
  case 2 have e: "enumerate (Suc 0)=[[],[2]]" unfolding enumerate_def by code_simp
  show ?case by (simp add: e evaluate_def)
next
  case (3 w) then show ?case by (simp add: enumeration_split eval_append eval_prepend)
qed
lemma prefix_rows_block:
  assumes fits: "n\<le>fib (Suc w)"
  shows "map encode [0..<fib (Suc (Suc w))+n]=enumerate w@map ((#) (Suc (Suc w))) (map encode [0..<n])"
proof -
  let ?a="fib (Suc (Suc w))"
  have cut: "[0..<?a+n]=[0..<?a]@[?a..<?a+n]" by (rule upt_add_eq_append) simp
  have shift: "map (\<lambda>j. ?a+j) [0..<n]=[?a..<?a+n]" using map_add_upt[of ?a n] by (simp add: add.commute)
  have top: "map encode [?a..<?a+n]=map ((#) (Suc (Suc w))) (map encode [0..<n])"
    unfolding shift[symmetric] map_map comp_def by (rule map_cong[OF refl]; use fits in \<open>simp add: encode_prefix less_le_trans\<close>)
  show ?thesis by (simp only: cut map_append top enumerate_def)
qed
lemma prefix_polynomial_block:
  assumes fits: "n\<le>fib (Suc w)"
  shows "prefix_eval z (fib (Suc (Suc w))+n)=width_poly z w+z*prefix_eval z n"
  by (simp only: prefix_eval_def prefix_rows_block[OF fits] eval_append eval_prepend width_polynomial)
fun digit_eval :: "int \<Rightarrow> nat list \<Rightarrow> int" where
  "digit_eval z []=0" | "digit_eval z (i#xs)=width_poly z (i-2)+z*digit_eval z xs"
lemma digit_eval_correct: "canonical xs \<Longrightarrow> digit_eval z xs=prefix_eval z (val_fib xs)"
proof (induction xs)
  case Nil then show ?case by (simp add: prefix_eval_def evaluate_def)
next
  case (Cons i xs)
  have lo: "2\<le>i" and tail: "bounded (i-1) xs" using Cons.prems unfolding canonical_def by auto
  have idx: "Suc (Suc (i-2))=i" and pred: "Suc (i-2)=i-1" using lo by arith+
  have bound: "val_fib xs<fib (i-1)" by (rule value_bound[OF _ tail]) (use lo in arith)
  have fits: "val_fib xs\<le>fib (Suc (i-2))" using bound by (simp only: pred; arith)
  from prefix_polynomial_block[OF fits, of z] show ?case using Cons.IH[OF canonical_tail[OF Cons.prems]]
    by (simp only: idx digit_eval.simps val_fib.simps)
qed
lemma prefix_from_digits: "prefix_eval z n=digit_eval z (encode n)" using digit_eval_correct[OF encode_canonical] value_encode by metis

definition even_below where "even_below n=length (filter (\<lambda>xs. even (length xs)) (map encode [0..<n]))"
lemma signed_count:
  "evaluate (-1) rows=2*int (length (filter (\<lambda>xs. even (length xs)) rows))-int (length rows)"
  by (induction rows) (auto simp: evaluate_def minus_one_power_iff split: if_splits)
lemma parity_difference: "prefix_eval (-1) n=2*int (even_below n)-int n" by (simp add: prefix_eval_def signed_count even_below_def)
lemma parity_shift_three: "width_poly (-1) (w+3)= -width_poly (-1) w"
  by (simp add: numeral_eq_Suc)
lemma parity_period_six: "width_poly (-1) (w+6)=width_poly (-1) w"
proof -
  have six: "w+6=w+3+3" by simp
  show ?thesis by (simp only: six parity_shift_three minus_minus)
qed
definition phase :: "nat \<Rightarrow> int" where
  "phase w=(if w mod 6=0 \<or> w mod 6=5 then 1 else if w mod 6=2 \<or> w mod 6=3 then -1 else 0)"
lemma parity_cycle: "width_poly (-1) w=phase w"
proof -
  have fold: "width_poly (-1) (r+6*k)=width_poly (-1) r" for r k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k) have "r+6*Suc k=(r+6*k)+6" by simp
    with Suc show ?case using parity_period_six by metis
  qed
  have eq: "width_poly (-1) w=width_poly (-1) (w mod 6)" using fold[of "w mod 6" "w div 6"] by simp
  have seeds: "width_poly (-1) 0=1" "width_poly (-1) 1=0" "width_poly (-1) 2= -1"
    "width_poly (-1) 3= -1" "width_poly (-1) 4=0" "width_poly (-1) 5=1" by code_simp+
  have "w mod 6<6" by simp
  then consider "w mod 6=0" | "w mod 6=1" | "w mod 6=2" | "w mod 6=3" | "w mod 6=4" | "w mod 6=5" by arith
  then have "width_poly (-1) (w mod 6)=phase w" by cases (simp_all add: phase_def seeds)
  with eq show ?thesis by (rule trans)
qed
lemma fibonacci_parity_balance: "2*int (even_below (fib (Suc (Suc w))))-int (fib (Suc (Suc w)))=phase w"
  by (simp only: parity_difference[symmetric] parity_cycle[symmetric] width_polynomial[symmetric] prefix_eval_def enumerate_def)
lemma parity_digit_bound: "abs (digit_eval (-1) xs) \<le> int (length xs)"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons i xs)
  have b: "abs (phase (i-2))\<le>1" by (simp add: phase_def)
  have step: "abs (phase (i-2)-digit_eval (-1) xs)\<le>abs (phase (i-2))+abs (digit_eval (-1) xs)" by (rule abs_triangle_ineq4)
  show ?case using Cons.IH b step by (simp add: parity_cycle; linarith)
qed
lemma prefix_parity_bound: "abs (2*int (even_below n)-int n) \<le> int (length (encode n))"
  by (simp only: parity_difference[symmetric] prefix_from_digits; rule parity_digit_bound)

fun parity_chain :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "parity_chain b 0=[]" | "parity_chain b (Suc m)=(6*m+b+3)#(6*m+b)#parity_chain b m"
lemma parity_chain_valid: "2\<le>b \<Longrightarrow> bounded (6*m+b-1) (parity_chain b m) \<and> length (parity_chain b m)=2*m"
proof (induction m)
  case 0 then show ?case by simp
next
  case (Suc m)
  have ih: "bounded (6*m+b-1) (parity_chain b m)" "length (parity_chain b m)=2*m"
    using Suc.IH[OF Suc.prems] by auto
  have top: "6*m+b+3 < 6*Suc m+b-1" and gap: "6*m+b < 6*m+b+3-1" by arith+
  show ?case using Suc.prems top gap ih by (simp only: parity_chain.simps bounded.simps length_Cons; arith)
qed
lemma parity_chain_values:
  "digit_eval (-1) (parity_chain 5 m)=2*int m \<and> digit_eval (-1) (parity_chain 2 m)= -2*int m"
proof (induction m)
  case 0 then show ?case by simp
next
  case (Suc m)
  have a: "6*m+5+3-2=(Suc m)*6" and b: "6*m+5-2=3+m*6"
    and c: "6*m+2+3-2=3+m*6" and d: "6*m+2-2=m*6" by arith+
  show ?case using Suc.IH by (simp only: parity_chain.simps digit_eval.simps parity_cycle phase_def a b c d
    mod_mult_self1 mod_mult_self1_is_0 mod_mult_self2_is_0; simp add: algebra_simps)
qed
lemma parity_bound_attained:
  "\<exists>a b. length (encode a)=2*m \<and> length (encode b)=2*m \<and>
    2*int (even_below a)-int a=2*int m \<and> 2*int (even_below b)-int b= -2*int m"
proof -
  let ?x="parity_chain 5 m" and ?y="parity_chain 2 m"
  have x: "canonical ?x" and y: "canonical ?y" and len: "length ?x=2*m" "length ?y=2*m"
    using parity_chain_valid[of 5 m] parity_chain_valid[of 2 m] unfolding canonical_def by auto
  show ?thesis by (rule exI[of _ "val_fib ?x"], rule exI[of _ "val_fib ?y"],
    simp only: parity_difference[symmetric] prefix_from_digits encode_value[OF x] encode_value[OF y] len;
    use parity_chain_values[of m] in blast)
qed
lemma parity_extend:
  assumes "canonical xs" "-1\<le>s" "s\<le>1"
  shows "\<exists>i. canonical (i#xs) \<and> digit_eval (-1) (i#xs)=s-digit_eval (-1) xs"
proof -
  obtain cap where cap: "bounded cap xs" using assms unfolding canonical_def by blast
  have step: "phase (6*cap+r)=s \<Longrightarrow> ?thesis" for r
  proof -
    assume hit: "phase (6*cap+r)=s"
    let ?i="6*cap+r+2"
    have tail: "bounded (?i-1) xs" by (rule widen[OF cap]; arith)
    have valid: "bounded (Suc ?i) (?i#xs)" using tail by simp
    have eq: "digit_eval (-1) (?i#xs)=s-digit_eval (-1) xs" by (simp add: parity_cycle hit)
    show ?thesis using valid eq unfolding canonical_def by blast
  qed
  have rem: "(6*cap+r) mod 6 = r mod 6" for r by (simp add: add.commute mult.commute)
  have phases: "phase (6*cap+2)= -1" "phase (6*cap+1)=0" "phase (6*cap+0)=1"
    by (simp only: phase_def rem; simp)+
  from assms consider "s= -1" | "s=0" | "s=1" by arith
  then show ?thesis using step[of 2] step[of 1] step[of 0] phases by cases metis+
qed

lemma parity_digit_spectrum: "-int k \<le> d \<Longrightarrow> d \<le> int k \<Longrightarrow>
  \<exists>xs. canonical xs \<and> length xs=k \<and> digit_eval (-1) xs=d"
proof (induction k arbitrary: d)
  case 0 then have "d=0" by simp
  then show ?case by (rule_tac x="[]" in exI; simp add: canonical_def)
next
  case (Suc k)
  let ?s="if d<0 then (-1::int) else if 0<d then 1 else 0"
  have s: "-1\<le>?s" "?s\<le>1" by simp_all
  have lo: "-int k\<le>?s-d" and hi: "?s-d\<le>int k" using Suc.prems by (auto split: if_splits; arith)+
  obtain xs where tail: "canonical xs" and len: "length xs=k" and val: "digit_eval (-1) xs=?s-d"
    using Suc.IH[OF lo hi] by blast
  obtain i where valid: "canonical (i#xs)" and eq: "digit_eval (-1) (i#xs)=?s-digit_eval (-1) xs"
    using parity_extend[OF tail s] by blast
  show ?case by (rule exI[of _ "i#xs"]; simp only: valid length_Cons len eq val; simp)
qed

lemma prefix_parity_spectrum:
  "(\<exists>n. length (encode n)=k \<and> 2*int (even_below n)-int n=d) \<longleftrightarrow> abs d\<le>int k"
proof
  assume "\<exists>n. length (encode n)=k \<and> 2*int (even_below n)-int n=d"
  then show "abs d\<le>int k" using prefix_parity_bound by metis
next
  assume "abs d\<le>int k"
  then have lo: "-int k\<le>d" and hi: "d\<le>int k" by linarith+
  obtain xs where valid: "canonical xs" and len: "length xs=k" and eq: "digit_eval (-1) xs=d"
    using parity_digit_spectrum[OF lo hi] by blast
  show "\<exists>n. length (encode n)=k \<and> 2*int (even_below n)-int n=d"
    by (rule exI[of _ "val_fib xs"]; simp only: parity_difference[symmetric] prefix_from_digits
      encode_value[OF valid] len eq; simp)
qed
definition count_before where "count_before n k=length (filter (\<lambda>xs. length xs=k) (map encode [0..<n]))"
lemma count_block:
  assumes fits: "n\<le>fib (Suc w)"
  shows "count_before (fib (Suc (Suc w))+n) k=(Suc w-k choose k)+
    (case k of 0 \<Rightarrow> 0 | Suc j \<Rightarrow> count_before n j)"
proof -
  have eq: "length (filter (\<lambda>xs. length xs=k) (enumerate w))=(Suc w-k choose k)"
    using weight_binomial[of w k] unfolding weight_count_def .
  show ?thesis using eq by (cases k; simp add: count_before_def prefix_rows_block[OF fits] filter_map comp_def)
qed

fun digit_count :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "digit_count [] k=0"
| "digit_count (i#xs) k=(Suc (i-2)-k choose k)+(case k of 0 \<Rightarrow> 0 | Suc j \<Rightarrow> digit_count xs j)"
lemma digit_count_correct: "canonical xs \<Longrightarrow> digit_count xs k=count_before (val_fib xs) k"
proof (induction xs arbitrary: k)
  case Nil then show ?case by (simp add: count_before_def)
next
  case (Cons i xs)
  have lo: "2\<le>i" and tail: "bounded (i-1) xs" using Cons.prems unfolding canonical_def by auto
  have idx: "Suc (Suc (i-2))=i" and pred: "Suc (i-2)=i-1" using lo by arith+
  have bound: "val_fib xs<fib (i-1)" by (rule value_bound[OF _ tail]) (use lo in arith)
  have fits: "val_fib xs\<le>fib (Suc (i-2))" using bound by (simp only: pred; arith)
  from count_block[OF fits, of k] show ?case using Cons.IH[OF canonical_tail[OF Cons.prems]]
    by (cases k; simp only: idx digit_count.simps val_fib.simps nat.case)
qed
lemma count_from_digits: "count_before n k=digit_count (encode n) k"
  using digit_count_correct[OF encode_canonical] value_encode by metis
lemma count_hundred: "map (count_before 100) [0..<6]=[1,10,33,40,15,1]"
proof -
  have eq: "count_before 100 k=digit_count [11,6,4] k" for k by (simp only: count_from_digits encode_hundred)
  have fn: "count_before 100=digit_count [11,6,4]" by (rule ext; rule eq)
  show ?thesis by (simp only: fn; code_simp)
qed

lemma count_next: "count_before (Suc n) k=count_before n k+(if length (encode n)=k then 1 else 0)"
  by (simp add: count_before_def)
lemma count_mono: "a\<le>b \<Longrightarrow> count_before a k\<le>count_before b k"
  by (induction rule: inc_induct) (auto simp: count_next)
lemma count_strict:
  assumes "a<b" "length (encode a)=k"
  shows "count_before a k<count_before b k"
proof -
  have "count_before (Suc a) k\<le>count_before b k" by (rule count_mono; use assms in arith)
  then show ?thesis using assms by (simp add: count_next)
qed
lemma rank_exists: "r<count_before n k \<Longrightarrow>
    \<exists>a. a<n \<and> length (encode a)=k \<and> count_before a k=r"
proof (induction n)
  case 0 then show ?case by (simp add: count_before_def)
next
  case (Suc n)
  show ?case
  proof (cases "r<count_before n k")
    case True then show ?thesis using Suc.IH less_SucI by blast
  next
    case False then have "length (encode n)=k \<and> count_before n k=r"
      using Suc.prems by (auto simp: count_next split: if_splits)
    then show ?thesis by blast
  qed
qed
lemma rank_unique: "r<count_before n k \<longleftrightarrow> (\<exists>!a. a<n \<and> length (encode a)=k \<and> count_before a k=r)"
proof
  assume "r<count_before n k"
  then obtain a where a: "a<n" "length (encode a)=k" "count_before a k=r" using rank_exists by blast
  show "\<exists>!a. a<n \<and> length (encode a)=k \<and> count_before a k=r"
  proof (rule ex1I[of _ a])
    show "a<n \<and> length (encode a)=k \<and> count_before a k=r" using a by blast
  next
    fix b assume "b<n \<and> length (encode b)=k \<and> count_before b k=r"
    then show "b=a" using a count_strict[of a b k] count_strict[of b a k] by presburger
  qed
next
  assume "\<exists>!a. a<n \<and> length (encode a)=k \<and> count_before a k=r"
  then show "r<count_before n k" using count_strict by blast
qed
lemma count_fibonacci: "count_before (fib (Suc (Suc w))) k=(Suc w-k choose k)"
  using weight_binomial[of w k] by (simp only: count_before_def weight_count_def enumerate_def)

fun comb_rank :: "nat list \<Rightarrow> nat" where
  "comb_rank []=0" | "comb_rank (i#xs)=(i-2-length xs choose Suc (length xs))+comb_rank xs"
lemma combinadic_sum: "digit_count xs (length xs)=comb_rank xs" by (induction xs) simp_all
lemma combinadic_rank: "canonical xs \<Longrightarrow> count_before (val_fib xs) (length xs)=comb_rank xs"
  by (simp only: digit_count_correct[symmetric] combinadic_sum)

fun unrank :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "unrank 0 k r=0"
| "unrank (Suc 0) k r=(if k=0 then 0 else 1)"
| "unrank (Suc (Suc w)) k r=(let cut=(Suc (Suc w)-k choose k) in
    if r<cut then unrank (Suc w) k r else fib (Suc (Suc (Suc w)))+unrank w (k-1) (r-cut))"
lemma unrank_inverse:
  "n<fib (Suc (Suc w)) \<Longrightarrow> length (encode n)=k \<Longrightarrow> unrank w k (count_before n k)=n"
proof (induction w arbitrary: n k rule: induction_two)
  case 1 then show ?case by (simp add: fib_step)
next
  case 2
  have bound: "n<2" using "2.prems"(1) by (simp add: fib_step)
  have e: "encode 0=[]" "encode (Suc 0)=[2]" unfolding encode_def cutoff_def by code_simp+
  have ends: "unrank (Suc 0) (length (encode 0)) r=0"
    "unrank (Suc 0) (length (encode (Suc 0))) r=Suc 0" for r by (simp_all add: e)
  have "n=0 \<or> n=Suc 0" using bound by arith
  then show ?case using ends "2.prems"(2) by metis
next
  case (3 w)
  let ?p="fib (Suc (Suc (Suc w)))" and ?s="(Suc (Suc w)-k choose k)"
  have cuts: "count_before ?p k=?s" by (rule count_fibonacci)
  show ?case
  proof (cases "n<?p")
    case True
    have "count_before n k<?s" using count_strict[OF True "3.prems"(2)] by (simp only: cuts)
    then show ?thesis using "3.IH"(2)[OF True "3.prems"(2)] by (simp only: unrank.simps Let_def if_True)
  next
    case False
    let ?t="n-?p"
    have eq: "n=?p+?t" using False by arith
    have fits: "?t<fib (Suc (Suc w))" using "3.prems"(1) False
      by (subst (asm) fib_step[of "Suc (Suc w)"]; arith)
    have digits: "encode n=Suc (Suc (Suc w))#encode ?t" using encode_prefix[OF fits] eq by metis
    have len: "Suc (length (encode ?t))=k" using "3.prems"(2) by (simp only: digits length_Cons)
    have rank: "count_before n k=?s+count_before ?t (k-1)"
    proof -
      have block: "count_before n k=?s+(case k of 0 \<Rightarrow> 0 | Suc j \<Rightarrow> count_before ?t j)"
        using count_block[OF less_imp_le[OF fits], of k] by (simp only: eq[symmetric])
      from block len show ?thesis by (cases k; simp)
    qed
    have low: "unrank w (k-1) (count_before ?t (k-1))=?t" by (rule "3.IH"(1)[OF fits]; use len in arith)
    have skip: "\<not> count_before n k < ?s" and rem: "count_before n k-?s=count_before ?t (k-1)"
      using rank by arith+
    show ?thesis by (simp only: unrank.simps Let_def if_not_P[OF skip] rem low eq[symmetric])
  qed
qed

definition select_before where
  "select_before n k r=(if r<digit_count (encode n) k then Some (unrank (cutoff n) k r) else None)"
lemma select_spec: "select_before n k r=Some a \<longleftrightarrow>
    a<n \<and> length (encode a)=k \<and> count_before a k=r"
proof (cases "r<count_before n k")
  case True
  obtain x where x: "x<n" "length (encode x)=k" "count_before x k=r"
    and uniq: "\<And>b. b<n \<and> length (encode b)=k \<and> count_before b k=r \<Longrightarrow> b=x"
    using rank_unique[of r n k] True by blast
  have small: "x<fib (Suc (Suc (cutoff n)))" using x(1) cutoff_spec[of n] by arith
  have inv: "unrank (cutoff n) k r=x" using unrank_inverse[OF small x(2)] by (simp only: x(3))
  have selected: "select_before n k r=Some x"
    by (simp only: select_before_def count_from_digits[symmetric] if_P[OF True] inv)
  show ?thesis by (simp only: selected option.inject; use x uniq[of a] in blast)
next
  case False
  have miss: "select_before n k r=None"
    by (simp only: select_before_def count_from_digits[symmetric] if_not_P[OF False])
  show ?thesis using False count_strict[of a n k] by (simp only: miss option.distinct; presburger)
qed
lemma select_out_of_range: "select_before n k r=None \<longleftrightarrow> count_before n k\<le>r"
  by (simp add: select_before_def count_from_digits split: if_splits)
lemma select_hundred:
  "select_before 100 3 0=Some 12 \<and> select_before 100 3 39=Some 99 \<and> select_before 100 3 40=None"
  unfolding select_before_def encode_def cutoff_def by code_simp

lemma value_append: "val_fib (xs@ys)=val_fib xs+val_fib ys"
  by (induction xs) (simp_all add: add.assoc)

lemma prefix_tail_bound: "bounded t ((xs@[i])@ys) \<longleftrightarrow> bounded t (xs@[i]) \<and> bounded (i-1) ys"
  by (induction xs arbitrary: t) auto
lemma last_index_min: "bounded t (xs@[i]) \<Longrightarrow> 2\<le>i"
  by (induction xs arbitrary: t) auto

lemma prefix_completion:
  assumes "canonical (xs@[i])" "r<fib(i-1)"
  shows "encode (val_fib (xs@[i])+r)=(xs@[i])@encode r"
proof -
  obtain t where pre: "bounded t (xs@[i])" using assms(1) unfolding canonical_def by blast
  have pos: "0<i-1" using last_index_min[OF pre] by arith
  have tail: "bounded (i-1) (encode r)" using bounded_iff[OF encode_canonical pos, of r] assms(2) by (simp add: value_encode)
  have full: "canonical ((xs@[i])@encode r)" unfolding canonical_def
    using prefix_tail_bound[of t xs i "encode r"] pre tail by blast
  show ?thesis using encode_value[OF full] by (simp only: value_append value_encode)
qed

lemma prefix_interval:
  assumes "canonical (xs@[i])"
  shows "(\<exists>ys. encode n=(xs@[i])@ys) \<longleftrightarrow> val_fib (xs@[i])\<le>n \<and> n<val_fib (xs@[i])+fib(i-1)"
proof
  assume "\<exists>ys. encode n=(xs@[i])@ys"
  then obtain ys where eq: "encode n=(xs@[i])@ys" by blast
  obtain t where full: "bounded t ((xs@[i])@ys)" using encode_canonical[of n] unfolding canonical_def eq by blast
  have pre: "bounded t (xs@[i])" and tail: "bounded (i-1) ys" using prefix_tail_bound full by blast+
  have pos: "0<i-1" using last_index_min[OF pre] by arith
  have sum: "n=val_fib (xs@[i])+val_fib ys" using arg_cong[OF eq, of val_fib] by (simp only: value_append value_encode)
  show "val_fib (xs@[i])\<le>n \<and> n<val_fib (xs@[i])+fib(i-1)" using sum value_bound[OF pos tail] by arith
next
  assume bounds: "val_fib (xs@[i])\<le>n \<and> n<val_fib (xs@[i])+fib(i-1)"
  let ?r="n-val_fib(xs@[i])"
  have small: "?r<fib(i-1)" using bounds by arith
  have sum: "val_fib(xs@[i])+?r=n" using bounds by arith
  show "\<exists>ys. encode n=(xs@[i])@ys" using prefix_completion[OF assms small] sum by metis
qed

lemma prefix_interval_example: "(\<exists>ys. encode n=[11,6]@ys) \<longleftrightarrow> 97\<le>n \<and> n<102"
proof -
  have pre: "bounded 12 ([11]@[6])" by code_simp
  have can: "canonical ([11]@[6])" using pre unfolding canonical_def by blast
  have s: "val_fib ([11]@[6])=97" by code_simp
  have f: "fib(6-1)=5" by code_simp
  show ?thesis using prefix_interval[OF can, of n] by (simp only: s f; simp)
qed

lemma prefix_count_shift:
  assumes can: "canonical (xs@[i])" and fits: "r\<le>fib(i-1)"
  shows "count_before (val_fib(xs@[i])+r) (length(xs@[i])+k) =
    count_before (val_fib(xs@[i])) (length(xs@[i])+k) + count_before r k"
  using fits
proof (induction r)
  case 0 show ?case by (simp add: count_before_def)
next
  case (Suc r)
  have small: "r<fib(i-1)" using Suc.prems by arith
  note ih = Suc.IH[OF less_imp_le[OF small]]
  show ?case using ih by (simp add: count_next prefix_completion[OF can small] add.assoc)
qed

lemma prefix_weight_count:
  assumes can: "canonical (xs@[i])"
  shows "count_before (val_fib(xs@[i])+fib(i-1)) (length(xs@[i])+k) =
    count_before (val_fib(xs@[i])) (length(xs@[i])+k) + (Suc(i-3)-k choose k)"
proof -
  have lo: "2\<le>i" using can last_index_min unfolding canonical_def by blast
  have eq: "fib(i-1)=fib(Suc(Suc(i-3)))"
  proof (cases "i=2")
    case True then show ?thesis by (simp add: fib_def)
  next
    case False then have "i-1=Suc(Suc(i-3))" using lo by arith
    then show ?thesis by simp
  qed
  show ?thesis using prefix_count_shift[OF can order_refl, where k=k]
    by (simp only: eq count_fibonacci)
qed

lemma prefix_select_shift:
  assumes can: "canonical (xs@[i])" and hit: "select_before (fib(i-1)) k r=Some a"
  shows "select_before (val_fib(xs@[i])+fib(i-1)) (length(xs@[i])+k)
    (count_before (val_fib(xs@[i])) (length(xs@[i])+k)+r)=Some (val_fib(xs@[i])+a)"
proof -
  have small: "a<fib(i-1)" and len: "length (encode a)=k" and rank: "count_before a k=r"
    using hit select_spec by blast+
  note counts = prefix_count_shift[OF can less_imp_le[OF small], where k=k]
  show ?thesis using small counts by (simp add: select_spec prefix_completion[OF can small] len rank)
qed

end
