module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import Papers.arxiv_2609_26134.PrescribedForests
public import Papers.arxiv_2609_26134.RationalEnclosures
public import Papers.arxiv_2609_26134.PeelingAndMarking
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Verified Small Tables, Kernel Ratio Bounds, and Analytic Estimates

This module develops the verified small-index lookup tables for $A(0..60)$ and $S_c(0..40)$, the
Stirling and exponential kernel-ratio estimates, and the analytic parts of the lower, upper, and
degree-square bounds for the uniform random forest of $K_n$, proved under standard Lean axioms:

* Verified lookup tables `smallForestCount` ($0 \le m \le 60$) and `smallSumComp`
  ($0 \le m \le 40$), proved equal to `forestCount` and `sumComp` via `forestCount_recurrence`
  and `sumComp_recurrence`.
* Stirling kernel upper bound (`peelKernel_le_stirling`), exponential upper bounds for $R_m(n)$
  and $\rho_m(n)$ (`kernelRatio_le_exp`, `shiftedKernelRatio_le_exp`), exponential lower bound for
  $R_m(n)$ (`exp_le_kernelRatio`), positivity thresholds (`one_le_kernelRatio_of_thresh`,
  `one_le_shiftedKernelRatio_of_thresh`), and explicit finite thresholds `thmL_thresh_holds`
  ($n \ge 481$, $m \le 60$, sharp at $n = 480$) and `thmMean_thresh_holds` ($n \ge 651$,
  $k \le 40$).
* Analytic lower bound $a_n \ge 1.647767$ for all $n \ge 481$ (`normForestCount_ge_of_ge_481`) via
  the certified rational sum `thmLLowerRat`, and the strong-induction upper bound $a_n \le 17/10$
  for $n \ge 81$ (`normForestCount_le_seventeen_tenths_of_base`) from base ranges $[61, 80]$ and
  $[81, 500]$.

The Section 6 analytic degree-square estimate lives in `DegreeSquareAnalytic`.

## Source correspondence

* `arXiv:2609.26134v1`, Section 4 (Lemmas 4.3–4.5, Theorems 4.6–4.7) and Section 5 (threshold for
  $n \ge 651$).
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

/-! ### Verified lookup tables for $A(0..60)$ and $S_c(0..40)$ -/

/-- Exact precomputed table of forest counts $A(m)$ for $0 \le m \le 60$. -/
@[expose]
def smallForestTable : List ℕ := [
  1, 1, 2, 7, 38, 291, 2932, 36961, 561948, 10026505, 205608536, 4767440679, 123373203208,
  3525630110107, 110284283006640, 3748357699560961, 137557910094840848, 5421179050350334929,
  228359487335194570528, 10239206473040881277575, 486909744862576654283616,
  24476697610849074911900371, 1296922170326967017021456192, 72242343946250474765375216097,
  4220408604052795050630693937600, 258025823948690959340164992423001,
  16476325133131206856388531345000832, 1096881543024898799690775415474876711,
  76004217718178366542848556101866327168, 5473008907162709455528258930972402876875,
  408984076814029731704350471276025925634816, 31674066625509385503441713313822611384456449,
  2539121006706501638953040655957777529741525248, 210448437771390075874655818641283951798000534177,
  18014554398401994401280514820607120389161144640000,
  1591031594400399149829772915463232434772805778952711,
  144843839212217108565485354600041792118317962277078528,
  13580003164520072975780509484746893103787514964163103619,
  1310126205505605723997336411829960597956848494863750099968,
  129955569504936952413220452653191279554745412199312743190625,
  13243991168880603155325429338360607646393112302746278349249536,
  1385721586909196782348257589967274121870199006185792321245761961,
  148755468146911266563355013824967749924275716896300570798706972672,
  16373109147732846536809477599916599203504330640382168907710598929447,
  1846654426708326589184814116080713622013989184694166049705660294400000,
  213296622171581665323112400050020926024344160256780036558858485402916091,
  25216543235675810984301757332302612935373613594618586956312603844490473472,
  3049724781545496372926386501874589938648622813317840151762101172586295809281,
  377128865805339003771241117676891127437438737062492990127786854652378094768128,
  47660981521661488211871787014579589281710272805545942944454418391351125432640625,
  6152891498943156906415887690546641374582261000770709509779186337583122536547557376,
  811046891914655507424703693994519277732422442562236315293781902203161463974805118599,
  1091134616475829982112826728957529975 * 10 ^ 50 +
    35575207434574424427939038181241189798808497512448,
  149761088554067929379861408809555150319 * 10 ^ 50 +
    76015831217321410893078859754392607180975295705907,
  20962231192695621292885222983753924824782 * 10 ^ 50 +
    48725168070778587442941656427929251908703488000000,
  2991093752791071905580747021340133680501141 * 10 ^ 50 +
    87960361694915356067614301300704244432408193743841,
  434929502103746049535497909433808029278401888 * 10 ^ 50 +
    73842177709681119412361820697421332584998429114368,
  64424668980089553388493296786989396185307288906 * 10 ^ 50 +
    41560340335514516770224718489611514991119969373689,
  9718152201166668314045681360072101287224433828111 * 10 ^ 50 +
    44320247478582122576360713799693568356962238824448,
  1492355475532339327136396859513460683980532000899211 * 10 ^ 50 +
    98553121395420584159958612847712507643309982734375,
  233228608871146788669559802577561061497492586767010639 * 10 ^ 50 +
    98880383132839912893055466001229667987615304155136]

/-- Unfolding identity for `smallForestTable`. -/
theorem smallForestTable_def : smallForestTable = [
  1, 1, 2, 7, 38, 291, 2932, 36961, 561948, 10026505, 205608536, 4767440679, 123373203208,
  3525630110107, 110284283006640, 3748357699560961, 137557910094840848, 5421179050350334929,
  228359487335194570528, 10239206473040881277575, 486909744862576654283616,
  24476697610849074911900371, 1296922170326967017021456192, 72242343946250474765375216097,
  4220408604052795050630693937600, 258025823948690959340164992423001,
  16476325133131206856388531345000832, 1096881543024898799690775415474876711,
  76004217718178366542848556101866327168, 5473008907162709455528258930972402876875,
  408984076814029731704350471276025925634816, 31674066625509385503441713313822611384456449,
  2539121006706501638953040655957777529741525248, 210448437771390075874655818641283951798000534177,
  18014554398401994401280514820607120389161144640000,
  1591031594400399149829772915463232434772805778952711,
  144843839212217108565485354600041792118317962277078528,
  13580003164520072975780509484746893103787514964163103619,
  1310126205505605723997336411829960597956848494863750099968,
  129955569504936952413220452653191279554745412199312743190625,
  13243991168880603155325429338360607646393112302746278349249536,
  1385721586909196782348257589967274121870199006185792321245761961,
  148755468146911266563355013824967749924275716896300570798706972672,
  16373109147732846536809477599916599203504330640382168907710598929447,
  1846654426708326589184814116080713622013989184694166049705660294400000,
  213296622171581665323112400050020926024344160256780036558858485402916091,
  25216543235675810984301757332302612935373613594618586956312603844490473472,
  3049724781545496372926386501874589938648622813317840151762101172586295809281,
  377128865805339003771241117676891127437438737062492990127786854652378094768128,
  47660981521661488211871787014579589281710272805545942944454418391351125432640625,
  6152891498943156906415887690546641374582261000770709509779186337583122536547557376,
  811046891914655507424703693994519277732422442562236315293781902203161463974805118599,
  1091134616475829982112826728957529975 * 10 ^ 50 +
    35575207434574424427939038181241189798808497512448,
  149761088554067929379861408809555150319 * 10 ^ 50 +
    76015831217321410893078859754392607180975295705907,
  20962231192695621292885222983753924824782 * 10 ^ 50 +
    48725168070778587442941656427929251908703488000000,
  2991093752791071905580747021340133680501141 * 10 ^ 50 +
    87960361694915356067614301300704244432408193743841,
  434929502103746049535497909433808029278401888 * 10 ^ 50 +
    73842177709681119412361820697421332584998429114368,
  64424668980089553388493296786989396185307288906 * 10 ^ 50 +
    41560340335514516770224718489611514991119969373689,
  9718152201166668314045681360072101287224433828111 * 10 ^ 50 +
    44320247478582122576360713799693568356962238824448,
  1492355475532339327136396859513460683980532000899211 * 10 ^ 50 +
    98553121395420584159958612847712507643309982734375,
  233228608871146788669559802577561061497492586767010639 * 10 ^ 50 +
    98880383132839912893055466001229667987615304155136] := by rfl

/-- Exact precomputed table of component-sum values $S_c(m) = \sum_F c(F)$ for
$0 \le m \le 40$. -/
@[expose]
def smallSumCompTable : List ℕ := [
  0, 1, 3, 12, 68, 525, 5262, 65674, 987408, 17426565, 353759300, 8127640224, 208600774032,
  5917247520457, 183872561612040, 6212370268252950, 226762373954676608, 8893485959056048521,
  372980176625914811568, 16656844860594186642100, 789196576594282265505600,
  39539625102351936172946181, 2088594132041741295043406048, 116010324415217569014630190242,
  6759536165498543928951587193600, 412255292982314804426307795770125,
  26265075089949876284509160929223232, 1744859125117071574620150933159052104,
  120664994356072884812174133480246111488, 8672965702598991648508938308525957330625,
  646987101538136685421955775680427217334400, 50024900295276595666322941792504923005157934,
  4004059118423025168653741699437972015506911232, 331386990307950576452998183879176164055713056017,
  28328318833343466685700690453114427451685827040000,
  2498708976719128957590558749730850951496840378046300,
  227198810683566544035649354182051012554582330780525568,
  21276605960355686792348639588588755213475168051933807101,
  2050394045835058220662463160162726002423815796242559405568,
  203172179799337665233905110148164656773392690748665300056250,
  20684981162228991598870631140076931263786451159150627513651200]

/-- Unfolding identity for `smallSumCompTable`. -/
theorem smallSumCompTable_def : smallSumCompTable = [
  0, 1, 3, 12, 68, 525, 5262, 65674, 987408, 17426565, 353759300, 8127640224, 208600774032,
  5917247520457, 183872561612040, 6212370268252950, 226762373954676608, 8893485959056048521,
  372980176625914811568, 16656844860594186642100, 789196576594282265505600,
  39539625102351936172946181, 2088594132041741295043406048, 116010324415217569014630190242,
  6759536165498543928951587193600, 412255292982314804426307795770125,
  26265075089949876284509160929223232, 1744859125117071574620150933159052104,
  120664994356072884812174133480246111488, 8672965702598991648508938308525957330625,
  646987101538136685421955775680427217334400, 50024900295276595666322941792504923005157934,
  4004059118423025168653741699437972015506911232, 331386990307950576452998183879176164055713056017,
  28328318833343466685700690453114427451685827040000,
  2498708976719128957590558749730850951496840378046300,
  227198810683566544035649354182051012554582330780525568,
  21276605960355686792348639588588755213475168051933807101,
  2050394045835058220662463160162726002423815796242559405568,
  203172179799337665233905110148164656773392690748665300056250,
  20684981162228991598870631140076931263786451159150627513651200] := by rfl

/-- Fast computable forest count $A(m)$ for $0 \le m \le 60$ via table lookup. -/
@[expose]
def smallForestCount (m : ℕ) : ℕ := smallForestTable.getD m 0

theorem smallForestCount_def (m : ℕ) : smallForestCount m = smallForestTable.getD m 0 := by rfl

/-- Fast computable component-sum $S_c(m)$ for $0 \le m \le 40$ via table lookup. -/
@[expose]
def smallSumComp (m : ℕ) : ℕ := smallSumCompTable.getD m 0

theorem smallSumComp_def (m : ℕ) : smallSumComp m = smallSumCompTable.getD m 0 := by rfl

private def treeFormulaComp (k : ℕ) : ℕ := if k = 0 then 0 else if k ≤ 2 then 1 else k ^ (k - 2)
private theorem treeFormulaComp_eq (k : ℕ) : treeFormulaComp k = treeFormula k := by
  rw [treeFormulaComp, treeFormula_def]

private def pascalNextAux : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, x :: xs => (prev + x) :: pascalNextAux x xs

private def pascalNext (row : List ℕ) : List ℕ := pascalNextAux 0 row

private theorem pascalNextAux_length (prev : ℕ) (row : List ℕ) :
    (pascalNextAux prev row).length = row.length + 1 := by
  induction row generalizing prev <;> simp [pascalNextAux, *]

private theorem pascalNextAux_getD (prev : ℕ) (row : List ℕ) (k : ℕ) :
    (pascalNextAux prev row).getD k 0 =
      (if k = 0 then prev else row.getD (k - 1) 0) + row.getD k 0 := by
  induction row generalizing prev k with
  | nil => cases k <;> simp [pascalNextAux]
  | cons x xs ih => cases k with
    | zero => simp [pascalNextAux]
    | succ j => simp only [pascalNextAux, List.getD_cons_succ, ih x j]; cases j <;> simp

private def forestDot (k : ℕ) : List ℕ → List ℕ → ℕ
  | c :: cs, a :: as => c * treeFormulaComp k * a + forestDot (k + 1) cs as
  | _, _ => 0

private theorem forestDot_eq_sum (k : ℕ) (cs as : List ℕ) (h : cs.length = as.length) :
    forestDot k cs as =
      ∑ i ∈ Finset.range cs.length, cs.getD i 0 * treeFormula (k + i) * as.getD i 0 := by
  induction cs generalizing k as with
  | nil => simp [forestDot]
  | cons c cs ih => cases as with
    | nil => simp at h
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [forestDot, List.length_cons, Finset.sum_range_succ', add_zero,
        List.getD_cons_zero, List.getD_cons_succ, ih (k + 1) as h, treeFormulaComp_eq]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show k + (i + 1) = k + 1 + i by omega]

private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private structure ForestTableState where
  row : List ℕ
  forestsRev : List ℕ
  sumsRev : List ℕ

private def forestTableStep (st : ForestTableState) : ForestTableState :=
  let rowNext := pascalNext st.row
  { row := rowNext, forestsRev := forestDot 1 st.row st.forestsRev :: st.forestsRev,
    sumsRev := forestDot 1 rowNext.tail st.forestsRev :: st.sumsRev }

private def forestTableState : ℕ → ForestTableState
  | 0 => { row := [1], forestsRev := [1], sumsRev := [0] }
  | n + 1 => forestTableStep (forestTableState n)

private def fastForestTable (N : ℕ) : List ℕ := (forestTableState N).forestsRev.reverse
private def fastSumCompTable (N : ℕ) : List ℕ := (forestTableState N).sumsRev.reverse

private theorem forestTableState_inv (n : ℕ) :
    (forestTableState n).row.length = n + 1 ∧
      (∀ k, (forestTableState n).row.getD k 0 = n.choose k) ∧
      (forestTableState n).forestsRev.length = n + 1 ∧
      (∀ i ≤ n, (forestTableState n).forestsRev.getD i 0 = forestCount (n - i)) ∧
      (forestTableState n).sumsRev.length = n + 1 ∧
      (∀ i ≤ n, (forestTableState n).sumsRev.getD i 0 = sumComp (n - i)) := by
  induction n with
  | zero =>
    refine ⟨rfl, (fun k ↦ by cases k <;> simp [forestTableState]), rfl,
      (fun i hi ↦ by simp [Nat.le_zero.mp hi, forestTableState, forestCount_zero]),
      rfl, (fun i hi ↦ by simp [Nat.le_zero.mp hi, forestTableState, sumComp_zero])⟩
  | succ n ih =>
    obtain ⟨hrow_len, hrow_get, hA_len, hA_get, hS_len, hS_get⟩ := ih
    have haNext : forestDot 1 (forestTableState n).row (forestTableState n).forestsRev =
        forestCount (n + 1) := by
      rw [forestDot_eq_sum 1 _ _ (hrow_len.trans hA_len.symm), hrow_len,
        forestCount_recurrence (by omega), sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hrow_get i, hA_get i (by have := Finset.mem_range.mp hi; omega)]; simp [add_comm 1 i]
    have hrowNext_len : (pascalNext (forestTableState n).row).length = n + 2 := by
      rw [pascalNext, pascalNextAux_length, hrow_len]
    have hrowNext_get : ∀ k, (pascalNext (forestTableState n).row).getD k 0 =
        (n + 1).choose k := fun k ↦ by
      rw [pascalNext, pascalNextAux_getD]; cases k with
      | zero => rw [hrow_get 0]; simp
      | succ j => rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, hrow_get j,
          hrow_get (j + 1), Nat.choose_succ_succ, add_comm]
    have htail_len : (pascalNext (forestTableState n).row).tail.length = n + 1 := by
      rw [List.length_tail, hrowNext_len]; omega
    have htail_get : ∀ k, (pascalNext (forestTableState n).row).tail.getD k 0 =
        (n + 1).choose (k + 1) := fun k ↦ by
      cases hpn : pascalNext (forestTableState n).row with
      | nil => exact absurd (congrArg List.length hpn) (by simp [hrowNext_len])
      | cons x xs => simpa [hpn] using hrowNext_get (k + 1)
    have hsNext : forestDot 1 (pascalNext (forestTableState n).row).tail
        (forestTableState n).forestsRev = sumComp (n + 1) := by
      rw [forestDot_eq_sum 1 _ _ (htail_len.trans hA_len.symm), htail_len,
        sumComp_recurrence, sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [htail_get i, hA_get i (by have := Finset.mem_range.mp hi; omega)]; simp [add_comm 1 i]
    refine ⟨hrowNext_len, hrowNext_get, by simp [forestTableState, forestTableStep, hA_len],
      fun i hi ↦ ?_, by simp [forestTableState, forestTableStep, hS_len], fun i hi ↦ ?_⟩
    · cases i with
      | zero => simpa [forestTableState, forestTableStep] using haNext
      | succ j => simpa [forestTableState, forestTableStep,
          show n + 1 - (j + 1) = n - j by omega] using hA_get j (by omega)
    · cases i with
      | zero => simpa [forestTableState, forestTableStep] using hsNext
      | succ j => simpa [forestTableState, forestTableStep,
          show n + 1 - (j + 1) = n - j by omega] using hS_get j (by omega)

private theorem getD_reverse_eq {l : List ℕ} {n i : ℕ} (hlen : l.length = n + 1) (hi : i ≤ n) :
    l.reverse.getD i 0 = l.getD (n - i) 0 := by
  have hi_lt : i < l.reverse.length := by rw [List.length_reverse, hlen]; omega
  have hni_lt : n - i < l.length := by rw [hlen]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
    List.getElem?_eq_getElem hni_lt, Option.getD_some, List.getElem_reverse]
  congr 1; omega

private theorem smallForestTable_eq_fast : smallForestTable = fastForestTable 60 := by decide
private theorem smallSumCompTable_eq_fast : smallSumCompTable = fastSumCompTable 40 := by decide

/-- Exactness of the precomputed table `smallForestCount` for all $0 \le m \le 60$. -/
theorem smallForestCount_eq {m : ℕ} (hm : m ≤ 60) : smallForestCount m = forestCount m := by
  rw [smallForestCount_def, smallForestTable_eq_fast, fastForestTable]
  have hinv := forestTableState_inv 60
  rw [getD_reverse_eq hinv.2.2.1 hm, hinv.2.2.2.1 (60 - m) (by omega), Nat.sub_sub_self hm]

/-- Exactness of the precomputed table `smallSumComp` for all $0 \le m \le 40$. -/
theorem smallSumComp_eq {m : ℕ} (hm : m ≤ 40) : smallSumComp m = sumComp m := by
  rw [smallSumComp_def, smallSumCompTable_eq_fast, fastSumCompTable]
  have hinv := forestTableState_inv 40
  rw [getD_reverse_eq hinv.2.2.2.2.1 hm, hinv.2.2.2.2.2 (40 - m) (by omega), Nat.sub_sub_self hm]

/-! ### Section 4 kernel estimates and threshold lemmas -/

/-- Stirling upper bound on the peeling kernel $q_m(n)$ for $1 \le m \le n - 1$:
$q_m(n) \le \frac{n^{3/2}}{\sqrt{2\pi}\, m^{5/2} (n - m)^{3/2}}$. -/
theorem peelKernel_le_stirling {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 1) :
    peelKernel m n ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) *
      (m : ℝ) ^ (5 / 2 : ℝ) * ((n - m : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_real : ((n - 1).choose m : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) * (n.choose m : ℝ) := by
    have h1 := Nat.add_one_mul_choose_eq (n - 1) m
    rw [Nat.choose_succ_right_eq, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
    have hc : (n : ℝ) * ((n - 1).choose m : ℝ) = (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) := by
      exact_mod_cast h1
    field_simp; linarith [hc]
  have hfac_nn : 0 ≤ ((n - m : ℕ) : ℝ) / (n : ℝ) * (m : ℝ) ^ ((m : ℤ) - 2) *
      ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) / (n : ℝ) ^ ((n : ℤ) - 2) := by positivity
  rw [show peelKernel m n = (n.choose m : ℝ) * (((n - m : ℕ) : ℝ) / (n : ℝ) *
      (m : ℝ) ^ ((m : ℤ) - 2) * ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) /
        (n : ℝ) ^ ((n : ℤ) - 2)) by rw [peelKernel_def, hchoose_real]; ring]
  refine (mul_le_mul_of_nonneg_right (choose_le_stirling hm hmn) hfac_nn).trans_eq ?_
  have hn_split : (n : ℝ) ^ ((n : ℝ) + 1 / 2) =
      (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) * (n : ℝ) ^ ((n : ℤ) - 2) := by
    conv_rhs => arg 1; arg 2; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_intCast (n : ℝ) ((n : ℤ) - 2), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; push_cast; ring
  have hm_split : (m : ℝ) ^ ((m : ℝ) + 1 / 2) =
      (m : ℝ) ^ (5 / 2 : ℝ) * (m : ℝ) ^ ((m : ℤ) - 2) := by
    rw [← Real.rpow_intCast (m : ℝ) ((m : ℤ) - 2), ← Real.rpow_add hm_pos]; congr 1; push_cast; ring
  have hnm_split : ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℝ) + 1 / 2) =
      ((n - m : ℕ) : ℝ) ^ (3 / 2 : ℝ) * ((n - m : ℕ) : ℝ) *
        ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) := by
    conv_rhs => arg 1; arg 2; rw [← Real.rpow_one ((n - m : ℕ) : ℝ)]
    rw [← Real.rpow_intCast ((n - m : ℕ) : ℝ) (((n - m : ℕ) : ℤ) - 2),
      ← Real.rpow_add hnm_pos, ← Real.rpow_add hnm_pos]; congr 1; push_cast; ring
  rw [hn_split, hm_split, hnm_split]
  have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have : (n : ℝ) ^ ((n : ℤ) - 2) ≠ 0 := (zpow_pos hn_pos _).ne'
  have : (m : ℝ) ^ ((m : ℤ) - 2) ≠ 0 := (zpow_pos hm_pos _).ne'
  have : ((n - m : ℕ) : ℝ) ^ (((n - m : ℕ) : ℤ) - 2) ≠ 0 := (zpow_pos hnm_pos _).ne'
  field_simp

private theorem sum_Icc_cast (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private theorem sum_Icc_sq_cast (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

private theorem one_sub_div_pos {i n : ℕ} (hin : i < n) : 0 < 1 - (i : ℝ) / (n : ℝ) := by
  have hlt : (i : ℝ) / (n : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr
    (by exact_mod_cast hin)
  linarith

private theorem shiftedKernelRatio_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    0 < shiftedKernelRatio m n := by
  rw [shiftedKernelRatio_eq_prod hm hmn]; exact mul_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos
    fun i hi ↦ one_sub_div_pos (by have := (Finset.mem_Icc.mp hi).2; omega)))
    (pow_pos (one_sub_div_pos (by omega)) _)

private theorem kernelRatio_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    0 < kernelRatio m n := by
  rw [kernelRatio_eq_prod hm hmn]; exact mul_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos
    fun i hi ↦ one_sub_div_pos (by have := (Finset.mem_Icc.mp hi).2; omega)))
    (pow_pos (one_sub_div_pos (by omega)) _)

/-- Exponential upper bound for the shifted kernel ratio $\rho_m(n)$ for $1 \le m \le n - 2$. -/
theorem shiftedKernelRatio_le_exp {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    shiftedKernelRatio m n ≤ Real.exp (5 * (m : ℝ) / (2 * (n : ℝ)) +
      (m : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2) + (m : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
  rw [← Real.log_le_iff_le_exp (shiftedKernelRatio_pos hm hmn), shiftedKernelRatio_eq_prod hm hmn]
  have hprod_ne : ∏ i ∈ Finset.Icc 1 (m - 1), (1 - (i : ℝ) / (n : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i hi ↦
      one_sub_div_pos (by have := (Finset.mem_Icc.mp hi).2; omega)).ne'
  rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hprod_ne)
      (pow_pos (one_sub_div_pos (by omega)) _).ne',
    Real.log_mul (Real.exp_pos _).ne' hprod_ne, Real.log_exp,
    Real.log_prod fun i hi ↦ (one_sub_div_pos (by have := (Finset.mem_Icc.mp hi).2; omega)).ne',
    Real.log_pow]
  have hsum_le : ∑ i ∈ Finset.Icc 1 (m - 1), Real.log (1 - (i : ℝ) / (n : ℝ)) ≤
      -((m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ))) := by
    refine (Finset.sum_le_sum fun i hi ↦ log_one_sub_le_neg (by positivity) ?_).trans_eq ?_
    · linarith [one_sub_div_pos (i := i) (n := n) (by have := (Finset.mem_Icc.mp hi).2; omega)]
    · rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_Icc_cast, Nat.cast_sub hm]; ring
  have hlast := mul_le_mul_of_nonneg_left
    (log_one_sub_le_neg_sub_sq_div_two (by positivity : 0 ≤ (m : ℝ) / (n : ℝ))
      (by linarith [one_sub_div_pos (i := m) (n := n) (by omega)]))
    (Nat.cast_nonneg (n - m - 2))
  have hnm2 : ((n - m - 2 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega : m + 2 ≤ n), Nat.cast_add, Nat.cast_ofNat]; ring
  rw [hnm2] at hlast ⊢
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have halg : (m : ℝ) + -((m : ℝ) * ((m : ℝ) - 1) / (2 * (n : ℝ))) +
      ((n : ℝ) - (m : ℝ) - 2) * (-((m : ℝ) / (n : ℝ)) - ((m : ℝ) / (n : ℝ)) ^ 2 / 2) =
      5 * (m : ℝ) / (2 * (n : ℝ)) + (m : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2) +
        (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by field_simp; ring
  linarith

/-- Exponential upper bound for the kernel ratio $R_m(n)$ for $1 \le m \le n - 2$. -/
theorem kernelRatio_le_exp {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    kernelRatio m n ≤ Real.exp
      (3 * (m : ℝ) / (2 * (n : ℝ)) + (m : ℝ) ^ 2 * ((m : ℝ) + 2) / (2 * (n : ℝ) ^ 2)) := by
  have h1m_pos : 0 < 1 - (m : ℝ) / (n : ℝ) := one_sub_div_pos (by omega)
  have h1m_exp : 1 - (m : ℝ) / (n : ℝ) ≤ Real.exp (-((m : ℝ) / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-((m : ℝ) / (n : ℝ)))]
  rw [show kernelRatio m n = (1 - (m : ℝ) / (n : ℝ)) * shiftedKernelRatio m n by
    rw [shiftedKernelRatio_def, mul_div_cancel₀ _ h1m_pos.ne']]
  refine (mul_le_mul h1m_exp (shiftedKernelRatio_le_exp hm hmn)
    (shiftedKernelRatio_pos hm hmn).le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Exponential lower bound for the kernel ratio $R_m(n)$ for $1 \le m \le n - 2$. -/
theorem exp_le_kernelRatio {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    Real.exp (3 * (m : ℝ) / (2 * (n : ℝ)) -
        ((m : ℝ) + 1) ^ 3 / (6 * (n : ℝ) * ((n - m : ℕ) : ℝ))) ≤
      kernelRatio m n := by
  rw [← Real.exp_log (kernelRatio_pos hm hmn), Real.exp_le_exp, kernelRatio_eq_prod hm hmn]
  have hprod_ne : ∏ i ∈ Finset.Icc 1 m, (1 - (i : ℝ) / (n : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i hi ↦
      one_sub_div_pos (by have := (Finset.mem_Icc.mp hi).2; omega)).ne'
  rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' hprod_ne)
      (pow_pos (one_sub_div_pos (by omega)) _).ne',
    Real.log_mul (Real.exp_pos _).ne' hprod_ne, Real.log_exp,
    Real.log_prod fun i hi ↦ (one_sub_div_pos (by have := (Finset.mem_Icc.mp hi).2; omega)).ne',
    Real.log_pow]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlog_pt : ∀ {i : ℕ}, i ≤ m → -((i : ℝ) / (n : ℝ)) -
      (i : ℝ) ^ 2 / (2 * (n : ℝ) * ((n - m : ℕ) : ℝ)) ≤ Real.log (1 - (i : ℝ) / (n : ℝ)) :=
    fun {i} him ↦ by
    have hlog := neg_sub_sq_div_two_one_sub_le_log_one_sub
      (by positivity : 0 ≤ (i : ℝ) / (n : ℝ))
      (by linarith [one_sub_div_pos (i := i) (n := n) (by omega)])
    have hterm : ((i : ℝ) / (n : ℝ)) ^ 2 / (2 * (1 - (i : ℝ) / (n : ℝ))) =
        (i : ℝ) ^ 2 / (2 * (n : ℝ) * ((n - i : ℕ) : ℝ)) := by
      rw [show 1 - (i : ℝ) / (n : ℝ) = ((n - i : ℕ) : ℝ) / (n : ℝ) by
        rw [Nat.cast_sub (by omega), sub_div, div_self hn0]]; field_simp
    have hdiv : (i : ℝ) ^ 2 / (2 * (n : ℝ) * ((n - i : ℕ) : ℝ)) ≤
        (i : ℝ) ^ 2 / (2 * (n : ℝ) * ((n - m : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n - m ≤ n - i)) (by positivity))
    linarith
  have hsum_ge : -((m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ))) -
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (12 * (n : ℝ) * ((n - m : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.Icc 1 m, Real.log (1 - (i : ℝ) / (n : ℝ)) := by
    refine le_trans ?_ (Finset.sum_le_sum fun i hi ↦ hlog_pt (Finset.mem_Icc.mp hi).2)
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div,
      sum_Icc_cast, sum_Icc_sq_cast]; ring_nf; rfl
  have hlast_mul := mul_le_mul_of_nonneg_left (hlog_pt le_rfl) (Nat.cast_nonneg (n - m - 2))
  have hnm2 : ((n - m - 2 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega : m + 2 ≤ n), Nat.cast_add, Nat.cast_ofNat]; ring
  rw [hnm2] at hlast_mul ⊢; rw [mul_sub] at hlast_mul
  have hdrop : ((n : ℝ) - (m : ℝ) - 2) * ((m : ℝ) ^ 2 / (2 * (n : ℝ) * ((n - m : ℕ) : ℝ))) ≤
      (m : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    have hdiv_le : ((n : ℝ) - (m : ℝ) - 2) / ((n - m : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hnm_pos).mpr (by rw [Nat.cast_sub (by omega)]; linarith)
    rw [show ((n : ℝ) - (m : ℝ) - 2) * ((m : ℝ) ^ 2 / (2 * (n : ℝ) * ((n - m : ℕ) : ℝ))) =
        (((n : ℝ) - (m : ℝ) - 2) / ((n - m : ℕ) : ℝ)) * ((m : ℝ) ^ 2 / (2 * (n : ℝ))) by ring]
    simpa using mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ (m : ℝ) ^ 2 / (2 * (n : ℝ)))
  have hcubic : (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / (12 * (n : ℝ) * ((n - m : ℕ) : ℝ)) ≤
      ((m : ℝ) + 1) ^ 3 / (6 * (n : ℝ) * ((n - m : ℕ) : ℝ)) := by
    have hnum : (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) ^ 3 := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 6 * (n : ℝ) * ((n - m : ℕ) : ℝ))]
  have halg : (m : ℝ) - (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) +
      ((n : ℝ) - (m : ℝ) - 2) * (-((m : ℝ) / (n : ℝ))) - (m : ℝ) ^ 2 / (2 * (n : ℝ)) =
      3 * (m : ℝ) / (2 * (n : ℝ)) := by field_simp; ring
  linarith

/-- Lower threshold condition $R_m(n) \ge 1$ whenever $(m + 1)^3 \le 9 m (n - m)$ for
$1 \le m \le n - 2$. -/
theorem one_le_kernelRatio_of_thresh {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2)
    (hth : (m + 1) ^ 3 ≤ 9 * m * (n - m)) : 1 ≤ kernelRatio m n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hth_r : ((m : ℝ) + 1) ^ 3 ≤ 9 * (m : ℝ) * ((n - m : ℕ) : ℝ) := by exact_mod_cast hth
  have hexp_nn : 0 ≤ 3 * (m : ℝ) / (2 * (n : ℝ)) -
      ((m : ℝ) + 1) ^ 3 / (6 * (n : ℝ) * ((n - m : ℕ) : ℝ)) := by
    rw [show 3 * (m : ℝ) / (2 * (n : ℝ)) -
        ((m : ℝ) + 1) ^ 3 / (6 * (n : ℝ) * ((n - m : ℕ) : ℝ)) =
        (9 * (m : ℝ) * ((n - m : ℕ) : ℝ) - ((m : ℝ) + 1) ^ 3) /
          (6 * (n : ℝ) * ((n - m : ℕ) : ℝ)) by field_simp; ring]
    exact div_nonneg (sub_nonneg.mpr hth_r) (by positivity)
  exact (Real.one_le_exp hexp_nn).trans (exp_le_kernelRatio hm hmn)

/-- Comparison $R_m(n) \le \rho_m(n)$ for $1 \le m \le n - 2$. -/
theorem kernelRatio_le_shiftedKernelRatio {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2) :
    kernelRatio m n ≤ shiftedKernelRatio m n := by
  rw [shiftedKernelRatio_def]; exact le_div_self (kernelRatio_pos hm hmn).le
    (one_sub_div_pos (by omega)) (by linarith [show 0 ≤ (m : ℝ) / (n : ℝ) by positivity])

/-- Lower threshold condition $\rho_m(n) \ge 1$ whenever $(m + 1)^3 \le 9 m (n - m)$ for
$1 \le m \le n - 2$. -/
theorem one_le_shiftedKernelRatio_of_thresh {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n - 2)
    (hth : (m + 1) ^ 3 ≤ 9 * m * (n - m)) : 1 ≤ shiftedKernelRatio m n :=
  (one_le_kernelRatio_of_thresh hm hmn hth).trans (kernelRatio_le_shiftedKernelRatio hm hmn)

/-- Verification of the kernel-ratio threshold $(m + 1)^3 \le 9 m (n - m)$ for all
$1 \le m \le 60$ and $n \ge 481$. -/
theorem thmL_thresh_holds {m n : ℕ} (hm1 : 1 ≤ m) (hm60 : m ≤ 60) (hn : 481 ≤ n) :
    (m + 1) ^ 3 ≤ 9 * m * (n - m) := by
  have h481 : ∀ k ∈ Finset.Icc 1 60, (k + 1) ^ 3 ≤ 9 * k * (481 - k) := by decide
  exact (h481 m (Finset.mem_Icc.mpr ⟨hm1, hm60⟩)).trans (Nat.mul_le_mul_left _ (by omega))

/-- Sharpness of the threshold $n = 481$: $(60 + 1)^3 > 9 \cdot 60 \cdot (480 - 60)$. -/
theorem thmL_thresh_sharp : ¬ ((60 + 1) ^ 3 ≤ 9 * 60 * (480 - 60)) := by norm_num

/-- Verification of the kernel-ratio threshold $(k + 1)^3 \le 9 k (n - k)$ for all
$1 \le k \le 40$ and $n \ge 651$. -/
theorem thmMean_thresh_holds {k n : ℕ} (hk1 : 1 ≤ k) (hk40 : k ≤ 40) (hn : 651 ≤ n) :
    (k + 1) ^ 3 ≤ 9 * k * (n - k) := by
  have h651 : ∀ j ∈ Finset.Icc 1 40, (j + 1) ^ 3 ≤ 9 * j * (651 - j) := by decide
  exact (h651 k (Finset.mem_Icc.mpr ⟨hk1, hk40⟩)).trans (Nat.mul_le_mul_left _ (by omega))

/-! ### Analytic halves of the forest lower and upper bounds -/

private theorem eloRat_eq : eloRat = 82666416490601 / 30411275102208 := by norm_num [eloRat_def]
private theorem ehiRat_eq : ehiRat = 64836405090667451 / 23851980472320000 := by
  norm_num [ehiRat_def, eloRat_eq]

private def listIdxSum (f : ℕ → ℕ → ℚ) : ℕ → List ℕ → ℚ
  | _, [] => 0
  | k, a :: as => f k a + listIdxSum f (k + 1) as

private theorem listIdxSum_eq_sum_range (f : ℕ → ℕ → ℚ) (k : ℕ) (as : List ℕ) :
    listIdxSum f k as = ∑ i ∈ Finset.range as.length, f (k + i) (as.getD i 0) := by
  induction as generalizing k with
  | nil => simp [listIdxSum]
  | cons a as ih =>
    simp only [listIdxSum, List.length_cons, Finset.sum_range_succ', ih (k + 1), add_zero,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show k + (i + 1) = k + 1 + i by omega]

private theorem listIdxSum_append (f : ℕ → ℕ → ℚ) (k : ℕ) (xs ys : List ℕ) :
    listIdxSum f k (xs ++ ys) = listIdxSum f k xs + listIdxSum f (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [listIdxSum]
  | cons x xs ih =>
    simp only [List.cons_append, listIdxSum, ih (k + 1), List.length_cons]
    rw [show k + 1 + xs.length = k + (xs.length + 1) by omega, add_assoc]

private theorem sum_Icc_one_getD (n : ℕ) (L : List ℕ) (hL : L.length = n + 1)
    (f : ℕ → ℕ → ℚ) : ∑ m ∈ Finset.Icc 1 n, f m (L.getD m 0) = listIdxSum f 1 L.tail := by
  cases L with
  | nil => simp at hL
  | cons a₀ as =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    rw [sum_Icc_one_eq_sum_range, listIdxSum_eq_sum_range, List.tail_cons, hL]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [add_comm 1 i]

/-- Rational lower enclosure $1 + \sum_{m = 1}^{60} \frac{A(m)}{m!} \mathrm{expNegLb}(m)$ for the
analytic lower bound on $a_n$ ($n \ge 481$). -/
@[expose]
def thmLLowerRat : ℚ :=
  1 + ∑ m ∈ Finset.Icc 1 60, ((smallForestCount m : ℚ) / (m.factorial : ℚ)) * expNegLb (m : ℚ)

theorem thmLLowerRat_def : thmLLowerRat = 1 + ∑ m ∈ Finset.Icc 1 60,
    ((smallForestCount m : ℚ) / (m.factorial : ℚ)) * expNegLb (m : ℚ) := by rfl

/-- Certificate `1.647767 ≤ thmLLowerRat`. -/
theorem thmLLowerRat_ge : (1647767 / 10 ^ 6 : ℚ) ≤ thmLLowerRat := by
  rw [thmLLowerRat_def]; simp_rw [smallForestCount_def]
  rw [sum_Icc_one_getD 60 smallForestTable (by decide)
    (fun m a ↦ ((a : ℚ) / (m.factorial : ℚ)) * expNegLb (m : ℚ))]
  simp only [smallForestTable, List.tail_cons, listIdxSum, expNegLb_def, expPosUb_natCast]
  norm_num [ehiRat_eq, floorRat_def, ceilRat_def]

/-- Analytic lower bound $a_n \ge 1.647767$ for all $n \ge 481$. -/
theorem normForestCount_ge_of_ge_481 {n : ℕ} (hn : 481 ≤ n) :
    (1647767 / 10 ^ 6 : ℝ) ≤ normForestCount n := by
  have hsub : Finset.Icc 1 60 ⊆ Finset.Icc 1 (n - 1) := fun m hm ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩
  have hdrop : 1 + ∑ m ∈ Finset.Icc 1 60, peelKernel m n * normForestCount m ≤
      normForestCount n := by
    rw [normForestCount_recurrence (by omega : 1 ≤ n)]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun m ↦ peelKernel m n * normForestCount m) hsub fun m hm _ ↦
        mul_nonneg (by rw [peelKernel_def]; positivity)
          (normForestCount_pos (Finset.mem_Icc.mp hm).1).le]
  have hterm : (thmLLowerRat : ℝ) ≤
      1 + ∑ m ∈ Finset.Icc 1 60, peelKernel m n * normForestCount m := by
    rw [thmLLowerRat_def]; push_cast; refine add_le_add le_rfl (Finset.sum_le_sum fun m hm ↦ ?_)
    obtain ⟨hm1, hm60⟩ := Finset.mem_Icc.mp hm
    have hexp : ((smallForestCount m : ℝ) / (m.factorial : ℝ)) * (expNegLb (m : ℚ) : ℝ) ≤
        forestEgfTerm m := by
      rw [forestEgfTerm_def, ← smallForestCount_eq hm60, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa using expNegLb_le_exp_neg (Nat.cast_nonneg m))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    rw [peelKernel_mul_normForestCount hm1]
    exact hexp.trans (le_mul_of_one_le_right (forestEgfTerm_pos m).le
      (one_le_kernelRatio_of_thresh hm1 (by omega) (thmL_thresh_holds hm1 hm60 hn)))
  have hrat : ((1647767 / 10 ^ 6 : ℚ) : ℝ) ≤ (thmLLowerRat : ℝ) := by exact_mod_cast thmLLowerRat_ge
  push_cast at hrat; exact hrat.trans (hterm.trans hdrop)

/-- Rational head enclosure for the $n \ge 500$ upper bound on $a_n$. -/
@[expose]
def thmUHeadRat : ℚ :=
  ∑ m ∈ Finset.Icc 1 60, ((smallForestCount m : ℚ) / (m.factorial : ℚ)) * expNegUb (m : ℚ) *
    expPosUb (3 * (m : ℚ) / 1000 + (m : ℚ) ^ 2 * ((m : ℚ) + 2) / 500000)

theorem thmUHeadRat_def : thmUHeadRat = ∑ m ∈ Finset.Icc 1 60,
    ((smallForestCount m : ℚ) / (m.factorial : ℚ)) * expNegUb (m : ℚ) *
      expPosUb (3 * (m : ℚ) / 1000 + (m : ℚ) ^ 2 * ((m : ℚ) + 2) / 500000) := by rfl

private theorem expPosUb_of_lt_one {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    expPosUb x = ceilRat (expFracUb x) (10 ^ 40) := by
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hx1⟩
  rw [expPosUb_def, hfl]; simp

private def thmUHeadTerm (m a : ℕ) : ℚ :=
  ((a : ℚ) / (m.factorial : ℚ)) * expNegUb (m : ℚ) *
    ceilRat (expFracUb (3 * (m : ℚ) / 1000 + (m : ℚ) ^ 2 * ((m : ℚ) + 2) / 500000)) (10 ^ 40)

private theorem thmUHeadChunk1 : listIdxSum thmUHeadTerm 1 ((smallForestTable.drop 1).take 10) ≤
    637784278875 / 10 ^ 12 := by
  simp only [smallForestTable, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, listIdxSum, thmUHeadTerm, expNegUb_def, expPosLb_natCast, expFracUb_def,
    expFracLb_def]; norm_num [eloRat_eq, floorRat_def, ceilRat_def]

private theorem thmUHeadChunk2 : listIdxSum thmUHeadTerm 11 ((smallForestTable.drop 11).take 10) ≤
    10069249534 / 10 ^ 12 := by
  simp only [smallForestTable, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, listIdxSum, thmUHeadTerm, expNegUb_def, expPosLb_natCast, expFracUb_def,
    expFracLb_def]; norm_num [eloRat_eq, floorRat_def, ceilRat_def]

private theorem thmUHeadChunk3 : listIdxSum thmUHeadTerm 21 ((smallForestTable.drop 21).take 10) ≤
    2597349761 / 10 ^ 12 := by
  simp only [smallForestTable, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, listIdxSum, thmUHeadTerm, expNegUb_def, expPosLb_natCast, expFracUb_def,
    expFracLb_def]; norm_num [eloRat_eq, floorRat_def, ceilRat_def]

private theorem thmUHeadChunk4 : listIdxSum thmUHeadTerm 31 ((smallForestTable.drop 31).take 10) ≤
    1174990018 / 10 ^ 12 := by
  simp only [smallForestTable, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, listIdxSum, thmUHeadTerm, expNegUb_def, expPosLb_natCast, expFracUb_def,
    expFracLb_def]; norm_num [eloRat_eq, floorRat_def, ceilRat_def]

private theorem thmUHeadChunk5 : listIdxSum thmUHeadTerm 41 ((smallForestTable.drop 41).take 10) ≤
    702372995 / 10 ^ 12 := by
  simp only [smallForestTable, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, listIdxSum, thmUHeadTerm, expNegUb_def, expPosLb_natCast, expFracUb_def,
    expFracLb_def]; norm_num [eloRat_eq, floorRat_def, ceilRat_def]

private theorem thmUHeadChunk6 : listIdxSum thmUHeadTerm 51 ((smallForestTable.drop 51).take 10) ≤
    507995676 / 10 ^ 12 := by
  simp only [smallForestTable, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, listIdxSum, thmUHeadTerm, expNegUb_def, expPosLb_natCast, expFracUb_def,
    expFracLb_def]; norm_num [eloRat_eq, floorRat_def, ceilRat_def]

/-- Certificate `thmUHeadRat ≤ 0.652836237`. -/
theorem thmUHeadRat_le : thmUHeadRat ≤ 652836237 / 10 ^ 9 := by
  have hrew : thmUHeadRat = listIdxSum thmUHeadTerm 1 smallForestTable.tail := by
    rw [thmUHeadRat_def, show (∑ m ∈ Finset.Icc 1 60,
        ((smallForestCount m : ℚ) / (m.factorial : ℚ)) * expNegUb (m : ℚ) *
          expPosUb (3 * (m : ℚ) / 1000 + (m : ℚ) ^ 2 * ((m : ℚ) + 2) / 500000)) =
      ∑ m ∈ Finset.Icc 1 60, thmUHeadTerm m (smallForestCount m) from
      Finset.sum_congr rfl fun m hm ↦ by
        have hmq : (m : ℚ) ≤ 60 := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        have hmq0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
        rw [expPosUb_of_lt_one (by positivity) (by nlinarith), thmUHeadTerm]]
    simp_rw [smallForestCount_def]
    exact sum_Icc_one_getD 60 smallForestTable (by decide) thmUHeadTerm
  have hpart : smallForestTable.tail = (smallForestTable.drop 1).take 10 ++
      ((smallForestTable.drop 11).take 10 ++ ((smallForestTable.drop 21).take 10 ++
        ((smallForestTable.drop 31).take 10 ++ ((smallForestTable.drop 41).take 10 ++
          (smallForestTable.drop 51).take 10)))) := by decide
  rw [hrew, hpart, listIdxSum_append, listIdxSum_append, listIdxSum_append, listIdxSum_append,
    listIdxSum_append, show ((smallForestTable.drop 1).take 10).length = 10 by decide,
    show ((smallForestTable.drop 11).take 10).length = 10 by decide,
    show ((smallForestTable.drop 21).take 10).length = 10 by decide,
    show ((smallForestTable.drop 31).take 10).length = 10 by decide,
    show ((smallForestTable.drop 41).take 10).length = 10 by decide]
  linarith [thmUHeadChunk1, thmUHeadChunk2, thmUHeadChunk3, thmUHeadChunk4,
    thmUHeadChunk5, thmUHeadChunk6]

/-- Strong-induction upper bound $a_n \le 17 / 10$ for all $n \ge 81$, assuming the finite base
ranges $[61, 80]$ ($a_m \le 5 / 2$) and $[81, 500]$ ($a_m \le 17 / 10$). -/
theorem normForestCount_le_seventeen_tenths_of_base
    (hBase52 : ∀ m, 61 ≤ m → m ≤ 80 → normForestCount m ≤ 5 / 2)
    (hBase17 : ∀ m, 81 ≤ m → m ≤ 500 → normForestCount m ≤ 17 / 10)
    {n : ℕ} (hn : 81 ≤ n) : normForestCount n ≤ 17 / 10 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn500 : n ≤ 500
    · exact hBase17 n hn hn500
    have hn500_le : 500 ≤ n := by omega
    have hrec := normForestCount_recurrence (by omega : 1 ≤ n)
    rw [show Finset.Icc 1 (n - 1) = Finset.Icc 1 60 ∪ Finset.Ioc 60 (n - 1) by ext; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega),
      show Finset.Ioc 60 (n - 1) = Finset.Ioc 60 (n / 2) ∪ Finset.Ioc (n / 2) (n - 1) by
        ext; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Ioc] at h1 h2; omega)] at hrec
    have hhead : ∑ m ∈ Finset.Icc 1 60, peelKernel m n * normForestCount m ≤
        (652836237 : ℝ) / 10 ^ 9 := by
      have hterm_le : ∑ m ∈ Finset.Icc 1 60, peelKernel m n * normForestCount m ≤
          (thmUHeadRat : ℝ) := by
        rw [thmUHeadRat_def]; push_cast; refine Finset.sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm1, hm60⟩ := Finset.mem_Icc.mp hm; rw [peelKernel_mul_normForestCount hm1]
        have hegf : forestEgfTerm m ≤
            ((smallForestCount m : ℝ) / (m.factorial : ℝ)) * (expNegUb (m : ℚ) : ℝ) := by
          rw [forestEgfTerm_def, ← smallForestCount_eq hm60, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by simpa using exp_neg_le_expNegUb (Nat.cast_nonneg m)) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
        have hn_ge : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn500_le
        have hexp_le :
            3 * (m : ℝ) / (2 * (n : ℝ)) + (m : ℝ) ^ 2 * ((m : ℝ) + 2) / (2 * (n : ℝ) ^ 2) ≤
              ((3 * (m : ℚ) / 1000 + (m : ℚ) ^ 2 * ((m : ℚ) + 2) / 500000 : ℚ) : ℝ) := by
          push_cast
          have h1d : 3 * (m : ℝ) / (2 * (n : ℝ)) ≤ 3 * (m : ℝ) / 1000 := by
            rw [show (1000 : ℝ) = 2 * 500 by norm_num]
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          have h2d : (m : ℝ) ^ 2 * ((m : ℝ) + 2) / (2 * (n : ℝ) ^ 2) ≤
              (m : ℝ) ^ 2 * ((m : ℝ) + 2) / 500000 := by
            rw [show (500000 : ℝ) = 2 * 500 ^ 2 by norm_num]
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
          linarith
        have hkr := (kernelRatio_le_exp hm1 (by omega)).trans
          ((Real.exp_le_exp.mpr hexp_le).trans (exp_le_expPosUb (by positivity)))
        exact mul_le_mul hegf hkr (kernelRatio_pos hm1 (by omega)).le
          ((forestEgfTerm_pos m).le.trans hegf)
      have hrat : (thmUHeadRat : ℝ) ≤ ((652836237 / 10 ^ 9 : ℚ) : ℝ) := by
        exact_mod_cast thmUHeadRat_le
      push_cast at hrat; exact hterm_le.trans hrat
    have hmid : ∑ m ∈ Finset.Ioc 60 (n / 2), peelKernel m n * normForestCount m ≤
        (320544 : ℝ) / 10 ^ 8 := by
      have hq_le : ∀ m ∈ Finset.Ioc 60 (n / 2), peelKernel m n ≤
          ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-5 / 2 : ℝ) :=
        fun m hm ↦ by
        obtain ⟨hm60, hm_half⟩ := Finset.mem_Ioc.mp hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hnm_ge : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : m ≤ n)]
          linarith [show 2 * (m : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 * m ≤ n)]
        have hnm_rpow := Real.rpow_le_rpow (by positivity) hnm_ge (by norm_num : (0 : ℝ) ≤ 3 / 2)
        have hrew : (n : ℝ) ^ (3 / 2 : ℝ) /
            (Real.sqrt (2 * Real.pi) * (m : ℝ) ^ (5 / 2 : ℝ) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) =
            ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) * (m : ℝ) ^ (-5 / 2 : ℝ) := by
          rw [Real.div_rpow hn_pos.le (by norm_num),
            show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hm_pos.le]
          have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
          have : (m : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
          have : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          field_simp
        exact (peelKernel_le_stirling (by omega) (by omega)).trans
          ((div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hnm_rpow (by positivity))).trans_eq hrew)
      rw [show Finset.Ioc 60 (n / 2) = Finset.Ioc 60 80 ∪ Finset.Ioc 80 (n / 2) by ext; simp; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          simp only [Finset.mem_Ioc] at h1 h2; omega)]
      have hs1 : ∑ m ∈ Finset.Ioc 60 80, peelKernel m n * normForestCount m ≤
          ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) *
            ((5 / 2 : ℝ) * ∑ m ∈ Finset.Ioc (60 : ℕ) 80, (m : ℝ) ^ (-5 / 2 : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ by
          obtain ⟨hm60, hm80⟩ := Finset.mem_Ioc.mp hm
          exact (mul_le_mul (hq_le m (Finset.mem_Ioc.mpr ⟨hm60, by omega⟩))
            (hBase52 m (by omega) hm80) (normForestCount_pos (by omega)).le
            (by positivity)).trans_eq (by ring)
      have hs2 : ∑ m ∈ Finset.Ioc 80 (n / 2), peelKernel m n * normForestCount m ≤
          ((2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi)) *
            ((17 / 10 : ℝ) * ∑ m ∈ Finset.Ioc (80 : ℕ) (n / 2), (m : ℝ) ^ (-5 / 2 : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ by
          obtain ⟨hm80, hm_half⟩ := Finset.mem_Ioc.mp hm
          exact (mul_le_mul (hq_le m (Finset.mem_Ioc.mpr ⟨by omega, hm_half⟩))
            (ih m (by omega) (by omega)) (normForestCount_pos (by omega)).le
            (by positivity)).trans_eq (by ring)
      have hsum_le := add_le_add hs1 hs2; rw [← mul_add] at hsum_le
      exact hsum_le.trans (thmUMiddle_real_le (n / 2))
    have hfar : ∑ m ∈ Finset.Ioc (n / 2) (n - 1), peelKernel m n * normForestCount m ≤
        (20044700 : ℝ) / 10 ^ 9 := by
      have hterm : ∑ m ∈ Finset.Ioc (n / 2) (n - 1), peelKernel m n * normForestCount m ≤
          ((17 / 10 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * 500)) *
            ∑ m ∈ Finset.Ioc (n / 2) (n - 1), ((n - m : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ioc.mp hm
        have hm_rpow : ((n : ℝ) / 2) ^ (5 / 2 : ℝ) ≤ (m : ℝ) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [show (n : ℝ) ≤ 2 * (m : ℝ) by exact_mod_cast (by omega : n ≤ 2 * m)])
            (by norm_num)
        have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hrew : (n : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) *
            ((n : ℝ) / 2) ^ (5 / 2 : ℝ) * ((n - m : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =
            ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * (n : ℝ))) *
              ((n - m : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [Real.div_rpow hn_pos.le (by norm_num),
            show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hnm_pos.le,
            show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
          have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
          have : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have : (n : ℝ) ≠ 0 := hn_pos.ne'
          have : (2 : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          have : ((n - m : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnm_pos _).ne'
          field_simp
        have hq_500 : peelKernel m n ≤ ((2 : ℝ) ^ (5 / 2 : ℝ) / (Real.sqrt (2 * Real.pi) * 500)) *
            ((n - m : ℕ) : ℝ) ^ (-3 / 2 : ℝ) :=
          ((peelKernel_le_stirling (by omega) hm_hi).trans ((div_le_div_of_nonneg_left
            (by positivity) (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              hm_rpow (by positivity)) (by positivity))).trans_eq hrew)).trans
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hn500_le) (by positivity)))
              (by positivity))
        exact (mul_le_mul hq_500 (ih m (by omega) (by omega))
          (normForestCount_pos (by omega)).le (by positivity)).trans_eq (by ring)
      have hinj : ∑ m ∈ Finset.Ioc (n / 2) (n - 1), ((n - m : ℕ) : ℝ) ^ (-3 / 2 : ℝ) =
          ∑ k ∈ Finset.Icc 1 (n - (n / 2 + 1)), (k : ℝ) ^ (-3 / 2 : ℝ) :=
        Finset.sum_nbij (fun m ↦ n - m)
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).2; omega,
            by have := (Finset.mem_Ioc.mp hm).1; omega⟩)
          (fun m₁ hm₁ m₂ hm₂ hEq ↦ by
            have := (Finset.mem_Ioc.mp hm₁).2; have := (Finset.mem_Ioc.mp hm₂).2
            dsimp only at hEq; omega)
          (fun k hk ↦ ⟨n - k, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr
            ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
              by have := (Finset.mem_Icc.mp hk).1; omega⟩),
            by dsimp only; have := (Finset.mem_Icc.mp hk).2; omega⟩)
          (fun _ _ ↦ rfl)
      have hreindex : ∑ m ∈ Finset.Ioc (n / 2) (n - 1), ((n - m : ℕ) : ℝ) ^ (-3 / 2 : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [hinj]; exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
          (fun _ _ _ ↦ by positivity)
      refine hterm.trans ((?_ : _ ≤ (17 / 10 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Icc (1 : ℕ) n, (k : ℝ) ^ (-3 / 2 : ℝ)) /
          (Real.sqrt (2 * Real.pi) * 500)).trans (thmUFar_real_le n))
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hreindex (by positivity)) (by positivity)
    linarith

end Papers.arxiv_2609_26134
