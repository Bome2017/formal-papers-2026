module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. J. K. Timp, N. Yorke-Smith, A. R. M
   Wolfert, "Solving Highly Constrained Multi-Objective Decision Problems with the IMAP-IGS
   Preference-Guided Metaheuristic Framework", arXiv:2607.17304 (v1),
   https://arxiv.org/abs/2607.17304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17304.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relationship Between IMAP Optimality, Pareto Efficiency, and Weighted Scalarisation

Formalization of Appendix E (`appendix/Pareto_IMAP_relation.tex`), Section 2.5 Figure 1
(`sections/2_literature_review.tex:29-36`), and Section 5.3--5.5
(`sections/5_experimental_setup.tex`) of `arXiv:2607.17304v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_17304.imapAggregate_lt_of_paretoDominates`,
  `Papers.arxiv_2607_17304.not_lt_of_isImapOptimal`,
  `Papers.arxiv_2607_17304.isEfficient_inter_range_of_isImapOptimal`,
  `Papers.arxiv_2607_17304.isEfficient_of_isImapOptimal_of_subset_range`: Appendix E Proposition 1
  proving Pareto efficiency of every feasible IMAP-optimal solution under aligned monotone
  preferences with positive strict coverage of each objective.
- `Papers.arxiv_2607_17304.configAPref`,
  `Papers.arxiv_2607_17304.isEfficient_of_configA_isImapOptimal`,
  `Papers.arxiv_2607_17304.isEfficient_of_configA_biObj_isImapOptimal`,
  `Papers.arxiv_2607_17304.isEfficient_of_configA_triObj_isImapOptimal`: aligned linear
  Configuration A preferences and benchmark weight specializations.
- `Papers.arxiv_2607_17304.postHocZStar`,
  `Papers.arxiv_2607_17304.exists_paretoFront_pool_reversal`: common-pool $[0, 100]$ $Z^*$
  metric (Section 5.5) and explicit pool-relativity reversal between a full feasible pool and its
  exact Pareto front (Appendix E line 22).
- `Papers.arxiv_2607_17304.prop2Obj`, `Papers.arxiv_2607_17304.isEfficient_prop2Obj`,
  `Papers.arxiv_2607_17304.isImapOptimal_prop2_iff`,
  `Papers.arxiv_2607_17304.exists_isEfficient_not_isImapOptimal`: Appendix E Proposition 2
  showing that Pareto efficiency does not imply IMAP optimality.
- `Papers.arxiv_2607_17304.targetSeekingPref_reverses_pareto`,
  `Papers.arxiv_2607_17304.configCPref`,
  `Papers.arxiv_2607_17304.configC_biObj_reverses_paretoDominates`,
  `Papers.arxiv_2607_17304.nonconvexFront_unreachable_weightedObj_yet_imapOptimal`: target-seeking
  and conflicting Configuration C Pareto reversals and Figure 1(a) non-convex Pareto front
  unreachability under weighted sums vs unique IMAP optimality under concave PFM preferences.

## Source correspondence

From `arXiv:2607.17304v1`:

- `appendix/Pareto_IMAP_relation.tex:8-20`: `imapAggregate_lt_of_paretoDominates`,
  `not_lt_of_isImapOptimal`, `isEfficient_inter_range_of_isImapOptimal`,
  `isEfficient_of_isImapOptimal_of_subset_range`.
- `sections/5_experimental_setup.tex:88-96, 116-120` & `appendix/Pareto_IMAP_relation.tex:22`:
  `configAPref`, `isEfficient_of_configA_isImapOptimal`, `postHocZStar`,
  `exists_paretoFront_pool_reversal`.
- `appendix/Pareto_IMAP_relation.tex:24-55`: `prop2Obj`, `isEfficient_prop2Obj`,
  `isImapOptimal_prop2_iff`, `exists_isEfficient_not_isImapOptimal`.
- `appendix/Pareto_IMAP_relation.tex:58-65`, `sections/5_experimental_setup.tex:86`, &
  `sections/2_literature_review.tex:29-36`: `targetSeekingPref_reverses_pareto`, `configCPref`,
  `configC_biObj_reverses_paretoDominates`,
  `nonconvexFront_unreachable_weightedObj_yet_imapOptimal`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_17304

open ProbabilityTheory Multiobjective

/-! ### Finite-pool standardization helpers for explicit 2- and 3-candidate evaluations -/

private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ x : Fin 3, P x) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ x ↦ match x with | 0 => h0 | 1 => h1 | 2 => h2⟩

private lemma linearDecPref_zero_100 (v : ℝ) : linearDecPref 0 100 v = 100 - v := by
  rw [linearDecPref_def]; ring

private lemma sampleMean_fin_two (u : Fin 2 → ℝ) : sampleMean u = (u 0 + u 1) / 2 := by
  rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]; norm_num

private lemma sampleVariance_fin_two (u : Fin 2 → ℝ) :
    sampleVariance u = (u 0 - u 1) ^ 2 / 4 := by
  rw [sampleVariance_def, sampleCentralMoment_def, Fin.sum_univ_two, Fintype.card_fin,
    sampleMean_fin_two]
  norm_num; ring

private lemma poolZScore_fin_two_of_gt {δ : ℝ} (u : Fin 2 → ℝ)
    (hlt : u 1 < u 0) (hδ : 2 * δ ≤ u 0 - u 1) :
    poolZScore δ u 0 = 1 ∧ poolZScore δ u 1 = -1 := by
  have hpos : 0 < u 0 - u 1 := sub_pos.mpr hlt
  have hsd : sampleStdDev u = (u 0 - u 1) / 2 := by
    rw [sampleStdDev_def, sampleVariance_fin_two, Real.sqrt_div (sq_nonneg _) 4,
      Real.sqrt_sq hpos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hle : δ ≤ sampleStdDev u := by linarith
  have hne : (u 0 - u 1) / 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [poolZScore_eq_div_sampleStdDev hle, centerVec_apply, sampleMean_fin_two, hsd,
      show u 0 - (u 0 + u 1) / 2 = (u 0 - u 1) / 2 by ring, div_self hne]
  · rw [poolZScore_eq_div_sampleStdDev hle, centerVec_apply, sampleMean_fin_two, hsd,
      show u 1 - (u 0 + u 1) / 2 = -((u 0 - u 1) / 2) by ring, neg_div, div_self hne]

private lemma sampleMean_fin_three (u : Fin 3 → ℝ) : sampleMean u = (u 0 + u 1 + u 2) / 3 := by
  rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]; norm_num

private lemma sampleVariance_fin_three (u : Fin 3 → ℝ) :
    sampleVariance u =
      ((3 * u 0 - (u 0 + u 1 + u 2)) ^ 2 + (3 * u 1 - (u 0 + u 1 + u 2)) ^ 2 +
        (3 * u 2 - (u 0 + u 1 + u 2)) ^ 2) / 27 := by
  rw [sampleVariance_def, sampleCentralMoment_def, Fin.sum_univ_three, Fintype.card_fin,
    sampleMean_fin_three]
  norm_num; ring

private lemma poolZScore_fin_three {δ : ℝ} (u : Fin 3 → ℝ) (N : ℝ) (hN : 1 ≤ N)
    (hsum : (3 * u 0 - (u 0 + u 1 + u 2)) ^ 2 + (3 * u 1 - (u 0 + u 1 + u 2)) ^ 2 +
      (3 * u 2 - (u 0 + u 1 + u 2)) ^ 2 = 3 * N)
    (hδ : δ ≤ defaultRegDelta) (a : Fin 3) :
    poolZScore δ u a = (3 * u a - (u 0 + u 1 + u 2)) / √N := by
  have hvar : sampleVariance u = N / 9 := by rw [sampleVariance_fin_three, hsum]; ring
  have hsd : sampleStdDev u = √N / 3 := by
    rw [sampleStdDev_def, hvar, Real.sqrt_div (by linarith) 9,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt1 : (1 : ℝ) ≤ √N := by simpa using Real.sqrt_le_sqrt hN
  have hdel : defaultRegDelta ≤ 1 / 3 := by rw [defaultRegDelta_def]; norm_num
  have hle : δ ≤ sampleStdDev u := by linarith
  rw [poolZScore_eq_div_sampleStdDev hle, centerVec_apply, sampleMean_fin_three, hsd,
    show u a - (u 0 + u 1 + u 2) / 3 = (3 * u a - (u 0 + u 1 + u 2)) / 3 by ring,
    div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]

private lemma imapAggregate_unit_fin_two {X α : Type*} [Fintype α] (δ : ℝ)
    (w : Unit → Fin 2 → ℝ) (p : Unit → Fin 2 → ℝ → ℝ) (F : X → Fin 2 → ℝ)
    (pool : α → X) (a : α) :
    imapAggregate δ w p F pool a =
      w () 0 * poolZScore δ (fun b ↦ p () 0 (F (pool b) 0)) a +
        w () 1 * poolZScore δ (fun b ↦ p () 1 (F (pool b) 1)) a := by
  rw [imapAggregate_def, Fintype.sum_unique, Fin.sum_univ_two]

private lemma isImapOptimal_univ_iff_eq {X κ ι α : Type*} [Fintype κ] [Fintype ι] [Fintype α]
    {δ : ℝ} {w : κ → ι → ℝ} {p : κ → ι → ℝ → ℝ} {F : X → ι → ℝ} {pool : α → X} {aStar a : α}
    (hgt : ∀ b, b ≠ aStar → imapAggregate δ w p F pool b < imapAggregate δ w p F pool aStar) :
    IsImapOptimal δ Set.univ w p F pool a ↔ a = aStar := by
  rw [isImapOptimal_def]
  refine ⟨fun ⟨_, hmax⟩ ↦ by_contra fun hne ↦ not_lt_of_ge (hmax aStar trivial) (hgt a hne),
    fun h ↦ h ▸ ⟨trivial, fun b _ ↦ ?_⟩⟩
  by_cases hb : b = aStar
  · exact hb ▸ le_rfl
  · exact (hgt b hb).le

/-! ### Appendix E Proposition 1: aligned monotone preferences imply Pareto efficiency -/

section Proposition1

variable {X κ ι α : Type*} [Fintype κ] [Fintype ι] [Fintype α]

/-- Core strict-dominance step: under nonnegative weights `w`, antitone preference functions `p`,
and at least one positively weighted strictly decreasing preference per objective, if
`F (pool b) < F (pool a)`, then `imapAggregate` strictly prefers `b` over `a` for every
regularisation floor `δ : ℝ`. -/
theorem imapAggregate_lt_of_paretoDominates (δ : ℝ) {w : κ → ι → ℝ} {p : κ → ι → ℝ → ℝ}
    (hw : ∀ k i, 0 ≤ w k i) (hmono : ∀ k i, Antitone (p k i))
    (hstrict : ∀ i, ∃ k, 0 < w k i ∧ StrictAnti (p k i))
    {F : X → ι → ℝ} {pool : α → X} {a b : α} (hdom : F (pool b) < F (pool a)) :
    imapAggregate δ w p F pool a < imapAggregate δ w p F pool b := by
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.mp hdom
  obtain ⟨k', hwk', hsk'⟩ := hstrict j
  rw [imapAggregate_def, imapAggregate_def]
  have hterm : ∀ k i,
      w k i * poolZScore δ (fun c ↦ p k i (F (pool c) i)) a ≤
        w k i * poolZScore δ (fun c ↦ p k i (F (pool c) i)) b :=
    fun k i ↦ mul_le_mul_of_nonneg_left (poolZScore_mono δ _ (hmono k i (hle i))) (hw k i)
  have hlt_kj :
      w k' j * poolZScore δ (fun c ↦ p k' j (F (pool c) j)) a <
        w k' j * poolZScore δ (fun c ↦ p k' j (F (pool c) j)) b :=
    mul_lt_mul_of_pos_left (poolZScore_strictMono δ _ (hsk' hj)) hwk'
  refine Finset.sum_lt_sum (fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hterm k i)
    ⟨k', Finset.mem_univ k', ?_⟩
  exact Finset.sum_lt_sum (fun i _ ↦ hterm k' i) ⟨j, Finset.mem_univ j, hlt_kj⟩

/-- No feasible pool member `pool b ∈ Sf` can Pareto-dominate an `IsImapOptimal` solution
`pool aStar` under aligned monotone preferences with positive strict coverage per objective. -/
theorem not_lt_of_isImapOptimal {δ : ℝ} {Sf : Set X} {w : κ → ι → ℝ} {p : κ → ι → ℝ → ℝ}
    {F : X → ι → ℝ} {pool : α → X} {aStar b : α}
    (hw : ∀ k i, 0 ≤ w k i) (hmono : ∀ k i, Antitone (p k i))
    (hstrict : ∀ i, ∃ k, 0 < w k i ∧ StrictAnti (p k i))
    (hopt : IsImapOptimal δ Sf w p F pool aStar) (hb : pool b ∈ Sf) :
    ¬ F (pool b) < F (pool aStar) := by
  intro hdom
  rw [isImapOptimal_def] at hopt
  exact not_lt_of_ge (hopt.2 b hb) (imapAggregate_lt_of_paretoDominates δ hw hmono hstrict hdom)

/-- Under aligned monotone preferences with positive strict coverage of every objective, every
`IsImapOptimal` solution is Pareto-efficient (`Multiobjective.IsEfficient`) over all feasible pool
candidates `Sf ∩ Set.range pool`. -/
theorem isEfficient_inter_range_of_isImapOptimal {δ : ℝ} {Sf : Set X} {w : κ → ι → ℝ}
    {p : κ → ι → ℝ → ℝ} {F : X → ι → ℝ} {pool : α → X} {aStar : α}
    (hw : ∀ k i, 0 ≤ w k i) (hmono : ∀ k i, Antitone (p k i))
    (hstrict : ∀ i, ∃ k, 0 < w k i ∧ StrictAnti (p k i))
    (hopt : IsImapOptimal δ Sf w p F pool aStar) :
    IsEfficient (Sf ∩ Set.range pool) F (pool aStar) := by
  have haSf : pool aStar ∈ Sf := (isImapOptimal_def δ Sf w p F pool aStar ▸ hopt).1
  rw [isEfficient_iff]
  refine ⟨⟨haSf, aStar, rfl⟩, ?_⟩
  rintro _ ⟨hySf, b, rfl⟩
  exact not_lt_of_isImapOptimal hw hmono hstrict hopt hySf

/-- Global Pareto efficiency over `Sf` when `Sf ⊆ Set.range pool` under aligned monotone
preferences with positive strict coverage of every objective. -/
theorem isEfficient_of_isImapOptimal_of_subset_range {δ : ℝ} {Sf : Set X} {w : κ → ι → ℝ}
    {p : κ → ι → ℝ → ℝ} {F : X → ι → ℝ} {pool : α → X} {aStar : α}
    (hw : ∀ k i, 0 ≤ w k i) (hmono : ∀ k i, Antitone (p k i))
    (hstrict : ∀ i, ∃ k, 0 < w k i ∧ StrictAnti (p k i))
    (hcov : Sf ⊆ Set.range pool) (hopt : IsImapOptimal δ Sf w p F pool aStar) :
    IsEfficient Sf F (pool aStar) := by
  simpa only [Set.inter_eq_left.mpr hcov] using
    isEfficient_inter_range_of_isImapOptimal hw hmono hstrict hopt

end Proposition1

/-! ### Configuration A aligned linear preferences and benchmark specializations -/

section ConfigurationA

/-- Aligned stakeholder preference family (Configuration A): every stakeholder uses
`linearDecPref (l i) (u i)` on each objective `i`. -/
noncomputable def configAPref {κ ι : Type*} (l u : ι → ℝ) : κ → ι → ℝ → ℝ :=
  fun _ i ↦ linearDecPref (l i) (u i)
lemma configAPref_def {κ ι : Type*} (l u : ι → ℝ) :
    configAPref (κ := κ) l u = fun _ i ↦ linearDecPref (l i) (u i) := rfl
@[simp, grind =] lemma configAPref_apply {κ ι : Type*} (l u : ι → ℝ) (k : κ) (i : ι) (v : ℝ) :
    configAPref l u k i v = linearDecPref (l i) (u i) v := rfl

/-- Under `configAPref l u` with `∀ i, l i < u i`, nonnegative weights, and at least one positive
stakeholder weight per objective, every `IsImapOptimal` solution is Pareto-efficient on
`Sf ∩ Set.range pool`. -/
theorem isEfficient_of_configA_isImapOptimal {X κ ι α : Type*} [Fintype κ] [Fintype ι]
    [Fintype α] {δ : ℝ} {Sf : Set X} {w : κ → ι → ℝ} {l u : ι → ℝ} {F : X → ι → ℝ}
    {pool : α → X} {aStar : α} (hlu : ∀ i, l i < u i) (hw : ∀ k i, 0 ≤ w k i)
    (hw_pos : ∀ i, ∃ k, 0 < w k i)
    (hopt : IsImapOptimal δ Sf w (configAPref l u) F pool aStar) :
    IsEfficient (Sf ∩ Set.range pool) F (pool aStar) := by
  refine isEfficient_inter_range_of_isImapOptimal hw (fun k i x y hxy ↦ ?_) (fun i ↦ ?_) hopt
  · rw [configAPref_apply, configAPref_apply]; exact antitone_linearDecPref (hlu i) hxy
  · obtain ⟨k, hk⟩ := hw_pos i
    exact ⟨k, hk, fun x y hxy ↦ by
      rw [configAPref_apply, configAPref_apply]; exact strictAnti_linearDecPref (hlu i) hxy⟩

/-- Specialization of `isEfficient_of_configA_isImapOptimal` to bi-objective benchmark weights
`flatWeight biObjStakeholderWeights biObjCondWeights`. -/
theorem isEfficient_of_configA_biObj_isImapOptimal {X α : Type*} [Fintype α] {δ : ℝ}
    {Sf : Set X} {l u : Fin 2 → ℝ} {F : X → Fin 2 → ℝ} {pool : α → X} {aStar : α}
    (hlu : ∀ i, l i < u i)
    (hopt : IsImapOptimal δ Sf (flatWeight biObjStakeholderWeights biObjCondWeights)
      (configAPref l u) F pool aStar) :
    IsEfficient (Sf ∩ Set.range pool) F (pool aStar) := by
  have hnorm := isNormalizedWeightMatrix_iff.mp isNestedWeights_biObj.isNormalizedWeightMatrix
  refine isEfficient_of_configA_isImapOptimal hlu hnorm.1 (fun i ↦ ⟨0, ?_⟩) hopt
  fin_cases i <;> simp [flatWeight_apply, biObjStakeholderWeights_def, biObjCondWeights_def]

/-- Specialization of `isEfficient_of_configA_isImapOptimal` to tri-objective benchmark weights
`flatWeight triObjStakeholderWeights triObjCondWeights`. -/
theorem isEfficient_of_configA_triObj_isImapOptimal {X α : Type*} [Fintype α] {δ : ℝ}
    {Sf : Set X} {l u : Fin 3 → ℝ} {F : X → Fin 3 → ℝ} {pool : α → X} {aStar : α}
    (hlu : ∀ i, l i < u i)
    (hopt : IsImapOptimal δ Sf (flatWeight triObjStakeholderWeights triObjCondWeights)
      (configAPref l u) F pool aStar) :
    IsEfficient (Sf ∩ Set.range pool) F (pool aStar) := by
  have hnorm := isNormalizedWeightMatrix_iff.mp isNestedWeights_triObj.isNormalizedWeightMatrix
  refine isEfficient_of_configA_isImapOptimal hlu hnorm.1 (fun i ↦ ⟨0, ?_⟩) hopt
  fin_cases i <;> simp [flatWeight_apply, triObjStakeholderWeights_def, triObjCondWeights_def]

end ConfigurationA

/-! ### Section 5.5 common-pool $Z^*$ metric and Appendix E pool-relativity reversal -/

section PostHocZStarAndPoolRelativity

/-- Common-pool post-hoc $Z^*$ score: $[0, 100]$ min-max rescaling of `imapAggregate` across pooled
method representatives `reps : β → X`. -/
noncomputable def postHocZStar {X κ ι β : Type*} [Fintype κ] [Fintype ι] [Fintype β]
    [Nonempty β] (δ : ℝ) (w : κ → ι → ℝ) (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ)
    (reps : β → X) (m : β) : ℝ :=
  rescaleTo100 (imapAggregate δ w p F reps) m
lemma postHocZStar_def {X κ ι β : Type*} [Fintype κ] [Fintype ι] [Fintype β] [Nonempty β]
    (δ : ℝ) (w : κ → ι → ℝ) (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (reps : β → X) :
    postHocZStar δ w p F reps = rescaleTo100 (imapAggregate δ w p F reps) := rfl
@[simp, grind =]
lemma postHocZStar_apply {X κ ι β : Type*} [Fintype κ] [Fintype ι] [Fintype β] [Nonempty β]
    (δ : ℝ) (w : κ → ι → ℝ) (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (reps : β → X) (m : β) :
    postHocZStar δ w p F reps m = rescaleTo100 (imapAggregate δ w p F reps) m := rfl

/-- Every method's `postHocZStar` score lies in $[0, 100]$. -/
theorem postHocZStar_mem_Icc {X κ ι β : Type*} [Fintype κ] [Fintype ι] [Fintype β] [Nonempty β]
    (δ : ℝ) (w : κ → ι → ℝ) (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (reps : β → X) (m : β) :
    postHocZStar δ w p F reps m ∈ Set.Icc 0 100 := by
  rw [postHocZStar_apply]; exact rescaleTo100_mem_Icc _ m

/-- When all pooled representatives are feasible, any `IsImapOptimal` representative achieves
`postHocZStar = 100`. -/
theorem postHocZStar_eq_100_of_isImapOptimal {X κ ι β : Type*} [Fintype κ] [Fintype ι]
    [Fintype β] [Nonempty β] {δ : ℝ} {Sf : Set X} {w : κ → ι → ℝ} {p : κ → ι → ℝ → ℝ}
    {F : X → ι → ℝ} {reps : β → X} {mStar : β} (hfeas : ∀ m, reps m ∈ Sf)
    (hopt : IsImapOptimal δ Sf w p F reps mStar) :
    postHocZStar δ w p F reps mStar = 100 := by
  rw [postHocZStar_apply]
  rw [isImapOptimal_def] at hopt
  exact rescaleTo100_eq_100_of_isMax fun b ↦ hopt.2 b (hfeas b)

/-- Strict ranking equivalence between `postHocZStar` and raw `imapAggregate` over the shared
representative pool. -/
theorem postHocZStar_lt_iff {X κ ι β : Type*} [Fintype κ] [Fintype ι] [Fintype β] [Nonempty β]
    (δ : ℝ) (w : κ → ι → ℝ) (p : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (reps : β → X)
    (m₁ m₂ : β) :
    postHocZStar δ w p F reps m₁ < postHocZStar δ w p F reps m₂ ↔
      imapAggregate δ w p F reps m₁ < imapAggregate δ w p F reps m₂ := by
  rw [postHocZStar_apply, postHocZStar_apply]
  refine ⟨fun h ↦ ?_, rescaleTo100_strictMono_of_lt⟩
  by_contra hge
  exact not_le_of_gt h (rescaleTo100_mono_of_le (not_lt.mp hge))

/-- Three-candidate bi-objective map $F = \{(0, 10), (5, 4), (90, 11)\}$ witnessing pool-relativity
of IMAP selection. -/
def poolRevObj : Fin 3 → Fin 2 → ℝ := ![![0, 10], ![5, 4], ![90, 11]]
lemma poolRevObj_def : poolRevObj = ![![0, 10], ![5, 4], ![90, 11]] := rfl

/-- Positive normalized stakeholder weights $w = (3/5, 2/5)$ for `poolRevObj`. -/
noncomputable def poolRevWeights : Unit → Fin 2 → ℝ := fun _ ↦ ![3 / 5, 2 / 5]
lemma poolRevWeights_def : poolRevWeights = fun _ ↦ ![3 / 5, 2 / 5] := rfl

/-- Aligned strictly decreasing linear preferences $p(v) = 100 - v$ (`linearDecPref 0 100`). -/
noncomputable def poolRevPref : Unit → Fin 2 → ℝ → ℝ := fun _ _ ↦ linearDecPref 0 100
lemma poolRevPref_def : poolRevPref = fun _ _ ↦ linearDecPref 0 100 := rfl

/-- Restricted pool indexing the exact two-point Pareto front `![0, 1]` of `poolRevObj`. -/
def frontPool : Fin 2 → Fin 3 := ![0, 1]
lemma frontPool_def : frontPool = ![0, 1] := rfl

/-- Exact Pareto front characterization for `poolRevObj`: `{0, 1}` is the Pareto front, while `2`
is dominated by both `0` and `1`. -/
theorem paretoFront_poolRevObj :
    {x : Fin 3 | IsEfficient Set.univ poolRevObj x} = ({0, 1} : Set (Fin 3)) ∧
      poolRevObj 0 < poolRevObj 2 ∧ poolRevObj 1 < poolRevObj 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      isEfficient_univ_iff, forall_fin_three, Pi.lt_def, Pi.le_def, Fin.forall_fin_two,
      Fin.exists_fin_two]
    match x with | 0 | 1 | 2 => norm_num [poolRevObj_def, vec3_two]
  · rw [Pi.lt_def, Pi.le_def]; norm_num [poolRevObj_def, Fin.forall_fin_two, Fin.exists_fin_two]
  · rw [Pi.lt_def, Pi.le_def]; norm_num [poolRevObj_def, Fin.forall_fin_two, Fin.exists_fin_two]

private lemma imapAggregate_poolRev_full_lt {δ : ℝ} (hδ : δ ≤ defaultRegDelta) :
    imapAggregate δ poolRevWeights poolRevPref poolRevObj id 0 <
      imapAggregate δ poolRevWeights poolRevPref poolRevObj id 1 ∧
    imapAggregate δ poolRevWeights poolRevPref poolRevObj id 2 <
      imapAggregate δ poolRevWeights poolRevPref poolRevObj id 1 := by
  have hu0 : (fun b : Fin 3 ↦ poolRevPref () 0 (poolRevObj (id b) 0)) = ![100, 95, 10] := by
    ext b; match b with
    | 0 | 1 | 2 => norm_num [poolRevPref_def, poolRevObj_def, vec3_two, linearDecPref_zero_100]
  have hu1 : (fun b : Fin 3 ↦ poolRevPref () 1 (poolRevObj (id b) 1)) = ![90, 96, 89] := by
    ext b; match b with
    | 0 | 1 | 2 => norm_num [poolRevPref_def, poolRevObj_def, vec3_two, linearDecPref_zero_100]
  have hz00 := poolZScore_fin_three ![100, 95, 10] 15350 (by norm_num) (by norm_num [vec3_two]) hδ 0
  have hz01 := poolZScore_fin_three ![100, 95, 10] 15350 (by norm_num) (by norm_num [vec3_two]) hδ 1
  have hz10 := poolZScore_fin_three ![90, 96, 89] 86 (by norm_num) (by norm_num [vec3_two]) hδ 0
  have hz11 := poolZScore_fin_three ![90, 96, 89] 86 (by norm_num) (by norm_num [vec3_two]) hδ 1
  refine ⟨?_, ?_⟩
  · rw [imapAggregate_unit_fin_two, imapAggregate_unit_fin_two, hu0, hu1, hz00, hz01, hz10, hz11,
      poolRevWeights_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
    suffices hdiff : 0 < (36 / 5) * (1 / √(86 : ℝ)) - 9 * (1 / √(15350 : ℝ)) by
      have heq :
          (3 / 5 * ((3 * 95 - (100 + 95 + 10)) / √(15350 : ℝ)) +
            2 / 5 * ((3 * 96 - (90 + 96 + 89)) / √(86 : ℝ))) -
          (3 / 5 * ((3 * 100 - (100 + 95 + 10)) / √(15350 : ℝ)) +
            2 / 5 * ((3 * 90 - (90 + 96 + 89)) / √(86 : ℝ))) =
          (36 / 5) * (1 / √(86 : ℝ)) - 9 * (1 / √(15350 : ℝ)) := by ring
      linarith
    have hs1 : (100 : ℝ) < √15350 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hs2 : √(86 : ℝ) < 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hs2_pos : 0 < √(86 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (1 : ℝ) / √15350 < 1 / 100 := one_div_lt_one_div_of_lt (by norm_num) hs1
    have h2 : (1 : ℝ) / 10 < 1 / √86 := one_div_lt_one_div_of_lt hs2_pos hs2
    linarith
  · exact imapAggregate_lt_of_paretoDominates δ
      (fun _ i ↦ by fin_cases i <;> norm_num [poolRevWeights_def])
      (fun _ _ ↦ by rw [poolRevPref_def]; exact antitone_linearDecPref (by norm_num))
      (fun i ↦ ⟨(), by fin_cases i <;> norm_num [poolRevWeights_def],
        by rw [poolRevPref_def]; exact strictAnti_linearDecPref (by norm_num)⟩)
      paretoFront_poolRevObj.2.2

private lemma imapAggregate_poolRev_front {δ : ℝ} (hδ : δ ≤ defaultRegDelta) :
    imapAggregate δ poolRevWeights poolRevPref poolRevObj frontPool 0 = 1 / 5 ∧
    imapAggregate δ poolRevWeights poolRevPref poolRevObj frontPool 1 = -(1 / 5) := by
  have hdel : defaultRegDelta ≤ 1 := by rw [defaultRegDelta_def]; norm_num
  have hu0 : (fun b : Fin 2 ↦ poolRevPref () 0 (poolRevObj (frontPool b) 0)) = ![100, 95] := by
    ext b; match b with
    | 0 | 1 => norm_num [poolRevPref_def, poolRevObj_def, frontPool_def, linearDecPref_zero_100]
  have hu1 : (fun b : Fin 2 ↦ poolRevPref () 1 (poolRevObj (frontPool b) 1)) = ![90, 96] := by
    ext b; match b with
    | 0 | 1 => norm_num [poolRevPref_def, poolRevObj_def, frontPool_def, linearDecPref_zero_100]
  have hz0 := poolZScore_fin_two_of_gt (δ := δ) ![100, 95] (by norm_num) (by norm_num; linarith)
  have hswap := poolZScore_fin_two_of_gt (δ := δ) ![96, 90] (by norm_num) (by norm_num; linarith)
  have heq : (![90, 96] : Fin 2 → ℝ) = ![96, 90] ∘ Equiv.swap 0 1 := by
    ext b; match b with | 0 | 1 => simp
  have hz10 : poolZScore δ ![90, 96] 0 = -1 := by rw [heq, poolZScore_comp_equiv]; exact hswap.2
  have hz11 : poolZScore δ ![90, 96] 1 = 1 := by rw [heq, poolZScore_comp_equiv]; exact hswap.1
  refine ⟨?_, ?_⟩
  · rw [imapAggregate_unit_fin_two, hu0, hu1, hz0.1, hz10, poolRevWeights_def]; norm_num
  · rw [imapAggregate_unit_fin_two, hu0, hu1, hz0.2, hz11, poolRevWeights_def]; norm_num

/-- Pool-relativity reversal on the Pareto front: under aligned strictly decreasing preferences and
positive normalized weights, `{0, 1}` is the exact Pareto front of `poolRevObj` (`2` is dominated
by both `0` and `1`), yet for every `δ ≤ defaultRegDelta` (including `δ = 0` and
`defaultRegDelta`), `1` (`(5, 4)`) strictly outscores `0` and `2` and is uniquely `IsImapOptimal`
over the full feasible pool `id`, while `0` (`(0, 10)`, `frontPool 0`) strictly outscores `1` and
is uniquely `IsImapOptimal` over `frontPool`. -/
theorem exists_paretoFront_pool_reversal :
    {x : Fin 3 | IsEfficient Set.univ poolRevObj x} = ({0, 1} : Set (Fin 3)) ∧
    poolRevObj 0 < poolRevObj 2 ∧ poolRevObj 1 < poolRevObj 2 ∧
    ∀ δ, δ ≤ defaultRegDelta →
      imapAggregate δ poolRevWeights poolRevPref poolRevObj id 0 <
        imapAggregate δ poolRevWeights poolRevPref poolRevObj id 1 ∧
      imapAggregate δ poolRevWeights poolRevPref poolRevObj id 2 <
        imapAggregate δ poolRevWeights poolRevPref poolRevObj id 1 ∧
      (∀ x : Fin 3,
        IsImapOptimal δ Set.univ poolRevWeights poolRevPref poolRevObj id x ↔ x = 1) ∧
      imapAggregate δ poolRevWeights poolRevPref poolRevObj frontPool 1 <
        imapAggregate δ poolRevWeights poolRevPref poolRevObj frontPool 0 ∧
      (∀ j : Fin 2,
        IsImapOptimal δ Set.univ poolRevWeights poolRevPref poolRevObj frontPool j ↔ j = 0) := by
  refine ⟨paretoFront_poolRevObj.1, paretoFront_poolRevObj.2.1, paretoFront_poolRevObj.2.2,
    fun δ hδ ↦ ?_⟩
  obtain ⟨h01, h21⟩ := imapAggregate_poolRev_full_lt hδ
  obtain ⟨hf0, hf1⟩ := imapAggregate_poolRev_front hδ
  have hflt : imapAggregate δ poolRevWeights poolRevPref poolRevObj frontPool 1 <
      imapAggregate δ poolRevWeights poolRevPref poolRevObj frontPool 0 := by
    rw [hf0, hf1]; norm_num
  refine ⟨h01, h21, fun x ↦ isImapOptimal_univ_iff_eq fun b hb ↦ ?_, hflt,
    fun j ↦ isImapOptimal_univ_iff_eq fun b hb ↦ ?_⟩
  · match b with | 0 => exact h01 | 1 => exact absurd rfl hb | 2 => exact h21
  · match b with | 0 => exact absurd rfl hb | 1 => exact hflt

end PostHocZStarAndPoolRelativity

/-! ### Appendix E Proposition 2: Pareto efficiency does not imply IMAP optimality -/

section Proposition2

/-- Balanced vs. extreme three-point bi-objective map $F = \{(0, 10), (10, 0), (4, 4)\}$. -/
def prop2Obj : Fin 3 → Fin 2 → ℝ := ![![0, 10], ![10, 0], ![4, 4]]
lemma prop2Obj_def : prop2Obj = ![![0, 10], ![10, 0], ![4, 4]] := rfl

/-- Equal stakeholder weights $w_1 = w_2 = 1/2$ across two objectives. -/
noncomputable def prop2Weights : Unit → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
lemma prop2Weights_def : prop2Weights = fun _ ↦ ![1 / 2, 1 / 2] := rfl

/-- Aligned linear preferences $p_i(f_i) = 100 - f_i$ (`linearDecPref 0 100`). -/
noncomputable def prop2Pref : Unit → Fin 2 → ℝ → ℝ := fun _ _ ↦ linearDecPref 0 100
lemma prop2Pref_def : prop2Pref = fun _ _ ↦ linearDecPref 0 100 := rfl

/-- Every candidate in `prop2Obj` is Pareto-efficient. -/
theorem isEfficient_prop2Obj (x : Fin 3) : IsEfficient Set.univ prop2Obj x := by
  rw [isEfficient_univ_iff]
  intro y
  rw [Pi.lt_def, Pi.le_def]
  match x, y with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    norm_num [prop2Obj_def, vec3_two, Fin.forall_fin_two, Fin.exists_fin_two]

private lemma imapAggregate_prop2_eval {δ : ℝ} (hδ : δ ≤ defaultRegDelta) (a : Fin 3) :
    imapAggregate δ prop2Weights prop2Pref prop2Obj id a =
      (3 * (![100, 90, 96] a + ![90, 100, 96] a) - 572) / (2 * √152) := by
  have hu0 : (fun b : Fin 3 ↦ prop2Pref () 0 (prop2Obj (id b) 0)) = ![100, 90, 96] := by
    ext b; match b with
    | 0 | 1 | 2 => norm_num [prop2Pref_def, prop2Obj_def, vec3_two, linearDecPref_zero_100]
  have hu1 : (fun b : Fin 3 ↦ prop2Pref () 1 (prop2Obj (id b) 1)) = ![90, 100, 96] := by
    ext b; match b with
    | 0 | 1 | 2 => norm_num [prop2Pref_def, prop2Obj_def, vec3_two, linearDecPref_zero_100]
  rw [imapAggregate_unit_fin_two, hu0, hu1, prop2Weights_def,
    poolZScore_fin_three ![100, 90, 96] 152 (by norm_num) (by norm_num [vec3_two]) hδ a,
    poolZScore_fin_three ![90, 100, 96] 152 (by norm_num) (by norm_num [vec3_two]) hδ a]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]; ring

/-- Exact IMAP aggregate score of balanced candidate `2` (`(4, 4)`): for `δ ≤ defaultRegDelta`,
`imapAggregate δ prop2Weights prop2Pref prop2Obj id 2 = 2 / √152`. -/
theorem imapAggregate_prop2_two {δ : ℝ} (hδ : δ ≤ defaultRegDelta) :
    imapAggregate δ prop2Weights prop2Pref prop2Obj id 2 = 2 / √152 := by
  rw [imapAggregate_prop2_eval hδ 2, vec3_two, vec3_two]; ring

/-- Exact IMAP aggregate score of extreme candidate `0` (`(0, 10)`): for `δ ≤ defaultRegDelta`,
`imapAggregate δ prop2Weights prop2Pref prop2Obj id 0 = -1 / √152`. -/
theorem imapAggregate_prop2_zero {δ : ℝ} (hδ : δ ≤ defaultRegDelta) :
    imapAggregate δ prop2Weights prop2Pref prop2Obj id 0 = -1 / √152 := by
  rw [imapAggregate_prop2_eval hδ 0, Matrix.cons_val_zero, Matrix.cons_val_zero]; ring

/-- Exact IMAP aggregate score of extreme candidate `1` (`(10, 0)`): for `δ ≤ defaultRegDelta`,
`imapAggregate δ prop2Weights prop2Pref prop2Obj id 1 = -1 / √152`. -/
theorem imapAggregate_prop2_one {δ : ℝ} (hδ : δ ≤ defaultRegDelta) :
    imapAggregate δ prop2Weights prop2Pref prop2Obj id 1 = -1 / √152 := by
  rw [imapAggregate_prop2_eval hδ 1, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Unique IMAP optimality on `prop2Obj`: for `δ ≤ defaultRegDelta` (including `0` and
`defaultRegDelta`), `IsImapOptimal` holds iff `x = 2`. -/
theorem isImapOptimal_prop2_iff {δ : ℝ} (hδ : δ ≤ defaultRegDelta) (x : Fin 3) :
    IsImapOptimal δ Set.univ prop2Weights prop2Pref prop2Obj id x ↔ x = 2 := by
  have hlt : (-1 : ℝ) / √152 < 2 / √152 :=
    div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  refine isImapOptimal_univ_iff_eq fun b hb ↦ ?_
  rw [imapAggregate_prop2_two hδ]
  match b with
  | 0 => rw [imapAggregate_prop2_zero hδ]; exact hlt
  | 1 => rw [imapAggregate_prop2_one hδ]; exact hlt
  | 2 => exact absurd rfl hb

/-- Non-converseness of Pareto efficiency to IMAP optimality: even under nonnegative weights and
strictly decreasing aligned preferences (`prop2Weights`, `prop2Pref`), Pareto-efficient solutions
`0` and `1` of `prop2Obj` are not `IsImapOptimal` for any `δ ≤ defaultRegDelta`. -/
theorem exists_isEfficient_not_isImapOptimal :
    (∀ k i, 0 ≤ prop2Weights k i) ∧
    (∀ k i, Antitone (prop2Pref k i)) ∧
    (∀ i, ∃ k, 0 < prop2Weights k i ∧ StrictAnti (prop2Pref k i)) ∧
    IsEfficient Set.univ prop2Obj 0 ∧
    IsEfficient Set.univ prop2Obj 1 ∧
    ∀ δ, δ ≤ defaultRegDelta →
      ¬ IsImapOptimal δ Set.univ prop2Weights prop2Pref prop2Obj id 0 ∧
      ¬ IsImapOptimal δ Set.univ prop2Weights prop2Pref prop2Obj id 1 :=
  ⟨fun _ i ↦ by fin_cases i <;> norm_num [prop2Weights_def],
   fun _ _ ↦ by rw [prop2Pref_def]; exact antitone_linearDecPref (by norm_num),
   fun i ↦ ⟨(), by fin_cases i <;> norm_num [prop2Weights_def],
     by rw [prop2Pref_def]; exact strictAnti_linearDecPref (by norm_num)⟩,
   isEfficient_prop2Obj 0, isEfficient_prop2Obj 1,
   fun _ hδ ↦ ⟨by rw [isImapOptimal_prop2_iff hδ]; decide,
     by rw [isImapOptimal_prop2_iff hδ]; decide⟩⟩

end Proposition2

/-! ### Non-monotone, reversed Configuration C, and Figure 1(a) non-convex front theorems -/

section NonMonotoneReversedAndNonConvex

/-- Single-objective map $f(\mathbf{a}) = 0$, $f(\mathbf{b}) = 10$ on `Fin 2`. -/
def targetSeekingObj : Fin 2 → Unit → ℝ := fun x _ ↦ ![0, 10] x
lemma targetSeekingObj_def : targetSeekingObj = fun x _ ↦ ![0, 10] x := rfl

/-- Target-seeking quadratic preference $p(f) = 100 - (f - 10)^2$ peaking at $f = 10$. -/
def targetSeekingPref : Unit → Unit → ℝ → ℝ := fun _ _ f ↦ 100 - (f - 10) ^ 2
lemma targetSeekingPref_def : targetSeekingPref = fun _ _ f ↦ 100 - (f - 10) ^ 2 := rfl

/-- Unit weight for the single-stakeholder single-objective target-seeking example. -/
def targetSeekingWeights : Unit → Unit → ℝ := fun _ _ ↦ 1
lemma targetSeekingWeights_def : targetSeekingWeights = fun _ _ ↦ 1 := rfl

/-- Target-seeking non-monotone preference reversal: `0` strictly Pareto-dominates `1` and is
uniquely `IsEfficient`, yet for every `δ : ℝ` candidate `1` strictly outscores `0` under
`imapAggregate` and is uniquely `IsImapOptimal`. -/
theorem targetSeekingPref_reverses_pareto (δ : ℝ) :
    targetSeekingObj 0 < targetSeekingObj 1 ∧
    IsEfficient Set.univ targetSeekingObj 0 ∧
    ¬ IsEfficient Set.univ targetSeekingObj 1 ∧
    imapAggregate δ targetSeekingWeights targetSeekingPref targetSeekingObj id 0 <
      imapAggregate δ targetSeekingWeights targetSeekingPref targetSeekingObj id 1 ∧
    (∀ x : Fin 2,
      IsImapOptimal δ Set.univ targetSeekingWeights targetSeekingPref targetSeekingObj id x ↔
        x = 1) := by
  have hdom : targetSeekingObj 0 < targetSeekingObj 1 := by
    rw [Pi.lt_def, Pi.le_def]
    exact ⟨fun _ ↦ by norm_num [targetSeekingObj_def], (), by norm_num [targetSeekingObj_def]⟩
  have hlt :
      imapAggregate δ targetSeekingWeights targetSeekingPref targetSeekingObj id 0 <
        imapAggregate δ targetSeekingWeights targetSeekingPref targetSeekingObj id 1 := by
    rw [imapAggregate_def, imapAggregate_def, Fintype.sum_unique, Fintype.sum_unique,
      Fintype.sum_unique, Fintype.sum_unique]
    simp only [targetSeekingWeights_def, one_mul, id_eq]
    exact poolZScore_strictMono δ _ (by norm_num [targetSeekingPref_def, targetSeekingObj_def])
  refine ⟨hdom, ?_, fun h ↦ (isEfficient_univ_iff.mp h) 0 hdom, hlt,
    fun x ↦ isImapOptimal_univ_iff_eq fun b hb ↦ ?_⟩
  · rw [isEfficient_univ_iff]
    intro y; rw [Pi.lt_def, Pi.le_def]
    match y with | 0 | 1 => norm_num [targetSeekingObj_def]
  · match b with | 0 => exact hlt | 1 => exact absurd rfl hb

/-- Conflicting two-stakeholder preference family (Configuration C): Stakeholder `0` uses
`linearDecPref` while Stakeholder `1` uses `linearIncPref`. -/
noncomputable def configCPref {ι : Type*} (l u : ι → ℝ) : Fin 2 → ι → ℝ → ℝ :=
  ![fun i ↦ linearDecPref (l i) (u i), fun i ↦ linearIncPref (l i) (u i)]
lemma configCPref_def {ι : Type*} (l u : ι → ℝ) :
    configCPref l u = ![fun i ↦ linearDecPref (l i) (u i), fun i ↦ linearIncPref (l i) (u i)] :=
  rfl
@[simp, grind =] lemma configCPref_zero {ι : Type*} (l u : ι → ℝ) (i : ι) (v : ℝ) :
    configCPref l u 0 i v = linearDecPref (l i) (u i) v := rfl
@[simp, grind =] lemma configCPref_one {ι : Type*} (l u : ι → ℝ) (i : ι) (v : ℝ) :
    configCPref l u 1 i v = linearIncPref (l i) (u i) v := rfl

/-- Exact opposing-$z$-score identity for `configCPref` under bi-objective benchmark weights
`W = (0.3, 0.7)` and `wCond = (0.5, 0.5)`. -/
theorem imapAggregate_configC_biObj_eq {X α : Type*} [Fintype α] (δ : ℝ)
    {l u : Fin 2 → ℝ} (hlu : ∀ i, l i < u i) (F : X → Fin 2 → ℝ) (pool : α → X) (a : α) :
    imapAggregate δ (flatWeight biObjStakeholderWeights biObjCondWeights)
      (configCPref l u) F pool a =
      -(1 / 5) * ∑ i : Fin 2,
        poolZScore δ (fun b ↦ linearDecPref (l i) (u i) (F (pool b) i)) a := by
  rw [imapAggregate_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, configCPref_zero, configCPref_one, flatWeight_apply,
    biObjStakeholderWeights_def, biObjCondWeights_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [poolZScore_linearIncPref_eq_neg (hlu 0), poolZScore_linearIncPref_eq_neg (hlu 1)]
  ring

/-- Bi-objective Pareto-dominance reversal under `configCPref` with `W = (0.3, 0.7)` and
`wCond = (0.5, 0.5)`: whenever `F (pool a) < F (pool b)`, the reversed stakeholder's majority
weight flips the aggregate ranking to `imapAggregate ... a < imapAggregate ... b`. -/
theorem configC_biObj_reverses_paretoDominates {X α : Type*} [Fintype α] (δ : ℝ)
    {l u : Fin 2 → ℝ} (hlu : ∀ i, l i < u i) {F : X → Fin 2 → ℝ} {pool : α → X} {a b : α}
    (hdom : F (pool a) < F (pool b)) :
    imapAggregate δ (flatWeight biObjStakeholderWeights biObjCondWeights)
      (configCPref l u) F pool a <
      imapAggregate δ (flatWeight biObjStakeholderWeights biObjCondWeights)
        (configCPref l u) F pool b := by
  rw [imapAggregate_configC_biObj_eq δ hlu, imapAggregate_configC_biObj_eq δ hlu]
  obtain ⟨hle, j, hj⟩ := Pi.lt_def.mp hdom
  have hsum_lt :
      (∑ i : Fin 2, poolZScore δ (fun c ↦ linearDecPref (l i) (u i) (F (pool c) i)) b) <
        ∑ i : Fin 2, poolZScore δ (fun c ↦ linearDecPref (l i) (u i) (F (pool c) i)) a :=
    Finset.sum_lt_sum
      (fun i _ ↦ poolZScore_mono δ _ (antitone_linearDecPref (hlu i) (hle i)))
      ⟨j, Finset.mem_univ j, poolZScore_strictMono δ _ (strictAnti_linearDecPref (hlu j) hj)⟩
  linarith

/-- Non-convex three-point Pareto front $F = \{(0, 10), (10, 0), (6, 6)\}$. -/
def nonconvexFrontObj : Fin 3 → Fin 2 → ℝ := ![![0, 10], ![10, 0], ![6, 6]]
lemma nonconvexFrontObj_def : nonconvexFrontObj = ![![0, 10], ![10, 0], ![6, 6]] := rfl

/-- Aligned concave PFM preference $p(v) = 100 - v^2$, strictly decreasing on $[0, \infty)$. -/
def concaveQuadPref : Unit → Fin 2 → ℝ → ℝ := fun _ _ v ↦ 100 - v ^ 2
lemma concaveQuadPref_def : concaveQuadPref = fun _ _ v ↦ 100 - v ^ 2 := rfl
@[simp, grind =] lemma concaveQuadPref_apply (k : Unit) (i : Fin 2) (v : ℝ) :
    concaveQuadPref k i v = 100 - v ^ 2 := rfl

/-- `concaveQuadPref` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_concaveQuadPref (k : Unit) (i : Fin 2) :
    StrictAntiOn (concaveQuadPref k i) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [concaveQuadPref_apply, concaveQuadPref_apply]
  have hsq : x ^ 2 < y ^ 2 := by rw [sq_lt_sq, abs_of_nonneg hx, abs_of_nonneg hy]; exact hxy
  linarith

/-- Every candidate of `nonconvexFrontObj` is Pareto-efficient. -/
theorem isEfficient_nonconvexFrontObj (x : Fin 3) : IsEfficient Set.univ nonconvexFrontObj x := by
  rw [isEfficient_univ_iff]
  intro y
  rw [Pi.lt_def, Pi.le_def]
  match x, y with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    norm_num [nonconvexFrontObj_def, vec3_two, Fin.forall_fin_two, Fin.exists_fin_two]

/-- Supporting-hyperplane unreachability of interior non-convex front point `2` (`(6, 6)`): no
nonzero nonnegative weight vector minimizes `weightedObj w nonconvexFrontObj` at `2`. -/
theorem not_isMinOn_weightedObj_nonconvexFrontObj {w : Fin 2 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0) :
    ¬ IsMinOn (weightedObj w nonconvexFrontObj) Set.univ 2 := by
  intro hmin
  rw [isMinOn_iff] at hmin
  have h0 := hmin 0 trivial
  have h1 := hmin 1 trivial
  simp only [weightedObj_fin_two, nonconvexFrontObj_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, vec3_two] at h0 h1
  have hw0 := hw 0; have hw1 := hw 1
  have hw0_eq : w 0 = 0 := by linarith
  have hw1_eq : w 1 = 0 := by linarith
  refine hw_ne ?_
  ext i; fin_cases i <;> simp [hw0_eq, hw1_eq]

/-- Normalized weighted-sum unreachability of `2` (`(6, 6)`) for any positive objective scales
`∀ i, 0 < s i` and nonzero nonnegative weights `w`. -/
theorem not_isMinOn_normalizedWeightedObj_nonconvexFrontObj {w s : Fin 2 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0) (hs : ∀ i, 0 < s i) :
    ¬ IsMinOn (normalizedWeightedObj w s nonconvexFrontObj) Set.univ 2 := by
  rw [show normalizedWeightedObj w s nonconvexFrontObj =
      weightedObj (fun i ↦ w i / s i) nonconvexFrontObj from
    funext fun x ↦ normalizedWeightedObj_eq_weightedObj w s nonconvexFrontObj x]
  refine not_isMinOn_weightedObj_nonconvexFrontObj
    (fun i ↦ div_nonneg (hw i) (hs i).le) fun h0 ↦ hw_ne ?_
  ext i
  exact (div_eq_zero_iff.mp (congrFun h0 i)).resolve_right (hs i).ne'

/-- Non-convex Pareto-front unreachability under raw weighted sums vs. IMAP optimality: every
point of `nonconvexFrontObj` ($\{(0, 10), (10, 0), (6, 6)\}$) is Pareto-efficient and `2`
(`(6, 6)`) is unreachable by every nonzero nonnegative `weightedObj` and `normalizedWeightedObj`,
yet under aligned strictly decreasing concave preferences `concaveQuadPref` and equal weights
`prop2Weights`, for every `δ : ℝ` candidate `2` achieves strictly positive `imapAggregate`, `0` and
`1` achieve strictly negative `imapAggregate`, and `2` is uniquely `IsImapOptimal`. -/
theorem nonconvexFront_unreachable_weightedObj_yet_imapOptimal (δ : ℝ) :
    (∀ x : Fin 3, IsEfficient Set.univ nonconvexFrontObj x) ∧
    (∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 →
      ¬ IsMinOn (weightedObj w nonconvexFrontObj) Set.univ 2) ∧
    (∀ w s : Fin 2 → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 → (∀ i, 0 < s i) →
      ¬ IsMinOn (normalizedWeightedObj w s nonconvexFrontObj) Set.univ 2) ∧
    0 < imapAggregate δ prop2Weights concaveQuadPref nonconvexFrontObj id 2 ∧
    imapAggregate δ prop2Weights concaveQuadPref nonconvexFrontObj id 0 < 0 ∧
    imapAggregate δ prop2Weights concaveQuadPref nonconvexFrontObj id 1 < 0 ∧
    (∀ x : Fin 3,
      IsImapOptimal δ Set.univ prop2Weights concaveQuadPref nonconvexFrontObj id x ↔ x = 2) := by
  have hu0 : (fun b : Fin 3 ↦ concaveQuadPref () 0 (nonconvexFrontObj (id b) 0)) =
      ![100, 0, 64] := by
    ext b; match b with
    | 0 | 1 | 2 => norm_num [concaveQuadPref_apply, nonconvexFrontObj_def, vec3_two]
  have hu1 : (fun b : Fin 3 ↦ concaveQuadPref () 1 (nonconvexFrontObj (id b) 1)) =
      ![0, 100, 64] := by
    ext b; match b with
    | 0 | 1 | 2 => norm_num [concaveQuadPref_apply, nonconvexFrontObj_def, vec3_two]
  have hswap : (![0, 100, 64] : Fin 3 → ℝ) = ![100, 0, 64] ∘ Equiv.swap 0 1 := by
    ext b; match b with | 0 | 1 => simp | 2 => simp [vec3_two, Equiv.swap_apply_def]
  have hg_eq : guardedStdDev δ ![0, 100, 64] = guardedStdDev δ ![100, 0, 64] := by
    rw [hswap, guardedStdDev_comp_equiv]
  have hg_pos : 0 < guardedStdDev δ (![100, 0, 64] : Fin 3 → ℝ) :=
    guardedStdDev_pos_of_sampleStdDev_pos δ ((sampleStdDev_pos_iff _).mpr ⟨0, 1, by norm_num⟩)
  have heval : ∀ x : Fin 3,
      imapAggregate δ prop2Weights concaveQuadPref nonconvexFrontObj id x =
        ((![100, 0, 64] x + ![0, 100, 64] x) / 2 - 164 / 3) /
          guardedStdDev δ ![100, 0, 64] := fun x ↦ by
    rw [imapAggregate_unit_fin_two, hu0, hu1, prop2Weights_def, poolZScore_apply, poolZScore_apply,
      centerVec_apply, centerVec_apply, sampleMean_fin_three, sampleMean_fin_three, hg_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]; ring
  have hpos2 : 0 < imapAggregate δ prop2Weights concaveQuadPref nonconvexFrontObj id 2 := by
    rw [heval 2]; simp only [vec3_two]; exact div_pos (by norm_num) hg_pos
  have hneg0 : imapAggregate δ prop2Weights concaveQuadPref nonconvexFrontObj id 0 < 0 := by
    rw [heval 0]; simp only [Matrix.cons_val_zero]; exact div_neg_of_neg_of_pos (by norm_num) hg_pos
  have hneg1 : imapAggregate δ prop2Weights concaveQuadPref nonconvexFrontObj id 1 < 0 := by
    rw [heval 1]; simp only [Matrix.cons_val_one]; exact div_neg_of_neg_of_pos (by norm_num) hg_pos
  refine ⟨isEfficient_nonconvexFrontObj,
    fun _ hw hne ↦ not_isMinOn_weightedObj_nonconvexFrontObj hw hne,
    fun _ _ hw hne hs ↦ not_isMinOn_normalizedWeightedObj_nonconvexFrontObj hw hne hs,
    hpos2, hneg0, hneg1, fun x ↦ isImapOptimal_univ_iff_eq fun b hb ↦ ?_⟩
  match b with
  | 0 => linarith
  | 1 => linarith
  | 2 => exact absurd rfl hb

end NonMonotoneReversedAndNonConvex

end Papers.arxiv_2607_17304
