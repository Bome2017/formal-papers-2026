module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, "Teleported free energy
   simulations", arXiv:2610.40428 (v1), https://arxiv.org/abs/2610.40428v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Teleported Free Energy Simulations: Basin Variance, Dissipation, and Activity Floors

Formalizes metastable basin partitions, discrete information divergences, and dynamics-independent
variance, dissipation, and jump-activity lower bounds (`arXiv:2610.40428v1`, Eqs. (12)–(16),
Appendix B).

## Main declarations

* `Papers.arxiv_2610_40428.IsBasinPartition`, `Papers.arxiv_2610_40428.basinWeight`,
  `Papers.arxiv_2610_40428.sum_basinWeight_eq_one`.
* `Papers.arxiv_2610_40428.chiSqDiv`, `Papers.arxiv_2610_40428.chiSqDiv_nonneg`,
  `Papers.arxiv_2610_40428.chiSqDiv_eq_zero_iff`, `Papers.arxiv_2610_40428.klDivFinite`,
  `Papers.arxiv_2610_40428.klDivFinite_nonneg`,
  `Papers.arxiv_2610_40428.klDivFinite_eq_zero_iff`, `Papers.arxiv_2610_40428.tvDistFinite`,
  `Papers.arxiv_2610_40428.tvDistFinite_nonneg`, `Papers.arxiv_2610_40428.tvDistFinite_symm`,
  `Papers.arxiv_2610_40428.tvDistFinite_eq_zero_iff`.
* `Papers.arxiv_2610_40428.basin_pos_of_target_pos`,
  `Papers.arxiv_2610_40428.basin_cond_exp_eq`,
  `Papers.arxiv_2610_40428.basin_condMeasure_exp_eq`.
* `Papers.arxiv_2610_40428.relVariance_ge_chiSq`,
  `Papers.arxiv_2610_40428.relVariance_eq_chiSq_iff`,
  `Papers.arxiv_2610_40428.dissipation_ge_klDiv`,
  `Papers.arxiv_2610_40428.escort_relVariance_ge_chiSq`,
  `Papers.arxiv_2610_40428.escort_dissipation_ge_klDiv`.
* `Papers.arxiv_2610_40428.basin_occupation_balance`,
  `Papers.arxiv_2610_40428.mean_jumps_ge_half_l1`,
  `Papers.arxiv_2610_40428.mean_jumps_ge_tvDist_of_zero_variance`.
* `Papers.arxiv_2610_40428.twoBasin_strict_variance_and_dissipation_witness`,
  `Papers.arxiv_2610_40428.twoBasinTeleport_activity_witness`.

## Source correspondence

* Source: `paper.tex` (`arXiv:2610.40428v1`, lines 107–137, 274–290).
* `eq:weights`: `IsBasinPartition`, `basinWeight`, `sum_basinWeight_eq_one`.
* `eq:basin`: `basin_pos_of_target_pos`, `basin_cond_exp_eq`, `basin_condMeasure_exp_eq`.
* `eq:chi2general`: `chiSqDiv`, `relVariance_ge_chiSq`, `relVariance_eq_chiSq_iff`.
* `eq:floor`: `klDivFinite`, `dissipation_ge_klDiv`, `escort_relVariance_ge_chiSq`,
  `escort_dissipation_ge_klDiv`.
* `eq:activity`: `tvDistFinite`, `basin_occupation_balance`, `mean_jumps_ge_half_l1`.
* `eq:threshold`: `mean_jumps_ge_tvDist_of_zero_variance`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_40428

open Filter Function MeasureTheory ProbabilityTheory Set

section BasinPartitions

/-- A measurable partition `{Ω_c}_{c : ι}` of `E` into metastable basins. -/
def IsBasinPartition {E ι : Type*} [MeasurableSpace E] (Ω : ι → Set E) : Prop :=
  (∀ c, MeasurableSet (Ω c)) ∧ Pairwise (Disjoint on Ω) ∧ (⋃ c, Ω c) = Set.univ

/-- Unfolding equation for `IsBasinPartition`. -/
theorem isBasinPartition_def {E ι : Type*} [MeasurableSpace E] (Ω : ι → Set E) :
    IsBasinPartition Ω ↔
      (∀ c, MeasurableSet (Ω c)) ∧ Pairwise (Disjoint on Ω) ∧ (⋃ c, Ω c) = Set.univ := Iff.rfl

/-- Every basin in a basin partition is measurable. -/
theorem IsBasinPartition.measurableSet {E ι : Type*} [MeasurableSpace E]
    {Ω : ι → Set E} (hΩ : IsBasinPartition Ω) (c : ι) : MeasurableSet (Ω c) := hΩ.1 c

/-- Distinct basins in a basin partition are disjoint. -/
theorem IsBasinPartition.pairwise_disjoint {E ι : Type*} [MeasurableSpace E]
    {Ω : ι → Set E} (hΩ : IsBasinPartition Ω) : Pairwise (Disjoint on Ω) := hΩ.2.1

/-- The basins in a basin partition cover the entire space. -/
theorem IsBasinPartition.iUnion_eq_univ {E ι : Type*} [MeasurableSpace E]
    {Ω : ι → Set E} (hΩ : IsBasinPartition Ω) : (⋃ c, Ω c) = Set.univ := hΩ.2.2

/-- The equilibrium weight `μ.real Ω_c` assigned to basin `Ω_c` by a measure `μ`. -/
def basinWeight {E : Type*} [MeasurableSpace E] (μ : Measure E) (Ω_c : Set E) : ℝ := μ.real Ω_c

/-- Unfolding equation for `basinWeight`. -/
theorem basinWeight_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (Ω_c : Set E) :
    basinWeight μ Ω_c = μ.real Ω_c := rfl

/-- Simp normal form for `basinWeight`. -/
@[simp]
theorem basinWeight_apply {E : Type*} [MeasurableSpace E] (μ : Measure E) (Ω_c : Set E) :
    basinWeight μ Ω_c = μ.real Ω_c := rfl

/-- Under any probability measure `μ`, the basin weights of a measurable partition sum to `1`. -/
theorem sum_basinWeight_eq_one {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (μ : Measure E) [IsProbabilityMeasure μ] {Ω : ι → Set E} (hΩ : IsBasinPartition Ω) :
    ∑ c, basinWeight μ (Ω c) = 1 := by
  simp only [basinWeight_apply]
  rw [← measureReal_iUnion_fintype hΩ.pairwise_disjoint hΩ.measurableSet, hΩ.iUnion_eq_univ,
    probReal_univ]

end BasinPartitions

section DiscreteDivergences

/-- The Pearson $\chi^2$ divergence $\chi^2(p \| q) = \sum_c p_c^2 / q_c - 1$. -/
def chiSqDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := (∑ c, p c ^ 2 / q c) - 1

/-- Unfolding equation for `chiSqDiv`. -/
theorem chiSqDiv_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    chiSqDiv p q = (∑ c, p c ^ 2 / q c) - 1 := rfl

private lemma chiSqDiv_eq_sum_sq_div {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq0 : ∀ c, q c ≠ 0) (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) :
    chiSqDiv p q = ∑ c, (p c - q c) ^ 2 / q c := by
  have hterm : ∀ c, (p c - q c) ^ 2 / q c = p c ^ 2 / q c - 2 * p c + q c := fun c ↦ by
    have hqc : q c ≠ 0 := hq0 c; field_simp [hqc]; ring
  rw [chiSqDiv_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hq1]; ring

/-- Nonnegativity of `chiSqDiv` for normalized distributions with positive reference weights. -/
theorem chiSqDiv_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq0 : ∀ c, 0 < q c) (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) : 0 ≤ chiSqDiv p q := by
  rw [chiSqDiv_eq_sum_sq_div (fun c ↦ (hq0 c).ne') hp1 hq1]
  exact Finset.sum_nonneg fun c _ ↦ div_nonneg (sq_nonneg _) (hq0 c).le

/-- The discrete $\chi^2$ divergence vanishes if and only if `p = q`. -/
theorem chiSqDiv_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq0 : ∀ c, 0 < q c) (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) :
    chiSqDiv p q = 0 ↔ p = q := by
  rw [chiSqDiv_eq_sum_sq_div (fun c ↦ (hq0 c).ne') hp1 hq1,
    Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ div_nonneg (sq_nonneg _) (hq0 c).le)]
  refine ⟨fun h ↦ funext fun c ↦ ?_, fun hpq c _ ↦ by subst hpq; simp⟩
  have hc := h c (Finset.mem_univ c)
  rw [div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at hc
  exact hc.resolve_right (hq0 c).ne'

/-- The Kullback–Leibler divergence $D_{\mathrm{KL}}(p \| q) = \sum_c p_c \ln(p_c / q_c)$. -/
def klDivFinite {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ c, p c * Real.log (p c / q c)

/-- Unfolding equation for `klDivFinite`. -/
theorem klDivFinite_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    klDivFinite p q = ∑ c, p c * Real.log (p c / q c) := rfl

private lemma klTerm_sub_ge_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - (a - b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hinv : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
    have hmul : a * (1 - b / a) ≤ a * Real.log (a / b) := by
      rw [hinv]; exact mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hsimp : a * (1 - b / a) = a - b := by field_simp [ha_ne]
    linarith

private lemma klTerm_sub_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) - (a - b) = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ by subst hab; simp⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp at h; linarith
  · have hinv : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
    rw [hinv] at h; have ha_ne : a ≠ 0 := ha_pos.ne'
    have hlog_eq : Real.log (b / a) = b / a - 1 := by
      have h1 : a * (Real.log (b / a) - (b / a - 1)) = 0 := by
        calc a * (Real.log (b / a) - (b / a - 1))
            = -(a * -Real.log (b / a) - (a - b)) := by field_simp [ha_ne]; ring
          _ = 0 := by rw [h]; ring
      exact ((mul_eq_zero.mp h1).resolve_left ha_ne |> sub_eq_zero.mp)
    by_contra hne
    have hba_ne : b / a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq ha_ne).mp h1).symm
    have hlog_ne : Real.log (b / a) ≠ 0 := fun h0 ↦ by
      rcases Real.log_eq_zero.mp h0 with h0' | h1 | hm1
      · exact (div_pos hb ha_pos).ne' h0'
      · exact hba_ne h1
      · linarith [div_pos hb ha_pos]
    have hexp := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (div_pos hb ha_pos), hlog_eq] at hexp; linarith

private lemma klDivFinite_eq_sum_sub {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) :
    klDivFinite p q = ∑ c, (p c * Real.log (p c / q c) - (p c - q c)) := by
  rw [klDivFinite_def, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hq1, sub_self, sub_zero]

/-- Gibbs' inequality: nonnegativity of the finite discrete KL divergence. -/
theorem klDivFinite_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ c, 0 ≤ p c) (hq0 : ∀ c, 0 < q c) (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) :
    0 ≤ klDivFinite p q := by
  rw [klDivFinite_eq_sum_sub hp1 hq1]
  exact Finset.sum_nonneg fun c _ ↦ klTerm_sub_ge_zero (hp0 c) (hq0 c)

/-- Equality characterization for Gibbs' inequality: `klDivFinite p q = 0 ↔ p = q`. -/
theorem klDivFinite_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ c, 0 ≤ p c) (hq0 : ∀ c, 0 < q c) (hp1 : ∑ c, p c = 1) (hq1 : ∑ c, q c = 1) :
    klDivFinite p q = 0 ↔ p = q := by
  rw [klDivFinite_eq_sum_sub hp1 hq1,
    Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ klTerm_sub_ge_zero (hp0 c) (hq0 c))]
  exact ⟨fun h ↦ funext fun c ↦
      (klTerm_sub_eq_zero_iff (hp0 c) (hq0 c)).mp (h c (Finset.mem_univ c)),
    fun hpq c _ ↦ by subst hpq; simp⟩

/-- The total variation distance $d_{\mathrm{TV}}(p, q) = \frac{1}{2} \sum_c |p_c - q_c|$. -/
def tvDistFinite {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ c, |p c - q c|

/-- Unfolding equation for `tvDistFinite`. -/
theorem tvDistFinite_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    tvDistFinite p q = (1 / 2 : ℝ) * ∑ c, |p c - q c| := rfl

/-- Nonnegativity of `tvDistFinite`. -/
theorem tvDistFinite_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) : 0 ≤ tvDistFinite p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ ↦ abs_nonneg _)

/-- Symmetry of `tvDistFinite`. -/
theorem tvDistFinite_symm {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    tvDistFinite p q = tvDistFinite q p := by simp only [tvDistFinite_def, abs_sub_comm]

/-- `tvDistFinite p q = 0` if and only if `p = q`. -/
theorem tvDistFinite_eq_zero_iff {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    tvDistFinite p q = 0 ↔ p = q := by
  rw [tvDistFinite_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ abs_nonneg _)]
  exact ⟨fun h ↦ funext fun c ↦ sub_eq_zero.mp (abs_eq_zero.mp (h c (Finset.mem_univ c))),
    fun hpq c _ ↦ by subst hpq; simp⟩

end DiscreteDivergences

section BasinConditionalRelation

/-- Positivity of final basin occupation `P.real {ω | z_end ω ∈ Ω c}` when `0 < πB c`. -/
theorem basin_pos_of_target_pos {Ω_traj E ι : Type*} [MeasurableSpace Ω_traj]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {z_end : Ω_traj → E} {Ω : ι → Set E}
    {W : Ω_traj → ℝ} {β ΔF : ℝ} {πB : ι → ℝ} {c : ι}
    (hBasin : ∫ ω in {ω | z_end ω ∈ Ω c}, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c)
    (hπB : 0 < πB c) : 0 < P.real {ω | z_end ω ∈ Ω c} := by
  by_contra hle; push Not at hle
  have hmeas0 : P {ω | z_end ω ∈ Ω c} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp (le_antisymm hle measureReal_nonneg)
  have hint0 : ∫ ω in {ω | z_end ω ∈ Ω c}, Real.exp (-β * W ω) ∂P = 0 := by
    rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
  linarith [mul_pos (Real.exp_pos (-β * ΔF)) hπB]

/-- Basin conditional expectation identity (`eq:basin`) in ratio form. -/
theorem basin_cond_exp_eq {Ω_traj E ι : Type*} [MeasurableSpace Ω_traj]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {z_end : Ω_traj → E} {Ω : ι → Set E}
    {W : Ω_traj → ℝ} {β ΔF : ℝ} {πB hatPi : ι → ℝ} {c : ι}
    (hBasin : ∫ ω in {ω | z_end ω ∈ Ω c}, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c)
    (hhatPi : hatPi c = P.real {ω | z_end ω ∈ Ω c}) (hπB : 0 < πB c) :
    hatPi c * ((∫ ω in {ω | z_end ω ∈ Ω c}, Real.exp (-β * W ω) ∂P) / hatPi c) =
      Real.exp (-β * ΔF) * πB c := by
  have hpos : 0 < hatPi c := hhatPi ▸ basin_pos_of_target_pos hBasin hπB
  rw [mul_div_cancel₀ _ hpos.ne', hBasin]

/-- Basin conditional expectation identity (`eq:basin`) via Mathlib's `P[|{ω | z_end ω ∈ Ω c}]`. -/
theorem basin_condMeasure_exp_eq {Ω_traj E ι : Type*} [MeasurableSpace Ω_traj]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {z_end : Ω_traj → E} {Ω : ι → Set E}
    {W : Ω_traj → ℝ} {β ΔF : ℝ} {πB : ι → ℝ} {c : ι}
    (hBasin : ∫ ω in {ω | z_end ω ∈ Ω c}, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c)
    (hπB : 0 < πB c) :
    P.real {ω | z_end ω ∈ Ω c} *
        (∫ ω, Real.exp (-β * W ω) ∂(P[|{ω | z_end ω ∈ Ω c}])) =
      Real.exp (-β * ΔF) * πB c := by
  have hpos : 0 < P.real {ω | z_end ω ∈ Ω c} := basin_pos_of_target_pos hBasin hπB
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change P.real {ω | z_end ω ∈ Ω c} *
      ((P.real {ω | z_end ω ∈ Ω c})⁻¹ *
        ∫ ω in {ω | z_end ω ∈ Ω c}, Real.exp (-β * W ω) ∂P) = Real.exp (-β * ΔF) * πB c
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, hBasin]

end BasinConditionalRelation

section VarianceAndDissipationFloors

private lemma integrableOn_sq_sub_const {Ω_traj : Type*} [MeasurableSpace Ω_traj]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {s : Set Ω_traj} {X : Ω_traj → ℝ}
    (hX2 : IntegrableOn (fun ω ↦ X ω ^ 2) s P) (hX : IntegrableOn X s P) (m : ℝ) :
    IntegrableOn (fun ω ↦ (X ω - m) ^ 2) s P := by
  have hsq : (fun ω ↦ (X ω - m) ^ 2) = fun ω ↦ X ω ^ 2 - 2 * m * X ω + m ^ 2 := by ext ω; ring
  have hint1 : Integrable (fun ω ↦ X ω ^ 2 - 2 * m * X ω) (P.restrict s) :=
    hX2.sub (hX.const_mul (2 * m))
  rw [IntegrableOn, hsq]; exact hint1.add integrableOn_const

private lemma basin_second_moment_decomp {Ω_traj : Type*} [MeasurableSpace Ω_traj]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {s : Set Ω_traj}
    {X : Ω_traj → ℝ} (hX2 : IntegrableOn (fun ω ↦ X ω ^ 2) s P)
    (hX : IntegrableOn X s P) {μ_X π_c : ℝ}
    (hBasin : ∫ ω in s, X ω ∂P = μ_X * π_c) (hμ_ne : μ_X ≠ 0) :
    ∫ ω in s, X ω ^ 2 ∂P =
      μ_X ^ 2 * (π_c ^ 2 / P.real s) + ∫ ω in s, (X ω - μ_X * (π_c / P.real s)) ^ 2 ∂P := by
  let m := μ_X * (π_c / P.real s)
  have hsq : (fun ω ↦ (X ω - m) ^ 2) = fun ω ↦ X ω ^ 2 - 2 * m * X ω + m ^ 2 := by ext ω; ring
  have hint1 : Integrable (fun ω ↦ X ω ^ 2 - 2 * m * X ω) (P.restrict s) :=
    hX2.sub (hX.const_mul (2 * m))
  have hR : ∫ ω in s, (X ω - m) ^ 2 ∂P =
      (∫ ω in s, X ω ^ 2 ∂P) - 2 * m * (∫ ω in s, X ω ∂P) + m ^ 2 * P.real s := by
    rw [hsq, integral_add hint1 integrableOn_const,
      integral_sub (f := fun ω ↦ X ω ^ 2) (g := fun ω ↦ 2 * m * X ω) hX2 (hX.const_mul (2 * m)),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (P.real s) (m ^ 2)]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := s)) with hs0 | hs_pos
  · have hrest : P.restrict s = 0 :=
      Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top P s)).mp hs0.symm)
    have hπ0 : π_c = 0 :=
      (mul_eq_zero.mp (by rw [← hBasin, hrest, integral_zero_measure])).resolve_left hμ_ne
    simp [hrest, ← hs0, hπ0]
  · have hs_ne : P.real s ≠ 0 := hs_pos.ne'
    have halg : 2 * m * (μ_X * π_c) - m ^ 2 * P.real s = μ_X ^ 2 * (π_c ^ 2 / P.real s) := by
      dsimp [m]; field_simp [hs_ne]; ring
    rw [hR, hBasin]; linarith

private lemma relVariance_sub_chiSq_eq {Ω_traj ι : Type*} [MeasurableSpace Ω_traj] [Fintype ι]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {B : ι → Set Ω_traj}
    (hPart : IsBasinPartition B) {W : Ω_traj → ℝ} {β ΔF : ℝ} {πB : ι → ℝ}
    (hExpSq_int : Integrable (fun ω ↦ Real.exp (-β * W ω) ^ 2) P)
    (hExp_int : Integrable (fun ω ↦ Real.exp (-β * W ω)) P)
    (hJarz : ∫ ω, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF))
    (hBasin : ∀ c, ∫ ω in B c, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c) :
    (∫ ω, (Real.exp (-β * W ω) - ∫ ω', Real.exp (-β * W ω') ∂P) ^ 2 ∂P) /
        (∫ ω, Real.exp (-β * W ω) ∂P) ^ 2 - chiSqDiv πB (fun c ↦ P.real (B c)) =
    (Real.exp (-β * ΔF) ^ 2)⁻¹ * ∑ c, ∫ ω in B c,
      (Real.exp (-β * W ω) - Real.exp (-β * ΔF) * (πB c / P.real (B c))) ^ 2 ∂P := by
  let X : Ω_traj → ℝ := fun ω ↦ Real.exp (-β * W ω)
  let μ_X : ℝ := Real.exp (-β * ΔF)
  have hμ_ne : μ_X ≠ 0 := (Real.exp_pos _).ne'
  have hvar : ∫ ω, (X ω - μ_X) ^ 2 ∂P = (∫ ω, X ω ^ 2 ∂P) - μ_X ^ 2 := by
    have hsq : (fun ω ↦ (X ω - μ_X) ^ 2) = fun ω ↦ X ω ^ 2 - 2 * μ_X * X ω + μ_X ^ 2 := by
      ext ω; ring
    have hint1 : Integrable (fun ω ↦ X ω ^ 2 - 2 * μ_X * X ω) P :=
      hExpSq_int.sub (hExp_int.const_mul (2 * μ_X))
    rw [hsq, integral_add hint1 (integrable_const _),
      integral_sub (f := fun ω ↦ X ω ^ 2) (g := fun ω ↦ 2 * μ_X * X ω)
        hExpSq_int (hExp_int.const_mul (2 * μ_X)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω, X ω ^ 2 ∂P) - 2 * μ_X * (∫ ω, Real.exp (-β * W ω) ∂P) + μ_X ^ 2 =
      (∫ ω, X ω ^ 2 ∂P) - μ_X ^ 2
    rw [hJarz]; ring
  have hsum2 : ∫ ω, X ω ^ 2 ∂P = ∑ c, ∫ ω in B c, X ω ^ 2 ∂P := by
    rw [← setIntegral_univ, ← hPart.iUnion_eq_univ,
      integral_iUnion_fintype hPart.measurableSet hPart.pairwise_disjoint
        (fun _ ↦ hExpSq_int.integrableOn)]
  have hterm : ∀ c, ∫ ω in B c, X ω ^ 2 ∂P =
      μ_X ^ 2 * (πB c ^ 2 / P.real (B c)) +
        ∫ ω in B c, (X ω - μ_X * (πB c / P.real (B c))) ^ 2 ∂P :=
    fun c ↦ basin_second_moment_decomp hExpSq_int.integrableOn hExp_int.integrableOn
      (hBasin c) hμ_ne
  change (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P) / (∫ ω, X ω ∂P) ^ 2 -
      chiSqDiv πB (fun c ↦ P.real (B c)) =
    (μ_X ^ 2)⁻¹ * ∑ c, ∫ ω in B c, (X ω - μ_X * (πB c / P.real (B c))) ^ 2 ∂P
  rw [hJarz]
  change (∫ ω, (X ω - μ_X) ^ 2 ∂P) / μ_X ^ 2 - chiSqDiv πB (fun c ↦ P.real (B c)) = _
  rw [hvar, hsum2]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [chiSqDiv_def]
  have hμ2_ne : μ_X ^ 2 ≠ 0 := pow_ne_zero 2 hμ_ne
  field_simp [hμ2_ne]; ring

/-- Relative variance floor (`eq:chi2general`): the relative variance of `exp(-β W)` is at least
`chiSqDiv πB (fun c ↦ P.real (B c))`. -/
theorem relVariance_ge_chiSq {Ω_traj ι : Type*} [MeasurableSpace Ω_traj] [Fintype ι]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {B : ι → Set Ω_traj}
    (hPart : IsBasinPartition B) {W : Ω_traj → ℝ} {β ΔF : ℝ} {πB : ι → ℝ}
    (hExpSq_int : Integrable (fun ω ↦ Real.exp (-β * W ω) ^ 2) P)
    (hExp_int : Integrable (fun ω ↦ Real.exp (-β * W ω)) P)
    (hJarz : ∫ ω, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF))
    (hBasin : ∀ c, ∫ ω in B c, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c) :
    (∫ ω, (Real.exp (-β * W ω) - ∫ ω', Real.exp (-β * W ω') ∂P) ^ 2 ∂P) /
        (∫ ω, Real.exp (-β * W ω) ∂P) ^ 2 ≥ chiSqDiv πB (fun c ↦ P.real (B c)) := by
  have hdiff := relVariance_sub_chiSq_eq hPart hExpSq_int hExp_int hJarz hBasin
  have hnonneg :
      0 ≤ (Real.exp (-β * ΔF) ^ 2)⁻¹ * ∑ c, ∫ ω in B c,
        (Real.exp (-β * W ω) - Real.exp (-β * ΔF) * (πB c / P.real (B c))) ^ 2 ∂P :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (Finset.sum_nonneg fun c _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Equality in `relVariance_ge_chiSq` holds iff `exp(-β W)` is a.s. constant on each basin. -/
theorem relVariance_eq_chiSq_iff {Ω_traj ι : Type*} [MeasurableSpace Ω_traj] [Fintype ι]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {B : ι → Set Ω_traj}
    (hPart : IsBasinPartition B) {W : Ω_traj → ℝ} {β ΔF : ℝ} {πB : ι → ℝ}
    (hExpSq_int : Integrable (fun ω ↦ Real.exp (-β * W ω) ^ 2) P)
    (hExp_int : Integrable (fun ω ↦ Real.exp (-β * W ω)) P)
    (hJarz : ∫ ω, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF))
    (hBasin : ∀ c, ∫ ω in B c, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c) :
    (∫ ω, (Real.exp (-β * W ω) - ∫ ω', Real.exp (-β * W ω') ∂P) ^ 2 ∂P) /
          (∫ ω, Real.exp (-β * W ω) ∂P) ^ 2 = chiSqDiv πB (fun c ↦ P.real (B c)) ↔
      ∀ c, 0 < P.real (B c) → ∀ᵐ ω ∂(P.restrict (B c)),
        Real.exp (-β * W ω) = Real.exp (-β * ΔF) * (πB c / P.real (B c)) := by
  have hdiff := relVariance_sub_chiSq_eq hPart hExpSq_int hExp_int hJarz hBasin
  have hμ2_pos : 0 < (Real.exp (-β * ΔF) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (Real.exp_pos _))
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hμ2_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  refine ⟨fun h c _ ↦ ?_, fun h c _ ↦ ?_⟩
  · have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrableOn_sq_sub_const hExpSq_int.integrableOn hExp_int.integrableOn _)).mp
      (h c (Finset.mem_univ c))
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := P) (s := B c)) with hs0 | hs_pos
    · rw [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top P _)).mp hs0.symm),
        integral_zero_measure]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [h c hs_pos] with ω hω
      simp only [Pi.zero_apply]; rw [hω, sub_self, sq, zero_mul]

/-- KL dissipation floor (Appendix B): for `β > 0` and positive `πB`, mean dissipation is
bounded below by `klDivFinite (fun c ↦ P.real (B c)) πB` via Jensen's inequality on `Real.exp`. -/
theorem dissipation_ge_klDiv {Ω_traj ι : Type*} [MeasurableSpace Ω_traj] [Fintype ι]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {B : ι → Set Ω_traj}
    (hPart : IsBasinPartition B) {W : Ω_traj → ℝ} {β ΔF : ℝ} {πB : ι → ℝ}
    (hβ : 0 < β) (hπB_pos : ∀ c, 0 < πB c)
    (hW_int : Integrable W P) (hExp_int : Integrable (fun ω ↦ Real.exp (-β * W ω)) P)
    (hBasin : ∀ c, ∫ ω in B c, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c) :
    β * (∫ ω, W ω ∂P) - β * ΔF ≥ klDivFinite (fun c ↦ P.real (B c)) πB := by
  have hhat_pos : ∀ c, 0 < P.real (B c) :=
    fun c ↦ basin_pos_of_target_pos (z_end := id) (Ω := B) (hBasin c) (hπB_pos c)
  have hhat_sum : ∑ c, P.real (B c) = 1 := sum_basinWeight_eq_one P hPart
  have hW_sum : ∫ ω, W ω ∂P = ∑ c, ∫ ω in B c, W ω ∂P := by
    rw [← setIntegral_univ, ← hPart.iUnion_eq_univ,
      integral_iUnion_fintype hPart.measurableSet hPart.pairwise_disjoint
        (fun _ ↦ hW_int.integrableOn)]
  have hbasin_bound : ∀ c,
      P.real (B c) * Real.log (P.real (B c) / πB c) ≤
        β * (∫ ω in B c, W ω ∂P) - P.real (B c) * (β * ΔF) := by
    intro c
    have hc_pos : 0 < P.real (B c) := hhat_pos c
    have hc_meas_ne0 : P (B c) ≠ 0 := fun h0 ↦ by
      have : P.real (B c) = 0 := by simp [Measure.real, h0]
      linarith
    have : IsProbabilityMeasure (P[|B c]) := ProbabilityTheory.cond_isProbabilityMeasure hc_meas_ne0
    have hjensen :
        Real.exp (∫ ω, -β * W ω ∂(P[|B c])) ≤ ∫ ω, Real.exp (-β * W ω) ∂(P[|B c]) :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ Set.mem_univ _)
        ((hW_int.const_mul (-β)).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hc_meas_ne0))
        (hExp_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hc_meas_ne0))
    have hcond_exp :
        ∫ ω, Real.exp (-β * W ω) ∂(P[|B c]) = Real.exp (-β * ΔF) * πB c / P.real (B c) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        inv_mul_eq_div, hBasin c]; rfl
    have hcond_W :
        ∫ ω, -β * W ω ∂(P[|B c]) = -β * ((∫ ω in B c, W ω ∂P) / P.real (B c)) := by
      rw [integral_const_mul, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
        smul_eq_mul, inv_mul_eq_div]; rfl
    rw [hcond_W, hcond_exp] at hjensen
    have hlog := Real.log_le_log (Real.exp_pos _) hjensen
    rw [Real.log_exp, Real.log_div (mul_pos (Real.exp_pos _) (hπB_pos c)).ne' hc_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' (hπB_pos c).ne', Real.log_exp] at hlog
    have hlog_inv :
        Real.log (P.real (B c) / πB c) = -(Real.log (πB c) - Real.log (P.real (B c))) := by
      rw [Real.log_div hc_pos.ne' (hπB_pos c).ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hlog hc_pos.le
    have hc_ne : P.real (B c) ≠ 0 := hc_pos.ne'
    have hmul_lhs : P.real (B c) * (-β * ((∫ ω in B c, W ω ∂P) / P.real (B c))) =
        -(β * (∫ ω in B c, W ω ∂P)) := by field_simp [hc_ne]
    rw [hmul_lhs] at hmul; rw [hlog_inv]; linarith
  calc klDivFinite (fun c ↦ P.real (B c)) πB
      ≤ ∑ c, (β * (∫ ω in B c, W ω ∂P) - P.real (B c) * (β * ΔF)) :=
        Finset.sum_le_sum fun c _ ↦ hbasin_bound c
    _ = β * (∑ c, ∫ ω in B c, W ω ∂P) - (∑ c, P.real (B c)) * (β * ΔF) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = β * (∫ ω, W ω ∂P) - β * ΔF := by rw [← hW_sum, hhat_sum, one_mul]

/-- Continuous-escort no-crossing relative variance floor (`eq:floor`, first inequality). -/
theorem escort_relVariance_ge_chiSq {Ω_traj ι : Type*} [MeasurableSpace Ω_traj] [Fintype ι]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {A B : ι → Set Ω_traj}
    (hPartB : IsBasinPartition B) (hNoCross : ∀ c, B c =ᵐ[P] A c)
    {W : Ω_traj → ℝ} {β ΔF : ℝ} {πA πB : ι → ℝ}
    (hπA : ∀ c, πA c = P.real (A c))
    (hExpSq_int : Integrable (fun ω ↦ Real.exp (-β * W ω) ^ 2) P)
    (hExp_int : Integrable (fun ω ↦ Real.exp (-β * W ω)) P)
    (hJarz : ∫ ω, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF))
    (hBasin : ∀ c, ∫ ω in B c, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c) :
    (∫ ω, (Real.exp (-β * W ω) - ∫ ω', Real.exp (-β * W ω') ∂P) ^ 2 ∂P) /
        (∫ ω, Real.exp (-β * W ω) ∂P) ^ 2 ≥ chiSqDiv πB πA := by
  have hEq : (fun c ↦ P.real (B c)) = πA :=
    funext fun c ↦ by rw [measureReal_congr (hNoCross c), ← hπA c]
  rw [← hEq]; exact relVariance_ge_chiSq hPartB hExpSq_int hExp_int hJarz hBasin

/-- Continuous-escort no-crossing dissipation floor (`eq:floor`, second inequality). -/
theorem escort_dissipation_ge_klDiv {Ω_traj ι : Type*} [MeasurableSpace Ω_traj] [Fintype ι]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {A B : ι → Set Ω_traj}
    (hPartB : IsBasinPartition B) (hNoCross : ∀ c, B c =ᵐ[P] A c)
    {W : Ω_traj → ℝ} {β ΔF : ℝ} {πA πB : ι → ℝ}
    (hβ : 0 < β) (hπA : ∀ c, πA c = P.real (A c)) (hπB_pos : ∀ c, 0 < πB c)
    (hW_int : Integrable W P) (hExp_int : Integrable (fun ω ↦ Real.exp (-β * W ω)) P)
    (hBasin : ∀ c, ∫ ω in B c, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c) :
    β * (∫ ω, W ω ∂P) - β * ΔF ≥ klDivFinite πA πB := by
  have hEq : (fun c ↦ P.real (B c)) = πA :=
    funext fun c ↦ by rw [measureReal_congr (hNoCross c), ← hπA c]
  rw [← hEq]; exact dissipation_ge_klDiv hPartB hβ hπB_pos hW_int hExp_int hBasin

end VarianceAndDissipationFloors

section MinimalTeleportationActivity

/-- Basin occupation balance (Appendix B): net probability change equals net expected jumps. -/
theorem basin_occupation_balance {Ω_traj ι : Type*} [MeasurableSpace Ω_traj]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {A B : ι → Set Ω_traj}
    {nIn nOut : ι → Ω_traj → ℝ} {πA hatPi : ι → ℝ} {c : ι}
    (hA : MeasurableSet (A c)) (hB : MeasurableSet (B c))
    (hnIn_int : Integrable (nIn c) P) (hnOut_int : Integrable (nOut c) P)
    (hbal : ∀ ω, (B c).indicator (1 : Ω_traj → ℝ) ω - (A c).indicator 1 ω = nIn c ω - nOut c ω)
    (hhatPi : hatPi c = P.real (B c)) (hπA : πA c = P.real (A c)) :
    hatPi c - πA c = (∫ ω, nIn c ω ∂P) - (∫ ω, nOut c ω ∂P) := by
  have hint_lhs :
      ∫ ω, ((B c).indicator (1 : Ω_traj → ℝ) ω - (A c).indicator 1 ω) ∂P = hatPi c - πA c := by
    rw [integral_sub (f := (B c).indicator (1 : Ω_traj → ℝ)) (g := (A c).indicator 1)
        ((integrable_const (1 : ℝ)).indicator hB) ((integrable_const (1 : ℝ)).indicator hA),
      integral_indicator_one hB, integral_indicator_one hA, hhatPi, hπA]
  rw [← hint_lhs, ← integral_sub hnIn_int hnOut_int]
  congr 1; ext ω; exact hbal ω

private lemma integral_finset_sum_eq {Ω_traj ι : Type*} [MeasurableSpace Ω_traj]
    {P : Measure Ω_traj} (s : Finset ι) (g : ι → Ω_traj → ℝ)
    (hg : ∀ c ∈ s, Integrable (g c) P) :
    (∫ ω, ∑ c ∈ s, g c ω ∂P) = ∑ c ∈ s, ∫ ω, g c ω ∂P ∧
      Integrable (fun ω ↦ ∑ c ∈ s, g c ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hg a (Finset.mem_insert_self a s)
    obtain ⟨ih_eq, ih_int⟩ := ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)
    simp_rw [Finset.sum_insert ha]
    exact ⟨by rw [integral_add (f := g a) (g := fun ω ↦ ∑ c ∈ s, g c ω) ha_int ih_int, ih_eq],
      ha_int.add ih_int⟩

/-- Minimal teleportation activity (`eq:activity`): `∫ ω, n ω ∂P ≥ tvDistFinite hatPi πA`. -/
theorem mean_jumps_ge_half_l1 {Ω_traj ι : Type*} [MeasurableSpace Ω_traj] [Fintype ι]
    {P : Measure Ω_traj} [IsProbabilityMeasure P] {A B : ι → Set Ω_traj}
    {nIn nOut : ι → Ω_traj → ℝ} {n : Ω_traj → ℝ} {πA hatPi : ι → ℝ}
    (hA : ∀ c, MeasurableSet (A c)) (hB : ∀ c, MeasurableSet (B c))
    (hnIn_nonneg : ∀ c ω, 0 ≤ nIn c ω) (hnOut_nonneg : ∀ c ω, 0 ≤ nOut c ω)
    (hnIn_int : ∀ c, Integrable (nIn c) P) (hnOut_int : ∀ c, Integrable (nOut c) P)
    (hbal : ∀ c ω, (B c).indicator (1 : Ω_traj → ℝ) ω - (A c).indicator 1 ω = nIn c ω - nOut c ω)
    (hn : ∀ ω, n ω = (1 / 2 : ℝ) * ∑ c, (nIn c ω + nOut c ω))
    (hhatPi : ∀ c, hatPi c = P.real (B c)) (hπA : ∀ c, πA c = P.real (A c)) :
    ∫ ω, n ω ∂P ≥ tvDistFinite hatPi πA := by
  have hterm : ∀ c, |hatPi c - πA c| ≤ (∫ ω, nIn c ω ∂P) + (∫ ω, nOut c ω ∂P) := fun c ↦ by
    rw [basin_occupation_balance (hA c) (hB c) (hnIn_int c) (hnOut_int c) (hbal c)
      (hhatPi c) (hπA c)]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (integral_nonneg (hnIn_nonneg c)),
        abs_of_nonneg (integral_nonneg (hnOut_nonneg c))])
  have hint_n :
      ∫ ω, n ω ∂P = (1 / 2 : ℝ) * ∑ c, ((∫ ω, nIn c ω ∂P) + (∫ ω, nOut c ω ∂P)) := by
    simp_rw [hn]
    rw [integral_const_mul, (integral_finset_sum_eq Finset.univ (fun c ω ↦ nIn c ω + nOut c ω)
      (fun c _ ↦ (hnIn_int c).add (hnOut_int c))).1]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ integral_add (hnIn_int c) (hnOut_int c)
  rw [ge_iff_le, tvDistFinite_def, hint_n]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hterm c) (by norm_num)

/-- Zero-variance teleportation threshold (`eq:threshold`): vanishing relative variance forces
`hatPi = πB` and `∫ ω, n ω ∂P ≥ tvDistFinite πA πB`. -/
theorem mean_jumps_ge_tvDist_of_zero_variance {Ω_traj ι : Type*} [MeasurableSpace Ω_traj]
    [Fintype ι] {P : Measure Ω_traj} [IsProbabilityMeasure P] {A B : ι → Set Ω_traj}
    (hPartB : IsBasinPartition B) (hA : ∀ c, MeasurableSet (A c))
    {W : Ω_traj → ℝ} {β ΔF : ℝ} {πA πB hatPi : ι → ℝ}
    {nIn nOut : ι → Ω_traj → ℝ} {n : Ω_traj → ℝ}
    (hπB_pos : ∀ c, 0 < πB c) (hπB_sum : ∑ c, πB c = 1)
    (hExpSq_int : Integrable (fun ω ↦ Real.exp (-β * W ω) ^ 2) P)
    (hExp_int : Integrable (fun ω ↦ Real.exp (-β * W ω)) P)
    (hJarz : ∫ ω, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF))
    (hBasin : ∀ c, ∫ ω in B c, Real.exp (-β * W ω) ∂P = Real.exp (-β * ΔF) * πB c)
    (hZeroVar :
      (∫ ω, (Real.exp (-β * W ω) - ∫ ω', Real.exp (-β * W ω') ∂P) ^ 2 ∂P) /
        (∫ ω, Real.exp (-β * W ω) ∂P) ^ 2 = 0)
    (hnIn_nonneg : ∀ c ω, 0 ≤ nIn c ω) (hnOut_nonneg : ∀ c ω, 0 ≤ nOut c ω)
    (hnIn_int : ∀ c, Integrable (nIn c) P) (hnOut_int : ∀ c, Integrable (nOut c) P)
    (hbal : ∀ c ω, (B c).indicator (1 : Ω_traj → ℝ) ω - (A c).indicator 1 ω = nIn c ω - nOut c ω)
    (hn : ∀ ω, n ω = (1 / 2 : ℝ) * ∑ c, (nIn c ω + nOut c ω))
    (hhatPi : ∀ c, hatPi c = P.real (B c)) (hπA : ∀ c, πA c = P.real (A c)) :
    hatPi = πB ∧ ∫ ω, n ω ∂P ≥ tvDistFinite πA πB := by
  have hhat_pos : ∀ c, 0 < hatPi c := fun c ↦ by
    rw [hhatPi c]; exact basin_pos_of_target_pos (z_end := id) (Ω := B) (hBasin c) (hπB_pos c)
  have hhat_sum : ∑ c, hatPi c = 1 := by simp_rw [hhatPi]; exact sum_basinWeight_eq_one P hPartB
  have hchi_le : chiSqDiv πB hatPi ≤ 0 := by
    have hge := relVariance_ge_chiSq hPartB hExpSq_int hExp_int hJarz hBasin
    have hfun : (fun c ↦ P.real (B c)) = hatPi := funext fun c ↦ (hhatPi c).symm
    rw [hZeroVar, hfun] at hge; exact hge
  have hπ_eq : hatPi = πB := ((chiSqDiv_eq_zero_iff hhat_pos hπB_sum hhat_sum).mp
    (le_antisymm hchi_le (chiSqDiv_nonneg hhat_pos hπB_sum hhat_sum))).symm
  refine ⟨hπ_eq, ?_⟩
  have hact := mean_jumps_ge_half_l1 hA hPartB.measurableSet hnIn_nonneg hnOut_nonneg
    hnIn_int hnOut_int hbal hn hhatPi hπA
  rw [hπ_eq, tvDistFinite_symm] at hact; exact hact

end MinimalTeleportationActivity

section ConcreteTwoBasinWitness

/-- Four-atom discrete measure on `Bool × Bool` parameterized by `NNReal` weights. -/
def boolPairMeasure (w00 w01 w10 w11 : NNReal) : Measure (Bool × Bool) :=
  (w00 : ENNReal) • Measure.dirac (false, false) + (w01 : ENNReal) • Measure.dirac (false, true) +
    (w10 : ENNReal) • Measure.dirac (true, false) + (w11 : ENNReal) • Measure.dirac (true, true)

private lemma boolPairMeasure_integral (w00 w01 w10 w11 : NNReal) (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂boolPairMeasure w00 w01 w10 w11 =
      (w00 : ℝ) * f (false, false) + (w01 : ℝ) * f (false, true) +
        (w10 : ℝ) * f (true, false) + (w11 : ℝ) * f (true, true) := by
  have : IsFiniteMeasure ((w00 : ENNReal) • Measure.dirac (false, false)) := ⟨by simp⟩
  have : IsFiniteMeasure ((w01 : ENNReal) • Measure.dirac (false, true)) := ⟨by simp⟩
  have : IsFiniteMeasure ((w10 : ENNReal) • Measure.dirac (true, false)) := ⟨by simp⟩
  have : IsFiniteMeasure ((w11 : ENNReal) • Measure.dirac (true, true)) := ⟨by simp⟩
  rw [boolPairMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]

private lemma boolPairMeasure_isProb {w00 w01 w10 w11 : NNReal} (hsum : w00 + w01 + w10 + w11 = 1) :
    IsProbabilityMeasure (boolPairMeasure w00 w01 w10 w11) where
  measure_univ := by
    simp only [boolPairMeasure, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact_mod_cast hsum

private lemma boolProj_isBasinPartition (fst : Bool) :
    IsBasinPartition (fun c : Bool ↦ {ω : Bool × Bool | (if fst then ω.1 else ω.2) = c}) := by
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun c₁ c₂ hne ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  · ext ω; cases fst <;> simp

/-- Discrete probability measure on `Bool × Bool` with basin weights `(3/4, 1/4)`. -/
def twoBasinMeasure : Measure (Bool × Bool) := boolPairMeasure (3 / 8) (3 / 8) (1 / 8) (1 / 8)

/-- Non-constant within-basin work values on `Bool × Bool` for `β = 1`, `ΔF = 0`, `πB = (1/4, 3/4)`.
-/
def twoBasinWork (ω : Bool × Bool) : ℝ :=
  match ω with
  | (false, false) => -Real.log (1 / 2)
  | (false, true) => -Real.log (1 / 6)
  | (true, false) => -Real.log 4
  | (true, true) => -Real.log 2

/-- Discrete zero-variance teleportation measure on `Bool × Bool` with initial weights
`(3/4, 1/4)` and final weights `(1/4, 3/4)`. -/
def twoBasinTeleportMeasure : Measure (Bool × Bool) := boolPairMeasure (1 / 4) (1 / 2) 0 (1 / 4)

/-- Concrete non-degenerate two-basin witness on `Bool` with asymmetric weights `(3/4, 1/4)` vs
`(1/4, 3/4)` and non-constant intra-basin work, strictly exceeding both the $\chi^2$ relative
variance floor (`77/48 > 4/3`) and the KL dissipation floor, and instantiating the zero-variance
teleportation threshold (`1/2 ≥ 1/2`). -/
theorem twoBasin_floors_and_teleport_witness :
    let πA : Bool → ℝ := fun c ↦ if c then 1 / 4 else 3 / 4
    let πB : Bool → ℝ := fun c ↦ if c then 3 / 4 else 1 / 4
    let nIn : Bool → Bool × Bool → ℝ := fun c ω ↦ if ω.1 ≠ c ∧ ω.2 = c then 1 else 0
    let nOut : Bool → Bool × Bool → ℝ := fun c ω ↦ if ω.1 = c ∧ ω.2 ≠ c then 1 else 0
    let n : Bool × Bool → ℝ := fun ω ↦ (1 / 2 : ℝ) * ∑ c, (nIn c ω + nOut c ω)
    IsProbabilityMeasure twoBasinMeasure ∧ IsProbabilityMeasure twoBasinTeleportMeasure ∧
      chiSqDiv πB πA <
        (∫ ω, (Real.exp (-1 * twoBasinWork ω) -
            ∫ ω', Real.exp (-1 * twoBasinWork ω') ∂twoBasinMeasure) ^ 2 ∂twoBasinMeasure) /
          (∫ ω, Real.exp (-1 * twoBasinWork ω) ∂twoBasinMeasure) ^ 2 ∧
      klDivFinite πA πB < 1 * (∫ ω, twoBasinWork ω ∂twoBasinMeasure) - 1 * 0 ∧
      tvDistFinite πA πB ≤ ∫ ω, n ω ∂twoBasinTeleportMeasure ∧
      ∫ ω, n ω ∂twoBasinTeleportMeasure = 1 / 2 := by
  intro πA πB nIn nOut n
  let A : Bool → Set (Bool × Bool) := fun c ↦ {ω | ω.1 = c}
  let B : Bool → Set (Bool × Bool) := fun c ↦ {ω | ω.2 = c}
  have hProb1 : IsProbabilityMeasure twoBasinMeasure := by
    rw [twoBasinMeasure]; exact boolPairMeasure_isProb (by norm_num)
  have hProb2 : IsProbabilityMeasure twoBasinTeleportMeasure := by
    rw [twoBasinTeleportMeasure]; exact boolPairMeasure_isProb (by norm_num)
  have hPartA : IsBasinPartition A := boolProj_isBasinPartition true
  have hPartB : IsBasinPartition B := boolProj_isBasinPartition false
  have hInt1 : ∀ f : Bool × Bool → ℝ, ∫ ω, f ω ∂twoBasinMeasure =
      (3 / 8 : ℝ) * f (false, false) + (3 / 8 : ℝ) * f (false, true) +
        (1 / 8 : ℝ) * f (true, false) + (1 / 8 : ℝ) * f (true, true) := fun f ↦ by
    rw [twoBasinMeasure, boolPairMeasure_integral]; norm_num
  have hInt2 : ∀ f : Bool × Bool → ℝ, ∫ ω, f ω ∂twoBasinTeleportMeasure =
      (1 / 4 : ℝ) * f (false, false) + (1 / 2 : ℝ) * f (false, true) +
        (1 / 4 : ℝ) * f (true, true) := fun f ↦ by
    rw [twoBasinTeleportMeasure, boolPairMeasure_integral]; norm_num
  have hexp_val :
      Real.exp (-1 * twoBasinWork (false, false)) = 1 / 2 ∧
      Real.exp (-1 * twoBasinWork (false, true)) = 1 / 6 ∧
      Real.exp (-1 * twoBasinWork (true, false)) = 4 ∧
      Real.exp (-1 * twoBasinWork (true, true)) = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [twoBasinWork, Real.exp_neg, Real.exp_log]
  have hJarz1 : ∫ ω, Real.exp (-1 * twoBasinWork ω) ∂twoBasinMeasure = Real.exp (-1 * 0) := by
    rw [hInt1, hexp_val.1, hexp_val.2.1, hexp_val.2.2.1, hexp_val.2.2.2]; norm_num
  have hBasin1 : ∀ c,
      ∫ ω in A c, Real.exp (-1 * twoBasinWork ω) ∂twoBasinMeasure =
        Real.exp (-1 * 0) * πB c := fun c ↦ by
    rw [← integral_indicator (hPartA.measurableSet c), hInt1]
    cases c <;> simp only [A, πB, Set.indicator_apply, Set.mem_ofPred_eq, Bool.false_eq_true,
      ↓reduceIte, neg_mul, one_mul, neg_zero, Real.exp_zero]
    · rw [show -twoBasinWork (false, false) = -1 * twoBasinWork (false, false) by ring,
        show -twoBasinWork (false, true) = -1 * twoBasinWork (false, true) by ring,
        hexp_val.1, hexp_val.2.1]; norm_num
    · rw [show -twoBasinWork (true, false) = -1 * twoBasinWork (true, false) by ring,
        show -twoBasinWork (true, true) = -1 * twoBasinWork (true, true) by ring,
        hexp_val.2.2.1, hexp_val.2.2.2]; norm_num
  have hge_var :=
    relVariance_ge_chiSq hPartA Integrable.of_finite Integrable.of_finite hJarz1 hBasin1
  have hge_kl := dissipation_ge_klDiv hPartA zero_lt_one
    (fun c ↦ by cases c <;> simp [πB]) Integrable.of_finite Integrable.of_finite hBasin1
  have hchi : chiSqDiv πB πA = 4 / 3 := by simp [chiSqDiv, πB, πA]; norm_num
  have hvar :
      (∫ ω, (Real.exp (-1 * twoBasinWork ω) -
          ∫ ω', Real.exp (-1 * twoBasinWork ω') ∂twoBasinMeasure) ^ 2 ∂twoBasinMeasure) /
        (∫ ω, Real.exp (-1 * twoBasinWork ω) ∂twoBasinMeasure) ^ 2 = 77 / 48 := by
    rw [hJarz1, hInt1, hexp_val.1, hexp_val.2.1, hexp_val.2.2.1, hexp_val.2.2.2]; norm_num
  have hkl : klDivFinite πA πB = (1 / 2 : ℝ) * Real.log 3 := by
    simp only [klDivFinite_def, Fintype.sum_bool, πA, πB, ↓reduceIte, Bool.false_eq_true]
    rw [show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]; ring
  have hW_mean : ∫ ω, twoBasinWork ω ∂twoBasinMeasure =
      (3 / 8 : ℝ) * Real.log 2 + (3 / 8 : ℝ) * Real.log 3 := by
    rw [hInt1]; simp only [twoBasinWork, one_div, Real.log_inv]
    rw [show Real.log 6 = Real.log 2 + Real.log 3 by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)],
        show Real.log 4 = 2 * Real.log 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num]; ring
  have hlog_cmp : Real.log 3 < 3 * Real.log 2 := by
    have h38 : Real.log 3 < Real.log (2 ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h38; simpa using h38
  have hπA_eq : ∀ c, πA c = twoBasinTeleportMeasure.real (A c) := fun c ↦ by
    rw [← integral_indicator_one (hPartA.measurableSet c), hInt2]
    cases c <;> simp [A, πA]; norm_num
  have hhat_eq : ∀ c, πB c = twoBasinTeleportMeasure.real (B c) := fun c ↦ by
    rw [← integral_indicator_one (hPartB.measurableSet c), hInt2]
    cases c <;> simp [B, πB]; norm_num
  have hJarz2 : ∫ ω, Real.exp (-1 * (0 : ℝ)) ∂twoBasinTeleportMeasure = Real.exp (-1 * 0) := by
    rw [hInt2]; norm_num
  have hBasin2 : ∀ c,
      ∫ ω in B c, Real.exp (-1 * (0 : ℝ)) ∂twoBasinTeleportMeasure =
        Real.exp (-1 * 0) * πB c := fun c ↦ by
    rw [← integral_indicator (hPartB.measurableSet c), hInt2]
    cases c <;> simp [B, πB]; norm_num
  have hZeroVar :
      (∫ ω, (Real.exp (-1 * (0 : ℝ)) -
          ∫ ω', Real.exp (-1 * (0 : ℝ)) ∂twoBasinTeleportMeasure) ^ 2 ∂twoBasinTeleportMeasure) /
        (∫ ω, Real.exp (-1 * (0 : ℝ)) ∂twoBasinTeleportMeasure) ^ 2 = 0 := by
    rw [hJarz2]; simp
  have hbal : ∀ c ω,
      (B c).indicator (1 : Bool × Bool → ℝ) ω - (A c).indicator 1 ω = nIn c ω - nOut c ω := by
    intro c ω; rcases ω with ⟨a, b⟩
    cases c <;> cases a <;> cases b <;> simp [A, B, nIn, nOut]
  have hres := mean_jumps_ge_tvDist_of_zero_variance (W := fun _ ↦ (0 : ℝ)) (β := 1) (ΔF := 0)
    hPartB hPartA.measurableSet (fun c ↦ by cases c <;> simp [πB])
    (by simp [πB]; norm_num) Integrable.of_finite Integrable.of_finite hJarz2 hBasin2 hZeroVar
    (fun c ω ↦ by dsimp [nIn]; split_ifs <;> norm_num)
    (fun c ω ↦ by dsimp [nOut]; split_ifs <;> norm_num)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    hbal (fun _ ↦ rfl) hhat_eq hπA_eq
  refine ⟨hProb1, hProb2, by linarith [hge_var], by linarith [hge_kl], hres.2, ?_⟩
  rw [hInt2]; simp [n, nIn, nOut]; norm_num

end ConcreteTwoBasinWitness

section CanonicalDivergenceBridges

/-- `tvDistFinite` coincides identically with `ProbabilityTheory.finTvDist`. -/
theorem tvDistFinite_eq_finTvDist {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    tvDistFinite p q = ProbabilityTheory.finTvDist p q := by
  rw [tvDistFinite_def, ProbabilityTheory.finTvDist_def]

/-- When `p c ≠ 0` for all `c`, `klDivFinite p q` coincides with `InformationTheory.discreteKLDiv`.
-/
theorem klDivFinite_eq_discreteKLDiv {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : ∀ c, p c ≠ 0) :
    klDivFinite p q = InformationTheory.discreteKLDiv p q := by
  rw [klDivFinite_def, InformationTheory.discreteKLDiv_def]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [hp c]

end CanonicalDivergenceBridges

end Papers.arxiv_2610_40428
