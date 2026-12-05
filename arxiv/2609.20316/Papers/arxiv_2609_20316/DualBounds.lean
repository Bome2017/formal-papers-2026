module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamila Malagoda Gamage, "Continuous Dual
   Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters",
   arXiv:2609.20316, https://arxiv.org/abs/2609.20316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2609_20316.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2609_20316.DualityGap
import Papers.arxiv_2609_20316.SourceTransform

/-!
# Gauge Invariance and Soft-Maximum Bounds for the Dual Functional

Formalization of additive gauge invariance (`eq:gauge-transformation`), weighted log-sum-exp
nonnegativity (`softMax_weighted_sum_nonneg`), upper boundedness of `J_ε`, and the two-sided
value bounds under `sourceTransform` (`eq:value-soft-mean-bounds`).

## Main declarations

- `gaugeTransform`, `dualFunctional_gaugeTransform`
- `softMax_weighted_sum_nonneg`, `dualFunctional_bddAbove`,
  `dualFunctional_bounds_of_sourceTransform`

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Section 5 (`eq:gauge-transformation`, `thm:dual-attainment`, `eq:value-soft-mean-bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal

section Helpers

private theorem integrable_of_compact {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure Z) :=
  (ContinuousMap.equivBoundedOfCompact Z ℝ ⟨f, hf⟩).integrable (μ := (μ : Measure Z))

private theorem integral_pos_of_pos {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) (hf_pos : ∀ z, 0 < f z) :
    0 < ∫ z : Z, f z ∂(μ : Measure Z) := by
  have hprob : IsProbabilityMeasure (μ : Measure Z) := μ.2
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hf_pos z).le) (integrable_of_compact μ hf)]
  have hsupp : Function.support f = univ := eq_univ_of_forall fun z ↦ (hf_pos z).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

private theorem integral_exp_pos {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    0 < ∫ z : Z, Real.exp (f z) ∂(μ : Measure Z) :=
  integral_pos_of_pos μ hf.rexp fun _ ↦ Real.exp_pos _

private theorem finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem holder2_weighted_of_pos {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure Y) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1)
    {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_pos : ∀ y, 0 < f y) (hg_pos : ∀ y, 0 < g y) :
    ∫ y, f y ^ w₁ * g y ^ w₂ ∂(μ : Measure Y) ≤
      (∫ y, f y ∂(μ : Measure Y)) ^ w₁ * (∫ y, g y ∂(μ : Measure Y)) ^ w₂ := by
  have hint_f : Integrable f (μ : Measure Y) := integrable_of_compact μ hf
  have hint_g : Integrable g (μ : Measure Y) := integrable_of_compact μ hg
  have hIf_pos : 0 < ∫ y, f y ∂(μ : Measure Y) := integral_pos_of_pos μ hf hf_pos
  have hIg_pos : 0 < ∫ y, g y ∂(μ : Measure Y) := integral_pos_of_pos μ hg hg_pos
  let I₁ := ∫ y, f y ∂(μ : Measure Y)
  let I₂ := ∫ y, g y ∂(μ : Measure Y)
  have hp_cont : Continuous fun y ↦ f y ^ w₁ * g y ^ w₂ :=
    (hf.rpow_const fun y ↦ Or.inl (hf_pos y).ne').mul
      (hg.rpow_const fun y ↦ Or.inl (hg_pos y).ne')
  have hmono :
      ∫ y, (I₁ ^ w₁ * I₂ ^ w₂)⁻¹ * (f y ^ w₁ * g y ^ w₂) ∂(μ : Measure Y) ≤
        ∫ y, (w₁ * I₁⁻¹ * f y + w₂ * I₂⁻¹ * g y) ∂(μ : Measure Y) := by
    refine integral_mono ((integrable_of_compact μ hp_cont).const_mul _)
      ((hint_f.const_mul _).add (hint_g.const_mul _)) fun y ↦ ?_
    have hpt := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
      (div_nonneg (hf_pos y).le hIf_pos.le) (div_nonneg (hg_pos y).le hIg_pos.le) hw
    have hlhs : (f y / I₁) ^ w₁ * (g y / I₂) ^ w₂ =
        (I₁ ^ w₁ * I₂ ^ w₂)⁻¹ * (f y ^ w₁ * g y ^ w₂) := by
      rw [Real.div_rpow (hf_pos y).le hIf_pos.le, Real.div_rpow (hg_pos y).le hIg_pos.le, mul_inv]
      ring
    have hrhs : w₁ * (f y / I₁) + w₂ * (g y / I₂) = w₁ * I₁⁻¹ * f y + w₂ * I₂⁻¹ * g y := by
      simp only [div_eq_mul_inv]
      ring
    linarith
  rw [integral_const_mul, integral_add (hint_f.const_mul _) (hint_g.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hrhs_one : w₁ * I₁⁻¹ * I₁ + w₂ * I₂⁻¹ * I₂ = 1 := by
    rw [mul_assoc, inv_mul_cancel₀ hIf_pos.ne', mul_one,
      mul_assoc, inv_mul_cancel₀ hIg_pos.ne', mul_one, hw]
  rw [hrhs_one] at hmono
  have hpow_pos : 0 < I₁ ^ w₁ * I₂ ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hIf_pos _) (Real.rpow_pos_of_pos hIg_pos _)
  have hmul := mul_le_mul_of_nonneg_left hmono hpow_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul, mul_one] at hmul

private theorem holder_finset_weighted_of_pos {ι Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure Y) (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (f : ι → Y → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (hf_pos : ∀ i ∈ s, ∀ y, 0 < f i y) :
    ∫ y, ∏ i ∈ s, (f i y) ^ (w i / ∑ j ∈ s, w j) ∂(μ : Measure Y) ≤
      ∏ i ∈ s, (∫ y, f i y ∂(μ : Measure Y)) ^ (w i / ∑ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hw_a : 0 < w a := hw a (Finset.mem_insert_self a t)
      have hw_t : ∀ i ∈ t, 0 < w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
      have hW₂_pos : 0 < ∑ j ∈ t, w j := Finset.sum_pos hw_t ht
      let W₁ := w a
      let W₂ := ∑ j ∈ t, w j
      let W := W₁ + W₂
      have hW_pos : 0 < W := add_pos hw_a hW₂_pos
      have hW_eq : ∑ j ∈ insert a t, w j = W := Finset.sum_insert ha
      have hθ_sum : W₁ / W + W₂ / W = 1 := by rw [← add_div, div_self hW_pos.ne']
      let g₂ : Y → ℝ := fun y ↦ ∏ i ∈ t, (f i y) ^ (w i / W₂)
      have hg₂_pos : ∀ y, 0 < g₂ y := fun y ↦
        Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos
          (hf_pos i (Finset.mem_insert_of_mem hi) y) _
      have hg₂_cont : Continuous g₂ := by
        have haux : ∀ u : Finset ι, (∀ i ∈ u, Continuous (f i)) →
            (∀ i ∈ u, ∀ y, 0 < f i y) →
            Continuous fun y : Y ↦ ∏ i ∈ u, (f i y) ^ (w i / W₂) := by
          intro u
          induction u using Finset.induction_on with
          | empty => intro _ _; simpa using continuous_const
          | @insert b u hb ihu =>
            intro hfu hfpu
            have hstep : (fun y : Y ↦ ∏ i ∈ insert b u, (f i y) ^ (w i / W₂)) =
                fun y ↦ (f b y) ^ (w b / W₂) * ∏ i ∈ u, (f i y) ^ (w i / W₂) := by
              ext y; exact Finset.prod_insert hb
            rw [hstep]
            exact ((hfu b (Finset.mem_insert_self b u)).rpow_const fun y ↦
              Or.inl (hfpu b (Finset.mem_insert_self b u) y).ne').mul
              (ihu (fun i hi ↦ hfu i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hfpu i (Finset.mem_insert_of_mem hi)))
        exact haux t (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf_pos i (Finset.mem_insert_of_mem hi))
      have hrew : (fun y ↦ ∏ i ∈ insert a t, (f i y) ^ (w i / ∑ j ∈ insert a t, w j)) =
          fun y ↦ (f a y) ^ (W₁ / W) * (g₂ y) ^ (W₂ / W) := by
        ext y
        rw [Finset.prod_insert ha, hW_eq]
        congr 1
        dsimp only [g₂]
        rw [finset_prod_rpow_of_nonneg t _ fun i hi ↦
          (Real.rpow_pos_of_pos (hf_pos i (Finset.mem_insert_of_mem hi) y) _).le]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [← Real.rpow_mul (hf_pos i (Finset.mem_insert_of_mem hi) y).le]
        congr 1
        have hW₂_ne : W₂ ≠ 0 := hW₂_pos.ne'
        field_simp [hW₂_ne, hW_pos.ne']
      rw [hrew]
      have h2 := holder2_weighted_of_pos μ (div_pos hw_a hW_pos) (div_pos hW₂_pos hW_pos) hθ_sum
        (hf a (Finset.mem_insert_self a t)) hg₂_cont
        (hf_pos a (Finset.mem_insert_self a t)) hg₂_pos
      have hih := ih ht hw_t (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_pos i (Finset.mem_insert_of_mem hi))
      have hpow_le : (∫ y, g₂ y ∂(μ : Measure Y)) ^ (W₂ / W) ≤
          (∏ i ∈ t, (∫ y, f i y ∂(μ : Measure Y)) ^ (w i / W₂)) ^ (W₂ / W) :=
        Real.rpow_le_rpow (integral_nonneg fun y ↦ (hg₂_pos y).le) hih (div_pos hW₂_pos hW_pos).le
      have hprod_rhs : (∏ i ∈ t, (∫ y, f i y ∂(μ : Measure Y)) ^ (w i / W₂)) ^ (W₂ / W) =
          ∏ i ∈ t, (∫ y, f i y ∂(μ : Measure Y)) ^ (w i / W) := by
        rw [finset_prod_rpow_of_nonneg t _ fun i hi ↦ Real.rpow_nonneg
          (integral_nonneg fun y ↦ (hf_pos i (Finset.mem_insert_of_mem hi) y).le) _]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [← Real.rpow_mul
          (integral_nonneg fun y ↦ (hf_pos i (Finset.mem_insert_of_mem hi) y).le)]
        congr 1
        have hW₂_ne : W₂ ≠ 0 := hW₂_pos.ne'
        field_simp [hW₂_ne, hW_pos.ne']
      rw [Finset.prod_insert ha, hW_eq]
      exact h2.trans (mul_le_mul_of_nonneg_left (hpow_le.trans_eq hprod_rhs)
        (Real.rpow_nonneg (integral_nonneg fun y ↦
          (hf_pos a (Finset.mem_insert_self a t) y).le) _))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp [div_self (hw a (Finset.mem_singleton_self a)).ne']

end Helpers

section GaugeInvariance

/-- Additive gauge transformation `φᵢ ↦ φᵢ - aᵢ`, `ψᵢ ↦ ψᵢ + aᵢ` on admissible potentials
(`eq:gauge-transformation`). -/
@[expose] def gaugeTransform {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : Fin p → ℝ}
    (pot : AdmissiblePotentials X Y lam) (a : Fin p → ℝ)
    (ha : ∑ i, lam i * a i = 0) : AdmissiblePotentials X Y lam where
  phi i := pot.phi i - ContinuousMap.const (X i) (a i)
  psi i := pot.psi i + ContinuousMap.const Y (a i)
  sum_mul_psi y := by
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, mul_add,
      Finset.sum_add_distrib, pot.sum_mul_psi, ha, add_zero]

@[simp]
theorem gaugeTransform_phi_apply {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : Fin p → ℝ}
    (pot : AdmissiblePotentials X Y lam) (a : Fin p → ℝ)
    (ha : ∑ i, lam i * a i = 0) (i : Fin p) (x : X i) :
    (gaugeTransform pot a ha).phi i x = pot.phi i x - a i :=
  rfl

@[simp]
theorem gaugeTransform_psi_apply {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] {lam : Fin p → ℝ}
    (pot : AdmissiblePotentials X Y lam) (a : Fin p → ℝ)
    (ha : ∑ i, lam i * a i = 0) (i : Fin p) (y : Y) :
    (gaugeTransform pot a ha).psi i y = pot.psi i y + a i :=
  rfl

/-- Invariance of the dual functional `J_ε` under additive gauge transformations
(`eq:gauge-transformation`). -/
theorem dualFunctional_gaugeTransform {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) (a : Fin p → ℝ) (ha : ∑ i, lam i * a i = 0) :
    dualFunctional c lam ε ν η (gaugeTransform pot a ha) =
      dualFunctional c lam ε ν η pot := by
  rw [dualFunctional_def, dualFunctional_def]
  have hterm : ∀ i,
      lam i *
        ((∫ x, (gaugeTransform pot a ha).phi i x ∂(ν i : Measure (X i))) -
          ε * ∫ z, Real.exp
            (((gaugeTransform pot a ha).phi i z.1 + (gaugeTransform pot a ha).psi i z.2 - c i z) /
              ε) ∂(refProd (ν i) η : Measure (X i × Y))) =
      lam i *
        ((∫ x, pot.phi i x ∂(ν i : Measure (X i))) -
          ε * ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
            ∂(refProd (ν i) η : Measure (X i × Y))) -
        lam i * a i := by
    intro i
    have hprob : IsProbabilityMeasure (ν i : Measure (X i)) := (ν i).2
    have hphi_int : ∫ x, (gaugeTransform pot a ha).phi i x ∂(ν i : Measure (X i)) =
        (∫ x, pot.phi i x ∂(ν i : Measure (X i))) - a i := by
      simp only [gaugeTransform_phi_apply]
      rw [integral_sub (integrable_of_compact (ν i) (pot.phi i).continuous) (integrable_const _),
        integral_const]
      simp [measureReal_def]
    have hexp_eq :
        (fun z : X i × Y ↦ Real.exp
          (((gaugeTransform pot a ha).phi i z.1 + (gaugeTransform pot a ha).psi i z.2 - c i z) /
            ε)) =
        fun z ↦ Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε) := by
      ext z
      simp only [gaugeTransform_phi_apply, gaugeTransform_psi_apply]
      congr 2
      ring
    rw [hphi_int, hexp_eq]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ha, sub_zero]

end GaugeInvariance

section Bounds

/-- Weighted nonnegativity of log-sum-exp target potentials `0 ≤ ∑ i, lam i * σ_ε(ψᵢ)`
for admissible potentials (`thm:dual-attainment`). -/
theorem softMax_weighted_sum_nonneg {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {lam : Fin p → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (η : ProbabilityMeasure Y) (pot : AdmissiblePotentials X Y lam) :
    0 ≤ ∑ i, lam i * softMax ε η (pot.psi i) := by
  have hprob : IsProbabilityMeasure (η : Measure Y) := η.2
  have huniv : (Finset.univ : Finset (Fin p)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hlam_sum
  have hholder := holder_finset_weighted_of_pos η Finset.univ huniv lam
    (fun i _ ↦ hlam_pos i)
    (fun i y ↦ Real.exp (pot.psi i y / ε))
    (fun i _ ↦ ((pot.psi i).continuous.div_const ε).rexp)
    (fun i _ _ ↦ Real.exp_pos _)
  simp only [hlam_sum, div_one] at hholder
  have hlhs : ∫ y, ∏ i, (Real.exp (pot.psi i y / ε)) ^ (lam i) ∂(η : Measure Y) = 1 := by
    have hprod1 : ∀ y : Y, ∏ i, (Real.exp (pot.psi i y / ε)) ^ (lam i) = 1 := by
      intro y
      have hfac : ∀ i ∈ Finset.univ,
          (Real.exp (pot.psi i y / ε)) ^ (lam i) = Real.exp ((lam i * pot.psi i y) / ε) := by
        intro i _
        rw [← Real.exp_mul]
        congr 1
        ring
      rw [Finset.prod_congr rfl hfac, ← Real.exp_sum, ← Finset.sum_div,
        pot.sum_mul_psi y, zero_div, Real.exp_zero]
    simp_rw [hprod1]
    simp [measureReal_def]
  have hrhs :
      ∏ i, (∫ y, Real.exp (pot.psi i y / ε) ∂(η : Measure Y)) ^ (lam i) =
        Real.exp ((∑ i, lam i * softMax ε η (pot.psi i)) / ε) := by
    have hfac : ∀ i ∈ Finset.univ,
        (∫ y, Real.exp (pot.psi i y / ε) ∂(η : Measure Y)) ^ (lam i) =
          Real.exp ((lam i * softMax ε η (pot.psi i)) / ε) := by
      intro i _
      have hpos : 0 < ∫ y, Real.exp (pot.psi i y / ε) ∂(η : Measure Y) :=
        integral_exp_pos η ((pot.psi i).continuous.div_const ε)
      conv_lhs => rw [← Real.exp_log hpos]
      rw [← Real.exp_mul, softMax_def]
      congr 1
      field_simp [hε.ne']
    rw [Finset.prod_congr rfl hfac, ← Real.exp_sum, ← Finset.sum_div]
  rw [hlhs, hrhs] at hholder
  have hlog := Real.log_le_log zero_lt_one hholder
  rw [Real.log_one, Real.log_exp] at hlog
  have hmul := mul_nonneg hε.le hlog
  rwa [mul_div_cancel₀ _ hε.ne'] at hmul

/-- The dual functional `J_ε` is bounded above on `AdmissiblePotentials X Y lam`. -/
theorem dualFunctional_bddAbove {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1) :
    BddAbove (Set.range (dualFunctional c lam ε ν η)) := by
  let γ0 : ∀ i, ProbabilityMeasure (X i × Y) := fun i ↦ refProd (ν i) η
  have hγ0 : IsFeasiblePlan ν γ0 := refProd_isFeasiblePlan ν η
  refine ⟨(∑ i, lam i * ∫ z, c i z ∂(refProd (ν i) η : Measure (X i × Y))) - ε, ?_⟩
  rintro _ ⟨pot, rfl⟩
  have hweak :=
    dualFunctional_add_eps_le_primalObj (c := c) (ν := ν) (η := η) hε hlam_pos hlam_sum hγ0 pot
  have hkl0 : ∀ i, InformationTheory.klDiv (γ0 i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ := fun i ↦ by
    simp [γ0, InformationTheory.klDiv_self]
  rw [primalObj_eq_of_klDiv_ne_top hkl0, EReal.coe_le_coe_iff] at hweak
  have heq : ∑ i, lam i * ((∫ z, c i z ∂(γ0 i : Measure (X i × Y))) +
      ε * (InformationTheory.klDiv (γ0 i : Measure (X i × Y))
        (refProd (ν i) η : Measure (X i × Y))).toReal) =
      ∑ i, lam i * ∫ z, c i z ∂(refProd (ν i) η : Measure (X i × Y)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [γ0, InformationTheory.klDiv_self]
  rw [heq] at hweak
  linarith

/-- Two-sided value bounds `-sMean - M₀ - ε ≤ J_ε(φ, ψ) ≤ -sMean + M₀ - ε` when
`φᵢ = 𝒯ᵢ ψᵢ` (`eq:value-soft-mean-bounds`). -/
theorem dualFunctional_bounds_of_sourceTransform {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i, lam i = 1)
    (pot : AdmissiblePotentials X Y lam)
    (hphi : ∀ i, pot.phi i = sourceTransform (c i) ε η (pot.psi i)) :
    let sMean := ∑ i, lam i * softMax ε η (pot.psi i);
    let M0 := ∑ i, lam i * ‖c i‖;
    -sMean - M0 - ε ≤ dualFunctional c lam ε ν η pot ∧
      dualFunctional c lam ε ν η pot ≤ -sMean + M0 - ε := by
  dsimp only
  have hval : dualFunctional c lam ε ν η pot =
      (∑ i, lam i * ∫ x, pot.phi i x ∂(ν i : Measure (X i))) - ε := by
    rw [dualFunctional_def]
    have hterm : ∀ i,
        lam i *
          ((∫ x, pot.phi i x ∂(ν i : Measure (X i))) -
            ε * ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
              ∂(refProd (ν i) η : Measure (X i × Y))) =
        lam i * (∫ x, pot.phi i x ∂(ν i : Measure (X i))) - lam i * ε := by
      intro i
      have hnorm :
          ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
            ∂(refProd (ν i) η : Measure (X i × Y)) = 1 := by
        rw [hphi i]
        simpa [gibbsDensity_apply] using
          integral_exp_sourceTransform_eq_one (c i) hε.ne' (ν i) η (pot.psi i)
      rw [hnorm]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam_sum, one_mul]
  have hint_bd : ∀ i,
      -softMax ε η (pot.psi i) - ‖c i‖ ≤ ∫ x, pot.phi i x ∂(ν i : Measure (X i)) ∧
        ∫ x, pot.phi i x ∂(ν i : Measure (X i)) ≤ -softMax ε η (pot.psi i) + ‖c i‖ := by
    intro i
    have hprob : IsProbabilityMeasure (ν i : Measure (X i)) := (ν i).2
    have hpt : ∀ x : X i,
        -softMax ε η (pot.psi i) - ‖c i‖ ≤ pot.phi i x ∧
          pot.phi i x ≤ -softMax ε η (pot.psi i) + ‖c i‖ := by
      intro x
      have hnorm := norm_sourceTransform_add_softMax_le (c i) hε η (pot.psi i)
      rw [← hphi i] at hnorm
      have hx := ContinuousMap.norm_coe_le_norm
        (pot.phi i + ContinuousMap.const (X i) (softMax ε η (pot.psi i))) x
      rw [Real.norm_eq_abs, ContinuousMap.add_apply, ContinuousMap.const_apply, abs_le] at hx
      constructor <;> linarith [hx.1, hx.2, hnorm]
    have hint_phi := integrable_of_compact (ν i) (pot.phi i).continuous
    have hc1 : ∫ _ : X i, (-softMax ε η (pot.psi i) - ‖c i‖) ∂(ν i : Measure (X i)) =
        -softMax ε η (pot.psi i) - ‖c i‖ := by simp [measureReal_def]
    have hc2 : ∫ _ : X i, (-softMax ε η (pot.psi i) + ‖c i‖) ∂(ν i : Measure (X i)) =
        -softMax ε η (pot.psi i) + ‖c i‖ := by simp [measureReal_def]
    exact ⟨by linarith [integral_mono (integrable_const _) hint_phi (fun x ↦ (hpt x).1)],
      by linarith [integral_mono hint_phi (integrable_const _) (fun x ↦ (hpt x).2)]⟩
  rw [hval]
  constructor
  · have hsum_low := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hint_bd i).1 (hlam i)
    have hrew : ∑ i, lam i * (-softMax ε η (pot.psi i) - ‖c i‖) =
        -(∑ i, lam i * softMax ε η (pot.psi i)) - ∑ i, lam i * ‖c i‖ := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    linarith
  · have hsum_high := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hint_bd i).2 (hlam i)
    have hrew : ∑ i, lam i * (-softMax ε η (pot.psi i) + ‖c i‖) =
        -(∑ i, lam i * softMax ε η (pot.psi i)) + ∑ i, lam i * ‖c i‖ := by
      simp only [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
    linarith

end Bounds

end Papers.arxiv_2609_20316
