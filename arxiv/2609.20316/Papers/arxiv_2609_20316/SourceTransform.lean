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

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2609_20316.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Source Entropic Transform

Variational maximization properties, translation invariance, uniform sup-norm bounds, continuity
moduli, and Gibbs normalization for the source entropic transform `sourceTransform` and `softMax`.

## Main declarations

- `sourceTransformUpdate`, `sourceTransformAdmissible`
- `dualFunctional_le_sourceTransformUpdate`, `dualFunctional_eq_sourceTransformUpdate_iff`
- `dualFunctional_le_sourceTransform`, `dualFunctional_eq_sourceTransform_iff`
- `softMax_add_const`, `sourceTransform_add_const`
- `norm_sourceTransform_add_softMax_le`, `abs_sourceTransform_sub_le`
- `integral_exp_sourceTransform_fiber_eq_one`, `integral_exp_sourceTransform_eq_one`

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Section 5 (`lem:source-transform`, `eq:source-bound`, `eq:source-modulus`,
  `eq:source-normalization`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set
open scoped BoundedContinuousFunction

section Helpers

private theorem integrable_of_compact {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure Z) :=
  (ContinuousMap.equivBoundedOfCompact Z ℝ ⟨f, hf⟩).integrable (μ := (μ : Measure Z))

private theorem integral_exp_pos {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {f : Z → ℝ} (hf : Continuous f) :
    0 < ∫ z : Z, Real.exp (f z) ∂(μ : Measure Z) := by
  have hprob : IsProbabilityMeasure (μ : Measure Z) := μ.2
  have hg : Integrable (fun z ↦ Real.exp (f z)) (μ : Measure Z) :=
    integrable_of_compact μ hf.rexp
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le) hg]
  have hsupp : Function.support (fun z ↦ Real.exp (f z)) = univ :=
    eq_univ_of_forall fun z ↦ (Real.exp_pos _).ne'
  rw [hsupp, measure_univ (μ := (μ : Measure Z))]
  exact zero_lt_one

private theorem integrable_prod_of_compact {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B]
    (μ : ProbabilityMeasure A) (η : ProbabilityMeasure B) {f : A × B → ℝ} (hf : Continuous f) :
    Integrable f (refProd μ η : Measure (A × B)) :=
  integrable_of_compact (refProd μ η) hf

private theorem continuous_integral_exp_source {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : ε ≠ 0) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) :
    Continuous fun x : A ↦ ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) := by
  have hpos : ∀ x : A, 0 < ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) := fun x ↦
    integral_exp_pos η
      ((ψ.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id))).div_const ε)
  have heq : (fun x : A ↦ ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)) =
      fun x ↦ Real.exp (-((sourceTransform c ε η ψ x) / ε)) := by
    ext x
    rw [sourceTransform_apply]
    have hd : (-ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y))) / ε =
        -Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)) := by
      field_simp [hε]
    rw [hd, neg_neg, Real.exp_log (hpos x)]
  rw [heq]
  exact ((sourceTransform c ε η ψ).continuous.div_const ε).neg.rexp

private theorem abs_neg_mul_log_integral_sub_le {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure Z) {ε δ : ℝ} (hε : 0 < ε) {f g₁ g₂ : Z → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hdiff : ∀ z, |g₁ z - g₂ z| ≤ δ) :
    |-ε * Real.log (∫ z, Real.exp ((f z - g₁ z) / ε) ∂(μ : Measure Z)) -
      (-ε * Real.log (∫ z, Real.exp ((f z - g₂ z) / ε) ∂(μ : Measure Z)))| ≤ δ := by
  let I₁ := ∫ z, Real.exp ((f z - g₁ z) / ε) ∂(μ : Measure Z)
  let I₂ := ∫ z, Real.exp ((f z - g₂ z) / ε) ∂(μ : Measure Z)
  have hI₁_pos : 0 < I₁ := integral_exp_pos μ ((hf.sub hg₁).div_const ε)
  have hI₂_pos : 0 < I₂ := integral_exp_pos μ ((hf.sub hg₂).div_const ε)
  have hint₁ : Integrable (fun z ↦ Real.exp ((f z - g₁ z) / ε)) (μ : Measure Z) :=
    integrable_of_compact μ ((hf.sub hg₁).div_const ε).rexp
  have hint₂ : Integrable (fun z ↦ Real.exp ((f z - g₂ z) / ε)) (μ : Measure Z) :=
    integrable_of_compact μ ((hf.sub hg₂).div_const ε).rexp
  have hlow_int : Real.exp (-δ / ε) * I₂ ≤ I₁ := by
    rw [← integral_const_mul]
    refine integral_mono (hint₂.const_mul _) hint₁ fun z ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc : g₁ z - g₂ z ≤ δ := (le_abs_self _).trans (hdiff z)
    have hnum : -δ + (f z - g₂ z) ≤ f z - g₁ z := by linarith
    calc
      -δ / ε + (f z - g₂ z) / ε = (-δ + (f z - g₂ z)) / ε := by ring
      _ ≤ (f z - g₁ z) / ε := div_le_div_of_nonneg_right hnum hε.le
  have hhigh_int : I₁ ≤ Real.exp (δ / ε) * I₂ := by
    rw [← integral_const_mul]
    refine integral_mono hint₁ (hint₂.const_mul _) fun z ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc : -δ ≤ g₁ z - g₂ z := (abs_le.mp (hdiff z)).1
    have hnum : f z - g₁ z ≤ δ + (f z - g₂ z) := by linarith
    calc
      (f z - g₁ z) / ε ≤ (δ + (f z - g₂ z)) / ε := div_le_div_of_nonneg_right hnum hε.le
      _ = δ / ε + (f z - g₂ z) / ε := by ring
  have hlog_low : -δ / ε + Real.log I₂ ≤ Real.log I₁ := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hI₂_pos) hlow_int
    rwa [Real.log_mul (Real.exp_pos _).ne' hI₂_pos.ne', Real.log_exp] at h
  have hlog_high : Real.log I₁ ≤ δ / ε + Real.log I₂ := by
    have h := Real.log_le_log hI₁_pos hhigh_int
    rwa [Real.log_mul (Real.exp_pos _).ne' hI₂_pos.ne', Real.log_exp] at h
  rw [abs_le]
  constructor
  · nlinarith [mul_div_cancel₀ δ hε.ne']
  · nlinarith [mul_div_cancel₀ (-δ) hε.ne']

end Helpers

section SourceTransform

/-- Replace the `i`-th source potential `pot.phi i` by `sourceTransform (c i) ε η (pot.psi i)`. -/
@[expose] noncomputable def sourceTransformUpdate {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (η : ProbabilityMeasure Y) (pot : AdmissiblePotentials X Y lam) (i : Fin p) :
    AdmissiblePotentials X Y lam where
  phi := Function.update pot.phi i (sourceTransform (c i) ε η (pot.psi i))
  psi := pot.psi
  sum_mul_psi := pot.sum_mul_psi

/-- Replace all source potentials `pot.phi i` by `sourceTransform (c i) ε η (pot.psi i)`. -/
@[expose] noncomputable def sourceTransformAdmissible {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (η : ProbabilityMeasure Y) (pot : AdmissiblePotentials X Y lam) :
    AdmissiblePotentials X Y lam where
  phi i := sourceTransform (c i) ε η (pot.psi i)
  psi := pot.psi
  sum_mul_psi := pot.sum_mul_psi

@[simp]
theorem sourceTransformAdmissible_phi {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (η : ProbabilityMeasure Y) (pot : AdmissiblePotentials X Y lam) (i : Fin p) :
    (sourceTransformAdmissible c lam ε η pot).phi i = sourceTransform (c i) ε η (pot.psi i) :=
  rfl

@[simp]
theorem sourceTransformAdmissible_psi {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (η : ProbabilityMeasure Y) (pot : AdmissiblePotentials X Y lam) :
    (sourceTransformAdmissible c lam ε η pot).psi = pot.psi :=
  rfl

private theorem source_term_diff {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (ν : ProbabilityMeasure A) (η : ProbabilityMeasure Y) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) :
    ((∫ x, sourceTransform c ε η ψ x ∂(ν : Measure A)) -
      ε * ∫ z, Real.exp ((sourceTransform c ε η ψ z.1 + ψ z.2 - c z) / ε)
        ∂(refProd ν η : Measure (A × Y))) -
    ((∫ x, φ x ∂(ν : Measure A)) -
      ε * ∫ z, Real.exp ((φ z.1 + ψ z.2 - c z) / ε)
        ∂(refProd ν η : Measure (A × Y))) =
    ∫ x, (sourceTransform c ε η ψ x - φ x +
      ε * (Real.exp (φ x / ε) * ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) - 1))
      ∂(ν : Measure A) := by
  let φ' := sourceTransform c ε η ψ
  have hprod (u : C(A, ℝ)) :
      ∫ z, Real.exp ((u z.1 + ψ z.2 - c z) / ε) ∂(refProd ν η : Measure (A × Y)) =
        ∫ x, Real.exp (u x / ε) * ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)
          ∂(ν : Measure A) := by
    have hcont : Continuous fun z : A × Y ↦ Real.exp ((u z.1 + ψ z.2 - c z) / ε) :=
      ((((u.continuous.comp continuous_fst).add
        (ψ.continuous.comp continuous_snd)).sub c.continuous).div_const ε).rexp
    rw [coe_refProd, MeasureTheory.integral_prod _ (integrable_prod_of_compact ν η hcont)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hrew : (fun y ↦ Real.exp ((u x + ψ y - c (x, y)) / ε)) =
        fun y ↦ Real.exp (u x / ε) * Real.exp ((ψ y - c (x, y)) / ε) := by
      ext y
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrew, integral_const_mul]
  have hprod_φ' :
      ∫ z, Real.exp ((φ' z.1 + ψ z.2 - c z) / ε) ∂(refProd ν η : Measure (A × Y)) =
        ∫ _ : A, (1 : ℝ) ∂(ν : Measure A) := by
    rw [hprod φ']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hA_pos : 0 < ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) :=
      integral_exp_pos η
        ((ψ.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id))).div_const ε)
    simp only [φ', sourceTransform_apply]
    have hdiv : (-ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y))) / ε =
        -Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)) := by
      field_simp [hε.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log hA_pos, inv_mul_cancel₀ hA_pos.ne']
  rw [hprod_φ', hprod φ]
  have hint1 : Integrable (fun x ↦ sourceTransform c ε η ψ x) (ν : Measure A) :=
    integrable_of_compact ν (sourceTransform c ε η ψ).continuous
  have hint2 : Integrable (fun _ : A ↦ ε * (1 : ℝ)) (ν : Measure A) :=
    integrable_of_compact ν continuous_const
  have hint3 : Integrable (fun x ↦ φ x) (ν : Measure A) :=
    integrable_of_compact ν φ.continuous
  have hint4 : Integrable
      (fun x ↦ ε * (Real.exp (φ x / ε) *
        ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)))
      (ν : Measure A) :=
    integrable_of_compact ν (continuous_const.mul
      (((φ.continuous.div_const ε).rexp).mul (continuous_integral_exp_source c hε.ne' η ψ)))
  have h1 : (∫ x, sourceTransform c ε η ψ x ∂(ν : Measure A)) -
      ε * ∫ _ : A, (1 : ℝ) ∂(ν : Measure A) =
      ∫ x, (sourceTransform c ε η ψ x - ε * 1) ∂(ν : Measure A) := by
    rw [← integral_const_mul, ← integral_sub hint1 hint2]
  have h2 : (∫ x, φ x ∂(ν : Measure A)) -
      ε * ∫ x, Real.exp (φ x / ε) * ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)
        ∂(ν : Measure A) =
      ∫ x, (φ x - ε * (Real.exp (φ x / ε) *
        ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y))) ∂(ν : Measure A) := by
    rw [← integral_const_mul, ← integral_sub hint3 hint4]
  have h3 : (∫ x, (sourceTransform c ε η ψ x - ε * 1) ∂(ν : Measure A)) -
      (∫ x, (φ x - ε * (Real.exp (φ x / ε) *
        ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y))) ∂(ν : Measure A)) =
      ∫ x, ((sourceTransform c ε η ψ x - ε * 1) - (φ x - ε * (Real.exp (φ x / ε) *
        ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)))) ∂(ν : Measure A) :=
    (integral_sub (hint1.sub hint2) (hint3.sub hint4)).symm
  change ((∫ x, sourceTransform c ε η ψ x ∂(ν : Measure A)) -
      ε * ∫ _ : A, (1 : ℝ) ∂(ν : Measure A)) -
    ((∫ x, φ x ∂(ν : Measure A)) -
      ε * ∫ x, Real.exp (φ x / ε) * ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)
        ∂(ν : Measure A)) = _
  rw [h1, h2, h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  ring

private theorem source_pointwise_nonneg {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (η : ProbabilityMeasure Y) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (x : A) :
    0 ≤ sourceTransform c ε η ψ x - φ x +
      ε * (Real.exp (φ x / ε) * ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) - 1) := by
  let A_val := ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)
  have hA_pos : 0 < A_val := integral_exp_pos η
    ((ψ.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id))).div_const ε)
  let u := Real.exp (φ x / ε) * A_val
  have hu_pos : 0 < u := mul_pos (Real.exp_pos _) hA_pos
  have hlog_u : Real.log u = (φ x - sourceTransform c ε η ψ x) / ε := by
    rw [Real.log_mul (Real.exp_pos _).ne' hA_pos.ne', Real.log_exp, sourceTransform_apply]
    field_simp [hε.ne']
    ring
  have hdiff : sourceTransform c ε η ψ x - φ x + ε * (u - 1) = ε * (u - 1 - Real.log u) := by
    rw [hlog_u]
    field_simp [hε.ne']
    ring
  rw [hdiff]
  exact mul_nonneg hε.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hu_pos))

private theorem source_pointwise_eq_zero_iff {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (η : ProbabilityMeasure Y) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (x : A) :
    sourceTransform c ε η ψ x - φ x +
      ε * (Real.exp (φ x / ε) * ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) - 1) = 0 ↔
      φ x = sourceTransform c ε η ψ x := by
  let A_val := ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)
  have hA_pos : 0 < A_val := integral_exp_pos η
    ((ψ.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id))).div_const ε)
  let u := Real.exp (φ x / ε) * A_val
  have hu_pos : 0 < u := mul_pos (Real.exp_pos _) hA_pos
  have hlog_u : Real.log u = (φ x - sourceTransform c ε η ψ x) / ε := by
    rw [Real.log_mul (Real.exp_pos _).ne' hA_pos.ne', Real.log_exp, sourceTransform_apply]
    field_simp [hε.ne']
    ring
  have hdiff : sourceTransform c ε η ψ x - φ x + ε * (u - 1) = ε * (u - 1 - Real.log u) := by
    rw [hlog_u]
    field_simp [hε.ne']
    ring
  rw [hdiff, mul_eq_zero, or_iff_right hε.ne', sub_eq_zero]
  constructor
  · intro h
    have hu1 : u = 1 := by
      by_contra hne
      have hne' : Real.log u ≠ 0 := by
        intro h0
        exact hne (((Real.log_eq_zero.mp h0).resolve_left hu_pos.ne').resolve_right (by linarith))
      have hexp := Real.add_one_lt_exp hne'
      rw [Real.exp_log hu_pos] at hexp
      linarith
    have hlog0 : Real.log u = 0 := by rw [hu1, Real.log_one]
    rw [hlog_u, div_eq_zero_iff] at hlog0
    exact sub_eq_zero.mp (hlog0.resolve_right hε.ne')
  · intro hφ
    have hlog0 : Real.log u = 0 := by rw [hlog_u, hφ, sub_self, zero_div]
    have hu1 : u = 1 :=
      ((Real.log_eq_zero.mp hlog0).resolve_left hu_pos.ne').resolve_right (by linarith)
    rw [hu1, Real.log_one, sub_self]

/-- Single-coordinate monotonicity of `dualFunctional` under `sourceTransform`
(`lem:source-transform`). -/
theorem dualFunctional_le_sourceTransformUpdate {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) {i : Fin p} (hlam : 0 ≤ lam i) :
    dualFunctional c lam ε ν η pot ≤
      dualFunctional c lam ε ν η (sourceTransformUpdate c lam ε η pot i) := by
  rw [← sub_nonneg, dualFunctional_def, dualFunctional_def, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [sourceTransformUpdate, Function.update_self, ← mul_sub]
    refine mul_nonneg hlam ?_
    rw [source_term_diff (c i) hε (ν i) η (pot.phi i) (pot.psi i)]
    exact integral_nonneg fun x ↦ source_pointwise_nonneg (c i) hε η (pot.phi i) (pot.psi i) x
  · intro j _ hji
    simp only [sourceTransformUpdate, Function.update_of_ne hji, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Single-coordinate strict equality characterization for `sourceTransform` under full support
(`lem:source-transform`). -/
theorem dualFunctional_eq_sourceTransformUpdate_iff {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) {i : Fin p} (hlam : 0 < lam i)
    (hsupp : isFullSupport (ν i)) :
    dualFunctional c lam ε ν η pot =
      dualFunctional c lam ε ν η (sourceTransformUpdate c lam ε η pot i) ↔
      pot.phi i = sourceTransform (c i) ε η (pot.psi i) := by
  rw [eq_comm, ← sub_eq_zero, dualFunctional_def, dualFunctional_def, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [sourceTransformUpdate, Function.update_self, ← mul_sub, mul_eq_zero,
      or_iff_right hlam.ne']
    rw [source_term_diff (c i) hε (ν i) η (pot.phi i) (pot.psi i)]
    let g : X i → ℝ := fun x ↦ sourceTransform (c i) ε η (pot.psi i) x - pot.phi i x +
      ε * (Real.exp (pot.phi i x / ε) *
        ∫ y, Real.exp ((pot.psi i y - c i (x, y)) / ε) ∂(η : Measure Y) - 1)
    have hg_nonneg : 0 ≤ g := fun x ↦
      source_pointwise_nonneg (c i) hε η (pot.phi i) (pot.psi i) x
    have hg_cont : Continuous g :=
      ((sourceTransform (c i) ε η (pot.psi i)).continuous.sub (pot.phi i).continuous).add
        (continuous_const.mul ((((pot.phi i).continuous.div_const ε).rexp.mul
          (continuous_integral_exp_source (c i) hε.ne' η (pot.psi i))).sub continuous_const))
    have hg_int : Integrable g (ν i : Measure (X i)) :=
      integrable_of_compact (ν i) hg_cont
    have hopen : (ν i : Measure (X i)).IsOpenPosMeasure := isOpenPosMeasure_of_isFullSupport hsupp
    rw [integral_eq_zero_iff_of_nonneg hg_nonneg hg_int]
    change g =ᵐ[(ν i : Measure (X i))] (fun _ ↦ (0 : ℝ)) ↔ _
    rw [hg_cont.ae_eq_iff_eq (μ := (ν i : Measure (X i))) continuous_const]
    constructor
    · intro h
      ext x
      exact (source_pointwise_eq_zero_iff (c i) hε η (pot.phi i) (pot.psi i) x).mp (congrFun h x)
    · intro h
      ext x
      exact (source_pointwise_eq_zero_iff (c i) hε η (pot.phi i) (pot.psi i) x).mpr
        (DFunLike.congr_fun h x)
  · intro j _ hji
    simp only [sourceTransformUpdate, Function.update_of_ne hji, sub_self]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Replacing all source potentials by `sourceTransform` does not decrease `dualFunctional`
(`lem:source-transform`). -/
theorem dualFunctional_le_sourceTransform {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) (hlam : ∀ i, 0 ≤ lam i) :
    dualFunctional c lam ε ν η pot ≤
      dualFunctional c lam ε ν η (sourceTransformAdmissible c lam ε η pot) := by
  rw [← sub_nonneg, dualFunctional_def, dualFunctional_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [sourceTransformAdmissible, ← mul_sub]
  refine mul_nonneg (hlam i) ?_
  rw [source_term_diff (c i) hε (ν i) η (pot.phi i) (pot.psi i)]
  exact integral_nonneg fun x ↦ source_pointwise_nonneg (c i) hε η (pot.phi i) (pot.psi i) x

/-- Under full support on all source measures, replacing `pot.phi` by `sourceTransform` preserves
`dualFunctional` if and only if `pot.phi` already equals `sourceTransform`
(`lem:source-transform`). -/
theorem dualFunctional_eq_sourceTransform_iff {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) (hlam : ∀ i, 0 < lam i)
    (hsupp : ∀ i, isFullSupport (ν i)) :
    dualFunctional c lam ε ν η pot =
      dualFunctional c lam ε ν η (sourceTransformAdmissible c lam ε η pot) ↔
      pot.phi = fun i ↦ sourceTransform (c i) ε η (pot.psi i) := by
  constructor
  · intro heq
    funext i
    have hle_i : dualFunctional c lam ε ν η pot ≤
        dualFunctional c lam ε ν η (sourceTransformUpdate c lam ε η pot i) :=
      dualFunctional_le_sourceTransformUpdate c lam hε ν η pot (hlam i).le
    have hle_all : dualFunctional c lam ε ν η (sourceTransformUpdate c lam ε η pot i) ≤
        dualFunctional c lam ε ν η (sourceTransformAdmissible c lam ε η pot) := by
      rw [← sub_nonneg, dualFunctional_def, dualFunctional_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        simp only [sourceTransformUpdate, sourceTransformAdmissible, Function.update_self, sub_self,
          le_refl]
      · simp only [sourceTransformUpdate, sourceTransformAdmissible,
          Function.update_of_ne hji, ← mul_sub]
        refine mul_nonneg (hlam j).le ?_
        rw [source_term_diff (c j) hε (ν j) η (pot.phi j) (pot.psi j)]
        exact integral_nonneg fun x ↦
          source_pointwise_nonneg (c j) hε η (pot.phi j) (pot.psi j) x
    have heq_i : dualFunctional c lam ε ν η pot =
        dualFunctional c lam ε ν η (sourceTransformUpdate c lam ε η pot i) :=
      le_antisymm hle_i (heq ▸ hle_all)
    exact (dualFunctional_eq_sourceTransformUpdate_iff
      c lam hε ν η pot (hlam i) (hsupp i)).mp heq_i
  · intro hphi
    have hpot : pot = sourceTransformAdmissible c lam ε η pot :=
      AdmissiblePotentials.ext hphi rfl
    conv_lhs => rw [hpot]

/-- Translation of `softMax` by an additive constant: `σ_ε(ψ + a) = σ_ε(ψ) + a`. -/
theorem softMax_add_const {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ε : ℝ} (hε : ε ≠ 0) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) (a : ℝ) :
    softMax ε η (ψ + ContinuousMap.const Y a) = softMax ε η ψ + a := by
  rw [softMax_def, softMax_def]
  have hrew : (fun y : Y ↦ Real.exp (((ψ + ContinuousMap.const Y a) y) / ε)) =
      fun y ↦ Real.exp (ψ y / ε) * Real.exp (a / ε) := by
    ext y
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_mul_const]
  have hpos : 0 < ∫ y, Real.exp (ψ y / ε) ∂(η : Measure Y) :=
    integral_exp_pos η (ψ.continuous.div_const ε)
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hε]

/-- Translation equivariance of `sourceTransform`: `𝒯(ψ + a) = 𝒯(ψ) - a`
(`lem:source-transform`). -/
theorem sourceTransform_add_const {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : ε ≠ 0) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) (a : ℝ) :
    sourceTransform c ε η (ψ + ContinuousMap.const Y a) =
      sourceTransform c ε η ψ - ContinuousMap.const A a := by
  ext x
  simp only [sourceTransform_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  have hrew : (fun y : Y ↦ Real.exp (((ψ + ContinuousMap.const Y a) y - c (x, y)) / ε)) =
      fun y ↦ Real.exp ((ψ y - c (x, y)) / ε) * Real.exp (a / ε) := by
    ext y
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_mul_const]
  have hpos : 0 < ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y) :=
    integral_exp_pos η
      ((ψ.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id))).div_const ε)
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hε]
  ring

/-- Uniform sup-norm bound `‖𝒯ᵢ ψ + σ_ε(ψ)‖_∞ ≤ ‖cᵢ‖_∞` (`eq:source-bound`). -/
theorem norm_sourceTransform_add_softMax_le {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) :
    ‖sourceTransform c ε η ψ + ContinuousMap.const A (softMax ε η ψ)‖ ≤ ‖c‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg c)]
  intro x
  rw [Real.norm_eq_abs]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, sourceTransform_apply, softMax_def]
  have heq : -ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)) +
      ε * Real.log (∫ y, Real.exp (ψ y / ε) ∂(η : Measure Y)) =
      -ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)) -
      (-ε * Real.log (∫ y, Real.exp ((ψ y - 0) / ε) ∂(η : Measure Y))) := by
    simp only [sub_zero]
    ring
  rw [heq]
  exact abs_neg_mul_log_integral_sub_le η hε ψ.continuous
    (c.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
    fun y ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm c (x, y)

/-- Modulus of continuity estimate `|𝒯ᵢ ψ(x) - 𝒯ᵢ ψ(x')| ≤ ωᵢ^X(x, x')` (`eq:source-modulus`). -/
theorem abs_sourceTransform_sub_le {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) (x x' : A) :
    |sourceTransform c ε η ψ x - sourceTransform c ε η ψ x'| ≤ omegaX c x x' := by
  simp only [sourceTransform_apply]
  exact abs_neg_mul_log_integral_sub_le η hε ψ.continuous
    (c.continuous.comp (continuous_const.prodMk continuous_id))
    (c.continuous.comp (continuous_const.prodMk continuous_id))
    (abs_sub_le_omegaX c x x')

/-- Fiberwise Gibbs normalization for `sourceTransform` (`eq:source-normalization`). -/
theorem integral_exp_sourceTransform_fiber_eq_one {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : ε ≠ 0) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) (x : A) :
    ∫ y, Real.exp ((sourceTransform c ε η ψ x + ψ y - c (x, y)) / ε) ∂(η : Measure Y) = 1 := by
  let A_val := ∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)
  have hA_pos : 0 < A_val := integral_exp_pos η
    ((ψ.continuous.sub (c.continuous.comp (continuous_const.prodMk continuous_id))).div_const ε)
  have hrew : (fun y ↦ Real.exp ((sourceTransform c ε η ψ x + ψ y - c (x, y)) / ε)) =
      fun y ↦ A_val⁻¹ * Real.exp ((ψ y - c (x, y)) / ε) := by
    ext y
    rw [sourceTransform_apply]
    have hdiv : (-ε * Real.log A_val + ψ y - c (x, y)) / ε =
        -Real.log A_val + (ψ y - c (x, y)) / ε := by
      field_simp [hε]
      ring
    rw [hdiv, Real.exp_add, Real.exp_neg, Real.exp_log hA_pos]
  rw [hrew, integral_const_mul, inv_mul_cancel₀ hA_pos.ne']

/-- Product-measure Gibbs normalization for `sourceTransform` (`eq:source-normalization`). -/
theorem integral_exp_sourceTransform_eq_one {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : ε ≠ 0) (ν : ProbabilityMeasure A)
    (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) :
    ∫ z, gibbsDensity c ε (sourceTransform c ε η ψ) ψ z ∂(refProd ν η : Measure (A × Y)) = 1 := by
  have hcont : Continuous (gibbsDensity c ε (sourceTransform c ε η ψ) ψ) :=
    (((((sourceTransform c ε η ψ).continuous.comp continuous_fst).add
      (ψ.continuous.comp continuous_snd)).sub c.continuous).div_const ε).rexp
  rw [coe_refProd, MeasureTheory.integral_prod _ (integrable_prod_of_compact ν η hcont)]
  simp only [gibbsDensity_apply, integral_exp_sourceTransform_fiber_eq_one c hε η ψ, integral_const]
  simp

end SourceTransform

end Papers.arxiv_2609_20316
