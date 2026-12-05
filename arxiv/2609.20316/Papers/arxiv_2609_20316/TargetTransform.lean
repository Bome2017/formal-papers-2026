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
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Barycentric Target Entropic Transform

Variational maximization, continuity moduli, and uniform sup-norm bounds for `reverseTransform`
and the barycentric target transform `targetTransform`.

## Main declarations

- `sum_mul_targetTransform_eq_zero`, `targetTransformAdmissible`
- `dualFunctional_le_targetTransform`, `dualFunctional_eq_targetTransform_iff`
- `abs_reverseTransform_sub_le`, `abs_targetTransform_sub_le`
- `norm_reverseTransform_le`, `norm_targetTransform_le`

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Section 5 (`lem:target-transform`, `eq:target-modulus`).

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

private theorem continuous_integral_exp_reverse {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : ε ≠ 0) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) :
    Continuous fun y : Y ↦ ∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A) := by
  have hpos : ∀ y : Y, 0 < ∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A) := fun y ↦
    integral_exp_pos ν
      ((φ.continuous.sub (c.continuous.comp (continuous_id.prodMk continuous_const))).div_const ε)
  have heq : (fun y : Y ↦ ∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A)) =
      fun y ↦ Real.exp (-((reverseTransform c ε ν φ y) / ε)) := by
    ext y
    rw [reverseTransform_apply]
    have hd : (-ε * Real.log (∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A))) / ε =
        -Real.log (∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A)) := by
      field_simp [hε]
    rw [hd, neg_neg, Real.exp_log (hpos y)]
  rw [heq]
  exact ((reverseTransform c ε ν φ).continuous.div_const ε).neg.rexp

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

section TargetTransform

/-- Weighted zero-sum condition `∑ i, lam i * targetTransform c lam ε ν φ i y = 0`. -/
theorem sum_mul_targetTransform_eq_zero {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ))
    (hsum : ∑ i, lam i = 1) (y : Y) :
    ∑ i, lam i * targetTransform c lam ε ν φ i y = 0 := by
  simp only [targetTransform_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
    one_mul, sub_self]

/-- Replace all target potentials `pot.psi` by `targetTransform c lam ε ν pot.phi`. -/
@[expose] noncomputable def targetTransformAdmissible {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (pot : AdmissiblePotentials X Y lam)
    (hsum : ∑ i, lam i = 1) : AdmissiblePotentials X Y lam where
  phi := pot.phi
  psi := targetTransform c lam ε ν pot.phi
  sum_mul_psi := sum_mul_targetTransform_eq_zero c lam ε ν pot.phi hsum

@[simp]
theorem targetTransformAdmissible_phi {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (pot : AdmissiblePotentials X Y lam)
    (hsum : ∑ i, lam i = 1) :
    (targetTransformAdmissible c lam ε ν pot hsum).phi = pot.phi :=
  rfl

@[simp]
theorem targetTransformAdmissible_psi {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (pot : AdmissiblePotentials X Y lam)
    (hsum : ∑ i, lam i = 1) :
    (targetTransformAdmissible c lam ε ν pot hsum).psi = targetTransform c lam ε ν pot.phi :=
  rfl

private theorem target_dual_diff {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) (hsum : ∑ i, lam i = 1) :
    dualFunctional c lam ε ν η (targetTransformAdmissible c lam ε ν pot hsum) -
      dualFunctional c lam ε ν η pot =
      ε * ∫ y, (∑ i, lam i *
        ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
          Real.exp (pot.psi i y / ε)) -
        ∏ j, (∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))) ^ (lam j))
        ∂(η : Measure Y) := by
  let pot' := targetTransformAdmissible c lam ε ν pot hsum
  have hprod_y (i : Fin p) (ψi : C(Y, ℝ)) :
      ∫ z, Real.exp ((pot.phi i z.1 + ψi z.2 - c i z) / ε)
        ∂(refProd (ν i) η : Measure (X i × Y)) =
      ∫ y, (∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
        Real.exp (ψi y / ε) ∂(η : Measure Y) := by
    have hcont : Continuous fun z : X i × Y ↦ Real.exp ((pot.phi i z.1 + ψi z.2 - c i z) / ε) :=
      ((((pot.phi i).continuous.comp continuous_fst).add
        (ψi.continuous.comp continuous_snd)).sub (c i).continuous).div_const ε |>.rexp
    rw [coe_refProd,
      MeasureTheory.integral_prod_symm _ (integrable_prod_of_compact (ν i) η hcont)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hrew : (fun x ↦ Real.exp ((pot.phi i x + ψi y - c i (x, y)) / ε)) =
        fun x ↦ Real.exp ((pot.phi i x - c i (x, y)) / ε) * Real.exp (ψi y / ε) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrew, integral_mul_const]
  have htarget_prod (y : Y) :
      ∑ i, lam i *
        ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
          Real.exp (pot'.psi i y / ε)) =
      ∏ j, (∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))) ^ (lam j) := by
    have hterm (i : Fin p) :
        (∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
          Real.exp (pot'.psi i y / ε) =
        ∏ j, (∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))) ^ (lam j) := by
      let A_val := fun j ↦ ∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))
      have hA_pos : ∀ j, 0 < A_val j := fun j ↦ integral_exp_pos (ν j)
        (((pot.phi j).continuous.sub
          ((c j).continuous.comp (continuous_id.prodMk continuous_const))).div_const ε)
      have hdiv : pot'.psi i y / ε =
          -Real.log (A_val i) + ∑ j, lam j * Real.log (A_val j) := by
        simp only [pot', targetTransformAdmissible, targetTransform_apply, reverseTransform_apply]
        rw [sub_div, Finset.sum_div]
        have h2 : (-ε * Real.log (A_val i)) / ε = -Real.log (A_val i) := by field_simp [hε.ne']
        have h3 : ∀ j ∈ Finset.univ,
            (lam j * (-ε * Real.log (A_val j))) / ε = -(lam j * Real.log (A_val j)) := by
          intro j _
          field_simp [hε.ne']
        rw [h2, Finset.sum_congr rfl h3, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [hdiv, Real.exp_add, Real.exp_neg, Real.exp_log (hA_pos i), ← mul_assoc,
        mul_inv_cancel₀ (hA_pos i).ne', one_mul, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_comm, Real.exp_mul, Real.exp_log (hA_pos j)]
    simp only [hterm, ← Finset.sum_mul, hsum, one_mul]
  rw [dualFunctional_def, dualFunctional_def, ← Finset.sum_sub_distrib]
  have hsum_eq :
      ∑ i, (lam i * ((∫ x, pot'.phi i x ∂(ν i : Measure (X i))) -
          ε * ∫ z, Real.exp ((pot'.phi i z.1 + pot'.psi i z.2 - c i z) / ε)
            ∂(refProd (ν i) η : Measure (X i × Y))) -
        lam i * ((∫ x, pot.phi i x ∂(ν i : Measure (X i))) -
          ε * ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
            ∂(refProd (ν i) η : Measure (X i × Y)))) =
      ε * ∑ i, (lam i * ∫ y, (∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε)
          ∂(ν i : Measure (X i))) * Real.exp (pot.psi i y / ε) ∂(η : Measure Y) -
        lam i * ∫ y, (∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε)
          ∂(ν i : Measure (X i))) * Real.exp (pot'.psi i y / ε) ∂(η : Measure Y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hphi : pot'.phi i = pot.phi i := rfl
    rw [hphi, hprod_y i (pot'.psi i), hprod_y i (pot.psi i)]
    ring
  rw [hsum_eq]
  congr 1
  have hint_fn (ψ : (i : Fin p) → C(Y, ℝ)) (i : Fin p) :
      Integrable (fun y ↦ lam i * ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε)
        ∂(ν i : Measure (X i))) * Real.exp (ψ i y / ε))) (η : Measure Y) :=
    integrable_of_compact η (continuous_const.mul
      ((continuous_integral_exp_reverse (c i) hε.ne' (ν i) (pot.phi i)).mul
        ((ψ i).continuous.div_const ε).rexp))
  have hsum_int (ψ : (i : Fin p) → C(Y, ℝ)) :
      Integrable (fun y ↦ ∑ i, lam i *
        ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
          Real.exp (ψ i y / ε))) (η : Measure Y) ∧
      ∑ i, ∫ y, lam i * ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε)
        ∂(ν i : Measure (X i))) * Real.exp (ψ i y / ε)) ∂(η : Measure Y) =
      ∫ y, ∑ i, lam i * ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε)
        ∂(ν i : Measure (X i))) * Real.exp (ψ i y / ε)) ∂(η : Measure Y) := by
    refine Finset.induction_on Finset.univ ?_ ?_
    · simp
    · intro a s ha ⟨hint_s, hsum_s⟩
      simp only [Finset.sum_insert ha]
      exact ⟨(hint_fn ψ a).add hint_s, by rw [hsum_s, integral_add (hint_fn ψ a) hint_s]⟩
  obtain ⟨hint_sum1, hsum_eq1⟩ := hsum_int pot.psi
  obtain ⟨hint_sum2, hsum_eq2⟩ := hsum_int pot'.psi
  simp only [← integral_const_mul]
  rw [Finset.sum_sub_distrib, hsum_eq1, hsum_eq2, ← integral_sub hint_sum1 hint_sum2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [htarget_prod y]

private theorem target_pointwise_nonneg {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i))
    (pot : AdmissiblePotentials X Y lam) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) (y : Y) :
    0 ≤ ∑ i, lam i *
      ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
        Real.exp (pot.psi i y / ε)) -
      ∏ j, (∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))) ^ (lam j) := by
  let A_val := fun i ↦ ∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))
  have hA_pos : ∀ i, 0 < A_val i := fun i ↦ integral_exp_pos (ν i)
    (((pot.phi i).continuous.sub
      ((c i).continuous.comp (continuous_id.prodMk continuous_const))).div_const ε)
  let z := fun i ↦ A_val i * Real.exp (pot.psi i y / ε)
  have hz_pos : ∀ i, 0 < z i := fun i ↦ mul_pos (hA_pos i) (Real.exp_pos _)
  have hgeom : ∏ i, (z i) ^ (lam i) = ∏ j, (A_val j) ^ (lam j) := by
    have hfac : ∀ i ∈ Finset.univ,
        (z i) ^ (lam i) = (A_val i) ^ (lam i) * Real.exp (lam i * pot.psi i y / ε) := by
      intro i _
      dsimp only [z]
      rw [Real.mul_rpow (hA_pos i).le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Real.exp_sum]
    have hexp_zero : ∑ i, lam i * pot.psi i y / ε = 0 := by
      rw [← Finset.sum_div, pot.sum_mul_psi y, zero_div]
    rw [hexp_zero, Real.exp_zero, mul_one]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ lam z
    (fun i _ ↦ hlam i) hsum (fun i _ ↦ (hz_pos i).le)
  linarith [hgeom]

/-- Replacing `pot.psi` by `targetTransform c lam ε ν pot.phi` does not decrease
`dualFunctional` (`lem:target-transform`). -/
theorem dualFunctional_le_targetTransform {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    dualFunctional c lam ε ν η pot ≤
      dualFunctional c lam ε ν η (targetTransformAdmissible c lam ε ν pot hsum) := by
  rw [← sub_nonneg, target_dual_diff c lam hε ν η pot hsum]
  refine mul_nonneg hε.le (integral_nonneg fun y ↦ ?_)
  exact target_pointwise_nonneg c lam ε ν pot hlam hsum y

/-- Under full support on `η`, replacing `pot.psi` by `targetTransform` preserves
`dualFunctional` if and only if `pot.psi = targetTransform c lam ε ν pot.phi`
(`lem:target-transform`). -/
theorem dualFunctional_eq_targetTransform_iff {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) (hlam : ∀ i, 0 < lam i) (hsum : ∑ i, lam i = 1)
    (hsupp : isFullSupport η) :
    dualFunctional c lam ε ν η pot =
      dualFunctional c lam ε ν η (targetTransformAdmissible c lam ε ν pot hsum) ↔
      pot.psi = targetTransform c lam ε ν pot.phi := by
  constructor
  · intro heq
    have hdiff0 : dualFunctional c lam ε ν η (targetTransformAdmissible c lam ε ν pot hsum) -
        dualFunctional c lam ε ν η pot = 0 := sub_eq_zero.mpr heq.symm
    rw [target_dual_diff c lam hε ν η pot hsum, mul_eq_zero, or_iff_right hε.ne'] at hdiff0
    let g : Y → ℝ := fun y ↦ ∑ i, lam i *
      ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
        Real.exp (pot.psi i y / ε)) -
      ∏ j, (∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))) ^ (lam j)
    have hg_nonneg : 0 ≤ g := fun y ↦
      target_pointwise_nonneg c lam ε ν pot (fun i ↦ (hlam i).le) hsum y
    have hsum_cont : Continuous fun y : Y ↦ ∑ i, lam i *
        ((∫ x, Real.exp ((pot.phi i x - c i (x, y)) / ε) ∂(ν i : Measure (X i))) *
          Real.exp (pot.psi i y / ε)) := by
      refine Finset.induction_on Finset.univ (by simpa using continuous_const) ?_
      intro a s ha hs
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul
        ((continuous_integral_exp_reverse (c a) hε.ne' (ν a) (pot.phi a)).mul
          ((pot.psi a).continuous.div_const ε).rexp)).add hs
    have hprod_cont : Continuous fun y : Y ↦
        ∏ j, (∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))) ^ (lam j) := by
      refine Finset.induction_on Finset.univ (by simpa using continuous_const) ?_
      intro a s ha hs
      simp only [Finset.prod_insert ha]
      exact ((continuous_integral_exp_reverse (c a) hε.ne' (ν a) (pot.phi a)).rpow_const
        fun _ ↦ Or.inr (hlam a).le).mul hs
    have hg_cont : Continuous g := hsum_cont.sub hprod_cont
    have hg_int : Integrable g (η : Measure Y) := integrable_of_compact η hg_cont
    have hopen : (η : Measure Y).IsOpenPosMeasure := isOpenPosMeasure_of_isFullSupport hsupp
    rw [integral_eq_zero_iff_of_nonneg hg_nonneg hg_int] at hdiff0
    change g =ᵐ[(η : Measure Y)] (fun _ ↦ (0 : ℝ)) at hdiff0
    rw [hg_cont.ae_eq_iff_eq (μ := (η : Measure Y)) continuous_const] at hdiff0
    funext i
    ext y
    have hy : g y = 0 := congrFun hdiff0 y
    let A_val := fun j ↦ ∫ x, Real.exp ((pot.phi j x - c j (x, y)) / ε) ∂(ν j : Measure (X j))
    have hA_pos : ∀ j, 0 < A_val j := fun j ↦ integral_exp_pos (ν j)
      (((pot.phi j).continuous.sub
        ((c j).continuous.comp (continuous_id.prodMk continuous_const))).div_const ε)
    let z := fun j ↦ A_val j * Real.exp (pot.psi j y / ε)
    have hz_pos : ∀ j, 0 < z j := fun j ↦ mul_pos (hA_pos j) (Real.exp_pos _)
    have hgeom : ∏ j, (z j) ^ (lam j) = ∏ j, (A_val j) ^ (lam j) := by
      have hfac : ∀ j ∈ Finset.univ,
          (z j) ^ (lam j) = (A_val j) ^ (lam j) * Real.exp (lam j * pot.psi j y / ε) := by
        intro j _
        dsimp only [z]
        rw [Real.mul_rpow (hA_pos j).le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Real.exp_sum]
      have hexp_zero : ∑ j, lam j * pot.psi j y / ε = 0 := by
        rw [← Finset.sum_div, pot.sum_mul_psi y, zero_div]
      rw [hexp_zero, Real.exp_zero, mul_one]
    have hamgm_eq : ∏ j, (z j) ^ (lam j) = ∑ j, lam j * z j := by
      rw [hgeom]
      exact (sub_eq_zero.mp hy).symm
    have hall_eq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ lam z
      (fun j _ ↦ hlam j) hsum (fun j _ ↦ (hz_pos j).le)).mp hamgm_eq
    have hlog_eq : ∀ j, Real.log (A_val i) + pot.psi i y / ε =
        Real.log (A_val j) + pot.psi j y / ε := by
      intro j
      have hzj := hall_eq i (Finset.mem_univ i) j (Finset.mem_univ j)
      have hlog := congrArg Real.log hzj
      rwa [Real.log_mul (hA_pos i).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (hA_pos j).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hsum_log : Real.log (A_val i) + pot.psi i y / ε = ∑ j, lam j * Real.log (A_val j) := by
      calc
        Real.log (A_val i) + pot.psi i y / ε
          = (∑ j, lam j) * (Real.log (A_val i) + pot.psi i y / ε) := by rw [hsum, one_mul]
        _ = ∑ j, lam j * (Real.log (A_val j) + pot.psi j y / ε) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hlog_eq j]
        _ = (∑ j, lam j * Real.log (A_val j)) + (∑ j, lam j * pot.psi j y) / ε := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]
        _ = ∑ j, lam j * Real.log (A_val j) := by rw [pot.sum_mul_psi y, zero_div, add_zero]
    simp only [targetTransform_apply, reverseTransform_apply]
    have hmul := congrArg (fun t ↦ ε * t) hsum_log
    rw [mul_add, mul_div_cancel₀ _ hε.ne', Finset.mul_sum] at hmul
    have hsum_neg : ∑ j, ε * (lam j * Real.log (A_val j)) =
        -∑ j, lam j * (-ε * Real.log (A_val j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_neg] at hmul
    linarith
  · intro hpsi
    have hpot : pot = targetTransformAdmissible c lam ε ν pot hsum :=
      AdmissiblePotentials.ext rfl hpsi
    conv_lhs => rw [hpot]

/-- Modulus of continuity of `reverseTransform`:
`|𝒮ᵢ φᵢ(y) - 𝒮ᵢ φᵢ(y')| ≤ ωᵢ^Y(y, y')` (`lem:target-transform`). -/
theorem abs_reverseTransform_sub_le {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y y' : Y) :
    |reverseTransform c ε ν φ y - reverseTransform c ε ν φ y'| ≤ omegaY c y y' := by
  simp only [reverseTransform_apply]
  exact abs_neg_mul_log_integral_sub_le ν hε φ.continuous
    (c.continuous.comp (continuous_id.prodMk continuous_const))
    (c.continuous.comp (continuous_id.prodMk continuous_const))
    (abs_sub_le_omegaY c y y')

/-- Modulus of continuity of the barycentric target transform (`eq:target-modulus`). -/
theorem abs_targetTransform_sub_le {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ))
    (hlam : ∀ j, 0 ≤ lam j) (i : Fin p) (y y' : Y) :
    |targetTransform c lam ε ν φ i y - targetTransform c lam ε ν φ i y'| ≤
      omegaY (c i) y y' + ∑ j, lam j * omegaY (c j) y y' := by
  simp only [targetTransform_apply]
  have hrew : (reverseTransform (c i) ε (ν i) (φ i) y -
      ∑ j, lam j * reverseTransform (c j) ε (ν j) (φ j) y) -
      (reverseTransform (c i) ε (ν i) (φ i) y' -
        ∑ j, lam j * reverseTransform (c j) ε (ν j) (φ j) y') =
      (reverseTransform (c i) ε (ν i) (φ i) y - reverseTransform (c i) ε (ν i) (φ i) y') -
      ∑ j, lam j *
        (reverseTransform (c j) ε (ν j) (φ j) y - reverseTransform (c j) ε (ν j) (φ j) y') := by
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [hrew]
  calc
    |(reverseTransform (c i) ε (ν i) (φ i) y - reverseTransform (c i) ε (ν i) (φ i) y') -
      ∑ j, lam j *
        (reverseTransform (c j) ε (ν j) (φ j) y - reverseTransform (c j) ε (ν j) (φ j) y')|
      ≤ |reverseTransform (c i) ε (ν i) (φ i) y - reverseTransform (c i) ε (ν i) (φ i) y'| +
        |∑ j, lam j *
          (reverseTransform (c j) ε (ν j) (φ j) y - reverseTransform (c j) ε (ν j) (φ j) y')| :=
      abs_sub _ _
    _ ≤ omegaY (c i) y y' + ∑ j, |lam j *
          (reverseTransform (c j) ε (ν j) (φ j) y - reverseTransform (c j) ε (ν j) (φ j) y')| :=
      add_le_add (abs_reverseTransform_sub_le (c i) hε (ν i) (φ i) y y')
        (Finset.abs_sum_le_sum_abs _ _)
    _ = omegaY (c i) y y' + ∑ j, lam j *
          |reverseTransform (c j) ε (ν j) (φ j) y - reverseTransform (c j) ε (ν j) (φ j) y'| := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hlam j)]
    _ ≤ omegaY (c i) y y' + ∑ j, lam j * omegaY (c j) y y' := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left
        (abs_reverseTransform_sub_le (c j) hε (ν j) (φ j) y y') (hlam j)

/-- Uniform bound `‖𝒮ᵢ φᵢ‖_∞ ≤ ‖φᵢ‖_∞ + ‖cᵢ‖_∞` (`lem:target-transform`). -/
theorem norm_reverseTransform_le {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y] [CompactSpace Y]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε) (ν : ProbabilityMeasure A) (φ : C(A, ℝ))
    {C : ℝ} (hφ : ‖φ‖ ≤ C) :
    ‖reverseTransform c ε ν φ‖ ≤ C + ‖c‖ := by
  have hC : 0 ≤ C := (norm_nonneg φ).trans hφ
  have hB : 0 ≤ C + ‖c‖ := add_nonneg hC (norm_nonneg c)
  rw [ContinuousMap.norm_le _ hB]
  intro y
  rw [Real.norm_eq_abs]
  simp only [reverseTransform_apply]
  have heq : -ε * Real.log (∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A)) =
      -ε * Real.log (∫ x, Real.exp ((0 - (c (x, y) - φ x)) / ε) ∂(ν : Measure A)) -
      (-ε * Real.log (∫ _ : A, Real.exp ((0 - 0) / ε) ∂(ν : Measure A))) := by
    simp [zero_sub, neg_sub]
  rw [heq]
  refine abs_neg_mul_log_integral_sub_le ν hε continuous_const
    ((c.continuous.comp (continuous_id.prodMk continuous_const)).sub φ.continuous)
    continuous_const fun x ↦ ?_
  rw [sub_zero]
  calc
    |c (x, y) - φ x| ≤ |c (x, y)| + |φ x| := abs_sub _ _
    _ ≤ ‖c‖ + C := add_le_add
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm c (x, y))
        ((by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ x : |φ x| ≤ ‖φ‖).trans
          hφ)
    _ = C + ‖c‖ := add_comm _ _

/-- Uniform bound on `targetTransform` when `∀ j, ‖φ j‖ ≤ C` (`lem:target-transform`). -/
theorem norm_targetTransform_le {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) {ε : ℝ} (hε : 0 < ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ))
    (hlam : ∀ j, 0 ≤ lam j) {C : ℝ} (hφ : ∀ j, ‖φ j‖ ≤ C) (i : Fin p) :
    ‖targetTransform c lam ε ν φ i‖ ≤ (C + ‖c i‖) + ∑ j, lam j * (C + ‖c j‖) := by
  have hdef : targetTransform c lam ε ν φ i =
      reverseTransform (c i) ε (ν i) (φ i) - ∑ j, lam j • reverseTransform (c j) ε (ν j) (φ j) := by
    ext y
    simp
  rw [hdef]
  calc
    ‖reverseTransform (c i) ε (ν i) (φ i) - ∑ j, lam j • reverseTransform (c j) ε (ν j) (φ j)‖
      ≤ ‖reverseTransform (c i) ε (ν i) (φ i)‖ +
        ‖∑ j, lam j • reverseTransform (c j) ε (ν j) (φ j)‖ := norm_sub_le _ _
    _ ≤ (C + ‖c i‖) + ∑ j, ‖lam j • reverseTransform (c j) ε (ν j) (φ j)‖ :=
      add_le_add (norm_reverseTransform_le (c i) hε (ν i) (φ i) (hφ i)) (norm_sum_le _ _)
    _ = (C + ‖c i‖) + ∑ j, lam j * ‖reverseTransform (c j) ε (ν j) (φ j)‖ := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam j)]
    _ ≤ (C + ‖c i‖) + ∑ j, lam j * (C + ‖c j‖) := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left
        (norm_reverseTransform_le (c j) hε (ν j) (φ j) (hφ j)) (hlam j)

end TargetTransform

end Papers.arxiv_2609_20316
