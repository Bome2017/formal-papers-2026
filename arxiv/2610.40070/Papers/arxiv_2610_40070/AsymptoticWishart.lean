module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.Asymptotic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Wishart Asymptotic Covariance Operator and `p d^2` Rate Bounds

This module formalizes the Wishart fourth-moment covariance operator
`\Gamma_i(H) = 2 \Sigma_i^\star H \Sigma_i^\star` (`asympSampleCovOp`), its identification as
the covariance operator of the `\sqrt{n}`-scaled empirical covariance
(`covarianceOperator_scaledSampleCov_eq_asympSampleCovOp`), its exact trace formula and
spectral-band bounds (`trace_asympSampleCovOp`, `trace_asympSampleCovOp_bounds`), and the
`p d^2` asymptotic rate specialization (`graphSolMap_sampleCov_rate`) from Section 4.2 of
*Graphical Modeling from Marginal Information via Optimal Transport* (`arXiv:2610.40070v1`).

## Main declarations

* `asympSampleCovOp`, `wishart_cov_frobInner`,
  `covarianceOperator_scaledSampleCov_eq_asympSampleCovOp`, `trace_asympSampleCovOp`,
  `trace_asympSampleCovOp_bounds`, `graphSolMap_sampleCov_rate`.

## Source correspondence

* Section 4.2 (`multimargins_main.tex:487-497`): Wishart operator
  `\Gamma_i(H) = 2 \Sigma_i^\star H \Sigma_i^\star`, `p d^2` trace bounds, and asymptotic rate.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace MatrixOrder ENNReal NNReal Papers.arxiv_2610_40070

public section

private lemma posSemidef_trace_mul_nonneg_local {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  classical
  have hmul : P * Q = P * (CFC.sqrt Q * (CFC.sqrt Q)ᵀ) := by rw [hQ.sqrt_mul_transpose_sqrt]
  rw [hmul, ← Matrix.mul_assoc, Matrix.trace_mul_comm (P * CFC.sqrt Q) (CFC.sqrt Q)ᵀ,
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hP.conjTranspose_mul_mul_same (CFC.sqrt Q)).trace_nonneg

/-! ### Wishart Asymptotic Covariance Operator (`\Gamma_i(H) = 2 \Sigma_i H \Sigma_i`) -/

/-- Blockwise Wishart asymptotic covariance operator
`\Gamma(\underline{H}) = (2 \Sigma_i H_i \Sigma_i)_{i=1}^p` on `SymTuple p d`
(`multimargins_main.tex:487-494`). -/
private noncomputable def asympSampleCovLinear {p d : ℕ} (S : SymTuple p d) :
    SymTuple p d →ₗ[ℝ] SymTuple p d where
  toFun H := WithLp.toLp 2 fun i : Fin p ↦ (2 : ℝ) • symMatConj (S i) (H i)
  map_add' H₁ H₂ := by
    refine PiLp.ext fun i ↦ Matrix.SymMatrix.ext ?_
    change ((2 : ℝ) • symMatConj (S.ofLp i) ((H₁ + H₂).ofLp i)).val =
      ((2 : ℝ) • symMatConj (S.ofLp i) (H₁.ofLp i) +
        (2 : ℝ) • symMatConj (S.ofLp i) (H₂.ofLp i)).val
    rw [PiLp.add_apply, map_add, smul_add]
  map_smul' c H := by
    refine PiLp.ext fun i ↦ Matrix.SymMatrix.ext ?_
    change ((2 : ℝ) • symMatConj (S.ofLp i) ((c • H).ofLp i)).val =
      (c • ((2 : ℝ) • symMatConj (S.ofLp i) (H.ofLp i))).val
    rw [PiLp.smul_apply, map_smul, smul_comm]

/-- Continuous linear operator version of the asymptotic Gaussian sample-covariance operator
`H ↦ (2 * Σ_i H_i Σ_i)_{i=1}^p` on `SymTuple p d` (`thm:clt`, `appendix.tex:547-575`). -/
noncomputable def asympSampleCovOp {p d : ℕ} (S : SymTuple p d) :
    SymTuple p d →L[ℝ] SymTuple p d :=
  LinearMap.toContinuousLinearMap (asympSampleCovLinear S)

lemma asympSampleCovOp_def {p d : ℕ} (S : SymTuple p d) (H : SymTuple p d) :
    asympSampleCovOp S H = WithLp.toLp 2 fun i : Fin p ↦ (2 : ℝ) • symMatConj (S i) (H i) := by
  rfl

@[simp]
lemma asympSampleCovOp_apply_val {p d : ℕ} (S H : SymTuple p d) (i : Fin p) :
    (asympSampleCovOp S H i).val = (2 : ℝ) • ((S i).val * (H i).val * (S i).val) := by
  change ((2 : ℝ) • symMatConj (S.ofLp i) (H.ofLp i)).val = _
  rw [Matrix.SymMatrix.val_smul, symMatConj_val]

private lemma memLp_finset_sum_fun_local {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using memLp_const (0 : E)
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, MemLp (f i) 2 μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

private lemma memLp_two_mul_coord_pi {d : ℕ} (a b : Fin d) :
    MemLp (fun y : Fin d → ℝ ↦ y a * y b) 2 (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  have hint_pow4 (k : Fin d) : Integrable (fun y : Fin d → ℝ ↦ y k ^ 4) μ₀ := by
    have h4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
      have h := (IsGaussian.memLp_id (gaussianReal 0 1) 4 (by norm_num)).integrable_norm_pow'
      refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [Real.norm_eq_abs, id_eq]
      exact Even.pow_abs (by decide : Even 4) t
    exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k).hasLaw.integrable_comp h4
  refine Integrable.mono' ((hint_pow4 a).add (hint_pow4 b) |>.const_mul (2⁻¹ : ℝ))
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (y a * y b) ^ 2 ≤ 2⁻¹ * (y a ^ 4 + y b ^ 4)
  nlinarith [sq_nonneg (y a ^ 2 - y b ^ 2)]

private lemma integral_coord_sq_pi {d : ℕ} (a : Fin d) :
    ∫ y : Fin d → ℝ, y a ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 1 := by
  have h1 := (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) a).hasLaw.integral_comp
    (f := fun t : ℝ ↦ t ^ 2) (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable
  change ∫ y : Fin d → ℝ, y a ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
    ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 at h1
  rw [h1, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  simp

private lemma integral_coord_pow_four_pi {d : ℕ} (a : Fin d) :
    ∫ y : Fin d → ℝ, y a ^ 4 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 3 := by
  have h1 := (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) a).hasLaw.integral_comp
    (f := fun t : ℝ ↦ t ^ 4) (by fun_prop : Continuous fun t : ℝ ↦ t ^ 4).aestronglyMeasurable
  change ∫ y : Fin d → ℝ, y a ^ 4 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
    ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 at h1
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4
  exact h1.trans h4

private lemma integral_coord_pi {d : ℕ} (a : Fin d) :
    ∫ y : Fin d → ℝ, y a ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 0 := by
  have h1 := (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) a).hasLaw.integral_comp
    (f := id) continuous_id.aestronglyMeasurable
  change ∫ y : Fin d → ℝ, y a ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
    ∫ t : ℝ, t ∂gaussianReal 0 1 at h1
  rw [h1, integral_id_gaussianReal]

private lemma integral_coord_mul_pi {d : ℕ} (a b : Fin d) :
    ∫ y : Fin d → ℝ, y a * y b ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      if a = b then 1 else 0 := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  by_cases hab : a = b
  · subst hab
    simp_rw [← sq]
    simpa only [↓reduceIte] using integral_coord_sq_pi a
  · have hmeas : ∀ (_ : Fin d), AEMeasurable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      fun _ ↦ measurable_id.aemeasurable
    have hind : (fun y : Fin d → ℝ ↦ y a) ⟂ᵢ[μ₀] (fun y : Fin d → ℝ ↦ y b) :=
      (iIndepFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1) hmeas).indepFun hab
    have hm : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ y a) μ₀ :=
      (continuous_apply a).aestronglyMeasurable
    have hm' : AEStronglyMeasurable (fun y : Fin d → ℝ ↦ y b) μ₀ :=
      (continuous_apply b).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm hm']
    change (∫ y : Fin d → ℝ, y a ∂μ₀) * (∫ y : Fin d → ℝ, y b ∂μ₀) = if a = b then 1 else 0
    rw [integral_coord_pi a, integral_coord_pi b, mul_zero, ite_eq_right hab]

private lemma integral_coord_mul_three_of_ne_pi {d : ℕ} {k i₁ i₂ i₃ : Fin d}
    (hk1 : k ≠ i₁) (hk2 : k ≠ i₂) (hk3 : k ≠ i₃) :
    ∫ y : Fin d → ℝ, y k * (y i₁ * y i₂ * y i₃) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      0 := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hind_all : iIndepFun (fun i (y : Fin d → ℝ) ↦ y i) μ₀ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let S : Finset (Fin d) := {k}
  let T : Finset (Fin d) := {i₁, i₂, i₃}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_left]
    simp [T, hk1, hk2, hk3]
  have hindST : IndepFun (fun (a : Fin d → ℝ) (i : ↥S) ↦ a (i : Fin d))
      (fun (a : Fin d → ℝ) (i : ↥T) ↦ a (i : Fin d)) μ₀ :=
    hind_all.indepFun_finset S T hdisj fun i ↦ measurable_pi_apply i
  let f₁ : (↥S → ℝ) → ℝ := fun v ↦ v ⟨k, Finset.mem_singleton_self k⟩
  let f₂ : (↥T → ℝ) → ℝ := fun v ↦
    v ⟨i₁, by simp [T]⟩ * v ⟨i₂, by simp [T]⟩ * v ⟨i₃, by simp [T]⟩
  have hf₁ : Measurable f₁ := measurable_pi_apply _
  have hf₂ : Measurable f₂ :=
    Measurable.mul (Measurable.mul (measurable_pi_apply _) (measurable_pi_apply _))
      (measurable_pi_apply _)
  have hind' := hindST.comp hf₁ hf₂
  have heq1 : (f₁ ∘ fun (y : Fin d → ℝ) (i : ↥S) ↦ y (i : Fin d)) = fun y ↦ y k := rfl
  have heq2 : (f₂ ∘ fun (y : Fin d → ℝ) (i : ↥T) ↦ y (i : Fin d)) =
      fun y ↦ y i₁ * y i₂ * y i₃ := rfl
  rw [heq1, heq2] at hind'
  have hmul : ∫ y : Fin d → ℝ, y k * (y i₁ * y i₂ * y i₃) ∂μ₀ =
      (∫ y : Fin d → ℝ, y k ∂μ₀) * ∫ y : Fin d → ℝ, y i₁ * y i₂ * y i₃ ∂μ₀ :=
    hind'.integral_fun_mul_eq_mul_integral (continuous_apply k).aestronglyMeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))
  rw [hmul, integral_coord_pi k, zero_mul]

private lemma cov_coord_mul_pi {d : ℕ} (a b c e : Fin d) :
    cov[fun y : Fin d → ℝ ↦ y a * y b, fun y : Fin d → ℝ ↦ y c * y e;
        Measure.pi fun _ : Fin d ↦ gaussianReal 0 1] =
      (if a = c ∧ b = e then 1 else 0) + (if a = e ∧ b = c then 1 else 0) := by
  let μ₀ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hind_all : iIndepFun (fun i (y : Fin d → ℝ) ↦ y i) μ₀ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [covariance_eq_sub (memLp_two_mul_coord_pi a b) (memLp_two_mul_coord_pi c e)]
  change (∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀) -
      (∫ y : Fin d → ℝ, y a * y b ∂μ₀) * (∫ y : Fin d → ℝ, y c * y e ∂μ₀) = _
  rw [integral_coord_mul_pi a b, integral_coord_mul_pi c e]
  have hprod_two (u v : Fin d) (huv : u ≠ v) :
      ∫ y : Fin d → ℝ, y u ^ 2 * y v ^ 2 ∂μ₀ = 1 := by
    have hind : (fun y : Fin d → ℝ ↦ y u ^ 2) ⟂ᵢ[μ₀] (fun y : Fin d → ℝ ↦ y v ^ 2) :=
      (hind_all.indepFun huv).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hind.integral_fun_mul_eq_mul_integral (Continuous.aestronglyMeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop)), integral_coord_sq_pi u,
      integral_coord_sq_pi v, mul_one]
  by_cases hab : a = b <;> by_cases hce : c = e
  · subst hab hce
    by_cases hac : a = c
    · subst hac
      have h4 : (∫ y : Fin d → ℝ, (y a * y a) * (y a * y a) ∂μ₀) = 3 := by
        simp_rw [show ∀ y : Fin d → ℝ, (y a * y a) * (y a * y a) = y a ^ 4 from fun y ↦ by ring]
        exact integral_coord_pow_four_pi a
      simp [h4]; norm_num
    · have h22 : (∫ y : Fin d → ℝ, (y a * y a) * (y c * y c) ∂μ₀) = 1 := by
        simp_rw [show ∀ y : Fin d → ℝ, (y a * y a) * (y c * y c) = y a ^ 2 * y c ^ 2 from
          fun y ↦ by ring]
        exact hprod_two a c hac
      simp [h22, hac]
  · subst hab
    by_cases hac : a = c
    · subst hac
      have h0 : ∫ y : Fin d → ℝ, (y a * y a) * (y a * y e) ∂μ₀ = 0 := by
        simp_rw [show ∀ y : Fin d → ℝ, (y a * y a) * (y a * y e) = y e * (y a * y a * y a) from
          fun y ↦ by ring]
        exact integral_coord_mul_three_of_ne_pi (Ne.symm hce) (Ne.symm hce) (Ne.symm hce)
      simp [h0, hce]
    · by_cases hae : a = e
      · subst hae
        have h0 : ∫ y : Fin d → ℝ, (y a * y a) * (y c * y a) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y a) * (y c * y a) = y c * (y a * y a * y a) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi (Ne.symm hac) (Ne.symm hac) (Ne.symm hac)
        simp [h0, hac, Ne.symm hac]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y a) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y a) * (y c * y e) = y c * (y a * y a * y e) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi (Ne.symm hac) (Ne.symm hac) hce
        simp [h0, hac, hae, hce]
  · subst hce
    by_cases hac : a = c
    · subst hac
      have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y a * y a) ∂μ₀ = 0 := by
        simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y a * y a) = y b * (y a * y a * y a) from
          fun y ↦ by ring]
        exact integral_coord_mul_three_of_ne_pi (Ne.symm hab) (Ne.symm hab) (Ne.symm hab)
      simp [h0, hab, Ne.symm hab]
    · by_cases hbc : b = c
      · subst hbc
        have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y b * y b) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y b * y b) = y a * (y b * y b * y b) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi hab hab hab
        simp [h0, hab]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y c) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y c) = y a * (y b * y c * y c) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi hab hac hac
        simp [h0, hac, hbc, hab]
  · by_cases hac : a = c <;> by_cases hbe : b = e
    · subst hac hbe
      have h22 : ∫ y : Fin d → ℝ, (y a * y b) * (y a * y b) ∂μ₀ = 1 := by
        simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y a * y b) = y a ^ 2 * y b ^ 2 from
          fun y ↦ by ring]
        exact hprod_two a b hab
      simp [h22, hab]
    · by_cases hae : a = e
      · subst hae
        have hbc_ne : c ≠ b := fun hcb ↦ hab (hac.trans hcb)
        have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y a) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y a) = y b * (y a * y c * y a) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi (Ne.symm hab) hbc_ne.symm (Ne.symm hab)
        simp [h0, hbe, hbc_ne.symm, hce]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y e) = y e * (y a * y b * y c) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi (Ne.symm hae) (Ne.symm hbe) (Ne.symm hce)
        simp [h0, hbe, hae, hce]
    · by_cases hae : a = e <;> by_cases hbc : b = c
      · subst hae hbc
        have h22 : ∫ y : Fin d → ℝ, (y a * y b) * (y b * y a) ∂μ₀ = 1 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y b * y a) = y a ^ 2 * y b ^ 2 from
            fun y ↦ by ring]
          exact hprod_two a b hab
        simp [h22, hab]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y e) = y c * (y a * y b * y e) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi (Ne.symm hac) (Ne.symm hbc) hce
        simp [h0, hac, hbc, hce]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y e) = y a * (y b * y c * y e) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi hab hac hae
        simp [h0, hac, hae, hce]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y e) = y a * (y b * y c * y e) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi hab hac hae
        simp [h0, hac, hae, hce]
    · by_cases hae : a = e <;> by_cases hbc : b = c
      · subst hae hbc
        have h22 : ∫ y : Fin d → ℝ, (y a * y b) * (y b * y a) ∂μ₀ = 1 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y b * y a) = y a ^ 2 * y b ^ 2 from
            fun y ↦ by ring]
          exact hprod_two a b hab
        simp [h22, hab]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y e) = y c * (y a * y b * y e) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi (Ne.symm hac) (Ne.symm hbc) hce
        simp [h0, hac, hbc, hce]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y e) = y a * (y b * y c * y e) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi hab hac hae
        simp [h0, hac, hae, hce]
      · have h0 : ∫ y : Fin d → ℝ, (y a * y b) * (y c * y e) ∂μ₀ = 0 := by
          simp_rw [show ∀ y : Fin d → ℝ, (y a * y b) * (y c * y e) = y a * (y b * y c * y e) from
            fun y ↦ by ring]
          exact integral_coord_mul_three_of_ne_pi hab hac hae
        simp [h0, hac, hae, hce]

private lemma wishart_cov_frobInner_pi {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) :
    cov[fun y : Fin d → ℝ ↦ ∑ a : Fin d, ∑ b : Fin d, A a b * (y a * y b),
        fun y : Fin d → ℝ ↦ ∑ c : Fin d, ∑ e : Fin d, B c e * (y c * y e);
        Measure.pi fun _ : Fin d ↦ gaussianReal 0 1] =
      2 * frobInner A B := by
  have heqA : (fun y : Fin d → ℝ ↦ ∑ a : Fin d, ∑ b : Fin d, A a b * (y a * y b)) =
      fun y ↦ ∑ q : Fin d × Fin d, A q.1 q.2 * (y q.1 * y q.2) := by
    ext y
    exact (Fintype.sum_prod_type fun q : Fin d × Fin d ↦ A q.1 q.2 * (y q.1 * y q.2)).symm
  have heqB : (fun y : Fin d → ℝ ↦ ∑ c : Fin d, ∑ e : Fin d, B c e * (y c * y e)) =
      fun y ↦ ∑ r : Fin d × Fin d, B r.1 r.2 * (y r.1 * y r.2) := by
    ext y
    exact (Fintype.sum_prod_type fun r : Fin d × Fin d ↦ B r.1 r.2 * (y r.1 * y r.2)).symm
  rw [heqA, heqB]
  have hcov_sum := covariance_fun_sum_fun_sum
    (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
    (fun q : Fin d × Fin d ↦ (memLp_two_mul_coord_pi q.1 q.2).const_mul (A q.1 q.2))
    (fun r : Fin d × Fin d ↦ (memLp_two_mul_coord_pi r.1 r.2).const_mul (B r.1 r.2))
  simp_rw [fun y : Fin d → ℝ ↦ show (∑ q : Fin d × Fin d, A q.1 q.2 * (y q.1 * y q.2)) =
      ∑ q : Fin d × Fin d, (fun z : Fin d → ℝ ↦ A q.1 q.2 * (z q.1 * z q.2)) y from rfl,
    fun y : Fin d → ℝ ↦ show (∑ r : Fin d × Fin d, B r.1 r.2 * (y r.1 * y r.2)) =
      ∑ r : Fin d × Fin d, (fun z : Fin d → ℝ ↦ B r.1 r.2 * (z r.1 * z r.2)) y from rfl]
  rw [hcov_sum]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, cov_coord_mul_pi]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  have h1 : (∑ q : Fin d × Fin d, ∑ r : Fin d × Fin d,
      if q.1 = r.1 ∧ q.2 = r.2 then A q.1 q.2 * B r.1 r.2 else 0) = frobInner A B := by
    rw [frobInner_apply]
    have hprod : (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) =
        ∑ q : Fin d × Fin d, A q.1 q.2 * B q.1 q.2 :=
      (Fintype.sum_prod_type fun q : Fin d × Fin d ↦ A q.1 q.2 * B q.1 q.2).symm
    rw [hprod]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      have hne : ¬ (q.1 = r.1 ∧ q.2 = r.2) := fun ⟨h1, h2⟩ ↦ hr (Prod.ext h1.symm h2.symm)
      simp [hne]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have h2 : (∑ q : Fin d × Fin d, ∑ r : Fin d × Fin d,
      if q.1 = r.2 ∧ q.2 = r.1 then A q.1 q.2 * B r.1 r.2 else 0) = frobInner A B := by
    rw [frobInner_apply]
    have hprod : (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) =
        ∑ q : Fin d × Fin d, A q.1 q.2 * B q.1 q.2 :=
      (Fintype.sum_prod_type fun q : Fin d × Fin d ↦ A q.1 q.2 * B q.1 q.2).symm
    rw [hprod]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single (q.2, q.1)]
    · simp [hB.apply q.2 q.1]
    · intro r _ hr
      have hne : ¬ (q.1 = r.2 ∧ q.2 = r.1) := fun ⟨h1, h2⟩ ↦ hr (Prod.ext h2.symm h1.symm)
      simp [hne]
    · intro hq; exact absurd (Finset.mem_univ (q.2, q.1)) hq
  rw [h1, h2, two_mul]

/-- **Wishart fourth-moment covariance identity** (`multimargins_main.tex:487`): for
`X ~ N(0, \Sigma)` on `\mathbb{R}^d` (`\Sigma \succeq 0`) and symmetric matrices
`A, B \in S_d(\mathbb{R})`,
`\mathrm{Cov}(\langle X X^\top, A \rangle_{\mathrm{F}}, \langle X X^\top, B \rangle_{\mathrm{F}}) =
2 \langle \Sigma A \Sigma, B \rangle_{\mathrm{F}}`. -/
private lemma continuous_frobInner_vecMulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      frobInner (Matrix.vecMulVec x.ofLp x.ofLp) M := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      frobInner (Matrix.vecMulVec x.ofLp x.ofLp) M) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (x i * x j) * M i j := by
    ext x
    rw [frobInner_apply]
    rfl
  rw [heq]
  fun_prop

private lemma frobInner_vecMulVec_toEuclideanLin {d : ℕ}
    (S M : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
    frobInner (Matrix.vecMulVec (S.toEuclideanLin (WithLp.toLp 2 y)).ofLp
        (S.toEuclideanLin (WithLp.toLp 2 y)).ofLp) M =
      ∑ a : Fin d, ∑ b : Fin d, (Sᵀ * M * S) a b * (y a * y b) := by
  have hφy : (S.toEuclideanLin (WithLp.toLp 2 y)).ofLp = S *ᵥ y := by
    ext a; simp [Matrix.toLin'_apply]
  rw [frobInner_apply, hφy]
  simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
  let e : (Fin d × Fin d × Fin d × Fin d) ≃ (Fin d × Fin d × Fin d × Fin d) :=
    { toFun := fun x ↦ (x.2.2.2, x.2.2.1, x.2.1, x.1)
      invFun := fun r ↦ (r.2.2.2, r.2.2.1, r.2.1, r.1)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (Equiv.sum_comp e fun r : Fin d × Fin d × Fin d × Fin d ↦
      S r.2.2.2 r.1 * M r.2.2.2 r.2.2.1 * S r.2.2.1 r.2.1 * (y r.1 * y r.2.1))
  dsimp [e]; ring

theorem wishart_cov_frobInner {d : ℕ} {Smat : Matrix (Fin d) (Fin d) ℝ}
    (hSmat : Smat.PosSemidef) (A B : SymMat (Fin d)) :
    cov[fun x : EuclideanSpace ℝ (Fin d) ↦ frobInner (Matrix.vecMulVec x.ofLp x.ofLp) A.val,
        fun x : EuclideanSpace ℝ (Fin d) ↦ frobInner (Matrix.vecMulVec x.ofLp x.ofLp) B.val;
        multivariateGaussian 0 Smat] =
      2 * frobInner (Smat * A.val * Smat) B.val := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Smat
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Smat)).isHermitian.isSymm
  have hSS : S * Sᵀ = Smat := hSmat.sqrt_mul_transpose_sqrt
  have hmap : multivariateGaussian 0 Smat =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
        (fun y : Fin d → ℝ ↦ S.toEuclideanLin (WithLp.toLp 2 y)) := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one S 0
    simp only [map_zero, add_zero, Matrix.mul_one, hSS] at haff
    rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi, Measure.map_map]
    · rfl
    · exact S.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun y ↦ S.toEuclideanLin (WithLp.toLp 2 y)
  have hφ_meas : Measurable φ :=
    (S.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).measurable
  have hquad (M : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
      frobInner (Matrix.vecMulVec (φ y).ofLp (φ y).ofLp) M =
        ∑ a : Fin d, ∑ b : Fin d, (Sᵀ * M * S) a b * (y a * y b) :=
    frobInner_vecMulVec_toEuclideanLin S M y
  have hBt : (Sᵀ * B.val * S).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      B.isSymm.eq, Matrix.mul_assoc]
  rw [hmap, covariance_map_fun
    (continuous_frobInner_vecMulVec A.val).aestronglyMeasurable
    (continuous_frobInner_vecMulVec B.val).aestronglyMeasurable hφ_meas.aemeasurable]
  simp_rw [hquad A.val, hquad B.val]
  rw [wishart_cov_frobInner_pi hBt]
  congr 1
  rw [frobInner_eq_trace_mul_of_isSymm B.isSymm, frobInner_eq_trace_mul_of_isSymm hBt, ← hSS,
    hS_symm.eq]
  rw [show S * A.val * S * (S * B.val * S) = (S * A.val * S * (S * B.val)) * S by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma memLp_frobInner_vecMulVec_multivariateGaussian {d : ℕ}
    {Smat : Matrix (Fin d) (Fin d) ℝ} (hSmat : Smat.PosSemidef) (A : SymMat (Fin d)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ frobInner (Matrix.vecMulVec x.ofLp x.ofLp) A.val)
      2 (multivariateGaussian 0 Smat) := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Smat
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Smat)).isHermitian.isSymm
  have hSS : S * Sᵀ = Smat := hSmat.sqrt_mul_transpose_sqrt
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun y ↦ S.toEuclideanLin (WithLp.toLp 2 y)
  have hφ_meas : Measurable φ :=
    (S.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).measurable
  have hmap : multivariateGaussian 0 Smat =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map φ := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one S 0
    simp only [map_zero, add_zero, Matrix.mul_one, hSS] at haff
    rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi, Measure.map_map]
    · rfl
    · exact S.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  rw [hmap, memLp_map_measure_iff
    (continuous_frobInner_vecMulVec A.val).aestronglyMeasurable hφ_meas.aemeasurable]
  have hquad (y : Fin d → ℝ) :
      frobInner (Matrix.vecMulVec (φ y).ofLp (φ y).ofLp) A.val =
        ∑ q : Fin d × Fin d, (Sᵀ * A.val * S) q.1 q.2 * (y q.1 * y q.2) := by
    rw [Fintype.sum_prod_type]
    exact frobInner_vecMulVec_toEuclideanLin S A.val y
  simp_rw [Function.comp_def, hquad]
  exact memLp_finset_sum_fun_local Finset.univ fun q _ ↦
    (memLp_two_mul_coord_pi q.1 q.2).const_mul ((Sᵀ * A.val * S) q.1 q.2)

private lemma integral_frobInner_vecMulVec_multivariateGaussian {d : ℕ}
    {Smat : Matrix (Fin d) (Fin d) ℝ} (hSmat : Smat.PosSemidef) (A : SymMat (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), frobInner (Matrix.vecMulVec x.ofLp x.ofLp) A.val
      ∂(multivariateGaussian 0 Smat) = frobInner Smat A.val := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Smat
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Smat)).isHermitian.isSymm
  have hSS : S * Sᵀ = Smat := hSmat.sqrt_mul_transpose_sqrt
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun y ↦ S.toEuclideanLin (WithLp.toLp 2 y)
  have hφ_meas : Measurable φ :=
    (S.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).measurable
  have hmap : multivariateGaussian 0 Smat =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map φ := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one S 0
    simp only [map_zero, add_zero, Matrix.mul_one, hSS] at haff
    rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi, Measure.map_map]
    · rfl
    · exact S.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hquad (y : Fin d → ℝ) :
      frobInner (Matrix.vecMulVec (φ y).ofLp (φ y).ofLp) A.val =
        ∑ a : Fin d, ∑ b : Fin d, (Sᵀ * A.val * S) a b * (y a * y b) :=
    frobInner_vecMulVec_toEuclideanLin S A.val y
  rw [hmap, integral_map hφ_meas.aemeasurable
    (continuous_frobInner_vecMulVec A.val).aestronglyMeasurable]
  simp_rw [hquad]
  have hint (a b : Fin d) : Integrable (fun y : Fin d → ℝ ↦ (Sᵀ * A.val * S) a b * (y a * y b))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    ((memLp_two_mul_coord_pi a b).integrable (by norm_num)).const_mul _
  rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
  calc ∑ a : Fin d, ∫ y : Fin d → ℝ, ∑ b : Fin d, (Sᵀ * A.val * S) a b * (y a * y b)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      = ∑ a : Fin d, ∑ b : Fin d,
          ∫ y : Fin d → ℝ, (Sᵀ * A.val * S) a b * (y a * y b)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
        Finset.sum_congr rfl fun a _ ↦
          integral_finsetSum Finset.univ fun b _ ↦ hint a b
    _ = ∑ a : Fin d, ∑ b : Fin d, (Sᵀ * A.val * S) a b * (if a = b then 1 else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_const_mul, integral_coord_mul_pi]
    _ = (Sᵀ * A.val * S).trace := by
        simp [Matrix.trace, Matrix.diag_apply]
    _ = frobInner Smat A.val := by
        rw [frobInner_eq_trace_mul_of_isSymm A.isSymm, ← hSS, hS_symm.eq,
          Matrix.trace_mul_comm (S * A.val) S, ← Matrix.mul_assoc]

/-- **Blockwise covariance operator of the `\sqrt{n}`-scaled empirical covariance**: for independent
i.i.d. centered Gaussian samples `X_{i,k} ~ N(0, \Sigma_i^\star)` (`k < n`, `n \ge 1`), the
`\sqrt{n}`-scaled empirical covariance perturbation has exact covariance operator
`asympSampleCovOp Sstar` (`multimargins_main.tex:487`). -/
theorem covarianceOperator_scaledSampleCov_eq_asympSampleCovOp
    {p d n : ℕ} (hn : 0 < n) (Sstar : SymTuple p d)
    (hSstar : ∀ i : Fin p, (Sstar i).val.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin p → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun (fun ik : Fin p × Fin n ↦ X ik.1 ik.2) P)
    (hX : ∀ i k, HasLaw (X i k) (multivariateGaussian 0 (Sstar i).val) P) :
    let W : Ω → SymTuple p d := fun ω ↦
      Real.sqrt (n : ℝ) • WithLp.toLp 2 fun i : Fin p ↦
        ⟨(1 / (n : ℝ)) • (∑ k : Fin n, Matrix.vecMulVec (X i k ω).ofLp (X i k ω).ofLp) -
            (Sstar i).val, by
          rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, (Sstar i).isSymm.eq]
          congr 2; ext a b
          simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]⟩
    covarianceOperator (P.map W) = asympSampleCovOp Sstar := by
  intro W
  let symPart : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] SymMat (Fin d) :=
    { toFun M := ⟨(2⁻¹ : ℝ) • (M + Mᵀ), by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring⟩
      map_add' M₁ M₂ := by
        refine Matrix.SymMatrix.ext ?_
        ext a b
        change (2⁻¹ : ℝ) * ((M₁ a b + M₂ a b) + (M₁ b a + M₂ b a)) =
          (2⁻¹ : ℝ) * (M₁ a b + M₁ b a) + (2⁻¹ : ℝ) * (M₂ a b + M₂ b a)
        ring
      map_smul' c M := by
        refine Matrix.SymMatrix.ext ?_
        ext a b
        change (2⁻¹ : ℝ) * (c * M a b + c * M b a) = c * ((2⁻¹ : ℝ) * (M a b + M b a))
        ring }
  let symUnit (a b : Fin d) : SymMat (Fin d) :=
    symPart (Matrix.of fun u v ↦ if u = a ∧ v = b then (1 : ℝ) else 0)
  have hsymUnit_frob (a b : Fin d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
      frobInner M (symUnit a b).val = M a b := by
    rw [frobInner_apply]
    have hval (u v : Fin d) : (symUnit a b).val u v =
        2⁻¹ * ((if u = a ∧ v = b then (1 : ℝ) else 0) +
          (if v = a ∧ u = b then (1 : ℝ) else 0)) := rfl
    simp_rw [hval, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ u : Fin d, ∑ v : Fin d,
        M u v * (2⁻¹ * if u = a ∧ v = b then (1 : ℝ) else 0)) = 2⁻¹ * M a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp; ring
        · intro v _ hv; simp [hv]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [hu]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hs2 : (∑ u : Fin d, ∑ v : Fin d,
        M u v * (2⁻¹ * if v = a ∧ u = b then (1 : ℝ) else 0)) = 2⁻¹ * M a b := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [hM.apply b a]; ring
        · intro v _ hv; simp [hv]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [hu]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hs1, hs2]; ring
  let eBasis (i : Fin p) (a b : Fin d) : SymTuple p d :=
    WithLp.toLp 2 fun j : Fin p ↦ if j = i then symUnit a b else 0
  have hW_expand (ω : Ω) :
      W ω = ∑ i : Fin p, ∑ a : Fin d, ∑ b : Fin d, ((W ω i).val a b) • eBasis i a b := by
    refine ext_inner_right ℝ fun V ↦ ?_
    simp only [sum_inner]
    have heBasis_inner (i : Fin p) (a b : Fin d) :
        ⟪V, ((W ω).ofLp i).val a b • eBasis i a b⟫ =
          ((W ω).ofLp i).val a b * (V.ofLp i).val a b := by
      rw [inner_smul_right, SymTuple.inner_eq_tupleFrobInner, tupleFrobInner_def]
      rw [Finset.sum_eq_single i]
      · simp only [eBasis, ↓reduceIte]
        rw [hsymUnit_frob a b (V.ofLp i).isSymm]
      · intro j _ hji
        simp [eBasis, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [SymTuple.inner_eq_tupleFrobInner, tupleFrobInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobInner_comm, frobInner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm, real_inner_comm]
    exact (heBasis_inner i a b).symm
  have hW_aemeas : AEMeasurable W P := by
    have hentry_meas (i : Fin p) (a b : Fin d) :
        AEMeasurable (fun ω ↦ (W ω i).val a b) P := by
      have hX_entry (k : Fin n) (c : Fin d) :
          AEMeasurable (fun ω ↦ (X i k ω).ofLp c) P :=
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp_aemeasurable
          (hX i k).aemeasurable
      have hsum_meas : AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) *
          ((1 / (n : ℝ)) * (∑ k : Fin n, (X i k ω).ofLp a * (X i k ω).ofLp b) -
            (Sstar i).val a b)) P :=
        (((Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
          (hX_entry k a).mul (hX_entry k b)).const_mul (1 / (n : ℝ))).sub_const
            ((Sstar i).val a b)).const_mul (Real.sqrt (n : ℝ))
      refine hsum_meas.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [W, PiLp.smul_apply, Matrix.SymMatrix.val_smul, smul_eq_mul,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    have hsum_aemeas : AEMeasurable (fun ω ↦ ∑ i : Fin p, ∑ a : Fin d, ∑ b : Fin d,
        ((W ω i).val a b) • eBasis i a b) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦
          Finset.aemeasurable_fun_sum Finset.univ fun b _ ↦
            (hentry_meas i a b).smul_const (eBasis i a b)
    exact hsum_aemeas.congr (Filter.Eventually.of_forall fun ω ↦ (hW_expand ω).symm)
  have hmemLp_entry (i : Fin p) (a b : Fin d) : MemLp (fun ω ↦ (W ω i).val a b) 2 P := by
    have hZ_mem (k : Fin n) : MemLp (fun ω ↦ frobInner
        (Matrix.vecMulVec (X i k ω).ofLp (X i k ω).ofLp) (symUnit a b).val) 2 P :=
      (hX i k).memLp_fun_comp (memLp_frobInner_vecMulVec_multivariateGaussian (hSstar i)
        (symUnit a b))
    have hsum_mem : MemLp (fun ω ↦ Real.sqrt (n : ℝ) *
        ((1 / (n : ℝ)) * (∑ k : Fin n,
          frobInner (Matrix.vecMulVec (X i k ω).ofLp (X i k ω).ofLp) (symUnit a b).val) -
          (Sstar i).val a b)) 2 P :=
      (((memLp_finset_sum_fun_local Finset.univ fun k _ ↦ hZ_mem k).const_mul (1 / (n : ℝ))).sub
        (memLp_const _)).const_mul (Real.sqrt (n : ℝ))
    refine hsum_mem.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hvec_symm (k : Fin n) :
        (Matrix.vecMulVec (X i k ω).ofLp (X i k ω).ofLp).IsSymm := by
      ext u v; simp [Matrix.vecMulVec_apply, mul_comm]
    have hinner_eq (k : Fin n) :
        frobInner (Matrix.vecMulVec (X i k ω).ofLp (X i k ω).ofLp) (symUnit a b).val =
          (X i k ω).ofLp a * (X i k ω).ofLp b :=
      hsymUnit_frob a b (hvec_symm k)
    simp_rw [hinner_eq]
    simp only [W, PiLp.smul_apply, Matrix.SymMatrix.val_smul, smul_eq_mul,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hW_memLp : MemLp W 2 P := by
    have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin p, ∑ a : Fin d, ∑ b : Fin d,
        ((W ω i).val a b) • eBasis i a b) 2 P :=
      memLp_finset_sum_fun_local Finset.univ fun i _ ↦
        memLp_finset_sum_fun_local Finset.univ fun a _ ↦
          memLp_finset_sum_fun_local Finset.univ fun b _ ↦
            (hmemLp_entry i a b).smul (memLp_const (p := ⊤) (eBasis i a b))
    exact hsum_mem.ae_eq (Filter.Eventually.of_forall fun ω ↦ (hW_expand ω).symm)
  have hmap_memLp : MemLp id 2 (P.map W) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hW_aemeas).mpr hW_memLp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ContinuousLinearMap.ext fun A ↦ ext_inner_right ℝ fun B ↦ ?_
  rw [covarianceOperator_inner hmap_memLp A B,
    integral_map hW_aemeas (Continuous.aestronglyMeasurable (by fun_prop))]
  let Z : (SymTuple p d) → (Fin p × Fin n) → Ω → ℝ := fun V ik ω ↦
    frobInner (Matrix.vecMulVec (X ik.1 ik.2 ω).ofLp (X ik.1 ik.2 ω).ofLp) (V ik.1).val
  have hZ_mem (V : SymTuple p d) (ik : Fin p × Fin n) : MemLp (Z V ik) 2 P :=
    (hX ik.1 ik.2).memLp_fun_comp
      (memLp_frobInner_vecMulVec_multivariateGaussian (hSstar ik.1) (V ik.1))
  have hZ_int (V : SymTuple p d) (ik : Fin p × Fin n) : Integrable (Z V ik) P :=
    (hZ_mem V ik).integrable one_le_two
  have hZ_mean (V : SymTuple p d) (ik : Fin p × Fin n) :
      ∫ ω, Z V ik ω ∂P = frobInner (Sstar ik.1).val (V ik.1).val := by
    change P[fun ω ↦ frobInner (Matrix.vecMulVec (X ik.1 ik.2 ω).ofLp (X ik.1 ik.2 ω).ofLp)
      (V ik.1).val] = _
    rw [← Function.comp_def (f := fun x : EuclideanSpace ℝ (Fin d) ↦
        frobInner (Matrix.vecMulVec x.ofLp x.ofLp) (V ik.1).val) (g := X ik.1 ik.2),
      (hX ik.1 ik.2).integral_comp
        (continuous_frobInner_vecMulVec (V ik.1).val).aestronglyMeasurable]
    exact integral_frobInner_vecMulVec_multivariateGaussian (hSstar ik.1) (V ik.1)
  have hinner_eq (V : SymTuple p d) (ω : Ω) :
      ⟪V, W ω⟫ = (Real.sqrt (n : ℝ) / (n : ℝ)) * (∑ ik : Fin p × Fin n, Z V ik ω) -
        Real.sqrt (n : ℝ) * (∑ i : Fin p, frobInner (Sstar i).val (V i).val) := by
    rw [SymTuple.inner_eq_tupleFrobInner, tupleFrobInner_def]
    have hterm : ∀ i : Fin p,
        frobInner (V i).val ((W ω) i).val =
          Real.sqrt (n : ℝ) * ((1 / (n : ℝ)) * (∑ k : Fin n, Z V (i, k) ω) -
            frobInner (Sstar i).val (V i).val) := fun i ↦ by
      have hWi : ((W ω) i).val = Real.sqrt (n : ℝ) •
          ((1 / (n : ℝ)) • (∑ k : Fin n, Matrix.vecMulVec (X i k ω).ofLp (X i k ω).ofLp) -
            (Sstar i).val) := rfl
      rw [hWi, frobInner_smul_right, frobInner_sub_right, frobInner_smul_right,
        frobInner_comm (V i).val (Sstar i).val]
      have hsum_frob :
          frobInner (V i).val (∑ k : Fin n, Matrix.vecMulVec (X i k ω).ofLp (X i k ω).ofLp) =
            ∑ k : Fin n, Z V (i, k) ω := by
        rw [frobInner_comm]
        simp only [frobInner_apply, Matrix.sum_apply, Finset.sum_mul]
        refine (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ (frobInner_apply _ _).symm
      rw [hsum_frob]
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.sum_prod_type]
    ring
  have hinner_mean (V : SymTuple p d) : ∫ ω, ⟪V, W ω⟫ ∂P = 0 := by
    simp_rw [hinner_eq V]
    have hint_sum : Integrable (fun ω ↦ ∑ ik : Fin p × Fin n, Z V ik ω) P :=
      integrable_finsetSum Finset.univ fun ik _ ↦ hZ_int V ik
    rw [integral_sub (hint_sum.const_mul _) (integrable_const _), integral_const_mul,
      integral_finsetSum Finset.univ fun ik _ ↦ hZ_int V ik, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    simp_rw [hZ_mean V, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hn_ne]
    ring
  have hcov_eq : cov[fun ω ↦ ⟪A, W ω⟫, fun ω ↦ ⟪B, W ω⟫; P] =
      ∫ ω, ⟪A, W ω⟫ * ⟪B, W ω⟫ ∂P := by
    rw [covariance_eq_sub (hW_memLp.const_inner A) (hW_memLp.const_inner B),
      hinner_mean A, hinner_mean B, mul_zero, sub_zero]
    rfl
  rw [← hcov_eq]
  simp_rw [hinner_eq A, hinner_eq B]
  have hint_A : Integrable (fun ω ↦ (Real.sqrt (n : ℝ) / (n : ℝ)) * ∑ ik, Z A ik ω) P :=
    (integrable_finsetSum Finset.univ fun ik _ ↦ hZ_int A ik).const_mul _
  have hint_B : Integrable (fun ω ↦ (Real.sqrt (n : ℝ) / (n : ℝ)) * ∑ jl, Z B jl ω) P :=
    (integrable_finsetSum Finset.univ fun jl _ ↦ hZ_int B jl).const_mul _
  rw [covariance_sub_const_left hint_A _, covariance_sub_const_right hint_B _,
    covariance_const_mul_left, covariance_const_mul_right]
  have hcov_sum := covariance_fun_sum_fun_sum (hZ_mem A) (hZ_mem B)
  simp_rw [fun ω ↦ show (∑ ik : Fin p × Fin n, Z A ik ω) =
      ∑ ik : Fin p × Fin n, (fun ω' ↦ Z A ik ω') ω from rfl,
    fun ω ↦ show (∑ jl : Fin p × Fin n, Z B jl ω) =
      ∑ jl : Fin p × Fin n, (fun ω' ↦ Z B jl ω') ω from rfl]
  rw [hcov_sum]
  have hcov_ij (ik jl : Fin p × Fin n) :
      cov[Z A ik, Z B jl; P] =
        if ik = jl then 2 * frobInner ((Sstar ik.1).val * (A ik.1).val * (Sstar ik.1).val)
          (B ik.1).val else 0 := by
    by_cases h : ik = jl
    · subst h
      rw [ite_eq_left rfl]
      have heq := (hX ik.1 ik.2).covariance_fun_comp
        (f := fun x : EuclideanSpace ℝ (Fin d) ↦
          frobInner (Matrix.vecMulVec x.ofLp x.ofLp) (A ik.1).val)
        (g := fun x : EuclideanSpace ℝ (Fin d) ↦
          frobInner (Matrix.vecMulVec x.ofLp x.ofLp) (B ik.1).val)
        (continuous_frobInner_vecMulVec (A ik.1).val).aemeasurable
        (continuous_frobInner_vecMulVec (B ik.1).val).aemeasurable
      exact heq.trans (wishart_cov_frobInner (hSstar ik.1) (A ik.1) (B ik.1))
    · rw [ite_eq_right h]
      have hind : Z A ik ⟂ᵢ[P] Z B jl :=
        (hindep.indepFun h).comp
          (continuous_frobInner_vecMulVec (A ik.1).val).measurable
          (continuous_frobInner_vecMulVec (B jl.1).val).measurable
      exact hind.covariance_eq_zero (hZ_mem A ik) (hZ_mem B jl)
  simp_rw [hcov_ij]
  have hsum_ite : (∑ ik : Fin p × Fin n, ∑ jl : Fin p × Fin n,
      if ik = jl then 2 * frobInner ((Sstar ik.1).val * (A ik.1).val * (Sstar ik.1).val)
        (B ik.1).val else 0) =
      (n : ℝ) * ∑ i : Fin p,
        2 * frobInner ((Sstar i).val * (A i).val * (Sstar i).val) (B i).val := by
    have hsingle (ik : Fin p × Fin n) :
        (∑ jl : Fin p × Fin n,
          if ik = jl then 2 * frobInner ((Sstar ik.1).val * (A ik.1).val * (Sstar ik.1).val)
            (B ik.1).val else 0) =
          2 * frobInner ((Sstar ik.1).val * (A ik.1).val * (Sstar ik.1).val) (B ik.1).val := by
      rw [Finset.sum_eq_single ik]
      · simp
      · intro jl _ hne; simp [hne.symm]
      · intro hik; exact absurd (Finset.mem_univ ik) hik
    simp_rw [hsingle, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_ite]
  have hcoef : (Real.sqrt (n : ℝ) / (n : ℝ)) * (Real.sqrt (n : ℝ) / (n : ℝ)) * (n : ℝ) = 1 := by
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hn_ne]
  rw [← mul_assoc, ← mul_assoc, hcoef, one_mul, SymTuple.inner_eq_tupleFrobInner,
    tupleFrobInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [asympSampleCovOp_apply_val, frobInner_smul_left]

/-! ### Trace of `asympSampleCovOp` and `p d^2` Rate Bounds -/

/-- Exact trace identity for the Wishart covariance operator:
`\mathrm{tr}(\Gamma) = \sum_{i=1}^p \{(\mathrm{tr}\,\Sigma_i)^2 + \|\Sigma_i\|_{\mathrm{F}}^2\}`
(`multimargins_main.tex:488`). -/
theorem trace_asympSampleCovOp {p d : ℕ} (S : SymTuple p d) :
    LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp S).toLinearMap =
      ∑ i : Fin p, (((S i).val.trace) ^ 2 + frobNormSq (S i).val) := by
  let V := Fin p × Fin d × Fin d → ℝ
  let proj : V →ₗ[ℝ] SymTuple p d :=
    { toFun x := WithLp.toLp 2 fun i : Fin p ↦
        ⟨Matrix.of fun a b ↦ 2⁻¹ * (x (i, a, b) + x (i, b, a)), by
          ext a b; simp [Matrix.transpose_apply, add_comm]⟩
      map_add' x₁ x₂ := by
        refine PiLp.ext fun i ↦ Matrix.SymMatrix.ext <| Matrix.ext fun a b ↦ ?_
        change 2⁻¹ * ((x₁ + x₂) (i, a, b) + (x₁ + x₂) (i, b, a)) =
          2⁻¹ * (x₁ (i, a, b) + x₁ (i, b, a)) + 2⁻¹ * (x₂ (i, a, b) + x₂ (i, b, a))
        rw [Pi.add_apply, Pi.add_apply]
        ring
      map_smul' c x := by
        refine PiLp.ext fun i ↦ Matrix.SymMatrix.ext <| Matrix.ext fun a b ↦ ?_
        change 2⁻¹ * ((c • x) (i, a, b) + (c • x) (i, b, a)) =
          c * (2⁻¹ * (x (i, a, b) + x (i, b, a)))
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  let incl : SymTuple p d →ₗ[ℝ] V :=
    { toFun H := fun q ↦ (H q.1).val q.2.1 q.2.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hpi : proj.comp incl = LinearMap.id := by
    refine LinearMap.ext fun H ↦ PiLp.ext fun i ↦ Matrix.SymMatrix.ext <| Matrix.ext fun a b ↦ ?_
    change 2⁻¹ * ((H i).val a b + (H i).val b a) = (H i).val a b
    rw [(H i).isSymm.apply a b]
    ring
  have htr : LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp S).toLinearMap =
      LinearMap.trace ℝ V (incl.comp ((asympSampleCovOp S).toLinearMap.comp proj)) := by
    have h1 : (asympSampleCovOp S).toLinearMap =
        ((asympSampleCovOp S).toLinearMap.comp proj).comp incl := by
      rw [LinearMap.comp_assoc, hpi, LinearMap.comp_id]
    conv_lhs => rw [h1]
    exact LinearMap.trace_comp_comm' incl ((asympSampleCovOp S).toLinearMap.comp proj)
  let b := Pi.basisFun ℝ (Fin p × Fin d × Fin d)
  rw [htr, LinearMap.trace_eq_matrix_trace ℝ b]
  have hdiag (i : Fin p) (a b : Fin d) :
      (incl.comp ((asympSampleCovOp S).toLinearMap.comp proj))
          (Pi.single (i, a, b) (1 : ℝ)) (i, a, b) =
        (S i).val a a * (S i).val b b + (S i).val a b * (S i).val a b := by
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      incl, proj, LinearMap.coe_mk, AddHom.coe_mk]
    have hM (x y : Fin d) :
        2⁻¹ * ((Pi.single (i, a, b) (1 : ℝ) : Fin p × Fin d × Fin d → ℝ) (i, x, y) +
          (Pi.single (i, a, b) (1 : ℝ) : Fin p × Fin d × Fin d → ℝ) (i, y, x)) =
          (if x = a ∧ y = b then (2⁻¹ : ℝ) else 0) +
            (if y = a ∧ x = b then (2⁻¹ : ℝ) else 0) := by
      have hp1 : (Pi.single (i, a, b) (1 : ℝ) : Fin p × Fin d × Fin d → ℝ) (i, x, y) =
          if x = a ∧ y = b then 1 else 0 := by
        rw [Pi.single_apply]
        simp [Prod.ext_iff]
      have hp2 : (Pi.single (i, a, b) (1 : ℝ) : Fin p × Fin d × Fin d → ℝ) (i, y, x) =
          if y = a ∧ x = b then 1 else 0 := by
        rw [Pi.single_apply]
        simp [Prod.ext_iff]
      rw [hp1, hp2]
      split_ifs <;> norm_num
    change ((asympSampleCovOp S (WithLp.toLp 2 fun j : Fin p ↦
      ⟨Matrix.of fun x y ↦ 2⁻¹ *
        ((Pi.single (i, a, b) (1 : ℝ) : Fin p × Fin d × Fin d → ℝ) (j, x, y) +
          (Pi.single (i, a, b) (1 : ℝ) : Fin p × Fin d × Fin d → ℝ) (j, y, x)), _⟩)) i).val a b = _
    rw [asympSampleCovOp_apply_val]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, hM]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, Finset.sum_add_distrib]
    have hs1 : (∑ y : Fin d, ∑ x : Fin d,
        2 * ((S i).val a x * (if x = a ∧ y = b then 2⁻¹ else 0) * (S i).val y b)) =
        (S i).val a a * (S i).val b b := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp; ring
        · intro x _ hxa; simp [hxa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro y _ hyb
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [hyb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hs2 : (∑ y : Fin d, ∑ x : Fin d,
        2 * ((S i).val a x * (if y = a ∧ x = b then 2⁻¹ else 0) * (S i).val y b)) =
        (S i).val a b * (S i).val a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp; ring
        · intro x _ hxb; simp [hxb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro y _ hya
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [hya]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hs1, hs2]
  have htr_entry (q : Fin p × Fin d × Fin d) :
      (LinearMap.toMatrix b b) (incl.comp ((asympSampleCovOp S).toLinearMap.comp proj)) q q =
        (incl.comp ((asympSampleCovOp S).toLinearMap.comp proj))
          (Pi.single q (1 : ℝ)) q := by
    rw [LinearMap.toMatrix_apply]
    simp [b, Pi.basisFun_repr, Pi.basisFun_apply]
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [htr_entry]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [hdiag i, Finset.sum_add_distrib]
  congr 1
  · simp only [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  · rw [frobNormSq_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ (sq _).symm

/-- Spectral-band trace bounds for the Wishart covariance operator:
`p d (d + 1) \sigma_{\min}^4 \le \mathrm{tr}(\Gamma) \le p d (d + 1) \sigma_{\max}^4` and
`p d^2 \sigma_{\min}^4 \le \mathrm{tr}(\Gamma) \le 2 p d^2 \sigma_{\max}^4`
(`multimargins_main.tex:488`). -/
theorem trace_asympSampleCovOp_bounds {p d : ℕ} {S : SymTuple p d} {σMinSq σMaxSq : ℝ}
    (hσMin : 0 ≤ σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq) :
    (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMinSq ^ 2 ≤
        LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp S).toLinearMap ∧
      LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp S).toLinearMap ≤
        (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMaxSq ^ 2 ∧
      (p : ℝ) * (d : ℝ) ^ 2 * σMinSq ^ 2 ≤
        LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp S).toLinearMap ∧
      LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp S).toLinearMap ≤
        2 * (p : ℝ) * (d : ℝ) ^ 2 * σMaxSq ^ 2 := by
  rw [trace_asympSampleCovOp]
  have hblk (i : Fin p) :
      (d : ℝ) * ((d : ℝ) + 1) * σMinSq ^ 2 ≤
          ((S i).val.trace) ^ 2 + frobNormSq (S i).val ∧
        ((S i).val.trace) ^ 2 + frobNormSq (S i).val ≤
          (d : ℝ) * ((d : ℝ) + 1) * σMaxSq ^ 2 := by
    obtain ⟨hSymm, hLow, hUp⟩ := (mem_spectralBandSet_iff.mp hS) i
    have hdiag_low (a : Fin d) : σMinSq ≤ (S i).val a a := by
      have h0 := hLow.diag_nonneg (i := a)
      simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        sub_nonneg] using h0
    have hdiag_up (a : Fin d) : (S i).val a a ≤ σMaxSq := by
      have h0 := hUp.diag_nonneg (i := a)
      simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        sub_nonneg] using h0
    have htr_low : (d : ℝ) * σMinSq ≤ (S i).val.trace := by
      calc (d : ℝ) * σMinSq = ∑ _a : Fin d, σMinSq := by simp
        _ ≤ ∑ a : Fin d, (S i).val a a := Finset.sum_le_sum fun a _ ↦ hdiag_low a
        _ = (S i).val.trace := rfl
    have htr_up : (S i).val.trace ≤ (d : ℝ) * σMaxSq := by
      calc (S i).val.trace = ∑ a : Fin d, (S i).val a a := rfl
        _ ≤ ∑ _a : Fin d, σMaxSq := Finset.sum_le_sum fun a _ ↦ hdiag_up a
        _ = (d : ℝ) * σMaxSq := by simp
    have htr_sq_low : ((d : ℝ) * σMinSq) ^ 2 ≤ ((S i).val.trace) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg d) hσMin) htr_low 2
    have htr_sq_up : ((S i).val.trace) ^ 2 ≤ ((d : ℝ) * σMaxSq) ^ 2 :=
      pow_le_pow_left₀
        ((mul_nonneg (Nat.cast_nonneg d) hσMin).trans htr_low) htr_up 2
    have hfrob_low : (d : ℝ) * σMinSq ^ 2 ≤ frobNormSq (S i).val := by
      rw [frobNormSq_apply]
      calc (d : ℝ) * σMinSq ^ 2 = ∑ _a : Fin d, σMinSq ^ 2 := by simp
        _ ≤ ∑ a : Fin d, ((S i).val a a) ^ 2 := Finset.sum_le_sum fun a _ ↦
            pow_le_pow_left₀ hσMin (hdiag_low a) 2
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, ((S i).val a b) ^ 2 := Finset.sum_le_sum fun a _ ↦
            Finset.single_le_sum (f := fun b ↦ ((S i).val a b) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have hS_psd : (S i).val.PosSemidef := by
      have heq : (S i).val = ((S i).val - σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          σMinSq • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp
      rw [heq]
      exact hLow.add (Matrix.PosSemidef.one.smul hσMin)
    have hfrob_up : frobNormSq (S i).val ≤ (d : ℝ) * σMaxSq ^ 2 := by
      have h0 := posSemidef_trace_mul_nonneg_local hS_psd hUp
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, sub_nonneg] at h0
      have hfrob_eq : frobNormSq (S i).val = ((S i).val * (S i).val).trace :=
        (frobNormSq_def _).trans (frobInner_eq_trace_mul_of_isSymm hSymm _)
      rw [hfrob_eq]
      calc ((S i).val * (S i).val).trace ≤ σMaxSq * (S i).val.trace := h0
        _ ≤ σMaxSq * ((d : ℝ) * σMaxSq) := mul_le_mul_of_nonneg_left htr_up hσMax
        _ = (d : ℝ) * σMaxSq ^ 2 := by ring
    refine ⟨?_, ?_⟩
    · linarith
    · linarith
  have hsum_low : (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMinSq ^ 2 ≤
      ∑ i : Fin p, (((S i).val.trace) ^ 2 + frobNormSq (S i).val) := by
    calc (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMinSq ^ 2
        = ∑ _i : Fin p, (d : ℝ) * ((d : ℝ) + 1) * σMinSq ^ 2 := by simp [mul_assoc]
      _ ≤ ∑ i : Fin p, (((S i).val.trace) ^ 2 + frobNormSq (S i).val) :=
          Finset.sum_le_sum fun i _ ↦ (hblk i).1
  have hsum_up : ∑ i : Fin p, (((S i).val.trace) ^ 2 + frobNormSq (S i).val) ≤
      (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMaxSq ^ 2 := by
    calc ∑ i : Fin p, (((S i).val.trace) ^ 2 + frobNormSq (S i).val)
        ≤ ∑ _i : Fin p, (d : ℝ) * ((d : ℝ) + 1) * σMaxSq ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ (hblk i).2
      _ = (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMaxSq ^ 2 := by simp [mul_assoc]
  have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
  have hsq_low : (p : ℝ) * (d : ℝ) ^ 2 * σMinSq ^ 2 ≤
      (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMinSq ^ 2 := by
    have h0 : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc (p : ℝ) * (d : ℝ) ^ 2 * σMinSq ^ 2
        = (p : ℝ) * ((d : ℝ) ^ 2) * σMinSq ^ 2 := by ring
      _ ≤ (p : ℝ) * ((d : ℝ) * ((d : ℝ) + 1)) * σMinSq ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg p)) (sq_nonneg _)
      _ = (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMinSq ^ 2 := by ring
  have hsq_up : (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMaxSq ^ 2 ≤
      2 * (p : ℝ) * (d : ℝ) ^ 2 * σMaxSq ^ 2 := by
    have h0 : (d : ℝ) * ((d : ℝ) + 1) ≤ 2 * (d : ℝ) ^ 2 := by linarith
    calc (p : ℝ) * (d : ℝ) * ((d : ℝ) + 1) * σMaxSq ^ 2
        = (p : ℝ) * ((d : ℝ) * ((d : ℝ) + 1)) * σMaxSq ^ 2 := by ring
      _ ≤ (p : ℝ) * (2 * (d : ℝ) ^ 2) * σMaxSq ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg p)) (sq_nonneg _)
      _ = 2 * (p : ℝ) * (d : ℝ) ^ 2 * σMaxSq ^ 2 := by ring
  exact ⟨hsum_low, hsum_up, hsq_low.trans hsum_low, hsum_up.trans hsq_up⟩

/-- **Asymptotic `p d^2` rate specialization under the Wishart sample covariance operator**
(`multimargins_main.tex:487-494`). -/
theorem graphSolMap_sampleCov_rate {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ)
    (hp : 0 < p) (hd : 0 < d) {Sstar : SymTuple p d} {ε σMinSq σMaxSq : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hSstar : (fun i ↦ (Sstar i).val) ∈ SpectralBandSet p d σMinSq σMaxSq)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Shat : ∀ n, Ω n → SymTuple p d} (hShat_meas : ∀ n, AEMeasurable (Shat n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure (SymTuple p d)} [IsGaussian μ] (hμ0 : μ[id] = 0)
    (hΓ : covarianceOperator μ = asympSampleCovOp Sstar)
    {Y : Ω' → SymTuple p d} (hY : HasLaw Y μ P')
    (hdist : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (Shat n ω - Sstar))
      atTop Y P P') :
    let D := marginalDeriv (defaultGraphWeights G d) Sstar ε
    let T := LinearMap.trace ℝ (SymMat (Fin p × Fin d))
      (D ∘L covarianceOperator μ ∘L D.adjoint).toLinearMap
    (p : ℝ) * (d : ℝ) ^ 2 * σMinSq ^ 2 ≤ T ∧
      T ≤ 2 * ‖D‖ ^ 2 * (p : ℝ) * (d : ℝ) ^ 2 * σMaxSq ^ 2 ∧
      (∀ δ : ℝ, 0 < δ → ∃ M > 0, ∀ᶠ n in atTop,
        P n {ω | M * (‖D‖ * σMaxSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ))) <
          ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖} ≤ ENNReal.ofReal δ) ∧
      (∀ δ : ℝ, 0 < δ → ∃ c > 0,
        1 - ENNReal.ofReal δ ≤ atTop.liminf fun n ↦
          P n {ω | c * (σMinSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ))) <
            ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖}) := by
  intro D T
  have hSstar_dom : Sstar ∈ SymTuple.posDefDomain p d := by
    rw [mem_posDefDomain_iff]
    intro i
    obtain ⟨hSymm, hLow, _⟩ := (mem_spectralBandSet_iff.mp hSstar) i
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
      fun x hx ↦ ?_
    have h0 := hLow.dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h0
    have hxx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
    rw [star_trivial] at hxx ⊢
    exact lt_of_lt_of_le (mul_pos hσMin hxx) h0
  have htr_bds := trace_asympSampleCovOp_bounds hσMin.le hσMax hSstar
  have hΓ_ne : covarianceOperator μ ≠ 0 := by
    intro h0
    have htr0 : LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp Sstar).toLinearMap = 0 := by
      rw [← hΓ, h0]
      simp
    have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hpos : (0 : ℝ) < (p : ℝ) * (d : ℝ) ^ 2 * σMinSq ^ 2 := by positivity
    linarith [htr_bds.2.2.1]
  obtain ⟨-, htr_low, htr_up, hT_pos, -, -, htight, hnot_van⟩ :=
    graphSolMap_rate G d hε hSstar_dom hShat_meas hμ0 hΓ_ne hY hdist
  have htrΓ_eq : LinearMap.trace ℝ (SymTuple p d) (covarianceOperator μ).toLinearMap =
      LinearMap.trace ℝ (SymTuple p d) (asympSampleCovOp Sstar).toLinearMap := by
    rw [hΓ]
  have hT_low : (p : ℝ) * (d : ℝ) ^ 2 * σMinSq ^ 2 ≤ T :=
    htr_low.trans' (htrΓ_eq ▸ htr_bds.2.2.1)
  have hT_up : T ≤ 2 * ‖D‖ ^ 2 * (p : ℝ) * (d : ℝ) ^ 2 * σMaxSq ^ 2 := by
    have h1 := htr_up.trans (mul_le_mul_of_nonneg_left (htrΓ_eq ▸ htr_bds.2.2.2) (sq_nonneg _))
    linarith
  have htight_sp : ∀ δ : ℝ, 0 < δ → ∃ M > 0, ∀ᶠ n in atTop,
      P n {ω | M * (‖D‖ * σMaxSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ))) <
        ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖} ≤ ENNReal.ofReal δ := by
    intro δ hδ
    obtain ⟨M₀, hM₀_pos, hev⟩ := htight δ hδ
    refine ⟨M₀ * Real.sqrt 2, mul_pos hM₀_pos (Real.sqrt_pos.mpr (by norm_num)), ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hn _hn1
    refine (measure_mono fun ω hω ↦ ?_).trans hn
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hT_div : Real.sqrt (T / (n : ℝ)) ≤
        Real.sqrt 2 * (‖D‖ * σMaxSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ))) := by
      have hsq : T / (n : ℝ) ≤
          (Real.sqrt 2 * (‖D‖ * σMaxSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ)))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg n))]
        have hT_up' : T / (n : ℝ) ≤ (2 * ‖D‖ ^ 2 * (p : ℝ) * (d : ℝ) ^ 2 * σMaxSq ^ 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right hT_up (Nat.cast_nonneg n)
        exact hT_up'.trans_eq (by ring)
      exact Real.sqrt_le_iff.mpr
        ⟨mul_nonneg (Real.sqrt_nonneg _) (by positivity), hsq⟩
    have hmul_le := mul_le_mul_of_nonneg_left hT_div hM₀_pos.le
    rw [← mul_assoc] at hmul_le
    exact hmul_le.trans_lt hω
  have hnot_van_sp : ∀ δ : ℝ, 0 < δ → ∃ c > 0,
      1 - ENNReal.ofReal δ ≤ atTop.liminf fun n ↦
        P n {ω | c * (σMinSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ))) <
          ‖graphSolMap G d ε (Shat n ω) - graphSolMap G d ε Sstar‖} := by
    intro δ hδ
    obtain ⟨c, hc_pos, hc⟩ := hnot_van δ hδ
    refine ⟨c, hc_pos, hc.trans (Filter.liminf_le_liminf ?_)⟩
    filter_upwards [eventually_ge_atTop 1] with n _hn1
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hT_div : σMinSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ)) ≤
        Real.sqrt (T / (n : ℝ)) := by
      have hsq : (σMinSq * (d : ℝ) * Real.sqrt ((p : ℝ) / (n : ℝ))) ^ 2 ≤ T / (n : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg n))]
        have hT_low' : ((p : ℝ) * (d : ℝ) ^ 2 * σMinSq ^ 2) / (n : ℝ) ≤ T / (n : ℝ) :=
          div_le_div_of_nonneg_right hT_low (Nat.cast_nonneg n)
        exact hT_low'.trans_eq' (by ring)
      exact Real.le_sqrt_of_sq_le hsq
    exact (mul_le_mul_of_nonneg_left hT_div hc_pos.le).trans_lt hω
  exact ⟨hT_low, hT_up, htight_sp, hnot_van_sp⟩

end

end Papers.arxiv_2610_40070
