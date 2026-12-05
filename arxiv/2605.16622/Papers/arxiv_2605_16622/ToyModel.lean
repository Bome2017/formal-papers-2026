module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Saether, Amir Kolic, Tomaso Poggio,
   Pierfrancesco Beneventano, "Does Weight Decay Enhance Training Stability?", arXiv:2605.16622
   (v1), https://arxiv.org/abs/2605.16622. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16622.Defs
public import Papers.arxiv_2605_16622.ModelDerivation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Three-Dimensional Cubic Toy Model and Non-Vacuity Witness

Formalizes the three-dimensional cubic toy objective from Marius Saether, Amir Kolic, Tomaso
Poggio, and Pierfrancesco Beneventano, *"Does Weight Decay Enhance Training Stability?"*
(`arXiv:2605.16622v1`, Appendix D.4, Eq. (791)):
`L(x, y, z) = (2 / η + √β * y) * (x ^ 2 / 2) - (α / √β) * y - z`.
We compute its exact gradient, Hessian, sharpness, and sharpness gradient, verify that it
simultaneously satisfies all structural hypotheses `EoSReferenceSetup` (Assumptions 1–3) at any
reference point `(0, 0, z₀)`, and prove that gradient descent with weight decay on `toyLoss`
evolves in local coordinates `(x_t, √β * y_t)` according to `reducedStep` with zero
approximation error.
-/

namespace Papers.arxiv_2605_16622

@[expose] public section

open scoped InnerProductSpace Matrix

/-! ### 1. Toy Loss Definition, Gradient, and Hessian -/

/-- Three-component real vector helper on `Fin 3`. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] theorem vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

/-- Three-dimensional cubic toy loss `L(x, y, z) = (2 / η + √β * y) * (x^2 / 2) - (α / √β) * y - z`
from `arXiv:2605.16622v1`, Appendix D.4, Eq. (791). -/
noncomputable def toyLoss (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 / η + Real.sqrt β * θ 1) * (θ 0 ^ 2 / 2) - (α / Real.sqrt β) * θ 1 - θ 2

theorem toyLoss_def (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    toyLoss η α β θ =
      (2 / η + Real.sqrt β * θ 1) * (θ 0 ^ 2 / 2) - (α / Real.sqrt β) * θ 1 - θ 2 := rfl

/-- Explicit gradient vector field of `toyLoss η α β`. -/
noncomputable def toyGrad (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (vec3 ((2 / η + Real.sqrt β * θ 1) * θ 0)
    ((Real.sqrt β / 2) * θ 0 ^ 2 - α / Real.sqrt β) (-1))

theorem toyGrad_def (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    toyGrad η α β θ =
      WithLp.toLp 2 (vec3 ((2 / η + Real.sqrt β * θ 1) * θ 0)
        ((Real.sqrt β / 2) * θ 0 ^ 2 - α / Real.sqrt β) (-1)) := rfl

/-- Explicit Hessian continuous linear operator of `toyLoss η α β` at `θ`. -/
noncomputable def toyHessian (η β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 2 / η + Real.sqrt β * θ 1
      | 0, 1 => Real.sqrt β * θ 0
      | 1, 0 => Real.sqrt β * θ 0
      | _, _ => 0)

private noncomputable def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 3) (θ : EuclideanSpace ℝ (Fin 3)) :
    coordCLM i θ = θ i := rfl

private noncomputable def e3_0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (vec3 1 0 0)
private noncomputable def e3_1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (vec3 0 1 0)
private noncomputable def e3_2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (vec3 0 0 1)

private lemma vec3_decomp (a b c : ℝ) :
    WithLp.toLp 2 (vec3 a b c) = a • e3_0 + b • e3_1 + c • e3_2 := by
  ext k; fin_cases k <;> simp [e3_0, e3_1, e3_2]

private lemma toyHessian_apply (η β : ℝ) (θ w : EuclideanSpace ℝ (Fin 3)) :
    toyHessian η β θ w =
      WithLp.toLp 2 (vec3 ((2 / η + Real.sqrt β * θ 1) * w 0 + (Real.sqrt β * θ 0) * w 1)
        ((Real.sqrt β * θ 0) * w 0) 0) := by
  ext k
  have h1 : (toyHessian η β θ w) k =
      ((Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 2 / η + Real.sqrt β * θ 1
        | 0, 1 => Real.sqrt β * θ 0
        | 1, 0 => Real.sqrt β * θ 0
        | _, _ => 0) *ᵥ WithLp.ofLp w) k := by
    rw [toyHessian, ← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toLpLin_apply (p := 2) (q := 2)]
  rw [h1]
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma toyHessian_eq_rankTwo (η β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    toyHessian η β θ =
      (2 / η + Real.sqrt β * θ 1) • ((coordCLM 0).smulRight e3_0) +
        (Real.sqrt β * θ 0) • ((coordCLM 1).smulRight e3_0 + (coordCLM 0).smulRight e3_1) := by
  ext w k
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, coordCLM_apply, toyHessian_apply, e3_0, e3_1, PiLp.add_apply, PiLp.smul_apply]
  fin_cases k <;> simp

private lemma hasFDerivAt_toyLoss (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (toyLoss η α β) (InnerProductSpace.toDual ℝ _ (toyGrad η α β θ)) θ := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (coordCLM 0) θ :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (coordCLM 1) θ :=
    (coordCLM 1).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) (coordCLM 2) θ :=
    (coordCLM 2).hasFDerivAt
  have ha : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 / η + Real.sqrt β * x 1)
      (Real.sqrt β • coordCLM 1) θ :=
    (h1.const_mul (Real.sqrt β)).const_add (2 / η)
  have hb : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 / 2)
      ((1 / 2 : ℝ) • (θ 0 • coordCLM 0 + θ 0 • coordCLM 0)) θ := by
    have hsq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 ^ 2 / 2) =
        fun x ↦ (1 / 2 : ℝ) * (x 0 * x 0) := by
      ext x; ring
    rw [hsq]
    exact (h0.mul h0).const_mul (1 / 2 : ℝ)
  have htot := ((ha.mul hb).sub (h1.const_mul (α / Real.sqrt β))).sub h2
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, toyGrad_def, Fin.sum_univ_three,
    vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial, coordCLM_apply]
  ring

/-- `toyLoss η α β` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_toyLoss (η α β : ℝ) : ContDiff ℝ ⊤ (toyLoss η α β) := by
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := (coordCLM 0).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := (coordCLM 1).contDiff
  have h2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := (coordCLM 2).contDiff
  unfold toyLoss
  exact (((contDiff_const.add (contDiff_const.mul h1)).mul ((h0.pow 2).div_const 2)).sub
    (contDiff_const.mul h1)).sub h2

/-- Exact gradient of `toyLoss η α β` (`arXiv:2605.16622v1`, Appendix D.4). -/
theorem gradient_toyLoss (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    gradient (toyLoss η α β) θ = toyGrad η α β θ := by
  rw [gradient, (hasFDerivAt_toyLoss η α β θ).fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma hasFDerivAt_toyGrad (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (toyGrad η α β) (toyHessian η β θ) θ := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (coordCLM 0) θ :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (coordCLM 1) θ :=
    (coordCLM 1).hasFDerivAt
  have ha : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 / η + Real.sqrt β * x 1)
      (Real.sqrt β • coordCLM 1) θ :=
    (h1.const_mul (Real.sqrt β)).const_add (2 / η)
  have hg0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (2 / η + Real.sqrt β * x 1) * x 0)
      ((2 / η + Real.sqrt β * θ 1) • coordCLM 0 + θ 0 • (Real.sqrt β • coordCLM 1)) θ :=
    ha.mul h0
  have hg1 : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Real.sqrt β / 2) * x 0 ^ 2 - α / Real.sqrt β)
      ((Real.sqrt β / 2) • (θ 0 • coordCLM 0 + θ 0 • coordCLM 0)) θ := by
    have hsq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Real.sqrt β / 2) * x 0 ^ 2 - α / Real.sqrt β) =
        fun x ↦ (Real.sqrt β / 2) * (x 0 * x 0) - α / Real.sqrt β := by
      ext x; ring
    rw [hsq]
    have hg1_a : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Real.sqrt β / 2) * (x 0 * x 0))
        ((Real.sqrt β / 2) • (θ 0 • coordCLM 0 + θ 0 • coordCLM 0)) θ :=
      (h0.mul h0).const_mul (Real.sqrt β / 2)
    exact hg1_a.sub_const (α / Real.sqrt β)
  have hg2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (-1 : ℝ))
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) θ :=
    hasFDerivAt_const (-1 : ℝ) θ
  have hcomb := ((hg0.smul_const e3_0).add (hg1.smul_const e3_1)).add (hg2.smul_const e3_2)
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · rw [toyGrad_def, vec3_decomp]; rfl
  · ext w k
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      zero_apply, zero_smul, add_zero, smul_eq_mul, coordCLM_apply,
      toyHessian_apply, e3_0, e3_1, PiLp.add_apply, PiLp.smul_apply]
    fin_cases k <;> simp <;> ring

/-- Exact Hessian operator of `toyLoss η α β`. -/
theorem fderiv_gradient_toyLoss (η α β : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (gradient (toyLoss η α β)) θ = toyHessian η β θ := by
  have heq : gradient (toyLoss η α β) = toyGrad η α β := funext (gradient_toyLoss η α β)
  rw [heq, (hasFDerivAt_toyGrad η α β θ).fderiv]

/-! ### 2. Reference Point Spectral Analysis and Sharpness Gradient -/

/-- Reference point `θ^* = (0, 0, z₀)` on the sharpness-threshold manifold. -/
noncomputable def toyRefPoint (z₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (vec3 0 0 z₀)

/-- Leading unit eigenvector `u = (1, 0, 0)` of `toyHessian η β (toyRefPoint z₀)`. -/
noncomputable def toyTopEigvec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (vec3 1 0 0)

private lemma toyRefPoint_apply_zero (z₀ : ℝ) : toyRefPoint z₀ 0 = 0 := rfl
private lemma toyRefPoint_apply_one (z₀ : ℝ) : toyRefPoint z₀ 1 = 0 := rfl

private lemma toyTopEigvec_norm : ‖toyTopEigvec‖ = 1 := by
  have hsq : ‖toyTopEigvec‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, toyTopEigvec]
  nlinarith [norm_nonneg toyTopEigvec]

private lemma toyHessian_ref_apply (η β z₀ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    toyHessian η β (toyRefPoint z₀) w = WithLp.toLp 2 (vec3 ((2 / η) * w 0) 0 0) := by
  ext k
  rw [toyHessian_apply]
  fin_cases k <;> simp [toyRefPoint_apply_zero, toyRefPoint_apply_one]

private lemma toyHessian_ref_isSymmetric (η β z₀ : ℝ) :
    (toyHessian η β (toyRefPoint z₀)).toLinearMap.IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, toyHessian_ref_apply,
    Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
  ring

/-- Sharpness of `toyLoss η α β` at `toyRefPoint z₀` equals `2 / η` for `η > 0`. -/
theorem sharpness_toyLoss_ref {η : ℝ} (hη : 0 < η) (α β z₀ : ℝ) :
    sharpness (toyLoss η α β) (toyRefPoint z₀) = 2 / η := by
  rw [sharpness_def, fderiv_gradient_toyLoss]
  have hSymm := toyHessian_ref_isSymmetric η β z₀
  have hu_eig : toyHessian η β (toyRefPoint z₀) toyTopEigvec = (2 / η) • toyTopEigvec := by
    ext k; rw [toyHessian_ref_apply]; fin_cases k <;> simp [toyTopEigvec]
  have hle : 2 / η ≤ (toyHessian η β (toyRefPoint z₀)).maxEigenvalue :=
    ContinuousLinearMap.le_maxEigenvalue_of_hasEigenvalue hSymm
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hu_eig,
          norm_ne_zero_iff.mp (by rw [toyTopEigvec_norm]; exact one_ne_zero)⟩)
  obtain ⟨w, hw_norm, hw_eig⟩ := ContinuousLinearMap.exists_unit_eigenvector_maxEigenvalue hSymm
  have hge : (toyHessian η β (toyRefPoint z₀)).maxEigenvalue ≤ 2 / η := by
    have h1 : (toyHessian η β (toyRefPoint z₀)).maxEigenvalue =
        ⟪toyHessian η β (toyRefPoint z₀) w, w⟫_ℝ := by
      rw [hw_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
    have h2 : ⟪toyHessian η β (toyRefPoint z₀) w, w⟫_ℝ = (2 / η) * w 0 ^ 2 := by
      simp only [PiLp.inner_apply, toyHessian_ref_apply, Fin.sum_univ_three,
        vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
      ring
    have h3 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
      have hn : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
    have h2η : 0 < 2 / η := by positivity
    calc (toyHessian η β (toyRefPoint z₀)).maxEigenvalue
        = (2 / η) * w 0 ^ 2 := h1.trans h2
      _ ≤ (2 / η) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]) h2η.le
      _ = 2 / η := by rw [h3, mul_one]
  exact le_antisymm hge hle

/-- Simplicity of the top eigenvalue `2 / η` of `∇² toyLoss(toyRefPoint z₀)`. -/
theorem isSimpleTopEigenvalue_toyLoss_ref {η : ℝ} (hη : 0 < η) (α β z₀ : ℝ) :
    (fderiv ℝ (gradient (toyLoss η α β)) (toyRefPoint z₀)).IsSimpleTopEigenvalue := by
  have hS := sharpness_toyLoss_ref hη α β z₀
  rw [sharpness_def] at hS
  rw [fderiv_gradient_toyLoss] at hS ⊢
  refine ⟨toyHessian_ref_isSymmetric η β z₀, ?_⟩
  rw [hS]
  have h2η : (2 / η : ℝ) ≠ 0 := by positivity
  have heig_le : Module.End.eigenspace (toyHessian η β (toyRefPoint z₀)).toLinearMap (2 / η) ≤
      Submodule.span ℝ {toyTopEigvec} := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw
    have hw1 : (2 / η) * w 1 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hw
      simpa [toyHessian_ref_apply] using this.symm
    have hw2 : (2 / η) * w 2 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hw
      simpa [toyHessian_ref_apply] using this.symm
    have hw1_0 : w 1 = 0 := (mul_eq_zero.mp hw1).resolve_left h2η
    have hw2_0 : w 2 = 0 := (mul_eq_zero.mp hw2).resolve_left h2η
    have hw_eq : w = w 0 • toyTopEigvec := by
      ext k; fin_cases k <;> simp [toyTopEigvec, hw1_0, hw2_0]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hu_mem : toyTopEigvec ∈
      Module.End.eigenspace (toyHessian η β (toyRefPoint z₀)).toLinearMap (2 / η) := by
    rw [Module.End.mem_eigenspace_iff]
    ext k
    change (toyHessian η β (toyRefPoint z₀) toyTopEigvec) k = ((2 / η) • toyTopEigvec) k
    rw [toyHessian_ref_apply]
    fin_cases k <;> simp [toyTopEigvec]
  have heig_eq : Module.End.eigenspace (toyHessian η β (toyRefPoint z₀)).toLinearMap (2 / η) =
      Submodule.span ℝ {toyTopEigvec} :=
    le_antisymm heig_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
  rw [heig_eq, finrank_span_singleton]
  exact norm_ne_zero_iff.mp (by rw [toyTopEigvec_norm]; exact one_ne_zero)

private noncomputable def toyThirdDerivAtRef (β : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt β • coordCLM 1).smulRight ((coordCLM 0).smulRight e3_0) +
    (Real.sqrt β • coordCLM 0).smulRight ((coordCLM 1).smulRight e3_0 + (coordCLM 0).smulRight e3_1)

private lemma hasFDerivAt_toyHessian_ref (η β z₀ : ℝ) :
    HasFDerivAt (toyHessian η β) (toyThirdDerivAtRef β) (toyRefPoint z₀) := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (coordCLM 0) (toyRefPoint z₀) :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (coordCLM 1) (toyRefPoint z₀) :=
    (coordCLM 1).hasFDerivAt
  have ha : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 / η + Real.sqrt β * x 1)
      (Real.sqrt β • coordCLM 1) (toyRefPoint z₀) :=
    (h1.const_mul (Real.sqrt β)).const_add (2 / η)
  have hb : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt β * x 0)
      (Real.sqrt β • coordCLM 0) (toyRefPoint z₀) :=
    h0.const_mul (Real.sqrt β)
  have hcomb := (ha.smul_const ((coordCLM 0).smulRight e3_0)).add
    (hb.smul_const ((coordCLM 1).smulRight e3_0 + (coordCLM 0).smulRight e3_1))
  exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    rw [Pi.add_apply]
    exact toyHessian_eq_rankTwo η β x)

/-- Exact sharpness gradient `∇ S(toyRefPoint z₀) = (0, √β, 0)` computed via Fréchet Hadamard
first variation (`InnerProductSpace.gradient_maxEigenvalue_inner`). -/
theorem gradient_sharpness_toyLoss_ref {η : ℝ} (hη : 0 < η) (α β z₀ : ℝ) :
    gradient (sharpness (toyLoss η α β)) (toyRefPoint z₀) =
      WithLp.toLp 2 (vec3 0 (Real.sqrt β) 0) := by
  have hSimple := isSimpleTopEigenvalue_toyLoss_ref hη α β z₀
  have hS := sharpness_toyLoss_ref hη α β z₀
  have hH_eq : (fun x ↦ fderiv ℝ (gradient (toyLoss η α β)) x) = toyHessian η β :=
    funext (fderiv_gradient_toyLoss η α β)
  have hSymm : ∀ᶠ x in nhds (toyRefPoint z₀),
      (fderiv ℝ (gradient (toyLoss η α β)) x).toLinearMap.IsSymmetric := by
    refine Filter.Eventually.of_forall fun x v w ↦ ?_
    simp only [hH_eq, ContinuousLinearMap.coe_coe, PiLp.inner_apply, toyHessian_apply,
      Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
    ring
  have hH_st : HasStrictFDerivAt (fun x ↦ fderiv ℝ (gradient (toyLoss η α β)) x)
      (toyThirdDerivAtRef β) (toyRefPoint z₀) := by
    have haff : (fun x ↦ fderiv ℝ (gradient (toyLoss η α β)) x) = fun x ↦
        toyHessian η β (toyRefPoint z₀) + toyThirdDerivAtRef β (x - toyRefPoint z₀) := by
      funext x
      rw [congrFun hH_eq x]
      ext w k
      simp only [add_apply, toyThirdDerivAtRef, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, coordCLM_apply, toyHessian_apply,
        e3_0, e3_1, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toyRefPoint_apply_zero,
        toyRefPoint_apply_one, sub_zero]
      fin_cases k <;> simp; ring
    rw [haff]
    simpa using (((toyThirdDerivAtRef β).hasStrictFDerivAt).comp (toyRefPoint z₀)
      ((hasStrictFDerivAt_id (toyRefPoint z₀)).sub_const (toyRefPoint z₀))).const_add
        (toyHessian η β (toyRefPoint z₀))
  have hu_eig : fderiv ℝ (gradient (toyLoss η α β)) (toyRefPoint z₀) toyTopEigvec =
      (fderiv ℝ (gradient (toyLoss η α β)) (toyRefPoint z₀)).maxEigenvalue • toyTopEigvec := by
    rw [← sharpness_def, hS, fderiv_gradient_toyLoss]
    ext k; rw [toyHessian_ref_apply]; fin_cases k <;> simp [toyTopEigvec]
  have hinner := InnerProductSpace.gradient_maxEigenvalue_inner
    hSymm hH_st hSimple toyTopEigvec_norm hu_eig
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
  ext h
  rw [InnerProductSpace.toDual_apply_apply]
  have h1 : ⟪gradient (sharpness (toyLoss η α β)) (toyRefPoint z₀), h⟫_ℝ =
      ⟪toyTopEigvec, toyThirdDerivAtRef β h toyTopEigvec⟫_ℝ := hinner h
  rw [h1]
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, toyThirdDerivAtRef,
    toyTopEigvec, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    coordCLM_apply, e3_0, e3_1, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
    PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial]
  ring

/-! ### 3. Non-Vacuity Witness and Exact Dynamical System Correspondence -/

/-- **Non-vacuity witness**: for every `η > 0`, `γ > 0`, `α > 0`, `β > 0`, and `z₀ : ℝ`, the
cubic toy model `toyLoss η α β` satisfies all structural hypotheses `EoSReferenceSetup`
(Assumptions 1–3) at `toyRefPoint z₀ = (0, 0, z₀)` with `sharpeningCoeff = α` and
`sharpnessGradNormSq = β`. -/
theorem toyLoss_satisfies_eosReferenceSetup {η γ α β : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) (z₀ : ℝ) :
    EoSReferenceSetup (toyLoss η α β) η γ (toyRefPoint z₀) toyTopEigvec ∧
      sharpeningCoeff (toyLoss η α β) (toyRefPoint z₀) = α ∧
      sharpnessGradNormSq (toyLoss η α β) (toyRefPoint z₀) = β := by
  have hS := sharpness_toyLoss_ref hη α β z₀
  have hgradS := gradient_sharpness_toyLoss_ref hη α β z₀
  have hsqrtβ_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have halpha : sharpeningCoeff (toyLoss η α β) (toyRefPoint z₀) = α := by
    rw [sharpeningCoeff_def, gradient_toyLoss, hgradS]
    simp only [PiLp.inner_apply, toyGrad_def, toyRefPoint_apply_zero, Fin.sum_univ_three,
      vec3_zero, vec3_one, vec3_two, RCLike.inner_apply, conj_trivial]
    field_simp [hsqrtβ_ne]
    ring
  have hbeta : sharpnessGradNormSq (toyLoss η α β) (toyRefPoint z₀) = β := by
    rw [sharpnessGradNormSq_def, hgradS]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, vec3_zero, vec3_one, vec3_two,
      Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sq_sqrt hβ.le]
  refine ⟨?_, halpha, hbeta⟩
  exact
    { eta_pos := hη
      gamma_pos := hγ
      contDiff_three := ((contDiff_toyLoss η α β).of_le le_top).contDiffAt
      sharpness_eq_threshold := hS
      simple_top_eig := isSimpleTopEigenvalue_toyLoss_ref hη α β z₀
      u_unit := toyTopEigvec_norm
      u_eigenvector := by
        rw [hS, fderiv_gradient_toyLoss]
        ext k; rw [toyHessian_ref_apply]; fin_cases k <;> simp [toyTopEigvec]
      spectral_gap := by
        refine ⟨1 / η, by positivity, fun w hw ↦ ?_⟩
        rw [fderiv_gradient_toyLoss]
        have hw0 : w 0 = 0 := by
          simpa [PiLp.inner_apply, toyTopEigvec, Fin.sum_univ_three] using hw
        have hinner0 : ⟪toyHessian η β (toyRefPoint z₀) w, w⟫_ℝ = 0 := by
          simp [PiLp.inner_apply, toyHessian_ref_apply, hw0, Fin.sum_univ_three]
        rw [hinner0]
        have hsub : 2 / η - 1 / η = 1 / η := by ring
        rw [hsub]
        positivity
      gradSharpness_orth_u := by
        rw [hgradS]
        simp [PiLp.inner_apply, toyTopEigvec, Fin.sum_univ_three]
      gradLoss_in_ker := by
        rw [fderiv_gradient_toyLoss, gradient_toyLoss]
        ext k; rw [toyHessian_ref_apply]; fin_cases k <;> simp [toyGrad_def, toyRefPoint_apply_zero]
      gradSharpness_in_ker := by
        rw [fderiv_gradient_toyLoss, hgradS]
        ext k; rw [toyHessian_ref_apply]; fin_cases k <;> simp
      alpha_pos := by rw [halpha]; exact hα }

/-- **Exact dynamical system correspondence on the toy model**: for any `η > 0`, `γ`, `α`,
`β > 0`, and `θ : EuclideanSpace ℝ (Fin 3)`, the local coordinates `(x(θ), y(θ))` of
`weightDecayStep (toyLoss η α β) η γ θ` around `toyRefPoint 0` equal
`reducedStep η γ α β 0 0 (x(θ), y(θ))` with zero approximation error (`arXiv:2605.16622v1`,
Appendix D.4). -/
theorem toyLoss_weightDecayStep_exact_reducedStep {η : ℝ} (hη : 0 < η) (γ α : ℝ)
    {β : ℝ} (hβ : 0 < β) (θ : EuclideanSpace ℝ (Fin 3)) :
    (localX toyTopEigvec (toyRefPoint 0) (weightDecayStep (toyLoss η α β) η γ θ),
     localY (toyLoss η α β) (toyRefPoint 0) (weightDecayStep (toyLoss η α β) η γ θ)) =
      reducedStep η γ α β 0 0
        (localX toyTopEigvec (toyRefPoint 0) θ,
         localY (toyLoss η α β) (toyRefPoint 0) θ) := by
  have hgradS := gradient_sharpness_toyLoss_ref hη α β 0
  have hx : ∀ v : EuclideanSpace ℝ (Fin 3), localX toyTopEigvec (toyRefPoint 0) v = v 0 := by
    intro v
    rw [localX_def]
    simp [PiLp.inner_apply, toyTopEigvec, toyRefPoint, Fin.sum_univ_three]
  have hy : ∀ v : EuclideanSpace ℝ (Fin 3),
      localY (toyLoss η α β) (toyRefPoint 0) v = Real.sqrt β * v 1 := by
    intro v
    rw [localY_def, hgradS]
    simp only [PiLp.inner_apply, toyRefPoint, Fin.sum_univ_three, PiLp.sub_apply,
      vec3_zero, vec3_one, vec3_two, sub_zero, RCLike.inner_apply, conj_trivial]
    ring
  have hsqrtβ_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hη_ne : η ≠ 0 := hη.ne'
  rw [hx, hy, hx, hy]
  ext
  · simp only [reducedStep_fst, weightDecayStep_def, gradient_toyLoss, toyGrad_def,
      PiLp.sub_apply, PiLp.smul_apply, vec3_zero, smul_eq_mul, mul_zero, sub_zero]
    field_simp [hη_ne]
    ring
  · simp only [reducedStep_snd, weightDecayStep_def, gradient_toyLoss, toyGrad_def,
      PiLp.sub_apply, PiLp.smul_apply, vec3_one, smul_eq_mul, mul_zero, sub_zero]
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
    calc Real.sqrt β * ((1 - η * γ) * θ 1 -
          η * (Real.sqrt β / 2 * θ 0 ^ 2 - α / Real.sqrt β))
        = (Real.sqrt β * θ 1) * (1 - η * γ) +
            η * (α * (Real.sqrt β / Real.sqrt β) -
              (Real.sqrt β * Real.sqrt β) * (θ 0 ^ 2 / 2)) := by
          ring
      _ = (Real.sqrt β * θ 1) * (1 - η * γ) + η * (α - β * (θ 0 ^ 2 / 2)) := by
          rw [div_self hsqrtβ_ne, hsq, mul_one]

end

end Papers.arxiv_2605_16622
