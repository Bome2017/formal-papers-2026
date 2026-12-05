module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Kernel-based identification of nonlinear port-Hamiltonian systems", arXiv:2606.12163,
   https://arxiv.org/abs/2606.12163. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12163.Representer
public import Papers.arxiv_2606_12163.Convergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry

/-!
# Illustrative Nonlinear RLC Example, Erratum 5, Structured Variant, and Joint Non-Vacuity

This module formalizes Section 6 and Erratum 5 of Shali and van Waarde (`arXiv:2606.12163`),
together with a joint non-vacuity witness for the main representer theorem and convergence theorem:

1. **Nonlinear RLC circuit (§6)**: the port-Hamiltonian matrices `rlcF`, `rlcG` and stored energy
   `rlcH`, its Fréchet derivative (`hasFDerivAt_rlcH`), `C¹` regularity (`contDiff_rlcH`), exact
   gradient (`gradient_rlcH`), verification of `IsReformulatedPHSystem` and vector-field/output
   formulas (`rlc_isReformulatedPHSystem`), and specialization to `rlcResistor`.
2. **Erratum 5 (positive-exponent Gaussian formula)**: standard-Lean-axioms disproof
   `disproof_posExpGaussianKernel_not_psd` showing `exp (‖x - y‖² / (2σ²))` is never positive
   semidefinite on `ℝⁿ` (`n ≥ 1`, `σ ≠ 0`), and verification `gaussian_kernel_repaired_valid` of
   the repaired Gaussian kernel `exp (-‖x - y‖² / (2σ²))` (strict positive definiteness, `C²`
   smoothness, and uniform boundedness of partial derivative sections).
3. **Structured prior knowledge variant**: `rlcKnownJ`, `rlcKnownG`, pointwise symmetric PSD and
   nonnegativity of `J₀ + modelF φ Q_s` for self-adjoint nonnegative `Q_s`, and the structured
   representer theorem `thm_representer_structured` yielding a symmetric PSD matrix `M_s`.
4. **Joint non-vacuity witness (`N = 2, n = 2`, Gaussian kernels)**: explicit `2`-point Gaussian
   RKHS instance with `PosDef` proofs for `gramG`, `gramF`, and `gramH`, jointly invoking
   `thm_representer_main`, `cor_representer`, `thm_convergence`, `strictly_feasible_initTheta`,
   `bdd_dirDerivKer_gaussianKernel`, and `passive_of_bddBelow_derivBlockOp`
   (`nonvacuity_representer_and_convergence`).
-/

public noncomputable section

namespace Papers.arxiv_2606_12163

open Filter Metric Set
open scoped InnerProductSpace Matrix MatrixOrder Topology

/-! ### 1. Nonlinear RLC Circuit Example (§6) -/

section NonlinearRLC

/-- Reformulated interconnection/dissipation matrix `F(q, φ) = [[0, -1], [1, R(L⁻¹(φ))]]` for
the nonlinear RLC circuit. -/
def rlcF (R L_inv : ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun x ↦ Matrix.of ![![0, -1], ![1, R (L_inv (x.ofLp 1))]]

/-- Definitional unfolding of `rlcF`. -/
theorem rlcF_def (R L_inv : ℝ → ℝ) :
    rlcF R L_inv = fun x ↦ Matrix.of ![![0, -1], ![1, R (L_inv (x.ofLp 1))]] := by
  rfl

/-- Evaluation formula for `rlcF`. -/
@[simp]
theorem rlcF_apply (R L_inv : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rlcF R L_inv x = Matrix.of ![![0, -1], ![1, R (L_inv (x.ofLp 1))]] := by
  rfl

/-- Constant input matrix `G(q, φ) = [[0], [1]]` for the nonlinear RLC circuit. -/
def rlcG : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of ![![0], ![1]]

/-- Definitional unfolding of `rlcG`. -/
theorem rlcG_def :
    rlcG = fun _ : EuclideanSpace ℝ (Fin 2) ↦ Matrix.of ![![0], ![1]] := by
  rfl

/-- Evaluation formula for `rlcG`. -/
@[simp]
theorem rlcG_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rlcG x = Matrix.of ![![0], ![1]] := by
  rfl

/-- Total stored energy `H(q, φ) = q² / (2C) + ∫₀^φ L⁻¹(s) ds` for the nonlinear RLC circuit. -/
def rlcH (C : ℝ) (L_inv : ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ (x.ofLp 0) ^ 2 / (2 * C) + ∫ s in (0 : ℝ)..x.ofLp 1, L_inv s

/-- Definitional unfolding of `rlcH`. -/
theorem rlcH_def (C : ℝ) (L_inv : ℝ → ℝ) :
    rlcH C L_inv = fun x ↦ (x.ofLp 0) ^ 2 / (2 * C) + ∫ s in (0 : ℝ)..x.ofLp 1, L_inv s := by
  rfl

/-- Evaluation formula for `rlcH`. -/
@[simp]
theorem rlcH_apply (C : ℝ) (L_inv : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rlcH C L_inv x = (x.ofLp 0) ^ 2 / (2 * C) + ∫ s in (0 : ℝ)..x.ofLp 1, L_inv s := by
  rfl

private lemma toDual_rlcGrad (C : ℝ) (L_inv : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![x.ofLp 0 / C, L_inv (x.ofLp 1)]) =
      (x.ofLp 0 / C) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        (L_inv (x.ofLp 1)) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 := by
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two]
  simp [smul_eq_mul, mul_comm]

/-- Explicit Fréchet derivative of the RLC circuit Hamiltonian `rlcH C L_inv`. -/
theorem hasFDerivAt_rlcH {C : ℝ} (hC : C ≠ 0) {L_inv : ℝ → ℝ} (hL : Continuous L_inv)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (rlcH C L_inv)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![x.ofLp 0 / C, L_inv (x.ofLp 1)])) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 / (2 * C))
      ((x.ofLp 0 / C) • p₀) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * C)) (x.ofLp 0 / C) (x.ofLp 0) := by
      have hd := (hasDerivAt_pow 2 (x.ofLp 0)).div_const (2 * C)
      convert hd using 1
      norm_num
      field_simp [hC]
    exact hsq.comp_hasFDerivAt x p₀.hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ s in (0 : ℝ)..y.ofLp 1, L_inv s) ((L_inv (x.ofLp 1)) • p₁) x := by
    have hint : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, L_inv s)
        (L_inv (x.ofLp 1)) (x.ofLp 1) :=
      intervalIntegral.integral_hasDerivAt_right (hL.intervalIntegrable 0 (x.ofLp 1))
        (hL.stronglyMeasurableAtFilter _ _) hL.continuousAt
    exact hint.comp_hasFDerivAt x p₁.hasFDerivAt
  rw [rlcH_def, toDual_rlcGrad]
  exact h1.add h2

/-- Exact gradient `∇H(q, φ) = (q / C, L⁻¹(φ))` of the RLC circuit Hamiltonian. -/
theorem gradient_rlcH {C : ℝ} (hC : C ≠ 0) {L_inv : ℝ → ℝ} (hL : Continuous L_inv)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (rlcH C L_inv) x = WithLp.toLp 2 ![x.ofLp 0 / C, L_inv (x.ofLp 1)] := by
  rw [gradient, (hasFDerivAt_rlcH hC hL x).fderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm_apply_apply _

/-- Continuous differentiability (`C¹`) of the RLC circuit Hamiltonian `rlcH C L_inv`. -/
theorem contDiff_rlcH {C : ℝ} (hC : C ≠ 0) {L_inv : ℝ → ℝ} (hL : Continuous L_inv) :
    ContDiff ℝ 1 (rlcH C L_inv) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_rlcH hC hL x).differentiableAt, ?_⟩
  have heq : fderiv ℝ (rlcH C L_inv) = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x.ofLp 0 / C) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        (L_inv (x.ofLp 1)) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 := by
    funext x
    rw [(hasFDerivAt_rlcH hC hL x).fderiv, toDual_rlcGrad]
  rw [heq]
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 / C) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous.div_const C
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ L_inv (x.ofLp 1)) :=
    hL.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous
  exact (h0.smul continuous_const).add (h1.smul continuous_const)

/-- The nonlinear RLC circuit is a reformulated port-Hamiltonian system with the exact dynamics
and port output from Section 6. -/
theorem rlc_isReformulatedPHSystem {C : ℝ} (hC : C ≠ 0) {R L_inv : ℝ → ℝ}
    (hL : Continuous L_inv) (hR : ∀ φ : ℝ, 0 ≤ R (L_inv φ)) :
    IsReformulatedPHSystem (rlcF R L_inv) (rlcH C L_inv) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 1)),
        phReformulatedVectorField (rlcF R L_inv) (rlcH C L_inv) rlcG x v =
          WithLp.toLp 2 ![L_inv (x.ofLp 1),
            -x.ofLp 0 / C - R (L_inv (x.ofLp 1)) * L_inv (x.ofLp 1) + v.ofLp 0]) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        phOutput rlcG (rlcH C L_inv) x = WithLp.toLp 2 ![L_inv (x.ofLp 1)]) := by
  rw [isReformulatedPHSystem_def]
  refine ⟨⟨fun x ↦ (isNonnegMat_iff _).mpr fun z ↦ ?_, contDiff_rlcH hC hL⟩,
    fun x v ↦ ?_, fun x ↦ ?_⟩
  · rw [dotProduct, Fin.sum_univ_two]
    simp only [rlcF_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hval : z 0 * (0 * z 0 + (-1) * z 1) +
        z 1 * (1 * z 0 + R (L_inv (x.ofLp 1)) * z 1) =
        R (L_inv (x.ofLp 1)) * z 1 ^ 2 := by ring
    rw [hval]
    exact mul_nonneg (hR (x.ofLp 1)) (sq_nonneg _)
  · rw [phReformulatedVectorField_def, gradient_rlcH hC hL x]
    ext a
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with rfl | rfl <;>
    · simp only [Fin.isValue, PiLp.add_apply, PiLp.neg_apply, rlcF_apply, rlcG_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  · rw [phOutput_def, gradient_rlcH hC hL x]
    ext a
    fin_cases a
    simp [rlcG_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Nonlinear resistor law `R(i) = 0.1 + i²` from the Section 6 numerical example. -/
def rlcResistor (i : ℝ) : ℝ := (1 / 10 : ℝ) + i ^ 2

/-- Definitional unfolding of `rlcResistor`. -/
theorem rlcResistor_def (i : ℝ) :
    rlcResistor i = (1 / 10 : ℝ) + i ^ 2 := by
  rfl

/-- Evaluation formula for `rlcResistor`. -/
@[simp]
theorem rlcResistor_apply (i : ℝ) :
    rlcResistor i = (1 / 10 : ℝ) + i ^ 2 := by
  rfl

/-- Lower bound `1 / 10 ≤ rlcResistor i`. -/
theorem rlcResistor_ge (i : ℝ) : (1 / 10 : ℝ) ≤ rlcResistor i := by
  rw [rlcResistor_apply]
  linarith [sq_nonneg i]

/-- Nonnegativity of the Section 6 nonlinear resistor `rlcResistor`. -/
theorem rlcResistor_nonneg (i : ℝ) : 0 ≤ rlcResistor i :=
  (by norm_num : (0 : ℝ) ≤ 1 / 10).trans (rlcResistor_ge i)

/-- Specialization of `rlc_isReformulatedPHSystem` to `C = 1` and `rlcResistor`. -/
theorem rlc_resistor_isReformulatedPHSystem {L_inv : ℝ → ℝ} (hL : Continuous L_inv) :
    IsReformulatedPHSystem (rlcF rlcResistor L_inv) (rlcH 1 L_inv) :=
  (rlc_isReformulatedPHSystem one_ne_zero hL fun φ ↦ rlcResistor_nonneg (L_inv φ)).1

end NonlinearRLC

/-! ### 2. Erratum 5: Positive-Exponent Gaussian Formula vs Actual Gaussian Kernel -/

section ErratumFiveGaussian

/-- Positive-exponent Gaussian formula `exp (‖x - y‖² / (2σ²))` printed in Section 6 (which omits
the minus sign in the exponent). -/
def posExpGaussianKernel {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `posExpGaussianKernel`. -/
theorem posExpGaussianKernel_def {n : ℕ} (σ : ℝ) :
    posExpGaussianKernel (n := n) σ = fun x y ↦ Real.exp (‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Evaluation formula for `posExpGaussianKernel`. -/
@[simp]
theorem posExpGaussianKernel_apply {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    posExpGaussianKernel σ x y = Real.exp (‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- **Standard-Lean-axioms disproof (Erratum 5)**: for every dimension `n ≥ 1` and every `σ ≠ 0`,
the positive-exponent formula `posExpGaussianKernel σ` is NOT a positive semidefinite kernel. -/
theorem disproof_posExpGaussianKernel_not_psd {n : ℕ} [NeZero n] {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ RKHS.IsPsdKernel (posExpGaussianKernel (n := n) σ) := by
  intro hpsd
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ 0
  let x : Fin 2 → EuclideanSpace ℝ (Fin n) := ![0, σ • e₀]
  let c : Fin 2 → ℝ := ![1, -1]
  have hnn : 0 ≤ star c ⬝ᵥ RKHS.gramMatrix (posExpGaussianKernel (n := n) σ) x *ᵥ c :=
    ((RKHS.isPsdKernel_iff.mp hpsd).2 2 x).dotProduct_mulVec_nonneg c
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one 0
  have hnorm_sq : ‖σ • e₀‖ ^ 2 = σ ^ 2 := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
  have hfrac : σ ^ 2 / (2 * σ ^ 2) = (1 / 2 : ℝ) := by field_simp [hσ]
  have h00 : posExpGaussianKernel (n := n) σ (x 0) (x 0) = 1 := by
    simp [x]
  have h11 : posExpGaussianKernel (n := n) σ (x 1) (x 1) = 1 := by
    simp [x]
  have h01 : posExpGaussianKernel (n := n) σ (x 0) (x 1) = Real.exp (1 / 2) := by
    simp [x, hnorm_sq, hfrac]
  have h10 : posExpGaussianKernel (n := n) σ (x 1) (x 0) = Real.exp (1 / 2) := by
    simp [x, hnorm_sq, hfrac]
  have hquad : star c ⬝ᵥ RKHS.gramMatrix (posExpGaussianKernel (n := n) σ) x *ᵥ c =
      2 - 2 * Real.exp (1 / 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, RKHS.gramMatrix_apply, star_trivial,
      c, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h00, h11, h01, h10]
    ring
  rw [hquad] at hnn
  have hexp : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- **Repaired Gaussian kernel properties (Erratum 5)**: for `σ > 0`, the negative-exponent
Gaussian kernel `k(x, y) = exp (-‖x - y‖² / (2σ²))` (`RKHS.gaussianKernel (√2 * σ)`) is strictly
positive definite (giving `PosDef` Gram matrices on injective samples), lifts to a positive
semidefinite operator-valued kernel, is `C²`, and has uniformly bounded partial derivative kernel
sections and bounded Hamiltonian representers. -/
theorem gaussian_kernel_repaired_valid {n : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    let E := EuclideanSpace ℝ (Fin n)
    let k := RKHS.gaussianKernel (E := E) (Real.sqrt 2 * σ)
    (∀ x y : E, k x y = Real.exp (-(‖x - y‖ ^ 2 / (2 * σ ^ 2)))) ∧
    RKHS.IsStrictPdKernel k ∧
    (∀ {N : ℕ} (x : Fin N → E), Function.Injective x → (RKHS.gramMatrix k x).PosDef) ∧
    (RKHS.toOpKernel k).PosSemidef ∧
    ContDiff ℝ 2 (fun p : E × E ↦ k p.1 p.2) ∧
    (∀ [Fact (RKHS.toOpKernel k).PosSemidef],
      let ℋ := RKHS.OfKernel (RKHS.toOpKernel k)
      ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel ℋ p.1 p.2 1) ∧
      (∀ (y z : E) (a : Fin n),
        |RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin n) ℝ a) z| ≤
          Real.sqrt 2 / |σ|) ∧
      (∀ {N : ℕ} (x : Fin N → E) (c : Fin N × Fin n → ℝ),
        BddBelow (Set.range (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c)))) ∧
        BddAbove (Set.range (⇑(derivBlockOp ℋ x (WithLp.toLp 2 c)))))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let k := RKHS.gaussianKernel (E := E) (Real.sqrt 2 * σ)
  have hbw_pos : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hbw_sq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hform (x y : E) : k x y = Real.exp (-(‖x - y‖ ^ 2 / (2 * σ ^ 2))) := by
    dsimp only [k]
    rw [RKHS.gaussianKernel_def, hbw_sq]
    congr 1
    ring
  have hpd : RKHS.IsStrictPdKernel k := RKHS.isStrictPdKernel_gaussianKernel hbw_pos
  have hpsd_op : (RKHS.toOpKernel k).PosSemidef :=
    (RKHS.isPsdKernel_gaussianKernel (Real.sqrt 2 * σ)).posSemidef_toOpKernel
  have hcd : ContDiff ℝ 2 (fun p : E × E ↦ k p.1 p.2) := by
    have heq : (fun p : E × E ↦ k p.1 p.2) =
        fun p : E × E ↦ Real.exp (-(1 / (2 * σ ^ 2)) * ⟪p.1 - p.2, p.1 - p.2⟫_ℝ) := by
      ext p
      rw [hform, real_inner_self_eq_norm_sq]
      congr 1
      ring
    rw [heq]
    have hsub : ContDiff ℝ 2 (fun p : E × E ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
    exact Real.contDiff_exp.comp (contDiff_const.mul (hsub.inner ℝ hsub))
  refine ⟨hform, hpd, fun _ hx ↦ hpd.posDef_gramMatrix hx, hpsd_op, hcd, ?_⟩
  intro _
  obtain ⟨hcd', _, hbound, hrep_bdd⟩ := bdd_dirDerivKer_gaussianKernel (n := n) hσ.ne'
  exact ⟨hcd', hbound, hrep_bdd⟩

end ErratumFiveGaussian

/-! ### 3. Structured Prior Knowledge Variant (L957-968) -/

section StructuredVariant

/-- Known skew-symmetric interconnection matrix `[[0, 1], [-1, 0]]` in the structured variant of
Section 6. -/
def rlcKnownJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Definitional unfolding of `rlcKnownJ`. -/
theorem rlcKnownJ_def :
    rlcKnownJ = Matrix.of ![![0, 1], ![-1, 0]] := by
  rfl

/-- Known input vector `rlcKnownG = [0, 1]ᵀ` in the structured variant of Section 6. -/
def rlcKnownG : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `rlcKnownG`. -/
theorem rlcKnownG_def :
    rlcKnownG = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rfl

/-- `rlcKnownJ` is skew-symmetric. -/
theorem isSkewSymmMat_rlcKnownJ : IsSkewSymmMat rlcKnownJ := by
  rw [isSkewSymmMat_iff, rlcKnownJ_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For any self-adjoint nonnegative operator `Q_s`, the feature model `modelF φ Q_s z` is
pointwise symmetric positive semidefinite. -/
theorem posSemidef_modelF_of_isSelfAdjoint {n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    {Q_s : W →L[ℝ] W} (hQ_sa : IsSelfAdjoint Q_s) (hQ_nn : Q_s.IsNonnegOp)
    (z : EuclideanSpace ℝ (Fin n)) :
    (modelF φ Q_s z).PosSemidef := by
  have hHerm : (modelF φ Q_s z).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, modelF_def, ← clmToMat_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, hQ_sa.adjoint_eq]
    rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial, modelF_dotProduct_mulVec]
  exact (ContinuousLinearMap.isNonnegOp_iff Q_s).mp hQ_nn _

/-- Adding a skew-symmetric matrix `J₀` to a nonnegative matrix yields a pointwise nonnegative
matrix. -/
theorem isNonnegMat_skew_add_of_isNonnegMat {n : ℕ}
    {J₀ M : Matrix (Fin n) (Fin n) ℝ} (hJ₀ : IsSkewSymmMat J₀) (hM : IsNonnegMat M) :
    IsNonnegMat (J₀ + M) := by
  rw [isNonnegMat_iff]
  intro v
  have hJtr : v ⬝ᵥ (J₀ *ᵥ v) = 0 := by
    have htr : v ⬝ᵥ (J₀ᵀ *ᵥ v) = v ⬝ᵥ (J₀ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact dotProduct_comm _ _
    rw [(isSkewSymmMat_iff J₀).mp hJ₀, Matrix.neg_mulVec, dotProduct_neg] at htr
    linarith
  rw [Matrix.add_mulVec, dotProduct_add, hJtr, zero_add]
  exact (isNonnegMat_iff M).mp hM v

private def structPhiBlockFamily {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) : Fin N × Fin n → ℝ →L[ℝ] W :=
  fun ia ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (φ (x ia.1) (EuclideanSpace.basisFun (Fin n) ℝ ia.2))

private lemma featureBlockOp_structPhiBlockFamily {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.featureBlockOp (structPhiBlockFamily φ x) = phiBlockOp φ x := by
  ext c
  rw [ContinuousLinearMap.featureBlockOp_apply, phiBlockOp_apply]
  refine Finset.sum_congr rfl fun ia _ ↦ ?_
  simp [structPhiBlockFamily]

private lemma starProjection_struct_comp_feature {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    (LinearMap.range
      (ContinuousLinearMap.featureBlockOp
        (structPhiBlockFamily φ x)).toLinearMap).starProjection ∘L φ (x i) =
      φ (x i) := by
  classical
  ext v
  refine Submodule.starProjection_eq_self_iff.mpr ?_
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : v = ∑ a : Fin n, v.ofLp a • e a := by
    calc
      v = ∑ a : Fin n, ⟪e a, v⟫_ℝ • e a := (e.sum_repr' v).symm
      _ = ∑ a : Fin n, v.ofLp a • e a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [real_inner_comm, EuclideanSpace.inner_basisFun_real (Fin n) v a]
  let c : EuclideanSpace ℝ (Fin N × Fin n) :=
    WithLp.toLp 2 fun jb : Fin N × Fin n ↦ if jb.1 = i then v.ofLp jb.2 else 0
  refine ⟨c, ?_⟩
  change ContinuousLinearMap.featureBlockOp (structPhiBlockFamily φ x) c = φ (x i) v
  rw [featureBlockOp_structPhiBlockFamily, phiBlockOp_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [c, ite_true]
    conv_rhs => rw [hv, map_sum]
    simp only [map_smul, e]
  · intro j _ hj; simp [c, hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma modelF_projOp_eq {N n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (Q : W →L[ℝ] W) (i : Fin N) :
    modelF φ (ContinuousLinearMap.projOp (structPhiBlockFamily φ x) Q) (x i) =
      modelF φ Q (x i) := by
  rw [modelF_def, modelF_def]
  congr 1
  let P :=
    (LinearMap.range
      (ContinuousLinearMap.featureBlockOp
        (structPhiBlockFamily φ x)).toLinearMap).starProjection
  have hR : P ∘L φ (x i) = φ (x i) := starProjection_struct_comp_feature φ x i
  have hL : (φ (x i)).adjoint ∘L P = (φ (x i)).adjoint := by
    have hadj := congrArg ContinuousLinearMap.adjoint hR
    rw [ContinuousLinearMap.adjoint_comp, (isSelfAdjoint_starProjection _).adjoint_eq] at hadj
    exact hadj
  calc
    (φ (x i)).adjoint ∘L ((ContinuousLinearMap.projOp (structPhiBlockFamily φ x) Q) ∘L φ (x i))
        = ((φ (x i)).adjoint ∘L P) ∘L Q ∘L (P ∘L φ (x i)) := by
          rw [ContinuousLinearMap.projOp_def]; simp only [ContinuousLinearMap.comp_assoc, P]
    _ = (φ (x i)).adjoint.comp (Q.comp (φ (x i))) := by rw [hL, hR]

private lemma isSelfAdjoint_projOp {W V I : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype I]
    (φ : I → V →L[ℝ] W) {Q : W →L[ℝ] W} (hQ : IsSelfAdjoint Q) :
    IsSelfAdjoint (ContinuousLinearMap.projOp φ Q) := by
  let P := (LinearMap.range (ContinuousLinearMap.featureBlockOp φ).toLinearMap).starProjection
  rw [ContinuousLinearMap.projOp_def, ContinuousLinearMap.isSelfAdjoint_iff',
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    (isSelfAdjoint_starProjection _).adjoint_eq, hQ.adjoint_eq]
  rfl

private lemma struct_hilbertSchmidtNorm_subtypeL {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (S : Submodule ℝ W) [CompleteSpace S] (T : S →L[ℝ] S) :
    (S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto).hilbertSchmidtNorm =
      T.hilbertSchmidtNorm := by
  refine ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry S.subtypeL
    (fun _ ↦ rfl) T S.orthogonalProjectionOnto fun _ ↦ ?_
  rw [Submodule.adjoint_orthogonalProjectionOnto]
  rfl

private lemma struct_continuous_hsNorm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Continuous (fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := (stdOrthonormalBasis ℝ E).toHilbertBasis
  have hfn : (fun T : E →L[ℝ] E ↦ T.hilbertSchmidtNorm) =
      fun T : E →L[ℝ] E ↦ √(∑ i : Fin (Module.finrank ℝ E), ‖T (b i)‖ ^ 2) := by
    ext T
    have hT : T.IsHilbertSchmidt :=
      ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T
    rw [← Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg T),
      ← hT.tsum_norm_sq_apply b, tsum_fintype]
  rw [hfn]
  fun_prop

/-- **Structured representer theorem (Section 6)**: when the skew-symmetric part `J₀` and the
input map `G₀` are fixed and `Q_s` is restricted to self-adjoint nonnegative Hilbert–Schmidt
operators, the regularized identification problem attains a minimizer `(Q_s, H)` where `Q_s`
factors through `phiBlockOp φ x` with a *symmetric* positive semidefinite matrix `M_s` and
`H` factors through `derivBlockOp ℋ x`. -/
theorem thm_representer_structured {N n : ℕ} {W ℋ : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    [RKHS ℝ ℋ (EuclideanSpace ℝ (Fin n)) ℝ]
    (hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      RKHS.kernel ℋ p.1 p.2 1))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] W)
    {J₀ : Matrix (Fin n) (Fin n) ℝ} (hJ₀ : IsSkewSymmMat J₀)
    (G₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x xDot : Fin N → EuclideanSpace ℝ (Fin n)) (u : Fin N → ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (Q_s : W →L[ℝ] W) (H : ℋ)
      (M_s : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (c : Fin N × Fin n → ℝ),
      Q_s.IsHilbertSchmidt ∧ IsSelfAdjoint Q_s ∧ Q_s.IsNonnegOp ∧
      IsMinOn
        (fun t : (W →L[ℝ] W) × ℋ ↦
          dataMisfit x xDot u (fun z ↦ J₀ + modelF φ t.1 z) (⇑t.2) G₀ +
            α * t.1.hilbertSchmidtNorm ^ 2 + β * ‖t.2‖ ^ 2)
        ({Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ IsSelfAdjoint Q ∧ Q.IsNonnegOp} ×ˢ Set.univ)
        (Q_s, H) ∧
      Q_s = phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M_s ∘L (phiBlockOp φ x).adjoint ∧
      Q_s = (∑ i : Fin N, ∑ j : Fin N,
        φ (x i) ∘L Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.of fun a b : Fin n ↦ M_s (i, a) (j, b)) ∘L (φ (x j)).adjoint) ∧
      M_s.PosSemidef ∧
      H = derivBlockOp ℋ x (WithLp.toLp 2 c) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        modelF φ Q_s y =
          ∑ i : Fin N, ∑ j : Fin N,
            featureKer φ y (x i) * Matrix.of (fun a b : Fin n ↦ M_s (i, a) (j, b)) *
              (featureKer φ y (x j))ᵀ) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), (modelF φ Q_s y).PosSemidef) ∧
      IsReformulatedPHSystem (fun y ↦ J₀ + modelF φ Q_s y) (⇑H) := by
  let φb := structPhiBlockFamily φ x
  have hΦ_eq : ContinuousLinearMap.featureBlockOp φb = phiBlockOp φ x :=
    featureBlockOp_structPhiBlockFamily φ x
  let S := LinearMap.range (ContinuousLinearMap.featureBlockOp φb).toLinearMap
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin N × Fin n)) := inferInstance
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.of_surjective
      (ContinuousLinearMap.featureBlockOp φb).toLinearMap.rangeRestrict fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : ProperSpace S := FiniteDimensional.proper ℝ S
  let U_H := RKHS.derivSampleSubspace ℋ hk x
  have : ProperSpace U_H := FiniteDimensional.proper ℝ U_H
  let embed : (S →L[ℝ] S) → (W →L[ℝ] W) := fun T ↦
    S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto
  have hembed_hs (T : S →L[ℝ] S) : (embed T).IsHilbertSchmidt :=
    ((ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional T).comp_right _).comp_left _
  have hembed_norm (T : S →L[ℝ] S) : (embed T).hilbertSchmidtNorm = T.hilbertSchmidtNorm :=
    struct_hilbertSchmidtNorm_subtypeL S T
  have hembed_nn (T : S →L[ℝ] S) (hT : T.IsNonnegOp) : (embed T).IsNonnegOp := by
    have hadj : S.orthogonalProjectionOnto.adjoint = S.subtypeL :=
      Submodule.adjoint_orthogonalProjectionOnto S
    change (S.subtypeL ∘L T ∘L S.orthogonalProjectionOnto).IsNonnegOp
    rw [← hadj]; exact hT.comp_adjoint_left S.orthogonalProjectionOnto
  have hembed_sa (T : S →L[ℝ] S) (hT : IsSelfAdjoint T) : IsSelfAdjoint (embed T) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp only [embed]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      Submodule.adjoint_orthogonalProjectionOnto, Submodule.adjoint_subtypeL, hT.adjoint_eq]
    rfl
  have hproj_embed (T : S →L[ℝ] S) : ContinuousLinearMap.projOp φb (embed T) = embed T := by
    ext w
    rw [ContinuousLinearMap.projOp_apply]
    change S.starProjection (T (S.orthogonalProjectionOnto (S.starProjection w)) : W) =
      (T (S.orthogonalProjectionOnto w) : W)
    rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)]
    congr 2; ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S w)
  let cost : (W →L[ℝ] W) × ℋ → ℝ := fun t ↦
    dataMisfit x xDot u (fun z ↦ J₀ + modelF φ t.1 z) (⇑t.2) G₀ +
      α * t.1.hilbertSchmidtNorm ^ 2 + β * ‖t.2‖ ^ 2
  let cost₀ : (S →L[ℝ] S) × U_H → ℝ := fun p ↦ cost (embed p.1, (p.2 : ℋ))
  have hembed_cont : Continuous embed :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hcost₀_cont : Continuous cost₀ := by
    have hmat_cont : Continuous fun T : S →L[ℝ] S ↦
        fun i : Fin N ↦ J₀ + modelF φ (embed T) (x i) := by
      refine continuous_pi fun i ↦ continuous_const.add (continuous_matrix fun a b ↦ ?_)
      simp_rw [modelF_apply]
      exact (((ContinuousLinearMap.apply ℝ W
        (φ (x i) (EuclideanSpace.basisFun (Fin n) ℝ b))).continuous).comp
          hembed_cont).inner continuous_const
    have hgrad_cont : Continuous fun H : U_H ↦ fun i ↦ gradient (⇑(H : ℋ)) (x i) := by
      refine continuous_pi fun i ↦ ?_
      have heq : (fun H : U_H ↦ gradient (⇑(H : ℋ)) (x i)) =
          fun H : U_H ↦ WithLp.toLp 2 fun a ↦
            ⟪(H : ℋ), RKHS.dirDerivKer ℋ (x i) (EuclideanSpace.basisFun (Fin n) ℝ a)⟫_ℝ := by
        ext H a; exact gradient_rkhs_apply hk (H : ℋ) (x i) a
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun a ↦ continuous_subtype_val.inner continuous_const)
    have hterm_cont (i : Fin N) : Continuous fun p : (S →L[ℝ] S) × U_H ↦
        ‖xDot i + Matrix.toEuclideanLin (J₀ + modelF φ (embed p.1) (x i))
          (gradient (⇑(p.2 : ℋ)) (x i)) - u i • G₀ (x i)‖ ^ 2 := by
      have hlin_cont : Continuous fun p : (S →L[ℝ] S) × U_H ↦
          Matrix.toEuclideanLin (J₀ + modelF φ (embed p.1) (x i))
            (gradient (⇑(p.2 : ℋ)) (x i)) := by
        have heq : (fun p : (S →L[ℝ] S) × U_H ↦
            Matrix.toEuclideanLin (J₀ + modelF φ (embed p.1) (x i))
              (gradient (⇑(p.2 : ℋ)) (x i))) =
            fun p ↦ WithLp.toLp 2 fun a ↦ ∑ b : Fin n,
              (J₀ + modelF φ (embed p.1) (x i)) a b *
                ⟪EuclideanSpace.basisFun (Fin n) ℝ b, gradient (⇑(p.2 : ℋ)) (x i)⟫_ℝ := by
          ext p a
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
        rw [heq]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦
          continuous_finsetSum Finset.univ fun b _ ↦ ?_)
        have h1 : Continuous fun p : (S →L[ℝ] S) × U_H ↦
            (J₀ + modelF φ (embed p.1) (x i)) a b :=
          (continuous_apply b).comp ((continuous_apply a).comp
            ((continuous_apply i).comp (hmat_cont.comp continuous_fst)))
        have h2 : Continuous fun p : (S →L[ℝ] S) × U_H ↦
            ⟪EuclideanSpace.basisFun (Fin n) ℝ b, gradient (⇑(p.2 : ℋ)) (x i)⟫_ℝ :=
          (continuous_const (y := EuclideanSpace.basisFun (Fin n) ℝ b)).inner
            ((continuous_apply i).comp (hgrad_cont.comp continuous_snd))
        exact h1.mul h2
      exact (((continuous_const.add hlin_cont).sub continuous_const).norm).pow 2
    have hmis_cont : Continuous fun p : (S →L[ℝ] S) × U_H ↦
        dataMisfit x xDot u (fun z ↦ J₀ + modelF φ (embed p.1) z) (⇑(p.2 : ℋ)) G₀ := by
      simp_rw [dataMisfit_def]
      exact continuous_finsetSum Finset.univ fun i _ ↦ hterm_cont i
    have hnormT : Continuous fun p : (S →L[ℝ] S) × U_H ↦
        α * (embed p.1).hilbertSchmidtNorm ^ 2 := by
      simp_rw [hembed_norm]
      exact continuous_const.mul ((struct_continuous_hsNorm.comp continuous_fst).pow 2)
    have hnormH : Continuous fun p : (S →L[ℝ] S) × U_H ↦ β * ‖(p.2 : ℋ)‖ ^ 2 := by
      fun_prop
    exact (hmis_cont.add hnormT).add hnormH
  let Kset : Set (S →L[ℝ] S) := {T : S →L[ℝ] S | IsSelfAdjoint T ∧ T.IsNonnegOp}
  have hK_closed : IsClosed Kset := by
    have hK_eq : Kset = (⋂ u : S, ⋂ v : S, {T : S →L[ℝ] S | ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ}) ∩
        (⋂ s : S, {T : S →L[ℝ] S | 0 ≤ ⟪T s, s⟫_ℝ}) := by
      ext T
      simp only [Kset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        ContinuousLinearMap.isNonnegOp_iff]
      refine and_congr_left' ⟨fun hsa u v ↦ ?_, fun hsym ↦ ?_⟩
      · rw [← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq]
      · rw [ContinuousLinearMap.isSelfAdjoint_iff']
        refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, hsym u v]
    rw [hK_eq]
    refine (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_eq ?_ ?_).inter
      (isClosed_iInter fun s ↦ isClosed_le continuous_const
        (((ContinuousLinearMap.apply ℝ S s).continuous).inner continuous_const))
    · exact continuous_const.inner ((ContinuousLinearMap.apply ℝ S v).continuous)
    · exact ((ContinuousLinearMap.apply ℝ S u).continuous).inner continuous_const
  let c₀ : ℝ := cost₀ (0, 0)
  let B : Set ((S →L[ℝ] S) × U_H) :=
    (Kset ∩ Metric.closedBall 0 √(c₀ / α)) ×ˢ Metric.closedBall 0 √(c₀ / β)
  have : FiniteDimensional ℝ (S →L[ℝ] S) := inferInstance
  have : ProperSpace (S →L[ℝ] S) := FiniteDimensional.proper ℝ (S →L[ℝ] S)
  have hB_compact : IsCompact B :=
    ((isCompact_closedBall (0 : S →L[ℝ] S) √(c₀ / α)).inter_left hK_closed).prod
      (isCompact_closedBall (0 : U_H) √(c₀ / β))
  have h0_mem : ((0 : S →L[ℝ] S), (0 : U_H)) ∈ B :=
    ⟨⟨⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr (map_zero _),
        ContinuousLinearMap.IsNonnegOp.zero⟩,
      Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩,
      Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩
  obtain ⟨⟨T_star, H_star⟩, hstar_mem, hstar_min⟩ :=
    hB_compact.exists_isMinOn ⟨_, h0_mem⟩ hcost₀_cont.continuousOn
  have hmin_all : IsMinOn cost
      ({Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ IsSelfAdjoint Q ∧ Q.IsNonnegOp} ×ˢ Set.univ)
      (embed T_star, (H_star : ℋ)) := by
    rintro ⟨Q, H⟩ ⟨⟨hQ_hs, hQ_sa, hQ_nn⟩, _⟩
    let Qbar := ContinuousLinearMap.projOp φb Q
    let Tbar : S →L[ℝ] S := S.orthogonalProjectionOnto ∘L Q ∘L S.subtypeL
    have hTbar_sa : IsSelfAdjoint Tbar := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff']
      dsimp only [Tbar]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto, hQ_sa.adjoint_eq]
      rfl
    have hTbar_nn : Tbar.IsNonnegOp := by
      have hadj : S.subtypeL.adjoint = S.orthogonalProjectionOnto := Submodule.adjoint_subtypeL S
      change Tbar.IsNonnegOp; dsimp only [Tbar]; rw [← hadj]
      exact hQ_nn.comp_adjoint_left S.subtypeL
    have hembed_Tbar : embed Tbar = Qbar := by
      ext w
      dsimp only [embed, Tbar, Qbar, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.projOp_apply]
      simp only [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply, S]
    obtain ⟨c', hc'_match, hc'_norm⟩ := lem_representer_H hk x H
    let Hbar : U_H := ⟨derivBlockOp ℋ x (WithLp.toLp 2 c'),
      (mem_derivSampleSubspace_iff_exists_derivBlockOp ℋ hk x _).mpr ⟨c', rfl⟩⟩
    have hcost_bar_le : cost₀ (Tbar, Hbar) ≤ cost (Q, H) := by
      dsimp only [cost₀, cost]
      rw [hembed_Tbar]
      have hmis : dataMisfit x xDot u (fun z ↦ J₀ + modelF φ Qbar z) (⇑(Hbar : ℋ)) G₀ =
          dataMisfit x xDot u (fun z ↦ J₀ + modelF φ Q z) (⇑H) G₀ := by
        rw [dataMisfit_def, dataMisfit_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [modelF_projOp_eq φ x Q i, hc'_match i]
      have hQ_norm_sq : Qbar.hilbertSchmidtNorm ^ 2 ≤ Q.hilbertSchmidtNorm ^ 2 :=
        pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (ContinuousLinearMap.hilbertSchmidtNorm_projOp_le φb hQ_hs) 2
      have hH_norm_sq : ‖(Hbar : ℋ)‖ ^ 2 ≤ ‖H‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc'_norm 2
      rw [hmis]
      linarith [mul_le_mul_of_nonneg_left hQ_norm_sq hα.le,
        mul_le_mul_of_nonneg_left hH_norm_sq hβ.le]
    have hstar_le_bar : cost₀ (T_star, H_star) ≤ cost₀ (Tbar, Hbar) := by
      by_cases hle : cost₀ (Tbar, Hbar) ≤ c₀
      · have hmis_nn : 0 ≤ dataMisfit x xDot u (fun z ↦ J₀ + modelF φ (embed Tbar) z)
            (⇑(Hbar : ℋ)) G₀ := dataMisfit_nonneg _ _ _ _ _ _
        have hT_hs := ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional Tbar
        have hT_norm_le := Tbar.norm_le_hilbertSchmidtNorm
          (stdOrthonormalBasis ℝ S).toHilbertBasis (hT_hs.hilbertSchmidtEnergy_ne_top _)
        have hT_sq : α * ‖Tbar‖ ^ 2 ≤ c₀ := by
          have h1 : ‖Tbar‖ ^ 2 ≤ (embed Tbar).hilbertSchmidtNorm ^ 2 := by
            rw [hembed_norm]; exact pow_le_pow_left₀ (norm_nonneg _) hT_norm_le 2
          have h2 : α * (embed Tbar).hilbertSchmidtNorm ^ 2 ≤ cost₀ (Tbar, Hbar) := by
            dsimp only [cost₀, cost]
            linarith [mul_nonneg hβ.le (sq_nonneg ‖(Hbar : ℋ)‖)]
          nlinarith [hα]
        have hH_sq : β * ‖Hbar‖ ^ 2 ≤ c₀ := by
          dsimp only [cost₀, cost] at hle; change β * ‖(Hbar : ℋ)‖ ^ 2 ≤ c₀
          have hmis_nn' : 0 ≤ dataMisfit x xDot u (fun z ↦ J₀ + modelF φ (embed Tbar) z)
              (⇑(Hbar : ℋ)) G₀ := hmis_nn
          linarith [mul_nonneg hα.le (sq_nonneg (embed Tbar).hilbertSchmidtNorm)]
        have hTbar_ball : Tbar ∈ Metric.closedBall (0 : S →L[ℝ] S) √(c₀ / α) :=
          (mem_closedBall_zero_iff (a := Tbar) (r := √(c₀ / α))).mpr
            (Real.le_sqrt_of_sq_le ((le_div_iff₀' hα).mpr hT_sq))
        have hHbar_ball : Hbar ∈ Metric.closedBall (0 : U_H) √(c₀ / β) :=
          (mem_closedBall_zero_iff (a := Hbar) (r := √(c₀ / β))).mpr
            (Real.le_sqrt_of_sq_le ((le_div_iff₀' hβ).mpr hH_sq))
        exact hstar_min (Set.mk_mem_prod ⟨⟨hTbar_sa, hTbar_nn⟩, hTbar_ball⟩ hHbar_ball)
      · exact (hstar_min h0_mem).trans (lt_of_not_ge hle).le
    exact hstar_le_bar.trans hcost_bar_le
  obtain ⟨Mop, hMop_eq, hMop_nn⟩ :=
    ContinuousLinearMap.exists_projOp_eq_featureBlockOp φb (embed T_star)
  rw [hproj_embed T_star, hΦ_eq] at hMop_eq
  have hMop_nn' : Mop.IsNonnegOp := hMop_nn (hembed_nn T_star hstar_mem.1.1.2)
  let Mop_sym : EuclideanSpace ℝ (Fin N × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin n) :=
    (1 / 2 : ℝ) • (Mop + Mop.adjoint)
  have hQ_sa : IsSelfAdjoint (embed T_star) := hembed_sa T_star hstar_mem.1.1.1
  have hQ_eq_sym : embed T_star = phiBlockOp φ x ∘L Mop_sym ∘L (phiBlockOp φ x).adjoint := by
    have hadj_eq : phiBlockOp φ x ∘L Mop.adjoint ∘L (phiBlockOp φ x).adjoint = embed T_star := by
      have h := congrArg ContinuousLinearMap.adjoint hMop_eq
      rw [hQ_sa.adjoint_eq] at h
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_assoc] using h.symm
    dsimp only [Mop_sym]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ← hMop_eq, hadj_eq,
      ← two_smul ℝ (embed T_star), smul_smul]
    norm_num
  let M_s : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Mop_sym
  have hM_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) M_s = Mop_sym :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply Mop_sym
  have hM_sym_sa : IsSelfAdjoint Mop_sym := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    dsimp only [Mop_sym]
    rw [map_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  have hM_sym_nn : Mop_sym.IsNonnegOp :=
    (hMop_nn'.add hMop_nn'.adjoint).smul (by norm_num)
  have hM_psd : M_s.PosSemidef := by
    have hHerm : M_s.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext ia jb
      let e := EuclideanSpace.basisFun (Fin N × Fin n) ℝ
      have h_entry (p q : Fin N × Fin n) : ⟪Mop_sym (e q), e p⟫_ℝ = M_s p q := by
        rw [← hM_clm, EuclideanSpace.inner_basisFun_real (Fin N × Fin n) _ p,
          Matrix.ofLp_toEuclideanCLM]
        simp [e, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, PiLp.single_apply]
      rw [Matrix.transpose_apply, ← h_entry jb ia, ← h_entry ia jb,
        ← ContinuousLinearMap.adjoint_inner_right, hM_sym_sa.adjoint_eq, real_inner_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    rw [star_trivial]
    exact (isNonnegMat_iff M_s).mp
      ((isNonnegMat_iff_toEuclideanCLM_isNonnegOp M_s).mpr (hM_clm ▸ hM_sym_nn)) v
  have hQ_eq : embed T_star =
      phiBlockOp φ x ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M_s ∘L (phiBlockOp φ x).adjoint := by
    rw [hQ_eq_sym, hM_clm]
  obtain ⟨c, hc⟩ :=
    (mem_derivSampleSubspace_iff_exists_derivBlockOp ℋ hk x (H_star : ℋ)).mp H_star.2
  have hQ_nn_star : (embed T_star).IsNonnegOp := hembed_nn T_star hstar_mem.1.1.2
  refine ⟨embed T_star, (H_star : ℋ), M_s, c, hembed_hs T_star, hQ_sa, hQ_nn_star, hmin_all,
    hQ_eq, ?_, hM_psd, hc, fun y ↦ ?_,
    fun y ↦ posSemidef_modelF_of_isSelfAdjoint φ hQ_sa hQ_nn_star y, ?_⟩
  · rw [hQ_eq, phiBlockOp_comp_toEuclideanCLM_eq_sum]
  · rw [hQ_eq, modelF_phiBlockOp_eq]
  · rw [isReformulatedPHSystem_def]
    refine ⟨fun y ↦ isNonnegMat_skew_add_of_isNonnegMat hJ₀ (modelF_isNonnegMat φ hQ_nn_star y),
      RKHS.contDiff_one_rkhs hk (H_star : ℋ)⟩

end StructuredVariant

/-! ### 4. Joint Non-Vacuity Witnesses (`N = 2, n = 2`, Gaussian Kernels) -/

section JointNonVacuity

private def e2 (a : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ a

/-- Bandwidth-`1` Gaussian scalar kernel `k(z, w) = exp (-‖z - w‖² / 2)` on `ℝ²`. -/
def kGaussTwo (z w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2 * 1) z w

/-- Definitional unfolding of `kGaussTwo`. -/
theorem kGaussTwo_def (z w : EuclideanSpace ℝ (Fin 2)) :
    kGaussTwo z w =
      RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2 * 1) z w := by
  rfl

/-- Exponential formula for `kGaussTwo`. -/
theorem kGaussTwo_eq (z w : EuclideanSpace ℝ (Fin 2)) :
    kGaussTwo z w = Real.exp (-(1 / 2 : ℝ) * ‖z - w‖ ^ 2) := by
  rw [kGaussTwo_def, RKHS.gaussianKernel_def, mul_one, Real.sq_sqrt (by norm_num)]

/-- Operator-lifted `kGaussTwo` is positive semidefinite. -/
theorem kGaussTwo_posSemidef : (RKHS.toOpKernel kGaussTwo).PosSemidef :=
  (RKHS.isPsdKernel_gaussianKernel (E := EuclideanSpace ℝ (Fin 2))
    (Real.sqrt 2 * 1)).posSemidef_toOpKernel

/-- Bandwidth-`1` Gaussian matrix-valued kernel `k(z, w) I₂` on `ℝ²`. -/
def kGaussOpTwo :
    Matrix (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Matrix.of fun z w ↦ kGaussTwo z w • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `kGaussOpTwo`. -/
theorem kGaussOpTwo_def :
    kGaussOpTwo = Matrix.of fun z w : EuclideanSpace ℝ (Fin 2) ↦
      kGaussTwo z w • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rfl

/-- Evaluation formula for `kGaussOpTwo`. -/
@[simp]
theorem kGaussOpTwo_apply (z w : EuclideanSpace ℝ (Fin 2)) :
    kGaussOpTwo z w = kGaussTwo z w • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rfl

/-- `kGaussOpTwo` is a positive semidefinite operator-valued kernel. -/
theorem kGaussOpTwo_posSemidef : kGaussOpTwo.PosSemidef := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hpsd_s := RKHS.isPsdKernel_gaussianKernel (E := E) (Real.sqrt 2 * 1)
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext z w
    simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_id, kGaussTwo_def, RKHS.gaussianKernel_symm]
  · let S : Finset E := vv.support
    let z : S → E := Subtype.val
    have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪kGaussOpTwo x' x w, w'⟫_ℝ) =
        ∑ a : Fin 2, (fun i : S ↦ (vv i.1).ofLp a) ⬝ᵥ
          (RKHS.gramMatrix kGaussTwo z *ᵥ fun i : S ↦ (vv i.1).ofLp a) := by
      simp only [Finsupp.sum, kGaussOpTwo_apply, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left]
      rw [← Finset.sum_coe_sort vv.support]
      simp_rw [← Finset.sum_coe_sort vv.support]
      have hfin (i j : S) : kGaussTwo j.1 i.1 * ⟪vv i.1, vv j.1⟫_ℝ =
          ∑ a : Fin 2, kGaussTwo j.1 i.1 * ((vv i.1).ofLp a * (vv j.1).ofLp a) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_two]
        ring
      simp_rw [hfin]
      calc
        ∑ i : S, ∑ j : S, ∑ a : Fin 2,
            kGaussTwo j.1 i.1 * ((vv i.1).ofLp a * (vv j.1).ofLp a)
          = ∑ i : S, ∑ a : Fin 2, ∑ j : S,
              kGaussTwo j.1 i.1 * ((vv i.1).ofLp a * (vv j.1).ofLp a) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin 2, ∑ i : S, ∑ j : S,
              kGaussTwo j.1 i.1 * ((vv i.1).ofLp a * (vv j.1).ofLp a) :=
            Finset.sum_comm
        _ = ∑ a : Fin 2, (fun i : S ↦ (vv i.1).ofLp a) ⬝ᵥ
              (RKHS.gramMatrix kGaussTwo z *ᵥ fun i : S ↦ (vv i.1).ofLp a) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, Finset.mul_sum, z]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [kGaussTwo_def, RKHS.gaussianKernel_symm, ← kGaussTwo_def]
            ring
    have hpsd_k : (RKHS.gramMatrix kGaussTwo z).PosSemidef := by
      rw [show kGaussTwo = RKHS.gaussianKernel (E := E) (Real.sqrt 2 * 1) from rfl]
      exact hpsd_s.posSemidef_gramMatrix z
    rw [RCLike.re_to_real, hsum]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    have hnn := hpsd_k.dotProduct_mulVec_nonneg (fun i : S ↦ (vv i.1).ofLp a)
    rwa [star_trivial] at hnn

local instance instFactKGaussTwo : Fact (RKHS.toOpKernel kGaussTwo).PosSemidef :=
  ⟨kGaussTwo_posSemidef⟩

local instance instFactKGaussOpTwo : Fact kGaussOpTwo.PosSemidef :=
  ⟨kGaussOpTwo_posSemidef⟩

/-- Two distinct sample states in `ℝ²`: `x₀ = (0, 0)` and `x₁ = (1, 0)`. -/
def xDataTwo : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.basisFun (Fin 2) ℝ 0]

/-- Sample state-derivative vectors `ẋ₀ = (0, 1)` and `ẋ₁ = (0, -2)` (from the unit-parameter
RLC circuit at `u₀ = 1, u₁ = -1`). -/
def xDotDataTwo : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.basisFun (Fin 2) ℝ 1, (-2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1]

/-- Sample scalar inputs `u₀ = 1` and `u₁ = -1`. -/
def uDataTwo : Fin 2 → ℝ := ![1, -1]

/-- Definitional unfolding of `xDataTwo`. -/
theorem xDataTwo_def :
    xDataTwo = ![0, EuclideanSpace.basisFun (Fin 2) ℝ 0] := by
  rfl

/-- Definitional unfolding of `xDotDataTwo`. -/
theorem xDotDataTwo_def :
    xDotDataTwo =
      ![EuclideanSpace.basisFun (Fin 2) ℝ 1, (-2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  rfl

/-- Definitional unfolding of `uDataTwo`. -/
theorem uDataTwo_def : uDataTwo = ![1, -1] := by
  rfl

/-- `xDataTwo` is injective (`xDataTwo 0 ≠ xDataTwo 1`). -/
theorem injective_xDataTwo : Function.Injective xDataTwo := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
    simp [xDataTwo, EuclideanSpace.basisFun_apply] at h0
  · exfalso
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hij
    simp [xDataTwo, EuclideanSpace.basisFun_apply] at h0
  · rfl

private lemma twoByTwo_gaussian_quad_bound (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < 1)
    (v : Fin 2 × Fin 2 → ℝ) (hv : v ≠ 0) :
    0 < (v (0, 0) ^ 2 + 2 * r * v (0, 0) * v (1, 0) + v (1, 0) ^ 2) +
        (v (0, 1) ^ 2 + 2 * r * v (0, 1) * v (1, 1) + v (1, 1) ^ 2) := by
  have h1 : (1 - r) * (v (0, 0) ^ 2 + v (1, 0) ^ 2) ≤
      v (0, 0) ^ 2 + 2 * r * v (0, 0) * v (1, 0) + v (1, 0) ^ 2 := by
    nlinarith [sq_nonneg (v (0, 0) + v (1, 0))]
  have h2 : (1 - r) * (v (0, 1) ^ 2 + v (1, 1) ^ 2) ≤
      v (0, 1) ^ 2 + 2 * r * v (0, 1) * v (1, 1) + v (1, 1) ^ 2 := by
    nlinarith [sq_nonneg (v (0, 1) + v (1, 1))]
  have hdot : 0 < v (0, 0) ^ 2 + v (1, 0) ^ 2 + v (0, 1) ^ 2 + v (1, 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h00 : v (0, 0) = 0 := by
      nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (1, 0)),
        sq_nonneg (v (0, 1)), sq_nonneg (v (1, 1))]
    have h10 : v (1, 0) = 0 := by
      nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (1, 0)),
        sq_nonneg (v (0, 1)), sq_nonneg (v (1, 1))]
    have h01 : v (0, 1) = 0 := by
      nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (1, 0)),
        sq_nonneg (v (0, 1)), sq_nonneg (v (1, 1))]
    have h11 : v (1, 1) = 0 := by
      nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (1, 0)),
        sq_nonneg (v (0, 1)), sq_nonneg (v (1, 1))]
    apply hv
    ext ⟨i, a⟩
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl <;> rcases ha with rfl | rfl
    · simp [h00]
    · simp [h01]
    · simp [h10]
    · simp [h11]
  nlinarith

private lemma kGaussTwo_xData (i j : Fin 2) :
    kGaussTwo (xDataTwo i) (xDataTwo j) =
      if i = j then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ)) := by
  fin_cases i <;> fin_cases j <;>
    simp [kGaussTwo_eq, xDataTwo]

/-- Positive definiteness of `gramG` for the `N = 2, n = 2` Gaussian RKHS instance. -/
theorem gramG_gaussian_two_posDef :
    (gramG (RKHS.OfKernel kGaussOpTwo) xDataTwo).PosDef := by
  let 𝒢 := RKHS.OfKernel kGaussOpTwo
  let r : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hentry (i j a b : Fin 2) :
      gramG 𝒢 xDataTwo (i, a) (j, b) =
        if a = b then kGaussTwo (xDataTwo i) (xDataTwo j) else 0 := by
    rw [gramG_apply, RKHS.OfKernel.kernel_ofKernel, kGaussOpTwo_apply,
      smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one a, one_pow, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hab h)),
        (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (Ne.symm hab), mul_zero]
  have hHerm : (gramG 𝒢 xDataTwo).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.transpose_apply, hentry, hentry]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, kGaussTwo_def]
      rw [RKHS.gaussianKernel_symm]
    · simp [hab, Ne.symm hab]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hq : star v ⬝ᵥ gramG 𝒢 xDataTwo *ᵥ v =
      (v (0, 0) ^ 2 + 2 * r * v (0, 0) * v (1, 0) + v (1, 0) ^ 2) +
        (v (0, 1) ^ 2 + 2 * r * v (0, 1) * v (1, 1) + v (1, 1) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_two,
      hentry, kGaussTwo_xData]
    dsimp only [r]
    norm_num
    ring
  rw [hq]
  exact twoByTwo_gaussian_quad_bound r hr_pos hr_lt v hv

/-- Positive definiteness of `gramF` for the `N = 2, n = 2` Gaussian RKHS feature map
`φ z := RKHS.kerFun 𝒢 z`. -/
theorem gramF_gaussian_two_posDef :
    let 𝒢 := RKHS.OfKernel kGaussOpTwo
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] 𝒢 :=
      fun z ↦ RKHS.kerFun 𝒢 z
    (gramF φ xDataTwo).PosDef := by
  let 𝒢 := RKHS.OfKernel kGaussOpTwo
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] 𝒢 :=
    fun z ↦ RKHS.kerFun 𝒢 z
  have heq : gramF φ xDataTwo = gramG 𝒢 xDataTwo := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [gramF_apply, featureKer_apply, gramG_apply]
    dsimp only [φ]
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
      kGaussOpTwo_apply, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_smul_left, real_inner_comm]
  dsimp only [𝒢, φ]
  rw [heq]
  exact gramG_gaussian_two_posDef

private lemma gaussian_mixed_fderiv (y x : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ((z - y).ofLp b) * Real.exp (-(1 / 2 : ℝ) * ‖z - y‖ ^ 2))
        x (e2 a) =
      ((if a = b then (1 : ℝ) else 0) - (x - y).ofLp a * (x - y).ofLp b) *
        Real.exp (-(1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by
  let pb : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) b
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z - y).ofLp b) pb x := by
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const y
    exact pb.hasFDerivAt.comp x hsub
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - y‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (x - y)) x := by
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).sub_const y
    have hsq := hsub.inner ℝ hsub
    simp_rw [real_inner_self_eq_norm_sq] at hsq
    convert hsq using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, inner_sub_right,
      real_inner_comm]
    ring
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(1 / 2 : ℝ) * ‖z - y‖ ^ 2))
      ((Real.exp (-(1 / 2 : ℝ) * ‖x - y‖ ^ 2)) •
        ((-(1 / 2 : ℝ)) • ((2 : ℝ) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (x - y)))) x :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt x (hnorm.const_mul _)
  have hprod : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (z - y).ofLp b * Real.exp (-(1 / 2 : ℝ) * ‖z - y‖ ^ 2)) _ x := h1.mul h2
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hpba : pb (e2 a) = if a = b then (1 : ℝ) else 0 := by
    simp only [pb, e2, PiLp.proj_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases h : a = b <;> simp [h, eq_comm]
  have hduala : ⟪x - y, e2 a⟫_ℝ = (x - y).ofLp a := by
    simpa [e2] using EuclideanSpace.inner_basisFun_real (Fin 2) (x - y) a
  rw [hpba, hduala]
  ring

/-- Positive definiteness of `gramH` for the `N = 2, n = 2` Gaussian RKHS. -/
theorem gramH_gaussian_two_posDef :
    (gramH (RKHS.OfKernel (RKHS.toOpKernel kGaussTwo)) xDataTwo).PosDef := by
  let E := EuclideanSpace ℝ (Fin 2)
  let ℋ := RKHS.OfKernel (RKHS.toOpKernel kGaussTwo)
  have hgauss := @bdd_dirDerivKer_gaussianKernel 2 1 one_ne_zero ⟨kGaussTwo_posSemidef⟩
  have hk : ContDiff ℝ 2 (fun p : E × E ↦ RKHS.kernel ℋ p.1 p.2 1) := hgauss.1
  have hdir : ∀ (y z : E) (a : Fin 2),
      RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin 2) ℝ a) z =
        ((z - y).ofLp a) * Real.exp (-(1 / 2 : ℝ) * ‖z - y‖ ^ 2) := by
    intro y z a
    have h := hgauss.2.1 y z a
    change RKHS.dirDerivKer ℋ y (EuclideanSpace.basisFun (Fin 2) ℝ a) z = _ at h
    rw [h]
    simp only [one_pow, div_one, mul_one]
  have hentry (i j a b : Fin 2) :
      gramH ℋ xDataTwo (i, a) (j, b) =
        ((if a = b then (1 : ℝ) else 0) -
          (xDataTwo i - xDataTwo j).ofLp a * (xDataTwo i - xDataTwo j).ofLp b) *
          Real.exp (-(1 / 2 : ℝ) * ‖xDataTwo i - xDataTwo j‖ ^ 2) := by
    rw [gramH_eq_derivKerMat ℋ hk, derivKerMat_eq_mixed_fderiv]
    have heq : (fun x' : E ↦
        fderiv ℝ (fun y' ↦ RKHS.kernel ℋ x' y' 1) (xDataTwo j)
          (EuclideanSpace.basisFun (Fin 2) ℝ b)) =
        fun x' : E ↦ ((x' - xDataTwo j).ofLp b) *
          Real.exp (-(1 / 2 : ℝ) * ‖x' - xDataTwo j‖ ^ 2) := by
      ext x'
      rw [← RKHS.dirDerivKer_apply ℋ hk, hdir]
    rw [heq]
    exact gaussian_mixed_fderiv (xDataTwo j) (xDataTwo i) a b
  let r : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hblock (i j a b : Fin 2) :
      gramH ℋ xDataTwo (i, a) (j, b) =
        if a ≠ b then 0
        else if i = j then 1
        else if a = 0 then 0
        else r := by
    rw [hentry]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [xDataTwo, EuclideanSpace.basisFun_apply, r]
  have hHerm : (gramH ℋ xDataTwo).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.transpose_apply, hblock, hblock]
    by_cases hab : a = b
    · subst hab
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simp [hab, Ne.symm hab]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hq : star v ⬝ᵥ gramH ℋ xDataTwo *ᵥ v =
      (v (0, 0) ^ 2 + v (1, 0) ^ 2) +
        (v (0, 1) ^ 2 + 2 * r * v (0, 1) * v (1, 1) + v (1, 1) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_two,
      hblock]
    norm_num
    ring
  have hcomp :
      (v (0, 0) ^ 2 + 2 * r * v (0, 0) * v (1, 0) + v (1, 0) ^ 2) +
          (v (0, 1) ^ 2 + 2 * r * v (0, 1) * v (1, 1) + v (1, 1) ^ 2) ≤
        2 * ((v (0, 0) ^ 2 + v (1, 0) ^ 2) +
          (v (0, 1) ^ 2 + 2 * r * v (0, 1) * v (1, 1) + v (1, 1) ^ 2)) := by
    have h00 : 2 * r * v (0, 0) * v (1, 0) ≤ r * (v (0, 0) ^ 2 + v (1, 0) ^ 2) := by
      nlinarith [sq_nonneg (v (0, 0) - v (1, 0))]
    have h01 : 0 ≤ v (0, 1) ^ 2 + 2 * r * v (0, 1) * v (1, 1) + v (1, 1) ^ 2 := by
      nlinarith [sq_nonneg (v (0, 1) + v (1, 1))]
    nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (1, 0))]
  rw [hq]
  linarith [twoByTwo_gaussian_quad_bound r hr_pos hr_lt v hv]

/-- **Joint non-vacuity witness (`N = 2, n = 2`, Gaussian RKHSs)**: on the nontrivial `2`-point
Gaussian RKHS instance `(xDataTwo, xDotDataTwo, uDataTwo)` with `α = β = γ = 1`, all three Gram
matrices `gramF`, `gramH`, and `gramG` are positive definite, `thm_representer_main` and
`cor_representer` produce an optimal `(Q_opt, H_opt, G_opt)` with bounded/passive `H_opt`,
`initTheta xDotDataTwo` is strictly feasible, and `thm_convergence` applies to `algSeq`. -/
theorem nonvacuity_representer_and_convergence :
    ∃ (ℋ 𝒢 W : Type)
      (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W) (_ : CompleteSpace W)
      (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℝ ℋ) (_ : CompleteSpace ℋ)
      (_ : RKHS ℝ ℋ (EuclideanSpace ℝ (Fin 2)) ℝ)
      (_ : NormedAddCommGroup 𝒢) (_ : InnerProductSpace ℝ 𝒢) (_ : CompleteSpace 𝒢)
      (_ : RKHS ℝ 𝒢 (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] W),
      Function.Injective xDataTwo ∧ xDotDataTwo ≠ 0 ∧ uDataTwo ≠ 0 ∧
      ∃ (hF : (gramF φ xDataTwo).PosDef)
        (hH : (gramH ℋ xDataTwo).PosDef)
        (hG : (gramG 𝒢 xDataTwo).PosDef),
        (∃ (Q_opt : W →L[ℝ] W) (H_opt : ℋ) (G_opt : 𝒢)
          (M_opt : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
          (c_opt v_opt : Fin 2 × Fin 2 → ℝ),
          Q_opt.IsHilbertSchmidt ∧ Q_opt.IsNonnegOp ∧
          IsMinOn (fun t : (W →L[ℝ] W) × ℋ × 𝒢 ↦
              regCost φ xDataTwo xDotDataTwo uDataTwo 1 1 1 t.1 t.2.1 t.2.2)
            ({Q : W →L[ℝ] W | Q.IsHilbertSchmidt ∧ Q.IsNonnegOp} ×ˢ Set.univ ×ˢ Set.univ)
            (Q_opt, H_opt, G_opt) ∧
          Q_opt = phiBlockOp φ xDataTwo ∘L Matrix.toEuclideanCLM (𝕜 := ℝ) M_opt ∘L
            (phiBlockOp φ xDataTwo).adjoint ∧
          IsNonnegMat M_opt ∧
          H_opt = derivBlockOp ℋ xDataTwo (WithLp.toLp 2 c_opt) ∧
          G_opt = kerFunBlockOp 𝒢 xDataTwo (WithLp.toLp 2 v_opt) ∧
          BddBelow (Set.range (⇑H_opt)) ∧
          BddAbove (Set.range (⇑H_opt)) ∧
          (∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ H_opt z - sInf (Set.range (⇑H_opt))) ∧
          IsMinOn (fun p : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ ×
              (Fin 2 × Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) ↦
              finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
                (gramG 𝒢 xDataTwo) 1 1 1 p.1 p.2.1 p.2.2)
            ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M_opt, c_opt, v_opt)) ∧
        (let θ₀ := initTheta (N := 2) (n := 2) xDotDataTwo
         let seq := algSeq (N := 2) (n := 2) one_pos one_pos one_pos hF hH hG
           xDotDataTwo uDataTwo θ₀
         (-(blockB (gramF φ xDataTwo) (gramH ℋ xDataTwo) θ₀ -
           blockA (gramF φ xDataTwo) (gramH ℋ xDataTwo) (gramG 𝒢 xDataTwo)
             xDotDataTwo uDataTwo θ₀)).PosDef ∧
         θ₀ ∈ feasibleSet (gramF φ xDataTwo) (gramH ℋ xDataTwo) (gramG 𝒢 xDataTwo)
           xDotDataTwo uDataTwo ∧
         (Optimization.clusterSet seq).Nonempty ∧
         IsCompact (Optimization.clusterSet seq) ∧
         IsConnected (Optimization.clusterSet seq) ∧
         (∀ θStar ∈ Optimization.clusterSet seq,
           IsKKTStationary 1 1 1 (gramF φ xDataTwo) (gramH ℋ xDataTwo)
             (gramG 𝒢 xDataTwo) xDotDataTwo uDataTwo θStar) ∧
         Filter.Tendsto (fun k ↦ ‖seq (k + 1) - seq k‖) Filter.atTop (𝓝 0) ∧
         ((∃ θStar ∈ sublevelSet 1 1 1 (gramF φ xDataTwo) (gramH ℋ xDataTwo)
             (gramG 𝒢 xDataTwo) xDotDataTwo uDataTwo θ₀,
             IsKKTStationary 1 1 1 (gramF φ xDataTwo) (gramH ℋ xDataTwo)
               (gramG 𝒢 xDataTwo) xDotDataTwo uDataTwo θStar ∧
             Filter.Tendsto seq Filter.atTop (𝓝 θStar)) ∨
           (Optimization.clusterSet seq).Nontrivial)) := by
  let ℋ := RKHS.OfKernel (RKHS.toOpKernel kGaussTwo)
  let 𝒢 := RKHS.OfKernel kGaussOpTwo
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] 𝒢 :=
    fun z ↦ RKHS.kerFun 𝒢 z
  have hxDot_ne : xDotDataTwo ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ (f 0).ofLp 1) h
    simp [xDotDataTwo, EuclideanSpace.basisFun_apply] at h0
  have hu_ne : uDataTwo ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) h
    simp [uDataTwo] at h0
  have hF : (gramF φ xDataTwo).PosDef := gramF_gaussian_two_posDef
  have hH : (gramH ℋ xDataTwo).PosDef := gramH_gaussian_two_posDef
  have hG : (gramG 𝒢 xDataTwo).PosDef := gramG_gaussian_two_posDef
  have hgauss := @bdd_dirDerivKer_gaussianKernel 2 1 one_ne_zero ⟨kGaussTwo_posSemidef⟩
  have hk : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      RKHS.kernel ℋ p.1 p.2 1) := hgauss.1
  obtain ⟨Q_opt, H_opt, G_opt, M_opt, c_opt, v_opt, hQ_hs, hQ_nn, hmin_reg, hQ_eq, _,
      hM_nn, hH_eq, hG_eq, _⟩ :=
    thm_representer_main 𝒢 hk φ xDataTwo xDotDataTwo uDataTwo one_pos one_pos one_pos
  obtain ⟨⟨M_fin, c_fin, v_fin, hM_fin, hmin_fin0⟩, hrec⟩ :=
    cor_representer 𝒢 hk φ xDataTwo xDotDataTwo uDataTwo one_pos one_pos one_pos
  obtain ⟨hQ_fin_hs, hQ_fin_nn, _⟩ := hrec M_fin c_fin v_fin hM_fin hmin_fin0
  have hmin_fin : IsMinOn (fun p : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ ×
      (Fin 2 × Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ) ↦
      finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
        (gramG 𝒢 xDataTwo) 1 1 1 p.1 p.2.1 p.2.2)
      ({M | IsNonnegMat M} ×ˢ Set.univ ×ˢ Set.univ) (M_opt, c_opt, v_opt) := by
    rintro ⟨M, c, v⟩ ⟨hM, _, _⟩
    change finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
        (gramG 𝒢 xDataTwo) 1 1 1 M_opt c_opt v_opt ≤
      finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
        (gramG 𝒢 xDataTwo) 1 1 1 M c v
    have hopt_eq :
        finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
          (gramG 𝒢 xDataTwo) 1 1 1 M_opt c_opt v_opt =
        regCost φ xDataTwo xDotDataTwo uDataTwo 1 1 1 Q_opt H_opt G_opt := by
      rw [hQ_eq, hH_eq, hG_eq,
        regCost_eq_finCost 𝒢 hk φ xDataTwo xDotDataTwo uDataTwo 1 1 1 M_opt c_opt v_opt]
    have hfin_le :
        regCost φ xDataTwo xDotDataTwo uDataTwo 1 1 1 Q_opt H_opt G_opt ≤
        finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
          (gramG 𝒢 xDataTwo) 1 1 1 M_fin c_fin v_fin := by
      rw [← regCost_eq_finCost 𝒢 hk φ xDataTwo xDotDataTwo uDataTwo 1 1 1 M_fin c_fin v_fin]
      exact hmin_reg (Set.mk_mem_prod ⟨hQ_fin_hs, hQ_fin_nn⟩ (Set.mk_mem_prod trivial trivial))
    have hmc_le :
        finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
          (gramG 𝒢 xDataTwo) 1 1 1 M_fin c_fin v_fin ≤
        finCost xDotDataTwo uDataTwo (gramF φ xDataTwo) (gramH ℋ xDataTwo)
          (gramG 𝒢 xDataTwo) 1 1 1 M c v :=
      hmin_fin0 (Set.mk_mem_prod hM (Set.mk_mem_prod trivial trivial))
    exact hopt_eq ▸ hfin_le.trans hmc_le
  have hdir_bdd : ∀ (i a : Fin 2), ∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin 2),
      |RKHS.dirDerivKer ℋ (xDataTwo i) (EuclideanSpace.basisFun (Fin 2) ℝ a) y| ≤ C :=
    fun i a ↦ ⟨Real.sqrt 2 / |(1 : ℝ)|, fun y ↦ hgauss.2.2.1 (xDataTwo i) y a⟩
  have hH_bdd := bddBelow_derivBlockOp_of_bdd xDataTwo hdir_bdd c_opt
  have hH_bddBelow : BddBelow (Set.range (⇑H_opt)) := by
    rw [hH_eq]; exact hH_bdd.1
  have hH_bddAbove : BddAbove (Set.range (⇑H_opt)) := by
    rw [hH_eq]; exact hH_bdd.2.1
  have hpass := (passive_of_bddBelow_derivBlockOp hk xDataTwo hdir_bdd c_opt
    (modelF_isNonnegMat φ hQ_nn)
    (fun z ↦ Matrix.of fun (a : Fin 2) (_ : Fin 1) ↦ (G_opt z).ofLp a)).1
  have hS_nn : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ H_opt z - sInf (Set.range (⇑H_opt)) := by
    intro z
    rw [hH_eq]
    exact hpass z
  let θ₀ := initTheta (N := 2) (n := 2) xDotDataTwo
  have hθ₀_sf := strictly_feasible_initTheta (gramF φ xDataTwo) (gramH ℋ xDataTwo)
    (gramG 𝒢 xDataTwo) xDotDataTwo uDataTwo
  have hθ₀_mem := initTheta_mem_feasibleSet (gramF φ xDataTwo) (gramH ℋ xDataTwo)
    (gramG 𝒢 xDataTwo) xDotDataTwo uDataTwo
  obtain ⟨hne, hcomp, hconn, hkkt, hstep, _, hdich⟩ :=
    thm_convergence one_pos one_pos one_pos hF hH hG xDotDataTwo uDataTwo θ₀ hθ₀_mem
  refine ⟨ℋ, 𝒢, 𝒢, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    φ, injective_xDataTwo, hxDot_ne, hu_ne, hF, hH, hG,
    ⟨Q_opt, H_opt, G_opt, M_opt, c_opt, v_opt, hQ_hs, hQ_nn, hmin_reg, hQ_eq, hM_nn, hH_eq,
      hG_eq, hH_bddBelow, hH_bddAbove, hS_nn, hmin_fin⟩,
    hθ₀_sf, hθ₀_mem, hne, hcomp, hconn, fun θStar hθStar ↦ (hkkt θStar hθStar).2, hstep,
    hdich⟩

end JointNonVacuity

end Papers.arxiv_2606_12163
