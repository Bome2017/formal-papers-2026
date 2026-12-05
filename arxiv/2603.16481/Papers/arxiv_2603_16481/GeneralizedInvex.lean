module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TopologicalMountainPass
public import Papers.arxiv_2603_16481.GeneralizedConvex
public import Papers.arxiv_2603_16481.GeneralizedTrafos

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Generalized Invex Dual Formulation, Strong Duality, and Invexity (Appendix E.3, Theorem 3)

This module formalizes Appendix E.3 (`\label{sec:app_general_invex}`, Theorem 3
`\label{thm:app_optimal_invex}`, `main.tex:1426–1570`) of Lahr et al. (2026), *Optimal uncertainty
bounds for multivariate kernel regression under bounded noise: A Gaussian process-based dual
function* (`arXiv:2603.16481v3`), under standard Lean axioms.
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2603_16481

/-! ### Private Matrix, Calculus, and Convexity Helpers -/

section PrivateHelpers

private theorem posDef_mul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private theorem posSemidef_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]

private theorem dotProduct_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M)
    (u v : Fin n → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

private theorem dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem matrix_inv_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {κ : ℝ} (hκ : κ ≠ 0) : (κ • M)⁻¹ = κ⁻¹ • M⁻¹ := by
  by_cases hdet : M.det = 0
  · simp [Matrix.inv_def, hdet]
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]

private theorem differentiableAt_finset_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin m → ℝ) → ℝ} {x₀ : Fin m → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x₀) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableAt_matrix_inv_entry {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (Fin m → ℝ) → Matrix ι ι ℝ} {lam₀ : Fin m → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun lam ↦ M lam i j) lam₀)
    (hunit : IsUnit (M lam₀)) (a b : ι) : DifferentiableAt ℝ (fun lam ↦ (M lam)⁻¹ a b) lam₀ := by
  have hdet : DifferentiableAt ℝ (fun lam ↦ (M lam).det) lam₀ := by
    simp only [Matrix.det_apply]; exact DifferentiableAt.fun_sum fun τ _ ↦
      (differentiableAt_finset_prod Finset.univ fun i _ ↦ hM (τ i) i).const_smul _
  have hadj : DifferentiableAt ℝ (fun lam ↦ (M lam).adjugate a b) lam₀ := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    exact DifferentiableAt.fun_sum fun τ _ ↦ DifferentiableAt.const_smul
      (differentiableAt_finset_prod Finset.univ fun i _ ↦ by
        by_cases htb : τ i = b <;> simp [Matrix.updateRow_apply, htb, differentiableAt_const, hM]) _
  simp_rw [show ∀ lam, (M lam)⁻¹ a b = (M lam).det⁻¹ * (M lam).adjugate a b from fun lam ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact (hdet.inv (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))).mul hadj

private theorem differentiableAt_genQMat_inv_entry {n_α m : ℕ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant m) (a b : Fin n_α) :
    DifferentiableAt ℝ (fun lam ↦ (genQMat Q lam)⁻¹ a b) lam₀ := by
  refine differentiableAt_matrix_inv_entry (fun i j ↦ ?_) (genQMat_posDef hQ hlam₀).isUnit a b
  simp only [genQMat_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_pi.mp differentiableAt_id k).mul (differentiableAt_const _)

private theorem differentiableAt_genMMat_inv_entry {n_α n m : ℕ}
    {A : Matrix (Fin n_α) (Fin n) ℝ} {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ}
    (hQ : GenNoiseAssump Q) (hA : Function.Injective A.mulVec)
    {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant m) (a b : Fin n) :
    DifferentiableAt ℝ (fun lam ↦ (genMMat A Q lam)⁻¹ a b) lam₀ := by
  refine differentiableAt_matrix_inv_entry (fun i j ↦ ?_) (genMMat_posDef hQ hA hlam₀).isUnit a b
  simp only [genMMat_def, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ (DifferentiableAt.fun_sum fun l _ ↦
    DifferentiableAt.const_mul (differentiableAt_genQMat_inv_entry hQ hlam₀ l k) _).mul
    (differentiableAt_const _)

private theorem differentiableAt_genMeanVec_dot {n_α n m : ℕ} (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} (y : Fin n → ℝ)
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    (hA : Function.Injective A.mulVec) {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant m) :
    DifferentiableAt ℝ (fun lam ↦ p ⬝ᵥ genMeanVec A y Q lam) lam₀ := by
  simp only [genMeanVec_def, dotProduct, mulVec]
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.const_mul
    (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_genQMat_inv_entry hQ hlam₀ i j).mul
      (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul
        (DifferentiableAt.fun_sum fun l _ ↦
          (differentiableAt_genMMat_inv_entry hQ hA hlam₀ k l).mul (differentiableAt_const _))
        _)) _

private theorem differentiableAt_genCovMat_quad {n_α n m : ℕ} (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ}
    (hQ : GenNoiseAssump Q) (hA : Function.Injective A.mulVec)
    {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant m) :
    DifferentiableAt ℝ (fun lam ↦ p ⬝ᵥ (genCovMat A Q lam *ᵥ p)) lam₀ := by
  simp only [genCovMat_def, dotProduct, mulVec, Matrix.sub_apply, Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.const_mul
    (DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.mul
      ((differentiableAt_genQMat_inv_entry hQ hlam₀ i j).sub (DifferentiableAt.fun_sum fun a _ ↦
        (DifferentiableAt.fun_sum fun b _ ↦ (DifferentiableAt.fun_sum fun c _ ↦
          (DifferentiableAt.fun_sum fun d _ ↦
            (differentiableAt_genQMat_inv_entry hQ hlam₀ i d).mul (differentiableAt_const _)).mul
            (differentiableAt_genMMat_inv_entry hQ hA hlam₀ c b)).mul
          (differentiableAt_const _)).mul (differentiableAt_genQMat_inv_entry hQ hlam₀ a j)))
      (differentiableAt_const _)) _

private theorem differentiableAt_genBeta_sq {n_α n m : ℕ}
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ)
    (hA : Function.Injective A.mulVec) {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant m) :
    DifferentiableAt ℝ (fun lam ↦ (genBeta A y Q Γ lam) ^ 2) lam₀ := by
  have hdiff : DifferentiableAt ℝ
      (fun lam ↦ genGammaSq Γ lam - y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y)) lam₀ := by
    refine DifferentiableAt.sub ?_ ?_
    · rw [show genGammaSq Γ = fun lam ↦ ∑ j : Fin m, lam j * (Γ j) ^ 2 from
        funext (genGammaSq_def Γ)]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_pi.mp differentiableAt_id j).mul (differentiableAt_const _)
    · simp only [dotProduct, mulVec]
      exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.const_mul
        (DifferentiableAt.fun_sum fun j _ ↦
          (differentiableAt_genMMat_inv_entry hQ hA hlam₀ i j).mul (differentiableAt_const _)) _
  exact hdiff.congr_of_eventuallyEq (by
    filter_upwards [(isOpen_genPosOrthant m).mem_nhds hlam₀] with lam hlam
    rw [genBeta_def, Real.sq_sqrt (genBeta_sq_nonneg hQ hSl hA hlam)])

private theorem convexOn_isMinOn_of_hasFDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {d : E → ℝ} {x₀ : E}
    (hd_conv : ConvexOn ℝ V d) (hx₀ : x₀ ∈ V) (hd0 : HasFDerivAt d (0 : E →L[ℝ] ℝ) x₀) :
    ∀ x ∈ V, d x₀ ≤ d x := by
  intro x hx; let γ : ℝ → E := fun t ↦ x₀ + t • (x - x₀)
  have hdγ : HasDerivWithinAt (d ∘ γ) 0 (Set.Ioo 0 1) 0 := by
    have hγ : HasDerivWithinAt γ (x - x₀) (Set.Icc 0 1) 0 := by
      simpa only [γ, one_smul, id] using
        ((hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 1)).smul_const (x - x₀)).const_add x₀
    simpa only [zero_apply] using ((by simpa only [γ, zero_smul, add_zero] using
      hd0 : HasFDerivAt d 0 (γ 0)).comp_hasDerivWithinAt 0 hγ).mono Set.Ioo_subset_Icc_self
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (d (γ t) - d x₀)) (𝓝[>] 0) (𝓝 0) := by
    convert (hasDerivWithinAt_iff_tendsto_slope.mp hdγ).mono_left (nhdsWithin_le_of_mem (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact ⟨ht, ne_of_gt ht.1⟩))
      using 2 with t; simp [slope_def_module, γ]
  refine sub_nonneg.mp (le_of_tendsto htend ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hpt : γ t = (1 - t) • x₀ + t • x := by dsimp [γ]; module
  have hcv := hd_conv.2 hx₀ hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [← hpt, smul_eq_mul, smul_eq_mul] at hcv; rw [inv_mul_le_iff₀ ht.1]; linarith

private theorem radial_scalar_at_opt (μ v β : ℝ) (hv : 0 < v) (hβ : β ≠ 0) :
    μ + v / (2 * (Real.sqrt v / β)) + (Real.sqrt v / β / 2) * β ^ 2 = μ + β * Real.sqrt v := by
  have h1 : v / (2 * (Real.sqrt v / β)) = (β * Real.sqrt v) / 2 := by
    rw [div_eq_mul_inv, mul_inv, inv_div]
    calc v * (2⁻¹ * (β / Real.sqrt v))
        = (Real.sqrt v * Real.sqrt v) * (2⁻¹ * (β / Real.sqrt v)) := by
          rw [Real.mul_self_sqrt hv.le]
      _ = (β * Real.sqrt v) / 2 := by field_simp [(Real.sqrt_pos.mpr hv).ne']
  have h2 : (Real.sqrt v / β / 2) * β ^ 2 = (β * Real.sqrt v) / 2 := by
    rw [div_div, div_mul_eq_mul_div, sq, ← mul_assoc, mul_comm β 2,
      mul_div_mul_right _ 2 hβ, mul_comm]
  linarith

end PrivateHelpers

/-! ### Homogeneity Identities Along Radial Rays -/

section Homogeneity

variable {n_α n m : ℕ}

private theorem genQMat_smul {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ}
    (κ : ℝ) (lam : Fin m → ℝ) : genQMat Q (κ • lam) = κ • genQMat Q lam := by
  simp only [genQMat_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private theorem genMMat_smul {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {κ : ℝ} (hκ : κ ≠ 0) (lam : Fin m → ℝ) :
    genMMat A Q (κ • lam) = κ⁻¹ • genMMat A Q lam := by
  rw [genMMat_def, genQMat_smul, matrix_inv_smul _ hκ, Matrix.mul_smul, Matrix.smul_mul,
    ← genMMat_def]

private theorem genGammaSq_smul (Γ : Fin m → ℝ) (κ : ℝ) (lam : Fin m → ℝ) :
    genGammaSq Γ (κ • lam) = κ * genGammaSq Γ lam := by
  simp only [genGammaSq_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Radial scale invariance of the generalized GP mean vector `m_{κλ} = m_λ` for `κ > 0`. -/
theorem genMeanVec_smul {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {κ : ℝ} (hκ : 0 < κ) (lam : Fin m → ℝ) :
    genMeanVec A y Q (κ • lam) = genMeanVec A y Q lam := by
  rw [genMeanVec_def, genQMat_smul, matrix_inv_smul _ hκ.ne', genMMat_smul hκ.ne',
    matrix_inv_smul _ (inv_ne_zero hκ.ne'), inv_inv]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  rw [mul_inv_cancel₀ hκ.ne', one_smul, ← genMeanVec_def]

/-- Radial inverse homogeneity of the generalized GP covariance matrix `S_{κλ} = κ⁻¹ S_λ` for
`κ > 0`. -/
theorem genCovMat_smul {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {κ : ℝ} (hκ : 0 < κ) (lam : Fin m → ℝ) :
    genCovMat A Q (κ • lam) = κ⁻¹ • genCovMat A Q lam := by
  rw [genCovMat_def, genQMat_smul, matrix_inv_smul _ hκ.ne', genMMat_smul hκ.ne',
    matrix_inv_smul _ (inv_ne_zero hκ.ne'), inv_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_inv_cancel₀ hκ.ne', mul_one, ← smul_sub, ← genCovMat_def]

/-- Radial homogeneity of `β_{κλ} = √κ · β_λ` for `κ > 0`. -/
theorem genBeta_smul {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (lam : Fin m → ℝ) :
    genBeta A y Q Γ (κ • lam) = Real.sqrt κ * genBeta A y Q Γ lam := by
  rw [genBeta_def, genGammaSq_smul, genMMat_smul hκ.ne',
    matrix_inv_smul _ (inv_ne_zero hκ.ne'), inv_inv, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mul_sub, Real.sqrt_mul hκ.le, ← genBeta_def]

/-- Radial homogeneity of `β_{κλ}² = κ · β_λ²` for `κ > 0`. -/
theorem genBeta_sq_smul {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (lam : Fin m → ℝ) :
    (genBeta A y Q Γ (κ • lam)) ^ 2 = κ * (genBeta A y Q Γ lam) ^ 2 := by
  rw [genBeta_smul hκ, mul_pow, Real.sq_sqrt hκ.le]

/-- Radial expansion of the convex dual objective `d_α(κ · λ)` for `κ > 0`
(`main.tex:1476–1479`). -/
theorem genConvexDualObj_smul (p : Fin n_α → ℝ) {A : Matrix (Fin n_α) (Fin n) ℝ}
    {y : Fin n → ℝ} {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    {κ : ℝ} (hκ : 0 < κ) (lam : Fin m → ℝ) :
    genConvexDualObj p A y Q Γ (κ • lam) =
      p ⬝ᵥ genMeanVec A y Q lam + (p ⬝ᵥ (genCovMat A Q lam *ᵥ p)) / (2 * κ) +
        (κ / 2) * (genBeta A y Q Γ lam) ^ 2 := by
  rw [genConvexDualObj_def, genMeanVec_smul hκ, genCovMat_smul hκ, genBeta_sq_smul hκ,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; field_simp [hκ.ne']; ring

end Homogeneity

/-! ### Partial Infimum and Theorem 3 Strong Duality -/

section PartialInfimumAndDuality

variable {n_α n m : ℕ}

private theorem sInf_radial_scalar (μ v bSq : ℝ) (hv : 0 ≤ v) (hb : 0 ≤ bSq) :
    sInf { d : ℝ | ∃ κ > (0 : ℝ), d = μ + v / (2 * κ) + (κ / 2) * bSq } =
      μ + Real.sqrt bSq * Real.sqrt v := by
  let β := Real.sqrt bSq; have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hb_eq : bSq = β ^ 2 := (Real.sq_sqrt hb).symm
  have hlower : ∀ {κ : ℝ}, 0 < κ → μ + β * Real.sqrt v ≤ μ + v / (2 * κ) + (κ / 2) * bSq :=
    fun {κ} hκ ↦ by
      have hsq : 0 ≤ (Real.sqrt v - κ * β) ^ 2 / (2 * κ) := div_nonneg (sq_nonneg _) (by positivity)
      have hexp : (Real.sqrt v - κ * β) ^ 2 / (2 * κ) =
          v / (2 * κ) + (κ / 2) * bSq - β * Real.sqrt v := by
        rw [sub_sq, Real.sq_sqrt hv, hb_eq]; field_simp [hκ.ne']; ring
      linarith
  set S := { d : ℝ | ∃ κ > (0 : ℝ), d = μ + v / (2 * κ) + (κ / 2) * bSq }
  have hS_bdd : BddBelow S := ⟨μ + β * Real.sqrt v, by rintro _ ⟨κ, hκ, rfl⟩; exact hlower hκ⟩
  refine le_antisymm ?_ (le_csInf ⟨_, 1, zero_lt_one, rfl⟩ fun _ ⟨κ, hκ, h⟩ ↦ h ▸ hlower hκ)
  by_cases hv_pos : 0 < v
  · by_cases hβ_pos : 0 < β
    · have hat : μ + v / (2 * (Real.sqrt v / β)) + (Real.sqrt v / β / 2) * bSq =
          μ + β * Real.sqrt v := by rw [hb_eq]; exact radial_scalar_at_opt μ v β hv_pos hβ_pos.ne'
      exact hat ▸ csInf_le hS_bdd ⟨Real.sqrt v / β, div_pos (Real.sqrt_pos.mpr hv_pos) hβ_pos, rfl⟩
    · have hβ0 : β = 0 := le_antisymm (not_lt.mp hβ_pos) hβ
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let κ := (v + 1) / ε; have hκ : 0 < κ := div_pos (by positivity) hε
      have hbound : v / (2 * κ) ≤ ε := by
        rw [show v / (2 * κ) = v * ε / (2 * (v + 1)) from by dsimp only [κ]; field_simp [hε.ne'],
          div_le_iff₀ (by positivity)]; nlinarith
      exact (csInf_le hS_bdd ⟨κ, hκ, rfl⟩).trans (by
        rw [hb_eq, hβ0, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_zero, zero_mul,
          add_zero]; linarith)
  · have hv0 : v = 0 := le_antisymm (not_lt.mp hv_pos) hv
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let κ := ε / (bSq + 1); have hκ : 0 < κ := div_pos hε (by positivity)
    have hbound : (κ / 2) * bSq ≤ ε := by
      rw [show (κ / 2) * bSq = (ε * bSq) / (2 * (bSq + 1)) from by dsimp only [κ]; field_simp,
        div_le_iff₀ (by positivity)]; nlinarith [hb]
    exact (csInf_le hS_bdd ⟨κ, hκ, rfl⟩).trans (by
      rw [hv0, zero_div, add_zero, Real.sqrt_zero, mul_zero, add_zero]; linarith)

/-- Partial minimization of `d_α(κ · λ)` over `κ > 0` recovers the radial invex objective
`pᵀ m_λ + β_λ √(pᵀ S_λ p)` (`\label{eq:app_d_alpha_eval_kappa_star}`, `main.tex:1484–1497`). -/
theorem sInf_genConvexDualObj_smul_eq_genInvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    sInf { d : ℝ | ∃ κ > (0 : ℝ), d = genConvexDualObj p A y Q Γ (κ • lam) } =
      genInvexDualObj p A y Q Γ lam := by
  have hv_nn : 0 ≤ p ⬝ᵥ (genCovMat A Q lam *ᵥ p) := by
    simpa [star_trivial] using (genCovMat_posSemidef hQ hA hlam).dotProduct_mulVec_nonneg p
  have hb_nn := genBeta_sq_nonneg hQ hSl hA hlam
  have hb_sq : (genBeta A y Q Γ lam) ^ 2 = genGammaSq Γ lam - y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y) := by
    rw [genBeta_def, Real.sq_sqrt hb_nn]
  have heq : { d : ℝ | ∃ κ > (0 : ℝ), d = genConvexDualObj p A y Q Γ (κ • lam) } =
      { d : ℝ | ∃ κ > (0 : ℝ), d = p ⬝ᵥ genMeanVec A y Q lam +
        (p ⬝ᵥ (genCovMat A Q lam *ᵥ p)) / (2 * κ) +
        (κ / 2) * (genGammaSq Γ lam - y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y)) } := by
    ext d; exact ⟨fun ⟨κ, hκ, h⟩ ↦ ⟨κ, hκ, by rw [h, genConvexDualObj_smul p hκ lam, hb_sq]⟩,
      fun ⟨κ, hκ, h⟩ ↦ ⟨κ, hκ, by rw [h, genConvexDualObj_smul p hκ lam, hb_sq]⟩⟩
  rw [heq, genInvexDualObj_def, genBeta_def]; exact sInf_radial_scalar _ _ _ hv_nn hb_nn

private theorem feasible_eval_le_genConvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m)
    {α : Fin n_α → ℝ} (hα : α ∈ genFeasibleSet A y Q Γ) :
    p ⬝ᵥ α ≤ genConvexDualObj p A y Q Γ lam := by
  rw [mem_genFeasibleSet_iff] at hα
  have hQ_pd := genQMat_posDef hQ hlam; have hM_pd := genMMat_posDef hQ hA hlam
  set Q_lam := genQMat Q lam; set M_lam := genMMat A Q lam; set m_lam := genMeanVec A y Q lam
  set r := α - m_lam; set z := M_lam⁻¹ *ᵥ (Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p)); set w := genCovMat A Q lam *ᵥ p
  have hAm : Aᵀ *ᵥ m_lam = y := by dsimp only [m_lam, Q_lam, M_lam]; rw [genMeanVec_def,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← genMMat_def, Matrix.mulVec_mulVec,
    posDef_mul_inv hM_pd, Matrix.one_mulVec]
  have hAr : Aᵀ *ᵥ r = 0 := by dsimp only [r]; rw [Matrix.mulVec_sub, hα.1, hAm, sub_self]
  have hQm : Q_lam *ᵥ m_lam = A *ᵥ (M_lam⁻¹ *ᵥ y) := by dsimp only [m_lam]; rw [genMeanVec_def,
    Matrix.mulVec_mulVec, posDef_mul_inv hQ_pd, Matrix.one_mulVec]
  have hrQm : r ⬝ᵥ (Q_lam *ᵥ m_lam) = 0 := by
    rw [hQm, dotProduct_transpose_mulVec A, hAr, zero_dotProduct]
  have hsplit : α ⬝ᵥ (Q_lam *ᵥ α) = r ⬝ᵥ (Q_lam *ᵥ r) + y ⬝ᵥ (M_lam⁻¹ *ᵥ y) := by
    conv_lhs => rw [(sub_add_cancel α m_lam).symm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hrQm,
      dotProduct_mulVec_symm (posSemidef_transpose hQ_pd.posSemidef) m_lam r, hrQm, hQm,
      dotProduct_transpose_mulVec A, hAm]; ring
  have hα_le : α ⬝ᵥ (Q_lam *ᵥ α) ≤ genGammaSq Γ lam := by
    simp only [Q_lam, genQMat_def, genGammaSq_def, Matrix.sum_mulVec, dotProduct_sum,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hα.2 j) (hlam j).le
  have hr_le : r ⬝ᵥ (Q_lam *ᵥ r) ≤ (genBeta A y Q Γ lam) ^ 2 := by
    rw [genBeta_def, Real.sq_sqrt (genBeta_sq_nonneg hQ hSl hA hlam)]; linarith
  have hw : w = Q_lam⁻¹ *ᵥ (p - A *ᵥ z) := by
    dsimp only [w, z, Q_lam, M_lam]
    rw [genCovMat_def, Matrix.sub_mulVec, Matrix.mulVec_sub]
    congr 1
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hQw : Q_lam *ᵥ w = p - A *ᵥ z := by
    rw [hw, Matrix.mulVec_mulVec, posDef_mul_inv hQ_pd, Matrix.one_mulVec]
  have hAw : Aᵀ *ᵥ w = 0 := by rw [hw, Matrix.mulVec_sub, Matrix.mulVec_sub,
    show Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ (A *ᵥ z)) = M_lam *ᵥ z by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl, show M_lam *ᵥ z =
      Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p) by dsimp only [z, M_lam]; rw [Matrix.mulVec_mulVec,
        posDef_mul_inv hM_pd, Matrix.one_mulVec], sub_self]
  have hpw : p ⬝ᵥ w = w ⬝ᵥ (Q_lam *ᵥ w) := by rw [show p ⬝ᵥ w = (p - A *ᵥ z) ⬝ᵥ w +
    (A *ᵥ z) ⬝ᵥ w by rw [sub_dotProduct]; ring, hQw, dotProduct_comm (A *ᵥ z),
    dotProduct_transpose_mulVec A, hAw, zero_dotProduct, add_zero, dotProduct_comm]
  have hpr : p ⬝ᵥ r = w ⬝ᵥ (Q_lam *ᵥ r) := by rw [show p ⬝ᵥ r = (p - A *ᵥ z) ⬝ᵥ r +
    (A *ᵥ z) ⬝ᵥ r by rw [sub_dotProduct]; ring, ← hQw, dotProduct_comm (A *ᵥ z),
    dotProduct_transpose_mulVec A, hAr, zero_dotProduct, add_zero, dotProduct_comm,
    dotProduct_mulVec_symm (posSemidef_transpose hQ_pd.posSemidef) r w]
  have hcs := hQ_pd.posSemidef.dotProduct_mulVec_nonneg (w - r)
  simp only [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_mulVec_symm (posSemidef_transpose hQ_pd.posSemidef) r w] at hcs
  have hp_eq : p ⬝ᵥ α = p ⬝ᵥ m_lam + p ⬝ᵥ r := by
    rw [← dotProduct_add, show m_lam + r = α by dsimp only [r]; abel]
  rw [genConvexDualObj_def]; linarith

/-- **Theorem 3 — Strong Duality** (`\label{thm:app_optimal_invex}`, `main.tex:1440–1443`):
Under Assumptions 3–5 and injectivity of `A`, `\overline{α}_p = \inf_{\phi \in \Omega}
\tilde{d}_\alpha(\phi)`. -/
theorem genWorstCaseBound_eq_sInf_genInvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {hm : 0 < m} (ht : GenInvexTrafo m hm) :
    genWorstCaseBound p A y Q Γ =
      sInf { d : ℝ | ∃ φ ∈ ht.Ω, d = genInvexDualObj p A y Q Γ (ht.ρ φ) } := by
  have ⟨α₀, hα₀_eq, hα₀_lt⟩ := hSl
  have hweak_lam : ∀ {lam : Fin m → ℝ}, lam ∈ genPosOrthant m →
      genWorstCaseBound p A y Q Γ ≤ genConvexDualObj p A y Q Γ lam := fun hlam ↦ by
    rw [genWorstCaseBound_def]; exact csSup_le (Set.Nonempty.image _ ⟨α₀, ⟨hα₀_eq, fun j ↦
      (hα₀_lt j).le⟩⟩) fun _ ⟨α, hα, h⟩ ↦ h ▸ feasible_eval_le_genConvexDualObj p hQ hSl hA hlam hα
  have hweak_invex : ∀ {lam : Fin m → ℝ}, lam ∈ genPosOrthant m →
      genWorstCaseBound p A y Q Γ ≤ genInvexDualObj p A y Q Γ lam := fun hlam ↦ by
    rw [← sInf_genConvexDualObj_smul_eq_genInvexDualObj p hQ hSl hA hlam]
    exact le_csInf ⟨_, 1, zero_lt_one, rfl⟩ fun _ ⟨κ, hκ, h⟩ ↦
      h ▸ hweak_lam fun j ↦ mul_pos hκ (hlam j)
  have hlam1 : (fun _ : Fin m ↦ (1 : ℝ)) ∈ genPosOrthant m := fun _ ↦ zero_lt_one
  have hS_phi_bdd : BddBelow { d : ℝ | ∃ φ ∈ ht.Ω, d = genInvexDualObj p A y Q Γ (ht.ρ φ) } :=
    ⟨genWorstCaseBound p A y Q Γ, by rintro _ ⟨φ, hφ, rfl⟩; exact hweak_invex (ht.rho_pos φ hφ)⟩
  rw [genWorstCaseBound_eq_sInf_genConvexDualObj p hQ hSl hA]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ht.φ_lam _, ht.phi_mem _ hlam1, rfl⟩ fun _ ⟨φ, hφ, h⟩ ↦ ?_
    rw [h, ← genWorstCaseBound_eq_sInf_genConvexDualObj p hQ hSl hA]
    exact hweak_invex (ht.rho_pos φ hφ)
  · refine le_csInf ⟨_, _, hlam1, rfl⟩ fun _ ⟨lam, hlam, h⟩ ↦ ?_
    rw [h]; have hφ := ht.phi_mem lam hlam
    have hinv_le : genInvexDualObj p A y Q Γ (ht.ρ (ht.φ_lam lam)) ≤
        genConvexDualObj p A y Q Γ lam := by
      conv_rhs => rw [← ht.recon lam hlam]
      rw [← sInf_genConvexDualObj_smul_eq_genInvexDualObj p hQ hSl hA (ht.rho_pos _ hφ)]
      exact csInf_le ⟨genWorstCaseBound p A y Q Γ, by
        rintro _ ⟨κ, hκ, rfl⟩; exact hweak_lam fun j ↦ mul_pos hκ (ht.rho_pos _ hφ j)⟩
        ⟨ht.κ_lam lam, ht.kappa_pos lam hlam, rfl⟩
    exact (csInf_le hS_phi_bdd ⟨ht.φ_lam lam, hφ, rfl⟩).trans hinv_le

end PartialInfimumAndDuality

/-! ### Smoothness and Invexity of `\tilde{d}_\alpha(\phi)` -/

section SmoothnessAndInvexity

variable {n_α n m : ℕ}

/-- Smoothness (Fréchet differentiability) of the radial invex dual objective
`genInvexDualObj p A y Q Γ` at every `λ₀ ∈ ℝ_{>0}^m` when `0 < m`. -/
theorem differentiableAt_genInvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    (hm : 0 < m) {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant m) :
    DifferentiableAt ℝ (genInvexDualObj p A y Q Γ) lam₀ := by
  have hmean := differentiableAt_genMeanVec_dot p y hQ hA hlam₀
  have hbeta : DifferentiableAt ℝ (genBeta A y Q Γ) lam₀ := by
    rw [show genBeta A y Q Γ = fun lam ↦ Real.sqrt ((genBeta A y Q Γ lam) ^ 2) from
      funext fun lam ↦ (Real.sqrt_sq (by rw [genBeta_def]; exact Real.sqrt_nonneg _)).symm]
    exact (differentiableAt_genBeta_sq hQ hSl hA hlam₀).sqrt
      (ne_of_gt (sq_pos_of_pos (genBeta_pos hQ hSl hA hlam₀ hm)))
  have hsqrt_cov : DifferentiableAt ℝ
      (fun lam ↦ Real.sqrt (p ⬝ᵥ (genCovMat A Q lam *ᵥ p))) lam₀ := by
    by_cases hmem : ∃ z : Fin n → ℝ, p = A *ᵥ z
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [(isOpen_genPosOrthant m).mem_nhds hlam₀] with lam hlam
        rw [(quadForm_genCovMat_eq_zero_iff_mem_range hQ hA hlam p).mpr hmem, Real.sqrt_zero])
    · have hnn : 0 ≤ p ⬝ᵥ (genCovMat A Q lam₀ *ᵥ p) := by
        simpa [star_trivial] using (genCovMat_posSemidef hQ hA hlam₀).dotProduct_mulVec_nonneg p
      have hpos : 0 < p ⬝ᵥ (genCovMat A Q lam₀ *ᵥ p) := lt_of_le_of_ne hnn
        (Ne.symm (mt (quadForm_genCovMat_eq_zero_iff_mem_range hQ hA hlam₀ p).mp hmem))
      exact (differentiableAt_genCovMat_quad p hQ hA hlam₀).sqrt (ne_of_gt hpos)
  rw [show genInvexDualObj p A y Q Γ = fun lam ↦ p ⬝ᵥ genMeanVec A y Q lam +
      genBeta A y Q Γ lam * Real.sqrt (p ⬝ᵥ (genCovMat A Q lam *ᵥ p)) from
    funext fun lam ↦ genInvexDualObj_def ..]
  exact hmean.add (hbeta.mul hsqrt_cov)

/-- Fréchet differentiability of `\tilde{d}_\alpha(\phi)` at every `\phi_0 \in \Omega`. -/
theorem differentiableAt_genInvexDualObj_comp (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {hm : 0 < m} (ht : GenInvexTrafo m hm) {φ₀ : Fin (m - 1) → ℝ} (hφ₀ : φ₀ ∈ ht.Ω) :
    DifferentiableAt ℝ (fun φ ↦ genInvexDualObj p A y Q Γ (ht.ρ φ)) φ₀ :=
  (differentiableAt_genInvexDualObj p hQ hSl hA hm (ht.rho_pos φ₀ hφ₀)).comp φ₀
    (ht.rho_diff.differentiableAt (ht.isOpen_Ω.mem_nhds hφ₀))

/-- Smoothness (`DifferentiableOn`) of `\tilde{d}_\alpha(\phi)` on `\Omega`. -/
theorem differentiableOn_genInvexDualObj_comp (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {hm : 0 < m} (ht : GenInvexTrafo m hm) :
    DifferentiableOn ℝ (fun φ ↦ genInvexDualObj p A y Q Γ (ht.ρ φ)) ht.Ω :=
  fun _ hφ ↦ (differentiableAt_genInvexDualObj_comp p hQ hSl hA ht hφ).differentiableWithinAt

private theorem genInvexDualObj_comp_min_of_fderiv_zero_not_mem_range (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {hm : 0 < m} (ht : GenInvexTrafo m hm) {φ_star : Fin (m - 1) → ℝ} (hφ_star : φ_star ∈ ht.Ω)
    (hgrad : fderiv ℝ (fun φ ↦ genInvexDualObj p A y Q Γ (ht.ρ φ)) φ_star = 0)
    (hmem : ¬ ∃ z : Fin n → ℝ, p = A *ᵥ z) :
    ∀ φ ∈ ht.Ω,
      genInvexDualObj p A y Q Γ (ht.ρ φ_star) ≤ genInvexDualObj p A y Q Γ (ht.ρ φ) := by
  intro φ hφ
  let lam_star := ht.ρ φ_star; have hlam_star := ht.rho_pos φ_star hφ_star
  let v_star := p ⬝ᵥ (genCovMat A Q lam_star *ᵥ p); let β_star := genBeta A y Q Γ lam_star
  have hv_pos : 0 < v_star := lt_of_le_of_ne (by simpa [star_trivial] using
    (genCovMat_posSemidef hQ hA hlam_star).dotProduct_mulVec_nonneg p)
    (Ne.symm (mt (quadForm_genCovMat_eq_zero_iff_mem_range hQ hA hlam_star p).mp hmem))
  have hβ_pos : 0 < β_star := genBeta_pos hQ hSl hA hlam_star hm
  let κ_star := Real.sqrt v_star / β_star
  have hκ_star : 0 < κ_star := div_pos (Real.sqrt_pos.mpr hv_pos) hβ_pos
  have hρ_at := ht.rho_diff.differentiableAt (ht.isOpen_Ω.mem_nhds hφ_star)
  let M_φ : (Fin (m - 1) → ℝ) → ℝ := fun ψ ↦ p ⬝ᵥ genMeanVec A y Q (ht.ρ ψ)
  let V_φ : (Fin (m - 1) → ℝ) → ℝ := fun ψ ↦ p ⬝ᵥ (genCovMat A Q (ht.ρ ψ) *ᵥ p)
  let B_φ : (Fin (m - 1) → ℝ) → ℝ := fun ψ ↦ (genBeta A y Q Γ (ht.ρ ψ)) ^ 2
  have hM_diff : DifferentiableAt ℝ M_φ φ_star :=
    (differentiableAt_genMeanVec_dot p y hQ hA hlam_star).comp φ_star hρ_at
  have hV_diff : DifferentiableAt ℝ V_φ φ_star :=
    (differentiableAt_genCovMat_quad p hQ hA hlam_star).comp φ_star hρ_at
  have hB_diff : DifferentiableAt ℝ B_φ φ_star :=
    (differentiableAt_genBeta_sq hQ hSl hA hlam_star).comp φ_star hρ_at
  have hsqB : Real.sqrt (B_φ φ_star) = β_star :=
    Real.sqrt_sq (by rw [genBeta_def]; exact Real.sqrt_nonneg _)
  have hdB_sqrt : HasFDerivAt (fun ψ ↦ Real.sqrt (B_φ ψ))
      ((1 / (2 * β_star)) • fderiv ℝ B_φ φ_star) φ_star := by
    have h1 := hB_diff.hasFDerivAt.sqrt (ne_of_gt (sq_pos_of_pos hβ_pos)); rwa [hsqB] at h1
  have hdtilde_has : HasFDerivAt (fun ψ ↦ genInvexDualObj p A y Q Γ (ht.ρ ψ))
      (fderiv ℝ M_φ φ_star +
        (Real.sqrt (B_φ φ_star) • ((1 / (2 * Real.sqrt v_star)) • fderiv ℝ V_φ φ_star) +
         Real.sqrt (V_φ φ_star) • ((1 / (2 * β_star)) • fderiv ℝ B_φ φ_star))) φ_star := by
    rw [show (fun ψ ↦ genInvexDualObj p A y Q Γ (ht.ρ ψ)) =
        fun ψ ↦ M_φ ψ + Real.sqrt (B_φ ψ) * Real.sqrt (V_φ ψ) from funext fun ψ ↦ by
      rw [genInvexDualObj_def]; dsimp only [M_φ, B_φ, V_φ]
      rw [Real.sqrt_sq (by rw [genBeta_def]; exact Real.sqrt_nonneg _)]]
    exact hM_diff.hasFDerivAt.add (hdB_sqrt.mul (hV_diff.hasFDerivAt.sqrt (ne_of_gt hv_pos)))
  have hdtilde_fderiv := hdtilde_has.fderiv; rw [hgrad] at hdtilde_fderiv
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin (m - 1) → ℝ) (p := (κ_star, φ_star))
  have hp1 : HasFDerivAt (fun q : ℝ × (Fin (m - 1) → ℝ) ↦ q.1)
      (ContinuousLinearMap.fst ℝ ℝ (Fin (m - 1) → ℝ)) (κ_star, φ_star) := hasFDerivAt_fst
  have hg1 := (hasDerivAt_inv (mul_ne_zero two_ne_zero hκ_star.ne')).comp_hasFDerivAt
    (κ_star, φ_star) (hp1.const_mul 2)
  have hF_deriv : HasFDerivAt (fun q : ℝ × (Fin (m - 1) → ℝ) ↦
      M_φ q.2 + V_φ q.2 * (2 * q.1)⁻¹ + (q.1 * 2⁻¹) * B_φ q.2)
      (0 : ℝ × (Fin (m - 1) → ℝ) →L[ℝ] ℝ) (κ_star, φ_star) := by
    refine (((hM_diff.hasFDerivAt.comp (κ_star, φ_star) hsnd).add
      ((hV_diff.hasFDerivAt.comp (κ_star, φ_star) hsnd).mul hg1)).add
      ((hp1.mul_const (2⁻¹ : ℝ)).mul (hB_diff.hasFDerivAt.comp (κ_star, φ_star) hsnd))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δκ, δφ⟩ ↦ ?_)
    have hd0 := congrArg (fun f : (Fin (m - 1) → ℝ) →L[ℝ] ℝ ↦ f δφ) hdtilde_fderiv.symm
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', Function.comp_apply,
      zero_apply] at hd0 ⊢
    have hcoeff1 : V_φ φ_star * (-((2 * κ_star) ^ 2)⁻¹ * (2 * δκ)) + B_φ φ_star * (2⁻¹ * δκ) =
        0 := by
      dsimp only [V_φ, B_φ, κ_star, lam_star]
      change v_star * (-((2 * (Real.sqrt v_star / β_star)) ^ 2)⁻¹ * (2 * δκ)) +
        β_star ^ 2 * (2⁻¹ * δκ) = 0
      field_simp [(Real.sqrt_pos.mpr hv_pos).ne', hβ_pos.ne']; rw [Real.sq_sqrt hv_pos.le]; ring
    have hcoeffV : (2 * κ_star)⁻¹ = Real.sqrt (B_φ φ_star) * (1 / (2 * Real.sqrt v_star)) := by
      rw [hsqB]; dsimp only [κ_star]; field_simp [(Real.sqrt_pos.mpr hv_pos).ne', hβ_pos.ne']
    have hcoeffB : κ_star * 2⁻¹ = Real.sqrt (V_φ φ_star) * (1 / (2 * β_star)) := by
      dsimp only [κ_star, V_φ, v_star, lam_star]; ring
    rw [hcoeffV, hcoeffB]; simp only [one_div, mul_inv] at hd0 ⊢; linear_combination hcoeff1 + hd0
  let ψ : ℝ × (Fin (m - 1) → ℝ) → (Fin m → ℝ) := fun q ↦ q.1 • ht.ρ q.2
  have hU_open : IsOpen { q : ℝ × (Fin (m - 1) → ℝ) | 0 < q.1 ∧ q.2 ∈ ht.Ω } :=
    (isOpen_lt continuous_const continuous_fst).inter (ht.isOpen_Ω.preimage continuous_snd)
  have hcomp_deriv : HasFDerivAt (genConvexDualObj p A y Q Γ ∘ ψ)
      (0 : ℝ × (Fin (m - 1) → ℝ) →L[ℝ] ℝ) (κ_star, φ_star) :=
    hF_deriv.congr_of_eventuallyEq (by
      filter_upwards [hU_open.mem_nhds ⟨hκ_star, hφ_star⟩] with q hq
      dsimp only [Function.comp_apply, ψ, M_φ, V_φ, B_φ]
      rw [genConvexDualObj_smul p hq.1 (ht.ρ q.2), div_eq_mul_inv, div_eq_mul_inv])
  let L : ℝ × (Fin (m - 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    κ_star • ((fderiv ℝ ht.ρ φ_star).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (m - 1) → ℝ))) +
      (ContinuousLinearMap.fst ℝ ℝ (Fin (m - 1) → ℝ)).smulRight (ht.ρ φ_star)
  have hL_surj : Function.Surjective L := fun w ↦ by
    obtain ⟨⟨δκ, δφ'⟩, hw⟩ := (ht.jac_bijective φ_star hφ_star).surjective w
    refine ⟨(δκ, κ_star⁻¹ • δφ'), ?_⟩
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', map_smul, smul_smul, mul_inv_cancel₀ hκ_star.ne', one_smul]
    simpa only [add_comm] using hw
  let μ_star := κ_star • lam_star
  have hμ_star : μ_star ∈ genPosOrthant m := fun j ↦ mul_pos hκ_star (hlam_star j)
  have hd_at := (differentiableAt_genConvexDualObj p hQ hSl hA hμ_star).hasFDerivAt
  have hcomp0 : (fderiv ℝ (genConvexDualObj p A y Q Γ) μ_star).comp L = 0 :=
    (hd_at.comp (κ_star, φ_star)
      (hasFDerivAt_fst.smul (hρ_at.hasFDerivAt.comp (κ_star, φ_star) hsnd))).unique hcomp_deriv
  have hd0 : HasFDerivAt (genConvexDualObj p A y Q Γ) (0 : (Fin m → ℝ) →L[ℝ] ℝ) μ_star :=
    hd_at.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      obtain ⟨q, rfl⟩ := hL_surj w
      exact congrArg (fun f : ℝ × (Fin (m - 1) → ℝ) →L[ℝ] ℝ ↦ f q) hcomp0)
  have hglobal := convexOn_isMinOn_of_hasFDerivAt_zero
    (convexOn_genConvexDualObj p hQ hSl hA) hμ_star hd0
  have hval_star : genConvexDualObj p A y Q Γ μ_star = genInvexDualObj p A y Q Γ (ht.ρ φ_star) :=
    by dsimp only [μ_star, lam_star]
       rw [genConvexDualObj_smul p hκ_star (ht.ρ φ_star), genInvexDualObj_def]
       exact radial_scalar_at_opt _ v_star β_star hv_pos hβ_pos.ne'
  rw [← hval_star, ← sInf_genConvexDualObj_smul_eq_genInvexDualObj p hQ hSl hA (ht.rho_pos φ hφ)]
  exact le_csInf ⟨_, (1 : ℝ), zero_lt_one, rfl⟩ fun _ ⟨κ, hκ, h⟩ ↦
    h ▸ hglobal _ fun j ↦ mul_pos hκ (ht.rho_pos φ hφ j)

/-- **Theorem 3 — Invexity** (`\label{thm:app_optimal_invex}`, `main.tex:1444`, `1501–1569`):
For every `\phi^\star \in \Omega`, `\phi^\star` is a global minimizer of
`\tilde{d}_\alpha(\phi)` on `\Omega` if and only if
`fderiv ℝ (fun \phi \mapsto \tilde{d}_\alpha(\phi)) \phi^\star = 0`. -/
theorem genInvexDualObj_comp_invex_iff (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {hm : 0 < m} (ht : GenInvexTrafo m hm) {φ_star : Fin (m - 1) → ℝ}
    (hφ_star : φ_star ∈ ht.Ω) :
    (∀ φ ∈ ht.Ω,
        genInvexDualObj p A y Q Γ (ht.ρ φ_star) ≤ genInvexDualObj p A y Q Γ (ht.ρ φ)) ↔
      fderiv ℝ (fun φ ↦ genInvexDualObj p A y Q Γ (ht.ρ φ)) φ_star = 0 := by
  constructor
  · intro hmin
    exact (show IsLocalMin (fun φ ↦ genInvexDualObj p A y Q Γ (ht.ρ φ)) φ_star from by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [ht.isOpen_Ω.mem_nhds hφ_star] with φ hφ; exact hmin φ hφ).fderiv_eq_zero
  · intro hgrad φ hφ
    by_cases hmem : ∃ z : Fin n → ℝ, p = A *ᵥ z
    · obtain ⟨z, rfl⟩ := hmem
      have hconst : ∀ {lam : Fin m → ℝ}, lam ∈ genPosOrthant m →
          genInvexDualObj (A *ᵥ z) A y Q Γ lam = z ⬝ᵥ y := fun {lam} hlam ↦ by
        have hmean : (A *ᵥ z) ⬝ᵥ genMeanVec A y Q lam = z ⬝ᵥ y := by
          rw [genMeanVec_def, dotProduct_comm, dotProduct_transpose_mulVec A,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← genMMat_def, Matrix.mulVec_mulVec,
            posDef_mul_inv (genMMat_posDef hQ hA hlam), Matrix.one_mulVec, dotProduct_comm]
        rw [genInvexDualObj_def, hmean,
          (quadForm_genCovMat_eq_zero_iff_mem_range hQ hA hlam (A *ᵥ z)).mpr ⟨z, rfl⟩,
          Real.sqrt_zero, mul_zero, add_zero]
      rw [hconst (ht.rho_pos φ_star hφ_star), hconst (ht.rho_pos φ hφ)]
    · exact genInvexDualObj_comp_min_of_fderiv_zero_not_mem_range p hQ hSl hA ht hφ_star hgrad
        hmem φ hφ

/-- **Theorem 3 — Invexity (`IsDiffInvexOn`)** (`\label{thm:app_optimal_invex}`,
`main.tex:1444`, `1501–1569`): `\tilde{d}_\alpha(\phi)` is differentiably invex on `\Omega`. -/
theorem genInvexDualObj_comp_isDiffInvexOn (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {hm : 0 < m} (ht : GenInvexTrafo m hm) :
    VariationalAnalysis.IsDiffInvexOn ht.Ω (fun φ ↦ genInvexDualObj p A y Q Γ (ht.ρ φ)) := by
  rw [VariationalAnalysis.isDiffInvexOn_iff]
  exact ⟨differentiableOn_genInvexDualObj_comp p hQ hSl hA ht, fun φ_star hφ_star hcrit ↦
    isMinOn_iff.mpr ((genInvexDualObj_comp_invex_iff p hQ hSl hA ht hφ_star).mpr hcrit)⟩

/-- When `\Omega = Set.univ`, `\tilde{d}_\alpha(\phi)` is globally differentiably invex
(`VariationalAnalysis.IsDiffInvex`). -/
theorem genInvexDualObj_comp_isDiffInvex (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec)
    {hm : 0 < m} (ht : GenInvexTrafo m hm) (hΩ : ht.Ω = Set.univ) :
    VariationalAnalysis.IsDiffInvex (fun φ ↦ genInvexDualObj p A y Q Γ (ht.ρ φ)) :=
  (VariationalAnalysis.isDiffInvexOn_univ (differentiableOn_univ.mp
    (hΩ ▸ differentiableOn_genInvexDualObj_comp p hQ hSl hA ht))).mp
    (hΩ ▸ genInvexDualObj_comp_isDiffInvexOn p hQ hSl hA ht)

end SmoothnessAndInvexity

/-! ### Concrete Non-Degenerate Generalized Witness -/

section ConcreteGeneralizedWitness

/-- Concrete non-degenerate joint witness (`n_α = 3`, `n = 1`, `m = 3`) with three coupled
singular PSD noise matrices summing to a positive definite matrix and a strictly feasible
Slater point, simultaneously verifying `GenNoiseAssump`, `GenSlaterAssump`, injectivity of `A`,
strong duality for both the convex and radial invex duals (`thm1Trafo 2`), and differential
invexity of the log-transformed dual objective (`logTrafo 2`). -/
theorem concrete_generalized_witness :
    let Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![Matrix.of ![![(1 : ℝ), 1 / 2, 0], ![1 / 2, 1, 0], ![0, 0, 0]],
        Matrix.of ![![0, 0, 0], ![0, (1 : ℝ), 1 / 2], ![0, 1 / 2, 1]],
        Matrix.of ![![(1 : ℝ), 0, -(1 / 2)], ![0, 0, 0], ![-(1 / 2), 0, 1]]]
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1], ![0]]
    let y : Fin 1 → ℝ := ![1]
    let Γ : Fin 3 → ℝ := ![2, 2, 2]
    let p : Fin 3 → ℝ := ![1, 0, 1]
    GenNoiseAssump Q ∧
      GenSlaterAssump A y Q Γ ∧
      Function.Injective A.mulVec ∧
      genWorstCaseBound p A y Q Γ =
        sInf { d : ℝ | ∃ lam ∈ genPosOrthant 3, d = genConvexDualObj p A y Q Γ lam } ∧
      genWorstCaseBound p A y Q Γ =
        sInf { d : ℝ | ∃ φ ∈ (thm1Trafo 2).Ω,
          d = genInvexDualObj p A y Q Γ ((thm1Trafo 2).ρ φ) } ∧
      VariationalAnalysis.IsDiffInvexOn (logTrafo 2).Ω
        (fun φ ↦ genInvexDualObj p A y Q Γ ((logTrafo 2).ρ φ)) := by
  intro Q A y Γ p
  have hpsd : ∀ j : Fin 3, (Q j).PosSemidef := by
    intro j
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [Q]
    · fin_cases j
      · simp [Q, dotProduct, mulVec, Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0 + v 1 / 2), sq_nonneg (v 1)]
      · simp [Q, dotProduct, mulVec, Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 1 + v 2 / 2), sq_nonneg (v 2)]
      · simp [Q, dotProduct, mulVec, Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0 - v 2 / 2), sq_nonneg (v 2)]
  have hpd : (∑ j : Fin 3, Q j).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Q, Fin.sum_univ_three]
    · have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hv
        ext i
        fin_cases i <;> simp [h_all]
      have hquad : star v ⬝ᵥ ((∑ j : Fin 3, Q j) *ᵥ v) =
          2 * v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + v 0 * v 1 - v 0 * v 2 + v 1 * v 2 := by
        simp [Q, dotProduct, mulVec, Fin.sum_univ_three]; ring
      rw [hquad]
      rcases hv_ne with h0 | h1 | h2
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 / 2 + v 1),
          sq_nonneg (v 1 + v 2 / 2), sq_nonneg (v 0 - v 2 / 2), sq_nonneg (v 2)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1 / 2),
          sq_nonneg (v 1 + v 2 / 2), sq_nonneg (v 0 - v 2 / 2), sq_nonneg (v 2)]
      · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0 + v 1 / 2),
          sq_nonneg (v 1 + v 2 / 2), sq_nonneg (v 0 - v 2 / 2), sq_nonneg (v 1)]
  have hQ : GenNoiseAssump Q := ⟨hpsd, hpd⟩
  have hSl : GenSlaterAssump A y Q Γ := by
    let α₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    refine ⟨α₀, ?_, fun j ↦ ?_⟩
    · ext i
      fin_cases i
      simp [A, y, α₀, mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · fin_cases j <;> simp [Q, Γ, α₀, dotProduct, mulVec, Fin.sum_univ_three] <;> norm_num
  have hA : Function.Injective A.mulVec := fun u v huv ↦ by
    ext i
    fin_cases i
    simpa [A, mulVec, dotProduct] using congr_fun huv 0
  exact ⟨hQ, hSl, hA,
    genWorstCaseBound_eq_sInf_genConvexDualObj p hQ hSl hA,
    genWorstCaseBound_eq_sInf_genInvexDualObj p hQ hSl hA (thm1Trafo 2),
    genInvexDualObj_comp_isDiffInvexOn p hQ hSl hA (logTrafo 2)⟩

end ConcreteGeneralizedWitness

end Papers.arxiv_2603_16481
