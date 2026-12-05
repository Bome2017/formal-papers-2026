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

public import Papers.arxiv_2603_16481.GeneralizedDefs

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Generalized Convex Dual Formulation and Strong Duality (Appendix E.2, Theorem 2)

This module formalizes Appendix E.2 (`\label{sec:app_general_convex}`, Theorem 2
`\label{thm:app_optimal_convex}`, `main.tex:1209–1374`) of Lahr et al. (2026)
(`arXiv:2603.16481v3`) under standard Lean axioms.
-/

public section

open Matrix Set
open scoped ComplexOrder Topology

namespace Papers.arxiv_2603_16481

section PrivateHelpers

private theorem posDef_mul_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private theorem posDef_inv_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private theorem posSemidef_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]

private theorem dotProduct_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M)
    (u v : Fin n → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

private theorem dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem sq_apply_le_quad_mul_inv_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (v : Fin n → ℝ) (k : Fin n) :
    0 < A⁻¹ k k ∧ (v k) ^ 2 ≤ (v ⬝ᵥ (A *ᵥ v)) * (A⁻¹ k k) := by
  classical
  let e : Fin n → ℝ := Pi.single k 1
  have hee : (A⁻¹ *ᵥ e) ⬝ᵥ e = A⁻¹ k k := by simp [e, dotProduct_single]
  have hdiag : 0 < A⁻¹ k k := by
    simpa [star_trivial, dotProduct_comm e, hee] using
      (Matrix.posDef_iff_dotProduct_mulVec.mp hA.inv).2 (x := e) fun h ↦ by
        simpa [e] using congr_fun h k
  have hcross : (A⁻¹ *ᵥ e) ⬝ᵥ (A *ᵥ v) = v k := by
    rw [dotProduct_mulVec_symm (posSemidef_transpose hA.posSemidef), Matrix.mulVec_mulVec,
      posDef_mul_inv hA, Matrix.one_mulVec]; simp [e, dotProduct_single]
  set t := -(v k) / (A⁻¹ k k)
  have hz := hA.posSemidef.dotProduct_mulVec_nonneg (v + t • (A⁻¹ *ᵥ e))
  simp only [star_trivial, mulVec_add, mulVec_smul, Matrix.mulVec_mulVec, posDef_mul_inv hA,
    Matrix.one_mulVec, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hcross, hee] at hz
  simp only [e, dotProduct_single, mul_one] at hz
  have hsimp : (v ⬝ᵥ (A *ᵥ v) + t * v k + (t * v k + t * (t * A⁻¹ k k))) * A⁻¹ k k =
      (v ⬝ᵥ (A *ᵥ v)) * (A⁻¹ k k) - (v k) ^ 2 := by
    dsimp only [t]; field_simp [hdiag.ne']; ring
  exact ⟨hdiag, by linarith [mul_nonneg hz hdiag.le]⟩

private theorem convexOn_quadForm_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) : ConvexOn ℝ Set.univ (fun u : Fin n → ℝ ↦ u ⬝ᵥ (P *ᵥ u)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hsym := dotProduct_mulVec_symm (posSemidef_transpose hP)
  have hdiff := hP.dotProduct_mulVec_nonneg (u - v)
  simp only [star_trivial, mulVec_sub, dotProduct_sub, sub_dotProduct, hsym v u] at hdiff
  have hcomb : (a • u + b • v) ⬝ᵥ (P *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (P *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (P *ᵥ v)) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct,
      smul_dotProduct, smul_eq_mul, hsym v u]; ring
  have hq := mul_nonneg (mul_nonneg ha hb) hdiff; simp only [smul_eq_mul]
  linear_combination hcomb + hq - (u ⬝ᵥ (P *ᵥ u)) * (by nlinarith : a - a ^ 2 = a * b) -
    (v ⬝ᵥ (P *ᵥ v)) * (by nlinarith : b - b ^ 2 = a * b)

private theorem mem_range_mulVec_of_orthogonal_ker {n_α n : ℕ} {A : Matrix (Fin n_α) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {v : Fin n_α → ℝ}
    (hv : ∀ d : Fin n_α → ℝ, Aᵀ *ᵥ d = 0 → v ⬝ᵥ d = 0) : ∃ nu : Fin n → ℝ, v = A *ᵥ nu := by
  have hATA : (Aᵀ * A).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self A hA
  let nu := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ v)
  have hker : Aᵀ *ᵥ (v - A *ᵥ nu) = 0 := by
    dsimp only [nu]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      posDef_mul_inv hATA, Matrix.one_mulVec, sub_self]
  have hd0 : (v - A *ᵥ nu) ⬝ᵥ (v - A *ᵥ nu) = 0 := by
    rw [sub_dotProduct, hv _ hker, dotProduct_comm, dotProduct_transpose_mulVec, hker,
      zero_dotProduct, sub_zero]
  exact ⟨nu, sub_eq_zero.mp (dotProduct_self_eq_zero.mp hd0)⟩

private theorem linear_eq_zero_of_quad_nonneg (c₁ c₂ : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t * c₁ + t ^ 2 * c₂) : c₁ = 0 := by
  by_contra hne; set M : ℝ := |c₂| + 1; have hM : 0 < M := by positivity
  have hqt := h (-c₁ / (2 * M))
  have hfac : (-c₁ / (2 * M)) * c₁ + (-c₁ / (2 * M)) ^ 2 * c₂ =
      (c₁ ^ 2 / (4 * M ^ 2)) * (-2 * M + c₂) := by field_simp [hM.ne']; ring
  have hdiv : 0 < c₁ ^ 2 / (4 * M ^ 2) := div_pos (sq_pos_of_ne_zero hne) (by positivity)
  nlinarith [mul_neg_of_pos_of_neg hdiv (by linarith [le_abs_self c₂] : -2 * M + c₂ < 0)]

private theorem differentiableAt_finset_prod {m : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin m → ℝ) → ℝ} {x₀ : Fin m → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x₀) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]; exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiableAt_matrix_inv_entry {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : (Fin m → ℝ) → Matrix ι ι ℝ} {lam₀ : Fin m → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun lam ↦ M lam i j) lam₀)
    (hunit : IsUnit (M lam₀)) (a b : ι) : DifferentiableAt ℝ (fun lam ↦ (M lam)⁻¹ a b) lam₀ := by
  have hdet : DifferentiableAt ℝ (fun lam ↦ (M lam).det) lam₀ := by
    simp only [Matrix.det_apply]; exact DifferentiableAt.fun_sum fun τ _ ↦
      (differentiableAt_finset_prod Finset.univ fun i _ ↦ hM (τ i) i).const_smul _
  have hadj : DifferentiableAt ℝ (fun lam ↦ (M lam).adjugate a b) lam₀ := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun τ _ ↦ DifferentiableAt.const_smul
      (differentiableAt_finset_prod Finset.univ fun i _ ↦ by
        by_cases htb : τ i = b <;>
          simp [Matrix.updateRow_apply, htb, differentiableAt_const, hM]) _
  simp_rw [show ∀ lam, (M lam)⁻¹ a b = (M lam).det⁻¹ * (M lam).adjugate a b from fun lam ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact (hdet.inv (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))).mul hadj

end PrivateHelpers

section GeneralizedDualPositivity

variable {n_α n m : ℕ}

/-- The open positive orthant `ℝ_{>0}^m` is an open subset of `ℝ^m`. -/
theorem isOpen_genPosOrthant (m : ℕ) : IsOpen (genPosOrthant m) := by
  rw [show genPosOrthant m = ⋂ j : Fin m, { lam : Fin m → ℝ | 0 < lam j } by ext; simp]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

/-- Under Assumption 3, `Q_λ = ∑_{j=1}^m λ_j Q_j` is positive definite for every
`λ ∈ ℝ_{>0}^m`. -/
theorem genQMat_posDef {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ}
    (hQ : GenNoiseAssump Q) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    (genQMat Q lam).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(by rw [genQMat_def]; exact
    (Matrix.posSemidef_sum Finset.univ fun j _ ↦ (hQ.1 j).smul (hlam j).le).isHermitian),
    fun v hv ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, 0 < v ⬝ᵥ (Q j₀ *ᵥ v) := by
    by_contra! hall; have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ.2).2 hv
    simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum] at hpos
    linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hall j]
  have hrest := Finset.sum_nonneg (s := Finset.univ.erase j₀) fun j _ ↦
    mul_nonneg (hlam j).le (by simpa using (hQ.1 j).dotProduct_mulVec_nonneg v)
  simp only [star_trivial, genQMat_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; linarith [mul_pos (hlam j₀) hj₀]

/-- Under Assumption 3 and injectivity of `A`, `M_λ = Aᵀ Q_λ⁻¹ A` is positive definite for every
`λ ∈ ℝ_{>0}^m`. -/
theorem genMMat_posDef {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    (genMMat A Q lam).PosDef := by
  rw [genMMat_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (genQMat_posDef hQ hlam).inv.conjTranspose_mul_mul_same hA

private theorem quadForm_genMMat_inv_le_slater {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y) ≤
      ∑ j : Fin m, lam j * ((Classical.choose hSl) ⬝ᵥ (Q j *ᵥ Classical.choose hSl)) := by
  let α₀ := Classical.choose hSl; have hα₀ := Classical.choose_spec hSl
  have hQ_pd := genQMat_posDef hQ hlam; have hM_pd := genMMat_posDef hQ hA hlam
  let Q_lam := genQMat Q lam; let M_lam := genMMat A Q lam
  let m_lam := Q_lam⁻¹ *ᵥ (A *ᵥ (M_lam⁻¹ *ᵥ y)); let r := α₀ - m_lam
  have hAm : Aᵀ *ᵥ m_lam = y := by
    dsimp only [m_lam, Q_lam, M_lam]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← genMMat_def, Matrix.mulVec_mulVec, posDef_mul_inv hM_pd, Matrix.one_mulVec]
  have hQm : Q_lam *ᵥ m_lam = A *ᵥ (M_lam⁻¹ *ᵥ y) := by
    dsimp only [m_lam]; rw [Matrix.mulVec_mulVec, posDef_mul_inv hQ_pd, Matrix.one_mulVec]
  have hrQm : r ⬝ᵥ (Q_lam *ᵥ m_lam) = 0 := by
    rw [hQm, dotProduct_transpose_mulVec A, show Aᵀ *ᵥ r = 0 by
      dsimp only [r]; rw [Matrix.mulVec_sub, hα₀.1, hAm, sub_self], zero_dotProduct]
  have hsplit : α₀ ⬝ᵥ (Q_lam *ᵥ α₀) = r ⬝ᵥ (Q_lam *ᵥ r) + y ⬝ᵥ (M_lam⁻¹ *ᵥ y) := by
    conv_lhs => rw [(sub_add_cancel α₀ m_lam).symm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hrQm,
      dotProduct_mulVec_symm (posSemidef_transpose hQ_pd.posSemidef) m_lam r, hrQm, hQm,
      dotProduct_transpose_mulVec A, hAm]; ring
  conv_lhs at hsplit => simp only [Q_lam, genQMat_def, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hrQr := hQ_pd.posSemidef.dotProduct_mulVec_nonneg r
  simp only [star_trivial] at hrQr; linarith

/-- Nonnegativity of `β_λ² = Γ_λ² - ‖y‖_{M_λ⁻¹}²` for every `m : ℕ` (including `m = 0`) and
`λ ∈ ℝ_{>0}^m` under Assumptions 3–4. -/
theorem genBeta_sq_nonneg {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    0 ≤ genGammaSq Γ lam - y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y) := by
  have hle : ∑ j, lam j * ((Classical.choose hSl) ⬝ᵥ (Q j *ᵥ Classical.choose hSl)) ≤
      genGammaSq Γ lam := by
    rw [genGammaSq_def]; exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ((Classical.choose_spec hSl).2 j).le (hlam j).le
  linarith [quadForm_genMMat_inv_le_slater hQ hSl hA hlam]

/-- Strict positivity of `β_λ² = Γ_λ² - ‖y‖_{M_λ⁻¹}²` when `0 < m` and `λ ∈ ℝ_{>0}^m` under
Assumptions 3–4. -/
theorem genBeta_sq_pos {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m)
    (hm : 0 < m) :
    0 < genGammaSq Γ lam - y ⬝ᵥ ((genMMat A Q lam)⁻¹ *ᵥ y) := by
  have hlt : ∑ j, lam j * ((Classical.choose hSl) ⬝ᵥ (Q j *ᵥ Classical.choose hSl)) <
      genGammaSq Γ lam := by
    rw [genGammaSq_def]; exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun j _ ↦ mul_lt_mul_of_pos_left ((Classical.choose_spec hSl).2 j) (hlam j)
  linarith [quadForm_genMMat_inv_le_slater hQ hSl hA hlam]

/-- Strict positivity of `β_λ = √(Γ_λ² - ‖y‖_{M_λ⁻¹}²)` when `0 < m` and `λ ∈ ℝ_{>0}^m` under
Assumptions 3–4. -/
theorem genBeta_pos {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m)
    (hm : 0 < m) : 0 < genBeta A y Q Γ lam :=
  Real.sqrt_pos.mpr (genBeta_sq_pos hQ hSl hA hlam hm)

private theorem genCovMat_mulVec_quad {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m)
    (p : Fin n_α → ℝ) :
    let w := genCovMat A Q lam *ᵥ p
    genQMat Q lam *ᵥ w = p - A *ᵥ ((genMMat A Q lam)⁻¹ *ᵥ (Aᵀ *ᵥ ((genQMat Q lam)⁻¹ *ᵥ p))) ∧
      p ⬝ᵥ w = w ⬝ᵥ (genQMat Q lam *ᵥ w) := by
  have hQ_pd := genQMat_posDef hQ hlam; have hM_pd := genMMat_posDef hQ hA hlam
  let Q_lam := genQMat Q lam; let M_lam := genMMat A Q lam
  let z := M_lam⁻¹ *ᵥ (Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p)); let w := genCovMat A Q lam *ᵥ p
  have hw : w = Q_lam⁻¹ *ᵥ (p - A *ᵥ z) := by
    dsimp only [w, z, Q_lam, M_lam]; rw [genCovMat_def, Matrix.sub_mulVec, Matrix.mulVec_sub]
    congr 1; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hQw : Q_lam *ᵥ w = p - A *ᵥ z := by
    rw [hw, Matrix.mulVec_mulVec, posDef_mul_inv hQ_pd, Matrix.one_mulVec]
  have hAw : Aᵀ *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_sub, show Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ (A *ᵥ z)) = M_lam *ᵥ z
      by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl, show M_lam *ᵥ z =
      Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p) by dsimp only [z, M_lam]; rw [Matrix.mulVec_mulVec,
        posDef_mul_inv hM_pd, Matrix.one_mulVec], sub_self]
  exact ⟨hQw, by rw [show p ⬝ᵥ w = (p - A *ᵥ z) ⬝ᵥ w + (A *ᵥ z) ⬝ᵥ w by rw [sub_dotProduct]; ring,
    hQw, dotProduct_comm (A *ᵥ z), dotProduct_transpose_mulVec A, hAw, zero_dotProduct, add_zero,
    dotProduct_comm]⟩

/-- The generalized GP covariance matrix `S_λ = Q_λ⁻¹ - Q_λ⁻¹ A M_λ⁻¹ Aᵀ Q_λ⁻¹` is positive
semidefinite for every `λ ∈ ℝ_{>0}^m`. -/
theorem genCovMat_posSemidef {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    (genCovMat A Q lam).PosSemidef := by
  have hQ_pd := genQMat_posDef hQ hlam; have hQinvT := posSemidef_transpose hQ_pd.inv.posSemidef
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun p ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, genCovMat_def,
      Matrix.transpose_sub, hQinvT]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQinvT,
      posSemidef_transpose (genMMat_posDef hQ hA hlam).inv.posSemidef, Matrix.mul_assoc]
  · simp only [star_trivial]; rw [(genCovMat_mulVec_quad hQ hA hlam p).2]
    simpa using hQ_pd.posSemidef.dotProduct_mulVec_nonneg (genCovMat A Q lam *ᵥ p)

/-- Kernel characterization of `S_λ`: `pᵀ S_λ p = 0` if and only if `p ∈ Range(A)`. -/
theorem quadForm_genCovMat_eq_zero_iff_mem_range {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m)
    (p : Fin n_α → ℝ) :
    p ⬝ᵥ (genCovMat A Q lam *ᵥ p) = 0 ↔ ∃ z : Fin n → ℝ, p = A *ᵥ z := by
  have hQ_pd := genQMat_posDef hQ hlam; have hM_pd := genMMat_posDef hQ hA hlam
  constructor
  · intro hp; obtain ⟨hQw, hquad⟩ := genCovMat_mulVec_quad hQ hA hlam p; rw [hp] at hquad
    have hw0 : genCovMat A Q lam *ᵥ p = 0 := by
      by_contra hne; have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ_pd).2 hne
      simp only [star_trivial] at hpos; linarith
    rw [hw0, Matrix.mulVec_zero] at hQw; exact ⟨_, eq_of_sub_eq_zero hQw.symm⟩
  · rintro ⟨z, rfl⟩; rw [show genCovMat A Q lam *ᵥ (A *ᵥ z) = 0 by
      rw [genCovMat_def, Matrix.sub_mulVec]; simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [show Aᵀ *ᵥ ((genQMat Q lam)⁻¹ *ᵥ (A *ᵥ z)) = genMMat A Q lam *ᵥ z by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← genMMat_def],
        show (genMMat A Q lam)⁻¹ *ᵥ (genMMat A Q lam *ᵥ z) = z by
          rw [Matrix.mulVec_mulVec, posDef_inv_mul hM_pd, Matrix.one_mulVec], sub_self],
      dotProduct_zero]

/-- The KKT saddle matrix `R_λ = [[Q_λ, A], [Aᵀ, 0]]` is invertible (`IsUnit`) for every
`λ ∈ ℝ_{>0}^m`. -/
theorem genSaddleMat_isUnit {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    IsUnit (genSaddleMat A Q lam) := by
  let _ := (genQMat_posDef hQ hlam).isUnit.invertible
  rw [genSaddleMat_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv, zero_sub, ← genMMat_def]
  exact (genMMat_posDef hQ hA hlam).isUnit.neg

/-- Block-matrix inverse formula for the KKT saddle matrix `R_λ⁻¹` (`main.tex:1355–1366`) via
Schur complement inversion. -/
theorem genSaddleMat_inv {A : Matrix (Fin n_α) (Fin n) ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} (hQ : GenNoiseAssump Q)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    (genSaddleMat A Q lam)⁻¹ =
      Matrix.fromBlocks (genCovMat A Q lam) ((genQMat Q lam)⁻¹ * A * (genMMat A Q lam)⁻¹)
        ((genMMat A Q lam)⁻¹ * Aᵀ * (genQMat Q lam)⁻¹) (-(genMMat A Q lam)⁻¹) := by
  let _ := (genQMat_posDef hQ hlam).isUnit.invertible
  let _ := (genMMat_posDef hQ hA hlam).isUnit.invertible
  let iNeg := (genMMat_posDef hQ hA hlam).isUnit.neg.invertible
  let _ := Invertible.copy iNeg _ (show (0 : Matrix (Fin n) (Fin n) ℝ) -
    Aᵀ * ⅟(genQMat Q lam) * A = -(genMMat A Q lam) by
    rw [Matrix.invOf_eq_nonsing_inv, zero_sub, genMMat_def])
  let _ := Matrix.fromBlocks₁₁Invertible (genQMat Q lam) A Aᵀ 0
  have hschur : ⅟((0 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * ⅟(genQMat Q lam) * A) =
      -(genMMat A Q lam)⁻¹ := by
    rw [show ⅟((0 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * ⅟(genQMat Q lam) * A) =
      ⅟(-(genMMat A Q lam)) from by congr 1, invOf_neg, Matrix.invOf_eq_nonsing_inv]
  rw [genSaddleMat_def, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq, hschur,
    Matrix.invOf_eq_nonsing_inv]; simp only [genCovMat_def, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, sub_eq_add_neg, Matrix.mul_assoc]

/-- Quadratic saddle-matrix representation of `d_α(λ)`
(`\label{eq:app_optimal_convex_similar_invex}` = `\label{eq:app_optimal_convex_quadratic}`,
`main.tex:1221–1237`). -/
theorem genConvexDualObj_eq_saddleQuad (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ)
    (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) :
    genConvexDualObj p A y Q Γ lam =
      ((Sum.elim p y) ⬝ᵥ ((genSaddleMat A Q lam)⁻¹ *ᵥ Sum.elim p y) + genGammaSq Γ lam) / 2 := by
  have hcross : y ⬝ᵥ (((genMMat A Q lam)⁻¹ * Aᵀ * (genQMat Q lam)⁻¹) *ᵥ p) =
      p ⬝ᵥ genMeanVec A y Q lam := by
    rw [genMeanVec_def, dotProduct_transpose_mulVec, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, posSemidef_transpose (genQMat_posDef hQ hlam).inv.posSemidef,
      posSemidef_transpose (genMMat_posDef hQ hA hlam).inv.posSemidef, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_comm]
  rw [genSaddleMat_inv hQ hA hlam, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  change _ = (Sum.elim p y ⬝ᵥ Sum.elim _ _ + genGammaSq Γ lam) / 2
  rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, Matrix.neg_mulVec,
    dotProduct_neg, hcross, show p ⬝ᵥ (((genQMat Q lam)⁻¹ * A * (genMMat A Q lam)⁻¹) *ᵥ y) =
      p ⬝ᵥ genMeanVec A y Q lam by rw [genMeanVec_def, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec],
    genConvexDualObj_def, genBeta_def, Real.sq_sqrt (genBeta_sq_nonneg hQ hSl hA hlam)]; ring

end GeneralizedDualPositivity

section GeneralizedStrongDualityAndConvexity

variable {n_α n m : ℕ}

section PrivateStrongDuality

variable {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
  {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}

private noncomputable def genLagrangian (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ)
    (α : Fin n_α → ℝ) (lam : Fin m → ℝ) (nu : Fin n → ℝ) : ℝ :=
  p ⬝ᵥ α - nu ⬝ᵥ (Aᵀ *ᵥ α - y) - (∑ j : Fin m, lam j * (α ⬝ᵥ (Q j *ᵥ α) - (Γ j) ^ 2)) / 2

private noncomputable def genDualFn (p : Fin n_α → ℝ) (A : Matrix (Fin n_α) (Fin n) ℝ)
    (y : Fin n → ℝ) (Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ) (Γ : Fin m → ℝ)
    (lam : Fin m → ℝ) (nu : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun α : Fin n_α → ℝ ↦ genLagrangian p A y Q Γ α lam nu)

private theorem genLagrangian_rewrite (p α : Fin n_α → ℝ) (lam : Fin m → ℝ) (nu : Fin n → ℝ) :
    genLagrangian p A y Q Γ α lam nu =
      (p - A *ᵥ nu) ⬝ᵥ α + y ⬝ᵥ nu - (α ⬝ᵥ (genQMat Q lam *ᵥ α)) / 2 + genGammaSq Γ lam / 2 := by
  rw [genLagrangian, show nu ⬝ᵥ (Aᵀ *ᵥ α - y) = (A *ᵥ nu) ⬝ᵥ α - y ⬝ᵥ nu by
    rw [dotProduct_sub, dotProduct_comm nu _, ← dotProduct_transpose_mulVec, dotProduct_comm α _,
      dotProduct_comm nu], show ∑ j : Fin m, lam j * (α ⬝ᵥ (Q j *ᵥ α) - (Γ j) ^ 2) =
      α ⬝ᵥ (genQMat Q lam *ᵥ α) - genGammaSq Γ lam by simp only [mul_sub, Finset.sum_sub_distrib,
        genQMat_def, genGammaSq_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul], sub_dotProduct]; ring

private theorem isCompact_genFeasibleSet (hQ : GenNoiseAssump Q) :
    IsCompact (genFeasibleSet A y Q Γ) := by
  rw [Metric.isCompact_iff_isClosed_bounded]; refine ⟨?_, ?_⟩
  · rw [show genFeasibleSet A y Q Γ = { α : Fin n_α → ℝ | Aᵀ *ᵥ α = y } ∩
      ⋂ j : Fin m, { α : Fin n_α → ℝ | α ⬝ᵥ (Q j *ᵥ α) ≤ (Γ j) ^ 2 } by ext; simp]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const)
  · set Qsum := ∑ j : Fin m, Q j; set C := ∑ k : Fin n_α, |Qsum⁻¹ k k|
    set R := ∑ j : Fin m, (Γ j) ^ 2
    have hC : 0 ≤ C := (by positivity); have hR : 0 ≤ R := (by positivity)
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (R * C) + 1, fun α hα ↦ ?_⟩
    rw [mem_genFeasibleSet_iff] at hα; rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
    obtain ⟨hd, hk⟩ := sq_apply_le_quad_mul_inv_diag hQ.2 α k
    have hprod : (α k) ^ 2 ≤ R * C := hk.trans (mul_le_mul (by
      simp only [Matrix.sum_mulVec, dotProduct_sum, R]
      exact Finset.sum_le_sum fun j _ ↦ hα.2 j) ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i ↦ |Qsum⁻¹ i i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ k))) hd.le hR)
    rw [Real.norm_eq_abs]; nlinarith [sq_abs (α k), Real.sq_sqrt (mul_nonneg hR hC),
      abs_nonneg (α k), Real.sqrt_nonneg (R * C)]

private theorem exists_genPrimalMaximizer (p : Fin n_α → ℝ) (hQ : GenNoiseAssump Q)
    (hSl : GenSlaterAssump A y Q Γ) :
    ∃ α_star ∈ genFeasibleSet A y Q Γ, (∀ α ∈ genFeasibleSet A y Q Γ, p ⬝ᵥ α ≤ p ⬝ᵥ α_star) ∧
      genWorstCaseBound p A y Q Γ = p ⬝ᵥ α_star := by
  obtain ⟨α₀, hα₀_eq, hα₀_lt⟩ := hSl
  have hα₀ : α₀ ∈ genFeasibleSet A y Q Γ := ⟨hα₀_eq, fun j ↦ (hα₀_lt j).le⟩
  have hcomp := isCompact_genFeasibleSet (A := A) (y := y) (Γ := Γ) hQ
  have hcont : Continuous (fun α : Fin n_α → ℝ ↦ p ⬝ᵥ α) := by fun_prop
  obtain ⟨α_star, hα_star, hmax⟩ := hcomp.exists_isMaxOn ⟨α₀, hα₀⟩ hcont.continuousOn
  refine ⟨α_star, hα_star, fun α hα ↦ isMaxOn_iff.mp hmax α hα, ?_⟩
  rw [genWorstCaseBound_def]; exact le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨α₀, hα₀⟩) fun _ ⟨α, hα, h⟩ ↦ h ▸ isMaxOn_iff.mp hmax α hα)
    (le_csSup (hcomp.image hcont).bddAbove ⟨α_star, hα_star, rfl⟩)

private theorem genDualFn_eq_closedForm (p : Fin n_α → ℝ) (hQ : GenNoiseAssump Q)
    {lam : Fin m → ℝ} (hlam : lam ∈ genPosOrthant m) (nu : Fin n → ℝ) :
    BddAbove (Set.range fun α : Fin n_α → ℝ ↦ genLagrangian p A y Q Γ α lam nu) ∧
      genDualFn p A y Q Γ lam nu =
        ((p - A *ᵥ nu) ⬝ᵥ ((genQMat Q lam)⁻¹ *ᵥ (p - A *ᵥ nu))) / 2 + y ⬝ᵥ nu +
          genGammaSq Γ lam / 2 := by
  have hQ_pd := genQMat_posDef hQ hlam; set Q_lam := genQMat Q lam
  set r := p - A *ᵥ nu; set αopt := Q_lam⁻¹ *ᵥ r
  have hcomp (α) : genLagrangian p A y Q Γ α lam nu = r ⬝ᵥ (Q_lam⁻¹ *ᵥ r) / 2 + y ⬝ᵥ nu +
      genGammaSq Γ lam / 2 - ((α - αopt) ⬝ᵥ (Q_lam *ᵥ (α - αopt))) / 2 := by
    rw [genLagrangian_rewrite]
    have hdiff : (α - αopt) ⬝ᵥ (Q_lam *ᵥ (α - αopt)) =
        α ⬝ᵥ (Q_lam *ᵥ α) - 2 * (r ⬝ᵥ α) + r ⬝ᵥ (Q_lam⁻¹ *ᵥ r) := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      rw [dotProduct_mulVec_symm (posSemidef_transpose hQ_pd.posSemidef) αopt α,
        show Q_lam *ᵥ αopt = r by
          simp only [αopt, Matrix.mulVec_mulVec, posDef_mul_inv hQ_pd, Matrix.one_mulVec],
        dotProduct_comm α r, dotProduct_comm αopt r]; ring
    rw [hdiff]; ring
  have hle (α) : genLagrangian p A y Q Γ α lam nu ≤
      r ⬝ᵥ (Q_lam⁻¹ *ᵥ r) / 2 + y ⬝ᵥ nu + genGammaSq Γ lam / 2 := by
    have hnn := hQ_pd.posSemidef.dotProduct_mulVec_nonneg (α - αopt)
    simp only [star_trivial] at hnn; linarith [hcomp α]
  refine ⟨⟨_, by rintro _ ⟨α, rfl⟩; exact hle α⟩, le_antisymm
    (csSup_le (Set.range_nonempty _) fun _ ⟨α, hα⟩ ↦ hα ▸ hle α)
    (le_csSup ⟨_, by rintro _ ⟨α, rfl⟩; exact hle α⟩ ⟨αopt, ?_⟩)⟩
  dsimp only; rw [hcomp αopt, sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_div, sub_zero]

private theorem genDualFn_eq_genConvexDualObj_add_quad (p : Fin n_α → ℝ) (hQ : GenNoiseAssump Q)
    (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ}
    (hlam : lam ∈ genPosOrthant m) (nu : Fin n → ℝ) :
    let nuStar := (genMMat A Q lam)⁻¹ *ᵥ (Aᵀ *ᵥ ((genQMat Q lam)⁻¹ *ᵥ p) - y)
    genDualFn p A y Q Γ lam nu = genConvexDualObj p A y Q Γ lam +
      ((nu - nuStar) ⬝ᵥ (genMMat A Q lam *ᵥ (nu - nuStar))) / 2 := by
  intro nuStar
  have hQ_pd := genQMat_posDef hQ hlam; have hM_pd := genMMat_posDef hQ hA hlam
  let Q_lam := genQMat Q lam; let M_lam := genMMat A Q lam; let b := Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p) - y
  have hQinvT : (Q_lam⁻¹)ᵀ = Q_lam⁻¹ := posSemidef_transpose hQ_pd.inv.posSemidef
  have hMT : M_lamᵀ = M_lam := posSemidef_transpose hM_pd.posSemidef
  have hquad_d : ((p - A *ᵥ nu) ⬝ᵥ (Q_lam⁻¹ *ᵥ (p - A *ᵥ nu))) / 2 + y ⬝ᵥ nu =
      (p ⬝ᵥ (Q_lam⁻¹ *ᵥ p)) / 2 + ((nu ⬝ᵥ (M_lam *ᵥ nu)) / 2 - b ⬝ᵥ nu) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_mulVec_symm hQinvT p (A *ᵥ nu), show (A *ᵥ nu) ⬝ᵥ (Q_lam⁻¹ *ᵥ p) =
        (Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p)) ⬝ᵥ nu by rw [dotProduct_comm, dotProduct_transpose_mulVec,
          dotProduct_comm], show (A *ᵥ nu) ⬝ᵥ (Q_lam⁻¹ *ᵥ (A *ᵥ nu)) = nu ⬝ᵥ (M_lam *ᵥ nu) by
        rw [dotProduct_comm, dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← genMMat_def, dotProduct_comm]]
    simp only [b, sub_dotProduct]; ring
  have hquad_nu : (nu ⬝ᵥ (M_lam *ᵥ nu)) / 2 - b ⬝ᵥ nu =
      ((nu - nuStar) ⬝ᵥ (M_lam *ᵥ (nu - nuStar))) / 2 - (b ⬝ᵥ (M_lam⁻¹ *ᵥ b)) / 2 := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_mulVec_symm hMT
      nuStar nu, show M_lam *ᵥ nuStar = b by dsimp only [nuStar, b]; rw [Matrix.mulVec_mulVec,
        posDef_mul_inv hM_pd, Matrix.one_mulVec], dotProduct_comm nuStar b, dotProduct_comm b nu]
    ring
  have hb_exp : b ⬝ᵥ (M_lam⁻¹ *ᵥ b) = p ⬝ᵥ ((Q_lam⁻¹ * A * M_lam⁻¹ * Aᵀ * Q_lam⁻¹) *ᵥ p) -
      2 * (p ⬝ᵥ genMeanVec A y Q lam) + y ⬝ᵥ (M_lam⁻¹ *ᵥ y) := by
    have hp : (Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p)) ⬝ᵥ (M_lam⁻¹ *ᵥ (Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p))) =
        p ⬝ᵥ ((Q_lam⁻¹ * A * M_lam⁻¹ * Aᵀ * Q_lam⁻¹) *ᵥ p) := by
      rw [← dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_mulVec_symm hQinvT]
      simp only [← Matrix.mulVec_mulVec]
    have hy : (Aᵀ *ᵥ (Q_lam⁻¹ *ᵥ p)) ⬝ᵥ (M_lam⁻¹ *ᵥ y) = p ⬝ᵥ genMeanVec A y Q lam := by
      rw [← dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_mulVec_symm hQinvT,
        genMeanVec_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    dsimp only [b]; rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hp,
      dotProduct_mulVec_symm (posSemidef_transpose hM_pd.inv.posSemidef) y _, hy]; ring
  rw [(genDualFn_eq_closedForm p hQ hlam nu).2, hquad_d, hquad_nu, hb_exp, genConvexDualObj_def,
    genBeta_def, Real.sq_sqrt (genBeta_sq_nonneg hQ hSl hA hlam), genCovMat_def,
    Matrix.sub_mulVec, dotProduct_sub]; ring

private theorem genConvexDualObj_le_genDualFn (p : Fin n_α → ℝ) (hQ : GenNoiseAssump Q)
    (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec) {lam : Fin m → ℝ}
    (hlam : lam ∈ genPosOrthant m) (nu : Fin n → ℝ) :
    genConvexDualObj p A y Q Γ lam ≤ genDualFn p A y Q Γ lam nu := by
  rw [genDualFn_eq_genConvexDualObj_add_quad p hQ hSl hA hlam nu]
  have hnn := (genMMat_posDef hQ hA hlam).posSemidef.dotProduct_mulVec_nonneg
    (nu - (genMMat A Q lam)⁻¹ *ᵥ (Aᵀ *ᵥ ((genQMat Q lam)⁻¹ *ᵥ p) - y))
  simp only [star_trivial] at hnn; linarith

private theorem genDualFn_convex_comb (p : Fin n_α → ℝ) {lam₁ lam₂ : Fin m → ℝ}
    {nu₁ nu₂ : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hbdd₁ : BddAbove (Set.range fun α ↦ genLagrangian p A y Q Γ α lam₁ nu₁))
    (hbdd₂ : BddAbove (Set.range fun α ↦ genLagrangian p A y Q Γ α lam₂ nu₂)) :
    genDualFn p A y Q Γ (a • lam₁ + b • lam₂) (a • nu₁ + b • nu₂) ≤
      a * genDualFn p A y Q Γ lam₁ nu₁ + b * genDualFn p A y Q Γ lam₂ nu₂ := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨α, hα⟩ ↦ hα ▸ ?_
  have haff : genLagrangian p A y Q Γ α (a • lam₁ + b • lam₂) (a • nu₁ + b • nu₂) =
      a * genLagrangian p A y Q Γ α lam₁ nu₁ + b * genLagrangian p A y Q Γ α lam₂ nu₂ := by
    simp only [genLagrangian, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct,
      smul_dotProduct]
    rw [show ∑ j : Fin m, (a * lam₁ j + b * lam₂ j) * (α ⬝ᵥ (Q j *ᵥ α) - (Γ j) ^ 2) =
        a * (∑ j, lam₁ j * (α ⬝ᵥ (Q j *ᵥ α) - (Γ j) ^ 2)) +
        b * (∑ j, lam₂ j * (α ⬝ᵥ (Q j *ᵥ α) - (Γ j) ^ 2)) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    linear_combination -((p ⬝ᵥ α) * hab)
  dsimp only; rw [haff]; exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup hbdd₁ ⟨α, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup hbdd₂ ⟨α, rfl⟩) hb)

private theorem exists_saddle_multipliers_gen (p : Fin n_α → ℝ) (hQ : GenNoiseAssump Q)
    (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec) :
    ∃ (lamBar : Fin m → ℝ) (nuBar : Fin n → ℝ), (∀ j, 0 ≤ lamBar j) ∧
      BddAbove (Set.range fun α : Fin n_α → ℝ ↦ genLagrangian p A y Q Γ α lamBar nuBar) ∧
      genDualFn p A y Q Γ lamBar nuBar = genWorstCaseBound p A y Q Γ := by
  obtain ⟨α_star, hα_star_mem, hα_star_max, hval_star⟩ := exists_genPrimalMaximizer p hQ hSl
  obtain ⟨α₀, hα₀_eq, hα₀_lt⟩ := hSl
  let C : Set (Fin n_α → ℝ) := { α | Aᵀ *ᵥ α = y }
  let f₀ : (Fin n_α → ℝ) → ℝ := fun α ↦ -(p ⬝ᵥ α)
  let g : Fin m → (Fin n_α → ℝ) → ℝ := fun j α ↦ (α ⬝ᵥ (Q j *ᵥ α) - (Γ j) ^ 2) / 2
  have hC : Convex ℝ C := fun u hu v hv a b _ _ hab ↦ by
    simp only [C, Set.mem_ofPred_eq, Matrix.mulVec_add, Matrix.mulVec_smul]; rw [hu, hv]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination y i * hab
  have hf₀ : ConvexOn ℝ C f₀ := ⟨hC, fun u _ v _ a b _ _ _ ↦ by
    simp only [f₀, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith⟩
  have hg : ∀ j, ConvexOn ℝ C (g j) := fun j ↦ ⟨hC, fun u _ v _ a b ha hb hab ↦ by
    have h2 := (convexOn_quadForm_of_posSemidef (hQ.1 j)).2 (Set.mem_univ u) (Set.mem_univ v)
      ha hb hab
    simp only [g, smul_eq_mul] at h2 ⊢
    linarith [show (Γ j) ^ 2 = a * (Γ j) ^ 2 + b * (Γ j) ^ 2 by rw [← add_mul, hab, one_mul]]⟩
  obtain ⟨lamBar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition hC hf₀ hg
    (TauCeti.hasSlaterCondition_iff.2 ⟨α₀, hα₀_eq, fun j ↦
      div_neg_of_neg_of_pos (sub_neg.mpr (hα₀_lt j)) two_pos⟩)
    (TauCeti.mem_ineqFeasibleSet_iff.2 ⟨hα_star_mem.1, fun j ↦
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hα_star_mem.2 j)) two_pos.le⟩)
    (isMinOn_iff.2 fun α hα ↦ by
      rw [TauCeti.mem_ineqFeasibleSet_iff] at hα; have := hα_star_max α ⟨hα.1, fun j ↦ by
        have hj := hα.2 j; dsimp only [g] at hj; linarith⟩; simp only [f₀]; linarith)
  obtain ⟨_, hlamBar_nn, hcompl, hmin_lag⟩ :=
    TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  set Qbar := genQMat Q lamBar
  have hQbar_psd : Qbar.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦ (hQ.1 j).smul (hlamBar_nn j)
  have hsym := dotProduct_mulVec_symm (posSemidef_transpose hQbar_psd)
  have horth : ∀ d : Fin n_α → ℝ, Aᵀ *ᵥ d = 0 → (p - Qbar *ᵥ α_star) ⬝ᵥ d = 0 := fun d hd ↦
    neg_eq_zero.mp <| linear_eq_zero_of_quad_nonneg _ ((d ⬝ᵥ (Qbar *ᵥ d)) / 2) fun t ↦ by
      have hle := hmin_lag (α_star + t • d) (by simp only [C, Set.mem_ofPred_eq, Matrix.mulVec_add,
        Matrix.mulVec_smul, hα_star_mem.1, hd, smul_zero, add_zero])
      have hsum (α) : ∑ j, lamBar j * g j α = (α ⬝ᵥ (Qbar *ᵥ α) - genGammaSq Γ lamBar) / 2 := by
        simp only [g, Qbar, genQMat_def, genGammaSq_def, Matrix.sum_mulVec, dotProduct_sum,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc', ← Finset.sum_div]
        congr 1; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [TauCeti.ineqLagrangian_def, TauCeti.ineqLagrangian_def, hsum, hsum] at hle
      simp only [f₀, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym α_star d] at hle
      rw [sub_dotProduct, dotProduct_comm (Qbar *ᵥ α_star) d]; linarith
  obtain ⟨nuBar, hnuBar⟩ := mem_range_mulVec_of_orthogonal_ker hA horth
  have hlag_star : genLagrangian p A y Q Γ α_star lamBar nuBar = p ⬝ᵥ α_star := by
    rw [genLagrangian, hα_star_mem.1, sub_self, dotProduct_zero,
      Finset.sum_eq_zero fun j _ ↦ by have hj := hcompl j; dsimp only [g] at hj; linarith,
      zero_div, sub_zero, sub_zero]
  have hlag_le (α) : genLagrangian p A y Q Γ α lamBar nuBar ≤ p ⬝ᵥ α_star := by
    rw [← hlag_star, genLagrangian_rewrite, genLagrangian_rewrite]
    have hnn := hQbar_psd.dotProduct_mulVec_nonneg (α - α_star); simp only [star_trivial] at hnn
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym α α_star] at hnn
    rw [show p - A *ᵥ nuBar = Qbar *ᵥ α_star from sub_eq_iff_eq_add.mpr (by rw [← hnuBar]; ring),
      dotProduct_comm (Qbar *ᵥ α_star) α_star, dotProduct_comm (Qbar *ᵥ α_star) α,
      hsym α_star α] at *; linarith
  have hbdd : BddAbove (Set.range fun α ↦ genLagrangian p A y Q Γ α lamBar nuBar) :=
    ⟨p ⬝ᵥ α_star, by rintro _ ⟨α, rfl⟩; exact hlag_le α⟩
  refine ⟨lamBar, nuBar, hlamBar_nn, hbdd, ?_⟩
  rw [hval_star, genDualFn]; exact le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨α, hα⟩ ↦
    hα ▸ hlag_le α) (le_csSup hbdd ⟨α_star, hlag_star⟩)

end PrivateStrongDuality

/-- **Theorem 2 — Strong Duality** (`\label{thm:app_optimal_convex}`, `main.tex:1249–1250`):
Under Assumptions 3–4 and injectivity of
`A`, `\overline{α}_p = \inf_{λ ∈ ℝ_{>0}^m} d_α(λ)`. -/
theorem genWorstCaseBound_eq_sInf_genConvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec) :
    genWorstCaseBound p A y Q Γ =
      sInf { d : ℝ | ∃ lam ∈ genPosOrthant m, d = genConvexDualObj p A y Q Γ lam } := by
  obtain ⟨α_star, hα_star_mem, _, hval_star⟩ := exists_genPrimalMaximizer p hQ hSl
  have hlam1 : (fun _ : Fin m ↦ (1 : ℝ)) ∈ genPosOrthant m := fun _ ↦ zero_lt_one
  have hweak : ∀ d ∈ { d : ℝ | ∃ lam ∈ genPosOrthant m, d = genConvexDualObj p A y Q Γ lam },
      genWorstCaseBound p A y Q Γ ≤ d := by
    rintro d ⟨lam, hlam, rfl⟩
    let nuStar := (genMMat A Q lam)⁻¹ *ᵥ (Aᵀ *ᵥ ((genQMat Q lam)⁻¹ *ᵥ p) - y)
    have heq := genDualFn_eq_genConvexDualObj_add_quad p hQ hSl hA hlam nuStar
    simp only [nuStar, sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_div, add_zero] at heq
    rw [hval_star, ← heq]; exact (show p ⬝ᵥ α_star ≤ genLagrangian p A y Q Γ α_star lam nuStar by
      rw [genLagrangian, hα_star_mem.1, sub_self, dotProduct_zero, sub_zero]
      linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (hlam j).le (sub_nonpos.mpr (hα_star_mem.2 j))]).trans
      (le_csSup (genDualFn_eq_closedForm p hQ hlam nuStar).1 ⟨α_star, rfl⟩)
  refine le_antisymm (le_csInf ⟨_, _, hlam1, rfl⟩ hweak) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨lamBar, nuBar, hlamBar_nn, hbddBar, hdualBar⟩ :=
    exists_saddle_multipliers_gen p hQ hSl hA
  let d₁ := genDualFn p A y Q Γ (fun _ ↦ 1) 0
  let M := |d₁ - genWorstCaseBound p A y Q Γ| + 1; have hM : 0 < M := (by positivity)
  let t := min (1 / 2) (ε / M); have ht : 0 < t := lt_min (by norm_num) (div_pos hε hM)
  have ht1 : 0 < 1 - t := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
  let lam' := (1 - t) • lamBar + t • (fun _ ↦ 1); let nu' := (1 - t) • nuBar + t • (0 : Fin n → ℝ)
  have hlam' : lam' ∈ genPosOrthant m := fun j ↦
    add_pos_of_nonneg_of_pos (mul_nonneg ht1.le (hlamBar_nn j)) (mul_pos ht zero_lt_one)
  have hd'_le := hdualBar ▸ genDualFn_convex_comb p ht1.le ht.le (sub_add_cancel 1 t) hbddBar
    (genDualFn_eq_closedForm (A := A) (y := y) (Γ := Γ) p hQ hlam1 (0 : Fin n → ℝ)).1
  have htM : t * (d₁ - genWorstCaseBound p A y Q Γ) ≤ ε :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      ht.le).trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq
        (div_mul_cancel₀ _ hM.ne'))
  exact ((csInf_le ⟨genWorstCaseBound p A y Q Γ, hweak⟩ ⟨lam', hlam', rfl⟩).trans
    (genConvexDualObj_le_genDualFn p hQ hSl hA hlam' nu')).trans (by linarith)

/-- **Theorem 2 — Convexity** (`\label{thm:app_optimal_convex}`, `main.tex:1252`): Under
Assumptions 3–4 and injectivity of `A`, `d_α(λ)` is convex on `ℝ_{>0}^m`. -/
theorem convexOn_genConvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec) :
    ConvexOn ℝ (genPosOrthant m) (genConvexDualObj p A y Q Γ) := by
  have hconv_dom : Convex ℝ (genPosOrthant m) := fun u hu v hv a b ha hb hab j ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [show b = 1 by linarith, hv j]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hu j)) (mul_nonneg hb (hv j).le)
  refine ⟨hconv_dom, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  let nu_opt : (Fin m → ℝ) → Fin n → ℝ := fun lam ↦
    (genMMat A Q lam)⁻¹ *ᵥ (Aᵀ *ᵥ ((genQMat Q lam)⁻¹ *ᵥ p) - y)
  have hd {lam} (hlam : lam ∈ genPosOrthant m) :
      genDualFn p A y Q Γ lam (nu_opt lam) = genConvexDualObj p A y Q Γ lam := by
    rw [genDualFn_eq_genConvexDualObj_add_quad p hQ hSl hA hlam (nu_opt lam)]; simp [nu_opt]
  simp only [smul_eq_mul]; rw [← hd hlam₁, ← hd hlam₂]
  exact (genConvexDualObj_le_genDualFn p hQ hSl hA (hconv_dom hlam₁ hlam₂ ha hb hab)
    (a • nu_opt lam₁ + b • nu_opt lam₂)).trans (genDualFn_convex_comb p ha hb hab
      (genDualFn_eq_closedForm p hQ hlam₁ (nu_opt lam₁)).1
      (genDualFn_eq_closedForm p hQ hlam₂ (nu_opt lam₂)).1)

/-- Smoothness (Fréchet differentiability) of `d_α(λ)` at every `λ₀ ∈ ℝ_{>0}^m`. -/
theorem differentiableAt_genConvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ)
    (hA : Function.Injective A.mulVec) {lam₀ : Fin m → ℝ} (hlam₀ : lam₀ ∈ genPosOrthant m) :
    DifferentiableAt ℝ (genConvexDualObj p A y Q Γ) lam₀ := by
  let g : (Fin m → ℝ) → ℝ := fun lam ↦
    ((Sum.elim p y) ⬝ᵥ ((genSaddleMat A Q lam)⁻¹ *ᵥ Sum.elim p y) + genGammaSq Γ lam) * (2 : ℝ)⁻¹
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (by
    filter_upwards [(isOpen_genPosOrthant m).mem_nhds hlam₀] with lam hlam
    simpa [g, div_eq_mul_inv] using genConvexDualObj_eq_saddleQuad p hQ hSl hA hlam)
  have hcoord (k) : DifferentiableAt ℝ (fun lam : Fin m → ℝ ↦ lam k) lam₀ :=
    differentiableAt_pi.mp differentiableAt_id k
  have hR_entry : ∀ i j : Fin n_α ⊕ Fin n,
      DifferentiableAt ℝ (fun lam ↦ genSaddleMat A Q lam i j) lam₀ := by
    rintro (a | a) (b | b)
    · simp only [genSaddleMat_def, Matrix.fromBlocks_apply₁₁, genQMat_def, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact DifferentiableAt.fun_sum fun k _ ↦ (hcoord k).mul (differentiableAt_const _)
    all_goals simp [genSaddleMat_def, differentiableAt_const]
  have hquad_diff : DifferentiableAt ℝ
      (fun lam ↦ (Sum.elim p y) ⬝ᵥ ((genSaddleMat A Q lam)⁻¹ *ᵥ Sum.elim p y)) lam₀ := by
    simp only [dotProduct, mulVec]; exact DifferentiableAt.fun_sum fun i _ ↦
      DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_matrix_inv_entry hR_entry (genSaddleMat_isUnit hQ hA hlam₀) i j).mul
          (differentiableAt_const _)) _
  have hgamma_diff : DifferentiableAt ℝ (fun lam ↦ genGammaSq Γ lam) lam₀ := by
    simp only [genGammaSq_def]
    exact DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).mul (differentiableAt_const _)
  exact (hquad_diff.fun_add hgamma_diff).mul (differentiableAt_const (2 : ℝ)⁻¹)

/-- Smoothness (`DifferentiableOn`) of `d_α(λ)` on the open positive orthant `ℝ_{>0}^m`. -/
theorem differentiableOn_genConvexDualObj (p : Fin n_α → ℝ)
    {A : Matrix (Fin n_α) (Fin n) ℝ} {y : Fin n → ℝ}
    {Q : Fin m → Matrix (Fin n_α) (Fin n_α) ℝ} {Γ : Fin m → ℝ}
    (hQ : GenNoiseAssump Q) (hSl : GenSlaterAssump A y Q Γ) (hA : Function.Injective A.mulVec) :
    DifferentiableOn ℝ (genConvexDualObj p A y Q Γ) (genPosOrthant m) :=
  fun _ hlam ↦ (differentiableAt_genConvexDualObj p hQ hSl hA hlam).differentiableWithinAt

end GeneralizedStrongDualityAndConvexity

end Papers.arxiv_2603_16481
