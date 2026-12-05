module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2609_03061.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import PaperLib.LinearAlgebra.Eigenspace.Transport
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Gelfand–Lidskii First-Kind Eigenvalues and the Salamon–Zehnder Map

This module formalizes the Gelfand–Lidskii eigenvalues of the first kind, the Krein positive
dimension, and the Salamon–Zehnder map $\rho : \mathrm{Sp}(2n, \mathbb{R}) \to S^1$ together
with its conjugation invariance, unitary restriction, and block-sum multiplicativity from
Sylvain E. Cappell and Edward Y. Miller, *Maslov Indicies In Symplectic Geometry Revisited*
(`arXiv:2609.03061v1`), under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Matrix Polynomial

/-! ### 1. Sesquilinear, Krein Hermitian, and Gelfand–Lidskii Pairings on `ℂ^{2n}` -/

section Pairings

/-- Sesquilinear pairing `⟨⟨v, w⟩⟩ = conj(v)ᵀ J_n w` on `n ⊕ n → ℂ`. -/
def symplecticSesquilinear {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℂ) : ℂ :=
  star v ⬝ᵥ (symplecticJ n ℂ *ᵥ w)
theorem symplecticSesquilinear_def {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) : symplecticSesquilinear v w = star v ⬝ᵥ (symplecticJ n ℂ *ᵥ w) := rfl
@[simp] theorem symplecticSesquilinear_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) : symplecticSesquilinear v w = star v ⬝ᵥ (symplecticJ n ℂ *ᵥ w) := rfl
private lemma symplecticJ_mulVec_inl {n : Type*} [Fintype n] [DecidableEq n] (w : n ⊕ n → ℂ)
    (i : n) : (symplecticJ n ℂ *ᵥ w) (.inl i) = w (.inr i) := by
  simp [symplecticJ_eq_neg_J, Matrix.J, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
private lemma symplecticJ_mulVec_inr {n : Type*} [Fintype n] [DecidableEq n] (w : n ⊕ n → ℂ)
    (i : n) : (symplecticJ n ℂ *ᵥ w) (.inr i) = -w (.inl i) := by
  simp [symplecticJ_eq_neg_J, Matrix.J, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
theorem symplecticSesquilinear_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) : symplecticSesquilinear v w =
      ∑ i : n, (star (v (.inl i)) * w (.inr i) - star (v (.inr i)) * w (.inl i)) := by
  rw [symplecticSesquilinear_apply, dotProduct, Fintype.sum_sum_type]
  simp only [Pi.star_apply, symplecticJ_mulVec_inl, symplecticJ_mulVec_inr,
    mul_neg, ← Finset.sum_add_distrib, sub_eq_add_neg]
theorem symplecticSesquilinear_conj_symm {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) : symplecticSesquilinear w v = -star (symplecticSesquilinear v w) := by
  rw [symplecticSesquilinear_eq_sum, symplecticSesquilinear_eq_sum, star_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
theorem symplecticSesquilinear_add_left {n : Type*} [Fintype n] [DecidableEq n]
    (u v w : n ⊕ n → ℂ) :
    symplecticSesquilinear (u + v) w = symplecticSesquilinear u w + symplecticSesquilinear v w := by
  simp [symplecticSesquilinear, add_dotProduct]
theorem symplecticSesquilinear_add_right {n : Type*} [Fintype n] [DecidableEq n]
    (u v w : n ⊕ n → ℂ) :
    symplecticSesquilinear u (v + w) = symplecticSesquilinear u v + symplecticSesquilinear u w := by
  simp [symplecticSesquilinear, mulVec_add, dotProduct_add]
theorem symplecticSesquilinear_smul_left {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (v w : n ⊕ n → ℂ) :
    symplecticSesquilinear (c • v) w = star c * symplecticSesquilinear v w := by
  simp [symplecticSesquilinear, star_smul, smul_dotProduct]
theorem symplecticSesquilinear_smul_right {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (v w : n ⊕ n → ℂ) :
    symplecticSesquilinear v (c • w) = c * symplecticSesquilinear v w := by
  simp [symplecticSesquilinear, mulVec_smul, dotProduct_smul]

/-- Equation `(\star)`: behavior of `symplecticSesquilinear` under multiplication by `i`. -/
theorem symplecticSesquilinear_I_smul_left {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) :
    symplecticSesquilinear (Complex.I • v) w = -Complex.I * symplecticSesquilinear v w := by
  rw [symplecticSesquilinear_smul_left, Complex.star_def, Complex.conj_I]

/-- Equation `(\star)`: skew-symmetry of `Complex.I` in `symplecticSesquilinear`. -/
theorem symplecticSesquilinear_I_smul_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) :
    symplecticSesquilinear (Complex.I • v) w = -symplecticSesquilinear v (Complex.I • w) := by
  rw [symplecticSesquilinear_I_smul_left, symplecticSesquilinear_smul_right, neg_mul]

/-- Non-degeneracy of the sesquilinear pairing `symplecticSesquilinear` on `n ⊕ n → ℂ`. -/
theorem symplecticSesquilinear_nondegenerate {n : Type*} [Fintype n] [DecidableEq n]
    {v : n ⊕ n → ℂ} (hv : ∀ w : n ⊕ n → ℂ, symplecticSesquilinear v w = 0) : v = 0 := by
  have h1 := hv (-(symplecticJ n ℂ *ᵥ v))
  rw [symplecticSesquilinear_apply, mulVec_neg, dotProduct_neg, mulVec_mulVec, symplecticJ_sq,
    Matrix.neg_mulVec, one_mulVec, dotProduct_neg, neg_neg] at h1
  have hsum : ∑ y : n ⊕ n, Complex.normSq (v y) = 0 := by
    have hre := congrArg Complex.re h1
    rw [dotProduct, Complex.re_sum, Complex.zero_re] at hre
    exact hre.symm ▸ Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.normSq_apply, Complex.mul_re]
  ext x; exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun y _ ↦ Complex.normSq_nonneg (v y)).mp hsum x (Finset.mem_univ x))
private lemma map_ofReal_symplecticJ (n : Type*) [DecidableEq n] :
    (symplecticJ n ℝ).map Complex.ofReal = symplecticJ n ℂ := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [symplecticJ_eq_neg_J, Matrix.J, h]
private lemma map_ofReal_mul_mat {m l p : Type*} [Fintype l] (A : Matrix m l ℝ) (B : Matrix l p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext _ _; simp [Matrix.mul_apply]

/-- Symplectic invariance `⟨⟨M_ℂ v, M_ℂ w⟩⟩ = ⟨⟨v, w⟩⟩` for `M ∈ Sp(2n, ℝ)`. -/
theorem symplecticSesquilinear_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ) (v w : n ⊕ n → ℂ) :
    symplecticSesquilinear ((M.map Complex.ofReal) *ᵥ v) ((M.map Complex.ofReal) *ᵥ w) =
      symplecticSesquilinear v w := by
  have hct : (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by ext _ _; simp
  have hMJ : (M.map Complex.ofReal)ᴴ * symplecticJ n ℂ * M.map Complex.ofReal = symplecticJ n ℂ :=
    by rw [hct, ← map_ofReal_symplecticJ, ← map_ofReal_mul_mat, ← map_ofReal_mul_mat,
      mem_symplecticGroup_iff_symplecticJ.mp hM]
  rw [symplecticSesquilinear_apply, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← dotProduct_mulVec, mulVec_mulVec, hMJ, symplecticSesquilinear_apply]

/-- The Krein Hermitian sesquilinear form `i ⟨⟨v, w⟩⟩` on `n ⊕ n → ℂ`. -/
def kreinHermitian {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℂ) : ℂ :=
  Complex.I * symplecticSesquilinear v w
@[simp] theorem kreinHermitian_apply {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℂ) :
    kreinHermitian v w = Complex.I * symplecticSesquilinear v w := rfl
theorem kreinHermitian_conj_symm {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℂ) :
    kreinHermitian w v = star (kreinHermitian v w) := by
  rw [kreinHermitian_apply, symplecticSesquilinear_conj_symm, kreinHermitian_apply, star_mul',
    Complex.star_def, Complex.conj_I]; ring

/-- Gelfand–Lidskii real symmetric bilinear form `{{v, w}} = -Im ⟨⟨v, w⟩⟩` on `n ⊕ n → ℂ`. -/
def gelfandLidskiiForm {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℂ) : ℝ :=
  -(symplecticSesquilinear v w).im
@[simp] theorem gelfandLidskiiForm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) : gelfandLidskiiForm v w = -(symplecticSesquilinear v w).im := rfl
theorem gelfandLidskiiForm_eq_kreinHermitian_re {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) : gelfandLidskiiForm v w = (kreinHermitian v w).re := by
  simp [gelfandLidskiiForm, kreinHermitian, Complex.mul_re]
theorem gelfandLidskiiForm_symm {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℂ) :
    gelfandLidskiiForm w v = gelfandLidskiiForm v w := by
  rw [gelfandLidskiiForm_eq_kreinHermitian_re, kreinHermitian_conj_symm, Complex.star_def,
    Complex.conj_re, ← gelfandLidskiiForm_eq_kreinHermitian_re]
theorem gelfandLidskiiForm_I_smul {n : Type*} [Fintype n] [DecidableEq n] (v w : n ⊕ n → ℂ) :
    gelfandLidskiiForm (Complex.I • v) (Complex.I • w) = gelfandLidskiiForm v w := by
  rw [gelfandLidskiiForm_apply, symplecticSesquilinear_I_smul_left,
    symplecticSesquilinear_smul_right, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
    gelfandLidskiiForm_apply]
theorem gelfandLidskiiForm_I_smul_self_right {n : Type*} [Fintype n] [DecidableEq n]
    (v : n ⊕ n → ℂ) : gelfandLidskiiForm v (Complex.I • v) = 0 := by
  rw [gelfandLidskiiForm_eq_kreinHermitian_re, kreinHermitian_apply,
    symplecticSesquilinear_smul_right, ← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.neg_re]
  have h := congrArg Complex.re (symplecticSesquilinear_conj_symm v v)
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h; linarith
theorem gelfandLidskiiForm_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ) (v w : n ⊕ n → ℂ) :
    gelfandLidskiiForm ((M.map Complex.ofReal) *ᵥ v) ((M.map Complex.ofReal) *ᵥ w) =
      gelfandLidskiiForm v w := by
  rw [gelfandLidskiiForm_apply, symplecticSesquilinear_mulVec hM, gelfandLidskiiForm_apply]
theorem gelfandLidskiiForm_add_left {n : Type*} [Fintype n] [DecidableEq n] (u v w : n ⊕ n → ℂ) :
    gelfandLidskiiForm (u + v) w = gelfandLidskiiForm u w + gelfandLidskiiForm v w := by
  simp only [gelfandLidskiiForm_apply, symplecticSesquilinear_add_left, Complex.add_im]; ring
theorem gelfandLidskiiForm_add_right {n : Type*} [Fintype n] [DecidableEq n] (u v w : n ⊕ n → ℂ) :
    gelfandLidskiiForm u (v + w) = gelfandLidskiiForm u v + gelfandLidskiiForm u w := by
  simp only [gelfandLidskiiForm_apply, symplecticSesquilinear_add_right, Complex.add_im]; ring
theorem gelfandLidskiiForm_real_smul_left {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℝ) (v w : n ⊕ n → ℂ) : gelfandLidskiiForm (r • v) w = r * gelfandLidskiiForm v w := by
  rw [show (r • v : n ⊕ n → ℂ) = (r : ℂ) • v by ext; simp [Complex.real_smul],
    gelfandLidskiiForm_apply, symplecticSesquilinear_smul_left]; simp [Complex.mul_im]
theorem gelfandLidskiiForm_real_smul_right {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℝ) (v w : n ⊕ n → ℂ) : gelfandLidskiiForm v (r • w) = r * gelfandLidskiiForm v w := by
  rw [show (r • w : n ⊕ n → ℂ) = (r : ℂ) • w by ext; simp [Complex.real_smul],
    gelfandLidskiiForm_apply, symplecticSesquilinear_smul_right]; simp [Complex.mul_im]

/-- `gelfandLidskiiForm` packaged as a real `LinearMap.BilinForm` on `n ⊕ n → ℂ`. -/
def gelfandLidskiiBilin (n : Type*) [Fintype n] [DecidableEq n] :
    LinearMap.BilinForm ℝ (n ⊕ n → ℂ) :=
  LinearMap.mk₂ ℝ gelfandLidskiiForm gelfandLidskiiForm_add_left gelfandLidskiiForm_real_smul_left
    gelfandLidskiiForm_add_right gelfandLidskiiForm_real_smul_right
@[simp] theorem gelfandLidskiiBilin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n ⊕ n → ℂ) : gelfandLidskiiBilin n v w = gelfandLidskiiForm v w := rfl

end Pairings

/-! ### 2. Generalized Eigenspaces, Orthogonality, and Krein Positive Dimension -/

section GenEigenspaces

/-- Generalized eigenspace `Eigen_μ(M)` of `M` over `ℂ` on `n ⊕ n → ℂ`. -/
def symplecticGenEigenspace {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (μ : ℂ) : Submodule ℂ (n ⊕ n → ℂ) :=
  Module.End.maxGenEigenspace (Matrix.toLin' (M.map Complex.ofReal)) μ
theorem symplecticGenEigenspace_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (μ : ℂ) :
    symplecticGenEigenspace M μ =
      Module.End.maxGenEigenspace (Matrix.toLin' (M.map Complex.ofReal)) μ := rfl
theorem finrank_symplecticGenEigenspace {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (μ : ℂ) :
    Module.finrank ℂ (symplecticGenEigenspace M μ) =
      (M.map Complex.ofReal).charpoly.rootMultiplicity μ := by
  rw [symplecticGenEigenspace_def, LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin']
theorem symplecticGenEigenspace_eq_bot_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (μ : ℂ) :
    symplecticGenEigenspace M μ = ⊥ ↔ μ ∉ (M.map Complex.ofReal).charpoly.roots := by
  have hne := (M.map Complex.ofReal).charpoly_monic.ne_zero
  rw [← Submodule.finrank_eq_zero, finrank_symplecticGenEigenspace,
    Polynomial.rootMultiplicity_eq_zero_iff, Polynomial.mem_roots hne]; simp [hne]
theorem mem_symplecticGenEigenspace_iff_pow_card {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) (μ : ℂ) (v : n ⊕ n → ℂ) :
    v ∈ symplecticGenEigenspace M μ ↔
      (((M.map Complex.ofReal - μ • 1) ^ (2 * Fintype.card n)) *ᵥ v) = 0 := by
  rw [symplecticGenEigenspace_def, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.finrank_pi, Fintype.card_sum, ← two_mul, Module.End.mem_genEigenspace_nat]
  have hpow (k : ℕ) :
      ((Matrix.toLin' (M.map Complex.ofReal) - μ • (1 : Module.End ℂ (n ⊕ n → ℂ))) ^ k) =
        Matrix.toLin' ((M.map Complex.ofReal - μ • 1) ^ k) := by
    induction k with
    | zero => ext _; simp
    | succ m ih => rw [pow_succ, pow_succ, ih, Matrix.toLin'_mul]; congr 1; ext _; simp
  rw [hpow, LinearMap.mem_ker, Matrix.toLin'_apply]
theorem iSup_symplecticGenEigenspace_roots_eq_top {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (⨆ μ ∈ (M.map Complex.ofReal).charpoly.roots.toFinset, symplecticGenEigenspace M μ) = ⊤ := by
  rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' (M.map Complex.ofReal))]
  refine iSup_le fun μ ↦ ?_
  by_cases hμ : μ ∈ (M.map Complex.ofReal).charpoly.roots
  · exact le_biSup (symplecticGenEigenspace M) (Multiset.mem_toFinset.mpr hμ)
  · rw [← symplecticGenEigenspace_def, (symplecticGenEigenspace_eq_bot_iff M μ).mpr hμ]
    exact bot_le
private lemma sesq_eq_zero_of_genEigenspace_nat {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ) {μ ν : ℂ}
    (hμν : star μ * ν ≠ 1) : ∀ s p q : ℕ, p + q = s →
      ∀ v ∈ Module.End.genEigenspace (Matrix.toLin' (M.map Complex.ofReal)) μ p,
      ∀ w ∈ Module.End.genEigenspace (Matrix.toLin' (M.map Complex.ofReal)) ν q,
      symplecticSesquilinear v w = 0 := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro p q hpq v hv w hw
    rcases p with _ | p
    · rw [Nat.cast_zero, Module.End.genEigenspace_zero] at hv
      rw [hv, show (0 : n ⊕ n → ℂ) = (0 : ℂ) • 0 by simp, symplecticSesquilinear_smul_left]; simp
    rcases q with _ | q
    · rw [Nat.cast_zero, Module.End.genEigenspace_zero] at hw
      rw [hw, show (0 : n ⊕ n → ℂ) = (0 : ℂ) • 0 by simp, symplecticSesquilinear_smul_right]; simp
    set f : Module.End ℂ (n ⊕ n → ℂ) := Matrix.toLin' (M.map Complex.ofReal)
    let v₁ := (f - μ • 1) v; let w₁ := (f - ν • 1) w
    have hv₁ : v₁ ∈ f.genEigenspace μ p := by
      rw [Module.End.mem_genEigenspace_nat] at hv ⊢; simpa [v₁, pow_succ] using hv
    have hw₁ : w₁ ∈ f.genEigenspace ν q := by
      rw [Module.End.mem_genEigenspace_nat] at hw ⊢; simpa [w₁, pow_succ] using hw
    have hinv := symplecticSesquilinear_mulVec hM v w
    rw [show (M.map Complex.ofReal) *ᵥ v = μ • v + v₁ by simp [v₁, f],
      show (M.map Complex.ofReal) *ᵥ w = ν • w + w₁ by simp [w₁, f],
      symplecticSesquilinear_add_left, symplecticSesquilinear_add_right,
      symplecticSesquilinear_add_right, symplecticSesquilinear_smul_left,
      symplecticSesquilinear_smul_right, symplecticSesquilinear_smul_left,
      symplecticSesquilinear_smul_right, ih (p + 1 + q) (by omega) (p + 1) q rfl v hv w₁ hw₁,
      ih (p + (q + 1)) (by omega) p (q + 1) rfl v₁ hv₁ w hw,
      ih (p + q) (by omega) p q rfl v₁ hv₁ w₁ hw₁] at hinv
    simp only [mul_zero, add_zero] at hinv
    exact (mul_eq_zero.mp (by linear_combination -hinv :
      (1 - star μ * ν) * symplecticSesquilinear v w = 0)).resolve_left (sub_ne_zero.mpr hμν.symm)

/-- **Generalized eigenspace orthogonality**: if `conj(μ) * ν ≠ 1`, then `Eigen_μ(M)` and
`Eigen_ν(M)` are orthogonal under `symplecticSesquilinear`. -/
theorem symplecticSesquilinear_eq_zero_of_genEigenspace {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ)
    {μ ν : ℂ} (hμν : star μ * ν ≠ 1) {v w : n ⊕ n → ℂ}
    (hv : v ∈ symplecticGenEigenspace M μ) (hw : w ∈ symplecticGenEigenspace M ν) :
    symplecticSesquilinear v w = 0 := by
  rw [symplecticGenEigenspace_def, Module.End.mem_maxGenEigenspace] at hv hw
  obtain ⟨p, hp⟩ := hv; obtain ⟨q, hq⟩ := hw
  exact sesq_eq_zero_of_genEigenspace_nat hM hμν (p + q) p q rfl
    v (Module.End.mem_genEigenspace_nat.mpr hp) w (Module.End.mem_genEigenspace_nat.mpr hq)
theorem gelfandLidskiiForm_eq_zero_of_genEigenspace {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ)
    {μ ν : ℂ} (hμν : star μ * ν ≠ 1) {v w : n ⊕ n → ℂ}
    (hv : v ∈ symplecticGenEigenspace M μ) (hw : w ∈ symplecticGenEigenspace M ν) :
    gelfandLidskiiForm v w = 0 := by
  rw [gelfandLidskiiForm_apply, symplecticSesquilinear_eq_zero_of_genEigenspace hM hμν hv hw,
    Complex.zero_im, neg_zero]

private def sesqOrthSub {n : Type*} [Fintype n] [DecidableEq n] (v : n ⊕ n → ℂ) :
    Submodule ℂ (n ⊕ n → ℂ) where
  carrier := {x | symplecticSesquilinear v x = 0}
  add_mem' hx hy := by rw [Set.mem_ofPred_eq, symplecticSesquilinear_add_right, hx, hy, add_zero]
  zero_mem' := by simp [symplecticSesquilinear]
  smul_mem' _ _ hx := by rw [Set.mem_ofPred_eq, symplecticSesquilinear_smul_right, hx, mul_zero]
private lemma eq_zero_of_gl_orth {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (n ⊕ n → ℂ)} {v : n ⊕ n → ℂ}
    (h_orth : ∀ w ∈ W, gelfandLidskiiForm v w = 0) {y : n ⊕ n → ℂ} (hy : y ∈ W) :
    symplecticSesquilinear v y = 0 := by
  apply Complex.ext
  · have him := h_orth (Complex.I • y) (W.smul_mem Complex.I hy)
    rw [gelfandLidskiiForm_apply, symplecticSesquilinear_smul_right, Complex.I_mul_im] at him
    linarith [Complex.zero_re]
  · have hre := h_orth y hy; rw [gelfandLidskiiForm_apply] at hre; linarith [Complex.zero_im]

/-- Non-degeneracy of `symplecticSesquilinear` on `Eigen_μ(M)` when `‖μ‖ = 1`. -/
theorem symplecticSesquilinear_nondegenerate_on_unit_genEigenspace {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {v : n ⊕ n → ℂ} (hv : v ∈ symplecticGenEigenspace M μ)
    (h_orth : ∀ w ∈ symplecticGenEigenspace M μ, symplecticSesquilinear v w = 0) : v = 0 := by
  refine symplecticSesquilinear_nondegenerate fun w ↦ ?_
  suffices htop : (⊤ : Submodule ℂ (n ⊕ n → ℂ)) ≤ sesqOrthSub v from htop Submodule.mem_top
  rw [← iSup_symplecticGenEigenspace_roots_eq_top M]; refine iSup₂_le fun ν _ x hx ↦ ?_
  by_cases hν : ν = μ
  · subst hν; exact h_orth x hx
  · refine symplecticSesquilinear_eq_zero_of_genEigenspace hM (fun hmul ↦ ?_) hv hx
    have h1 : star μ * μ = 1 := by rw [Complex.star_def, Complex.conj_mul', hμ]; norm_num
    have hμ0 : star μ ≠ 0 := star_ne_zero.mpr fun h0 ↦ by rw [h0, norm_zero] at hμ; norm_num at hμ
    exact hν (mul_left_cancel₀ hμ0 (hmul.trans h1.symm))

/-- Non-degeneracy of `gelfandLidskiiForm` on `Eigen_μ(M)` when `‖μ‖ = 1`. -/
theorem gelfandLidskiiForm_nondegenerate_on_unit_genEigenspace {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ Matrix.symplecticGroup n ℝ)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {v : n ⊕ n → ℂ} (hv : v ∈ symplecticGenEigenspace M μ)
    (h_orth : ∀ w ∈ symplecticGenEigenspace M μ, gelfandLidskiiForm v w = 0) : v = 0 :=
  symplecticSesquilinear_nondegenerate_on_unit_genEigenspace hM hμ hv
    fun _ hw ↦ eq_zero_of_gl_orth h_orth hw

/-- Complex Krein positive dimension of a `ℂ`-subspace `W`: maximum `ℂ`-dimension of a subspace
of `W` on which `gelfandLidskiiForm` is strictly positive definite. -/
def kreinPosDim {n : Type*} [Fintype n] [DecidableEq n] (W : Submodule ℂ (n ⊕ n → ℂ)) : ℕ :=
  sSup {k : ℕ | ∃ V : Submodule ℂ (n ⊕ n → ℂ),
    V ≤ W ∧ Module.finrank ℂ V = k ∧ ∀ v ∈ V, v ≠ 0 → 0 < gelfandLidskiiForm v v}

private def realInclEquiv {n : Type*} {U W : Submodule ℂ (n ⊕ n → ℂ)} (hUW : U ≤ W) :
    U ≃ₗ[ℝ] (U.restrictScalars ℝ).comap (W.restrictScalars ℝ).subtype where
  toFun v := ⟨⟨v.1, hUW v.2⟩, v.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun x := ⟨x.1.1, x.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Gram matrix of `kreinHermitian` with respect to a `ℂ`-basis `b` of `W`. -/
def kreinMatrixOn {n : Type*} [Fintype n] [DecidableEq n] {W : Submodule ℂ (n ⊕ n → ℂ)}
    {ι : Type*} (b : Module.Basis ι ℂ W) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ kreinHermitian (b i : n ⊕ n → ℂ) (b j : n ⊕ n → ℂ)
@[simp] theorem kreinMatrixOn_apply {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (n ⊕ n → ℂ)} {ι : Type*} (b : Module.Basis ι ℂ W) (i j : ι) :
    kreinMatrixOn b i j = kreinHermitian (b i : n ⊕ n → ℂ) (b j : n ⊕ n → ℂ) := rfl
theorem isHermitian_kreinMatrixOn {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (n ⊕ n → ℂ)} {ι : Type*} (b : Module.Basis ι ℂ W) :
    (kreinMatrixOn b).IsHermitian := by
  ext i j; change star (kreinHermitian _ _) = kreinHermitian _ _
  rw [kreinHermitian_conj_symm, star_star]
private lemma kreinHermitian_sum_left {n α : Type*} [Fintype n] [DecidableEq n] (s : Finset α)
    (c : α → ℂ) (x : α → n ⊕ n → ℂ) (z : n ⊕ n → ℂ) :
    kreinHermitian (∑ k ∈ s, c k • x k) z = ∑ k ∈ s, star (c k) * kreinHermitian (x k) z := by
  simp only [kreinHermitian_apply, symplecticSesquilinear_apply, star_sum, sum_dotProduct,
    star_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem kreinHermitian_sum_right {n α : Type*} [Fintype n] [DecidableEq n] (s : Finset α)
    (c : α → ℂ) (z : n ⊕ n → ℂ) (x : α → n ⊕ n → ℂ) :
    kreinHermitian z (∑ k ∈ s, c k • x k) = ∑ k ∈ s, c k * kreinHermitian z (x k) := by
  simp only [kreinHermitian_apply, symplecticSesquilinear_apply, mulVec_sum, dotProduct_sum,
    mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem kreinHermitian_basis_repr {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (n ⊕ n → ℂ)} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) (x y : W) :
    kreinHermitian (x : n ⊕ n → ℂ) (y : n ⊕ n → ℂ) =
      star (b.equivFun x) ⬝ᵥ (kreinMatrixOn b *ᵥ b.equivFun y) := by
  have hx : (x : n ⊕ n → ℂ) = ∑ i, b.equivFun x i • (b i : n ⊕ n → ℂ) := by
    have h1 := congrArg (Subtype.val : W → n ⊕ n → ℂ) (b.sum_equivFun x).symm
    rw [Submodule.coe_sum] at h1; exact h1
  have hy : (y : n ⊕ n → ℂ) = ∑ j, b.equivFun y j • (b j : n ⊕ n → ℂ) := by
    have h1 := congrArg (Subtype.val : W → n ⊕ n → ℂ) (b.sum_equivFun y).symm
    rw [Submodule.coe_sum] at h1; exact h1
  rw [hx, hy, kreinHermitian_sum_left, dotProduct]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [kreinHermitian_sum_right, Pi.star_apply, mulVec, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma sigPos_gl_restrict_eq {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (n ⊕ n → ℂ)} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) :
    sigPos (((gelfandLidskiiBilin n).restrict (W.restrictScalars ℝ)).toQuadraticMap) =
      2 * (isHermitian_kreinMatrixOn b).posInertia := by
  classical
  let e : (W.restrictScalars ℝ) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    (b.equivFun.restrictScalars ℝ).trans (realSumToComplex ι).symm
  have heq : (((gelfandLidskiiBilin n).restrict (W.restrictScalars ℝ)).toQuadraticMap).Equivalent
      (kreinMatrixOn b).realify.toQuadraticForm' := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun x ↦ ?_ }⟩
    change (kreinMatrixOn b).realify.toQuadraticForm' (e x) = gelfandLidskiiForm x.1 x.1
    rw [Matrix.toQuadraticForm'_apply, gelfandLidskiiForm_eq_kreinHermitian_re,
      kreinHermitian_basis_repr b x x]
    have hz : realSumToComplex ι (e x) = b.equivFun x := (realSumToComplex ι).apply_symm_apply _
    rw [← re_sum_star_realSumToComplex (e x) ((kreinMatrixOn b).realify *ᵥ e x), hz,
      realSumToComplex_realify_mulVec, hz, dotProduct]; rfl
  exact heq.sigPos_eq.trans (isHermitian_kreinMatrixOn b).sigPos_toQuadraticForm'_realify
theorem kreinPosDim_eq_posInertia {n : Type*} [Fintype n] [DecidableEq n]
    {W : Submodule ℂ (n ⊕ n → ℂ)} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W) :
    kreinPosDim W = (isHermitian_kreinMatrixOn b).posInertia := by
  classical
  set hH := isHermitian_kreinMatrixOn b
  set Q := ((gelfandLidskiiBilin n).restrict (W.restrictScalars ℝ)).toQuadraticMap
  have hsig : sigPos Q = 2 * hH.posInertia := sigPos_gl_restrict_eq b
  have hle : ∀ k ∈ {k : ℕ | ∃ V : Submodule ℂ (n ⊕ n → ℂ),
      V ≤ W ∧ Module.finrank ℂ V = k ∧ ∀ v ∈ V, v ≠ 0 → 0 < gelfandLidskiiForm v v},
      k ≤ hH.posInertia := by
    rintro k ⟨V, hVW, rfl, hpos⟩
    have hVR : Module.finrank ℝ ((V.restrictScalars ℝ).comap (W.restrictScalars ℝ).subtype) =
        2 * Module.finrank ℂ V := by
      rw [← (realInclEquiv hVW).finrank_eq, finrank_real_of_complex V]
    have := le_sigPos_of_posDef Q (V := (V.restrictScalars ℝ).comap (W.restrictScalars ℝ).subtype)
      fun ⟨⟨v, _⟩, hvV⟩ hv0 ↦ hpos v hvV fun h ↦ hv0 (Subtype.ext (Subtype.ext h))
    omega
  have hmem : hH.posInertia ∈ {k : ℕ | ∃ V : Submodule ℂ (n ⊕ n → ℂ),
      V ≤ W ∧ Module.finrank ℂ V = k ∧ ∀ v ∈ V, v ≠ 0 → 0 < gelfandLidskiiForm v v} := by
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hU_spec : Uᴴ * kreinMatrixOn b * U =
        (Matrix.diagonal hH.eigenvalues).map Complex.ofReal := by
      have h1 : kreinMatrixOn b = U * (Matrix.diagonal hH.eigenvalues).map Complex.ofReal * Uᴴ := by
        conv_lhs => rw [hH.spectral_theorem]
        rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_map (by simp)]; rfl
      calc Uᴴ * kreinMatrixOn b * U
          = Uᴴ * (U * (Matrix.diagonal hH.eigenvalues).map Complex.ofReal * Uᴴ) * U :=
            congrArg (fun X ↦ Uᴴ * X * U) h1
        _ = (Uᴴ * U) * (Matrix.diagonal hH.eigenvalues).map Complex.ofReal * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU_unit, one_mul, mul_one]
    let S : Finset ι := Finset.univ.filter (fun i ↦ 0 < hH.eigenvalues i)
    let u : ι → W := fun r ↦ b.equivFun.symm (U *ᵥ Pi.single r 1)
    have hu_orth (r s : ι) : kreinHermitian (u r : n ⊕ n → ℂ) (u s : n ⊕ n → ℂ) =
        if r = s then (hH.eigenvalues r : ℂ) else 0 := by
      rw [kreinHermitian_basis_repr b (u r) (u s)]
      have hbr (k : ι) : b.equivFun (u k) = U *ᵥ Pi.single k 1 := b.equivFun.apply_symm_apply _
      rw [hbr, hbr, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec,
        mulVec_mulVec, hU_spec]
      by_cases hrs : r = s <;>
        simp [hrs, Matrix.diagonal_apply, dotProduct, mulVec, Pi.single_apply]
    let e : S → W := fun i ↦ u i.1
    have hli : LinearIndependent ℂ e := by
      rw [linearIndependent_iff']; intro s c hc i hi
      have h0 : kreinHermitian ((∑ k ∈ s, c k • e k : W) : n ⊕ n → ℂ) (e i : n ⊕ n → ℂ) = 0 := by
        rw [hc]; simp [kreinHermitian, symplecticSesquilinear]
      rw [Submodule.coe_sum] at h0; simp only [Submodule.coe_smul] at h0
      rw [kreinHermitian_sum_left, Finset.sum_eq_single i] at h0
      · simp only [e, hu_orth, ↓reduceIte, mul_eq_zero, star_eq_zero, Complex.ofReal_eq_zero] at h0
        exact h0.resolve_right (Finset.mem_filter.mp i.2).2.ne'
      · intro k _ hki
        change star (c k) * kreinHermitian (u k.1 : n ⊕ n → ℂ) (u i.1 : n ⊕ n → ℂ) = 0
        rw [hu_orth, ite_eq_right (Subtype.ext_iff.not.mp hki), mul_zero]
      · exact fun hni ↦ False.elim (hni hi)
    refine ⟨(Submodule.span ℂ (Set.range e)).map W.subtype, Submodule.map_subtype_le W _,
      by rw [(Submodule.equivMapOfInjective W.subtype Subtype.val_injective _).finrank_eq.symm,
        finrank_span_eq_card hli, Fintype.card_coe, hH.posInertia_def], ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hv0
    obtain ⟨c, hy_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
    obtain ⟨i₀, hi₀⟩ : ∃ i : S, c i ≠ 0 := by by_contra! hall; exact hv0 (by simp [← hy_eq, hall])
    have hy_val : (y : n ⊕ n → ℂ) = ∑ i : S, c i • (e i : n ⊕ n → ℂ) := by
      rw [← hy_eq, Submodule.coe_sum]; rfl
    have hkrein_y : kreinHermitian (y : n ⊕ n → ℂ) (y : n ⊕ n → ℂ) =
        ∑ i : S, (hH.eigenvalues i.1 : ℂ) * (star (c i) * c i) := by
      rw [hy_val, kreinHermitian_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [kreinHermitian_sum_right, Finset.sum_eq_single i]
      · change star (c i) * (c i * kreinHermitian (u i.1 : n ⊕ n → ℂ) (u i.1 : n ⊕ n → ℂ)) = _
        rw [hu_orth, ite_eq_left rfl]; ring
      · intro j _ hji
        change c j * kreinHermitian (u i.1 : n ⊕ n → ℂ) (u j.1 : n ⊕ n → ℂ) = 0
        rw [hu_orth, ite_eq_right (Subtype.ext_iff.not.mp hji.symm), mul_zero]
      · exact fun h ↦ False.elim (h (Finset.mem_univ i))
    change 0 < gelfandLidskiiForm (y : n ⊕ n → ℂ) (y : n ⊕ n → ℂ)
    rw [gelfandLidskiiForm_eq_kreinHermitian_re, hkrein_y, Complex.re_sum]
    have hterm (i : S) : ((hH.eigenvalues i.1 : ℂ) * (star (c i) * c i)).re =
        hH.eigenvalues i.1 * Complex.normSq (c i) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (le_of_lt (Finset.mem_filter.mp i.2).2)
      (Complex.normSq_nonneg (c i))) ⟨i₀, Finset.mem_univ i₀,
        mul_pos (Finset.mem_filter.mp i₀.2).2 (Complex.normSq_pos.mpr hi₀)⟩
  exact le_antisymm (csSup_le ⟨0, ⊥, bot_le, finrank_bot ℂ _, fun _ hv hv0 ↦
      False.elim (hv0 ((Submodule.mem_bot ℂ).mp hv))⟩ hle) (le_csSup ⟨hH.posInertia, hle⟩ hmem)

/-- Evenness of the maximal real positive-definite subspace dimension on any `ℂ`-subspace `W`:
`sigPos` of the real Gelfand–Lidskii form restricted to `W` equals `2 * kreinPosDim W`. -/
theorem two_mul_kreinPosDim_eq_sigPos_restrict {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℂ (n ⊕ n → ℂ)) :
    2 * kreinPosDim W =
      sigPos (((gelfandLidskiiBilin n).restrict (W.restrictScalars ℝ)).toQuadraticMap) := by
  let b := Module.finBasis ℂ W
  rw [kreinPosDim_eq_posInertia b, sigPos_gl_restrict_eq b]

/-- Equivalence with the paper's literal definition: twice `kreinPosDim W` equals the supremum of
real dimensions of `ℝ`-subspaces of `W` on which `gelfandLidskiiForm` is strictly positive. -/
theorem two_mul_kreinPosDim_eq_sSup_real {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℂ (n ⊕ n → ℂ)) :
    2 * kreinPosDim W =
      sSup {k : ℕ | ∃ V : Submodule ℝ (n ⊕ n → ℂ),
        (∀ v ∈ V, v ∈ W) ∧ Module.finrank ℝ V = k ∧
          ∀ v ∈ V, v ≠ 0 → 0 < gelfandLidskiiForm v v} := by
  rw [two_mul_kreinPosDim_eq_sigPos_restrict]
  set Q := ((gelfandLidskiiBilin n).restrict (W.restrictScalars ℝ)).toQuadraticMap
  have hset : {r : ℕ | ∃ V : Submodule ℝ (W.restrictScalars ℝ),
      Module.finrank ℝ V = r ∧ (Q.restrict V).PosDef} =
      {k : ℕ | ∃ V : Submodule ℝ (n ⊕ n → ℂ),
        (∀ v ∈ V, v ∈ W) ∧ Module.finrank ℝ V = k ∧
          ∀ v ∈ V, v ≠ 0 → 0 < gelfandLidskiiForm v v} := by
    ext k; constructor
    · rintro ⟨V, rfl, hpd⟩
      refine ⟨V.map (W.restrictScalars ℝ).subtype, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2,
        (Submodule.equivMapOfInjective (W.restrictScalars ℝ).subtype
          Subtype.val_injective V).finrank_eq.symm, fun _ ⟨x, hx, hx_eq⟩ hv0 ↦
            hx_eq ▸ hpd ⟨x, hx⟩ fun h ↦ hv0 (hx_eq ▸ by simpa using congrArg (·.1.1) h)⟩
    · rintro ⟨V, hVW, rfl, hpos⟩
      let V' := V.comap (W.restrictScalars ℝ).subtype
      have hmap : V'.map (W.restrictScalars ℝ).subtype = V := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hVW]
      exact ⟨V', by rw [← hmap, (Submodule.equivMapOfInjective (W.restrictScalars ℝ).subtype
          Subtype.val_injective V').finrank_eq], fun ⟨⟨v, _⟩, hvV⟩ hv0 ↦
          hpos v hvV fun h ↦ hv0 (Subtype.ext (Subtype.ext h))⟩
  rw [← hset]; exact (sigPos_isGreatest (Q := Q)).csSup_eq.symm

end GenEigenspaces

/-! ### 3. First-Kind Multiplicities and the Salamon–Zehnder Map -/

section FirstKindAndRho

private def kreinSplitEquiv (n : Type*) : ((n → ℂ) × (n → ℂ)) ≃ₗ[ℂ] (n ⊕ n → ℂ) where
  toFun p := Sum.elim (p.1 + p.2) (-(Complex.I • p.1) + Complex.I • p.2)
  map_add' _ _ := by ext (_ | _) <;> simp <;> ring
  map_smul' _ _ := by ext (_ | _) <;> simp <;> ring
  invFun w := (fun i ↦ ((2 : ℂ)⁻¹) * (w (.inl i) + Complex.I * w (.inr i)),
               fun i ↦ ((2 : ℂ)⁻¹) * (w (.inl i) - Complex.I * w (.inr i)))
  left_inv p := by
    ext i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    · linear_combination (2 : ℂ)⁻¹ * (p.2 i - p.1 i) * Complex.I_sq
    · linear_combination (2 : ℂ)⁻¹ * (p.1 i - p.2 i) * Complex.I_sq
  right_inv w := by
    ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    · ring
    · linear_combination -w (.inr i) * Complex.I_sq
private lemma gl_kreinSplit {n : Type*} [Fintype n] [DecidableEq n] (p : (n → ℂ) × (n → ℂ)) :
    gelfandLidskiiForm (kreinSplitEquiv n p) (kreinSplitEquiv n p) =
      2 * ∑ i : n, Complex.normSq (p.1 i) - 2 * ∑ i : n, Complex.normSq (p.2 i) := by
  rw [gelfandLidskiiForm_eq_kreinHermitian_re, kreinHermitian_apply, symplecticSesquilinear_eq_sum,
    Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [kreinSplitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
    Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, map_add, map_neg,
    map_mul, Complex.star_def, Complex.conj_I, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.neg_im]
  ring
private lemma gl_kreinSplit_left_pos {n : Type*} [Fintype n] [DecidableEq n]
    {p1 : n → ℂ} (hp1 : p1 ≠ 0) :
    0 < gelfandLidskiiForm (kreinSplitEquiv n (p1, 0)) (kreinSplitEquiv n (p1, 0)) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, p1 i ≠ 0 := by by_contra! hall; exact hp1 (funext hall)
  rw [gl_kreinSplit]; simp only [Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero,
    mul_zero, sub_zero]
  exact mul_pos zero_lt_two (Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (p1 i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩)
private lemma gl_kreinSplit_right_nonpos {n : Type*} [Fintype n] [DecidableEq n] (q2 : n → ℂ) :
    gelfandLidskiiForm (kreinSplitEquiv n (0, q2)) (kreinSplitEquiv n (0, q2)) ≤ 0 := by
  rw [gl_kreinSplit]; simp only [Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero,
    mul_zero, zero_sub, neg_nonpos]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (q2 i))
private lemma map_prod_eq_sup {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (e : (A × B) ≃ₗ[ℂ] C) (E₁ : Submodule ℂ A) (E₂ : Submodule ℂ B) :
    (E₁.prod E₂).map e.toLinearMap =
      E₁.map (e.toLinearMap.comp (LinearMap.inl ℂ A B)) ⊔
        E₂.map (e.toLinearMap.comp (LinearMap.inr ℂ A B)) := by
  refine le_antisymm (fun _ ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ ↦ ?_)
    (sup_le (fun _ ⟨x, hx, hz⟩ ↦ ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hz⟩)
      (fun _ ⟨y, hy, hz⟩ ↦ ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, hz⟩))
  rw [← hxy, show e.toLinearMap (x, y) = (e.toLinearMap.comp (LinearMap.inl ℂ A B)) x +
    (e.toLinearMap.comp (LinearMap.inr ℂ A B)) y by
      change e (x, y) = e (x, 0) + e (0, y); rw [← map_add]; congr 1; ext <;> simp]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
private lemma disjoint_map_inl_inr {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid C] [Module ℂ A] [Module ℂ B] [Module ℂ C]
    (e : (A × B) ≃ₗ[ℂ] C) (E₁ : Submodule ℂ A) (E₂ : Submodule ℂ B) :
    Disjoint (E₁.map (e.toLinearMap.comp (LinearMap.inl ℂ A B)))
      (E₂.map (e.toLinearMap.comp (LinearMap.inr ℂ A B))) := by
  rw [Submodule.disjoint_def]; rintro _ ⟨x, _, rfl⟩ ⟨y, _, h_eq⟩
  rw [show x = 0 from congrArg Prod.fst (e.injective h_eq.symm), map_zero]
private lemma kreinPosDim_bot {n : Type*} [Fintype n] [DecidableEq n] :
    kreinPosDim (⊥ : Submodule ℂ (n ⊕ n → ℂ)) = 0 := by
  have h := two_mul_kreinPosDim_eq_sigPos_restrict (n := n) ⊥
  have hle := sigPos_le_finrank
    (Q := ((gelfandLidskiiBilin n).restrict
      ((⊥ : Submodule ℂ (n ⊕ n → ℂ)).restrictScalars ℝ)).toQuadraticMap)
  have h0 : Module.finrank ℝ ((⊥ : Submodule ℂ (n ⊕ n → ℂ)).restrictScalars ℝ) = 0 :=
    finrank_bot ℝ (n ⊕ n → ℂ)
  omega
private lemma isCompl_realIncl {n : Type*} {U V : Submodule ℂ (n ⊕ n → ℂ)} (hdisj : Disjoint U V) :
    IsCompl ((U.restrictScalars ℝ).comap ((U ⊔ V).restrictScalars ℝ).subtype)
      ((V.restrictScalars ℝ).comap ((U ⊔ V).restrictScalars ℝ).subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; rintro ⟨x, _⟩ hxU hxV; exact Subtype.ext (hdisj.le_bot ⟨hxU, hxV⟩)
  · rw [codisjoint_iff, eq_top_iff]; rintro ⟨x, hxW⟩ _
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxW
    have hu' : (⟨u, Submodule.mem_sup_left hu⟩ : (U ⊔ V).restrictScalars ℝ) ∈
        (U.restrictScalars ℝ).comap ((U ⊔ V).restrictScalars ℝ).subtype := hu
    have hv' : (⟨v, Submodule.mem_sup_right hv⟩ : (U ⊔ V).restrictScalars ℝ) ∈
        (V.restrictScalars ℝ).comap ((U ⊔ V).restrictScalars ℝ).subtype := hv
    exact Submodule.add_mem_sup hu' hv'
private lemma kreinPosDim_sup_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Submodule ℂ (n ⊕ n → ℂ)} (hdisj : Disjoint U V)
    (hpd : ∀ u ∈ U, u ≠ 0 → 0 < gelfandLidskiiForm u u)
    (hnonpos : ∀ v ∈ V, gelfandLidskiiForm v v ≤ 0) :
    kreinPosDim (U ⊔ V) = Module.finrank ℂ U := by
  set Q := ((gelfandLidskiiBilin n).restrict ((U ⊔ V).restrictScalars ℝ)).toQuadraticMap
  have hsig := QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef Q (isCompl_realIncl hdisj)
    (fun ⟨⟨u, _⟩, huU⟩ hu0 ↦ hpd u huU fun h ↦ hu0 (Subtype.ext (Subtype.ext h)))
    (fun ⟨v, _⟩ hvV ↦ hnonpos v hvV)
  have h2 := two_mul_kreinPosDim_eq_sigPos_restrict (U ⊔ V)
  have hdim : Module.finrank ℝ ((U.restrictScalars ℝ).comap ((U ⊔ V).restrictScalars ℝ).subtype) =
      2 * Module.finrank ℂ U := by
    rw [← (realInclEquiv (le_sup_left : U ≤ U ⊔ V)).finrank_eq, finrank_real_of_complex]
  rw [hdim, ← h2] at hsig; omega
private lemma kreinPosDim_top {n : Type*} [Fintype n] [DecidableEq n] :
    kreinPosDim (⊤ : Submodule ℂ (n ⊕ n → ℂ)) = Fintype.card n := by
  let e := kreinSplitEquiv n
  have htop : (⊤ : Submodule ℂ (n ⊕ n → ℂ)) =
      ((⊤ : Submodule ℂ (n → ℂ)).prod (⊤ : Submodule ℂ (n → ℂ))).map e.toLinearMap := by
    rw [show ((⊤ : Submodule ℂ (n → ℂ)).prod (⊤ : Submodule ℂ (n → ℂ))) = ⊤ by ext ⟨_, _⟩; simp,
      Submodule.map_top, LinearEquiv.range]
  let f₁ := e.toLinearMap.comp (LinearMap.inl ℂ (n → ℂ) (n → ℂ))
  have hf₁ : Function.Injective f₁ := e.injective.comp (fun _ _ h ↦ congrArg Prod.fst h)
  rw [htop, map_prod_eq_sup, kreinPosDim_sup_of_posDef (disjoint_map_inl_inr e ⊤ ⊤),
    (Submodule.equivMapOfInjective f₁ hf₁ ⊤).finrank_eq.symm, finrank_top, Module.finrank_pi]
  · rintro _ ⟨p1, _, rfl⟩ hv0; exact gl_kreinSplit_left_pos fun h ↦ hv0 (by subst h; simp)
  · rintro _ ⟨q2, _, rfl⟩; exact gl_kreinSplit_right_nonpos q2
private lemma kreinPosDim_map_of_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {f : (m ⊕ m → ℂ) →ₗ[ℂ] (n ⊕ n → ℂ)} (hf : Function.Injective f)
    (hform : ∀ v : m ⊕ m → ℂ, gelfandLidskiiForm (f v) (f v) = gelfandLidskiiForm v v)
    (W : Submodule ℂ (m ⊕ m → ℂ)) : kreinPosDim (W.map f) = kreinPosDim W := by
  dsimp only [kreinPosDim]; congr 1; ext k; constructor
  · rintro ⟨V, hVW, rfl, hpos⟩
    let V0 := V.comap f
    have hmap : V0.map f = V := by
      rw [Submodule.map_comap_eq]; exact inf_eq_right.mpr (hVW.trans fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩)
    refine ⟨V0, fun x hx ↦ by obtain ⟨y, hy, hyx⟩ := hVW hx; exact hf hyx ▸ hy,
      by rw [← hmap, (Submodule.equivMapOfInjective f hf V0).finrank_eq], fun x hx hx0 ↦ ?_⟩
    rw [← hform]; exact hpos (f x) hx (fun h ↦ hx0 (hf (h.trans (map_zero f).symm)))
  · rintro ⟨V, hVW, rfl, hpos⟩
    refine ⟨V.map f, Submodule.map_mono hVW,
      (Submodule.equivMapOfInjective f hf V).finrank_eq.symm, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hv0; rw [hform]; exact hpos x hx (fun h ↦ hv0 (by simp [h]))

private lemma kreinPosDim_sup_of_ortho {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Submodule ℂ (n ⊕ n → ℂ)} (hdisj : Disjoint U V)
    (horth : ∀ u ∈ U, ∀ v ∈ V, gelfandLidskiiForm u v = 0) :
    kreinPosDim (U ⊔ V) = kreinPosDim U + kreinPosDim V := by
  have h2 := two_mul_kreinPosDim_eq_sigPos_restrict (U ⊔ V)
  have h2U := two_mul_kreinPosDim_eq_sigPos_restrict U
  have h2V := two_mul_kreinPosDim_eq_sigPos_restrict V
  set QU := ((gelfandLidskiiBilin n).restrict (U.restrictScalars ℝ)).toQuadraticMap
  set QV := ((gelfandLidskiiBilin n).restrict (V.restrictScalars ℝ)).toQuadraticMap
  set QUV := ((gelfandLidskiiBilin n).restrict ((U ⊔ V).restrictScalars ℝ)).toQuadraticMap
  let f : (U.restrictScalars ℝ × V.restrictScalars ℝ) →ₗ[ℝ] (U ⊔ V).restrictScalars ℝ :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ ↦ by ext; simp; abel
      map_smul' := fun _ _ ↦ by ext; simp [smul_add] }
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun z ↦ ?_⟩
    · have hadd : (p.1.1 : n ⊕ n → ℂ) + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
      have hsub : (p.1.1 : n ⊕ n → ℂ) - q.1.1 = q.2.1 - p.2.1 :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [hadd, add_comm])
      have h0 : (p.1.1 : n ⊕ n → ℂ) - q.1.1 = 0 :=
        hdisj.le_bot ⟨U.sub_mem p.1.2 q.1.2, hsub ▸ V.sub_mem q.2.2 p.2.2⟩
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm)
    · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp z.2
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext huv⟩
  have heq : (QU.prod QV).Equivalent QUV := by
    refine ⟨{ toLinearEquiv := LinearEquiv.ofBijective f hbij, map_app' := fun p ↦ ?_ }⟩
    have h1 := horth p.1.1 p.1.2 p.2.1 p.2.2
    change gelfandLidskiiForm (p.1.1 + p.2.1) (p.1.1 + p.2.1) =
      gelfandLidskiiForm p.1.1 p.1.1 + gelfandLidskiiForm p.2.1 p.2.1
    rw [gelfandLidskiiForm_add_left, gelfandLidskiiForm_add_right, gelfandLidskiiForm_add_right,
      h1, (gelfandLidskiiForm_symm _ _).trans h1]; ring
  have hsig : sigPos QUV = sigPos QU + sigPos QV := by
    rw [← heq.sigPos_eq, QuadraticForm.sigPos_prod]
  omega

private lemma kreinPosDim_biSup_of_ortho {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (W : ι → Submodule ℂ (n ⊕ n → ℂ)) (hind : s.SupIndep W)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, symplecticSesquilinear u v = 0) :
    kreinPosDim (⨆ i ∈ s, W i) = ∑ i ∈ s, kreinPosDim (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kreinPosDim_bot]
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (W a) (⨆ i ∈ s, W i) := by
      rw [← Finset.sup_eq_iSup]
      exact (Finset.supIndep_iff_disjoint_erase.mp hind a (Finset.mem_insert_self a s)).mono_right
        (by rw [Finset.erase_insert ha])
    have horth_a : ∀ u ∈ W a, ∀ v ∈ ⨆ i ∈ s, W i, gelfandLidskiiForm u v = 0 := fun u hu v hv ↦ by
      have hle : (⨆ i ∈ s, W i) ≤ sesqOrthSub u := iSup₂_le fun j hj x hx ↦
        horth a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (fun h ↦ ha (h ▸ hj)) u hu x hx
      rw [gelfandLidskiiForm_apply, hle hv, Complex.zero_im, neg_zero]
    rw [kreinPosDim_sup_of_ortho hdisj horth_a,
      ih (hind.subset (Finset.subset_insert a s)) fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

/-- First-kind multiplicity `m_μ(M)` of `μ ∈ ℂ` for `M ∈ Sp(2n, ℝ)`. -/
def firstKindMult {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) (μ : ℂ) : ℕ :=
  if ‖μ‖ < 1 then Module.finrank ℂ (symplecticGenEigenspace M.1 μ)
  else if ‖μ‖ = 1 then kreinPosDim (symplecticGenEigenspace M.1 μ)
  else 0

theorem firstKindMult_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) (μ : ℂ) :
    firstKindMult M μ =
      if ‖μ‖ < 1 then Module.finrank ℂ (symplecticGenEigenspace M.1 μ)
      else if ‖μ‖ = 1 then kreinPosDim (symplecticGenEigenspace M.1 μ)
      else 0 := rfl

theorem firstKindMult_of_norm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    firstKindMult M μ = Module.finrank ℂ (symplecticGenEigenspace M.1 μ) := by
  simp [firstKindMult, hμ]

theorem firstKindMult_of_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    firstKindMult M μ = kreinPosDim (symplecticGenEigenspace M.1 μ) := by
  simp [firstKindMult, hμ]

theorem firstKindMult_of_one_lt_norm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {μ : ℂ} (hμ : 1 < ‖μ‖) :
    firstKindMult M μ = 0 := by
  simp [firstKindMult, not_lt.mpr hμ.le, hμ.ne']

theorem firstKindMult_eq_zero_of_not_mem_roots {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {μ : ℂ}
    (hμ : μ ∉ (M.1.map Complex.ofReal).charpoly.roots) : firstKindMult M μ = 0 := by
  rw [firstKindMult_def, (symplecticGenEigenspace_eq_bot_iff M.1 μ).mpr hμ]
  split_ifs <;> simp [kreinPosDim_bot]

theorem zero_notMem_roots_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    (0 : ℂ) ∉ (M.1.map Complex.ofReal).charpoly.roots := by
  intro h0
  rw [Polynomial.mem_roots (M.1.map Complex.ofReal).charpoly_monic.ne_zero,
    Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at h0
  have hdet : (M.1.map Complex.ofReal).det ≠ 0 := by
    have hM : (M.1.map Complex.ofReal).det = Complex.ofReal M.1.det := by
      simpa [Complex.ofRealHom] using (RingHom.map_det Complex.ofRealHom M.1).symm
    rw [hM]; exact Complex.ofReal_ne_zero.mpr (SymplecticGroup.symplectic_det M.2).ne_zero
  have hcoeff := (M.1.map Complex.ofReal).det_eq_sign_charpoly_coeff
  rw [h0, mul_zero] at hcoeff; exact hdet hcoeff

private lemma charpoly_map_ofReal {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    (A.map Complex.ofReal).charpoly = Polynomial.map Complex.ofRealHom A.charpoly := by
  simpa [Complex.ofRealHom] using (A.charpoly_map Complex.ofRealHom)

theorem star_mem_roots_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {z : ℂ}
    (hz : z ∈ (M.1.map Complex.ofReal).charpoly.roots) :
    star z ∈ (M.1.map Complex.ofReal).charpoly.roots := by
  rw [charpoly_map_ofReal, Polynomial.mem_roots (M.1.charpoly_monic.map Complex.ofRealHom).ne_zero,
    Polynomial.IsRoot.def] at hz ⊢
  have hev := Polynomial.aeval_conj M.1.charpoly z
  have hmap (w : ℂ) : Polynomial.eval w (Polynomial.map Complex.ofRealHom M.1.charpoly) =
      Polynomial.aeval w M.1.charpoly := by
    rw [Polynomial.eval_map]; rfl
  rw [hmap, Complex.star_def, hev, ← hmap, hz, map_zero]

theorem inv_mem_roots_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {z : ℂ}
    (hz : z ∈ (M.1.map Complex.ofReal).charpoly.roots) :
    z⁻¹ ∈ (M.1.map Complex.ofReal).charpoly.roots := by
  have hz0 : z ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M (h ▸ hz)
  set A := M.1.map Complex.ofReal; set J := symplecticJ n ℂ
  have hATJ : Aᵀ * J * A = J := by
    have h1 : Aᵀ = M.1ᵀ.map Complex.ofReal := by ext _ _; simp [A]
    rw [h1, show J = (symplecticJ n ℝ).map Complex.ofReal from (map_ofReal_symplecticJ n).symm,
      ← map_ofReal_mul_mat, ← map_ofReal_mul_mat, mem_symplecticGroup_iff_symplecticJ.mp M.2]
  have hdetJ : J.det ≠ 0 := by
    have hsq := congrArg Matrix.det (symplecticJ_sq n ℂ); rw [Matrix.det_mul] at hsq
    intro h0; rw [h0, zero_mul, Matrix.det_neg, Fintype.card_sum, ← two_mul, pow_mul,
      neg_one_sq, one_pow, Matrix.det_one] at hsq; simp at hsq
  have hrt_iff (w : ℂ) : w ∈ A.charpoly.roots ↔ (A - w • 1).det = 0 := by
    rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one, show w • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - A = -(A - w • 1)
        by abel, Matrix.det_neg, mul_eq_zero]; simp
  have hid : Aᵀ * J * (A - z • 1) = (-z) • ((Aᵀ - z⁻¹ • 1) * J) := by
    rw [Matrix.mul_sub, hATJ, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz0, neg_one_smul, neg_smul,
      sub_neg_eq_add, add_comm, sub_eq_add_neg]
  have hdet0 := congrArg Matrix.det hid
  rw [Matrix.det_mul, Matrix.det_mul, (hrt_iff z).mp hz, mul_zero, Matrix.det_smul,
    Matrix.det_mul] at hdet0
  have hAT_det : (Aᵀ - z⁻¹ • 1).det = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdet0.symm).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr hz0)))).resolve_right hdetJ
  rw [hrt_iff, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, hAT_det]

theorem star_inv_mem_roots_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {z : ℂ}
    (hz : z ∈ (M.1.map Complex.ofReal).charpoly.roots) :
    (star z)⁻¹ ∈ (M.1.map Complex.ofReal).charpoly.roots :=
  inv_mem_roots_symplectic M (star_mem_roots_symplectic M hz)

private lemma kreinPosDim_hyperbolic_pair {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ_lt : ‖μ‖ < 1) :
    kreinPosDim (symplecticGenEigenspace M.1 μ ⊔ symplecticGenEigenspace M.1 (star μ)⁻¹) =
      Module.finrank ℂ (symplecticGenEigenspace M.1 μ) := by
  set U := symplecticGenEigenspace M.1 μ; set V := symplecticGenEigenspace M.1 (star μ)⁻¹
  have hp : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  have hne : μ ≠ (star μ)⁻¹ := fun h ↦ by
    have h1 := congrArg (· * ‖μ‖) (congrArg norm h)
    rw [norm_inv, norm_star, inv_mul_cancel₀ hp.ne'] at h1; nlinarith
  have hdisj : Disjoint U V :=
    Module.End.disjoint_genEigenspace (Matrix.toLin' (M.1.map Complex.ofReal)) hne ⊤ ⊤
  let W := U ⊔ V
  set Q := ((gelfandLidskiiBilin n).restrict (W.restrictScalars ℝ)).toQuadraticMap
  have hisoU :
      Q.IsTotallyIsotropic ((U.restrictScalars ℝ).comap (W.restrictScalars ℝ).subtype) := by
    rw [QuadraticMap.isTotallyIsotropic_iff]; rintro ⟨v, _⟩ hvU
    refine gelfandLidskiiForm_eq_zero_of_genEigenspace M.2 (fun h1 ↦ ?_) hvU hvU
    have hn := congrArg norm h1; rw [norm_mul, norm_star, norm_one] at hn; nlinarith
  have hisoV :
      Q.IsTotallyIsotropic ((V.restrictScalars ℝ).comap (W.restrictScalars ℝ).subtype) := by
    rw [QuadraticMap.isTotallyIsotropic_iff]; rintro ⟨v, _⟩ hvV
    refine gelfandLidskiiForm_eq_zero_of_genEigenspace M.2 (fun h1 ↦ ?_) hvV hvV
    rw [star_inv₀, star_star, inv_mul_eq_one₀ hμ0] at h1
    have hn := congrArg (· * ‖μ‖) (congrArg norm h1)
    rw [norm_inv, norm_star, inv_mul_cancel₀ hp.ne'] at hn; nlinarith
  have hnondeg : Q.Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
      LinearMap.ker_eq_bot']
    rintro ⟨x, hxW⟩ hx_orth
    refine Subtype.ext (symplecticSesquilinear_nondegenerate fun z ↦ ?_)
    suffices htop : (⊤ : Submodule ℂ (n ⊕ n → ℂ)) ≤ sesqOrthSub x from htop Submodule.mem_top
    rw [← iSup_symplecticGenEigenspace_roots_eq_top M.1]; refine iSup₂_le fun ν _ y hy ↦ ?_
    by_cases hνW : ν = μ ∨ ν = (star μ)⁻¹
    · have hyW : y ∈ W := hνW.elim (fun h ↦ Submodule.mem_sup_left (by subst h; exact hy))
        (fun h ↦ Submodule.mem_sup_right (by subst h; exact hy))
      refine eq_zero_of_gl_orth (W := W) (fun w hw ↦ ?_) hyW
      have hp := LinearMap.congr_fun hx_orth ⟨w, hw⟩
      rw [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply] at hp
      change gelfandLidskiiForm (x + w) (x + w) - gelfandLidskiiForm x x -
        gelfandLidskiiForm w w = 0 at hp
      rw [gelfandLidskiiForm_add_left, gelfandLidskiiForm_add_right, gelfandLidskiiForm_add_right,
        gelfandLidskiiForm_symm x w] at hp; linarith
    · push Not at hνW; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxW
      change symplecticSesquilinear (u + v) y = 0
      rw [symplecticSesquilinear_add_left,
        symplecticSesquilinear_eq_zero_of_genEigenspace M.2
          (fun h1 ↦ hνW.2 (eq_inv_of_mul_eq_one_right h1)) hu hy,
        symplecticSesquilinear_eq_zero_of_genEigenspace M.2 (fun h1 ↦ ?_) hv hy, add_zero]
      rw [star_inv₀, star_star] at h1; exact hνW.1 ((inv_mul_eq_one₀ hμ0).mp h1).symm
  have hsig := QuadraticForm.sigPos_eq_finrank_of_isCompl Q hnondeg
    (isCompl_realIncl hdisj) hisoU hisoV
  have h2 := two_mul_kreinPosDim_eq_sigPos_restrict W
  have hdimU : Module.finrank ℝ ((U.restrictScalars ℝ).comap (W.restrictScalars ℝ).subtype) =
      2 * Module.finrank ℂ U := by
    rw [← (realInclEquiv (le_sup_left : U ≤ W)).finrank_eq, finrank_real_of_complex]
  rw [hdimU, ← h2] at hsig; change kreinPosDim W = Module.finrank ℂ U; omega

theorem sum_firstKindMult_eq_kreinPosDim_biSup {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {B : Finset ℂ}
    (hB_sub : B ⊆ (M.1.map Complex.ofReal).charpoly.roots.toFinset)
    (hB_inv : ∀ z ∈ B, (star z)⁻¹ ∈ B) :
    ∑ μ ∈ B, firstKindMult M μ = kreinPosDim (⨆ μ ∈ B, symplecticGenEigenspace M.1 μ) := by
  let S_lt := B.filter (fun μ ↦ ‖μ‖ < 1); let S_eq := B.filter (fun μ ↦ ‖μ‖ = 1)
  have hμ0 : ∀ μ ∈ B, μ ≠ 0 := fun μ hμ h0 ↦
    zero_notMem_roots_symplectic M (h0 ▸ Multiset.mem_toFinset.mp (hB_sub hμ))
  let idx : Type := {μ // μ ∈ S_lt} ⊕ {μ // μ ∈ S_eq}
  let eigSet : idx → Finset ℂ := Sum.elim (fun μ ↦ {μ.1, (star μ.1)⁻¹}) (fun μ ↦ {μ.1})
  let block : idx → Submodule ℂ (n ⊕ n → ℂ) := fun i ↦ ⨆ z ∈ eigSet i, symplecticGenEigenspace M.1 z
  have hsup_eq : (⨆ i : idx, block i) = ⨆ μ ∈ B, symplecticGenEigenspace M.1 μ := by
    refine le_antisymm (iSup_le fun i ↦ iSup₂_le fun z hz ↦ ?_) (iSup₂_le fun ν hν ↦ ?_)
    · rcases i with μ | μ
      · simp only [eigSet, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact le_biSup _ (Finset.mem_filter.mp μ.2).1
        · exact le_biSup _ (hB_inv μ.1 (Finset.mem_filter.mp μ.2).1)
      · simp only [eigSet, Sum.elim_inr, Finset.mem_singleton] at hz; subst hz
        exact le_biSup _ (Finset.mem_filter.mp μ.2).1
    · rcases lt_trichotomy ‖ν‖ 1 with hlt | heq | hgt
      · exact le_trans (le_biSup _ (Finset.mem_insert_self ν _))
          (le_iSup block (Sum.inl ⟨ν, Finset.mem_filter.mpr ⟨hν, hlt⟩⟩))
      · exact le_trans (le_biSup _ (Finset.mem_singleton_self ν))
          (le_iSup block (Sum.inr ⟨ν, Finset.mem_filter.mpr ⟨hν, heq⟩⟩))
      · let μ := (star ν)⁻¹
        have hmem : μ ∈ S_lt := Finset.mem_filter.mpr ⟨hB_inv ν hν, by
          rw [norm_inv, norm_star]; exact inv_lt_one_of_one_lt₀ hgt⟩
        exact le_trans (le_biSup _ (by simp [eigSet, μ])) (le_iSup block (Sum.inl ⟨μ, hmem⟩))
  have hdisj_sets : ∀ i j : idx, i ≠ j → Disjoint (eigSet i) (eigSet j) := by
    have hnorm_ne1 : ∀ (μ : {μ // μ ∈ S_lt}) z, z ∈ eigSet (Sum.inl μ) → ‖z‖ ≠ 1 := by
      intro μ z hz h1
      have hlt := (Finset.mem_filter.mp μ.2).2; have h0 := hμ0 μ.1 (Finset.mem_filter.mp μ.2).1
      simp only [eigSet, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · linarith
      · rw [norm_inv, norm_star] at h1; linarith [(one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hlt]
    intro i j hij; rw [Finset.disjoint_left]; intro z hzi hzj
    rcases i with μ | μ <;> rcases j with μ' | μ'
    · have hlt := (Finset.mem_filter.mp μ.2).2; have hlt' := (Finset.mem_filter.mp μ'.2).2
      have h0 := hμ0 μ.1 (Finset.mem_filter.mp μ.2).1
      have h0' := hμ0 μ'.1 (Finset.mem_filter.mp μ'.2).1
      simp only [eigSet, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton] at hzi hzj
      rcases hzi with rfl | rfl <;> rcases hzj with h | h
      · exact hij (congrArg Sum.inl (Subtype.ext h))
      · have hn := congrArg norm h; rw [norm_inv, norm_star] at hn
        linarith [(one_lt_inv₀ (norm_pos_iff.mpr h0')).mpr hlt', hlt]
      · have hn := congrArg norm h; rw [norm_inv, norm_star] at hn
        linarith [(one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hlt, hlt']
      · exact hij (congrArg Sum.inl (Subtype.ext (by simpa using congrArg (fun w ↦ star w⁻¹) h)))
    · exact hnorm_ne1 μ z hzi ((Finset.mem_singleton.mp hzj) ▸ (Finset.mem_filter.mp μ'.2).2)
    · exact hnorm_ne1 μ' z hzj ((Finset.mem_singleton.mp hzi) ▸ (Finset.mem_filter.mp μ.2).2)
    · exact hij (congrArg Sum.inr (Subtype.ext
        ((Finset.mem_singleton.mp hzi).symm.trans (Finset.mem_singleton.mp hzj))))
  have hstar_mul_ne : ∀ i j : idx, i ≠ j → ∀ z ∈ eigSet i, ∀ w ∈ eigSet j, star z * w ≠ 1 := by
    intro i j hij z hzi w hzj hmul
    have hw : w = (star z)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    refine Finset.disjoint_left.mp (hdisj_sets i j hij) ?_ hzj
    rcases i with μ | μ
    · simp only [eigSet, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton] at hzi ⊢
      rcases hzi with rfl | rfl
      · exact Or.inr hw
      · exact Or.inl (by simpa [star_inv₀] using hw)
    · have hμ := (Finset.mem_filter.mp μ.2).2
      simp only [eigSet, Sum.elim_inr, Finset.mem_singleton] at hzi ⊢; rw [hzi] at hw
      have h1 : star μ.1 * μ.1 = 1 := by rw [Complex.star_def, Complex.conj_mul', hμ]; norm_num
      exact hw.trans (eq_inv_of_mul_eq_one_right h1).symm
  have hdisj_idx : (Finset.univ : Finset idx).SupIndep block := by
    have hind := Module.End.independent_maxGenEigenspace (Matrix.toLin' (M.1.map Complex.ofReal))
    rw [Finset.supIndep_iff_disjoint_erase]; intro i _ W hW1 hW2 x hx
    have h2 : W ≤ ⨆ z ∈ (Finset.univ.erase i).biUnion eigSet, symplecticGenEigenspace M.1 z := by
      refine hW2.trans ?_; rw [Finset.sup_eq_iSup]; refine iSup₂_le fun j hj ↦ ?_; dsimp [block]
      exact iSup₂_le fun z hz ↦ le_biSup (symplecticGenEigenspace M.1)
        (Finset.mem_biUnion.mpr ⟨j, hj, hz⟩)
    have hdj : Disjoint (eigSet i) ((Finset.univ.erase i).biUnion eigSet) :=
      Finset.disjoint_left.mpr fun z hzi hzj ↦ by
        obtain ⟨j, hj, hzj'⟩ := Finset.mem_biUnion.mp hzj
        exact Finset.disjoint_left.mp (hdisj_sets i j (Finset.ne_of_mem_erase hj).symm) hzi hzj'
    exact (hind.disjoint_biSup_biSup (Finset.disjoint_coe.mpr hdj)).le_bot ⟨hW1 hx, h2 hx⟩
  have horth_idx : ∀ i ∈ (Finset.univ : Finset idx), ∀ j ∈ (Finset.univ : Finset idx),
      i ≠ j → ∀ u ∈ block i, ∀ v ∈ block j, symplecticSesquilinear u v = 0 := by
    intro i _ j _ hij u hu v hv
    have hle_j (z : ℂ) (hzi : z ∈ eigSet i) (x : n ⊕ n → ℂ)
        (hx : x ∈ symplecticGenEigenspace M.1 z) : block j ≤ sesqOrthSub x :=
      iSup₂_le fun w hzj y hy ↦
        symplecticSesquilinear_eq_zero_of_genEigenspace M.2 (hstar_mul_ne i j hij z hzi w hzj) hx hy
    have hle_i : block i ≤ sesqOrthSub v := iSup₂_le fun z hzi x hx ↦ by
      change symplecticSesquilinear v x = 0
      rw [symplecticSesquilinear_conj_symm, hle_j z hzi x hx hv, star_zero, neg_zero]
    have h0 : symplecticSesquilinear v u = 0 := hle_i hu
    rw [symplecticSesquilinear_conj_symm, h0, star_zero, neg_zero]
  have hbi := kreinPosDim_biSup_of_ortho Finset.univ block hdisj_idx horth_idx
  simp only [Finset.mem_univ, iSup_pos, hsup_eq] at hbi
  rw [hbi, Fintype.sum_sum_type]
  have hsum_lt : ∑ μ : {μ // μ ∈ S_lt}, kreinPosDim (block (Sum.inl μ)) =
      ∑ μ ∈ S_lt, Module.finrank ℂ (symplecticGenEigenspace M.1 μ) := by
    rw [← Finset.sum_coe_sort S_lt (fun μ ↦ Module.finrank ℂ (symplecticGenEigenspace M.1 μ))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [block, eigSet, Sum.elim_inl, Finset.iSup_insert, Finset.iSup_singleton]
    exact kreinPosDim_hyperbolic_pair M
      (hμ0 μ.1 (Finset.mem_filter.mp μ.2).1) (Finset.mem_filter.mp μ.2).2
  have hsum_eq : ∑ μ : {μ // μ ∈ S_eq}, kreinPosDim (block (Sum.inr μ)) =
      ∑ μ ∈ S_eq, kreinPosDim (symplecticGenEigenspace M.1 μ) := by
    rw [← Finset.sum_coe_sort S_eq (fun μ ↦ kreinPosDim (symplecticGenEigenspace M.1 μ))]
    exact Finset.sum_congr rfl fun μ _ ↦ by simp [block, eigSet]
  rw [hsum_lt, hsum_eq]
  have h1 : ∑ μ ∈ B.filter (fun μ ↦ ‖μ‖ < 1), firstKindMult M μ =
      ∑ μ ∈ S_lt, Module.finrank ℂ (symplecticGenEigenspace M.1 μ) :=
    Finset.sum_congr rfl fun μ hμ ↦ firstKindMult_of_norm_lt_one M (Finset.mem_filter.mp hμ).2
  have h2 : ∑ μ ∈ (B.filter (fun μ ↦ ¬‖μ‖ < 1)).filter (fun μ ↦ ‖μ‖ = 1), firstKindMult M μ =
      ∑ μ ∈ S_eq, kreinPosDim (symplecticGenEigenspace M.1 μ) := by
    have hS : (B.filter (fun μ ↦ ¬‖μ‖ < 1)).filter (fun μ ↦ ‖μ‖ = 1) = S_eq := by
      ext μ; simp only [S_eq, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
    rw [hS]
    exact Finset.sum_congr rfl fun μ hμ ↦ firstKindMult_of_norm_eq_one M (Finset.mem_filter.mp hμ).2
  have h3 : ∑ μ ∈ (B.filter (fun μ ↦ ¬‖μ‖ < 1)).filter (fun μ ↦ ¬‖μ‖ = 1), firstKindMult M μ = 0 :=
    Finset.sum_eq_zero fun μ hμ ↦ by
      simp only [Finset.mem_filter] at hμ
      exact firstKindMult_of_one_lt_norm M (lt_of_le_of_ne (not_lt.mp hμ.1.2) (Ne.symm hμ.2))
  rw [← Finset.sum_filter_add_sum_filter_not B (fun μ ↦ ‖μ‖ < 1),
    ← Finset.sum_filter_add_sum_filter_not (B.filter (fun μ ↦ ¬‖μ‖ < 1)) (fun μ ↦ ‖μ‖ = 1),
    h1, h2, h3, add_zero]

/-- **Total multiplicity of eigenvalues of the first kind equals `n`**. -/
theorem sum_firstKindMult_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    ∑ μ ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset, firstKindMult M μ =
      Fintype.card n := by
  rw [sum_firstKindMult_eq_kreinPosDim_biSup M Finset.Subset.rfl fun z hz ↦
      Multiset.mem_toFinset.mpr (star_inv_mem_roots_symplectic M (Multiset.mem_toFinset.mp hz)),
    iSup_symplecticGenEigenspace_roots_eq_top, kreinPosDim_top]

/-- Multiset of the `n` Gelfand–Lidskii eigenvalues of the first kind of `M ∈ Sp(2n, ℝ)`. -/
def firstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : Multiset ℂ :=
  (M.1.map Complex.ofReal).charpoly.roots.toFinset.val.bind
    fun μ ↦ Multiset.replicate (firstKindMult M μ) μ

theorem count_firstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) (μ : ℂ) :
    (firstKindEigenvalues M).count μ = firstKindMult M μ := by
  rw [firstKindEigenvalues, Multiset.count_bind,
    Multiset.map_congr rfl fun ν _ ↦ Multiset.count_replicate μ ν (firstKindMult M ν),
    ← Finset.sum_eq_multiset_sum]
  by_cases hμ : μ ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset
  · rw [Finset.sum_eq_single μ (fun _ _ hν ↦ by simp [hν]) (fun h ↦ False.elim (h hμ))]; simp
  · rw [Finset.sum_eq_zero fun ν hν ↦ by simp [show ν ≠ μ from fun h ↦ hμ (h ▸ hν)]]
    exact (firstKindMult_eq_zero_of_not_mem_roots M (Multiset.mem_toFinset.not.mp hμ)).symm

@[simp] theorem card_firstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : (firstKindEigenvalues M).card = Fintype.card n := by
  rw [firstKindEigenvalues, Multiset.card_bind, ← Finset.sum_eq_multiset_sum]
  simp only [Function.comp_apply, Multiset.card_replicate]; exact sum_firstKindMult_eq M

theorem zero_notMem_firstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : (0 : ℂ) ∉ firstKindEigenvalues M := by
  rw [← Multiset.count_eq_zero, count_firstKindEigenvalues]
  exact firstKindMult_eq_zero_of_not_mem_roots M (zero_notMem_roots_symplectic M)

theorem mem_roots_of_mem_firstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ} {μ : ℂ} (hμ : μ ∈ firstKindEigenvalues M) :
    μ ∈ (M.1.map Complex.ofReal).charpoly.roots := by
  by_contra hnot; have hc := Multiset.count_pos.mpr hμ
  rw [count_firstKindEigenvalues, firstKindMult_eq_zero_of_not_mem_roots M hnot] at hc; omega

theorem norm_le_one_of_mem_firstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ} {μ : ℂ} (hμ : μ ∈ firstKindEigenvalues M) : ‖μ‖ ≤ 1 := by
  by_contra! hgt; have hc := Multiset.count_pos.mpr hμ
  rw [count_firstKindEigenvalues, firstKindMult_of_one_lt_norm M hgt] at hc; omega

/-- Unit-circle normalization `z ↦ z / ‖z‖` for nonzero complex numbers (defaulting to `1` at
`0`). -/
def complexNormalizeToCircle (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else ⟨z / ‖z‖, by simp [Submonoid.unitSphere, hz]⟩

theorem coe_complexNormalizeToCircle_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    (complexNormalizeToCircle z : ℂ) = z / ‖z‖ := by dsimp [complexNormalizeToCircle]; simp [hz]

theorem complexNormalizeToCircle_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    complexNormalizeToCircle z = ⟨z, by simp [Submonoid.unitSphere, hz]⟩ := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; norm_num at hz
  ext; dsimp [complexNormalizeToCircle]; simp [hz0, hz]

/-- Multiset of normalized first-kind eigenvalues `λ_j / |λ_j| ∈ S¹` of `M ∈ Sp(2n, ℝ)`. -/
def normFirstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : Multiset Circle :=
  (firstKindEigenvalues M).map complexNormalizeToCircle

@[simp] theorem card_normFirstKindEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : (normFirstKindEigenvalues M).card = Fintype.card n := by
  simp [normFirstKindEigenvalues]

/-- **Salamon–Zehnder map** `ρ : Sp(2n, ℝ) → S¹`, the product of normalized first-kind
eigenvalues. -/
def salamonZehnderRho {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : Circle := (normFirstKindEigenvalues M).prod

theorem salamonZehnderRho_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    salamonZehnderRho M = (normFirstKindEigenvalues M).prod := rfl

theorem salamonZehnderRho_eq_prod_roots {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : salamonZehnderRho M =
      ∏ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset,
        (complexNormalizeToCircle z) ^ firstKindMult M z := by
  rw [salamonZehnderRho_def, normFirstKindEigenvalues, firstKindEigenvalues, Multiset.map_bind,
    Multiset.prod_bind, ← Finset.prod_eq_multiset_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Symplectic conjugation invariance of first-kind multiplicities (Salamon–Zehnder property a). -/
theorem firstKindMult_conj {n : Type*} [Fintype n] [DecidableEq n]
    (N M : Matrix.symplecticGroup n ℝ) (μ : ℂ) :
    firstKindMult (N * M * N⁻¹) μ = firstKindMult M μ := by
  let e : (n ⊕ n → ℂ) ≃ₗ[ℂ] (n ⊕ n → ℂ) :=
    { toFun := (N.1.map Complex.ofReal).toLin', map_add' := fun _ _ ↦ map_add _ _ _,
      map_smul' := fun _ _ ↦ map_smul _ _ _,
      invFun := ((N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal).toLin',
      left_inv := fun v ↦ by
        change ((N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal) *ᵥ
          ((N.1.map Complex.ofReal) *ᵥ v) = v
        rw [mulVec_mulVec, ← map_ofReal_mul_mat,
          show (N⁻¹ : Matrix.symplecticGroup n ℝ).1 * N.1 = 1 from
            congrArg (·.1) (inv_mul_cancel N),
          Matrix.map_one Complex.ofReal rfl Complex.ofReal_one, one_mulVec],
      right_inv := fun v ↦ by
        change (N.1.map Complex.ofReal) *ᵥ
          (((N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal) *ᵥ v) = v
        rw [mulVec_mulVec, ← map_ofReal_mul_mat,
          show N.1 * (N⁻¹ : Matrix.symplecticGroup n ℝ).1 = 1 from
            congrArg (·.1) (mul_inv_cancel N),
          Matrix.map_one Complex.ofReal rfl Complex.ofReal_one, one_mulVec] }
  have hconj : Matrix.toLin' (((N * M * N⁻¹ : Matrix.symplecticGroup n ℝ).1).map Complex.ofReal) =
      e.conj (Matrix.toLin' (M.1.map Complex.ofReal)) := by
    refine LinearMap.ext fun v ↦ ?_
    change (((N.1 * M.1 * (N⁻¹ : Matrix.symplecticGroup n ℝ).1).map Complex.ofReal) *ᵥ v) =
      (N.1.map Complex.ofReal) *ᵥ ((M.1.map Complex.ofReal) *ᵥ
        (((N⁻¹ : Matrix.symplecticGroup n ℝ).1.map Complex.ofReal) *ᵥ v))
    rw [map_ofReal_mul_mat, map_ofReal_mul_mat, mulVec_mulVec, mulVec_mulVec]
  have hgen : symplecticGenEigenspace (N * M * N⁻¹ : Matrix.symplecticGroup n ℝ).1 μ =
      (symplecticGenEigenspace M.1 μ).map e.toLinearMap := by
    rw [symplecticGenEigenspace_def, hconj, Module.End.maxGenEigenspace_conj,
      symplecticGenEigenspace_def]
  rw [firstKindMult_def, firstKindMult_def, hgen]; split_ifs
  · exact e.finrank_map_eq (symplecticGenEigenspace M.1 μ)
  · exact kreinPosDim_map_of_eq e.injective (fun v ↦ gelfandLidskiiForm_mulVec N.2 v v) _
  · rfl

theorem firstKindEigenvalues_conj {n : Type*} [Fintype n] [DecidableEq n]
    (N M : Matrix.symplecticGroup n ℝ) :
    firstKindEigenvalues (N * M * N⁻¹) = firstKindEigenvalues M := by
  ext μ; rw [count_firstKindEigenvalues, count_firstKindEigenvalues, firstKindMult_conj]

theorem normFirstKindEigenvalues_conj {n : Type*} [Fintype n] [DecidableEq n]
    (N M : Matrix.symplecticGroup n ℝ) :
    normFirstKindEigenvalues (N * M * N⁻¹) = normFirstKindEigenvalues M := by
  rw [normFirstKindEigenvalues, firstKindEigenvalues_conj, normFirstKindEigenvalues]

theorem salamonZehnderRho_conj {n : Type*} [Fintype n] [DecidableEq n]
    (N M : Matrix.symplecticGroup n ℝ) :
    salamonZehnderRho (N * M * N⁻¹) = salamonZehnderRho M := by
  rw [salamonZehnderRho, normFirstKindEigenvalues_conj, salamonZehnderRho]

private lemma norm_eq_one_of_unitary_root {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : Bᴴ * B = 1) {z : ℂ} (hz : z ∈ B.charpoly.roots) : ‖z‖ = 1 := by
  have hhas : Module.End.HasEigenvalue B.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hhas
  have hBv : B *ᵥ v = z • v := Module.End.mem_eigenspace_iff.mp hv
  have hd : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hB, vecMul_one]
  rw [hBv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at hd
  have hre := congrArg Complex.re hd
  have hmu : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsum : (star v ⬝ᵥ v).re = ∑ i : n, Complex.normSq (v i) := by
    rw [dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.normSq_apply, Complex.mul_re]
  rw [hmu, Complex.re_ofReal_mul, hsum] at hre
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by by_contra! hall; exact hv0 (funext hall)
  have hpos := Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hsq1 : Complex.normSq z = 1 := by nlinarith
  rw [Complex.normSq_eq_norm_sq] at hsq1; nlinarith [norm_nonneg z]

/-- First-kind eigenvalues of `K(A)` equal the eigenvalues of `A ∈ U(n)` (property b). -/
theorem firstKindEigenvalues_unitaryInclusion {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.unitaryGroup n ℂ) :
    firstKindEigenvalues (unitaryInclusion A) = (A : Matrix n n ℂ).charpoly.roots := by
  let Umat : Matrix n n ℂ := A; let Uconj : Matrix n n ℂ := Umat.map (starRingEnd ℂ)
  let eSplit := kreinSplitEquiv n
  have hintertwine : ∀ p : (n → ℂ) × (n → ℂ),
      (Matrix.toLin' (Umat.realify.map Complex.ofReal)) (eSplit p) =
        eSplit ((Umat.toLin'.prodMap Uconj.toLin') p) := fun p ↦ by
    ext (i | i) <;>
      · simp only [Matrix.toLin'_apply, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
          realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl,
          realify_apply_inr_inr, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, eSplit,
          kreinSplitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
          Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          LinearMap.prodMap_apply, Uconj, Finset.mul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Complex.ext (by simp; ring) (by simp; ring)
  have hU_orth : ((unitaryInclusion A).1.map Complex.ofReal)ᴴ *
      ((unitaryInclusion A).1.map Complex.ofReal) = 1 := by
    have hct : ((unitaryInclusion A).1.map Complex.ofReal)ᴴ =
        (unitaryInclusion A).1ᵀ.map Complex.ofReal := by ext _ _; simp
    rw [hct, ← map_ofReal_mul_mat, coe_unitaryInclusion, (Matrix.mem_orthogonalGroup_iff' (n ⊕ n)
      ℝ).mp (Matrix.realify_mem_orthogonalGroup_iff.mpr A.2)]
    exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one
  have hgen_eq (μ : ℂ) : symplecticGenEigenspace (unitaryInclusion A).1 μ =
      ((Module.End.maxGenEigenspace Umat.toLin' μ).prod
        (Module.End.maxGenEigenspace Uconj.toLin' μ)).map eSplit.toLinearMap := by
    rw [symplecticGenEigenspace_def, coe_unitaryInclusion, ← Module.End.maxGenEigenspace_prodMap]
    exact (Module.End.map_genEigenspace_eq_of_intertwine (e := eSplit)
      (f := Umat.toLin'.prodMap Uconj.toLin')
      (g := Matrix.toLin' (Umat.realify.map Complex.ofReal))
      (fun p ↦ (hintertwine p).symm) μ ⊤).symm
  ext μ; rw [count_firstKindEigenvalues, Polynomial.count_roots]
  by_cases hbot : symplecticGenEigenspace (unitaryInclusion A).1 μ = ⊥
  · rw [firstKindMult_def, hbot]
    have hU_bot : Module.End.maxGenEigenspace Umat.toLin' μ = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have h0 : eSplit (x, 0) = 0 := (Submodule.mem_bot ℂ).mp
        (hbot ▸ (hgen_eq μ ▸ Submodule.mem_map_of_mem ⟨hx, Submodule.zero_mem _⟩))
      exact congrArg Prod.fst (eSplit.injective (h0.trans (map_zero eSplit).symm))
    have hrm : Umat.charpoly.rootMultiplicity μ = 0 := by
      rw [← Matrix.charpoly_toLin' Umat, ← LinearMap.finrank_maxGenEigenspace_eq, hU_bot,
        finrank_bot]
    rw [hrm]; split_ifs <;> simp [kreinPosDim_bot]
  · have hμ1 : ‖μ‖ = 1 := norm_eq_one_of_unitary_root hU_orth
      (not_not.mp ((symplecticGenEigenspace_eq_bot_iff (unitaryInclusion A).1 μ).not.mp hbot))
    rw [firstKindMult_of_norm_eq_one _ hμ1]
    let f₁ := eSplit.toLinearMap.comp (LinearMap.inl ℂ (n → ℂ) (n → ℂ))
    have hf₁ : Function.Injective f₁ := eSplit.injective.comp fun _ _ h ↦ congrArg Prod.fst h
    rw [hgen_eq, map_prod_eq_sup,
      kreinPosDim_sup_of_posDef (disjoint_map_inl_inr eSplit _ _),
      (Submodule.equivMapOfInjective f₁ hf₁ _).finrank_eq.symm,
      LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin']
    · rintro _ ⟨p1, _, rfl⟩ hv0; exact gl_kreinSplit_left_pos fun h1 ↦ hv0 (by subst h1; simp)
    · rintro _ ⟨q2, _, rfl⟩; exact gl_kreinSplit_right_nonpos q2

theorem normFirstKindEigenvalues_unitaryInclusion {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.unitaryGroup n ℂ) :
    (normFirstKindEigenvalues (unitaryInclusion A)).map (Subtype.val : Circle → ℂ) =
      (A : Matrix n n ℂ).charpoly.roots := by
  have h1 : ∀ z ∈ firstKindEigenvalues (unitaryInclusion A), ‖z‖ = 1 := fun z hz ↦
    norm_eq_one_of_unitary_root (Matrix.mem_unitaryGroup_iff'.mp A.2)
      (firstKindEigenvalues_unitaryInclusion A ▸ hz)
  calc (normFirstKindEigenvalues (unitaryInclusion A)).map (Subtype.val : Circle → ℂ)
      = (firstKindEigenvalues (unitaryInclusion A)).map
          (fun z ↦ (complexNormalizeToCircle z : ℂ)) := Multiset.map_map _ _ _
    _ = (firstKindEigenvalues (unitaryInclusion A)).map id :=
        Multiset.map_congr rfl fun z hz ↦ by
          rw [complexNormalizeToCircle_of_norm_eq_one (h1 z hz)]; rfl
    _ = (A : Matrix n n ℂ).charpoly.roots := by
        rw [Multiset.map_id, firstKindEigenvalues_unitaryInclusion]

/-- **Salamon–Zehnder unitary restriction** (property b): `ρ(K(A)) = det(A)` for `A ∈ U(n)`. -/
@[simp] theorem salamonZehnderRho_unitaryInclusion {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.unitaryGroup n ℂ) :
    salamonZehnderRho (unitaryInclusion A) = Matrix.UnitaryGroup.detCircle A := by
  apply Subtype.ext; rw [Matrix.UnitaryGroup.coe_detCircle, salamonZehnderRho_def]
  change Circle.coeHom (normFirstKindEigenvalues (unitaryInclusion A)).prod = _
  rw [map_multiset_prod]
  change ((normFirstKindEigenvalues (unitaryInclusion A)).map (Subtype.val : Circle → ℂ)).prod = _
  rw [normFirstKindEigenvalues_unitaryInclusion A,
    Matrix.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]

/-- Symplectic block sum `M₁ ⋄ M₂ ∈ Sp(2(n + m), ℝ)` via `Matrix.symplecticSum`. -/
def symplecticDiamond {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (M₁ : Matrix.symplecticGroup n ℝ) (M₂ : Matrix.symplecticGroup m ℝ) :
    Matrix.symplecticGroup (n ⊕ m) ℝ :=
  ⟨Matrix.symplecticSum M₁.1 M₂.1, Matrix.symplecticSum_mem_symplecticGroup M₁.2 M₂.2⟩

@[simp] theorem coe_symplecticDiamond {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (M₁ : Matrix.symplecticGroup n ℝ) (M₂ : Matrix.symplecticGroup m ℝ) :
    (symplecticDiamond M₁ M₂ : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) ℝ) =
      Matrix.symplecticSum M₁.1 M₂.1 := rfl

theorem firstKindMult_symplecticDiamond {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (M₁ : Matrix.symplecticGroup n ℝ) (M₂ : Matrix.symplecticGroup m ℝ) (μ : ℂ) :
    firstKindMult (symplecticDiamond M₁ M₂) μ = firstKindMult M₁ μ + firstKindMult M₂ μ := by
  let e : ((n ⊕ n → ℂ) × (m ⊕ m → ℂ)) ≃ₗ[ℂ] ((n ⊕ m) ⊕ (n ⊕ m) → ℂ) :=
    { toFun := fun p ↦ Sum.elim (Sum.elim (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl))
        (Sum.elim (p.1 ∘ Sum.inr) (p.2 ∘ Sum.inr))
      map_add' := fun _ _ ↦ by ext ((_ | _) | (_ | _)) <;> rfl
      map_smul' := fun _ _ ↦ by ext ((_ | _) | (_ | _)) <;> rfl
      invFun := fun w ↦ (Sum.elim (fun i ↦ w (.inl (.inl i))) (fun i ↦ w (.inr (.inl i))),
        Sum.elim (fun j ↦ w (.inl (.inr j))) (fun j ↦ w (.inr (.inr j))))
      left_inv := fun p ↦ by ext x <;> cases x <;> rfl
      right_inv := fun w ↦ by ext ((_ | _) | (_ | _)) <;> rfl }
  have hintertwine : ∀ p : (n ⊕ n → ℂ) × (m ⊕ m → ℂ),
      (Matrix.toLin' ((Matrix.symplecticSum M₁.1 M₂.1).map Complex.ofReal)) (e p) =
        e (((Matrix.toLin' (M₁.1.map Complex.ofReal)).prodMap
          (Matrix.toLin' (M₂.1.map Complex.ofReal))) p) := fun p ↦ by
    ext ((i | j) | (i | j)) <;>
      simp [Matrix.symplecticSum_def, Matrix.toLin'_apply, mulVec, dotProduct,
        Fintype.sum_sum_type, e, Equiv.sumSumSumComm]
  have hgen : symplecticGenEigenspace (symplecticDiamond M₁ M₂).1 μ =
      ((symplecticGenEigenspace M₁.1 μ).prod (symplecticGenEigenspace M₂.1 μ)).map
        e.toLinearMap := by
    rw [coe_symplecticDiamond, symplecticGenEigenspace_def, symplecticGenEigenspace_def,
      symplecticGenEigenspace_def, ← Module.End.maxGenEigenspace_prodMap]
    exact (Module.End.map_genEigenspace_eq_of_intertwine (e := e)
      (f := (Matrix.toLin' (M₁.1.map Complex.ofReal)).prodMap
        (Matrix.toLin' (M₂.1.map Complex.ofReal)))
      (g := Matrix.toLin' ((Matrix.symplecticSum M₁.1 M₂.1).map Complex.ofReal))
      (fun p ↦ (hintertwine p).symm) μ ⊤).symm
  have hsesq (p q : (n ⊕ n → ℂ) × (m ⊕ m → ℂ)) : symplecticSesquilinear (e p) (e q) =
      symplecticSesquilinear p.1 q.1 + symplecticSesquilinear p.2 q.2 := by
    rw [symplecticSesquilinear_eq_sum, Fintype.sum_sum_type, symplecticSesquilinear_eq_sum,
      symplecticSesquilinear_eq_sum]; rfl
  rw [firstKindMult_def, firstKindMult_def, firstKindMult_def]; split_ifs
  · set E₁ := symplecticGenEigenspace M₁.1 μ; set E₂ := symplecticGenEigenspace M₂.1 μ
    rw [hgen, e.finrank_map_eq, ← (E₁.prodEquiv E₂).finrank_eq.symm, Module.finrank_prod]
  · set E₁ := symplecticGenEigenspace M₁.1 μ; set E₂ := symplecticGenEigenspace M₂.1 μ
    have horth : ∀ u ∈ E₁.map (e.toLinearMap.comp (LinearMap.inl ℂ _ _)),
        ∀ v ∈ E₂.map (e.toLinearMap.comp (LinearMap.inr ℂ _ _)), gelfandLidskiiForm u v = 0 := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
      change -(symplecticSesquilinear (e (x, 0)) (e (0, y))).im = 0
      rw [hsesq]; simp [symplecticSesquilinear]
    rw [hgen, map_prod_eq_sup, kreinPosDim_sup_of_ortho (disjoint_map_inl_inr e E₁ E₂) horth,
      kreinPosDim_map_of_eq (e.injective.comp fun _ _ h ↦ congrArg Prod.fst h) (fun x ↦ by
        change -(symplecticSesquilinear (e (x, 0)) (e (x, 0))).im = _
        rw [hsesq]; simp [symplecticSesquilinear]) E₁,
      kreinPosDim_map_of_eq (e.injective.comp fun _ _ h ↦ congrArg Prod.snd h) (fun y ↦ by
        change -(symplecticSesquilinear (e (0, y)) (e (0, y))).im = _
        rw [hsesq]; simp [symplecticSesquilinear]) E₂]
  · rfl

theorem firstKindEigenvalues_symplecticDiamond {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (M₁ : Matrix.symplecticGroup n ℝ) (M₂ : Matrix.symplecticGroup m ℝ) :
    firstKindEigenvalues (symplecticDiamond M₁ M₂) =
      firstKindEigenvalues M₁ + firstKindEigenvalues M₂ := by
  ext μ; simp [Multiset.count_add, count_firstKindEigenvalues, firstKindMult_symplecticDiamond]

theorem normFirstKindEigenvalues_symplecticDiamond {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (M₁ : Matrix.symplecticGroup n ℝ) (M₂ : Matrix.symplecticGroup m ℝ) :
    normFirstKindEigenvalues (symplecticDiamond M₁ M₂) =
      normFirstKindEigenvalues M₁ + normFirstKindEigenvalues M₂ := by
  simp [normFirstKindEigenvalues, firstKindEigenvalues_symplecticDiamond]

theorem salamonZehnderRho_symplecticDiamond {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (M₁ : Matrix.symplecticGroup n ℝ) (M₂ : Matrix.symplecticGroup m ℝ) :
    salamonZehnderRho (symplecticDiamond M₁ M₂) =
      salamonZehnderRho M₁ * salamonZehnderRho M₂ := by
  simp [salamonZehnderRho, normFirstKindEigenvalues_symplecticDiamond]

end FirstKindAndRho

end Papers.arxiv_2609_03061
