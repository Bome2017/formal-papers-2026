module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2610_04574.MultilevelMatvec

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dirichlet-to-Neumann Block LDU, Manufactured PDE Check, and Absorbed Matvec Storage

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:
1. Two-subdomain DtN Schur complement, block-LDU factorization, and linear-system equivalence.
2. Manufactured two-subdomain PDE validation across the curved interface `x = γ(y, z)`.
3. Absorbed matvec storage (`StoredH2AbsorbedCoeffs`) eliminating physical/transformed copies.

Corresponds to `main_flat.tex` Section 5.2 (lines 2248–2299,
2370–2379) and Remark "Matvec storage" (lines 3093–3100). Source discrepancies: None.
-/

public section
noncomputable section
open scoped ComplexConjugate Matrix
namespace Papers.arxiv_2610_04574

/-! ### 1. Two-Subdomain Dirichlet-to-Neumann Schur Complement and Block LDU -/
section DtNSchur
variable {ι₁ ι₂ ιI ιΓ R : Type*}

/-- Block-diagonal interior stiffness matrix `K_II = diag(K₁₁, K₂₂)` for two subdomains. -/
def twoSubdomainInterior [Zero R] (K₁₁ : Matrix ι₁ ι₁ R) (K₂₂ : Matrix ι₂ ι₂ R) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R := Matrix.fromBlocks K₁₁ 0 0 K₂₂
theorem twoSubdomainInterior_def [Zero R] (K₁₁ : Matrix ι₁ ι₁ R) (K₂₂ : Matrix ι₂ ι₂ R) :
    twoSubdomainInterior K₁₁ K₂₂ = Matrix.fromBlocks K₁₁ 0 0 K₂₂ := by rfl
@[simp, grind =] theorem twoSubdomainInterior_apply_inl_inl [Zero R] (K₁₁ : Matrix ι₁ ι₁ R)
    (K₂₂ : Matrix ι₂ ι₂ R) (i j : ι₁) :
    twoSubdomainInterior K₁₁ K₂₂ (.inl i) (.inl j) = K₁₁ i j := by rfl
@[simp, grind =] theorem twoSubdomainInterior_apply_inr_inr [Zero R] (K₁₁ : Matrix ι₁ ι₁ R)
    (K₂₂ : Matrix ι₂ ι₂ R) (i j : ι₂) :
    twoSubdomainInterior K₁₁ K₂₂ (.inr i) (.inr j) = K₂₂ i j := by rfl
@[simp, grind =] theorem twoSubdomainInterior_apply_inl_inr [Zero R] (K₁₁ : Matrix ι₁ ι₁ R)
    (K₂₂ : Matrix ι₂ ι₂ R) (i : ι₁) (j : ι₂) :
    twoSubdomainInterior K₁₁ K₂₂ (.inl i) (.inr j) = 0 := by rfl
@[simp, grind =] theorem twoSubdomainInterior_apply_inr_inl [Zero R] (K₁₁ : Matrix ι₁ ι₁ R)
    (K₂₂ : Matrix ι₂ ι₂ R) (i : ι₂) (j : ι₁) :
    twoSubdomainInterior K₁₁ K₂₂ (.inr i) (.inl j) = 0 := by rfl

section Schur
variable [Fintype ιI] [Fintype ι₁] [Fintype ι₂] [DecidableEq ιI] [DecidableEq ι₁] [DecidableEq ι₂]
  [CommRing R]

/-- Discrete Dirichlet-to-Neumann Schur complement `S_Γ = K_ΓΓ - K_ΓI * K_II⁻¹ * K_IΓ`. -/
def schurDtN (K_II : Matrix ιI ιI R) (K_IΓ : Matrix ιI ιΓ R) (K_ΓI : Matrix ιΓ ιI R)
    (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K_II] : Matrix ιΓ ιΓ R := K_ΓΓ - K_ΓI * ⅟K_II * K_IΓ
theorem schurDtN_def (K_II : Matrix ιI ιI R) (K_IΓ : Matrix ιI ιΓ R) (K_ΓI : Matrix ιΓ ιI R)
    (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K_II] :
    schurDtN K_II K_IΓ K_ΓI K_ΓΓ = K_ΓΓ - K_ΓI * ⅟K_II * K_IΓ := by rfl
@[simp, grind =] theorem schurDtN_apply (K_II : Matrix ιI ιI R) (K_IΓ : Matrix ιI ιΓ R)
    (K_ΓI : Matrix ιΓ ιI R) (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K_II] (i j : ιΓ) :
    schurDtN K_II K_IΓ K_ΓI K_ΓΓ i j = K_ΓΓ i j - (K_ΓI * ⅟K_II * K_IΓ) i j := by rfl
/-- Invertibility of `twoSubdomainInterior K₁₁ K₂₂` from invertibility of both subdomains. -/
@[instance_reducible] def twoSubdomainInteriorInvertible (K₁₁ : Matrix ι₁ ι₁ R)
    (K₂₂ : Matrix ι₂ ι₂ R) [Invertible K₁₁] [Invertible K₂₂] :
    Invertible (twoSubdomainInterior K₁₁ K₂₂) :=
  Matrix.fromBlocksZero₁₂Invertible K₁₁ 0 K₂₂
theorem invOf_twoSubdomainInterior (K₁₁ : Matrix ι₁ ι₁ R) (K₂₂ : Matrix ι₂ ι₂ R)
    [Invertible K₁₁] [Invertible K₂₂] [Invertible (twoSubdomainInterior K₁₁ K₂₂)] :
    ⅟(twoSubdomainInterior K₁₁ K₂₂) = Matrix.fromBlocks (⅟K₁₁) 0 0 (⅟K₂₂) := by
  have hmul : twoSubdomainInterior K₁₁ K₂₂ * Matrix.fromBlocks (⅟K₁₁) 0 0 (⅟K₂₂) = 1 := by
    rw [twoSubdomainInterior_def, Matrix.fromBlocks_multiply]
    simp [← Matrix.fromBlocks_one]
  calc ⅟(twoSubdomainInterior K₁₁ K₂₂)
      = ⅟(twoSubdomainInterior K₁₁ K₂₂) *
          (twoSubdomainInterior K₁₁ K₂₂ * Matrix.fromBlocks (⅟K₁₁) 0 0 (⅟K₂₂)) := by
        rw [hmul, Matrix.mul_one]
    _ = Matrix.fromBlocks (⅟K₁₁) 0 0 (⅟K₂₂) := by
        rw [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
/-- Two-subdomain interface Schur complement with `K_II = diag(K₁₁, K₂₂)`. -/
def twoSubdomainSchur (K₁₁ : Matrix ι₁ ι₁ R) (K₂₂ : Matrix ι₂ ι₂ R) (K_IΓ₁ : Matrix ι₁ ιΓ R)
    (K_IΓ₂ : Matrix ι₂ ιΓ R) (K_ΓI₁ : Matrix ιΓ ι₁ R) (K_ΓI₂ : Matrix ιΓ ι₂ R)
    (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K₁₁] [Invertible K₂₂] : Matrix ιΓ ιΓ R :=
  let _ := twoSubdomainInteriorInvertible K₁₁ K₂₂
  schurDtN (twoSubdomainInterior K₁₁ K₂₂) (Matrix.fromRows K_IΓ₁ K_IΓ₂)
    (Matrix.fromCols K_ΓI₁ K_ΓI₂) K_ΓΓ
theorem twoSubdomainSchur_def (K₁₁ : Matrix ι₁ ι₁ R) (K₂₂ : Matrix ι₂ ι₂ R)
    (K_IΓ₁ : Matrix ι₁ ιΓ R) (K_IΓ₂ : Matrix ι₂ ιΓ R) (K_ΓI₁ : Matrix ιΓ ι₁ R)
    (K_ΓI₂ : Matrix ιΓ ι₂ R) (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K₁₁] [Invertible K₂₂] :
    let _ := twoSubdomainInteriorInvertible K₁₁ K₂₂
    twoSubdomainSchur K₁₁ K₂₂ K_IΓ₁ K_IΓ₂ K_ΓI₁ K_ΓI₂ K_ΓΓ =
      schurDtN (twoSubdomainInterior K₁₁ K₂₂) (Matrix.fromRows K_IΓ₁ K_IΓ₂)
        (Matrix.fromCols K_ΓI₁ K_ΓI₂) K_ΓΓ := by rfl
/-- Expanded two-subdomain Schur complement formula summing independent interior solves. -/
theorem twoSubdomainSchur_eq_sub (K₁₁ : Matrix ι₁ ι₁ R) (K₂₂ : Matrix ι₂ ι₂ R)
    (K_IΓ₁ : Matrix ι₁ ιΓ R) (K_IΓ₂ : Matrix ι₂ ιΓ R) (K_ΓI₁ : Matrix ιΓ ι₁ R)
    (K_ΓI₂ : Matrix ιΓ ι₂ R) (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K₁₁] [Invertible K₂₂] :
    twoSubdomainSchur K₁₁ K₂₂ K_IΓ₁ K_IΓ₂ K_ΓI₁ K_ΓI₂ K_ΓΓ =
      K_ΓΓ - K_ΓI₁ * ⅟K₁₁ * K_IΓ₁ - K_ΓI₂ * ⅟K₂₂ * K_IΓ₂ := by
  let _ := twoSubdomainInteriorInvertible K₁₁ K₂₂
  rw [twoSubdomainSchur_def, schurDtN_def, invOf_twoSubdomainInterior,
    Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add,
    Matrix.fromCols_mul_fromRows]; simp only [Matrix.mul_assoc, sub_sub]
/-- Exact block-LDU factorization of `[K_II, K_IΓ; K_ΓI, K_ΓΓ]` via `schurDtN`. -/
theorem block_ldu_factorization [Fintype ιΓ] [DecidableEq ιΓ] (K_II : Matrix ιI ιI R)
    (K_IΓ : Matrix ιI ιΓ R) (K_ΓI : Matrix ιΓ ιI R) (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K_II] :
    Matrix.fromBlocks K_II K_IΓ K_ΓI K_ΓΓ = Matrix.fromBlocks 1 0 (K_ΓI * ⅟K_II) 1 *
      Matrix.fromBlocks K_II 0 0 (schurDtN K_II K_IΓ K_ΓI K_ΓΓ) *
      Matrix.fromBlocks 1 (⅟K_II * K_IΓ) 0 1 := by
  rw [schurDtN_def]; exact Matrix.fromBlocks_eq_of_invertible₁₁ K_II K_IΓ K_ΓI K_ΓΓ
/-- Exact block-LDU factorization for the two-subdomain system with `K_II = diag(K₁₁, K₂₂)`. -/
theorem twoSubdomain_ldu_factorization [Fintype ιΓ] [DecidableEq ιΓ] (K₁₁ : Matrix ι₁ ι₁ R)
    (K₂₂ : Matrix ι₂ ι₂ R) (K_IΓ₁ : Matrix ι₁ ιΓ R) (K_IΓ₂ : Matrix ι₂ ιΓ R)
    (K_ΓI₁ : Matrix ιΓ ι₁ R) (K_ΓI₂ : Matrix ιΓ ι₂ R) (K_ΓΓ : Matrix ιΓ ιΓ R)
    [Invertible K₁₁] [Invertible K₂₂] :
    Matrix.fromBlocks (twoSubdomainInterior K₁₁ K₂₂) (Matrix.fromRows K_IΓ₁ K_IΓ₂)
        (Matrix.fromCols K_ΓI₁ K_ΓI₂) K_ΓΓ =
      Matrix.fromBlocks 1 0 (Matrix.fromCols (K_ΓI₁ * ⅟K₁₁) (K_ΓI₂ * ⅟K₂₂)) 1 *
        Matrix.fromBlocks (twoSubdomainInterior K₁₁ K₂₂) 0 0
          (twoSubdomainSchur K₁₁ K₂₂ K_IΓ₁ K_IΓ₂ K_ΓI₁ K_ΓI₂ K_ΓΓ) *
        Matrix.fromBlocks 1 (Matrix.fromRows (⅟K₁₁ * K_IΓ₁) (⅟K₂₂ * K_IΓ₂)) 0 1 := by
  let _ := twoSubdomainInteriorInvertible K₁₁ K₂₂
  rw [twoSubdomainSchur_def, block_ldu_factorization, invOf_twoSubdomainInterior,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
private lemma sum_elim_eq_iff {α β γ : Type*} (f₁ f₂ : α → γ) (g₁ g₂ : β → γ) :
    Sum.elim f₁ g₁ = Sum.elim f₂ g₂ ↔ f₁ = f₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ ⟨funext fun a ↦ congr_fun h (.inl a), funext fun b ↦ congr_fun h (.inr b)⟩,
   fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
/-- Exact linear-system equivalence confirming that `schurDtN` maps interface Dirichlet data
`g_Γ` to the interface flux `q_Γ` when interior forcing vanishes. -/
theorem schurDtN_mulVec_iff [Fintype ιΓ] (K_II : Matrix ιI ιI R) (K_IΓ : Matrix ιI ιΓ R)
    (K_ΓI : Matrix ιΓ ιI R) (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K_II]
    (u_I : ιI → R) (g_Γ q_Γ : ιΓ → R) :
    (Matrix.fromBlocks K_II K_IΓ K_ΓI K_ΓΓ).mulVec (Sum.elim u_I g_Γ) =
        Sum.elim (0 : ιI → R) q_Γ ↔
      u_I = -(⅟K_II *ᵥ (K_IΓ *ᵥ g_Γ)) ∧ (schurDtN K_II K_IΓ K_ΓI K_ΓΓ).mulVec g_Γ = q_Γ := by
  rw [Matrix.fromBlocks_mulVec, sum_elim_eq_iff]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hu : u_I = -(⅟K_II *ᵥ (K_IΓ *ᵥ g_Γ)) := by
      simpa [Matrix.mulVec_mulVec, Matrix.mulVec_neg] using
        congrArg (⅟K_II *ᵥ ·) (eq_neg_of_add_eq_zero_left h1)
    rw [hu, Matrix.mulVec_neg] at h2; rw [schurDtN_def, Matrix.sub_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_eq_add_neg, add_comm]; exact ⟨hu, h2⟩
  · refine ⟨by rw [h1]; simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec], ?_⟩
    rw [h1, Matrix.mulVec_neg, ← h2, schurDtN_def, Matrix.sub_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_eq_add_neg, add_comm]
/-- Two-subdomain Schur-reduction equivalence decoupling `u₁` and `u₂` into independent solves. -/
theorem twoSubdomain_schur_mulVec_iff [Fintype ιΓ] (K₁₁ : Matrix ι₁ ι₁ R) (K₂₂ : Matrix ι₂ ι₂ R)
    (K_IΓ₁ : Matrix ι₁ ιΓ R) (K_IΓ₂ : Matrix ι₂ ιΓ R) (K_ΓI₁ : Matrix ιΓ ι₁ R)
    (K_ΓI₂ : Matrix ιΓ ι₂ R) (K_ΓΓ : Matrix ιΓ ιΓ R) [Invertible K₁₁] [Invertible K₂₂]
    (u₁ : ι₁ → R) (u₂ : ι₂ → R) (g_Γ q_Γ : ιΓ → R) :
    (Matrix.fromBlocks (twoSubdomainInterior K₁₁ K₂₂) (Matrix.fromRows K_IΓ₁ K_IΓ₂)
        (Matrix.fromCols K_ΓI₁ K_ΓI₂) K_ΓΓ).mulVec (Sum.elim (Sum.elim u₁ u₂) g_Γ) =
        Sum.elim (0 : ι₁ ⊕ ι₂ → R) q_Γ ↔
      u₁ = -(⅟K₁₁ *ᵥ (K_IΓ₁ *ᵥ g_Γ)) ∧ u₂ = -(⅟K₂₂ *ᵥ (K_IΓ₂ *ᵥ g_Γ)) ∧
        (twoSubdomainSchur K₁₁ K₂₂ K_IΓ₁ K_IΓ₂ K_ΓI₁ K_ΓI₂ K_ΓΓ).mulVec g_Γ = q_Γ := by
  let _ := twoSubdomainInteriorInvertible K₁₁ K₂₂
  rw [twoSubdomainSchur_def, schurDtN_mulVec_iff, invOf_twoSubdomainInterior]
  have hinv : -(Matrix.fromBlocks (⅟K₁₁) 0 0 (⅟K₂₂) *ᵥ (Matrix.fromRows K_IΓ₁ K_IΓ₂ *ᵥ g_Γ)) =
      Sum.elim (-(⅟K₁₁ *ᵥ (K_IΓ₁ *ᵥ g_Γ))) (-(⅟K₂₂ *ᵥ (K_IΓ₂ *ᵥ g_Γ))) := by
    ext (i | i) <;> simp [Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec]
  rw [hinv, sum_elim_eq_iff, and_assoc]
end Schur
end DtNSchur

/-! ### 2. Manufactured Solution Validation across the Curved Interface `Γ` -/
section ManufacturedSolution
/-- Curved interface graph `γ(y, z) = 0.16 * sin(1.35 * π * y) * cos(1.15 * π * z)`. -/
def dtnInterfaceGamma (y z : ℝ) : ℝ :=
  0.16 * Real.sin (1.35 * Real.pi * y) * Real.cos (1.15 * Real.pi * z)
theorem dtnInterfaceGamma_def (y z : ℝ) : dtnInterfaceGamma y z =
    0.16 * Real.sin (1.35 * Real.pi * y) * Real.cos (1.15 * Real.pi * z) := by rfl
/-- Manufactured subdomain solution `u_a(x, y, z) = (x - γ(y, z)) / a`. -/
def dtnManufacturedSol (a x y z : ℝ) : ℝ := (x - dtnInterfaceGamma y z) / a
theorem dtnManufacturedSol_def (a x y z : ℝ) :
    dtnManufacturedSol a x y z = (x - dtnInterfaceGamma y z) / a := by rfl
/-- Exact manufactured forcing `f_a(x, y, z) = -∇ · (a ∇ u_a) + 0.25 * u_a`. -/
def dtnManufacturedForcing (a x y z : ℝ) : ℝ :=
  -(((1.35 * Real.pi) ^ 2 + (1.15 * Real.pi) ^ 2) * dtnInterfaceGamma y z) +
    0.25 * dtnManufacturedSol a x y z
theorem dtnManufacturedForcing_def (a x y z : ℝ) : dtnManufacturedForcing a x y z =
    -(((1.35 * Real.pi) ^ 2 + (1.15 * Real.pi) ^ 2) * dtnInterfaceGamma y z) +
      0.25 * dtnManufacturedSol a x y z := by rfl
/-- On `x = γ(y, z)`, the manufactured solution vanishes identically, giving continuity. -/
theorem dtnManufacturedSol_eq_zero_on_interface (a x y z : ℝ) (hx : x = dtnInterfaceGamma y z) :
    dtnManufacturedSol a x y z = 0 := by simp [dtnManufacturedSol_def, hx]
theorem dtnManufacturedSol_continuous_across_interface (a₁ a₂ x y z : ℝ)
    (hx : x = dtnInterfaceGamma y z) :
    dtnManufacturedSol a₁ x y z = dtnManufacturedSol a₂ x y z := by
  simp [dtnManufacturedSol_eq_zero_on_interface, hx]
private lemma hasDerivAt_linear_pi (c t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.pi * s) (c * Real.pi) t := by
  simpa using (hasDerivAt_id t).const_mul (c * Real.pi)
/-- Exact `y`-partial derivative of `γ(y, z)`. -/
theorem hasDerivAt_dtnInterfaceGamma_y (y z : ℝ) :
    HasDerivAt (fun t ↦ dtnInterfaceGamma t z)
      (0.16 * (1.35 * Real.pi) * Real.cos (1.35 * Real.pi * y) *
        Real.cos (1.15 * Real.pi * z)) y := by
  simpa [dtnInterfaceGamma_def, mul_assoc, mul_left_comm, mul_comm] using
    (((hasDerivAt_linear_pi 1.35 y).sin).const_mul 0.16).mul_const (Real.cos (1.15 * Real.pi * z))
/-- Exact `z`-partial derivative of `γ(y, z)`. -/
theorem hasDerivAt_dtnInterfaceGamma_z (y z : ℝ) :
    HasDerivAt (fun t ↦ dtnInterfaceGamma y t)
      (-(0.16 * (1.15 * Real.pi) * Real.sin (1.35 * Real.pi * y) *
        Real.sin (1.15 * Real.pi * z))) z := by
  simpa [dtnInterfaceGamma_def, mul_assoc, mul_left_comm, mul_comm] using
    ((hasDerivAt_linear_pi 1.15 z).cos).const_mul (0.16 * Real.sin (1.35 * Real.pi * y))
/-- Exact `x`-partial derivative `∂_x u_a = 1 / a`. -/
theorem hasDerivAt_dtnManufacturedSol_x (a x y z : ℝ) :
    HasDerivAt (fun t ↦ dtnManufacturedSol a t y z) (1 / a) x := by
  simpa [dtnManufacturedSol_def] using
    ((hasDerivAt_id x).sub_const (dtnInterfaceGamma y z)).div_const a
/-- Exact `y`-partial derivative `∂_y u_a = -∂_y γ / a`. -/
theorem hasDerivAt_dtnManufacturedSol_y (a x y z : ℝ) :
    HasDerivAt (fun t ↦ dtnManufacturedSol a x t z)
      (-(0.16 * (1.35 * Real.pi) * Real.cos (1.35 * Real.pi * y) *
        Real.cos (1.15 * Real.pi * z)) / a) y := by
  simpa [dtnManufacturedSol_def] using
    ((hasDerivAt_const y x).sub (hasDerivAt_dtnInterfaceGamma_y y z)).div_const a
/-- Exact `z`-partial derivative `∂_z u_a = -∂_z γ / a`. -/
theorem hasDerivAt_dtnManufacturedSol_z (a x y z : ℝ) :
    HasDerivAt (fun t ↦ dtnManufacturedSol a x y t)
      ((0.16 * (1.15 * Real.pi) * Real.sin (1.35 * Real.pi * y) *
        Real.sin (1.15 * Real.pi * z)) / a) z := by
  simpa [dtnManufacturedSol_def] using
    ((hasDerivAt_const z x).sub (hasDerivAt_dtnInterfaceGamma_z y z)).div_const a
/-- Exact second partial derivatives `∂²_x u_a = 0`, `∂²_y u_a`, `∂²_z u_a` and PDE identity. -/
theorem dtnManufacturedSol_pde_identity {a : ℝ} (ha : a ≠ 0) (x y z : ℝ) :
    -a * (deriv (fun t ↦ deriv (fun s ↦ dtnManufacturedSol a s y z) t) x +
        deriv (fun t ↦ deriv (fun s ↦ dtnManufacturedSol a x s z) t) y +
        deriv (fun t ↦ deriv (fun s ↦ dtnManufacturedSol a x y s) t) z) +
      0.25 * dtnManufacturedSol a x y z = dtnManufacturedForcing a x y z := by
  have hx1 : (fun t ↦ deriv (fun s ↦ dtnManufacturedSol a s y z) t) = fun _ ↦ 1 / a :=
    funext fun t ↦ (hasDerivAt_dtnManufacturedSol_x a t y z).deriv
  have hy1 : (fun t ↦ deriv (fun s ↦ dtnManufacturedSol a x s z) t) = _ :=
    funext fun t ↦ (hasDerivAt_dtnManufacturedSol_y a x t z).deriv
  have hz1 : (fun t ↦ deriv (fun s ↦ dtnManufacturedSol a x y s) t) = _ :=
    funext fun t ↦ (hasDerivAt_dtnManufacturedSol_z a x y t).deriv
  have hy2 : HasDerivAt (fun t ↦ -(0.16 * (1.35 * Real.pi) * Real.cos (1.35 * Real.pi * t) *
      Real.cos (1.15 * Real.pi * z)) / a)
      (-(0.16 * (1.35 * Real.pi) * (-Real.sin (1.35 * Real.pi * y) * (1.35 * Real.pi)) *
        Real.cos (1.15 * Real.pi * z)) / a) y := by
    simpa [mul_assoc] using ((((hasDerivAt_linear_pi 1.35 y).cos).const_mul
      (0.16 * (1.35 * Real.pi))).mul_const (Real.cos (1.15 * Real.pi * z))).neg.div_const a
  have hz2 : HasDerivAt (fun t ↦ (0.16 * (1.15 * Real.pi) * Real.sin (1.35 * Real.pi * y) *
      Real.sin (1.15 * Real.pi * t)) / a)
      ((0.16 * (1.15 * Real.pi) * Real.sin (1.35 * Real.pi * y) *
        (Real.cos (1.15 * Real.pi * z) * (1.15 * Real.pi))) / a) z := by
    simpa [mul_assoc] using (((hasDerivAt_linear_pi 1.15 z).sin).const_mul
      (0.16 * (1.15 * Real.pi) * Real.sin (1.35 * Real.pi * y))).div_const a
  rw [hx1, deriv_const', hy1, hy2.deriv, hz1, hz2.deriv, dtnManufacturedForcing_def,
    dtnInterfaceGamma_def]; change -a * (0 + _ + _) + _ = _; field_simp [ha]; ring
/-- Interface normal flux `a * (∇ u_a · ν)` along `ν = (1, -∂_y γ, -∂_z γ)` equals
`1 + (∂_y γ)^2 + (∂_z γ)^2` independently of `a ≠ 0`. -/
theorem dtnManufacturedSol_normal_flux_eq {a : ℝ} (ha : a ≠ 0) (x y z : ℝ) :
    let gy := deriv (fun t ↦ dtnInterfaceGamma t z) y
    let gz := deriv (fun t ↦ dtnInterfaceGamma y t) z
    a * (deriv (fun t ↦ dtnManufacturedSol a t y z) x * 1 +
        deriv (fun t ↦ dtnManufacturedSol a x t z) y * (-gy) +
        deriv (fun t ↦ dtnManufacturedSol a x y t) z * (-gz)) = 1 + gy ^ 2 + gz ^ 2 := by
  dsimp only; rw [(hasDerivAt_dtnInterfaceGamma_y y z).deriv,
    (hasDerivAt_dtnInterfaceGamma_z y z).deriv, (hasDerivAt_dtnManufacturedSol_x a x y z).deriv,
    (hasDerivAt_dtnManufacturedSol_y a x y z).deriv,
    (hasDerivAt_dtnManufacturedSol_z a x y z).deriv]; field_simp [ha]
/-- Unit-normal flux jump cancellation across `Γ` for any `a₁ ≠ 0`, `a₂ ≠ 0`. -/
theorem dtnManufacturedSol_flux_jump_eq_zero {a₁ a₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (x y z : ℝ) :
    let gy := deriv (fun t ↦ dtnInterfaceGamma t z) y
    let gz := deriv (fun t ↦ dtnInterfaceGamma y t) z
    let scale := Real.sqrt (1 + gy ^ 2 + gz ^ 2)
    a₁ * ((deriv (fun t ↦ dtnManufacturedSol a₁ t y z) x * 1 +
        deriv (fun t ↦ dtnManufacturedSol a₁ x t z) y * (-gy) +
        deriv (fun t ↦ dtnManufacturedSol a₁ x y t) z * (-gz)) / scale) -
      a₂ * ((deriv (fun t ↦ dtnManufacturedSol a₂ t y z) x * 1 +
        deriv (fun t ↦ dtnManufacturedSol a₂ x t z) y * (-gy) +
        deriv (fun t ↦ dtnManufacturedSol a₂ x y t) z * (-gz)) / scale) = 0 := by
  dsimp only; have h1 := dtnManufacturedSol_normal_flux_eq ha₁ x y z
  have h2 := dtnManufacturedSol_normal_flux_eq ha₂ x y z
  dsimp only at h1 h2; rw [← mul_div_assoc, ← mul_div_assoc, h1, h2, sub_self]
/-- Joint validation for the paper's diffusivities `a₁ = 1`, `a₂ = 4` on `Γ`. -/
theorem dtnManufacturedSol_paper_diffusivities (x y z : ℝ) (hx : x = dtnInterfaceGamma y z) :
    dtnManufacturedSol 1 x y z = dtnManufacturedSol 4 x y z ∧
      (let gy := deriv (fun t ↦ dtnInterfaceGamma t z) y
      let gz := deriv (fun t ↦ dtnInterfaceGamma y t) z
      let scale := Real.sqrt (1 + gy ^ 2 + gz ^ 2)
      1 * ((deriv (fun t ↦ dtnManufacturedSol 1 t y z) x * 1 +
          deriv (fun t ↦ dtnManufacturedSol 1 x t z) y * (-gy) +
          deriv (fun t ↦ dtnManufacturedSol 1 x y t) z * (-gz)) / scale) -
        4 * ((deriv (fun t ↦ dtnManufacturedSol 4 t y z) x * 1 +
          deriv (fun t ↦ dtnManufacturedSol 4 x t z) y * (-gy) +
          deriv (fun t ↦ dtnManufacturedSol 4 x y t) z * (-gz)) / scale) = 0) :=
  ⟨dtnManufacturedSol_continuous_across_interface 1 4 x y z hx,
    dtnManufacturedSol_flux_jump_eq_zero one_ne_zero (by norm_num) x y z⟩
end ManufacturedSolution

/-! ### 3. Remark (Matvec Storage): Absorbing Leaf Basis Factors -/
section AbsorbedMatvec
namespace NestedBases
variable {Box : Type*} [Fintype Box] [DecidableEq Box] {T : AdaptiveTree Box}
  {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
  {k : Box → ℕ} {ResIdx : Box → Type*} [∀ τ, Fintype (ResIdx τ)]
  [∀ τ, DecidableEq (ResIdx τ)] {𝕜 : Type*} [RCLike 𝕜]

/-- Stored $\mathcal{H}^2$ coefficient blocks with leaf basis factors `U_loc^*` and `V_loc`
absorbed into fine and coarse blocks so only transformed leaf vectors are kept. -/
structure StoredH2AbsorbedCoeffs (T : AdaptiveTree Box) (N : LevelNear T)
    (PhysIdx : T.Leaf → Type*) [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)]
    (k : Box → ℕ) (ResIdx : Box → Type*)
    [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)] (𝕜 : Type*) where
  /-- Surviving-residual block between same-level boxes `(ρ, σ)`. -/
  C_SR : ∀ ρ σ, Matrix (Fin (k ρ)) (ResIdx σ) 𝕜
  /-- Residual-surviving block between same-level boxes `(ρ, σ)`. -/
  C_RS : ∀ ρ σ, Matrix (ResIdx ρ) (Fin (k σ)) 𝕜
  /-- Residual-residual block between same-level boxes `(ρ, σ)`. -/
  C_RR : ∀ ρ σ, Matrix (ResIdx ρ) (ResIdx σ) 𝕜
  /-- Coarse leaf interaction block with `V_loc` absorbed on `lf`. -/
  C_coarse_abs : ∀ (ρ : Box) (lf : T.Leaf), Matrix (ResIdx ρ) (Fin (k lf.1) ⊕ ResIdx lf.1) 𝕜
  /-- Fine leaf interaction block with `U_loc^*` absorbed on `lf`. -/
  C_fine_abs : ∀ (lf : T.Leaf) (σ : Box), Matrix (Fin (k lf.1) ⊕ ResIdx lf.1) (ResIdx σ) 𝕜
  /-- Terminal surviving core block at coarsest level `N.ℓ₀`. -/
  C_term : Matrix (LevelSurvIdx T PhysIdx k N.ℓ₀) (LevelSurvIdx T PhysIdx k N.ℓ₀) 𝕜

/-- Reindexed leaf outgoing basis `U_loc` with row index `PhysIdx lf`. -/
def leafOutBasis (B : NestedBases T PhysIdx k ResIdx 𝕜) (lf : T.Leaf) :
    Matrix (PhysIdx lf) (Fin (k lf.1) ⊕ ResIdx lf.1) 𝕜 :=
  (B.U_loc lf.1).submatrix (inIdxLeafEquiv T PhysIdx k lf.2).symm id
/-- Reindexed leaf incoming basis `V_loc` with row index `PhysIdx lf`. -/
def leafInBasis (B : NestedBases T PhysIdx k ResIdx 𝕜) (lf : T.Leaf) :
    Matrix (PhysIdx lf) (Fin (k lf.1) ⊕ ResIdx lf.1) 𝕜 :=
  (B.V_loc lf.1).submatrix (inIdxLeafEquiv T PhysIdx k lf.2).symm id
/-- Absorb local leaf basis factors `U_loc^*` and `V_loc` into coarse and fine blocks. -/
def absorbStoredH2Coeffs (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) :
    StoredH2AbsorbedCoeffs T N PhysIdx k ResIdx 𝕜 where
  C_SR := C.C_SR; C_RS := C.C_RS; C_RR := C.C_RR
  C_coarse_abs ρ lf := C.C_coarse ρ lf * B.leafInBasis lf
  C_fine_abs lf σ := (B.leafOutBasis lf)ᴴ * C.C_fine lf σ; C_term := C.C_term
@[simp] theorem absorbStoredH2Coeffs_C_SR (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ρ σ : Box) :
    (B.absorbStoredH2Coeffs N C).C_SR ρ σ = C.C_SR ρ σ := by rfl
@[simp] theorem absorbStoredH2Coeffs_C_RS (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ρ σ : Box) :
    (B.absorbStoredH2Coeffs N C).C_RS ρ σ = C.C_RS ρ σ := by rfl
@[simp] theorem absorbStoredH2Coeffs_C_RR (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ρ σ : Box) :
    (B.absorbStoredH2Coeffs N C).C_RR ρ σ = C.C_RR ρ σ := by rfl
@[simp] theorem absorbStoredH2Coeffs_C_coarse_abs (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ρ : Box) (lf : T.Leaf) :
    (B.absorbStoredH2Coeffs N C).C_coarse_abs ρ lf = C.C_coarse ρ lf * B.leafInBasis lf := by rfl
@[simp] theorem absorbStoredH2Coeffs_C_fine_abs (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (lf : T.Leaf) (σ : Box) :
    (B.absorbStoredH2Coeffs N C).C_fine_abs lf σ = (B.leafOutBasis lf)ᴴ * C.C_fine lf σ := by rfl
@[simp] theorem absorbStoredH2Coeffs_C_term (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) :
    (B.absorbStoredH2Coeffs N C).C_term = C.C_term := by rfl
/-- Incoming-absorbed coarse block `U_R * C_coarse` acting on physical leaf vectors. -/
def absorbedCoarseInBlock (B : NestedBases T PhysIdx k ResIdx 𝕜) {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ρ : Box) (lf : T.Leaf) :
    Matrix (InIdx T PhysIdx k ρ) (PhysIdx lf) 𝕜 := B.U_R ρ * C.C_coarse ρ lf
/-- Incoming-absorbed fine block `C_fine * V_Rᴴ` acting on incoming box vectors. -/
def absorbedFineInBlock (B : NestedBases T PhysIdx k ResIdx 𝕜) {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (lf : T.Leaf) (σ : Box) :
    Matrix (PhysIdx lf) (InIdx T PhysIdx k σ) 𝕜 := C.C_fine lf σ * (B.V_R σ)ᴴ
theorem absorbedCoarseInBlock_mulVec (B : NestedBases T PhysIdx k ResIdx 𝕜) {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (ρ : Box) (lf : T.Leaf) (q_lf : PhysIdx lf → 𝕜) :
    (B.absorbedCoarseInBlock C ρ lf).mulVec q_lf =
      (B.U_R ρ).mulVec ((C.C_coarse ρ lf).mulVec q_lf) := by
  rw [absorbedCoarseInBlock, ← Matrix.mulVec_mulVec]
theorem absorbedFineInBlock_mulVec (B : NestedBases T PhysIdx k ResIdx 𝕜) {N : LevelNear T}
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (lf : T.Leaf) (σ : Box)
    (q_σ : InIdx T PhysIdx k σ → 𝕜) :
    (B.absorbedFineInBlock C lf σ).mulVec q_σ =
      (C.C_fine lf σ).mulVec (((B.V_R σ)ᴴ).mulVec q_σ) := by
  rw [absorbedFineInBlock, ← Matrix.mulVec_mulVec]
/-- Fine-pair contribution accumulated in transformed `(S_λ, R_λ)` coordinates for leaf `λ`. -/
def interactionFineLeafAbsVec (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (CA : StoredH2AbsorbedCoeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (lf : T.Leaf) : Fin (k lf.1) ⊕ ResIdx lf.1 → 𝕜 :=
  ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1),
    if lf.1 ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ then
      ∑ σ ∈ N.near ℓ lf.1 ∩ T.levelBoxes ℓ, (CA.C_fine_abs lf σ).mulVec (B.upwardResVec q σ)
    else 0
/-- Surviving interaction vector in the absorbed representation (using only `q̂_S, q̂_R`). -/
def interactionSurvVecAbs (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (CA : StoredH2AbsorbedCoeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) : Fin (k ρ) → 𝕜 :=
  (∑ σ ∈ N.near (T.lev ρ) ρ ∩ T.levelBoxes (T.lev ρ),
      (CA.C_SR ρ σ).mulVec (B.upwardResVec q σ)) +
    (if hρ : ρ ∈ T.levelBoxes N.ℓ₀ then
      ∑ σ : T.levelBoxes N.ℓ₀,
        (CA.C_term.submatrix
          (fun i ↦ ⟨⟨ρ, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hρ⟩, .compressed hρ i⟩)
          (fun j ↦ ⟨⟨σ.1, T.levelBoxes_subset_partitionBoxes N.ℓ₀ σ.2⟩,
            .compressed σ.2 j⟩)).mulVec (B.upwardSurvVec q σ.1)
    else 0) +
    if hLeaf : T.IsLeaf ρ then
      fun i ↦ B.interactionFineLeafAbsVec N CA q ⟨ρ, hLeaf⟩ (.inl i)
    else 0
/-- Residual interaction vector in the absorbed representation (using only `q̂_S, q̂_R`). -/
def interactionResVecAbs (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (CA : StoredH2AbsorbedCoeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (ρ : Box) : ResIdx ρ → 𝕜 :=
  (∑ σ ∈ N.near (T.lev ρ) ρ ∩ T.levelBoxes (T.lev ρ),
      ((CA.C_RS ρ σ).mulVec (B.upwardSurvVec q σ) +
        (CA.C_RR ρ σ).mulVec (B.upwardResVec q σ))) +
    (∑ lfb ∈ (N.near (T.lev ρ) ρ ∩
        (T.partitionBoxes (T.lev ρ) \ T.levelBoxes (T.lev ρ))).attach,
      let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
      (CA.C_coarse_abs ρ ⟨lfb.1, hLeaf⟩).mulVec
        (Sum.elim (B.upwardSurvVec q lfb.1) (B.upwardResVec q lfb.1))) +
    if hLeaf : T.IsLeaf ρ then
      fun r ↦ B.interactionFineLeafAbsVec N CA q ⟨ρ, hLeaf⟩ (.inr r)
    else 0
/-- Top-down downward pass propagating parent surviving vectors locally from `ℓ₀`. -/
def downwardPassAbsVec (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (uS : ∀ ρ, Fin (k ρ) → 𝕜) (uR : ∀ ρ, ResIdx ρ → 𝕜)
    (ℓ₀ : ℕ) (τ : Box) : InIdx T PhysIdx k τ → 𝕜 :=
  if T.lev τ < ℓ₀ then 0
  else
    let parentSurv : Fin (k τ) → 𝕜 :=
      if T.lev τ = ℓ₀ then 0
      else match hp : T.parent τ with
        | none => 0
        | some ρ =>
          have hmem : τ ∈ T.children ρ := (T.mem_children_iff_parent ρ τ).mpr hp
          have hnl := T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩)
          have : T.lev ρ < T.lev τ := by have := T.children_lev hmem; omega
          fun i ↦ downwardPassAbsVec B uS uR ℓ₀ ρ (.child hnl ⟨τ, hmem⟩ i)
    (B.U_S τ).mulVec (uS τ + parentSurv) + (B.U_R τ).mulVec (uR τ)
termination_by T.lev τ
/-- Three-pass matvec using only transformed box vectors (`q̂_S, q̂_R` and `û_S, û_R`). -/
def adaptiveTreeMatvecAbsorbed (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (CA : StoredH2AbsorbedCoeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) : T.TotalPhysIdx PhysIdx → 𝕜 :=
  fun ⟨lf, ip⟩ ↦
    B.downwardPassAbsVec (B.interactionSurvVecAbs N CA q) (B.interactionResVecAbs N CA q)
      N.ℓ₀ lf.1 (.leaf lf.2 ip)
theorem adaptiveTreeMatvecAbsorbed_def (B : NestedBases T PhysIdx k ResIdx 𝕜) (N : LevelNear T)
    (CA : StoredH2AbsorbedCoeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    B.adaptiveTreeMatvecAbsorbed N CA q = fun ⟨lf, ip⟩ ↦
      B.downwardPassAbsVec (B.interactionSurvVecAbs N CA q) (B.interactionResVecAbs N CA q)
        N.ℓ₀ lf.1 (.leaf lf.2 ip) := by rfl
@[simp, grind =] theorem adaptiveTreeMatvecAbsorbed_apply (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (CA : StoredH2AbsorbedCoeffs T N PhysIdx k ResIdx 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) (lf : T.Leaf) (ip : PhysIdx lf) :
    B.adaptiveTreeMatvecAbsorbed N CA q ⟨lf, ip⟩ =
      B.downwardPassAbsVec (B.interactionSurvVecAbs N CA q)
        (B.interactionResVecAbs N CA q) N.ℓ₀ lf.1 (.leaf lf.2 ip) := by rfl

private lemma lev_ge_of_isLeaf {ℓ₀ : ℕ} (hC : T.partitionBoxes ℓ₀ = T.levelBoxes ℓ₀)
    (lf : T.Leaf) : ℓ₀ ≤ T.lev lf.1 := by
  by_contra hlt; push Not at hlt
  have hp : lf.1 ∈ T.partitionBoxes ℓ₀ := T.mem_partitionBoxes_iff.mpr (Or.inr ⟨lf.2, hlt⟩)
  rw [hC, T.mem_levelBoxes_iff] at hp; omega

private lemma leafInBasis_mulVec_survRes (B : NestedBases T PhysIdx k ResIdx 𝕜) {lf : T.Leaf}
    (hV : IsUnitaryMatrix (B.V_loc lf.1)) (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    (B.leafInBasis lf).mulVec (Sum.elim (B.upwardSurvVec q lf.1) (B.upwardResVec q lf.1)) =
      fun j ↦ q ⟨lf, j⟩ := by
  have hVR : Sum.elim (B.upwardSurvVec q lf.1) (B.upwardResVec q lf.1) =
      (B.V_loc lf.1)ᴴ.mulVec (B.upwardInVec q lf.1) := by
    rw [B.upwardSurvVec_eq_calVS_mulVec, B.upwardResVec_eq_calVR_mulVec,
      B.upwardInVec_eq_calV_mulVec, B.calVS_def, B.calVR_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hVloc : B.V_loc lf.1 = Matrix.fromCols (B.V_S lf.1) (B.V_R lf.1) := rfl
    ext (i | r) <;> simp [hVloc, conjTranspose_fromCols, Matrix.fromRows_mulVec]
  have hmul : B.leafInBasis lf * (B.V_loc lf.1)ᴴ =
      (1 : Matrix (PhysIdx lf) (PhysIdx lf) 𝕜).submatrix
        (Equiv.refl _) (inIdxLeafEquiv T PhysIdx k lf.2) := by
    have hsub := Matrix.submatrix_mul_equiv (B.V_loc lf.1) (B.V_loc lf.1)ᴴ
      (inIdxLeafEquiv T PhysIdx k lf.2).symm (Equiv.refl _) (Equiv.refl _)
    rw [hV.2] at hsub; change B.leafInBasis lf * (B.V_loc lf.1)ᴴ = _ at hsub
    rw [hsub]; ext i j; simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]
    exact if_congr (Equiv.symm_apply_eq (inIdxLeafEquiv T PhysIdx k lf.2)) rfl rfl
  rw [hVR, Matrix.mulVec_mulVec, hmul, B.upwardInVec_of_isLeaf lf.2 q,
    Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]; ext j; simp

omit [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] in
private lemma parentEval_eq_of_parent {τ ρ : Box} (hpar : T.parent τ = some ρ)
    (hmem : τ ∈ T.children ρ) (hnl : ¬ T.IsLeaf ρ) (F : ∀ b, InIdx T PhysIdx k b → 𝕜) :
    (match hp : T.parent τ with
      | none => (0 : Fin (k τ) → 𝕜)
      | some ρ' =>
        have hmem' := (T.mem_children_iff_parent ρ' τ).mpr hp
        have hnl' := T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem'⟩)
        fun i ↦ F ρ' (.child hnl' ⟨τ, hmem'⟩ i)) =
      fun i ↦ F ρ (.child hnl ⟨τ, hmem⟩ i) := by
  split
  · rename_i hp'; cases hpar.symm.trans hp'
  · rename_i ρ' hp'; cases Option.some.inj (hpar.symm.trans hp'); rfl

private lemma downwardPassAbsVec_eq_add (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (uS : ∀ ρ, Fin (k ρ) → 𝕜) (uR : ∀ ρ, ResIdx ρ → 𝕜)
    {ℓ₀ : ℕ} (hUnit : B.IsUnitaryComplete ℓ₀) (v : ∀ lf : T.Leaf, PhysIdx lf → 𝕜) (τ : Box) :
    let uS' : ∀ ρ, Fin (k ρ) → 𝕜 := fun ρ ↦ uS ρ +
      if hL : T.IsLeaf ρ then fun i ↦ ((B.leafOutBasis ⟨ρ, hL⟩)ᴴ.mulVec (v ⟨ρ, hL⟩)) (.inl i)
      else 0
    let uR' : ∀ ρ, ResIdx ρ → 𝕜 := fun ρ ↦ uR ρ +
      if hL : T.IsLeaf ρ then fun r ↦ ((B.leafOutBasis ⟨ρ, hL⟩)ᴴ.mulVec (v ⟨ρ, hL⟩)) (.inr r)
      else 0
    B.downwardPassAbsVec uS' uR' ℓ₀ τ = B.downwardPassAbsVec uS uR ℓ₀ τ +
      if hL : T.IsLeaf τ ∧ ℓ₀ ≤ T.lev τ then
        fun idx ↦ v ⟨τ, hL.1⟩ (inIdxLeafEquiv T PhysIdx k hL.1 idx)
      else 0 := by
  intro uS' uR'
  induction hn : T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    conv_lhs => rw [downwardPassAbsVec]
    conv_rhs => rw [downwardPassAbsVec]
    by_cases h1 : T.lev τ < ℓ₀
    · simp only [h1, ↓reduceIte, zero_add]; exact (dite_eq_right_iff.mpr fun h ↦ by omega).symm
    have hpar_eq :
        (if T.lev τ = ℓ₀ then (0 : Fin (k τ) → 𝕜) else match hp : T.parent τ with
          | none => 0 | some ρ =>
            have hmem := (T.mem_children_iff_parent ρ τ).mpr hp
            have hnl := T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩)
            fun i ↦ B.downwardPassAbsVec uS' uR' ℓ₀ ρ (.child hnl ⟨τ, hmem⟩ i)) =
        (if T.lev τ = ℓ₀ then 0 else match hp : T.parent τ with
          | none => 0 | some ρ =>
            have hmem := (T.mem_children_iff_parent ρ τ).mpr hp
            have hnl := T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩)
            fun i ↦ B.downwardPassAbsVec uS uR ℓ₀ ρ (.child hnl ⟨τ, hmem⟩ i)) := by
      by_cases h2 : T.lev τ = ℓ₀
      · simp [h2]
      · obtain ⟨ρ, hpar, hmem, _⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev τ)
        have hnl := T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨τ, hmem⟩)
        have hih := ih _ (by have := T.children_lev hmem; omega) ρ rfl
        have hnil : (if hL : T.IsLeaf ρ ∧ ℓ₀ ≤ T.lev ρ then
            fun idx ↦ v ⟨ρ, hL.1⟩ (inIdxLeafEquiv T PhysIdx k hL.1 idx)
            else (0 : InIdx T PhysIdx k ρ → 𝕜)) = 0 :=
          dite_eq_right_iff.mpr fun h ↦ (hnl h.1).elim
        simp only [h2, ↓reduceIte,
          parentEval_eq_of_parent hpar hmem hnl (B.downwardPassAbsVec uS' uR' ℓ₀),
          parentEval_eq_of_parent hpar hmem hnl (B.downwardPassAbsVec uS uR ℓ₀),
          hih, Pi.add_apply, hnil, Pi.zero_apply, add_zero]
    by_cases hL : T.IsLeaf τ
    · have hℓ₀ : ℓ₀ ≤ T.lev τ := by omega
      have hU_mul : (B.U_S τ).mulVec
            (fun i ↦ ((B.leafOutBasis ⟨τ, hL⟩)ᴴ.mulVec (v ⟨τ, hL⟩)) (.inl i)) +
          (B.U_R τ).mulVec
            (fun r ↦ ((B.leafOutBasis ⟨τ, hL⟩)ᴴ.mulVec (v ⟨τ, hL⟩)) (.inr r)) =
          fun idx ↦ v ⟨τ, hL⟩ (inIdxLeafEquiv T PhysIdx k hL idx) := by
        have hUloc : B.U_loc τ = Matrix.fromCols (B.U_S τ) (B.U_R τ) := rfl
        have hmul : B.U_loc τ * (B.leafOutBasis ⟨τ, hL⟩)ᴴ =
            (1 : Matrix (PhysIdx ⟨τ, hL⟩) (PhysIdx ⟨τ, hL⟩) 𝕜).submatrix
              (inIdxLeafEquiv T PhysIdx k hL) (Equiv.refl _) := by
          have hsub := Matrix.submatrix_mul_equiv (B.U_loc τ) (B.U_loc τ)ᴴ
            (Equiv.refl _) (Equiv.refl _) (inIdxLeafEquiv T PhysIdx k hL).symm
          rw [(hUnit τ hℓ₀).1.2] at hsub; change B.U_loc τ * (B.leafOutBasis ⟨τ, hL⟩)ᴴ = _ at hsub
          rw [hsub]; ext i j; simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.one_apply]
          exact if_congr (Equiv.eq_symm_apply (inIdxLeafEquiv T PhysIdx k hL)) rfl rfl
        have hfc : (B.U_S τ).mulVec
              (fun i ↦ ((B.leafOutBasis ⟨τ, hL⟩)ᴴ.mulVec (v ⟨τ, hL⟩)) (.inl i)) +
            (B.U_R τ).mulVec
              (fun r ↦ ((B.leafOutBasis ⟨τ, hL⟩)ᴴ.mulVec (v ⟨τ, hL⟩)) (.inr r)) =
            (B.U_loc τ).mulVec ((B.leafOutBasis ⟨τ, hL⟩)ᴴ.mulVec (v ⟨τ, hL⟩)) := by
          rw [hUloc, Matrix.fromCols_mulVec]; rfl
        rw [hfc, Matrix.mulVec_mulVec, hmul, Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]; rfl
      simp only [h1, hL, ↓reduceIte, ↓reduceDIte, uS', uR']
      rw [hpar_eq]
      have hite : (if h : True ∧ ℓ₀ ≤ n then
            fun idx ↦ v ⟨τ, hL⟩ (inIdxLeafEquiv T PhysIdx k hL idx) else 0) =
          fun idx ↦ v ⟨τ, hL⟩ (inIdxLeafEquiv T PhysIdx k hL idx) := by
        simp [show ℓ₀ ≤ n by omega]
      rw [hite, ← hU_mul]
      simp only [Matrix.mulVec_add]; abel
    · simp only [h1, hL, false_and, ↓reduceIte, ↓reduceDIte, add_zero, uS', uR']; rw [hpar_eq]

private lemma calU_nonleaf_mulVec_apply (B : NestedBases T PhysIdx k ResIdx 𝕜)
    {ρ ν : Box} (hnl : ¬ T.IsLeaf ρ) (hmem : ν ∈ T.children ρ)
    {lf : T.Leaf} (hlfρ : lf ∈ T.descLeaves ρ) (hlfν : lf ∈ T.descLeaves ν)
    (ip : PhysIdx lf) (v : InIdx T PhysIdx k ρ → 𝕜) :
    ((B.calU ρ).mulVec v) ⟨⟨lf, hlfρ⟩, ip⟩ =
      ((B.calUS ν).mulVec fun i ↦ v (.child hnl ⟨ν, hmem⟩ i)) ⟨⟨lf, hlfν⟩, ip⟩ := by
  have hsymm : (T.nonleafBoxPhysEquiv PhysIdx hnl).symm ⟨⟨lf, hlfρ⟩, ip⟩ =
      ⟨⟨ν, hmem⟩, ⟨⟨lf, hlfν⟩, ip⟩⟩ :=
    (T.nonleafBoxPhysEquiv PhysIdx hnl).symm_apply_eq.mpr rfl
  rw [B.calU_of_not_isLeaf hnl]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← (inIdxNonleafEquiv T PhysIdx k hnl).symm.sum_comp, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Finset.sum_eq_single ⟨ν, hmem⟩]
  · simp only [hsymm, Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq]; rfl
  · intro c _ hc; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hsymm, Equiv.apply_symm_apply,
        Matrix.blockDiagonal'_apply_ne (M := fun x : T.children ρ ↦ B.calUS x.1) _ _ hc.symm,
        zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma downwardPassAbsVec_leaf_eq_sum (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (uS : ∀ ρ, Fin (k ρ) → 𝕜) (uR : ∀ ρ, ResIdx ρ → 𝕜) {ℓ₀ : ℕ} (lf : T.Leaf)
    (ip : PhysIdx lf) (hℓ₀ : ℓ₀ ≤ T.lev lf.1) :
    B.downwardPassAbsVec uS uR ℓ₀ lf.1 (.leaf lf.2 ip) =
      ∑ ℓ ∈ Finset.Ico ℓ₀ (T.lev lf.1 + 1),
        ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec (uS (T.ancestorAt ℓ lf.1)) +
          (B.calUR (T.ancestorAt ℓ lf.1)).mulVec (uR (T.ancestorAt ℓ lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩, ip⟩ := by
  have hanc : ∀ m (hm₀ : ℓ₀ ≤ m) (hm : m ≤ T.lev lf.1),
      ((B.calU (T.ancestorAt m lf.1)).mulVec
          (B.downwardPassAbsVec uS uR ℓ₀ (T.ancestorAt m lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf m lf⟩, ip⟩ =
        ∑ ℓ ∈ Finset.Ico ℓ₀ (m + 1),
          ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec (uS (T.ancestorAt ℓ lf.1)) +
            (B.calUR (T.ancestorAt ℓ lf.1)).mulVec (uR (T.ancestorAt ℓ lf.1)))
            ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩, ip⟩ := by
    intro m hm₀ hm
    induction hm₀ with
    | refl =>
      have hlev : T.lev (T.ancestorAt ℓ₀ lf.1) = ℓ₀ := by rw [T.lev_ancestorAt_eq_min]; omega
      simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
      rw [downwardPassAbsVec]
      simp only [hlev, lt_irrefl, ↓reduceIte, add_zero, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, ← B.calUS_def, ← B.calUR_def]
    | @step n hn ih =>
      have hhn : ℓ₀ ≤ n := hn
      set ν := T.ancestorAt (n + 1) lf.1 with hν_def
      have hlevν : T.lev ν = n + 1 := by rw [hν_def, T.lev_ancestorAt_eq_min]; omega
      obtain ⟨ρ, hp, hmem, hlevρ⟩ := T.exists_parent_of_pos (by omega : 0 < T.lev ν)
      have hnl := T.isLeaf_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨ν, hmem⟩)
      have hρ_anc : T.ancestorAt n lf.1 = ρ := by
        have h1 := T.ancestorAt_trans (by omega : n ≤ n + 1) lf.1
        rw [← hν_def, T.ancestorAt_of_lt_lev (by omega : n < T.lev ν) hp,
          T.ancestorAt_of_lev_le (by omega : T.lev ρ ≤ n)] at h1
        exact h1.symm
      have hlfν : lf ∈ T.descLeaves ν := hν_def ▸ T.mem_descLeaves_ancestorAt_leaf (n + 1) lf
      have hlfρ : lf ∈ T.descLeaves ρ := hρ_anc ▸ T.mem_descLeaves_ancestorAt_leaf n lf
      have hstep : ((B.calU ν).mulVec (B.downwardPassAbsVec uS uR ℓ₀ ν)) ⟨⟨lf, hlfν⟩, ip⟩ =
          ((B.calUS ν).mulVec (uS ν) + (B.calUR ν).mulVec (uR ν)) ⟨⟨lf, hlfν⟩, ip⟩ +
            ((B.calU ρ).mulVec (B.downwardPassAbsVec uS uR ℓ₀ ρ)) ⟨⟨lf, hlfρ⟩, ip⟩ := by
        conv_lhs => rw [downwardPassAbsVec]
        simp only [show ¬ T.lev ν < ℓ₀ by omega, show T.lev ν ≠ ℓ₀ by omega, ↓reduceIte,
          parentEval_eq_of_parent hp hmem hnl (B.downwardPassAbsVec uS uR ℓ₀),
          Matrix.mulVec_add, Pi.add_apply]
        have h1 : ((B.calU ν).mulVec ((B.U_S ν).mulVec (uS ν))) ⟨⟨lf, hlfν⟩, ip⟩ =
            ((B.calUS ν).mulVec (uS ν)) ⟨⟨lf, hlfν⟩, ip⟩ := by
          rw [Matrix.mulVec_mulVec, ← B.calUS_def]
        have h2 : ((B.calU ν).mulVec ((B.U_S ν).mulVec fun i ↦
              B.downwardPassAbsVec uS uR ℓ₀ ρ (.child hnl ⟨ν, hmem⟩ i))) ⟨⟨lf, hlfν⟩, ip⟩ =
            ((B.calU ρ).mulVec (B.downwardPassAbsVec uS uR ℓ₀ ρ)) ⟨⟨lf, hlfρ⟩, ip⟩ := by
          rw [Matrix.mulVec_mulVec, ← B.calUS_def,
            B.calU_nonleaf_mulVec_apply hnl hmem hlfρ hlfν ip]
        have h3 : ((B.calU ν).mulVec ((B.U_R ν).mulVec (uR ν))) ⟨⟨lf, hlfν⟩, ip⟩ =
            ((B.calUR ν).mulVec (uR ν)) ⟨⟨lf, hlfν⟩, ip⟩ := by
          rw [Matrix.mulVec_mulVec, ← B.calUR_def]
        rw [h1, h2, h3]; abel
      have hρ_eq : ((B.calU (T.ancestorAt n lf.1)).mulVec
          (B.downwardPassAbsVec uS uR ℓ₀ (T.ancestorAt n lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf n lf⟩, ip⟩ =
          ((B.calU ρ).mulVec (B.downwardPassAbsVec uS uR ℓ₀ ρ)) ⟨⟨lf, hlfρ⟩, ip⟩ := by
        cases hρ_anc; rfl
      have hν_eq1 : ((B.calU (T.ancestorAt n.succ lf.1)).mulVec
          (B.downwardPassAbsVec uS uR ℓ₀ (T.ancestorAt n.succ lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf n.succ lf⟩, ip⟩ =
          ((B.calU ν).mulVec (B.downwardPassAbsVec uS uR ℓ₀ ν)) ⟨⟨lf, hlfν⟩, ip⟩ := rfl
      have hν_eq2 : ((B.calUS (T.ancestorAt (n + 1) lf.1)).mulVec (uS (T.ancestorAt (n + 1) lf.1)) +
          (B.calUR (T.ancestorAt (n + 1) lf.1)).mulVec (uR (T.ancestorAt (n + 1) lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf (n + 1) lf⟩, ip⟩ =
          ((B.calUS ν).mulVec (uS ν) + (B.calUR ν).mulVec (uR ν)) ⟨⟨lf, hlfν⟩, ip⟩ := rfl
      rw [Finset.sum_Ico_succ_top (by omega : ℓ₀ ≤ n + 1), ← ih (by omega), hρ_eq,
        hν_eq1, hν_eq2, hstep, add_comm]
  have htop := hanc (T.lev lf.1) hℓ₀ le_rfl
  have hlfeq : T.ancestorAt (T.lev lf.1) lf.1 = lf.1 := T.ancestorAt_of_lev_le le_rfl
  rw [← htop]
  have hlf : lf ∈ T.descLeaves (T.ancestorAt (T.lev lf.1) lf.1) :=
    T.mem_descLeaves_ancestorAt_leaf _ lf
  have hlf' : lf ∈ T.descLeaves lf.1 := hlfeq ▸ hlf
  have hswap : ((B.calU (T.ancestorAt (T.lev lf.1) lf.1)).mulVec
        (B.downwardPassAbsVec uS uR ℓ₀ (T.ancestorAt (T.lev lf.1) lf.1))) ⟨⟨lf, hlf⟩, ip⟩ =
      ((B.calU lf.1).mulVec (B.downwardPassAbsVec uS uR ℓ₀ lf.1)) ⟨⟨lf, hlf'⟩, ip⟩ := by
    have hgen : ∀ b (hb : b = lf.1) (hm : lf ∈ T.descLeaves b),
        ((B.calU b).mulVec (B.downwardPassAbsVec uS uR ℓ₀ b)) ⟨⟨lf, hm⟩, ip⟩ =
        ((B.calU lf.1).mulVec (B.downwardPassAbsVec uS uR ℓ₀ lf.1)) ⟨⟨lf, hlf'⟩, ip⟩ := by
      rintro _ rfl _; rfl
    exact hgen _ hlfeq hlf
  rw [hswap, B.calU_of_isLeaf lf.2]; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  symm; rw [Finset.sum_eq_single (.leaf lf.2 ip)]
  · have h0 : T.leafBoxPhysEquiv PhysIdx lf ⟨⟨lf, hlf'⟩, ip⟩ = ip := rfl
    change (1 : Matrix _ _ 𝕜) _ _ * _ = _
    rw [h0, inIdxLeafEquiv_apply, Matrix.one_apply_eq, one_mul]
  · rintro (⟨hL, j⟩ | ⟨hnot, _, _⟩) _ hne
    · have hj : ip ≠ j := fun h ↦ hne (h ▸ rfl)
      have h0 : T.leafBoxPhysEquiv PhysIdx lf ⟨⟨lf, hlf'⟩, ip⟩ = ip := rfl
      change (1 : Matrix _ _ 𝕜) _ _ * _ = 0
      rw [h0, inIdxLeafEquiv_apply, Matrix.one_apply_ne hj, zero_mul]
    · exact (hnot lf.2).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma submatrix_triple_equiv {α β₁ β₂ γ₁ γ₂ δ R : Type*}
    [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂] [Semiring R] [Star R]
    (A : Matrix α β₁ R) (C : Matrix β₁ γ₁ R) (D : Matrix δ γ₁ R)
    (e₁ : β₂ ≃ β₁) (e₂ : γ₂ ≃ γ₁) :
    A.submatrix (Equiv.refl _) e₁ * C.submatrix e₁ e₂ * (D.submatrix (Equiv.refl _) e₂)ᴴ =
      A * C * Dᴴ := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]; rfl

private lemma calU_boxSurvFactorU_leaf (B' : NestedBases T PhysIdx k ResIdx 𝕜)
    {ℓ : ℕ} {b : Box} (hnm : b ∉ T.levelBoxes ℓ) (hLeaf : T.IsLeaf b) :
    B'.calU b * B'.boxSurvFactorU ℓ b =
      (1 : Matrix (PhysIdx ⟨b, hLeaf⟩) (PhysIdx ⟨b, hLeaf⟩) 𝕜).submatrix
        (T.leafBoxPhysEquiv PhysIdx ⟨b, hLeaf⟩)
        ((BoxSurvIdx.uncompressedEquiv hnm).trans (inIdxLeafEquiv T PhysIdx k hLeaf)) := by
  rw [B'.boxSurvFactorU_of_not_mem hnm, B'.calU_of_isLeaf hLeaf]
  have h1 : (1 : Matrix (InIdx T PhysIdx k b) (InIdx T PhysIdx k b) 𝕜).submatrix id
        (BoxSurvIdx.uncompressedEquiv (k := k) hnm) =
      (1 : Matrix (PhysIdx ⟨b, hLeaf⟩) (PhysIdx ⟨b, hLeaf⟩) 𝕜).submatrix
        (inIdxLeafEquiv T PhysIdx k hLeaf)
        ((BoxSurvIdx.uncompressedEquiv (k := k) hnm).trans
          (inIdxLeafEquiv T PhysIdx k hLeaf)) := by
    ext i j; simp [Matrix.one_apply]
  rw [h1]
  change (1 : Matrix (PhysIdx ⟨b, hLeaf⟩) (PhysIdx ⟨b, hLeaf⟩) 𝕜).submatrix
      (T.leafBoxPhysEquiv PhysIdx ⟨b, hLeaf⟩) (inIdxLeafEquiv T PhysIdx k hLeaf) *
    (1 : Matrix (PhysIdx ⟨b, hLeaf⟩) (PhysIdx ⟨b, hLeaf⟩) 𝕜).submatrix
      (inIdxLeafEquiv T PhysIdx k hLeaf)
      ((BoxSurvIdx.uncompressedEquiv (k := k) hnm).trans
        (inIdxLeafEquiv T PhysIdx k hLeaf)) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]

private lemma mul_boxResFactorV_conjTranspose_eq_zero (B : NestedBases T PhysIdx k ResIdx 𝕜)
    {ℓ : ℕ} {b : Box} (hb : b ∉ T.levelBoxes ℓ) {m : Type*}
    (M : Matrix m (BoxResIdx (T.levelBoxes ℓ) ResIdx b) 𝕜) :
    M * (B.calV b * B.boxResFactorV ℓ b)ᴴ = 0 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hb).elim r

omit [∀ lf, DecidableEq (PhysIdx lf)] in
private lemma mulVec_boxPhysIncl_eq (ℓ : ℕ)
    (M : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    (q : T.TotalPhysIdx PhysIdx → 𝕜) {τ : Box} (p : T.BoxPhysIdx PhysIdx τ) :
    M.mulVec q (T.boxPhysIncl τ p) =
      ∑ σ : T.partitionBoxes ℓ, (boxSubblock M τ σ.1).mulVec (q ∘ T.boxPhysIncl σ.1) p := by
  simp only [Matrix.mulVec, dotProduct, boxSubblock_apply, Function.comp_apply]
  rw [← (T.levelPhysEquiv PhysIdx ℓ).sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma]; rfl

private lemma assembledH2_term_mulVec_apply (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (hCoarsest : T.partitionBoxes N.ℓ₀ = T.levelBoxes N.ℓ₀)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜)
    (lf : T.Leaf) (ip : PhysIdx lf) (hℓ₀_lf : N.ℓ₀ ≤ T.lev lf.1) :
    ((B.calUS_level N.ℓ₀ * C.C_term * (B.calVS_level N.ℓ₀)ᴴ).mulVec q) ⟨lf, ip⟩ =
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
          (B.interactionTermSurvVec N C q (T.ancestorAt ℓ lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩, ip⟩ := by
  have hsingle : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1), ℓ ≠ N.ℓ₀ →
      ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
        (B.interactionTermSurvVec N C q (T.ancestorAt ℓ lf.1)))
        ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩, ip⟩ = 0 := by
    intro ℓ hℓ hne; rw [Finset.mem_Ico] at hℓ
    have hnm : T.ancestorAt ℓ lf.1 ∉ T.levelBoxes N.ℓ₀ := by
      rw [T.mem_levelBoxes_iff, T.lev_ancestorAt_eq_min]; omega
    simp [interactionTermSurvVec_def, hnm]
  rw [Finset.sum_eq_single N.ℓ₀ hsingle
    (fun h ↦ (h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim)]
  set τ₀ := T.ancestorAt N.ℓ₀ lf.1
  have hτ₀p : τ₀ ∈ T.partitionBoxes N.ℓ₀ := T.ancestorAt_leaf_mem_partitionBoxes N.ℓ₀ lf
  have hτ₀m : τ₀ ∈ T.levelBoxes N.ℓ₀ := hCoarsest ▸ hτ₀p
  have hlf₀ : lf ∈ T.descLeaves τ₀ := T.mem_descLeaves_ancestorAt_leaf N.ℓ₀ lf
  change ((B.calUS_level N.ℓ₀ * C.C_term * (B.calVS_level N.ℓ₀)ᴴ).mulVec q)
      (T.boxPhysIncl τ₀ ⟨⟨lf, hlf₀⟩, ip⟩) = _
  rw [mulVec_boxPhysIncl_eq N.ℓ₀]
  have hterm : interactionTermSurvVec B N C q τ₀ = ∑ σ : T.levelBoxes N.ℓ₀,
      (C.C_term.submatrix
        (fun i ↦ ⟨⟨τ₀, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hτ₀m⟩, .compressed hτ₀m i⟩)
        (fun j ↦ ⟨⟨σ.1, T.levelBoxes_subset_partitionBoxes N.ℓ₀ σ.2⟩,
          .compressed σ.2 j⟩)).mulVec (B.upwardSurvVec q σ.1) := by
    rw [interactionTermSurvVec_def]; simp [hτ₀m]
  rw [hterm, Matrix.mulVec_sum, Finset.sum_apply]
  let e : T.partitionBoxes N.ℓ₀ ≃ T.levelBoxes N.ℓ₀ :=
    Equiv.subtypeEquivRight fun b ↦ by rw [hCoarsest]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun ⟨σ, hσm⟩ _ ↦ ?_
  have hσp : σ ∈ T.partitionBoxes N.ℓ₀ := T.levelBoxes_subset_partitionBoxes N.ℓ₀ hσm
  have he_eq : e.symm ⟨σ, hσm⟩ = ⟨σ, hσp⟩ := Subtype.ext rfl
  rw [he_eq]
  have hc_sub : C.C_term.submatrix (fun s ↦ ⟨⟨τ₀, hτ₀p⟩, s⟩) (fun s' ↦ ⟨⟨σ, hσp⟩, s'⟩) =
      (C.C_term.submatrix
        (fun i ↦ ⟨⟨τ₀, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hτ₀m⟩, .compressed hτ₀m i⟩)
        (fun j ↦ ⟨⟨σ, hσp⟩, .compressed hσm j⟩)).submatrix
        (BoxSurvIdx.compressedEquiv hτ₀m) (BoxSurvIdx.compressedEquiv hσm) := by
    ext (⟨_, i⟩ | ⟨hn, _⟩) (⟨_, j⟩ | ⟨hn', _⟩) <;>
      first | rfl | exact (hn' hσm).elim | exact (hn hτ₀m).elim
  have hblock : boxSubblock (B.calUS_level N.ℓ₀ * C.C_term * (B.calVS_level N.ℓ₀)ᴴ) τ₀ σ =
      B.calUS τ₀ * C.C_term.submatrix
        (fun i ↦ ⟨⟨τ₀, T.levelBoxes_subset_partitionBoxes N.ℓ₀ hτ₀m⟩, .compressed hτ₀m i⟩)
        (fun j ↦ ⟨⟨σ, hσp⟩, .compressed hσm j⟩) * (B.calVS σ)ᴴ := by
    rw [B.calUS_level_eq_blockDiagonal', B.calVS_level_def, B.swap.calUS_level_eq_blockDiagonal',
      boxSubblock_level_blockDiagonal' _ _ C.C_term hτ₀p hσp, hc_sub,
      B.calUS_submatrix_compressed hτ₀m, B.swap.calUS_submatrix_compressed hσm, swap_calUS]
    exact submatrix_triple_equiv _ _ _ _ _
  dsimp only
  rw [hblock, B.upwardSurvVec_eq_calVS_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma levelZeroSSMatrix_mulVec_of_le (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜)
    (lf : T.Leaf) (ip : PhysIdx lf) {ℓ : ℕ} (hℓ_lf : ℓ ≤ T.lev lf.1) :
    ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q) ⟨lf, ip⟩ =
      ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
          (B.interactionColleagueSurvVec N C q (T.ancestorAt ℓ lf.1)) +
        (B.calUR (T.ancestorAt ℓ lf.1)).mulVec
          (B.interactionResVec N C q (T.ancestorAt ℓ lf.1)))
        ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩, ip⟩ := by
  have hanc_eq : T.lev (T.ancestorAt ℓ lf.1) = ℓ := by rw [T.lev_ancestorAt_eq_min]; omega
  suffices ∀ (ℓ' : ℕ) (τ : Box) (hlev : T.lev τ = ℓ') (hanc : T.ancestorAt ℓ lf.1 = τ)
      (hτm : τ ∈ T.levelBoxes ℓ') (hlfτ : lf ∈ T.descLeaves τ),
      ((B.levelZeroSSMatrix ℓ' (C.levelSR ℓ') (C.levelRS ℓ') (C.levelRR ℓ')).mulVec q) ⟨lf, ip⟩ =
        ((B.calUS τ).mulVec (B.interactionColleagueSurvVec N C q τ) +
          (B.calUR τ).mulVec (B.interactionResVec N C q τ)) ⟨⟨lf, hlfτ⟩, ip⟩ by
    have hτ := this ℓ (T.ancestorAt ℓ lf.1) hanc_eq rfl (T.mem_levelBoxes_iff.mpr hanc_eq)
      (T.mem_descLeaves_ancestorAt_leaf ℓ lf)
    exact hτ
  intro ℓ' τ hlev _ hτm hlfτ'
  subst hlev; set ℓ := T.lev τ
  have hτp : τ ∈ T.partitionBoxes ℓ := T.levelBoxes_subset_partitionBoxes ℓ hτm
  change ((B.levelZeroSSMatrix ℓ _ _ _).mulVec q) (T.boxPhysIncl τ ⟨⟨lf, hlfτ'⟩, ip⟩) = _
  rw [mulVec_boxPhysIncl_eq ℓ]
  let fTerm : Box → 𝕜 := fun σ ↦
    if hσm : σ ∈ T.levelBoxes ℓ then
      if σ ∈ N.near ℓ τ then
        ((B.calUS τ).mulVec ((C.C_SR τ σ).mulVec (B.upwardResVec q σ)) +
          ((B.calUR τ).mulVec ((C.C_RS τ σ).mulVec (B.upwardSurvVec q σ)) +
            (B.calUR τ).mulVec ((C.C_RR τ σ).mulVec (B.upwardResVec q σ)))) ⟨⟨lf, hlfτ'⟩, ip⟩
      else 0
    else if hσ : σ ∈ T.partitionBoxes ℓ ∧ σ ∈ N.near ℓ τ then
      let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hσ.1, hσm⟩)).1
      ((B.calUR τ).mulVec ((C.C_coarse τ ⟨σ, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨σ, hLeaf⟩, j⟩)))
        ⟨⟨lf, hlfτ'⟩, ip⟩
    else 0
  have hterm (σ : Box) (hσp : σ ∈ T.partitionBoxes ℓ) :
      (boxSubblock (B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)) τ σ).mulVec
          (q ∘ T.boxPhysIncl σ) ⟨⟨lf, hlfτ'⟩, ip⟩ = fTerm σ := by
    rw [B.boxSubblock_levelZeroSSMatrix hτp hσp]
    dsimp only [fTerm]
    by_cases hσm : σ ∈ T.levelBoxes ℓ <;> simp only [hσm, ↓reduceDIte]
    · by_cases hnear : σ ∈ N.near ℓ τ <;> simp only [hnear, ↓reduceIte]
      · have hs1 : (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) =
            (C.C_SR τ σ).submatrix (BoxSurvIdx.compressedEquiv hτm)
              (BoxResIdx.compressedEquiv hσm) := by
          ext (⟨_, i⟩ | ⟨hn, _⟩) ⟨_, r⟩ <;> first | exact (hn hτm).elim | simp [hnear]
        have hs2 : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) =
            (C.C_RS τ σ).submatrix (BoxResIdx.compressedEquiv hτm)
              (BoxSurvIdx.compressedEquiv hσm) := by
          ext ⟨_, r⟩ (⟨_, j⟩ | ⟨hn, _⟩) <;> first | exact (hn hσm).elim | simp [hnear]
        have hs3 : (C.levelRR ℓ).submatrix (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) =
            (C.C_RR τ σ).submatrix (BoxResIdx.compressedEquiv hτm)
              (BoxResIdx.compressedEquiv hσm) := by ext ⟨_, r₁⟩ ⟨_, r₂⟩; simp [hnear]
        have hV_R : B.calV σ * B.boxResFactorV ℓ σ =
            (B.calVR σ).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hσm) :=
          B.swap.calUR_submatrix_compressed hσm
        have hV_S : B.calV σ * B.boxSurvFactorV ℓ σ =
            (B.calVS σ).submatrix (Equiv.refl _) (BoxSurvIdx.compressedEquiv hσm) :=
          B.swap.calUS_submatrix_compressed hσm
        have hb1 : B.calU τ * B.boxSurvFactorU ℓ τ *
            (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) *
            (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = B.calUS τ * C.C_SR τ σ * (B.calVR σ)ᴴ := by
          rw [B.calUS_submatrix_compressed hτm, hs1, hV_R]; exact submatrix_triple_equiv _ _ _ _ _
        have hb2 : B.calU τ * B.boxResFactorU ℓ τ *
            (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) *
            (B.calV σ * B.boxSurvFactorV ℓ σ)ᴴ = B.calUR τ * C.C_RS τ σ * (B.calVS σ)ᴴ := by
          rw [B.calUR_submatrix_compressed hτm, hs2, hV_S]; exact submatrix_triple_equiv _ _ _ _ _
        have hb3 : B.calU τ * B.boxResFactorU ℓ τ *
            (C.levelRR ℓ).submatrix (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) *
            (B.calV σ * B.boxResFactorV ℓ σ)ᴴ = B.calUR τ * C.C_RR τ σ * (B.calVR σ)ᴴ := by
          rw [B.calUR_submatrix_compressed hτm, hs3, hV_R]; exact submatrix_triple_equiv _ _ _ _ _
        rw [hb1, hb2, hb3, B.upwardSurvVec_eq_calVS_mulVec, B.upwardResVec_eq_calVR_mulVec]
        simp only [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply]; abel
      · have hz1 : (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨τ, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) = 0 := by
          ext (⟨_, _⟩ | ⟨_, _⟩) ⟨_, _⟩ <;> simp [hnear]
        have hz2 : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) = 0 := by
          ext ⟨_, _⟩ (⟨_, _⟩ | ⟨_, _⟩) <;> simp [hnear]
        have hz3 : (C.levelRR ℓ).submatrix
            (fun r₁ ↦ ⟨⟨τ, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) = 0 := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp [hnear]
        rw [hz1, hz2, hz3]; simp
    · rw [B.mul_boxResFactorV_conjTranspose_eq_zero hσm,
        B.mul_boxResFactorV_conjTranspose_eq_zero hσm, zero_add, add_zero]
      by_cases hnear : σ ∈ N.near ℓ τ <;> simp only [hσp, hnear, and_self, ↓reduceDIte]
      · have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_sdiff.mpr ⟨hσp, hσm⟩)).1
        let eLeaf : BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k σ ≃ PhysIdx ⟨σ, hLeaf⟩ :=
          (BoxSurvIdx.uncompressedEquiv hσm).trans (inIdxLeafEquiv T PhysIdx k hLeaf)
        have hs : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) =
            (C.C_coarse τ ⟨σ, hLeaf⟩).submatrix (BoxResIdx.compressedEquiv hτm) eLeaf := by
          ext ⟨_, r⟩ (⟨hm, _⟩ | ⟨_, idx⟩) <;> first | exact (hσm hm).elim | simp [eLeaf, hnear]
        have hV_S : B.calV σ * B.boxSurvFactorV ℓ σ =
            (1 : Matrix (PhysIdx ⟨σ, hLeaf⟩) (PhysIdx ⟨σ, hLeaf⟩) 𝕜).submatrix
              (T.leafBoxPhysEquiv PhysIdx ⟨σ, hLeaf⟩) eLeaf :=
          calU_boxSurvFactorU_leaf B.swap hσm hLeaf
        rw [B.calUR_submatrix_compressed hτm, hs, hV_S, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one,
          Matrix.mul_one, Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply,
          Function.comp_apply]
        rw [← (T.leafBoxPhysEquiv PhysIdx ⟨σ, hLeaf⟩).symm.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hincl := T.boxPhysIncl_leafBoxPhysEquiv_symm PhysIdx ⟨σ, hLeaf⟩ j
        dsimp only at hincl; simp [hincl]
      · have hz : (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨τ, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) = 0 := by
          ext ⟨_, _⟩ (⟨_, _⟩ | ⟨_, _⟩) <;> simp [hnear]
        rw [hz]; simp
  simp_rw [fun σ : T.partitionBoxes ℓ ↦ hterm σ.1 σ.2]
  rw [Finset.sum_coe_sort (T.partitionBoxes ℓ) fTerm,
    ← Finset.sum_sdiff (T.levelBoxes_subset_partitionBoxes ℓ)]
  have hS1 : (∑ σ ∈ T.levelBoxes ℓ, fTerm σ) =
      ∑ σ ∈ N.near ℓ τ ∩ T.levelBoxes ℓ,
        ((B.calUS τ).mulVec ((C.C_SR τ σ).mulVec (B.upwardResVec q σ)) +
          ((B.calUR τ).mulVec ((C.C_RS τ σ).mulVec (B.upwardSurvVec q σ)) +
            (B.calUR τ).mulVec ((C.C_RR τ σ).mulVec (B.upwardResVec q σ))))
          ⟨⟨lf, hlfτ'⟩, ip⟩ := by
    rw [Finset.inter_comm, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_; simp only [fTerm, hσ, ↓reduceDIte]
  have hS2 : (∑ σ ∈ (T.partitionBoxes ℓ \ T.levelBoxes ℓ), fTerm σ) =
      ∑ lfb ∈ (N.near ℓ τ ∩ (T.partitionBoxes ℓ \ T.levelBoxes ℓ)).attach,
        let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
        ((B.calUR τ).mulVec ((C.C_coarse τ ⟨lfb.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨lfb.1, hLeaf⟩, j⟩)))
          ⟨⟨lf, hlfτ'⟩, ip⟩ := by
    rw [← Finset.sum_attach (T.partitionBoxes ℓ \ T.levelBoxes ℓ) fTerm]
    have hrew : (∑ σ ∈ (T.partitionBoxes ℓ \ T.levelBoxes ℓ).attach, fTerm σ.1) =
        ∑ σ ∈ (T.partitionBoxes ℓ \ T.levelBoxes ℓ).attach,
          if σ.1 ∈ N.near ℓ τ then
            let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp σ.2).1
            ((B.calUR τ).mulVec ((C.C_coarse τ ⟨σ.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨σ.1, hLeaf⟩, j⟩)))
              ⟨⟨lf, hlfτ'⟩, ip⟩
          else 0 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      obtain ⟨hσp, hσm⟩ := Finset.mem_sdiff.mp σ.2
      by_cases hnear : σ.1 ∈ N.near ℓ τ <;>
        simp only [fTerm, hσp, hσm, hnear, true_and, and_false, ↓reduceDIte, ↓reduceIte]
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun x hx ↦ ⟨x.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (by simpa only [Subtype.mk.injEq] using h))
      (fun b _ ↦ ⟨⟨b.1, (Finset.mem_inter.mp b.2).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_inter.mp b.2).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hS1, hS2, interactionColleagueSurvVec_def, interactionResVec_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_add_distrib]
  abel

private lemma levelZeroSSMatrix_mulVec_of_gt (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜)
    (lf : T.Leaf) (ip : PhysIdx lf) {ℓ : ℕ} (hlt : T.lev lf.1 < ℓ) :
    ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q) ⟨lf, ip⟩ =
      (∑ σ ∈ N.near ℓ lf.1 ∩ T.levelBoxes ℓ,
        (C.C_fine lf σ).mulVec (B.upwardResVec q σ)) ip := by
  have hτp : lf.1 ∈ T.partitionBoxes ℓ := T.mem_partitionBoxes_iff.mpr (Or.inr ⟨lf.2, hlt⟩)
  have hτnm : lf.1 ∉ T.levelBoxes ℓ := by rw [T.mem_levelBoxes_iff]; omega
  have hlfm : lf ∈ T.descLeaves lf.1 := by
    rw [T.descLeaves_of_isLeaf lf.2]; exact Finset.mem_singleton_self lf
  change ((B.levelZeroSSMatrix ℓ _ _ _).mulVec q) (T.boxPhysIncl lf.1 ⟨⟨lf, hlfm⟩, ip⟩) = _
  rw [mulVec_boxPhysIncl_eq ℓ]
  let gTerm : Box → 𝕜 := fun σ ↦
    if σ ∈ N.near ℓ lf.1 ∧ σ ∈ T.levelBoxes ℓ then
      ((C.C_fine lf σ).mulVec (B.upwardResVec q σ)) ip
    else 0
  have hterm (σ : Box) (hσp : σ ∈ T.partitionBoxes ℓ) :
      (boxSubblock (B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ))
          lf.1 σ).mulVec (q ∘ T.boxPhysIncl σ) ⟨⟨lf, hlfm⟩, ip⟩ = gTerm σ := by
    rw [B.boxSubblock_levelZeroSSMatrix hτp hσp]; dsimp only [gTerm]
    have h1 : B.calU lf.1 * B.boxResFactorU ℓ lf.1 *
        (C.levelRS ℓ).submatrix (fun r ↦ ⟨⟨lf.1, hτp⟩, r⟩) (fun s ↦ ⟨⟨σ, hσp⟩, s⟩) = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hτnm).elim r
    have h2 : B.calU lf.1 * B.boxResFactorU ℓ lf.1 *
        (C.levelRR ℓ).submatrix (fun r₁ ↦ ⟨⟨lf.1, hτp⟩, r₁⟩) (fun r₂ ↦ ⟨⟨σ, hσp⟩, r₂⟩) = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun r _ ↦ (BoxResIdx.isEmpty_of_not_mem hτnm).elim r
    rw [h1, h2, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
    by_cases hσm : σ ∈ T.levelBoxes ℓ
    · by_cases hnear : σ ∈ N.near ℓ lf.1
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hnear, hσm⟩).elim]
        let eLeaf : BoxSurvIdx (T.levelBoxes ℓ) (InIdx T PhysIdx k) k lf.1 ≃ PhysIdx lf :=
          (BoxSurvIdx.uncompressedEquiv hτnm).trans (inIdxLeafEquiv T PhysIdx k lf.2)
        have hs : (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨lf.1, hτp⟩, s⟩) (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) =
            (C.C_fine lf σ).submatrix eLeaf (BoxResIdx.compressedEquiv hσm) := by
          ext (⟨hm, _⟩ | ⟨_, idx⟩) ⟨_, r⟩ <;> first | exact (hτnm hm).elim | simp [eLeaf, hnear]
        have hV_R : B.calV σ * B.boxResFactorV ℓ σ =
            (B.calVR σ).submatrix (Equiv.refl _) (BoxResIdx.compressedEquiv hσm) :=
          B.swap.calUR_submatrix_compressed hσm
        rw [calU_boxSurvFactorU_leaf B hτnm lf.2, hs, hV_R, Matrix.conjTranspose_submatrix,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.one_mul,
          B.upwardResVec_eq_calVR_mulVec, Matrix.mulVec_mulVec]
        have heq : T.leafBoxPhysEquiv PhysIdx lf ⟨⟨lf, hlfm⟩, ip⟩ = ip := rfl
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply, heq]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hnear h.1).elim]
        have hz : (C.levelSR ℓ).submatrix (fun s ↦ ⟨⟨lf.1, hτp⟩, s⟩)
            (fun r ↦ ⟨⟨σ, hσp⟩, r⟩) = 0 := by
          ext (⟨_, _⟩ | ⟨_, _⟩) ⟨_, _⟩ <;> simp [hnear]
        rw [hz]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hσm h.2).elim,
        B.mul_boxResFactorV_conjTranspose_eq_zero hσm]; simp
  simp_rw [fun σ : T.partitionBoxes ℓ ↦ hterm σ.1 σ.2]
  rw [Finset.sum_coe_sort (T.partitionBoxes ℓ) gTerm, ← Finset.sum_filter, Finset.sum_apply]
  congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨T.levelBoxes_subset_partitionBoxes ℓ h2, h1, h2⟩⟩

/-- Exact equality between the absorbed transformed-only matvec and `(B.assembledH2 N C).mulVec q`
when `U_loc, V_loc` are unitary and `ℬ_{ℓ₀} = 𝒯_{ℓ₀}`. -/
theorem adaptiveTreeMatvecAbsorbed_eq_assembledH2 (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (hUnit : B.IsUnitaryComplete N.ℓ₀)
    (hCoarsest : T.partitionBoxes N.ℓ₀ = T.levelBoxes N.ℓ₀)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    B.adaptiveTreeMatvecAbsorbed N (B.absorbStoredH2Coeffs N C) q =
      (B.assembledH2 N C).mulVec q := by
  set CA := B.absorbStoredH2Coeffs N C
  have hCoarseEq (ρ : Box) :
      (∑ lfb ∈ (N.near (T.lev ρ) ρ ∩
          (T.partitionBoxes (T.lev ρ) \ T.levelBoxes (T.lev ρ))).attach,
        let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
        (CA.C_coarse_abs ρ ⟨lfb.1, hLeaf⟩).mulVec
          (Sum.elim (B.upwardSurvVec q lfb.1) (B.upwardResVec q lfb.1))) =
      ∑ lfb ∈ (N.near (T.lev ρ) ρ ∩
          (T.partitionBoxes (T.lev ρ) \ T.levelBoxes (T.lev ρ))).attach,
        let hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
        (C.C_coarse ρ ⟨lfb.1, hLeaf⟩).mulVec (fun j ↦ q ⟨⟨lfb.1, hLeaf⟩, j⟩) :=
    Finset.sum_congr rfl fun lfb _ ↦ by
      dsimp only
      have hLeaf := (T.mem_sdiff_levelBoxes_iff.mp (Finset.mem_inter.mp lfb.2).2).1
      rw [absorbStoredH2Coeffs_C_coarse_abs, ← Matrix.mulVec_mulVec,
        B.leafInBasis_mulVec_survRes (hUnit lfb.1 (lev_ge_of_isLeaf hCoarsest ⟨lfb.1, hLeaf⟩)).2 q]
  have hFineEq (lf : T.Leaf) : B.interactionFineLeafAbsVec N CA q lf =
      (B.leafOutBasis lf)ᴴ.mulVec (B.interactionFineLeafVec N C q lf) := by
    rw [interactionFineLeafAbsVec, interactionFineLeafVec_def, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with h
    · rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [absorbStoredH2Coeffs_C_fine_abs, ← Matrix.mulVec_mulVec]
    · simp
  have hS_eq : B.interactionSurvVecAbs N CA q = fun ρ ↦ B.interactionSurvVec N C q ρ +
      if hL : T.IsLeaf ρ then
        fun i ↦ ((B.leafOutBasis ⟨ρ, hL⟩)ᴴ.mulVec (B.interactionFineLeafVec N C q ⟨ρ, hL⟩)) (.inl i)
      else 0 := funext fun ρ ↦ by
    rw [interactionSurvVecAbs, interactionSurvVec_def, interactionColleagueSurvVec_def,
      interactionTermSurvVec_def]
    by_cases hL : T.IsLeaf ρ <;> simp only [CA, absorbStoredH2Coeffs_C_SR,
      absorbStoredH2Coeffs_C_term, hL, ↓reduceDIte, hFineEq]
  have hR_eq : B.interactionResVecAbs N CA q = fun ρ ↦ B.interactionResVec N C q ρ +
      if hL : T.IsLeaf ρ then
        fun r ↦ ((B.leafOutBasis ⟨ρ, hL⟩)ᴴ.mulVec (B.interactionFineLeafVec N C q ⟨ρ, hL⟩)) (.inr r)
      else 0 := funext fun ρ ↦ by
    rw [interactionResVecAbs, interactionResVec_def, hCoarseEq ρ]
    by_cases hL : T.IsLeaf ρ <;>
      simp only [CA, absorbStoredH2Coeffs_C_RS, absorbStoredH2Coeffs_C_RR, hL, ↓reduceDIte, hFineEq]
  ext ⟨lf, ip⟩
  have hℓ₀ := lev_ge_of_isLeaf hCoarsest lf
  have hlev_le := T.lev_le lf.1
  have hdp := congrFun (B.downwardPassAbsVec_eq_add
    (B.interactionSurvVec N C q) (B.interactionResVec N C q) hUnit
    (B.interactionFineLeafVec N C q) lf.1) (.leaf lf.2 ip)
  have hterm : (if hL : T.IsLeaf lf.1 ∧ N.ℓ₀ ≤ T.lev lf.1 then
        fun idx ↦ B.interactionFineLeafVec N C q ⟨lf.1, hL.1⟩ (inIdxLeafEquiv T PhysIdx k hL.1 idx)
      else 0) (.leaf lf.2 ip) = B.interactionFineLeafVec N C q lf ip := by
    simp only [lf.2, hℓ₀, and_self, ↓reduceDIte, inIdxLeafEquiv_apply]
  rw [adaptiveTreeMatvecAbsorbed_apply, hS_eq, hR_eq, hdp, Pi.add_apply, hterm,
    B.downwardPassAbsVec_leaf_eq_sum _ _ lf ip hℓ₀, B.assembledH2_def, Matrix.add_mulVec,
    Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply,
    ← Finset.sum_Ico_consecutive _ (by omega : N.ℓ₀ ≤ T.lev lf.1 + 1)
      (by omega : T.lev lf.1 + 1 ≤ T.L + 1),
    B.assembledH2_term_mulVec_apply N hCoarsest C q lf ip hℓ₀]
  have hCoarseCombine :
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec (B.interactionSurvVec N C q (T.ancestorAt ℓ lf.1)) +
          (B.calUR (T.ancestorAt ℓ lf.1)).mulVec (B.interactionResVec N C q (T.ancestorAt ℓ lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩, ip⟩ =
      (∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        ((B.calUS (T.ancestorAt ℓ lf.1)).mulVec
          (B.interactionTermSurvVec N C q (T.ancestorAt ℓ lf.1)))
          ⟨⟨lf, T.mem_descLeaves_ancestorAt_leaf ℓ lf⟩, ip⟩) +
      ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q) ⟨lf, ip⟩ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ico] at hℓ
    rw [B.levelZeroSSMatrix_mulVec_of_le N C q lf ip (by omega)]
    simp only [interactionSurvVec_def, Matrix.mulVec_add, Pi.add_apply]; abel
  have hFineCombine : B.interactionFineLeafVec N C q lf ip =
      ∑ ℓ ∈ Finset.Ico (T.lev lf.1 + 1) (T.L + 1),
        ((B.levelZeroSSMatrix ℓ (C.levelSR ℓ) (C.levelRS ℓ) (C.levelRR ℓ)).mulVec q) ⟨lf, ip⟩ := by
    rw [interactionFineLeafVec_def, Finset.sum_apply,
      ← Finset.sum_Ico_consecutive _ (by omega : N.ℓ₀ ≤ T.lev lf.1 + 1)
        (by omega : T.lev lf.1 + 1 ≤ T.L + 1)]
    have hz : ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.lev lf.1 + 1),
        (if lf.1 ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ then
          ∑ σ ∈ N.near ℓ lf.1 ∩ T.levelBoxes ℓ, (C.C_fine lf σ).mulVec (B.upwardResVec q σ)
        else 0) ip = 0 := Finset.sum_eq_zero fun ℓ hℓ ↦ by
      rw [Finset.mem_Ico] at hℓ
      have hnm : lf.1 ∉ T.partitionBoxes ℓ \ T.levelBoxes ℓ := by
        rw [T.mem_sdiff_levelBoxes_iff]; omega
      simp [hnm]
    rw [hz, zero_add]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ico] at hℓ
    have hm : lf.1 ∈ T.partitionBoxes ℓ \ T.levelBoxes ℓ :=
      T.mem_sdiff_levelBoxes_iff.mpr ⟨lf.2, by omega⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hm).elim,
      B.levelZeroSSMatrix_mulVec_of_gt N C q lf ip (by omega)]
  rw [hCoarseCombine, hFineCombine, add_assoc]

/-- Exact equality between `adaptiveTreeMatvecAbsorbed` (transformed-only storage) and the standard
three-pass matvec `adaptiveTreeMatvec` under unitary bases and `ℬ_{ℓ₀} = 𝒯_{ℓ₀}`. -/
theorem adaptiveTreeMatvecAbsorbed_eq_adaptiveTreeMatvec (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (N : LevelNear T) (hUnit : B.IsUnitaryComplete N.ℓ₀)
    (hCoarsest : T.partitionBoxes N.ℓ₀ = T.levelBoxes N.ℓ₀)
    (C : StoredH2Coeffs T N PhysIdx k ResIdx 𝕜) (q : T.TotalPhysIdx PhysIdx → 𝕜) :
    B.adaptiveTreeMatvecAbsorbed N (B.absorbStoredH2Coeffs N C) q =
      B.adaptiveTreeMatvec N C q := by
  rw [B.adaptiveTreeMatvecAbsorbed_eq_assembledH2 N hUnit hCoarsest C q,
    B.adaptiveTreeMatvec_eq_assembledH2_mulVec N hCoarsest C q]

/-- Joint concrete instantiation of absorbed matvec on `adaptiveDemoTree` over `ℂ`. -/
theorem adaptiveDemo_absorbed_matvec_eq
    (A : Matrix (adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2))
      (adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2)) ℂ)
    (q : adaptiveDemoTree.TotalPhysIdx (fun _ ↦ Fin 2) → ℂ) :
    let B := adaptiveDemoBases ℂ
    let C := B.exactStoredH2Coeffs adaptiveDemoNear A
    B.adaptiveTreeMatvecAbsorbed adaptiveDemoNear (B.absorbStoredH2Coeffs adaptiveDemoNear C) q =
      B.adaptiveTreeMatvec adaptiveDemoNear C q :=
  (adaptiveDemoBases ℂ).adaptiveTreeMatvecAbsorbed_eq_adaptiveTreeMatvec adaptiveDemoNear
    (adaptiveDemoBases_isUnitaryComplete ℂ) adaptiveDemoTree_coarsest_eq _ q

end NestedBases
end AbsorbedMatvec
end Papers.arxiv_2610_04574
