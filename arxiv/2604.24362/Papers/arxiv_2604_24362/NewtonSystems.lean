module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, "Practical lower bounds
   for hybrid quantum interior point methods in linear programming", arXiv:2604.24362,
   https://arxiv.org/abs/2604.24362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24362.LinearProgramming

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modified Normal Equation System (MNES), Orthogonal Subspace System (OSS), and Sparsity

This module formalizes the MNES and OSS Newton-system reformulations in Section 3.1 and their
canonical-iterate structure and sparsity analysis in Section 4.3 of `arXiv:2604.24362`:

## Main results

- `mnesMatrix_eq_reduced`, `mnesRhs_eq_expanded`, `mnesMatrix_isHermitian`, `mnesMatrix_posDef`,
  `mnesMatrix_isUnit`: algebraic identities and positive definiteness of the MNES matrix `M̂`
  (`equation:ModifiedNormalEquationSystem`, `main.tex:224-232`).
- `mnes_inexact_residual_transfer`: exact transfer of inexact MNES residuals exclusively into the
  complementarity equation (`main.tex:234`, proving Mohammadisiahroudi et al. Lemma 4.1).
- `mnesMatrix_canonicalInit_eq_one_add_mul_transpose`: at the canonical strictly positive
  initial iterate `(1_n, 0_m, 1_n)`, `M̂ = I + F̄ F̄ᵀ` with `F̄ = A_B⁻¹ A_N` (`main.tex:467`,
  `main.tex:524`).
- `mul_nullSpaceMatrix_eq_zero`, `nullSpaceMatrix_mulVec_injective`,
  `mem_ker_iff_exists_nullSpaceMatrix_mulVec`: the columns of `V` form a basis of `ker(A)`
  (`equation:NullSpaceMatrix`, `main.tex:240-249`, proving Mohammadisiahroudi et al. Lemma 2.1).
- `ossSquareMatrix_isUnit`, `oss_inexact_feasibility_preservation`, `oss_exact_iff_newtonSystem`:
  invertibility and exact/inexact primal-dual feasibility preservation of the OSS
  (`equation:OrthogonalSubspaceSystem`, `main.tex:251-262`).
- `mnesMatrix_sparsity_le`, `ossMatrix_left_colSparsity_eq`, `ossMatrix_right_colSparsity_eq`,
  `ossMatrix_right_colSparsity_le`, `ossMatrix_basic_rowSparsity_eq`,
  `ossMatrix_nonbasic_rowSparsity_eq`, `ossMatrix_nonbasic_rowSparsity_le`,
  `ossSquareMatrix_sparsity_eq_ossMatrix`, `matrixSparsity_pos_of_isUnit`: exact row/column
  sparsity characterization for MNES and OSS (Section 4.3, `main.tex:492-502`).
-/

public section

namespace Papers.arxiv_2604_24362

open Matrix

section Helpers

/-- Having an invertible basic column block `basicBlock A e` implies `A` has full row rank. -/
theorem surjective_mulVec_of_isUnit_basicBlock {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) :
    Function.Surjective A.mulVec := by
  have : Finite ν := by
    have := Finite.of_equiv κ e.symm
    exact Finite.of_injective (Sum.inr : ν → ι ⊕ ν) Sum.inr_injective
  have : Fintype ν := Fintype.ofFinite ν
  intro v
  let w : ι → ℝ := (basicBlock A e)⁻¹ *ᵥ v
  let u : κ → ℝ := fun k ↦ match e.symm k with
    | .inl i => w i
    | .inr _ => 0
  refine ⟨u, ?_⟩
  ext r
  calc (A *ᵥ u) r
      = ∑ k : κ, A r k * u k := rfl
    _ = ∑ c : ι ⊕ ν, A r (e c) * u (e c) := Fintype.sum_equiv e.symm _ _ (fun k ↦ by simp)
    _ = ∑ i : ι, A r (e (.inl i)) * w i + ∑ j : ν, A r (e (.inr j)) * 0 := by
          simp [Fintype.sum_sum_type, u]
    _ = (basicBlock A e *ᵥ w) r := by
          simp [basicBlock_apply, mulVec, dotProduct]
    _ = v r := by
          have hmul : basicBlock A e * (basicBlock A e)⁻¹ = 1 := Matrix.mul_nonsing_inv _
            (Matrix.isUnit_iff_isUnit_det _ |>.mp hAB)
          have hvec : basicBlock A e *ᵥ w = v := by
            simp [w, mulVec_mulVec, hmul]
          exact congr_fun hvec r

/-- Product of `basicScaling` and `basicScalingInv` equals the identity when `(x, s) > 0`. -/
theorem basicScaling_mul_inv {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hx : ∀ k : κ, 0 < x k) (hs : ∀ k : κ, 0 < s k) :
    basicScaling e x s * basicScalingInv e x s = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hpos : 0 < Real.sqrt (x (e (.inl i)) / s (e (.inl i))) :=
      Real.sqrt_pos.mpr (div_pos (hx _) (hs _))
    simp [basicScaling_eq_diagonal, basicScalingInv_eq_diagonal, mul_inv_cancel₀ hpos.ne']
  · simp [basicScaling_eq_diagonal, basicScalingInv_eq_diagonal, hij]

/-- Product of `basicScalingInv` and `basicScaling` equals the identity when `(x, s) > 0`. -/
theorem basicScalingInv_mul {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hx : ∀ k : κ, 0 < x k) (hs : ∀ k : κ, 0 < s k) :
    basicScalingInv e x s * basicScaling e x s = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hpos : 0 < Real.sqrt (x (e (.inl i)) / s (e (.inl i))) :=
      Real.sqrt_pos.mpr (div_pos (hx _) (hs _))
    simp [basicScaling_eq_diagonal, basicScalingInv_eq_diagonal, inv_mul_cancel₀ hpos.ne']
  · simp [basicScaling_eq_diagonal, basicScalingInv_eq_diagonal, hij]

/-- `basicScalingInv` is invertible when `(x, s) > 0`. -/
theorem basicScalingInv_isUnit {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hx : ∀ k : κ, 0 < x k) (hs : ∀ k : κ, 0 < s k) :
    IsUnit (basicScalingInv e x s) :=
  ⟨⟨basicScalingInv e x s, basicScaling e x s,
    basicScalingInv_mul hx hs, basicScaling_mul_inv hx hs⟩, rfl⟩

/-- `reducedMatrix A e` equals the identity on basic columns. -/
theorem reducedMatrix_apply_inl {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} (hAB : IsUnit (basicBlock A e)) (r i : ι) :
    reducedMatrix A e r (e (.inl i)) = (1 : Matrix ι ι ℝ) r i := by
  have hinv : (basicBlock A e)⁻¹ * basicBlock A e = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB)
  have hsub : (reducedMatrix A e).submatrix id (e ∘ Sum.inl) = 1 := by
    ext r' i'
    simpa [reducedMatrix_eq_mul, basicBlock_apply, Matrix.mul_apply] using
      congr_fun (congr_fun hinv r') i'
  simpa using congr_fun (congr_fun hsub r) i

/-- `reducedMatrix A e` restricted to non-basic columns equals `reducedNonbasic A e`. -/
theorem reducedMatrix_apply_inr {ι ν κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (r : ι) (j : ν) :
    reducedMatrix A e r (e (.inr j)) = reducedNonbasic A e r j := by
  simp [reducedMatrix_eq_mul, reducedNonbasic_eq_mul, nonbasicBlock_apply, Matrix.mul_apply]

end Helpers

section MNESTheorems

/-- Factored form `M̂ = (D_B⁻¹ Â) D² (D_B⁻¹ Â)ᵀ` of the MNES matrix (`main.tex:230`). -/
theorem mnesMatrix_eq_reduced {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) :
    mnesMatrix A e x s =
      (basicScalingInv e x s * reducedMatrix A e) * nesScalingSq x s *
        (basicScalingInv e x s * reducedMatrix A e)ᵀ := by
  simp only [mnesMatrix_eq_mul, nesMatrix_eq_mul, reducedMatrix_eq_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Expanded identity for the MNES right-hand side `σ̂` (`main.tex:231`):
`D_B⁻¹ A_B⁻¹ σ = D_B⁻¹ b̂ - β μ D_B⁻¹ Â S⁻¹ 1 + D_B⁻¹ Â D² (c - Aᵀ y - s)`. -/
theorem mnesRhs_eq_expanded {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ)
    (b : ι → ℝ) (c : κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (s : κ → ℝ) (β μ : ℝ)
    (hs : ∀ k : κ, s k ≠ 0) :
    mnesRhs A e b c x y s β μ =
      basicScalingInv e x s *ᵥ ((basicBlock A e)⁻¹ *ᵥ b) -
        (β * μ) • (basicScalingInv e x s *ᵥ (reducedMatrix A e *ᵥ (fun k ↦ (s k)⁻¹))) +
        basicScalingInv e x s *ᵥ
          (reducedMatrix A e *ᵥ (nesScalingSq x s *ᵥ (c - Aᵀ *ᵥ y - s))) := by
  have hD2s : nesScalingSq x s *ᵥ s = x := by
    ext k
    simp only [nesScalingSq_eq_diagonal, mulVec_diagonal]
    exact div_mul_cancel₀ (x k) (hs k)
  have hsigma : nesRhs A b c x y s β μ =
      b - (β * μ) • (A *ᵥ (fun k ↦ (s k)⁻¹)) +
        A *ᵥ (nesScalingSq x s *ᵥ (c - Aᵀ *ᵥ y - s)) := by
    simp only [nesRhs_eq, nesMatrix_eq_mul, mulVec_sub, hD2s, Matrix.mul_assoc, ← mulVec_mulVec]
    abel
  simp only [mnesRhs_eq_mulVec, hsigma, reducedMatrix_eq_mul, mulVec_add, mulVec_sub, mulVec_smul,
    ← mulVec_mulVec]

/-- The MNES matrix `M̂` is symmetric (`IsHermitian`). -/
theorem mnesMatrix_isHermitian {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) :
    (mnesMatrix A e x s).IsHermitian := by
  rw [mnesMatrix_eq_reduced]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [nesScalingSq_eq_diagonal, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The MNES matrix `M̂` is positive definite whenever `A_B` is invertible and `(x, s) > 0`. -/
theorem mnesMatrix_posDef {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hAB : IsUnit (basicBlock A e)) (hx : ∀ k : κ, 0 < x k) (hs : ∀ k : κ, 0 < s k) :
    (mnesMatrix A e x s).PosDef := by
  have hsurj := surjective_mulVec_of_isUnit_basicBlock hAB
  have hM := nesMatrix_posDef hsurj hx hs
  have hAB_inv : IsUnit (basicBlock A e)⁻¹ := by
    have hdet : IsUnit (basicBlock A e).det := (Matrix.isUnit_iff_isUnit_det _).mp hAB
    exact ⟨⟨(basicBlock A e)⁻¹, basicBlock A e,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩, rfl⟩
  have hP : IsUnit (basicScalingInv e x s * (basicBlock A e)⁻¹) :=
    (basicScalingInv_isUnit hx hs).mul hAB_inv
  have hstar : star (basicScalingInv e x s * (basicBlock A e)⁻¹) =
      (basicScalingInv e x s * (basicBlock A e)⁻¹)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [mnesMatrix_eq_mul, ← hstar]
  exact (hP.posDef_star_right_conjugate_iff).mpr hM

/-- The MNES matrix `M̂` is invertible whenever `A_B` is invertible and `(x, s) > 0`. -/
theorem mnesMatrix_isUnit {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hAB : IsUnit (basicBlock A e)) (hx : ∀ k : κ, 0 < x k) (hs : ∀ k : κ, 0 < s k) :
    IsUnit (mnesMatrix A e x s) :=
  (mnesMatrix_posDef hAB hx hs).isUnit

/-- Inexact MNES residual transfer (`main.tex:234`, proving Mohammadisiahroudi et al. Lemma 4.1):
given any inexact solution `z` to `M̂ z = σ̂` with residual `r̂ = M̂ z - σ̂`, the reconstructed step
`(Δ̃x, Δ̃y, Δ̃s)` with correction `v = (D_B r̂, 0)` satisfies both primal feasibility
(`equation:NewtonSystem1`) and dual feasibility (`equation:NewtonSystem2`) identically, while the
residual appears exclusively in the complementarity equation (`equation:NewtonSystem3`) on the
basic coordinates. -/
theorem mnes_inexact_residual_transfer {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (b : ι → ℝ) (c : κ → ℝ) {x : κ → ℝ} (y : ι → ℝ) {s : κ → ℝ} (β μ : ℝ)
    (hAB : IsUnit (basicBlock A e)) (hx : ∀ k : κ, 0 < x k) (hs : ∀ k : κ, 0 < s k)
    (z : ι → ℝ) :
    let rHat := mnesMatrix A e x s *ᵥ z - mnesRhs A e b c x y s β μ
    let v := mnesResidualCorrection e x s rHat
    let dy := mnesDualYUpdate A e x s z
    let ds := nesDualUpdate A c y s dy
    let dx := mnesPrimalXUpdate e x s β μ ds rHat
    A *ᵥ dx = b - A *ᵥ x ∧
      Aᵀ *ᵥ dy + ds = c - Aᵀ *ᵥ y - s ∧
      (∀ k : κ, x k * ds k + s k * dx k = β * μ - x k * s k - s k * v k) ∧
      (∀ j : ν, v (e (.inr j)) = 0) := by
  have : Finite ν := by
    have := Finite.of_equiv κ e.symm
    exact Finite.of_injective (Sum.inr : ν → ι ⊕ ν) Sum.inr_injective
  have : Fintype ν := Fintype.ofFinite ν
  dsimp only
  set rHat := mnesMatrix A e x s *ᵥ z - mnesRhs A e b c x y s β μ
  set v := mnesResidualCorrection e x s rHat
  set dy := mnesDualYUpdate A e x s z
  set ds := nesDualUpdate A c y s dy
  set dx := mnesPrimalXUpdate e x s β μ ds rHat
  have hsne : ∀ k : κ, s k ≠ 0 := fun k ↦ (hs k).ne'
  have hnes := nes_inexact_residual_propagation A b c x y s β μ hsne dy
  have hAv : A *ᵥ v = basicBlock A e *ᵥ (basicScaling e x s *ᵥ rHat) := by
    ext r
    calc (A *ᵥ v) r
        = ∑ k : κ, A r k * v k := rfl
      _ = ∑ u : ι ⊕ ν, A r (e u) * v (e u) := Fintype.sum_equiv e.symm _ _ (fun k ↦ by simp)
      _ = ∑ i : ι, A r (e (.inl i)) * (basicScaling e x s *ᵥ rHat) i +
            ∑ j : ν, A r (e (.inr j)) * 0 := by
            simp [Fintype.sum_sum_type, v, mnesResidualCorrection_apply_inl,
              mnesResidualCorrection_apply_inr]
      _ = (basicBlock A e *ᵥ (basicScaling e x s *ᵥ rHat)) r := by
            simp [basicBlock_apply, mulVec, dotProduct]
  have hAB_mul_inv : basicBlock A e * (basicBlock A e)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB)
  have hP_cancel :
      basicBlock A e * basicScaling e x s *
        (basicScalingInv e x s * (basicBlock A e)⁻¹) = 1 := by
    calc basicBlock A e * basicScaling e x s * (basicScalingInv e x s * (basicBlock A e)⁻¹)
        = basicBlock A e * (basicScaling e x s * basicScalingInv e x s) * (basicBlock A e)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = basicBlock A e * 1 * (basicBlock A e)⁻¹ := by rw [basicScaling_mul_inv hx hs]
      _ = 1 := by rw [Matrix.mul_one, hAB_mul_inv]
  have hAv_eq : A *ᵥ v = nesMatrix A x s *ᵥ dy - nesRhs A b c x y s β μ := by
    rw [hAv, mulVec_mulVec]
    have hr : rHat = (basicScalingInv e x s * (basicBlock A e)⁻¹) *ᵥ
        (nesMatrix A x s *ᵥ dy - nesRhs A b c x y s β μ) := by
      simp only [rHat, mnesMatrix_eq_mul, mnesRhs_eq_mulVec, dy, mnesDualYUpdate_eq_mulVec,
        mulVec_sub, Matrix.mul_assoc, ← mulVec_mulVec]
    rw [hr, mulVec_mulVec, hP_cancel, one_mulVec]
  have h1 : A *ᵥ dx = b - A *ᵥ x := by
    have hdx_sub : dx = nesPrimalUpdate x s β μ ds - v :=
      mnesPrimalXUpdate_eq_sub e x s β μ ds rHat
    have hsub : A *ᵥ dx = A *ᵥ nesPrimalUpdate x s β μ ds - A *ᵥ v := by
      rw [hdx_sub, mulVec_sub]
    have hnes1 : A *ᵥ nesPrimalUpdate x s β μ ds =
        (b - A *ᵥ x) + (nesMatrix A x s *ᵥ dy - nesRhs A b c x y s β μ) := by
      exact eq_add_of_sub_eq' hnes.2.2
    rw [hsub, hnes1, hAv_eq]
    abel
  have h3 : ∀ k : κ, x k * ds k + s k * dx k = β * μ - x k * s k - s k * v k := by
    intro k
    have hk := hnes.2.1 k
    have hdxk : dx k = nesPrimalUpdate x s β μ ds k - v k :=
      congr_fun (mnesPrimalXUpdate_eq_sub e x s β μ ds rHat) k
    rw [hdxk]
    linarith
  have h4 : ∀ j : ν, v (e (.inr j)) = 0 := fun j ↦ mnesResidualCorrection_apply_inr e x s rHat j
  exact ⟨h1, hnes.1, h3, h4⟩

/-- At the canonical strictly positive initial iterate `(x₀, y₀, s₀) = (1_n, 0_m, 1_n)`, the MNES
matrix simplifies to `M̂ = I + F̄ F̄ᵀ` where `F̄ = A_B⁻¹ A_N` (`main.tex:467`, `main.tex:524`). -/
theorem mnesMatrix_canonicalInit_eq_one_add_mul_transpose {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) :
    mnesMatrix A e (canonicalInitX κ) (canonicalInitS κ) =
      1 + reducedNonbasic A e * (reducedNonbasic A e)ᵀ := by
  have hDB : basicScalingInv e (canonicalInitX κ) (canonicalInitS κ) = 1 := by
    ext i j
    by_cases hij : i = j <;>
      simp [basicScalingInv_eq_diagonal, canonicalInitX_apply, canonicalInitS_apply,
        Matrix.one_apply, hij]
  have hD2 : nesScalingSq (canonicalInitX κ) (canonicalInitS κ) = 1 := by
    ext i j
    by_cases hij : i = j <;>
      simp [nesScalingSq_eq_diagonal, canonicalInitX_apply, canonicalInitS_apply,
        Matrix.one_apply, hij]
  rw [mnesMatrix_eq_reduced, hDB, hD2, Matrix.one_mul, Matrix.mul_one]
  ext r₁ r₂
  calc (reducedMatrix A e * (reducedMatrix A e)ᵀ) r₁ r₂
      = ∑ k : κ, reducedMatrix A e r₁ k * reducedMatrix A e r₂ k := by
          simp [Matrix.mul_apply]
    _ = ∑ u : ι ⊕ ν, reducedMatrix A e r₁ (e u) * reducedMatrix A e r₂ (e u) :=
          Fintype.sum_equiv e.symm _ _ (fun k ↦ by simp)
    _ = ∑ i : ι, (1 : Matrix ι ι ℝ) r₁ i * (1 : Matrix ι ι ℝ) r₂ i +
          ∑ j : ν, reducedNonbasic A e r₁ j * reducedNonbasic A e r₂ j := by
          simp only [Fintype.sum_sum_type, reducedMatrix_apply_inl hAB, reducedMatrix_apply_inr]
    _ = (1 : Matrix ι ι ℝ) r₁ r₂ + (reducedNonbasic A e * (reducedNonbasic A e)ᵀ) r₁ r₂ := by
          congr 1
          simp [Matrix.one_apply]

end MNESTheorems

section OSSTheorems

/-- The null-space basis matrix `V` satisfies `A V = 0` (`equation:NullSpaceMatrix`,
`main.tex:248`). -/
theorem mul_nullSpaceMatrix_eq_zero {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) :
    A * nullSpaceMatrix A e = 0 := by
  have : Finite ν := by
    have := Finite.of_equiv κ e.symm
    exact Finite.of_injective (Sum.inr : ν → ι ⊕ ν) Sum.inr_injective
  have : Fintype ν := Fintype.ofFinite ν
  have hAB_mul_inv : basicBlock A e * (basicBlock A e)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB)
  ext r j
  calc (A * nullSpaceMatrix A e) r j
      = ∑ k : κ, A r k * nullSpaceMatrix A e k j := rfl
    _ = ∑ u : ι ⊕ ν, A r (e u) * nullSpaceMatrix A e (e u) j :=
          Fintype.sum_equiv e.symm _ _ (fun k ↦ by simp)
    _ = ∑ i : ι, basicBlock A e r i * reducedNonbasic A e i j +
          ∑ j' : ν, nonbasicBlock A e r j' * (-(1 : Matrix ν ν ℝ) j' j) := by
          simp [Fintype.sum_sum_type, basicBlock_apply, nonbasicBlock_apply,
            nullSpaceMatrix_apply_inl, nullSpaceMatrix_apply_inr]
    _ = (basicBlock A e * reducedNonbasic A e) r j - nonbasicBlock A e r j := by
          have h2 : ∑ j' : ν, nonbasicBlock A e r j' * (-(1 : Matrix ν ν ℝ) j' j) =
              -nonbasicBlock A e r j := by
            simp [Matrix.one_apply, mul_neg]
          rw [h2, sub_eq_add_neg]
          rfl
    _ = 0 := by
          have hmul : basicBlock A e * reducedNonbasic A e = nonbasicBlock A e := by
            rw [reducedNonbasic_eq_mul, ← Matrix.mul_assoc, hAB_mul_inv, Matrix.one_mul]
          rw [hmul, sub_self]

/-- The columns of `V` uniquely recover `-lam` on the non-basic coordinates (`main.tex:248`). -/
theorem nullSpaceMatrix_mulVec_apply_inr {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ)
    (lam : ν → ℝ) (j : ν) :
    (nullSpaceMatrix A e *ᵥ lam) (e (.inr j)) = -lam j := by
  simp [mulVec, dotProduct, nullSpaceMatrix_apply_inr, Matrix.one_apply]

/-- `nullSpaceMatrix A e *ᵥ ·` is injective (`main.tex:248`). -/
theorem nullSpaceMatrix_mulVec_injective {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) :
    Function.Injective (nullSpaceMatrix A e).mulVec := by
  intro lam₁ lam₂ h
  ext j
  have h1 := congr_fun h (e (.inr j))
  rw [nullSpaceMatrix_mulVec_apply_inr, nullSpaceMatrix_mulVec_apply_inr] at h1
  linarith

/-- The columns of `V` are linearly independent (`main.tex:248`). -/
theorem nullSpaceMatrix_col_linearIndependent {ι ν κ : Type*} [Fintype ι] [Finite ν]
    [DecidableEq ι] [DecidableEq ν] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) :
    LinearIndependent ℝ (nullSpaceMatrix A e).col := by
  have := Fintype.ofFinite ν
  rw [Fintype.linearIndependent_iff]
  intro lam hsum j
  have hmul : nullSpaceMatrix A e *ᵥ lam = 0 := by
    ext k
    have hk := congr_fun hsum k
    simpa [mulVec, dotProduct, mul_comm] using hk
  have hinj := nullSpaceMatrix_mulVec_injective A e
  have h0 : lam = 0 := hinj (by simpa using hmul)
  exact congr_fun h0 j

/-- Null-space parameterization (`main.tex:248-249`, proving Mohammadisiahroudi et al. Lemma 2.1):
`A *ᵥ dx = 0` if and only if there exists a (unique) `lam : ν → ℝ` such that `dx = V *ᵥ lam`. -/
theorem mem_ker_iff_exists_nullSpaceMatrix_mulVec {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [Fintype κ] [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (hAB : IsUnit (basicBlock A e)) (dx : κ → ℝ) :
    A *ᵥ dx = 0 ↔ ∃ lam : ν → ℝ, dx = nullSpaceMatrix A e *ᵥ lam := by
  constructor
  · intro hAx
    let lam : ν → ℝ := fun j ↦ -dx (e (.inr j))
    refine ⟨lam, ?_⟩
    have hdiff_ker : A *ᵥ (dx - nullSpaceMatrix A e *ᵥ lam) = 0 := by
      rw [mulVec_sub, hAx, mulVec_mulVec, mul_nullSpaceMatrix_eq_zero hAB, zero_mulVec, sub_zero]
    have hdiff_inr : ∀ j : ν, (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inr j)) = 0 := by
      intro j
      simp [lam, nullSpaceMatrix_mulVec_apply_inr]
    have hdiff_inl : basicBlock A e *ᵥ (fun i ↦ (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inl i))) =
        0 := by
      ext r
      have hr := congr_fun hdiff_ker r
      have hsum : (A *ᵥ (dx - nullSpaceMatrix A e *ᵥ lam)) r =
          (basicBlock A e *ᵥ (fun i ↦ (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inl i)))) r := by
        calc (A *ᵥ (dx - nullSpaceMatrix A e *ᵥ lam)) r
            = ∑ k : κ, A r k * (dx - nullSpaceMatrix A e *ᵥ lam) k := rfl
          _ = ∑ u : ι ⊕ ν, A r (e u) * (dx - nullSpaceMatrix A e *ᵥ lam) (e u) :=
                Fintype.sum_equiv e.symm _ _ (fun k ↦ by simp)
          _ = ∑ i : ι, basicBlock A e r i * (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inl i)) +
                ∑ j : ν, A r (e (.inr j)) * 0 := by
                simp only [Fintype.sum_sum_type, basicBlock_apply, hdiff_inr]
          _ = (basicBlock A e *ᵥ (fun i ↦ (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inl i)))) r := by
                simp [mulVec, dotProduct]
      rw [← hsum, hr]
    have hAB_inv : (basicBlock A e)⁻¹ * basicBlock A e = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB)
    have hzero_inl : (fun i ↦ (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inl i))) = 0 := by
      calc (fun i ↦ (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inl i)))
          = ((basicBlock A e)⁻¹ * basicBlock A e) *ᵥ
              (fun i ↦ (dx - nullSpaceMatrix A e *ᵥ lam) (e (.inl i))) := by
                rw [hAB_inv, one_mulVec]
        _ = (basicBlock A e)⁻¹ *ᵥ 0 := by rw [← mulVec_mulVec, hdiff_inl]
        _ = 0 := mulVec_zero _
    have hdiff_zero : dx - nullSpaceMatrix A e *ᵥ lam = 0 := by
      ext k
      have hk := e.apply_symm_apply k
      rw [← hk]
      cases h : e.symm k with
      | inl i => exact congr_fun hzero_inl i
      | inr j => exact hdiff_inr j
    exact sub_eq_zero.mp hdiff_zero
  · rintro ⟨lam, rfl⟩
    rw [mulVec_mulVec, mul_nullSpaceMatrix_eq_zero hAB, zero_mulVec]

/-- Action of the OSS matrix `O = [-X Aᵀ | S V]` on a block vector `w = (dy, lam)`. -/
theorem ossMatrix_mulVec_apply {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ)
    (x s : κ → ℝ) (w : ι ⊕ ν → ℝ) (k : κ) :
    (ossMatrix A e x s *ᵥ w) k =
      x k * (-(Aᵀ *ᵥ (fun i ↦ w (.inl i))) k) +
        s k * (nullSpaceMatrix A e *ᵥ (fun j ↦ w (.inr j))) k := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, ossMatrix_apply_inl, ossMatrix_apply_inr,
    transpose_apply, Finset.mul_sum]
  congr 1
  · rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- The square OSS matrix `O` is non-singular whenever `A_B` is invertible and `(x, s) > 0`
(`main.tex:256`, `main.tex:469`). -/
theorem ossSquareMatrix_isUnit {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hAB : IsUnit (basicBlock A e)) (hx : ∀ k : κ, 0 < x k) (hs : ∀ k : κ, 0 < s k) :
    IsUnit (ossSquareMatrix A e x s) := by
  have : Finite ν := by
    have := Finite.of_equiv κ e.symm
    exact Finite.of_injective (Sum.inr : ν → ι ⊕ ν) Sum.inr_injective
  have : Fintype ν := Fintype.ofFinite ν
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet_ne : (ossSquareMatrix A e x s).det ≠ 0 := by
    intro hdet
    obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let w : ι ⊕ ν → ℝ := fun c ↦ u (e c)
    have hOw : ossMatrix A e x s *ᵥ w = 0 := by
      ext k
      have hk := congr_fun hu_ker k
      have hsum : (ossMatrix A e x s *ᵥ w) k = (ossSquareMatrix A e x s *ᵥ u) k := by
        calc (ossMatrix A e x s *ᵥ w) k
            = ∑ c : ι ⊕ ν, ossMatrix A e x s k c * u (e c) := rfl
          _ = ∑ k' : κ, ossMatrix A e x s k (e.symm k') * u k' :=
                Fintype.sum_equiv e _ _ (fun c ↦ by simp)
          _ = (ossSquareMatrix A e x s *ᵥ u) k := by
                simp only [mulVec, dotProduct, ossSquareMatrix_apply]
      rw [hsum, hk]
    let dy : ι → ℝ := fun i ↦ w (.inl i)
    let lam : ν → ℝ := fun j ↦ w (.inr j)
    have hrel : ∀ k : κ, s k * (nullSpaceMatrix A e *ᵥ lam) k = x k * (Aᵀ *ᵥ dy) k := by
      intro k
      have hk := congr_fun hOw k
      rw [ossMatrix_mulVec_apply] at hk
      simp only [mul_neg, Pi.zero_apply] at hk
      change -(x k * (Aᵀ *ᵥ dy) k) + s k * (nullSpaceMatrix A e *ᵥ lam) k = 0 at hk
      linarith
    have horth : (Aᵀ *ᵥ dy) ⬝ᵥ (nullSpaceMatrix A e *ᵥ lam) = 0 := by
      calc (Aᵀ *ᵥ dy) ⬝ᵥ (nullSpaceMatrix A e *ᵥ lam)
          = dy ⬝ᵥ (A *ᵥ (nullSpaceMatrix A e *ᵥ lam)) := by
              rw [mulVec_transpose, ← dotProduct_mulVec]
        _ = 0 := by
              rw [mulVec_mulVec, mul_nullSpaceMatrix_eq_zero hAB, zero_mulVec, dotProduct_zero]
    have hquad : ∑ k : κ, (x k / s k) * (Aᵀ *ᵥ dy) k ^ 2 = 0 := by
      rw [← horth]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsk : s k ≠ 0 := (hs k).ne'
      have hk : (nullSpaceMatrix A e *ᵥ lam) k = (x k / s k) * (Aᵀ *ᵥ dy) k := by
        have := hrel k
        field_simp [hsk]
        linarith
      rw [hk]
      ring
    have hAtdy : Aᵀ *ᵥ dy = 0 := by
      ext k
      have hnonneg : ∀ k' ∈ (Finset.univ : Finset κ), 0 ≤ (x k' / s k') * (Aᵀ *ᵥ dy) k' ^ 2 :=
        fun k' _ ↦ mul_nonneg (div_nonneg (hx k').le (hs k').le) (sq_nonneg _)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hquad k (Finset.mem_univ k)
      have hpos : 0 < x k / s k := div_pos (hx k) (hs k)
      have hsq : (Aᵀ *ᵥ dy) k ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left hpos.ne'
      exact sq_eq_zero_iff.mp hsq
    have hdy : dy = 0 := by
      have hinj := transpose_mulVec_injective_of_surjective
        (surjective_mulVec_of_isUnit_basicBlock hAB)
      exact hinj (by simpa using hAtdy)
    have hVlam : nullSpaceMatrix A e *ᵥ lam = 0 := by
      ext k
      have hk := hrel k
      rw [hAtdy] at hk
      simp only [Pi.zero_apply, mul_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_left (hs k).ne'
    have hlam : lam = 0 := nullSpaceMatrix_mulVec_injective A e (by simpa using hVlam)
    have hu_zero : u = 0 := by
      ext k
      have hk := e.apply_symm_apply k
      rw [← hk]
      cases h : e.symm k with
      | inl i => exact congr_fun hdy i
      | inr j => exact congr_fun hlam j
    exact hu_ne hu_zero
  exact isUnit_iff_ne_zero.mpr hdet_ne

/-- Inexact OSS feasibility preservation (`main.tex:250-262`): for ANY (possibly inexact) vector
`w = (Δ̃y, λ̃)`, the reconstructed steps `Δ̃s = -Aᵀ Δ̃y` and `Δ̃x = V λ̃` lie strictly in the row
space `im(Aᵀ)` and null space `ker(A)` respectively (preserving primal and dual feasibility for
any step length `α`), while the complementarity residual equals the OSS linear system residual
`O w - τ` identically. -/
theorem oss_inexact_feasibility_preservation {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    (x s : κ → ℝ) (β μ : ℝ) (hAB : IsUnit (basicBlock A e)) (w : ι ⊕ ν → ℝ) :
    let dy : ι → ℝ := fun i ↦ w (.inl i)
    let lam : ν → ℝ := fun j ↦ w (.inr j)
    let ds : κ → ℝ := -(Aᵀ *ᵥ dy)
    let dx : κ → ℝ := nullSpaceMatrix A e *ᵥ lam
    A *ᵥ dx = 0 ∧
      Aᵀ *ᵥ dy + ds = 0 ∧
      ∀ k : κ, (x k * ds k + s k * dx k) - (β * μ - x k * s k) =
        (ossMatrix A e x s *ᵥ w - ossRhs x s β μ) k := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nullSpaceMatrix_eq_zero hAB, zero_mulVec]
  · simp
  · intro k
    simp only [Pi.sub_apply, Pi.neg_apply, ossMatrix_mulVec_apply, ossRhs_apply]

/-- Exact equivalence between the OSS (`equation:OrthogonalSubspaceSystem`) and the full
primal-dual Newton system (`equation:NewtonSystem`) at any primal-dual feasible iterate
(`main.tex:249-258`). -/
theorem oss_exact_iff_newtonSystem {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ}
    {b : ι → ℝ} {c : κ → ℝ} {x : κ → ℝ} {y : ι → ℝ} {s : κ → ℝ} {β μ : ℝ}
    (hAB : IsUnit (basicBlock A e)) (hAx : A *ᵥ x = b) (hAys : Aᵀ *ᵥ y + s = c)
    (dx : κ → ℝ) (dy : ι → ℝ) (ds : κ → ℝ) :
    NewtonSystem A b c x y s β μ dx dy ds ↔
      ∃ lam : ν → ℝ,
        dx = nullSpaceMatrix A e *ᵥ lam ∧
        ds = -(Aᵀ *ᵥ dy) ∧
        ossMatrix A e x s *ᵥ Sum.elim dy lam = ossRhs x s β μ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hAdx : A *ᵥ dx = 0 := by rw [h1, hAx, sub_self]
    obtain ⟨lam, rfl⟩ := (mem_ker_iff_exists_nullSpaceMatrix_mulVec hAB dx).mp hAdx
    have hds : ds = -(Aᵀ *ᵥ dy) := by
      have h2' : Aᵀ *ᵥ dy + ds = 0 := by
        rw [h2, ← hAys]
        abel
      exact eq_neg_of_add_eq_zero_right h2'
    refine ⟨lam, rfl, hds, ?_⟩
    ext k
    rw [ossMatrix_mulVec_apply]
    simp only [Sum.elim_inl, Sum.elim_inr, ossRhs_apply]
    have h3k := h3 k
    rw [hds] at h3k
    simpa [Pi.neg_apply] using h3k
  · rintro ⟨lam, rfl, rfl, hO⟩
    have hpres := oss_inexact_feasibility_preservation x s β μ hAB (Sum.elim dy lam)
    refine ⟨?_, ?_, ?_⟩
    · rw [hAx, sub_self]
      simpa using hpres.1
    · rw [← hAys]
      have h0 : Aᵀ *ᵥ dy + -(Aᵀ *ᵥ dy) = 0 := by simp
      calc Aᵀ *ᵥ dy + -(Aᵀ *ᵥ dy) = 0 := h0
        _ = (Aᵀ *ᵥ y + s) - Aᵀ *ᵥ y - s := by abel
    · intro k
      have hk := hpres.2.2 k
      simp only [Sum.elim_inl, Sum.elim_inr, hO, sub_self, Pi.zero_apply] at hk
      exact sub_eq_zero.mp hk

end OSSTheorems

section SparsityAnalysis

/-- Every row of a matrix has sparsity at most the number of columns. -/
theorem rowSparsity_le_card {ι κ R : Type*} [Fintype κ] [Zero R] (M : Matrix ι κ R) (i : ι) :
    rowSparsity M i ≤ Fintype.card κ := by
  classical
  rw [rowSparsity_eq_card]
  exact Finset.card_le_univ _

/-- Every column of a matrix has sparsity at most the number of rows. -/
theorem colSparsity_le_card {ι κ R : Type*} [Fintype ι] [Zero R] (M : Matrix ι κ R) (j : κ) :
    colSparsity M j ≤ Fintype.card ι := by
  classical
  rw [colSparsity_eq_card]
  exact Finset.card_le_univ _

/-- The MNES matrix `M̂ ∈ ℝ^{m × m}` has sparsity at most `m` (`main.tex:493`). -/
theorem mnesMatrix_sparsity_le {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ) (x s : κ → ℝ) :
    matrixSparsity (mnesMatrix A e x s) ≤ Fintype.card ι := by
  rw [matrixSparsity_eq_max, max_le_iff]
  exact ⟨Finset.sup_le fun i _ ↦ rowSparsity_le_card _ i,
    Finset.sup_le fun j _ ↦ colSparsity_le_card _ j⟩

/-- Left columns `-X Aᵀ` of the OSS matrix `O` have the exact same sparsity as the rows of `A`
when `x` has no zero entries (`main.tex:495`). -/
theorem ossMatrix_left_colSparsity_eq {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hx : ∀ k : κ, x k ≠ 0) (i : ι) :
    colSparsity (ossMatrix A e x s) (.inl i) = rowSparsity A i := by
  classical
  rw [colSparsity_eq_card, rowSparsity_eq_card]
  congr 1
  ext k
  simp [ossMatrix_apply_inl, hx k]

/-- Right columns `S V` of the OSS matrix `O` have sparsity equal to `colSparsity F̄ j + 1`
when `s` has no zero entries (`main.tex:497-498`). -/
theorem ossMatrix_right_colSparsity_eq {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hs : ∀ k : κ, s k ≠ 0) (j : ν) :
    colSparsity (ossMatrix A e x s) (.inr j) = colSparsity (reducedNonbasic A e) j + 1 := by
  classical
  have : Finite ν := by
    have := Finite.of_equiv κ e.symm
    exact Finite.of_injective (Sum.inr : ν → ι ⊕ ν) Sum.inr_injective
  have : Fintype ν := Fintype.ofFinite ν
  rw [colSparsity_eq_card, colSparsity_eq_card]
  have hfilt :
      (Finset.univ.filter fun k : κ ↦ ossMatrix A e x s k (.inr j) ≠ 0).card =
      (Finset.univ.filter fun u : ι ⊕ ν ↦ ossMatrix A e x s (e u) (.inr j) ≠ 0).card := by
    refine Finset.card_bij (fun k _ ↦ e.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simpa using hk
    · intro k₁ _ k₂ _ h
      exact e.symm.injective h
    · intro u hu
      refine ⟨e u, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
  rw [hfilt]
  have hsum :
      (Finset.univ.filter fun u : ι ⊕ ν ↦ ossMatrix A e x s (e u) (.inr j) ≠ 0).card =
      (Finset.univ.filter fun i : ι ↦ ossMatrix A e x s (e (.inl i)) (.inr j) ≠ 0).card +
      (Finset.univ.filter fun j' : ν ↦ ossMatrix A e x s (e (.inr j')) (.inr j) ≠ 0).card := by
    have hdisj : Disjoint
        ((Finset.univ.filter fun i : ι ↦ ossMatrix A e x s (e (.inl i)) (.inr j) ≠ 0).map
          ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter fun j' : ν ↦ ossMatrix A e x s (e (.inr j')) (.inr j) ≠ 0).map
          ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu1 hu2
      rcases hu1 with ⟨_, _, rfl⟩
      rcases hu2 with ⟨_, _, h⟩
      cases h
    have hunion :
        (Finset.univ.filter fun u : ι ⊕ ν ↦ ossMatrix A e x s (e u) (.inr j) ≠ 0) =
        ((Finset.univ.filter fun i : ι ↦ ossMatrix A e x s (e (.inl i)) (.inr j) ≠ 0).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter fun j' : ν ↦ ossMatrix A e x s (e (.inr j')) (.inr j) ≠ 0).map
          ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext u
      cases u with
      | inl i => simp
      | inr j' => simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [hsum]
  congr 1
  · congr 1
    ext i
    simp [ossMatrix_apply_inr, nullSpaceMatrix_apply_inl, hs]
  · have hsing :
        (Finset.univ.filter fun j' : ν ↦ ossMatrix A e x s (e (.inr j')) (.inr j) ≠ 0) = {j} := by
      ext j'
      by_cases hjj : j' = j
      · subst hjj
        simp [ossMatrix_apply_inr, nullSpaceMatrix_apply_inr, hs]
      · simp [ossMatrix_apply_inr, nullSpaceMatrix_apply_inr, Matrix.one_apply, hjj]
    rw [hsing, Finset.card_singleton]

/-- Every column of `S V` has at most `m + 1` non-zero entries (`main.tex:498`). -/
theorem ossMatrix_right_colSparsity_le {ι ν κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hs : ∀ k : κ, s k ≠ 0) (j : ν) :
    colSparsity (ossMatrix A e x s) (.inr j) ≤ Fintype.card ι + 1 := by
  rw [ossMatrix_right_colSparsity_eq hs j]
  exact Nat.add_le_add_right (colSparsity_le_card _ j) 1

/-- Basic rows of `O` have sparsity equal to `colSparsity A (e (.inl i)) + rowSparsity F̄ i`
(`main.tex:499`). -/
theorem ossMatrix_basic_rowSparsity_eq {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hx : ∀ k : κ, x k ≠ 0) (hs : ∀ k : κ, s k ≠ 0) (i : ι) :
    rowSparsity (ossMatrix A e x s) (e (.inl i)) =
      colSparsity A (e (.inl i)) + rowSparsity (reducedNonbasic A e) i := by
  classical
  rw [rowSparsity_eq_card, colSparsity_eq_card, rowSparsity_eq_card]
  have hdisj : Disjoint
      ((Finset.univ.filter fun r : ι ↦ ossMatrix A e x s (e (.inl i)) (.inl r) ≠ 0).map
        ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter fun j : ν ↦ ossMatrix A e x s (e (.inl i)) (.inr j) ≠ 0).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hc1 hc2
    rcases hc1 with ⟨_, _, rfl⟩
    rcases hc2 with ⟨_, _, h⟩
    cases h
  have hunion :
      (Finset.univ.filter fun c : ι ⊕ ν ↦ ossMatrix A e x s (e (.inl i)) c ≠ 0) =
      ((Finset.univ.filter fun r : ι ↦ ossMatrix A e x s (e (.inl i)) (.inl r) ≠ 0).map
        ⟨Sum.inl, Sum.inl_injective⟩) ∪
      ((Finset.univ.filter fun j : ν ↦ ossMatrix A e x s (e (.inl i)) (.inr j) ≠ 0).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext c
    cases c with
    | inl r => simp
    | inr j => simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  congr 1
  · congr 1
    ext r
    simp [ossMatrix_apply_inl, hx]
  · congr 1
    ext j
    simp [ossMatrix_apply_inr, nullSpaceMatrix_apply_inl, hs]

/-- Non-basic rows of `O` have sparsity equal to `colSparsity A (e (.inr j)) + 1`
(`main.tex:500`). -/
theorem ossMatrix_nonbasic_rowSparsity_eq {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hx : ∀ k : κ, x k ≠ 0) (hs : ∀ k : κ, s k ≠ 0) (j : ν) :
    rowSparsity (ossMatrix A e x s) (e (.inr j)) = colSparsity A (e (.inr j)) + 1 := by
  classical
  rw [rowSparsity_eq_card, colSparsity_eq_card]
  have hdisj : Disjoint
      ((Finset.univ.filter fun r : ι ↦ ossMatrix A e x s (e (.inr j)) (.inl r) ≠ 0).map
        ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter fun j' : ν ↦ ossMatrix A e x s (e (.inr j)) (.inr j') ≠ 0).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hc1 hc2
    rcases hc1 with ⟨_, _, rfl⟩
    rcases hc2 with ⟨_, _, h⟩
    cases h
  have hunion :
      (Finset.univ.filter fun c : ι ⊕ ν ↦ ossMatrix A e x s (e (.inr j)) c ≠ 0) =
      ((Finset.univ.filter fun r : ι ↦ ossMatrix A e x s (e (.inr j)) (.inl r) ≠ 0).map
        ⟨Sum.inl, Sum.inl_injective⟩) ∪
      ((Finset.univ.filter fun j' : ν ↦ ossMatrix A e x s (e (.inr j)) (.inr j') ≠ 0).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext c
    cases c with
    | inl r => simp
    | inr j' => simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  congr 1
  · congr 1
    ext r
    simp [ossMatrix_apply_inl, hx]
  · have hsing :
        (Finset.univ.filter fun j' : ν ↦ ossMatrix A e x s (e (.inr j)) (.inr j') ≠ 0) = {j} := by
      ext j'
      by_cases hjj : j' = j
      · subst hjj
        simp [ossMatrix_apply_inr, nullSpaceMatrix_apply_inr, hs]
      · simp [ossMatrix_apply_inr, nullSpaceMatrix_apply_inr, Matrix.one_apply, Ne.symm hjj, hjj]
    rw [hsing, Finset.card_singleton]

/-- Every non-basic row of `O` has sparsity at most `m + 1` (`main.tex:501`). -/
theorem ossMatrix_nonbasic_rowSparsity_le {ι ν κ : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] {A : Matrix ι κ ℝ} {e : ι ⊕ ν ≃ κ} {x s : κ → ℝ}
    (hx : ∀ k : κ, x k ≠ 0) (hs : ∀ k : κ, s k ≠ 0) (j : ν) :
    rowSparsity (ossMatrix A e x s) (e (.inr j)) ≤ Fintype.card ι + 1 := by
  rw [ossMatrix_nonbasic_rowSparsity_eq hx hs j]
  exact Nat.add_le_add_right (colSparsity_le_card _ _) 1

/-- Reindexing the columns of `O` by `e.symm` preserves `matrixSparsity`. -/
theorem ossSquareMatrix_sparsity_eq_ossMatrix {ι ν κ : Type*} [Fintype ι] [Fintype ν] [Fintype κ]
    [DecidableEq ι] [DecidableEq ν] (A : Matrix ι κ ℝ) (e : ι ⊕ ν ≃ κ)
    (x s : κ → ℝ) :
    matrixSparsity (ossSquareMatrix A e x s) = matrixSparsity (ossMatrix A e x s) := by
  classical
  rw [matrixSparsity_eq_max, matrixSparsity_eq_max]
  congr 1
  · refine Finset.sup_congr rfl fun k _ ↦ ?_
    rw [rowSparsity_eq_card, rowSparsity_eq_card]
    refine Finset.card_bij (fun k' _ ↦ e.symm k') ?_ ?_ ?_
    · intro k' hk'
      rw [Finset.mem_filter] at hk' ⊢
      exact ⟨Finset.mem_univ _, by simpa [ossSquareMatrix_apply] using hk'.2⟩
    · intro k₁ _ k₂ _ h
      exact e.symm.injective h
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨e c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [ossSquareMatrix_apply] using hc.2
  · apply le_antisymm
    · refine Finset.sup_le fun k _ ↦ ?_
      have hcol : colSparsity (ossSquareMatrix A e x s) k =
          colSparsity (ossMatrix A e x s) (e.symm k) := by
        rw [colSparsity_eq_card, colSparsity_eq_card]
        simp only [ossSquareMatrix_apply]
      rw [hcol]
      exact Finset.le_sup (Finset.mem_univ (e.symm k))
    · refine Finset.sup_le fun c _ ↦ ?_
      have hcol : colSparsity (ossMatrix A e x s) c =
          colSparsity (ossSquareMatrix A e x s) (e c) := by
        rw [colSparsity_eq_card, colSparsity_eq_card]
        simp [ossSquareMatrix_apply]
      rw [hcol]
      exact Finset.le_sup (Finset.mem_univ (e c))

/-- Every invertible square matrix on a nonempty index set has sparsity at least `1`. -/
theorem matrixSparsity_pos_of_isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Nontrivial R] [Nonempty ι] {M : Matrix ι ι R} (hM : IsUnit M) :
    1 ≤ matrixSparsity M := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨N, hMN⟩ := hM.exists_right_inv
  have hdiag : (M * N) i₀ i₀ = 1 := by simp [hMN]
  have hne : ∃ j : ι, M i₀ j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (M * N) i₀ i₀ = 0 := by
      simp [Matrix.mul_apply, hall]
    rw [hzero] at hdiag
    exact zero_ne_one hdiag
  obtain ⟨j₀, hj₀⟩ := hne
  have hrow : 1 ≤ rowSparsity M i₀ := by
    rw [rowSparsity_eq_card]
    exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  rw [matrixSparsity_eq_max]
  exact le_trans hrow (le_trans (Finset.le_sup (f := rowSparsity M) (Finset.mem_univ i₀))
    (le_max_left _ _))

end SparsityAnalysis

end Papers.arxiv_2604_24362

end
