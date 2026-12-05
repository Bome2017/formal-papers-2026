module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_03599.BodyDiagShiftSymbols
public import Papers.arxiv_2606_03599.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gamma-Point Zero-Derivative Scalar and Velocity Modes

Definition of the four scalar zero-derivative modes `χ₀, χ₁₂, χ₁₃, χ₂₃` on `Grid3D n₁ n₂ n₃`,
the twelve Gamma-point basis velocity modes `χ_μ e_α`, the Gamma-point nullspace `𝒩_Γ`, and proofs
that at `φ = 0` on positive even grids every body-diagonal shift, body-diagonal difference,
reconstructed derivative, Cartesian derivative, and `B_h(0)ᴴ` annihilates these modes.

## Main declarations

- `Papers.arxiv_2606_03599.gammaMode0`, `Papers.arxiv_2606_03599.gammaMode12`,
  `Papers.arxiv_2606_03599.gammaMode13`, `Papers.arxiv_2606_03599.gammaMode23`,
  `Papers.arxiv_2606_03599.gammaScalarMode`, `Papers.arxiv_2606_03599.gammaBasisVec`,
  `Papers.arxiv_2606_03599.gammaNullspace`.
- `Papers.arxiv_2606_03599.bodyDiagShift_gammaMode_eq`,
  `Papers.arxiv_2606_03599.bodyDiagDiff_gammaMode_eq_zero`,
  `Papers.arxiv_2606_03599.reconDeriv_gammaMode_eq_zero`,
  `Papers.arxiv_2606_03599.cartDerivOp_gammaMode_eq_zero`,
  `Papers.arxiv_2606_03599.discreteDivMat_conjTranspose_gammaBasisVec_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 6.2 and Appendix C.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex

/-- Constant scalar zero-derivative mode `χ₀(i, j, k) = 1` on `Grid3D n₁ n₂ n₃`. -/
def gammaMode0 (n₁ n₂ n₃ : ℕ) : Grid3D n₁ n₂ n₃ → ℂ := fun _ ↦ 1
/-- Definitional unfolding of `gammaMode0`. -/
lemma gammaMode0_def (n₁ n₂ n₃ : ℕ) : gammaMode0 n₁ n₂ n₃ = fun _ ↦ 1 := by rfl
/-- Evaluation of `gammaMode0`. -/
@[simp] lemma gammaMode0_apply (n₁ n₂ n₃ : ℕ) (x : Grid3D n₁ n₂ n₃) :
    gammaMode0 n₁ n₂ n₃ x = 1 := by rfl

/-- Checkerboard scalar zero-derivative mode `χ₁₂(i, j, k) = (-1)^{i + j}`. -/
def gammaMode12 (n₁ n₂ n₃ : ℕ) : Grid3D n₁ n₂ n₃ → ℂ := paritySign12
/-- Definitional unfolding of `gammaMode12`. -/
lemma gammaMode12_def (n₁ n₂ n₃ : ℕ) : gammaMode12 n₁ n₂ n₃ = paritySign12 := by rfl
/-- Evaluation of `gammaMode12`. -/
@[simp] lemma gammaMode12_apply (n₁ n₂ n₃ : ℕ) (x : Grid3D n₁ n₂ n₃) :
    gammaMode12 n₁ n₂ n₃ x = paritySign12 x := by rfl

/-- Checkerboard scalar zero-derivative mode `χ₁₃(i, j, k) = (-1)^{i + k}`. -/
def gammaMode13 (n₁ n₂ n₃ : ℕ) : Grid3D n₁ n₂ n₃ → ℂ := paritySign13
/-- Definitional unfolding of `gammaMode13`. -/
lemma gammaMode13_def (n₁ n₂ n₃ : ℕ) : gammaMode13 n₁ n₂ n₃ = paritySign13 := by rfl
/-- Evaluation of `gammaMode13`. -/
@[simp] lemma gammaMode13_apply (n₁ n₂ n₃ : ℕ) (x : Grid3D n₁ n₂ n₃) :
    gammaMode13 n₁ n₂ n₃ x = paritySign13 x := by rfl

/-- Checkerboard scalar zero-derivative mode `χ₂₃(i, j, k) = (-1)^{j + k}`. -/
def gammaMode23 (n₁ n₂ n₃ : ℕ) : Grid3D n₁ n₂ n₃ → ℂ := fun x ↦ paritySign12 x * paritySign13 x
/-- Definitional unfolding of `gammaMode23`. -/
lemma gammaMode23_def (n₁ n₂ n₃ : ℕ) :
    gammaMode23 n₁ n₂ n₃ = fun x ↦ paritySign12 x * paritySign13 x := by rfl
/-- Evaluation of `gammaMode23`. -/
@[simp] lemma gammaMode23_apply (n₁ n₂ n₃ : ℕ) (x : Grid3D n₁ n₂ n₃) :
    gammaMode23 n₁ n₂ n₃ x = paritySign12 x * paritySign13 x := by rfl
/-- Explicit power formula `χ₂₃(i, j, k) = (-1)^{j + k}`. -/
lemma gammaMode23_eq_neg_one_pow (n₁ n₂ n₃ : ℕ) (x : Grid3D n₁ n₂ n₃) :
    gammaMode23 n₁ n₂ n₃ x = (-1 : ℂ) ^ ((x.2.1 : ℕ) + (x.1 : ℕ)) := by
  rw [gammaMode23_apply, paritySign12_def, paritySign13_def, ← pow_add, show (x.2.2 : ℕ) +
    (x.2.1 : ℕ) + ((x.2.2 : ℕ) + (x.1 : ℕ)) = 2 * (x.2.2 : ℕ) + ((x.2.1 : ℕ) + (x.1 : ℕ))
    by ring, pow_add, pow_mul]; norm_num

/-- Indexed family of the four Gamma-point scalar zero-derivative modes `χ_μ` (`μ : Fin 4`). -/
def gammaScalarMode (n₁ n₂ n₃ : ℕ) (μ : Fin 4) : Grid3D n₁ n₂ n₃ → ℂ :=
  match μ with
  | 0 => gammaMode0 n₁ n₂ n₃ | 1 => gammaMode12 n₁ n₂ n₃
  | 2 => gammaMode13 n₁ n₂ n₃ | 3 => gammaMode23 n₁ n₂ n₃
/-- Definitional unfolding of `gammaScalarMode`. -/
lemma gammaScalarMode_def (n₁ n₂ n₃ : ℕ) (μ : Fin 4) : gammaScalarMode n₁ n₂ n₃ μ =
    match μ with
    | 0 => gammaMode0 n₁ n₂ n₃ | 1 => gammaMode12 n₁ n₂ n₃
    | 2 => gammaMode13 n₁ n₂ n₃ | 3 => gammaMode23 n₁ n₂ n₃ := by rfl
/-- Evaluation of `gammaScalarMode` at index `0`. -/
@[simp] lemma gammaScalarMode_zero (n₁ n₂ n₃ : ℕ) :
    gammaScalarMode n₁ n₂ n₃ 0 = gammaMode0 n₁ n₂ n₃ := by rfl
/-- Evaluation of `gammaScalarMode` at index `1`. -/
@[simp] lemma gammaScalarMode_one (n₁ n₂ n₃ : ℕ) :
    gammaScalarMode n₁ n₂ n₃ 1 = gammaMode12 n₁ n₂ n₃ := by rfl
/-- Evaluation of `gammaScalarMode` at index `2`. -/
@[simp] lemma gammaScalarMode_two (n₁ n₂ n₃ : ℕ) :
    gammaScalarMode n₁ n₂ n₃ 2 = gammaMode13 n₁ n₂ n₃ := by rfl
/-- Evaluation of `gammaScalarMode` at index `3`. -/
@[simp] lemma gammaScalarMode_three (n₁ n₂ n₃ : ℕ) :
    gammaScalarMode n₁ n₂ n₃ 3 = gammaMode23 n₁ n₂ n₃ := by rfl

/-- The twelve basis velocity modes `χ_μ e_α` indexed by `(μ, α) : Fin 4 × Fin 3`. -/
def gammaBasisVec (n₁ n₂ n₃ : ℕ) (p : Fin 4 × Fin 3) : VelIdx n₁ n₂ n₃ → ℂ :=
  fun q ↦ if q.1 = p.2 then gammaScalarMode n₁ n₂ n₃ p.1 q.2 else 0
/-- Definitional unfolding of `gammaBasisVec`. -/
lemma gammaBasisVec_def (n₁ n₂ n₃ : ℕ) (p : Fin 4 × Fin 3) : gammaBasisVec n₁ n₂ n₃ p =
    fun q ↦ if q.1 = p.2 then gammaScalarMode n₁ n₂ n₃ p.1 q.2 else 0 := by rfl
/-- Entrywise evaluation of `gammaBasisVec`. -/
@[simp] lemma gammaBasisVec_apply (n₁ n₂ n₃ : ℕ) (p : Fin 4 × Fin 3) (u : Fin 3)
    (x : Grid3D n₁ n₂ n₃) : gammaBasisVec n₁ n₂ n₃ p (u, x) =
    if u = p.2 then gammaScalarMode n₁ n₂ n₃ p.1 x else 0 := by rfl
/-- The Gamma-point zero-derivative nullspace `𝒩_Γ` spanned by `{χ_μ e_α}`. -/
def gammaNullspace (n₁ n₂ n₃ : ℕ) : Submodule ℂ (VelIdx n₁ n₂ n₃ → ℂ) :=
  Submodule.span ℂ (Set.range (gammaBasisVec n₁ n₂ n₃))
/-- Definitional unfolding of `gammaNullspace`. -/
lemma gammaNullspace_def (n₁ n₂ n₃ : ℕ) :
    gammaNullspace n₁ n₂ n₃ = Submodule.span ℂ (Set.range (gammaBasisVec n₁ n₂ n₃)) := by rfl

private lemma neg_one_pow_fin_add_one {m : ℕ} [NeZero m] (hm : Even m) (hm_pos : 0 < m)
    (r : Fin m) : (-1 : ℂ) ^ ((r + 1 : Fin m) : ℕ) = -((-1 : ℂ) ^ (r : ℕ)) := by
  have hm2 : 2 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  rw [Fin.val_add, show ((1 : Fin m) : ℕ) = 1 from Nat.mod_eq_of_lt hm2]
  by_cases hr : (r : ℕ) + 1 = m
  · rcases hm with ⟨k, rfl⟩; have hk : 1 ≤ k := by omega
    rw [hr, Nat.mod_self, pow_zero, show (r : ℕ) = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]
    norm_num
  · rw [Nat.mod_eq_of_lt (by omega), pow_succ]; ring
private lemma neg_one_pow_fin_sub_one {m : ℕ} [NeZero m] (hm : Even m) (hm_pos : 0 < m)
    (r : Fin m) : (-1 : ℂ) ^ ((r - 1 : Fin m) : ℕ) = -((-1 : ℂ) ^ (r : ℕ)) := by
  have h := neg_one_pow_fin_add_one hm hm_pos (r - 1)
  rw [sub_add_cancel] at h; linear_combination h

/-- At `φ = 0` on positive even grids, each body-diagonal shift preserves `gammaScalarMode`. -/
theorem bodyDiagShift_gammaMode_eq (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (ℓ μ : Fin 4) :
    bodyDiagShift n₁ n₂ n₃ 0 ℓ *ᵥ gammaScalarMode n₁ n₂ n₃ μ = gammaScalarMode n₁ n₂ n₃ μ := by
  have : NeZero n₁ := ⟨hn₁_pos.ne'⟩; have : NeZero n₂ := ⟨hn₂_pos.ne'⟩
  have : NeZero n₃ := ⟨hn₃_pos.ne'⟩; ext x; rw [bodyDiagShift_mulVec_apply]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ite_self, one_mul]
  fin_cases μ
  · simp [gammaScalarMode_def]
  · simp only [gammaScalarMode_def, gammaMode12_apply, paritySign12_def, pow_add,
      neg_one_pow_fin_add_one hn₁ hn₁_pos x.2.2]
    split_ifs <;> simp [neg_one_pow_fin_add_one hn₂ hn₂_pos, neg_one_pow_fin_sub_one hn₂ hn₂_pos]
  · simp only [gammaScalarMode_def, gammaMode13_apply, paritySign13_def, pow_add,
      neg_one_pow_fin_add_one hn₁ hn₁_pos x.2.2]
    split_ifs <;> simp [neg_one_pow_fin_add_one hn₃ hn₃_pos, neg_one_pow_fin_sub_one hn₃ hn₃_pos]
  · simp only [gammaScalarMode_def, gammaMode23_eq_neg_one_pow, pow_add]
    split_ifs <;> simp only [neg_one_pow_fin_add_one hn₂ hn₂_pos,
      neg_one_pow_fin_sub_one hn₂ hn₂_pos, neg_one_pow_fin_add_one hn₃ hn₃_pos,
      neg_one_pow_fin_sub_one hn₃ hn₃_pos] <;> ring

/-- At `φ = 0` on positive even grids, each body-diagonal difference annihilates `χ_μ`. -/
theorem bodyDiagDiff_gammaMode_eq_zero (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (h : Fin 3 → ℝ)
    (ℓ μ : Fin 4) : bodyDiagDiff n₁ n₂ n₃ h 0 ℓ *ᵥ gammaScalarMode n₁ n₂ n₃ μ = 0 := by
  rw [bodyDiagDiff_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    bodyDiagShift_gammaMode_eq n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos ℓ μ,
    sub_self, smul_zero]

/-- At `φ = 0` on positive even grids, every reconstructed derivative annihilates `χ_μ`. -/
theorem reconDeriv_gammaMode_eq_zero (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂) (hn₃ : Even n₃)
    (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃) (h : Fin 3 → ℝ) (s : Fin 3)
    (μ : Fin 4) : reconDeriv n₁ n₂ n₃ h 0 s *ᵥ gammaScalarMode n₁ n₂ n₃ μ = 0 := by
  rw [reconDeriv_def]; fin_cases s <;> simp only [Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.sub_mulVec, bodyDiagDiff_gammaMode_eq_zero n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos
    hn₃_pos h, add_zero, sub_zero, smul_zero]

/-- At `φ = 0` on positive even grids, every Cartesian derivative annihilates `χ_μ`. -/
theorem cartDerivOp_gammaMode_eq_zero (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 3 → ℝ) (m : Fin 3) (μ : Fin 4) :
    cartDerivOp n₁ n₂ n₃ A_lat h 0 m *ᵥ gammaScalarMode n₁ n₂ n₃ μ = 0 := by
  rw [cartDerivOp_def, Matrix.sum_mulVec]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Matrix.smul_mulVec, scaledDerivOp_def, Matrix.smul_mulVec, reconDeriv_gammaMode_eq_zero
    n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos h s μ, smul_zero, smul_zero]

private lemma cartDerivOp_conjTranspose_gammaMode_eq_zero (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 3 → ℝ) (m : Fin 3) (μ : Fin 4) :
    (cartDerivOp n₁ n₂ n₃ A_lat h 0 m)ᴴ *ᵥ gammaScalarMode n₁ n₂ n₃ μ = 0 := by
  have hs_adj (ℓ : Fin 4) : (bodyDiagShift n₁ n₂ n₃ 0 ℓ)ᴴ *ᵥ gammaScalarMode n₁ n₂ n₃ μ =
      gammaScalarMode n₁ n₂ n₃ μ := by
    have hu : (bodyDiagShift n₁ n₂ n₃ 0 ℓ)ᴴ * bodyDiagShift n₁ n₂ n₃ 0 ℓ = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (bodyDiagShift_mem_unitaryGroup n₁ n₂ n₃ 0 ℓ)
    have hEq := congr_arg ((bodyDiagShift n₁ n₂ n₃ 0 ℓ)ᴴ *ᵥ ·)
      (bodyDiagShift_gammaMode_eq n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos ℓ μ)
    rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] at hEq; exact hEq.symm
  have hbd (ℓ : Fin 4) : (bodyDiagDiff n₁ n₂ n₃ h 0 ℓ)ᴴ *ᵥ gammaScalarMode n₁ n₂ n₃ μ = 0 := by
    rw [bodyDiagDiff_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hs_adj ℓ, sub_self, smul_zero]
  have hrd (s : Fin 3) : (reconDeriv n₁ n₂ n₃ h 0 s)ᴴ *ᵥ gammaScalarMode n₁ n₂ n₃ μ = 0 := by
    rw [reconDeriv_def]; fin_cases s <;> simp only [Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.sub_mulVec, hbd, add_zero, sub_zero, smul_zero]
  rw [cartDerivOp_def, Matrix.conjTranspose_sum, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun s _ ↦ by
    rw [Matrix.conjTranspose_smul, scaledDerivOp_def, Matrix.conjTranspose_smul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hrd s, smul_zero, smul_zero]

/-- At `φ = 0` on positive even grids, `(discreteDivMat n₁ n₂ n₃ A_lat h 0)ᴴ` annihilates every
basis mode `gammaBasisVec n₁ n₂ n₃ p`. -/
theorem discreteDivMat_conjTranspose_gammaBasisVec_eq_zero (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (hn₃ : Even n₃) (hn₁_pos : 0 < n₁) (hn₂_pos : 0 < n₂) (hn₃_pos : 0 < n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h : Fin 3 → ℝ) (p : Fin 4 × Fin 3) :
    (discreteDivMat n₁ n₂ n₃ A_lat h 0)ᴴ *ᵥ gammaBasisVec n₁ n₂ n₃ p = 0 := by
  ext ⟨w, y⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, discreteDivMat_apply, gammaBasisVec_apply, Pi.zero_apply]
  rw [Finset.sum_eq_single p.2 (fun u _ hu ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hu])
    (fun hp ↦ absurd (Finset.mem_univ p.2) hp)]; simp only [↓reduceIte]
  have hzero : (voigtDivEntry (cartDerivOp n₁ n₂ n₃ A_lat h 0) p.2 w)ᴴ *ᵥ
      gammaScalarMode n₁ n₂ n₃ p.1 = 0 := by
    rw [voigtDivEntry_def]; split_ifs <;> simp [cartDerivOp_conjTranspose_gammaMode_eq_zero
      n₁ n₂ n₃ hn₁ hn₂ hn₃ hn₁_pos hn₂_pos hn₃_pos A_lat h _ p.1]
  simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using congr_fun hzero y

end Papers.arxiv_2606_03599
