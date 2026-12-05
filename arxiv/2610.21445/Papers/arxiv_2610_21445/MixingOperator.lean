module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21445.Preliminaries

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Three-Matrix Cross Estimate, Mixing Operator, and Factorization

Formalization of Section 3 of Yong Jiao, Sijie Luo, and Lian Wu,
*The Sharp Scale Inequality for the Schatten Trace Class* (`arXiv:2610.21445`): the cross-term
operator norm bound (`1 / 2`), the three-matrix symmetrization
`Papers.arxiv_2610_21445.mixSymmetrization`, the mixing operator
`Papers.arxiv_2610_21445.mixingOp` with its full `Equiv.Perm (Fin 3)` symmetry, the factorization
map `Papers.arxiv_2610_21445.mixingFactor` with its additive identity, Hilbert–Schmidt bound, and
trace-norm estimate, together with `Fin 2` non-vacuity witnesses.

## Main declarations

- **Cross-term operator norm bound**:
  `Papers.arxiv_2610_21445.l2_opNorm_cfc_sqrt_mul_hermitianPseudoInverse_mul_cfc_sqrt_le_half`.
- **Three-matrix symmetrization**: `Papers.arxiv_2610_21445.mixSymmetrization`,
  `Papers.arxiv_2610_21445.mixSymmetrization_def`,
  `Papers.arxiv_2610_21445.posSemidef_mixSymmetrization`,
  `Papers.arxiv_2610_21445.isHermitian_mixSymmetrization`,
  `Papers.arxiv_2610_21445.abs_sub_le_mixSymmetrization_left_mid`,
  `Papers.arxiv_2610_21445.abs_sub_le_mixSymmetrization_mid_right`,
  `Papers.arxiv_2610_21445.abs_sub_le_mixSymmetrization_right_left`,
  `Papers.arxiv_2610_21445.mixSymmetrization_perm_left_mid`,
  `Papers.arxiv_2610_21445.mixSymmetrization_perm_mid_right`,
  `Papers.arxiv_2610_21445.mixSymmetrization_perm`.
- **Mixing operator and permutation symmetry**: `Papers.arxiv_2610_21445.mixingOp`,
  `Papers.arxiv_2610_21445.mixingOp_def`, `Papers.arxiv_2610_21445.isHermitian_mixingOp`,
  `Papers.arxiv_2610_21445.mixingOp_self`, `Papers.arxiv_2610_21445.mixingOp_perm_mid_right`,
  `Papers.arxiv_2610_21445.mixingOp_perm_left_mid`, `Papers.arxiv_2610_21445.mixingOp_perm`,
  `Papers.arxiv_2610_21445.mixingOp_eq_right_of_eq`.
- **Mixing factor and Schatten norm estimates**: `Papers.arxiv_2610_21445.mixingFactor`,
  `Papers.arxiv_2610_21445.mixingFactor_def`, `Papers.arxiv_2610_21445.mixingOp_eq_add_factor`,
  `Papers.arxiv_2610_21445.schattenNorm_two_mixingFactor_le`,
  `Papers.arxiv_2610_21445.schattenNorm_one_mixingOp_sub_le`.
- **`Fin 2` non-vacuity witnesses**:
  `Papers.arxiv_2610_21445.exists_noncommuting_cross_estimate_fin_two`,
  `Papers.arxiv_2610_21445.exists_noncommuting_mixingOp_fin_two`.

## Source correspondence

Corresponds to `Schatten-class-geometry-JLW.tex`, Section 3:
- Lemma 3.1 (Eq. (3.1)):
  `Papers.arxiv_2610_21445.l2_opNorm_cfc_sqrt_mul_hermitianPseudoInverse_mul_cfc_sqrt_le_half`.
- Eq. (3.2): `Papers.arxiv_2610_21445.mixSymmetrization`, `Papers.arxiv_2610_21445.mixingOp`,
  `Papers.arxiv_2610_21445.mixingOp_self`.
- Lemma 3.2 (Eqs. (3.3), (3.4), (3.5), (3.6)): `Papers.arxiv_2610_21445.mixingOp_perm_mid_right`,
  `Papers.arxiv_2610_21445.mixingOp_perm_left_mid`, `Papers.arxiv_2610_21445.mixingOp_perm`,
  `Papers.arxiv_2610_21445.mixingFactor`, `Papers.arxiv_2610_21445.mixingOp_eq_add_factor`,
  `Papers.arxiv_2610_21445.schattenNorm_two_mixingFactor_le`,
  `Papers.arxiv_2610_21445.schattenNorm_one_mixingOp_sub_le`,
  `Papers.arxiv_2610_21445.mixingOp_eq_right_of_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### Private Permutation Helper -/

private lemma perm_fin_three_eq {n : Type*} {α : Type*} {P : Matrix n n ℂ → Prop}
    {F : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ → α}
    (h12 : ∀ {A B C}, P A → P B → F A B C = F B A C)
    (h23 : ∀ {A B C}, F A B C = F A C B)
    {X : Fin 3 → Matrix n n ℂ} (hX : ∀ i, P (X i)) (σ : Equiv.Perm (Fin 3)) :
    F (X (σ 0)) (X (σ 1)) (X (σ 2)) = F (X 0) (X 1) (X 2) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12' : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hcase : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i; fin_cases i <;> simp
  rcases hcase (σ 0) with h0 | h0 | h0 <;>
    rcases hcase (σ 1) with h1 | h1 | h1 <;>
    rcases hcase (σ 2) with h2 | h2 | h2
  all_goals try exact absurd (h0.trans h1.symm) h01
  all_goals try exact absurd (h0.trans h2.symm) h02
  all_goals try exact absurd (h1.trans h2.symm) h12'
  · rw [h0, h1, h2]
  · rw [h0, h1, h2]; exact h23
  · rw [h0, h1, h2]; exact h12 (hX 1) (hX 0)
  · rw [h0, h1, h2]; exact h23.trans (h12 (hX 1) (hX 0))
  · rw [h0, h1, h2]; exact (h12 (hX 2) (hX 0)).trans h23
  · rw [h0, h1, h2]; exact (h12 (hX 2) (hX 1)).trans (h23.trans (h12 (hX 1) (hX 0)))

/-! ### Cross-Term Operator Norm Bound -/

section CrossEstimate

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Cross-term operator norm estimate**: if `S`, `T`, and `D` are positive semidefinite complex
matrices with `S + T ≤ D`, then `‖CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T‖ ≤ 1 / 2`. -/
theorem l2_opNorm_cfc_sqrt_mul_hermitianPseudoInverse_mul_cfc_sqrt_le_half
    {S T D : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) (hD : D.PosSemidef)
    (hle : S + T ≤ D) :
    ‖CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T‖ ≤ 1 / 2 := by
  let R : Matrix n n ℂ := CFC.sqrt D.hermitianPseudoInverse
  let A₁ : Matrix n n ℂ := R * CFC.sqrt S
  let A₂ : Matrix n n ℂ := R * CFC.sqrt T
  let L : Matrix n (n ⊕ n) ℂ := Matrix.fromCols A₁ A₂
  have hsqrtS : (CFC.sqrt S).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hsqrtT : (CFC.sqrt T).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian
  have hR : R.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D.hermitianPseudoInverse)).isHermitian
  have hA₁ : A₁ᴴ = CFC.sqrt S * R := by
    simp [A₁, conjTranspose_mul, hsqrtS.eq, hR.eq]
  have hA₂ : A₂ᴴ = CFC.sqrt T * R := by
    simp [A₂, conjTranspose_mul, hsqrtT.eq, hR.eq]
  have hLLstar : L * Lᴴ = R * (S + T) * R := by
    rw [show L = Matrix.fromCols A₁ A₂ from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows, hA₁, hA₂]
    have h1 : A₁ * (CFC.sqrt S * R) = R * S * R := by
      simp only [A₁, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt S), CFC.sqrt_mul_sqrt_self S hS.nonneg]
    have h2 : A₂ * (CFC.sqrt T * R) = R * T * R := by
      simp only [A₂, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt T), CFC.sqrt_mul_sqrt_self T hT.nonneg]
    rw [h1, h2, Matrix.mul_add, Matrix.add_mul]
  have hLL_le : L * Lᴴ ≤ 1 := by
    have hdiff_psd : (R * (D - (S + T)) * Rᴴ).PosSemidef :=
      (le_iff.mp hle).mul_mul_conjTranspose_same R
    rw [hR.eq, Matrix.mul_sub, Matrix.sub_mul, ← hLLstar] at hdiff_psd
    have hle1 : L * Lᴴ ≤ R * D * R := hdiff_psd
    have hRDR : R * D * R = D.hermitianRangeProj :=
      PosSemidef.cfc_sqrt_hermitianPseudoInverse_mul_self_mul hD
    exact hle1.trans (hRDR ▸ PosSemidef.hermitianRangeProj_le_one hD)
  have hnorm_LL : ‖L * Lᴴ‖ ≤ 1 :=
    (_root_.CStarAlgebra.norm_le_one_iff_of_nonneg (L * Lᴴ)
      (posSemidef_self_mul_conjTranspose L).nonneg).mpr hLL_le
  have hnorm_L : ‖L‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg L)).mp ?_
    rw [sq, ← l2_opNorm_conjTranspose L, ← l2_opNorm_conjTranspose_mul_self Lᴴ,
      conjTranspose_conjTranspose]
    exact hnorm_LL
  have hnorm_LstarL : ‖Lᴴ * L‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    calc ‖L‖ * ‖L‖ ≤ 1 * 1 := mul_le_mul hnorm_L hnorm_L (norm_nonneg L) zero_le_one
      _ = 1 := one_mul 1
  have hLstarL_le : Lᴴ * L ≤ 1 :=
    (_root_.CStarAlgebra.norm_le_one_iff_of_nonneg (Lᴴ * L)
      (posSemidef_conjTranspose_mul_self L).nonneg).mp hnorm_LstarL
  let H : Matrix (n ⊕ n) (n ⊕ n) ℂ := (1 / 2 : ℂ) • 1
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := Lᴴ * L - H
  have hH_add : H + H = 1 := by
    rw [show H = (1 / 2 : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) from rfl, ← add_smul]
    norm_num
  have hH_herm : H.IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [H, hij, eq_comm]
  have hM_sa : IsSelfAdjoint M := by
    rw [← isHermitian_iff_isSelfAdjoint]
    exact (posSemidef_conjTranspose_mul_self L).isHermitian.sub hH_herm
  have hneg_le : -H ≤ M := by
    rw [Matrix.le_iff, sub_neg_eq_add, sub_add_cancel]
    exact posSemidef_conjTranspose_mul_self L
  have hle_pos : M ≤ H := by
    rw [Matrix.le_iff]
    have hdiff : H - M = 1 - Lᴴ * L := by
      calc H - (Lᴴ * L - H) = H + H - Lᴴ * L := by abel
        _ = 1 - Lᴴ * L := by rw [hH_add]
    rw [hdiff]
    exact le_iff.mp hLstarL_le
  have hnorm_H : ‖H‖ ≤ 1 / 2 := by
    have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    calc ‖H‖ ≤ ‖(1 / 2 : ℂ)‖ * ‖(1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ := norm_smul_le _ _
      _ = (1 / 2 : ℝ) * ‖(1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ := by rw [h12]
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left l2_opNorm_one_le (by norm_num)
      _ = 1 / 2 := mul_one _
  have hnorm_M : ‖M‖ ≤ 1 / 2 := by
    have hmax := IsSelfAdjoint.norm_le_max_of_le_of_le hneg_le hle_pos hM_sa
    rw [norm_neg, max_self] at hmax
    exact hmax.trans hnorm_H
  let K : Matrix n n ℂ := CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T
  have hK_eq : A₁ᴴ * A₂ = K := by
    rw [hA₁]
    simp only [A₂, K, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R (CFC.sqrt T), PosSemidef.cfc_sqrt_hermitianPseudoInverse_sq hD]
  have hLL_blocks : Lᴴ * L = Matrix.fromBlocks (A₁ᴴ * A₁) K (A₂ᴴ * A₁) (A₂ᴴ * A₂) := by
    rw [show L = Matrix.fromCols A₁ A₂ from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, hK_eq]
  have hM_mulVec (v : n → ℂ) (i : n) :
      (M *ᵥ Sum.elim (0 : n → ℂ) v) (Sum.inl i) = (K *ᵥ v) i := by
    have hLLv : ((Lᴴ * L) *ᵥ Sum.elim (0 : n → ℂ) v) (Sum.inl i) = (K *ᵥ v) i := by
      rw [hLL_blocks, fromBlocks_mulVec]
      simp [Sum.elim_inl]
    have hHv : (H *ᵥ Sum.elim (0 : n → ℂ) v) (Sum.inl i) = 0 := by
      simp [H, smul_mulVec, one_mulVec]
    simp only [M, sub_mulVec, Pi.sub_apply, hLLv, hHv, sub_zero]
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  let y : EuclideanSpace ℂ (n ⊕ n) := WithLp.toLp 2 (Sum.elim (0 : n → ℂ) v.ofLp)
  have hy_norm : ‖y‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg v)).mp ?_
    simp [y, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hKv_le : ‖toEuclideanCLM (𝕜 := ℂ) K v‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) M y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hsum1 : ∑ i : n, ‖(toEuclideanCLM (𝕜 := ℂ) K v) i‖ ^ 2 =
        ∑ i : n, ‖(toEuclideanCLM (𝕜 := ℂ) M y) (Sum.inl i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ofLp_toEuclideanCLM]
      rw [hM_mulVec v.ofLp i]
    rw [hsum1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ‖toEuclideanCLM (𝕜 := ℂ) K v‖
      ≤ ‖toEuclideanCLM (𝕜 := ℂ) M y‖ := hKv_le
    _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) M‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖M‖ * ‖v‖ := by rw [l2_opNorm_toEuclideanCLM, hy_norm]
    _ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_M (norm_nonneg v)

end CrossEstimate

/-! ### Three-Matrix Symmetrization and Mixing Operator -/

section MixingOperator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The three-matrix symmetrization `D(A, B, C) = |A - B| + |B - C| + |C - A|`. -/
def mixSymmetrization (A B C : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.abs (A - B) + CFC.abs (B - C) + CFC.abs (C - A)

/-- Definitional expansion of `Papers.arxiv_2610_21445.mixSymmetrization`. -/
theorem mixSymmetrization_def (A B C : Matrix n n ℂ) :
    mixSymmetrization A B C = CFC.abs (A - B) + CFC.abs (B - C) + CFC.abs (C - A) := rfl

/-- `Papers.arxiv_2610_21445.mixSymmetrization A B C` is always positive semidefinite. -/
theorem posSemidef_mixSymmetrization (A B C : Matrix n n ℂ) :
    (mixSymmetrization A B C).PosSemidef := by
  rw [mixSymmetrization_def]
  exact ((posSemidef_abs _).add (posSemidef_abs _)).add (posSemidef_abs _)

/-- `Papers.arxiv_2610_21445.mixSymmetrization A B C` is always Hermitian. -/
theorem isHermitian_mixSymmetrization (A B C : Matrix n n ℂ) :
    (mixSymmetrization A B C).IsHermitian :=
  (posSemidef_mixSymmetrization A B C).isHermitian

/-- Loewner dominance of the first-middle modulus: `CFC.abs (A - B) ≤ mixSymmetrization A B C`. -/
theorem abs_sub_le_mixSymmetrization_left_mid (A B C : Matrix n n ℂ) :
    CFC.abs (A - B) ≤ mixSymmetrization A B C := by
  rw [mixSymmetrization_def, add_assoc]
  exact le_add_of_nonneg_right ((posSemidef_abs (B - C)).add (posSemidef_abs (C - A))).nonneg

/-- Loewner dominance of the middle-right modulus: `CFC.abs (B - C) ≤ mixSymmetrization A B C`. -/
theorem abs_sub_le_mixSymmetrization_mid_right (A B C : Matrix n n ℂ) :
    CFC.abs (B - C) ≤ mixSymmetrization A B C := by
  rw [mixSymmetrization_def, Matrix.le_iff]
  have hdiff :
      CFC.abs (A - B) + CFC.abs (B - C) + CFC.abs (C - A) - CFC.abs (B - C) =
        CFC.abs (A - B) + CFC.abs (C - A) := by abel
  rw [hdiff]
  exact (posSemidef_abs (A - B)).add (posSemidef_abs (C - A))

/-- Loewner dominance of the right-left modulus: `CFC.abs (C - A) ≤ mixSymmetrization A B C`. -/
theorem abs_sub_le_mixSymmetrization_right_left (A B C : Matrix n n ℂ) :
    CFC.abs (C - A) ≤ mixSymmetrization A B C := by
  rw [mixSymmetrization_def]
  exact le_add_of_nonneg_left ((posSemidef_abs (A - B)).add (posSemidef_abs (B - C))).nonneg

/-- Symmetry of `mixSymmetrization` under swapping the first two arguments. -/
theorem mixSymmetrization_perm_left_mid (A B C : Matrix n n ℂ) :
    mixSymmetrization A B C = mixSymmetrization B A C := by
  rw [mixSymmetrization_def, mixSymmetrization_def]
  rw [← neg_sub A B, CFC.abs_neg, ← neg_sub C A, CFC.abs_neg, ← neg_sub B C, CFC.abs_neg]
  abel

/-- Symmetry of `mixSymmetrization` under swapping the last two arguments. -/
theorem mixSymmetrization_perm_mid_right (A B C : Matrix n n ℂ) :
    mixSymmetrization A B C = mixSymmetrization A C B := by
  rw [mixSymmetrization_def, mixSymmetrization_def]
  rw [← neg_sub C A, CFC.abs_neg, ← neg_sub B C, CFC.abs_neg, ← neg_sub A B, CFC.abs_neg]
  abel

/-- Full permutation invariance of `mixSymmetrization` under `Equiv.Perm (Fin 3)`. -/
theorem mixSymmetrization_perm (X : Fin 3 → Matrix n n ℂ) (σ : Equiv.Perm (Fin 3)) :
    mixSymmetrization (X (σ 0)) (X (σ 1)) (X (σ 2)) =
      mixSymmetrization (X 0) (X 1) (X 2) :=
  perm_fin_three_eq (F := mixSymmetrization) (P := fun _ ↦ True)
    (fun {_ _ _} _ _ ↦ mixSymmetrization_perm_left_mid _ _ _)
    (fun {_ _ _} ↦ mixSymmetrization_perm_mid_right _ _ _)
    (fun _ ↦ trivial) σ

/-- The three-matrix mixing operator
`\Phi_{\mathrm{mix}}(A, B, C) = A + \mathrm{Re}[(B - A) D^\dagger |C - A| +
(C - A) D^\dagger |B - A|]`, where `D = mixSymmetrization A B C`. -/
def mixingOp (A B C : Matrix n n ℂ) : Matrix n n ℂ :=
  A + hermitianPart
    ((B - A) * (mixSymmetrization A B C).hermitianPseudoInverse * CFC.abs (C - A) +
      (C - A) * (mixSymmetrization A B C).hermitianPseudoInverse * CFC.abs (B - A))

/-- Definitional expansion of `Papers.arxiv_2610_21445.mixingOp`. -/
theorem mixingOp_def (A B C : Matrix n n ℂ) :
    mixingOp A B C = A + hermitianPart
      ((B - A) * (mixSymmetrization A B C).hermitianPseudoInverse * CFC.abs (C - A) +
        (C - A) * (mixSymmetrization A B C).hermitianPseudoInverse * CFC.abs (B - A)) := rfl

/-- `Papers.arxiv_2610_21445.mixingOp A B C` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_mixingOp {A : Matrix n n ℂ} (hA : A.IsHermitian) (B C : Matrix n n ℂ) :
    (mixingOp A B C).IsHermitian := by
  rw [mixingOp_def]
  exact hA.add (isHermitian_hermitianPart _)

/-- Self-idempotence of `Papers.arxiv_2610_21445.mixingOp`: `mixingOp A A A = A`. -/
theorem mixingOp_self (A : Matrix n n ℂ) : mixingOp A A A = A := by
  rw [mixingOp_def, sub_self, CFC.abs_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    hermitianPart_eq_of_isHermitian isHermitian_zero, add_zero]

/-- Symmetry of `Papers.arxiv_2610_21445.mixingOp` under swapping the last two arguments. -/
theorem mixingOp_perm_mid_right (A B C : Matrix n n ℂ) :
    mixingOp A B C = mixingOp A C B := by
  rw [mixingOp_def, mixingOp_def, mixSymmetrization_perm_mid_right A B C]
  congr 2
  exact add_comm _ _

/-- Symmetry of `mixingOp` under swapping the first two arguments when both are
Hermitian. -/
theorem mixingOp_perm_left_mid {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : Matrix n n ℂ) :
    mixingOp A B C = mixingOp B A C := by
  let D : Matrix n n ℂ := mixSymmetrization A B C
  have hD_psd : D.PosSemidef := posSemidef_mixSymmetrization A B C
  have hD_sym : mixSymmetrization B A C = D :=
    (mixSymmetrization_perm_left_mid A B C).symm
  have h_abs_BA : CFC.abs (B - A) = CFC.abs (A - B) := by
    rw [← neg_sub A B, CFC.abs_neg]
  have h_abs_CB : CFC.abs (C - B) = CFC.abs (B - C) := by
    rw [← neg_sub B C, CFC.abs_neg]
  have h_sub_inner :
      ((B - A) * D.hermitianPseudoInverse * CFC.abs (C - A) +
          (C - A) * D.hermitianPseudoInverse * CFC.abs (B - A)) -
        ((A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) +
          (C - B) * D.hermitianPseudoInverse * CFC.abs (A - B)) =
        (B - A) * D.hermitianPseudoInverse * D := by
    have hD_eq : CFC.abs (C - A) + CFC.abs (C - B) + CFC.abs (A - B) = D := by
      rw [h_abs_CB, show D = mixSymmetrization A B C from rfl, mixSymmetrization_def]
      abel
    calc ((B - A) * D.hermitianPseudoInverse * CFC.abs (C - A) +
            (C - A) * D.hermitianPseudoInverse * CFC.abs (B - A)) -
          ((A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) +
            (C - B) * D.hermitianPseudoInverse * CFC.abs (A - B))
        = (B - A) * D.hermitianPseudoInverse * (CFC.abs (C - A) + CFC.abs (C - B)) +
            ((C - A) - (C - B)) * D.hermitianPseudoInverse * CFC.abs (A - B) := by
          rw [h_abs_BA, show A - B = -(B - A) from (neg_sub B A).symm]
          simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.sub_mul]
          abel
      _ = (B - A) * D.hermitianPseudoInverse *
            (CFC.abs (C - A) + CFC.abs (C - B) + CFC.abs (A - B)) := by
          rw [show (C - A) - (C - B) = B - A from by abel, ← Matrix.mul_add]
      _ = (B - A) * D.hermitianPseudoInverse * D := by rw [hD_eq]
  have h_abs_le : CFC.abs (B - A) ≤ D := by
    rw [h_abs_BA]
    exact abs_sub_le_mixSymmetrization_left_mid A B C
  have h_proj : (B - A) * D.hermitianPseudoInverse * D = B - A := by
    rw [Matrix.mul_assoc, PosSemidef.hermitianPseudoInverse_mul_self hD_psd]
    exact eq_mul_hermitianRangeProj_of_abs_le (hB.sub hA) hD_psd h_abs_le
  have hdiff : mixingOp A B C - mixingOp B A C = 0 := by
    rw [mixingOp_def, mixingOp_def, hD_sym]
    calc (A + hermitianPart ((B - A) * D.hermitianPseudoInverse * CFC.abs (C - A) +
            (C - A) * D.hermitianPseudoInverse * CFC.abs (B - A))) -
          (B + hermitianPart ((A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) +
            (C - B) * D.hermitianPseudoInverse * CFC.abs (A - B)))
        = (A - B) + hermitianPart (
            ((B - A) * D.hermitianPseudoInverse * CFC.abs (C - A) +
              (C - A) * D.hermitianPseudoInverse * CFC.abs (B - A)) -
            ((A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) +
              (C - B) * D.hermitianPseudoInverse * CFC.abs (A - B))) := by
          rw [hermitianPart_sub]
          abel
      _ = (A - B) + hermitianPart (B - A) := by rw [h_sub_inner, h_proj]
      _ = (A - B) + (B - A) := by rw [hermitianPart_eq_of_isHermitian (hB.sub hA)]
      _ = 0 := by abel
  exact sub_eq_zero.mp hdiff

/-- Full permutation invariance of `Papers.arxiv_2610_21445.mixingOp` for Hermitian matrices under
`Equiv.Perm (Fin 3)`. -/
theorem mixingOp_perm {X : Fin 3 → Matrix n n ℂ} (hX : ∀ i, (X i).IsHermitian)
    (σ : Equiv.Perm (Fin 3)) :
    mixingOp (X (σ 0)) (X (σ 1)) (X (σ 2)) = mixingOp (X 0) (X 1) (X 2) :=
  perm_fin_three_eq (F := mixingOp) (P := Matrix.IsHermitian)
    (fun hA hB ↦ mixingOp_perm_left_mid hA hB _)
    (fun {_ _ _} ↦ mixingOp_perm_mid_right _ _ _)
    hX σ

end MixingOperator

/-! ### Mixing Factor and Schatten Norm Bounds -/

section MixingFactor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The factorization factor `V_{B,C}(A)` for the mixing operator:
`(1 / 2) • ((A - B) * D⁺ * |C - B|^{1/2} + |A - B| * D⁺ * |C - B|^{1/2} * sgn(C - B))`,
where `D = mixSymmetrization A B C`. -/
def mixingFactor (B C A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) •
    ((A - B) * (mixSymmetrization A B C).hermitianPseudoInverse * CFC.sqrt (CFC.abs (C - B)) +
      CFC.abs (A - B) * (mixSymmetrization A B C).hermitianPseudoInverse *
        CFC.sqrt (CFC.abs (C - B)) * matSign (C - B))

/-- Definitional expansion of `Papers.arxiv_2610_21445.mixingFactor`. -/
theorem mixingFactor_def (B C A : Matrix n n ℂ) :
    mixingFactor B C A = (1 / 2 : ℂ) •
      ((A - B) * (mixSymmetrization A B C).hermitianPseudoInverse * CFC.sqrt (CFC.abs (C - B)) +
        CFC.abs (A - B) * (mixSymmetrization A B C).hermitianPseudoInverse *
          CFC.sqrt (CFC.abs (C - B)) * matSign (C - B)) := rfl

/-- Additive factorization of `Papers.arxiv_2610_21445.mixingOp` around `B`:
`mixingOp A B C = B + V * |C - B|^{1/2} + |C - B|^{1/2} * Vᴴ`, where `V = mixingFactor B C A`. -/
theorem mixingOp_eq_add_factor {A B C : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    mixingOp A B C =
      B + mixingFactor B C A * CFC.sqrt (CFC.abs (C - B)) +
        CFC.sqrt (CFC.abs (C - B)) * (mixingFactor B C A)ᴴ := by
  let D : Matrix n n ℂ := mixSymmetrization A B C
  let R : Matrix n n ℂ := CFC.sqrt (CFC.abs (C - B))
  let T : Matrix n n ℂ :=
    (A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) +
      CFC.abs (A - B) * D.hermitianPseudoInverse * (C - B)
  have hR_herm : R.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.abs (C - B)))).isHermitian
  have hVR : mixingFactor B C A * R = (1 / 2 : ℂ) • T := by
    rw [mixingFactor_def, Matrix.smul_mul, Matrix.add_mul]
    have h1 : (A - B) * D.hermitianPseudoInverse * R * R =
        (A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) := by
      simp only [Matrix.mul_assoc]
      rw [CFC.sqrt_mul_sqrt_self (CFC.abs (C - B)) (CFC.abs_nonneg (C - B))]
    have h2 : CFC.abs (A - B) * D.hermitianPseudoInverse * R * matSign (C - B) * R =
        CFC.abs (A - B) * D.hermitianPseudoInverse * (C - B) := by
      calc CFC.abs (A - B) * D.hermitianPseudoInverse * R * matSign (C - B) * R
          = CFC.abs (A - B) * D.hermitianPseudoInverse * (R * matSign (C - B) * R) := by
            simp only [Matrix.mul_assoc]
        _ = CFC.abs (A - B) * D.hermitianPseudoInverse * (C - B) := by
            rw [cfc_sqrt_abs_mul_matSign_mul_cfc_sqrt_abs (hC.sub hB)]
    rw [h1, h2]
  have h_sum_eq_hp : mixingFactor B C A * R + R * (mixingFactor B C A)ᴴ = hermitianPart T := by
    have h_conj : R * (mixingFactor B C A)ᴴ = (mixingFactor B C A * R)ᴴ := by
      rw [conjTranspose_mul, hR_herm.eq]
    rw [h_conj, hVR, conjTranspose_smul, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num,
      ← smul_add, hermitianPart_def]
  have hT_hp : hermitianPart T =
      hermitianPart ((A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) +
        (C - B) * D.hermitianPseudoInverse * CFC.abs (A - B)) := by
    have h_conj_term :
        ((C - B) * D.hermitianPseudoInverse * CFC.abs (A - B))ᴴ =
          CFC.abs (A - B) * D.hermitianPseudoInverse * (C - B) := by
      simp only [conjTranspose_mul, (isHermitian_abs (A - B)).eq,
        (isHermitian_hermitianPseudoInverse D).eq, (hC.sub hB).eq, Matrix.mul_assoc]
    rw [show T = (A - B) * D.hermitianPseudoInverse * CFC.abs (C - B) +
        ((C - B) * D.hermitianPseudoInverse * CFC.abs (A - B))ᴴ by rw [h_conj_term]]
    rw [hermitianPart_add, hermitianPart_add, hermitianPart_conjTranspose]
  rw [mixingOp_perm_left_mid hA hB C, mixingOp_def, mixSymmetrization_perm_left_mid B A C]
  rw [add_assoc, h_sum_eq_hp, hT_hp]

/-- Hilbert–Schmidt bound for `mixingFactor`: when `A` and `B` are Hermitian,
`schattenNorm 2 (mixingFactor B C A) ≤ (1 / 2) * √(schattenNorm 1 (A - B))`. -/
theorem schattenNorm_two_mixingFactor_le {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (C : Matrix n n ℂ) :
    schattenNorm 2 (mixingFactor B C A) ≤ (1 / 2) * √(schattenNorm 1 (A - B)) := by
  open scoped Matrix.Norms.L2Operator in
  let S : Matrix n n ℂ := CFC.abs (A - B)
  let T : Matrix n n ℂ := CFC.abs (C - B)
  let D : Matrix n n ℂ := mixSymmetrization A B C
  have hS_psd : S.PosSemidef := posSemidef_abs (A - B)
  have hT_psd : T.PosSemidef := posSemidef_abs (C - B)
  have hD_psd : D.PosSemidef := posSemidef_mixSymmetrization A B C
  have hSTD : S + T ≤ D := by
    have hT_eq : T = CFC.abs (B - C) := by
      simp only [T]
      rw [← neg_sub B C, CFC.abs_neg]
    rw [hT_eq, show D = mixSymmetrization A B C from rfl, mixSymmetrization_def]
    exact le_add_of_nonneg_right (posSemidef_abs (C - A)).nonneg
  have hcross : ‖CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T‖ ≤ 1 / 2 :=
    l2_opNorm_cfc_sqrt_mul_hermitianPseudoInverse_mul_cfc_sqrt_le_half hS_psd hT_psd hD_psd hSTD
  have hS_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
  have hterm1 : schattenNorm 2 ((A - B) * D.hermitianPseudoInverse * CFC.sqrt T) ≤
      (1 / 2) * √(schattenNorm 1 (A - B)) := by
    have hfac : (A - B) * D.hermitianPseudoInverse * CFC.sqrt T =
        (matSign (A - B) * CFC.sqrt S) * (CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T) := by
      calc (A - B) * D.hermitianPseudoInverse * CFC.sqrt T
          = (matSign (A - B) * S) * D.hermitianPseudoInverse * CFC.sqrt T := by
            rw [matSign_mul_abs (hA.sub hB)]
        _ = (matSign (A - B) * (CFC.sqrt S * CFC.sqrt S)) *
              D.hermitianPseudoInverse * CFC.sqrt T := by
            rw [hS_sq]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hfac]
    calc schattenNorm 2
            ((matSign (A - B) * CFC.sqrt S) *
              (CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T))
        ≤ schattenNorm 2 (matSign (A - B) * CFC.sqrt S) *
            ‖CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T‖ :=
          schattenNorm_mul_le_mul_l2_opNorm zero_lt_two _ _
      _ ≤ (‖matSign (A - B)‖ * schattenNorm 2 (CFC.sqrt S)) * (1 / 2) :=
          mul_le_mul (schattenNorm_mul_le_l2_opNorm_mul zero_lt_two _ _) hcross
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (schattenNorm_nonneg 2 _))
      _ ≤ (1 * √(schattenNorm 1 (A - B))) * (1 / 2) := by
          rw [schattenNorm_two_cfc_sqrt_abs (A - B)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (l2_opNorm_matSign_le_one (A - B)) (Real.sqrt_nonneg _))
            (by norm_num)
      _ = (1 / 2) * √(schattenNorm 1 (A - B)) := by ring
  have hterm2 : schattenNorm 2 (S * D.hermitianPseudoInverse * CFC.sqrt T * matSign (C - B)) ≤
      (1 / 2) * √(schattenNorm 1 (A - B)) := by
    have hfac : S * D.hermitianPseudoInverse * CFC.sqrt T =
        CFC.sqrt S * (CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T) := by
      conv_lhs => rw [← hS_sq]
      simp only [Matrix.mul_assoc]
    calc schattenNorm 2 (S * D.hermitianPseudoInverse * CFC.sqrt T * matSign (C - B))
        ≤ schattenNorm 2 (S * D.hermitianPseudoInverse * CFC.sqrt T) * ‖matSign (C - B)‖ :=
          schattenNorm_mul_le_mul_l2_opNorm zero_lt_two _ _
      _ ≤ (schattenNorm 2 (CFC.sqrt S) *
            ‖CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T‖) * 1 := by
          rw [hfac]
          exact mul_le_mul (schattenNorm_mul_le_mul_l2_opNorm zero_lt_two _ _)
            (l2_opNorm_matSign_le_one (C - B)) (norm_nonneg _)
            (mul_nonneg (schattenNorm_nonneg 2 _) (norm_nonneg _))
      _ ≤ (√(schattenNorm 1 (A - B)) * (1 / 2)) * 1 := by
          rw [schattenNorm_two_cfc_sqrt_abs (A - B)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcross (Real.sqrt_nonneg _)) zero_le_one
      _ = (1 / 2) * √(schattenNorm 1 (A - B)) := by ring
  rw [mixingFactor_def, schattenNorm_smul zero_lt_two]
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [h12]
  have hadd := schattenNorm_add_le (one_le_two)
    ((A - B) * D.hermitianPseudoInverse * CFC.sqrt T)
    (S * D.hermitianPseudoInverse * CFC.sqrt T * matSign (C - B))
  calc (1 / 2 : ℝ) * schattenNorm 2
          ((A - B) * D.hermitianPseudoInverse * CFC.sqrt T +
            S * D.hermitianPseudoInverse * CFC.sqrt T * matSign (C - B))
      ≤ (1 / 2 : ℝ) * (schattenNorm 2 ((A - B) * D.hermitianPseudoInverse * CFC.sqrt T) +
          schattenNorm 2 (S * D.hermitianPseudoInverse * CFC.sqrt T * matSign (C - B))) :=
        mul_le_mul_of_nonneg_left hadd (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((1 / 2) * √(schattenNorm 1 (A - B)) +
          (1 / 2) * √(schattenNorm 1 (A - B))) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
    _ = (1 / 2) * √(schattenNorm 1 (A - B)) := by ring

/-- Trace-norm bound for the deviation of `mixingOp` from its middle argument:
when `A`, `B`, `C` are Hermitian,
`schattenNorm 1 (mixingOp A B C - B) ≤ √(schattenNorm 1 (A - B) * schattenNorm 1 (C - B))`. -/
theorem schattenNorm_one_mixingOp_sub_le {A B C : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    schattenNorm 1 (mixingOp A B C - B) ≤
      √(schattenNorm 1 (A - B) * schattenNorm 1 (C - B)) := by
  let V : Matrix n n ℂ := mixingFactor B C A
  let R : Matrix n n ℂ := CFC.sqrt (CFC.abs (C - B))
  have hR_herm : R.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.abs (C - B)))).isHermitian
  have hsub : mixingOp A B C - B = V * R + (V * R)ᴴ := by
    rw [mixingOp_eq_add_factor hA hB hC]
    have hconj : (V * R)ᴴ = R * Vᴴ := by rw [conjTranspose_mul, hR_herm.eq]
    rw [hconj]
    abel
  rw [hsub]
  calc schattenNorm 1 (V * R + (V * R)ᴴ)
      ≤ schattenNorm 1 (V * R) + schattenNorm 1 (V * R)ᴴ :=
        schattenNorm_add_le le_rfl (V * R) (V * R)ᴴ
    _ = 2 * schattenNorm 1 (V * R) := by
        rw [schattenNorm_conjTranspose zero_lt_one, two_mul]
    _ ≤ 2 * (schattenNorm 2 V * schattenNorm 2 R) :=
        mul_le_mul_of_nonneg_left (schattenNorm_one_mul_le_two V R) (by norm_num)
    _ ≤ 2 * (((1 / 2) * √(schattenNorm 1 (A - B))) * √(schattenNorm 1 (C - B))) := by
        rw [schattenNorm_two_cfc_sqrt_abs (C - B)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (schattenNorm_two_mixingFactor_le hA hB C)
            (Real.sqrt_nonneg _)) (by norm_num)
    _ = √(schattenNorm 1 (A - B)) * √(schattenNorm 1 (C - B)) := by ring
    _ = √(schattenNorm 1 (A - B) * schattenNorm 1 (C - B)) :=
        (Real.sqrt_mul (schattenNorm_nonneg 1 (A - B)) _).symm

/-- Coincidence identity for `mixingOp` when the last two Hermitian arguments agree:
`mixingOp A B B = B`. -/
theorem mixingOp_eq_right_of_eq {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    mixingOp A B B = B := by
  have hle : schattenNorm 1 (mixingOp A B B - B) ≤ 0 := by
    simpa [sub_self, schattenNorm_zero zero_lt_one] using
      schattenNorm_one_mixingOp_sub_le hA hB hB
  have hzero : schattenNorm 1 (mixingOp A B B - B) = 0 :=
    le_antisymm hle (schattenNorm_nonneg 1 _)
  exact sub_eq_zero.mp ((schattenNorm_eq_zero_iff zero_lt_one).mp hzero)

end MixingFactor

/-! ### Non-Vacuity Sanity Checks on `Fin 2` -/

section Witnesses

section CrossWitness

open scoped Matrix.Norms.L2Operator

/-- Non-vacuity witness on `Fin 2` for the cross-term operator norm estimate: non-commuting
nonzero positive-semidefinite matrices `S, T, D` (`S * T ≠ T * S`, `S + T ≤ D`) satisfying
`‖CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T‖ ≤ 1 / 2`. -/
theorem exists_noncommuting_cross_estimate_fin_two :
    ∃ S T D : Matrix (Fin 2) (Fin 2) ℂ,
      S.PosSemidef ∧ T.PosSemidef ∧ D.PosSemidef ∧ S ≠ 0 ∧ T ≠ 0 ∧
        S * T ≠ T * S ∧ S + T ≤ D ∧
        ‖CFC.sqrt S * D.hermitianPseudoInverse * CFC.sqrt T‖ ≤ 1 / 2 := by
  let U₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let S : Matrix (Fin 2) (Fin 2) ℂ := U₁ᴴ * U₁
  let T : Matrix (Fin 2) (Fin 2) ℂ := U₂ᴴ * U₂
  let D : Matrix (Fin 2) (Fin 2) ℂ := S + T
  have hS : S.PosSemidef := posSemidef_conjTranspose_mul_self U₁
  have hT : T.PosSemidef := posSemidef_conjTranspose_mul_self U₂
  have hD : D.PosSemidef := hS.add hT
  have hS_ne : S ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [S, U₁, Matrix.mul_apply] at h00
  have hT_ne : T ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [T, U₂, Matrix.mul_apply] at h00
  have hnc : S * T ≠ T * S := fun h ↦ by
    have h1 : ((S * T) 0 1).re = 1 := by
      simp [S, T, U₁, U₂, Matrix.mul_apply]
    have h2 : ((T * S) 0 1).re = 0 := by
      simp [S, T, U₁, U₂, Matrix.mul_apply]
    linarith [congrArg Complex.re (congrFun (congrFun h 0) 1)]
  exact ⟨S, T, D, hS, hT, hD, hS_ne, hT_ne, hnc, le_rfl,
    l2_opNorm_cfc_sqrt_mul_hermitianPseudoInverse_mul_cfc_sqrt_le_half hS hT hD le_rfl⟩

end CrossWitness

/-- Non-vacuity witness on `Fin 2` for `Papers.arxiv_2610_21445.mixingOp` and
`Papers.arxiv_2610_21445.mixingFactor`: three pairwise distinct, non-commuting Hermitian matrices
`A, B, C` (`A * B ≠ B * A`, `B * C ≠ C * B`) satisfying permutation symmetry, the additive
factorization, the Hilbert–Schmidt bound, and the trace-norm estimate, with strictly positive
norms `‖A - B‖₁ > 0` and `‖C - B‖₁ > 0`. -/
theorem exists_noncommuting_mixingOp_fin_two :
    ∃ A B C : Matrix (Fin 2) (Fin 2) ℂ,
      A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧
        A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ A * B ≠ B * A ∧ B * C ≠ C * B ∧
        mixingOp A B C = mixingOp B A C ∧
        mixingOp A B C = mixingOp A C B ∧
        mixingOp A B C =
          B + mixingFactor B C A * CFC.sqrt (CFC.abs (C - B)) +
            CFC.sqrt (CFC.abs (C - B)) * (mixingFactor B C A)ᴴ ∧
        schattenNorm 2 (mixingFactor B C A) ≤ (1 / 2) * √(schattenNorm 1 (A - B)) ∧
        schattenNorm 1 (mixingOp A B C - B) ≤
          √(schattenNorm 1 (A - B) * schattenNorm 1 (C - B)) ∧
        0 < schattenNorm 1 (A - B) ∧ 0 < schattenNorm 1 (C - B) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 0 else 1
  let C : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I
  have hA : A.IsHermitian := by
    rw [isHermitian_diagonal_iff]
    intro i
    fin_cases i <;> simp [isSelfAdjoint_iff]
  have hB : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hC : C.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hAB_ne : A ≠ B := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B] at h00
  have hBC_ne : B ≠ C := fun h ↦ by
    have h1 : (B 0 1).im = 0 := by simp [B]
    have h2 : (C 0 1).im = -1 := by simp [C]
    linarith [congrArg Complex.im (congrFun (congrFun h 0) 1)]
  have hAC_ne : A ≠ C := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, C] at h00
  have hAB_nc : A * B ≠ B * A := fun h ↦ by
    have h1 : ((A * B) 0 1).re = 1 := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : ((B * A) 0 1).re = -1 := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    linarith [congrArg Complex.re (congrFun (congrFun h 0) 1)]
  have hBC_nc : B * C ≠ C * B := fun h ↦ by
    have h1 : ((B * C) 0 0).im = 1 := by
      simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : ((C * B) 0 0).im = -1 := by
      simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
    linarith [congrArg Complex.im (congrFun (congrFun h 0) 0)]
  have hnorm_AB_pos : 0 < schattenNorm 1 (A - B) := by
    refine lt_of_le_of_ne (schattenNorm_nonneg 1 _) ?_
    intro h0
    exact hAB_ne (sub_eq_zero.mp ((schattenNorm_eq_zero_iff zero_lt_one).mp h0.symm))
  have hnorm_CB_pos : 0 < schattenNorm 1 (C - B) := by
    refine lt_of_le_of_ne (schattenNorm_nonneg 1 _) ?_
    intro h0
    exact hBC_ne (sub_eq_zero.mp ((schattenNorm_eq_zero_iff zero_lt_one).mp h0.symm)).symm
  exact ⟨A, B, C, hA, hB, hC, hAB_ne, hBC_ne, hAC_ne, hAB_nc, hBC_nc,
    mixingOp_perm_left_mid hA hB C, mixingOp_perm_mid_right A B C,
    mixingOp_eq_add_factor hA hB hC, schattenNorm_two_mixingFactor_le hA hB C,
    schattenNorm_one_mixingOp_sub_le hA hB hC, hnorm_AB_pos, hnorm_CB_pos⟩

end Witnesses

end Papers.arxiv_2610_21445
