module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2609_08066.BlockLocal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Lanczos Symmetrization, Orthogonal Range Projectors, and Coupling Bounds

Formalizes orthogonal range projectors via the Moore–Penrose pseudoinverse `Matrix.pinv`,
the rectangular spectral condition number, and all four bounds of Proposition
`\label{prop:symmetrisation}` from `arXiv:2609.08066` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.08066».orthProj`,
  `Papers.«arxiv-2609.08066».orthProj_transpose`,
  `Papers.«arxiv-2609.08066».orthProj_mul_self`,
  `Papers.«arxiv-2609.08066».orthProj_mul`,
  `Papers.«arxiv-2609.08066».transpose_mul_one_sub_orthProj`,
  `Papers.«arxiv-2609.08066».orthProj_toEuclideanLin_eq_starProjection`,
  `Papers.«arxiv-2609.08066».orthProj_mul_orthProj_of_range_le`,
  `Papers.«arxiv-2609.08066».orthProj_blockConcat_mul_orthProj`,
  `Papers.«arxiv-2609.08066».mul_pinv_eq_one_of_rank_eq_height`.
- `Papers.«arxiv-2609.08066».blockSymLocErr`,
  `Papers.«arxiv-2609.08066».rectCondNumber`,
  `Papers.«arxiv-2609.08066».block_symmetrisation_identity`,
  `Papers.«arxiv-2609.08066».block_symmetrisation_bound`,
  `Papers.«arxiv-2609.08066».block_symmetrisation_full_row_rank_recurrence`,
  `Papers.«arxiv-2609.08066».block_symmetrisation_unsymmetrized_bound`,
  `Papers.«arxiv-2609.08066».block_symmetrisation_reprojected_bound_of_orth`,
  `Papers.«arxiv-2609.08066».block_symmetrisation_reprojected_bound`,
  `Papers.«arxiv-2609.08066».block_symmetrisation_witness`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`), Section 6.2
  (`\label{prop:symmetrisation}`, `\label{eq:symmetrisation-recursion}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section OrthogonalProjectorsAndPinv

variable {m k : Type*} [Fintype m] [Fintype k]

/-- Canonical orthogonal projector `M * M.pinv` onto the column space of a real matrix `M`. -/
noncomputable def orthProj (M : Matrix m k ℝ) : Matrix m m ℝ :=
  M * M.pinv

/-- Definitional expansion of `orthProj`. -/
theorem orthProj_def (M : Matrix m k ℝ) : orthProj M = M * M.pinv := by rfl

/-- The orthogonal projector `orthProj M` is symmetric. -/
theorem orthProj_transpose (M : Matrix m k ℝ) : (orthProj M)ᵀ = orthProj M := by
  rw [orthProj_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_mul_pinv M).eq

/-- The orthogonal projector `orthProj M` is idempotent. -/
theorem orthProj_mul_self (M : Matrix m k ℝ) : orthProj M * orthProj M = orthProj M := by
  rw [orthProj_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- Left multiplication by `orthProj M` fixes `M`. -/
theorem orthProj_mul (M : Matrix m k ℝ) : orthProj M * M = M := by
  rw [orthProj_def, Matrix.mul_pinv_mul_self]

/-- `Mᵀ * (1 - orthProj M) = 0`. -/
theorem transpose_mul_one_sub_orthProj [DecidableEq m] (M : Matrix m k ℝ) :
    Mᵀ * (1 - orthProj M) = 0 := by
  have hleft : (1 - orthProj M) * M = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, orthProj_mul, sub_self]
  have htr := congrArg Matrix.transpose hleft
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, orthProj_transpose,
    Matrix.transpose_zero] at htr
  exact htr

/-- The column space of `orthProj M` equals the column space of `M`. -/
theorem range_orthProj_mulVecLin (M : Matrix m k ℝ) :
    LinearMap.range (orthProj M).mulVecLin = LinearMap.range M.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [orthProj_def, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range M.pinv.mulVecLin M.mulVecLin
  · rintro _ ⟨v, rfl⟩
    refine ⟨M *ᵥ v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, orthProj_mul]

/-- The Euclidean range of `(orthProj M).toEuclideanLin` equals `range M.toEuclideanLin`. -/
theorem range_orthProj_toEuclideanLin [DecidableEq m] [DecidableEq k] (M : Matrix m k ℝ) :
    LinearMap.range (orthProj M).toEuclideanLin = LinearMap.range M.toEuclideanLin := by
  ext y
  have h := SetLike.ext_iff.mp (range_orthProj_mulVecLin M) y.ofLp
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply] at h ⊢
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := h.mp ⟨x.ofLp, congrArg WithLp.ofLp hx⟩
    exact ⟨WithLp.toLp 2 w, WithLp.ofLp_injective 2 hw⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := h.mpr ⟨x.ofLp, congrArg WithLp.ofLp hx⟩
    exact ⟨WithLp.toLp 2 w, WithLp.ofLp_injective 2 hw⟩

/-- `(orthProj M).toEuclideanLin` is the orthogonal projection onto `range M.toEuclideanLin`. -/
theorem orthProj_toEuclideanLin_eq_starProjection [DecidableEq m] [DecidableEq k]
    (M : Matrix m k ℝ) :
    LinearMap.toContinuousLinearMap (orthProj M).toEuclideanLin =
      (LinearMap.range M.toEuclideanLin).starProjection := by
  classical
  let S := LinearMap.range M.toEuclideanLin
  have hS : ∀ x ∈ S, (orthProj M).toEuclideanLin x = x := by
    rintro _ ⟨v, rfl⟩
    apply WithLp.ofLp_injective 2
    change (orthProj M) *ᵥ (M *ᵥ v.ofLp) = M *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec, orthProj_mul]
  have hSorth : ∀ y ∈ Sᗮ, (orthProj M).toEuclideanLin y = 0 := fun y hy ↦ by
    have hMT : Mᵀ.toEuclideanLin y = 0 := by
      ext j
      have h0 : ⟪M.toEuclideanLin (EuclideanSpace.single j 1), y⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (⟨EuclideanSpace.single j 1, rfl⟩ : M.toEuclideanLin _ ∈ S) hy
      have hconj : Mᵀ = Mᴴ := Matrix.conjTranspose_eq_transpose_of_trivial M |>.symm
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        ← hconj] at h0
      simpa [EuclideanSpace.inner_single_left] using h0
    have hPT : orthProj M = M.pinvᵀ * Mᵀ := by
      rw [← orthProj_transpose, orthProj_def, Matrix.transpose_mul]
    apply WithLp.ofLp_injective 2
    change (orthProj M) *ᵥ y.ofLp = 0
    rw [hPT, ← Matrix.mulVec_mulVec]
    have hMT' : Mᵀ *ᵥ y.ofLp = 0 := congrArg WithLp.ofLp hMT
    rw [hMT', Matrix.mulVec_zero]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (orthProj M).toEuclideanLin x = S.starProjection x
  conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := S) x]
  rw [map_add, hS _ (S.starProjection_apply_mem x), hSorth _ (Sᗮ.starProjection_apply_mem x),
    add_zero]

/-- If `range M₁.mulVecLin ≤ range M₂.mulVecLin`, then `orthProj M₂` and `orthProj M₁` absorb:
`orthProj M₂ * orthProj M₁ = orthProj M₁` and `orthProj M₁ * orthProj M₂ = orthProj M₁`. -/
theorem orthProj_mul_orthProj_of_range_le {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    {M₁ : Matrix m k₁ ℝ} {M₂ : Matrix m k₂ ℝ}
    (hsub : LinearMap.range M₁.mulVecLin ≤ LinearMap.range M₂.mulVecLin) :
    orthProj M₂ * orthProj M₁ = orthProj M₁ ∧ orthProj M₁ * orthProj M₂ = orthProj M₁ := by
  classical
  have hcol : ∀ j : k₁, ∃ v : k₂ → ℝ, M₂ *ᵥ v = fun i ↦ M₁ i j := fun j ↦ by
    have hmem : M₁ *ᵥ (Pi.single j 1) ∈ LinearMap.range M₂.mulVecLin :=
      hsub ⟨Pi.single j 1, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, hv.trans ?_⟩
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  choose v hv using hcol
  let K : Matrix k₂ k₁ ℝ := Matrix.of fun l j ↦ v j l
  have hMK : M₂ * K = M₁ := by
    ext i j
    change (M₂ *ᵥ v j) i = M₁ i j
    rw [hv j]
  have hleft : orthProj M₂ * orthProj M₁ = orthProj M₁ := by
    rw [orthProj_def M₁, ← Matrix.mul_assoc, ← hMK, ← Matrix.mul_assoc, orthProj_mul]
  have hright : orthProj M₁ * orthProj M₂ = orthProj M₁ := by
    have htr := congrArg Matrix.transpose hleft
    rw [Matrix.transpose_mul, orthProj_transpose, orthProj_transpose] at htr
    exact htr
  exact ⟨hleft, hright⟩

/-- For a finite family of blocks `VBlocks j`, the orthogonal projector onto the concatenated matrix
`[V_0 ... V_k]` absorbs `orthProj (VBlocks j)` on both sides. -/
theorem orthProj_blockConcat_mul_orthProj {n c : ℕ} {r : Fin c → ℕ}
    (VBlocks : ∀ j : Fin c, Matrix (Fin n) (Fin (r j)) ℝ) (j : Fin c) :
    let VAll : Matrix (Fin n) ((l : Fin c) × Fin (r l)) ℝ :=
      Matrix.of fun a p ↦ VBlocks p.1 a p.2
    LinearMap.range (VBlocks j).mulVecLin ≤ LinearMap.range VAll.mulVecLin ∧
      orthProj VAll * orthProj (VBlocks j) = orthProj (VBlocks j) ∧
      orthProj (VBlocks j) * orthProj VAll = orthProj (VBlocks j) := by
  classical
  intro VAll
  have hsub : LinearMap.range (VBlocks j).mulVecLin ≤ LinearMap.range VAll.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun p ↦ if h : p.1 = j then v (h ▸ p.2) else 0, ?_⟩
    ext a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, VAll, Matrix.of_apply]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceDIte]
    · intro l _ hlj
      simp [hlj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  exact ⟨hsub, orthProj_mul_orthProj_of_range_le hsub⟩

/-- A matrix `B : Matrix (Fin m) (Fin k) ℝ` with full row rank `B.rank = m` satisfies
`B * B.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank_eq_height {m' k' : ℕ} {B : Matrix (Fin m') (Fin k') ℝ}
    (hB : B.rank = m') : B * B.pinv = 1 := by
  have hcard : B.rank = Fintype.card (Fin m') := by simpa using hB
  have hU : IsUnit (B * Bᴴ) := (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card B).mpr hcard
  have hinj : Function.Injective B.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mp hU
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact (B * Bᴴ).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hU)

end OrthogonalProjectorsAndPinv

section SymmetrisationDefs

/-- Local error bound `ε_i^{loc} = ‖V_i‖_2 (‖E_i^Y‖_2 + ‖E_i^{upd}‖_2 + ‖E_i^{qr}‖_2) +
‖E_i^{proj}‖_2 + ‖E_i^{sym}‖_2` in the symmetrization adjacent-product recursion. -/
noncomputable def blockSymLocErr {n rCur : ℕ} (VCur EY EUpd EQr : Matrix (Fin n) (Fin rCur) ℝ)
    (EProj ESym : Matrix (Fin rCur) (Fin rCur) ℝ) : ℝ :=
  Matrix.spectralNorm VCur *
      (Matrix.spectralNorm EY + Matrix.spectralNorm EUpd + Matrix.spectralNorm EQr) +
    Matrix.spectralNorm EProj + Matrix.spectralNorm ESym

/-- Definitional expansion of `blockSymLocErr`. -/
theorem blockSymLocErr_def {n rCur : ℕ} (VCur EY EUpd EQr : Matrix (Fin n) (Fin rCur) ℝ)
    (EProj ESym : Matrix (Fin rCur) (Fin rCur) ℝ) :
    blockSymLocErr VCur EY EUpd EQr EProj ESym =
      Matrix.spectralNorm VCur *
          (Matrix.spectralNorm EY + Matrix.spectralNorm EUpd + Matrix.spectralNorm EQr) +
        Matrix.spectralNorm EProj + Matrix.spectralNorm ESym := by rfl

/-- Nonnegativity of `blockSymLocErr`. -/
theorem blockSymLocErr_nonneg {n rCur : ℕ} (VCur EY EUpd EQr : Matrix (Fin n) (Fin rCur) ℝ)
    (EProj ESym : Matrix (Fin rCur) (Fin rCur) ℝ) :
    0 ≤ blockSymLocErr VCur EY EUpd EQr EProj ESym := by
  rw [blockSymLocErr_def]
  positivity [Matrix.spectralNorm_nonneg VCur, Matrix.spectralNorm_nonneg EY,
    Matrix.spectralNorm_nonneg EUpd, Matrix.spectralNorm_nonneg EQr,
    Matrix.spectralNorm_nonneg EProj, Matrix.spectralNorm_nonneg ESym]

/-- Rectangular spectral condition number `κ_2(B) = ‖B‖_2 ‖B^\dagger‖_2`. -/
noncomputable def rectCondNumber {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (B : Matrix m k ℝ) : ℝ :=
  Matrix.spectralNorm B * Matrix.spectralNorm B.pinv

/-- Definitional expansion of `rectCondNumber`. -/
theorem rectCondNumber_def {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (B : Matrix m k ℝ) :
    rectCondNumber B = Matrix.spectralNorm B * Matrix.spectralNorm B.pinv := by rfl

/-- Nonnegativity of `rectCondNumber`. -/
theorem rectCondNumber_nonneg {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] (B : Matrix m k ℝ) :
    0 ≤ rectCondNumber B :=
  mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)

/-- The rectangular condition number of the zero matrix vanishes. -/
@[simp, grind =] theorem rectCondNumber_zero {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] :
    rectCondNumber (0 : Matrix m k ℝ) = 0 := by
  simp [rectCondNumber_def]

end SymmetrisationDefs

section SymmetrisationProposition

variable {n rPrev rCur rNext : ℕ}

/-- Exact algebraic identity for `V_iᵀ V_{i+1} B_{i+1}` when `A` is symmetric and `A_i` is formed
by symmetrizing `Â_i = V_iᵀ Y_i + E_i^{proj}`. -/
theorem block_symmetrisation_identity {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {VPrev : Matrix (Fin n) (Fin rPrev) ℝ} {BCur : Matrix (Fin rCur) (Fin rPrev) ℝ}
    {VCur Y R EY EUpd EQr : Matrix (Fin n) (Fin rCur) ℝ}
    {AHat ACur EProj ESym : Matrix (Fin rCur) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    (hY : Y = A * VCur - VPrev * BCurᵀ + EY)
    (hAHat : AHat = VCurᵀ * Y + EProj)
    (hACur : ACur = symPart AHat + ESym)
    (hR1 : R = Y - VCur * ACur + EUpd)
    (hR2 : R = VNext * BNext + EQr) :
    VCurᵀ * VNext * BNext =
      (1 / 2 : ℝ) • (BCur * (VPrevᵀ * VCur) - (VPrevᵀ * VCur)ᵀ * BCurᵀ) -
        (VCurᵀ * VCur - 1) * ACur +
        skewPart (VCurᵀ * EY) - symPart EProj - ESym + VCurᵀ * (EUpd - EQr) := by
  set X : Matrix (Fin rPrev) (Fin rCur) ℝ := VPrevᵀ * VCur
  have hVB_eq : VNext * BNext = Y - VCur * ACur + (EUpd - EQr) := by
    have hR12 : VNext * BNext + EQr = Y - VCur * ACur + EUpd := hR2.symm.trans hR1
    ext i j
    have hij := congrFun (congrFun hR12 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
    linarith
  have hVAV_sym : (VCurᵀ * A * VCur)ᵀ = VCurᵀ * A * VCur := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hXT_eq : Xᵀ * BCurᵀ = VCurᵀ * (VPrev * BCurᵀ) := by
    simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hAHat_exp : AHat =
      VCurᵀ * A * VCur - Xᵀ * BCurᵀ + VCurᵀ * EY + EProj := by
    rw [hAHat, hY, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc VCurᵀ A VCur, hXT_eq]
  have hsym_VAV : symPart (VCurᵀ * A * VCur) = VCurᵀ * A * VCur := by
    ext i j
    have hij := congrFun (congrFun hVAV_sym i) j
    simp only [symPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul] at hij ⊢
    linarith
  have hVY_sub_ACur : VCurᵀ * Y - ACur =
      (1 / 2 : ℝ) • (BCur * X - Xᵀ * BCurᵀ) + skewPart (VCurᵀ * EY) - symPart EProj - ESym := by
    ext i j
    have h1 := congrFun (congrFun hAHat_exp i) j
    have h2 := congrFun (congrFun hsym_VAV i) j
    have h3 := congrFun (congrFun hAHat i) j
    have h4 := congrFun (congrFun hACur i) j
    have h1' := congrFun (congrFun hAHat_exp j) i
    have htr1 : (BCur * X) i j = (Xᵀ * BCurᵀ) j i := by
      have h := congrFun (congrFun (show (Xᵀ * BCurᵀ)ᵀ = BCur * X by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]) i) j
      simpa [Matrix.transpose_apply] using h.symm
    simp only [Matrix.sub_apply, Matrix.add_apply, symPart_def, skewPart_def, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul] at h1 h2 h3 h4 h1' ⊢
    linarith
  calc VCurᵀ * VNext * BNext
      = VCurᵀ * (VNext * BNext) := Matrix.mul_assoc _ _ _
    _ = VCurᵀ * (Y - VCur * ACur + (EUpd - EQr)) := by rw [hVB_eq]
    _ = (VCurᵀ * Y - ACur) - (VCurᵀ * VCur - 1) * ACur + VCurᵀ * (EUpd - EQr) := by
          rw [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc VCurᵀ VCur ACur,
            Matrix.sub_mul, Matrix.one_mul]
          abel
    _ = (1 / 2 : ℝ) • (BCur * X - Xᵀ * BCurᵀ) - (VCurᵀ * VCur - 1) * ACur +
          skewPart (VCurᵀ * EY) - symPart EProj - ESym + VCurᵀ * (EUpd - EQr) := by
          rw [hVY_sub_ACur]
          abel

/-- Symmetrized adjacent-product bound (`\label{eq:symmetrisation-recursion}`):
under `‖V_iᵀ V_i - I‖_2 ≤ δ_i`,
`‖V_iᵀ V_{i+1} B_{i+1}‖_2 ≤ (1/2) ‖B_i X_i‖_2 + (1/2) ‖X_iᵀ B_iᵀ‖_2 + δ_i ‖A_i‖_2 + ε_i^{loc}
= ‖B_i X_i‖_2 + δ_i ‖A_i‖_2 + ε_i^{loc}` where `X_i = V_{i-1}ᵀ V_i`. -/
theorem block_symmetrisation_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {VPrev : Matrix (Fin n) (Fin rPrev) ℝ} {BCur : Matrix (Fin rCur) (Fin rPrev) ℝ}
    {VCur Y R EY EUpd EQr : Matrix (Fin n) (Fin rCur) ℝ}
    {AHat ACur EProj ESym : Matrix (Fin rCur) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    {delta : ℝ}
    (hδ : Matrix.spectralNorm (VCurᵀ * VCur - 1) ≤ delta)
    (hY : Y = A * VCur - VPrev * BCurᵀ + EY)
    (hAHat : AHat = VCurᵀ * Y + EProj)
    (hACur : ACur = symPart AHat + ESym)
    (hR1 : R = Y - VCur * ACur + EUpd)
    (hR2 : R = VNext * BNext + EQr) :
    let X := VPrevᵀ * VCur
    Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
      (1 / 2 : ℝ) * Matrix.spectralNorm (BCur * X) +
        (1 / 2 : ℝ) * Matrix.spectralNorm (Xᵀ * BCurᵀ) +
        delta * Matrix.spectralNorm ACur + blockSymLocErr VCur EY EUpd EQr EProj ESym ∧
      (1 / 2 : ℝ) * Matrix.spectralNorm (BCur * X) +
        (1 / 2 : ℝ) * Matrix.spectralNorm (Xᵀ * BCurᵀ) +
        delta * Matrix.spectralNorm ACur + blockSymLocErr VCur EY EUpd EQr EProj ESym =
      Matrix.spectralNorm (BCur * X) + delta * Matrix.spectralNorm ACur +
        blockSymLocErr VCur EY EUpd EQr EProj ESym := by
  intro X
  have htr_norm : Matrix.spectralNorm (Xᵀ * BCurᵀ) = Matrix.spectralNorm (BCur * X) := by
    rw [← Matrix.transpose_mul BCur X, Matrix.spectralNorm_transpose]
  have hid := block_symmetrisation_identity hA hY hAHat hACur hR1 hR2
  change VCurᵀ * VNext * BNext =
      (1 / 2 : ℝ) • (BCur * X - Xᵀ * BCurᵀ) - (VCurᵀ * VCur - 1) * ACur +
        skewPart (VCurᵀ * EY) - symPart EProj - ESym + VCurᵀ * (EUpd - EQr) at hid
  set T1 := (1 / 2 : ℝ) • (BCur * X)
  set T2 := (1 / 2 : ℝ) • (Xᵀ * BCurᵀ)
  set T3 := (VCurᵀ * VCur - 1) * ACur
  set T4 := skewPart (VCurᵀ * EY)
  set T5 := symPart EProj
  set T6 := ESym
  set T7 := VCurᵀ * (EUpd - EQr)
  have hsplit : VCurᵀ * VNext * BNext = T1 - T2 - T3 + T4 - T5 - T6 + T7 := by
    rw [hid]
    simp only [T1, T2, T3, T4, T5, T6, T7, smul_sub]
  have hT1 : Matrix.spectralNorm T1 = (1 / 2 : ℝ) * Matrix.spectralNorm (BCur * X) := by
    simp [T1, Matrix.spectralNorm_smul]
  have hT2 : Matrix.spectralNorm T2 = (1 / 2 : ℝ) * Matrix.spectralNorm (Xᵀ * BCurᵀ) := by
    simp [T2, Matrix.spectralNorm_smul]
  have hT3 : Matrix.spectralNorm T3 ≤ delta * Matrix.spectralNorm ACur :=
    (Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hδ (Matrix.spectralNorm_nonneg _))
  have hT4 : Matrix.spectralNorm T4 ≤ Matrix.spectralNorm VCur * Matrix.spectralNorm EY :=
    (spectralNorm_skewPart_le _).trans <| (Matrix.spectralNorm_mul_le _ _).trans <| by
      rw [Matrix.spectralNorm_transpose]
  have hT5 : Matrix.spectralNorm T5 ≤ Matrix.spectralNorm EProj := spectralNorm_symPart_le _
  have hT7 : Matrix.spectralNorm T7 ≤
      Matrix.spectralNorm VCur * (Matrix.spectralNorm EUpd + Matrix.spectralNorm EQr) :=
    (Matrix.spectralNorm_mul_le _ _).trans <| by
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le EUpd EQr)
        (Matrix.spectralNorm_nonneg _)
  have htri : Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
      Matrix.spectralNorm T1 + Matrix.spectralNorm T2 + Matrix.spectralNorm T3 +
        Matrix.spectralNorm T4 + Matrix.spectralNorm T5 + Matrix.spectralNorm T6 +
        Matrix.spectralNorm T7 := by
    rw [hsplit]
    linarith [Matrix.spectralNorm_add_le (T1 - T2 - T3 + T4 - T5 - T6) T7,
      Matrix.spectralNorm_sub_le (T1 - T2 - T3 + T4 - T5) T6,
      Matrix.spectralNorm_sub_le (T1 - T2 - T3 + T4) T5,
      Matrix.spectralNorm_add_le (T1 - T2 - T3) T4,
      Matrix.spectralNorm_sub_le (T1 - T2) T3,
      Matrix.spectralNorm_sub_le T1 T2]
  refine ⟨?_, ?_⟩
  · rw [blockSymLocErr_def]
    linarith
  · rw [htr_norm]
    ring

/-- Full-row-rank adjacent-product recurrence (`\label{prop:symmetrisation}`, part 2):
when `0 < rCur` and `BCur.rank = rCur`, `BCur * BCur.pinv = 1`, `1 ≤ rectCondNumber BCur`,
`BCur * X = BCur * (X * BCur) * BCur.pinv`, and
`‖V_iᵀ V_{i+1} B_{i+1}‖_2 ≤ κ_2(B_i) ‖X_i B_i‖_2 + δ_i ‖A_i‖_2 + ε_i^{loc}`. -/
theorem block_symmetrisation_full_row_rank_recurrence {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {VPrev : Matrix (Fin n) (Fin rPrev) ℝ}
    {BCur : Matrix (Fin rCur) (Fin rPrev) ℝ}
    {VCur Y R EY EUpd EQr : Matrix (Fin n) (Fin rCur) ℝ}
    {AHat ACur EProj ESym : Matrix (Fin rCur) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    {delta : ℝ} (hrCur : 0 < rCur) (hB_rank : BCur.rank = rCur)
    (hδ : Matrix.spectralNorm (VCurᵀ * VCur - 1) ≤ delta)
    (hY : Y = A * VCur - VPrev * BCurᵀ + EY)
    (hAHat : AHat = VCurᵀ * Y + EProj)
    (hACur : ACur = symPart AHat + ESym)
    (hR1 : R = Y - VCur * ACur + EUpd)
    (hR2 : R = VNext * BNext + EQr) :
    let X := VPrevᵀ * VCur
    BCur * BCur.pinv = 1 ∧
      1 ≤ rectCondNumber BCur ∧
      BCur * X = BCur * (X * BCur) * BCur.pinv ∧
      Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
        rectCondNumber BCur * Matrix.spectralNorm (X * BCur) +
          delta * Matrix.spectralNorm ACur + blockSymLocErr VCur EY EUpd EQr EProj ESym := by
  intro X
  have hBBp : BCur * BCur.pinv = 1 := mul_pinv_eq_one_of_rank_eq_height hB_rank
  have h1norm : Matrix.spectralNorm (1 : Matrix (Fin rCur) (Fin rCur) ℝ) = 1 := by
    let e0 : EuclideanSpace ℝ (Fin rCur) := EuclideanSpace.single ⟨0, hrCur⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hone_e0 : (1 : Matrix (Fin rCur) (Fin rCur) ℝ).toEuclideanLin e0 = e0 :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec e0.ofLp)
    have hge : 1 ≤ Matrix.spectralNorm (1 : Matrix (Fin rCur) (Fin rCur) ℝ) := by
      have h := Matrix.norm_toEuclideanLin_le_spectralNorm
        (1 : Matrix (Fin rCur) (Fin rCur) ℝ) e0
      rwa [hone_e0, he0, mul_one] at h
    exact le_antisymm
      (Matrix.isOrthonormalCols_one (n := Fin rCur) (R := ℝ)).spectralNorm_le_one hge
  have hcond_ge : 1 ≤ rectCondNumber BCur := by
    rw [rectCondNumber_def, ← h1norm, ← hBBp]
    exact Matrix.spectralNorm_mul_le BCur BCur.pinv
  have hfac : BCur * X = BCur * (X * BCur) * BCur.pinv := by
    calc BCur * X = BCur * X * 1 := (Matrix.mul_one _).symm
      _ = BCur * X * (BCur * BCur.pinv) := by rw [hBBp]
      _ = BCur * (X * BCur) * BCur.pinv := by simp only [Matrix.mul_assoc]
  have hBX_le : Matrix.spectralNorm (BCur * X) ≤
      rectCondNumber BCur * Matrix.spectralNorm (X * BCur) := by
    rw [hfac, rectCondNumber_def]
    calc Matrix.spectralNorm (BCur * (X * BCur) * BCur.pinv)
        ≤ Matrix.spectralNorm (BCur * (X * BCur)) * Matrix.spectralNorm BCur.pinv :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ (Matrix.spectralNorm BCur * Matrix.spectralNorm (X * BCur)) *
            Matrix.spectralNorm BCur.pinv :=
          mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
            (Matrix.spectralNorm_nonneg _)
      _ = Matrix.spectralNorm BCur * Matrix.spectralNorm BCur.pinv *
            Matrix.spectralNorm (X * BCur) := by ring
  obtain ⟨h1, h2⟩ := block_symmetrisation_bound hA hδ hY hAHat hACur hR1 hR2
  exact ⟨hBBp, hcond_ge, hfac, by linarith⟩

/-- Unsymmetrized adjacent-product bound (`\label{prop:symmetrisation}`, part 3):
when `A_i = Â_i = V_iᵀ Y_i + E_i^{proj}` and `R_i = Y_i - V_i Â_i + E_i^{upd} =
V_{i+1} B_{i+1} + E_i^{qr}`,
`‖V_iᵀ V_{i+1} B_{i+1}‖_2 ≤ δ_i ‖Â_i‖_2 + ‖E_i^{proj}‖_2 + ‖V_i‖_2 (‖E_i^{upd}‖_2 +
‖E_i^{qr}‖_2)`. -/
theorem block_symmetrisation_unsymmetrized_bound
    {VCur Y R EUpd EQr : Matrix (Fin n) (Fin rCur) ℝ}
    {AHat EProj : Matrix (Fin rCur) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    {delta : ℝ}
    (hδ : Matrix.spectralNorm (VCurᵀ * VCur - 1) ≤ delta)
    (hAHat : AHat = VCurᵀ * Y + EProj)
    (hR1 : R = Y - VCur * AHat + EUpd)
    (hR2 : R = VNext * BNext + EQr) :
    Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
      delta * Matrix.spectralNorm AHat + Matrix.spectralNorm EProj +
        Matrix.spectralNorm VCur * (Matrix.spectralNorm EUpd + Matrix.spectralNorm EQr) := by
  have hVB_eq : VNext * BNext = Y - VCur * AHat + (EUpd - EQr) := by
    have hR12 : VNext * BNext + EQr = Y - VCur * AHat + EUpd := hR2.symm.trans hR1
    ext i j
    have hij := congrFun (congrFun hR12 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
    linarith
  have hid : VCurᵀ * VNext * BNext =
      -(VCurᵀ * VCur - 1) * AHat - EProj + VCurᵀ * (EUpd - EQr) := by
    calc VCurᵀ * VNext * BNext
        = VCurᵀ * (VNext * BNext) := Matrix.mul_assoc _ _ _
      _ = VCurᵀ * (Y - VCur * AHat + (EUpd - EQr)) := by rw [hVB_eq]
      _ = (VCurᵀ * Y - AHat) - (VCurᵀ * VCur - 1) * AHat + VCurᵀ * (EUpd - EQr) := by
            rw [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc VCurᵀ VCur AHat,
              Matrix.sub_mul, Matrix.one_mul]
            abel
      _ = -(VCurᵀ * VCur - 1) * AHat - EProj + VCurᵀ * (EUpd - EQr) := by
            have hVY : VCurᵀ * Y - AHat = -EProj := by rw [hAHat]; abel
            rw [hVY, Matrix.neg_mul]
            abel
  have h1 : Matrix.spectralNorm (-(VCurᵀ * VCur - 1) * AHat) ≤
      delta * Matrix.spectralNorm AHat := by
    rw [Matrix.neg_mul, Matrix.spectralNorm_neg]
    exact (Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hδ (Matrix.spectralNorm_nonneg _))
  have h2 : Matrix.spectralNorm (VCurᵀ * (EUpd - EQr)) ≤
      Matrix.spectralNorm VCur * (Matrix.spectralNorm EUpd + Matrix.spectralNorm EQr) := by
    refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [Matrix.spectralNorm_transpose]
    exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le EUpd EQr)
      (Matrix.spectralNorm_nonneg _)
  rw [hid]
  linarith [Matrix.spectralNorm_add_le (-(VCurᵀ * VCur - 1) * AHat - EProj) (VCurᵀ * (EUpd - EQr)),
    Matrix.spectralNorm_sub_le (-(VCurᵀ * VCur - 1) * AHat) EProj]

/-- General re-projected adjacent-product bound: for any matrix `PCur` satisfying
`VCurᵀ * (1 - PCur) = 0`, if `(1 - PCur) * R + ERep = VNext * BNext + EQr`, then
`‖V_iᵀ V_{i+1} B_{i+1}‖_2 ≤ ‖V_i‖_2 (‖E_i^{rep}‖_2 + ‖E_i^{qr}‖_2)`. -/
theorem block_symmetrisation_reprojected_bound_of_orth
    {VCur R ERep EQr : Matrix (Fin n) (Fin rCur) ℝ} {PCur : Matrix (Fin n) (Fin n) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    (hP : VCurᵀ * (1 - PCur) = 0)
    (hRep : (1 - PCur) * R + ERep = VNext * BNext + EQr) :
    Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
      Matrix.spectralNorm VCur * (Matrix.spectralNorm ERep + Matrix.spectralNorm EQr) := by
  have hid : VCurᵀ * VNext * BNext = VCurᵀ * (ERep - EQr) := by
    have hmul := congrArg (VCurᵀ * ·) hRep.symm
    rw [Matrix.mul_add, ← Matrix.mul_assoc VCurᵀ VNext BNext,
      Matrix.mul_add, ← Matrix.mul_assoc VCurᵀ (1 - PCur) R, hP, Matrix.zero_mul,
      zero_add] at hmul
    calc VCurᵀ * VNext * BNext
        = VCurᵀ * ERep - VCurᵀ * EQr := eq_sub_of_add_eq hmul
      _ = VCurᵀ * (ERep - EQr) := (Matrix.mul_sub _ _ _).symm
  rw [hid]
  refine (Matrix.spectralNorm_mul_le _ _).trans ?_
  rw [Matrix.spectralNorm_transpose]
  exact mul_le_mul_of_nonneg_left (Matrix.spectralNorm_sub_le ERep EQr)
    (Matrix.spectralNorm_nonneg _)

/-- Re-projected adjacent-product bound (`\label{prop:symmetrisation}`, part 4) on the canonical
range projector `PCur = orthProj VCur = VCur * VCur.pinv`. -/
theorem block_symmetrisation_reprojected_bound
    {VCur R ERep EQr : Matrix (Fin n) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ} {BNext : Matrix (Fin rNext) (Fin rCur) ℝ}
    (hRep : (1 - orthProj VCur) * R + ERep = VNext * BNext + EQr) :
    Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
      Matrix.spectralNorm VCur * (Matrix.spectralNorm ERep + Matrix.spectralNorm EQr) :=
  block_symmetrisation_reprojected_bound_of_orth (transpose_mul_one_sub_orthProj VCur) hRep

end SymmetrisationProposition

section Witness

/-- Concrete `3 × 3` symmetric non-vacuity witness for Proposition `\label{prop:symmetrisation}`:
non-orthogonal `V_2 = !![1/4; 0; 1]` (`‖V_2ᵀ V_2 - I‖_2 = 1/16 > 0`), full-row-rank coupling
`B_2 = !![1, 0]` (`κ_2(B_2) ≥ 1`), nonzero adjacent product `V_2ᵀ V_3 B_3 ≠ 0`, nonzero
perturbation `E_2^{proj}`, and re-projected bound on `orthProj V_2`. -/
theorem block_symmetrisation_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 0; 1, 0, 2]
    let VPrev : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let BCur : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let VCur : Matrix (Fin 3) (Fin 1) ℝ := !![1 / 4; 0; 1]
    let EY : Matrix (Fin 3) (Fin 1) ℝ := 0
    let EProj : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 8]
    let ESym : Matrix (Fin 1) (Fin 1) ℝ := 0
    let EUpd : Matrix (Fin 3) (Fin 1) ℝ := 0
    let EQr : Matrix (Fin 3) (Fin 1) ℝ := 0
    let Y := A * VCur - VPrev * BCurᵀ + EY
    let AHat := VCurᵀ * Y + EProj
    let ACur := symPart AHat + ESym
    let R := Y - VCur * ACur + EUpd
    let VNext := R
    let BNext : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ERep : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1 / 8; 0]
    let VNextRep := (1 - orthProj VCur) * R + ERep
    A.IsSymm ∧ BCur.rank = 1 ∧ BCur * BCur.pinv = 1 ∧ 1 ≤ rectCondNumber BCur ∧
      VCurᵀ * VNext * BNext ≠ 0 ∧
      Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
        rectCondNumber BCur * Matrix.spectralNorm (VPrevᵀ * VCur * BCur) +
          (1 / 16 : ℝ) * Matrix.spectralNorm ACur + blockSymLocErr VCur EY EUpd EQr EProj ESym ∧
      Matrix.spectralNorm (VCurᵀ * VNext * BNext) ≤
        (1 / 16 : ℝ) * Matrix.spectralNorm AHat + Matrix.spectralNorm EProj +
          Matrix.spectralNorm VCur * (Matrix.spectralNorm EUpd + Matrix.spectralNorm EQr) ∧
      Matrix.spectralNorm (VCurᵀ * VNextRep * BNext) ≤
        Matrix.spectralNorm VCur * (Matrix.spectralNorm ERep + Matrix.spectralNorm EQr) := by
  intro A VPrev BCur VCur EY EProj ESym EUpd EQr Y AHat ACur R VNext BNext ERep VNextRep
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hB_rank : BCur.rank = 1 := le_antisymm (by simpa using BCur.rank_le_card_height) <| by
    have hmul : BCur * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [BCur, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [hmul] using Matrix.rank_mul_le_left BCur (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)
  have hδ : Matrix.spectralNorm (VCurᵀ * VCur - 1) ≤ (1 / 16 : ℝ) := by
    have hVTV : VCurᵀ * VCur - 1 = !![1 / 16] := by
      ext i j; fin_cases i; fin_cases j
      simp only [VCur, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply_eq, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      norm_num
    rw [hVTV]
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_one]
    have hx : ((!![(1 / 16 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x).ofLp 0 =
        (1 / 16 : ℝ) * x.ofLp 0 := by
      change (!![(1 / 16 : ℝ)] *ᵥ x.ofLp) 0 = _
      simp [Matrix.mulVec, dotProduct]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hx, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    ring_nf; rfl
  have hY_eq : Y = !![1 / 2; 0; 9 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Y, A, VCur, VPrev, BCur, EY, Matrix.add_apply, Matrix.sub_apply,
         Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_three,
         Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one];
       norm_num)
  have hAH_eq : AHat = !![5 / 2] := by
    ext i j; fin_cases i; fin_cases j
    simp [AHat, VCur, hY_eq, EProj, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hSym_AC : ACur = AHat := by
    ext i j; fin_cases i; fin_cases j
    simp only [ACur, ESym, symPart_def, Matrix.add_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, add_zero]
    ring
  have hR_eq : R = !![-1 / 8; 0; -1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [R, hY_eq, VCur, hSym_AC, hAH_eq, EUpd, Matrix.add_apply, Matrix.sub_apply,
         Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
         Matrix.empty_val', Matrix.cons_val_fin_one];
       norm_num)
  have hprod_ne : VCurᵀ * VNext * BNext ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [VNext, hR_eq, VCur, BNext, Matrix.mul_apply, Fin.sum_univ_three] at h00
    norm_num at h00
  have hR2 : R = VNext * BNext + EQr := by simp [VNext, BNext, EQr]
  have hR1_unsym : R = Y - VCur * AHat + EUpd := by rw [← hSym_AC]
  have hRep : (1 - orthProj VCur) * R + ERep = VNextRep * BNext + EQr := by
    simp [VNextRep, BNext, EQr]
  obtain ⟨hBBp, hcond, _, hrec⟩ :=
    block_symmetrisation_full_row_rank_recurrence hA (by omega) hB_rank hδ rfl rfl rfl rfl hR2
  exact ⟨hA, hB_rank, hBBp, hcond, hprod_ne, hrec,
    block_symmetrisation_unsymmetrized_bound hδ rfl hR1_unsym hR2,
    block_symmetrisation_reprojected_bound hRep⟩

end Witness

end Papers.arxiv_2609_08066
