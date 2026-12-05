module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Double Saddle Point Systems and the Two-Parameter Block Preconditioner (BPT)

This module formalizes the mathematical definitions, block matrix structures, Proposition 1,
nonsingularity of the BPT preconditioner, the stationary BPT splitting iteration, and the exact
block-elimination solver (Algorithm 1) from Sections 1 and 2 of `arXiv:2608.09603v1`:
Mehdi Makhdomi, Davod Khojasteh Salkuyeh, and Morad Ahmadnasab, *"A block preconditioner with two
parameters for double saddle point systems in liquid crystal director modeling"*.

All declarations reside strictly inside `namespace Papers.arxiv_2608_09603` and operate on
canonical `Mathlib` and `PaperLib` matrix carriers (`Matrix`, `Matrix.fromBlocks3`,
`Matrix.vec3`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.HasFullRowRank`, `Matrix.rank`,
`Matrix.IsMatrixSplitting`, `Matrix.splittingIterMatrix`, `Matrix.splittingStep`).

## Main declarations

- `Papers.arxiv_2608_09603.liquidCrystalFreeEnergy`: 1D liquid crystal free energy functional
  (Section 1, Eq. (1)).
- `Papers.arxiv_2608_09603.IsRankDeficient`: rank deficiency `C.rank < min (card p) (card n)`
  of a rectangular matrix `C : Matrix p n R` (Section 1).
- `Papers.arxiv_2608_09603.dspMatrix`, `Papers.arxiv_2608_09603.dspPartitionLeft`,
  `Papers.arxiv_2608_09603.dspPartitionRight`: double saddle point block matrix
  `\tilde{\mathcal{A}}` (Section 1, Eq. (2)) and its two `2 × 2` generalized saddle-point
  blockings.
- `Papers.arxiv_2608_09603.beikBenziTildePT`, `Papers.arxiv_2608_09603.beikBenziHatPT`,
  `Papers.arxiv_2608_09603.beikBenziPD`, `Papers.arxiv_2608_09603.beikBenziPT`,
  `Papers.arxiv_2608_09603.chenRenP`, `Papers.arxiv_2608_09603.zhuTPBT`,
  `Papers.arxiv_2608_09603.zhangBUT`: comparison block preconditioners (Section 1, Eqs. (3)–(6)).
- `Papers.arxiv_2608_09603.isUnit_dspMatrix_iff_hasFullRowRank`,
  `Papers.arxiv_2608_09603.existsUnique_dspMatrix_mulVec`: Proposition 1, characterizing
  invertibility of `\tilde{\mathcal{A}}` for SPD `A` and `D` by `B.HasFullRowRank`.
- `Papers.arxiv_2608_09603.bptQ`, `Papers.arxiv_2608_09603.bptL`,
  `Papers.arxiv_2608_09603.bptAugMatrix`, `Papers.arxiv_2608_09603.bptIterMatrix`,
  `Papers.arxiv_2608_09603.bptStep`, `Papers.arxiv_2608_09603.bptPrecondMatrix`,
  `Papers.arxiv_2608_09603.bptGamma`: BPT splitting matrices `\mathcal{Q}_{\mathrm{BPT}}` and
  `\mathcal{L}_{\mathrm{BPT}}` (Section 2, Eqs. (7)–(8)), augmented primal matrix
  `M = A + (α + 1 / β) Bᵀ B`, stationary iteration matrix `\mathcal{G}_{α,β}` and step
  (Section 2, Eq. (9)), preconditioned matrix `\mathcal{Q}_{\mathrm{BPT}}⁻¹ \tilde{\mathcal{A}}`,
  and `2 × 2` reduced spectral block matrix `Γ` (Section 3, Eq. (25)).
- `Papers.arxiv_2608_09603.posDef_bptAugMatrix`, `Papers.arxiv_2608_09603.isUnit_bptQ`,
  `Papers.arxiv_2608_09603.isMatrixSplitting_bpt`: positive definiteness of `M`, nonsingularity
  of `\mathcal{Q}_{\mathrm{BPT}}`, and matrix-splitting structure
  `\tilde{\mathcal{A}} = \mathcal{Q}_{\mathrm{BPT}} - \mathcal{L}_{\mathrm{BPT}}`.
- `Papers.arxiv_2608_09603.bptSolve`, `Papers.arxiv_2608_09603.bptQ_mulVec_bptSolve`,
  `Papers.arxiv_2608_09603.bptSolve_eq_bptQ_inv_mulVec`,
  `Papers.arxiv_2608_09603.bptQ_inv_eq_fromBlocks3`: Algorithm 1 exact block solver for
  `\mathcal{Q}_{\mathrm{BPT}} z = r` and explicit `3 × 3` inverse block matrix.

## Source correspondence

- `arXiv:2608.09603v1`:
  - Section 1, Eq. (1): `liquidCrystalFreeEnergy`.
  - Section 1, Eq. (2): `dspMatrix`, `IsRankDeficient`.
  - Section 1, Proposition 1: `isUnit_dspMatrix_iff_hasFullRowRank`,
    `existsUnique_dspMatrix_mulVec`.
  - Section 1, generalized `2 × 2` blockings: `dspPartitionLeft`, `dspPartitionRight`,
    `dspMatrix_eq_dspPartitionLeft`, `dspPartitionRight_reindex`.
  - Section 1, Eqs. (3)–(6): `beikBenziTildePT`, `beikBenziHatPT`, `beikBenziPD`, `beikBenziPT`,
    `chenRenP`, `zhuTPBT`, `zhangBUT`.
  - Section 2, Eqs. (7)–(9): `bptQ`, `bptL`, `dspMatrix_eq_bptQ_sub_bptL`, `isUnit_bptQ`,
    `isMatrixSplitting_bpt`, `bptIterMatrix`, `bptStep`.
  - Section 2, Algorithm 1: `bptAugMatrix`, `posDef_bptAugMatrix`, `bptSolve`,
    `bptQ_mulVec_bptSolve`, `bptSolve_eq_bptQ_inv_mulVec`, `bptQ_inv_eq_fromBlocks3`.
  - Section 3, Eq. (25): `bptPrecondMatrix`, `bptGamma`.
-/

public section

namespace Papers.arxiv_2608_09603

open Matrix MeasureTheory

/-! ### 1. Liquid Crystal Free Energy Functional and Double Saddle Point Block Matrices -/

/-- The one-dimensional liquid crystal director free energy functional
`\mathcal{F}[u, v, w, U] = (1 / 2) * ∫ z in 0..1, ((u_z^2 + v_z^2 + w_z^2) - α̂^2 (β̂ + w^2) U_z^2)`
on `[0, 1]`. -/
noncomputable def liquidCrystalFreeEnergy (αHat βHat : ℝ) (u v w U : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ z in (0 : ℝ)..1,
      ((deriv u z ^ 2 + deriv v z ^ 2 + deriv w z ^ 2) -
        αHat ^ 2 * (βHat + w z ^ 2) * deriv U z ^ 2)

/-- Definitional expansion of `liquidCrystalFreeEnergy`. -/
theorem liquidCrystalFreeEnergy_def (αHat βHat : ℝ) (u v w U : ℝ → ℝ) :
    liquidCrystalFreeEnergy αHat βHat u v w U =
      (1 / 2 : ℝ) *
        ∫ z in (0 : ℝ)..1,
          ((deriv u z ^ 2 + deriv v z ^ 2 + deriv w z ^ 2) -
            αHat ^ 2 * (βHat + w z ^ 2) * deriv U z ^ 2) := by
  rfl

/-- Evaluating `liquidCrystalFreeEnergy` on constant fields yields `0`. -/
@[simp]
theorem liquidCrystalFreeEnergy_const (αHat βHat c₁ c₂ c₃ c₄ : ℝ) :
    liquidCrystalFreeEnergy αHat βHat
      (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃) (fun _ ↦ c₄) = 0 := by
  simp [liquidCrystalFreeEnergy_def]

section RankDeficient

variable {p n R : Type*}

/-- A rectangular matrix `C : Matrix p n R` is rank-deficient if its rank is strictly smaller than
`min (Fintype.card p) (Fintype.card n)`. -/
def IsRankDeficient [Fintype p] [Fintype n] [CommRing R] (C : Matrix p n R) : Prop :=
  C.rank < min (Fintype.card p) (Fintype.card n)

/-- Definitional unfolding of `IsRankDeficient`. -/
theorem isRankDeficient_def [Fintype p] [Fintype n] [CommRing R] (C : Matrix p n R) :
    IsRankDeficient C ↔ C.rank < min (Fintype.card p) (Fintype.card n) := by
  rfl

@[simp]
theorem isRankDeficient_iff [Fintype p] [Fintype n] [CommRing R] {C : Matrix p n R} :
    IsRankDeficient C ↔ C.rank < min (Fintype.card p) (Fintype.card n) := by
  rfl

/-- Column-side rank bound `C.rank < Fintype.card n` from `IsRankDeficient C`. -/
theorem IsRankDeficient.rank_lt_card_right [Fintype p] [Fintype n] [CommRing R]
    {C : Matrix p n R} (hC : IsRankDeficient C) :
    C.rank < Fintype.card n :=
  lt_of_lt_of_le hC (min_le_right _ _)

/-- Row-side rank bound `C.rank < Fintype.card p` from `IsRankDeficient C`. -/
theorem IsRankDeficient.rank_lt_card_left [Fintype p] [Fintype n] [CommRing R]
    {C : Matrix p n R} (hC : IsRankDeficient C) :
    C.rank < Fintype.card p :=
  lt_of_lt_of_le hC (min_le_left _ _)

/-- Over a field, whenever `C.rank < Fintype.card n`, `C` has a nonzero kernel vector `x : n → K`
satisfying `C *ᵥ x = 0`. -/
theorem exists_mulVec_eq_zero_of_rank_lt [Fintype n] {K : Type*} [Field K] {C : Matrix p n K}
    (hC : C.rank < Fintype.card n) :
    ∃ x : n → K, x ≠ 0 ∧ C *ᵥ x = 0 := by
  classical
  have hnotinj : ¬ Function.Injective C.mulVecLin := by
    intro hinj
    have hcard : Fintype.card n = C.rank := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_eq_card_basis (Pi.basisFun K n)]
    exact hC.ne hcard.symm
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  obtain ⟨x, hxker, hxne⟩ := hnotinj
  exact ⟨x, hxne, LinearMap.mem_ker.mp hxker⟩

end RankDeficient

section BlockCarriers

variable {n m p R : Type*}

/-- The double saddle point (DSP) coefficient matrix `\tilde{\mathcal{A}} = [[A, Bᵀ, Cᵀ],
[B, 0, 0], [C, 0, -D]]` on `(n ⊕ m) ⊕ p`. -/
def dspMatrix [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R)
    (D : Matrix p p R) : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 A Bᵀ Cᵀ B 0 0 C 0 (-D)

/-- Definitional unfolding of `dspMatrix`. -/
theorem dspMatrix_def [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R)
    (D : Matrix p p R) :
    dspMatrix A B C D = fromBlocks3 A Bᵀ Cᵀ B 0 0 C 0 (-D) := by
  rfl

/-- Symmetry of `dspMatrix A B C D` whenever `A` and `D` are symmetric. -/
theorem isSymm_dspMatrix [AddGroup R] {A : Matrix n n R} {D : Matrix p p R}
    (hA : A.IsSymm) (hD : D.IsSymm) (B : Matrix m n R) (C : Matrix p n R) :
    (dspMatrix A B C D).IsSymm := by
  simp only [Matrix.IsSymm, dspMatrix_def, fromBlocks3_transpose, hA.eq, hD.eq,
    transpose_transpose, transpose_zero, transpose_neg]

/-- Action of `dspMatrix A B C D` on a stacked vector `vec3 x₁ x₂ x₃`. -/
@[simp]
theorem dspMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype p] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R)
    (x₁ : n → R) (x₂ : m → R) (x₃ : p → R) :
    dspMatrix A B C D *ᵥ vec3 x₁ x₂ x₃ =
      vec3 (A *ᵥ x₁ + Bᵀ *ᵥ x₂ + Cᵀ *ᵥ x₃) (B *ᵥ x₁) (C *ᵥ x₁ - D *ᵥ x₃) := by
  rw [dspMatrix_def, fromBlocks3_mulVec_vec3]
  simp [Matrix.neg_mulVec, sub_eq_add_neg]

/-- First `2 × 2` generalized saddle-point block view on `((n ⊕ m) ⊕ p)`. -/
def dspPartitionLeft [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R)
    (D : Matrix p p R) : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks (fromBlocks A Bᵀ B 0) (fromRows Cᵀ 0) (fromCols C 0) (-D)

/-- `dspMatrix` equals `dspPartitionLeft`. -/
theorem dspMatrix_eq_dspPartitionLeft [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix p n R) (D : Matrix p p R) :
    dspMatrix A B C D = dspPartitionLeft A B C D := by
  rw [dspMatrix_def, fromBlocks3_def]
  rfl

/-- Second `2 × 2` generalized saddle-point block view on `(n ⊕ (m ⊕ p))`. -/
def dspPartitionRight [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R)
    (D : Matrix p p R) : Matrix (n ⊕ (m ⊕ p)) (n ⊕ (m ⊕ p)) R :=
  fromBlocks A (fromCols Bᵀ Cᵀ) (fromRows B C) (fromBlocks 0 0 0 (-D))

/-- Reassociating `(n ⊕ m) ⊕ p ≃ n ⊕ (m ⊕ p)` identifies `dspMatrix` with `dspPartitionRight`. -/
theorem dspPartitionRight_reindex [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix p n R) (D : Matrix p p R) :
    Matrix.reindex (Equiv.sumAssoc n m p) (Equiv.sumAssoc n m p) (dspMatrix A B C D) =
      dspPartitionRight A B C D := by
  ext (i | (j | k)) (i' | (j' | k')) <;> simp [dspMatrix_def, dspPartitionRight]

/-- Beik–Benzi first exact Schur block triangular preconditioner `\tilde{\mathcal{P}}_T`. -/
noncomputable def beikBenziTildePT [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 A Bᵀ Cᵀ 0 (-(B * A⁻¹ * Bᵀ)) 0 0 0 (-(D + C * A⁻¹ * Cᵀ))

/-- Beik–Benzi second exact Schur block triangular preconditioner `\hat{\mathcal{P}}_T`. -/
noncomputable def beikBenziHatPT [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 A Bᵀ Cᵀ 0 (-(B * A⁻¹ * Bᵀ)) (-(B * A⁻¹ * Cᵀ)) 0 0 (-(D + C * A⁻¹ * Cᵀ))

/-- Beik–Benzi block diagonal preconditioner `\mathcal{P}_D`. -/
def beikBenziPD [Zero R] [Neg R] [SMul R R]
    (A : Matrix n n R) (B : Matrix m n R) (D : Matrix p p R) (γ : R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 A Bᵀ 0 (γ • B) 0 0 0 0 (-D)

/-- Beik–Benzi block triangular preconditioner `\mathcal{P}_T`. -/
def beikBenziPT [Zero R] [Neg R] [SMul R R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (γ : R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 A Bᵀ Cᵀ (γ • B) 0 0 0 0 (-D)

/-- Chen–Ren block preconditioner `\mathcal{P}` on `(p ⊕ n) ⊕ m`. -/
def chenRenP [Add R] [Zero R] [Neg R]
    (A S : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) :
    Matrix ((p ⊕ n) ⊕ m) ((p ⊕ n) ⊕ m) R :=
  fromBlocks3 D (-C) 0 0 (S + A) Bᵀ 0 (-B) 0

/-- Zhu–Wu–Yang two-parameter block triangular (TPBT) preconditioner
`\mathcal{P}_{\mathrm{TPBT}}`. -/
def zhuTPBT [Fintype n] [DecidableEq m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (α β : R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 A Bᵀ Cᵀ B (-(α • (1 : Matrix m m R))) 0 0 0 (-(D + β • (C * Cᵀ)))

/-- Zhang block upper triangular (BUT) preconditioner `\mathcal{P}_{\mathrm{BUT}}`. -/
def zhangBUT [DecidableEq m] [DecidableEq p] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (α β : R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 A Bᵀ Cᵀ B (-(α • (1 : Matrix m m R))) 0 0 0 (-(D + β • (1 : Matrix p p R)))

end BlockCarriers

/-! ### 2. Invertibility of the Double Saddle Point Matrix -/

section Prop1

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- **Invertibility criterion for double saddle point matrices**: when `A : Matrix n n ℝ` and
`D : Matrix p p ℝ` are symmetric positive definite, the double saddle point block matrix
`dspMatrix A B C D` is invertible if and only if `B` has full row rank. -/
theorem isUnit_dspMatrix_iff_hasFullRowRank [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) :
    IsUnit (dspMatrix A B C D) ↔ B.HasFullRowRank := by
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD.isUnit
  have hDinv_pd : D⁻¹.PosDef := hD.inv
  have hCtDC : (Cᵀ * D⁻¹ * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.conjTranspose_mul_mul_same hDinv_pd.posSemidef C
  have hM_pd : (A + Cᵀ * D⁻¹ * C).PosDef := hA.add_posSemidef hCtDC
  refine ⟨fun hunit ↦ ?_, fun hB ↦ ?_⟩
  · rw [hasFullRowRank_iff_transpose_mulVec_injective]
    intro y₁ y₂ hy
    have hdiff : Bᵀ *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
    have hmul : dspMatrix A B C D *ᵥ vec3 0 (y₁ - y₂) 0 = 0 := by
      simp [hdiff]
    obtain ⟨U, hU⟩ := hunit
    have hzero : vec3 (0 : n → ℝ) (y₁ - y₂) (0 : p → ℝ) = 0 := by
      have h := congr_arg ((↑U⁻¹ : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ) *ᵥ ·) hmul
      rwa [mulVec_mulVec, ← hU, Units.inv_mul, one_mulVec, mulVec_zero] at h
    exact sub_eq_zero.mp (vec3_eq_zero_iff.mp hzero).2.1
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    intro u₁ u₂ hu
    have hmul : dspMatrix A B C D *ᵥ (u₁ - u₂) = 0 := by rw [mulVec_sub, hu, sub_self]
    set x : n → ℝ := fun i ↦ (u₁ - u₂) (Sum.inl (Sum.inl i))
    set y : m → ℝ := fun j ↦ (u₁ - u₂) (Sum.inl (Sum.inr j))
    set z : p → ℝ := fun k ↦ (u₁ - u₂) (Sum.inr k)
    have hvec : vec3 x y z = u₁ - u₂ := vec3_surjective (u₁ - u₂)
    rw [← hvec, dspMatrix_mulVec_vec3, vec3_eq_zero_iff] at hmul
    rcases hmul with ⟨heq1, heq2, heq3⟩
    have hz : z = D⁻¹ *ᵥ (C *ᵥ x) := by
      have hCx : C *ᵥ x = D *ᵥ z := sub_eq_zero.mp heq3
      calc
        z = (1 : Matrix p p ℝ) *ᵥ z := (one_mulVec z).symm
        _ = (D⁻¹ * D) *ᵥ z := by rw [nonsing_inv_mul D hD_det]
        _ = D⁻¹ *ᵥ (D *ᵥ z) := (mulVec_mulVec z D⁻¹ D).symm
        _ = D⁻¹ *ᵥ (C *ᵥ x) := by rw [← hCx]
    have hx0 : x = 0 := by
      by_contra hxne
      have hpos : 0 < x ⬝ᵥ ((A + Cᵀ * D⁻¹ * C) *ᵥ x) := by
        simpa [star_trivial] using hM_pd.dotProduct_mulVec_pos hxne
      have hzero : x ⬝ᵥ ((A + Cᵀ * D⁻¹ * C) *ᵥ x) = 0 := by
        rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, ← hz]
        have hBy : x ⬝ᵥ (Bᵀ *ᵥ y) = 0 := by
          rw [dotProduct_mulVec, vecMul_transpose, heq2, zero_dotProduct]
        have hdot1 : x ⬝ᵥ (A *ᵥ x + Bᵀ *ᵥ y + Cᵀ *ᵥ z) = 0 := by rw [heq1, dotProduct_zero]
        rw [dotProduct_add, dotProduct_add, hBy, add_zero] at hdot1
        exact hdot1
      exact hpos.ne' hzero
    have hz0 : z = 0 := by simp [hz, hx0]
    have hy0 : y = 0 := by
      rw [hx0, mulVec_zero, zero_add, hz0, mulVec_zero, add_zero] at heq1
      exact hB.transpose_mulVec_eq_zero_iff.mp heq1
    have hsub0 : u₁ - u₂ = 0 := by rw [← hvec, hx0, hy0, hz0, vec3_zero]
    exact sub_eq_zero.mp hsub0

/-- Unique solvability of the double saddle point system `\tilde{\mathcal{A}} u = d` when `A` and
`D` are symmetric positive definite and `B` has full row rank. -/
theorem existsUnique_dspMatrix_mulVec
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} {B : Matrix m n ℝ} (C : Matrix p n ℝ)
    (hA : A.PosDef) (hD : D.PosDef) (hB : B.HasFullRowRank)
    (d : (n ⊕ m) ⊕ p → ℝ) :
    ∃! u : (n ⊕ m) ⊕ p → ℝ, dspMatrix A B C D *ᵥ u = d := by
  classical
  obtain ⟨U, hU⟩ := (isUnit_dspMatrix_iff_hasFullRowRank hA hD B C).mpr hB
  refine ⟨(↑U⁻¹ : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ) *ᵥ d, ?_, fun u hu ↦ ?_⟩
  · dsimp only
    rw [← hU, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hu, ← hU, mulVec_mulVec, Units.inv_mul, one_mulVec]

end Prop1

/-! ### 3. The BPT Preconditioner, Stationary Splitting, and Block-Elimination Solver -/

section BPTDefs

variable {n m p R : Type*}

/-- The BPT preconditioner matrix `\mathcal{Q}_{\mathrm{BPT}} = [[A + α Bᵀ B, Bᵀ, 0], [B, -β I, 0],
[C, 0, -D]]`. -/
def bptQ [Fintype m] [DecidableEq m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (α β : R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 (A + α • (Bᵀ * B)) Bᵀ 0 B (-(β • (1 : Matrix m m R))) 0 C 0 (-D)

/-- Definitional expansion of `bptQ`. -/
theorem bptQ_def [Fintype m] [DecidableEq m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (α β : R) :
    bptQ A B C D α β =
      fromBlocks3 (A + α • (Bᵀ * B)) Bᵀ 0 B (-(β • (1 : Matrix m m R))) 0 C 0 (-D) := by
  rfl

/-- The BPT splitting remainder matrix `\mathcal{L}_{\mathrm{BPT}} = [[α Bᵀ B, 0, -Cᵀ],
[0, -β I, 0], [0, 0, 0]]`. -/
def bptL [Fintype m] [DecidableEq m] [Ring R]
    (B : Matrix m n R) (C : Matrix p n R) (α β : R) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) R :=
  fromBlocks3 (α • (Bᵀ * B)) 0 (-Cᵀ) 0 (-(β • (1 : Matrix m m R))) 0 0 0 0

/-- Definitional expansion of `bptL`. -/
theorem bptL_def [Fintype m] [DecidableEq m] [Ring R]
    (B : Matrix m n R) (C : Matrix p n R) (α β : R) :
    bptL (p := p) B C α β =
      fromBlocks3 (α • (Bᵀ * B)) 0 (-Cᵀ) 0 (-(β • (1 : Matrix m m R))) 0 0 0 0 := by
  rfl

/-- Action of `bptQ A B C D α β` on `vec3 x y z`. -/
@[simp]
theorem bptQ_mulVec_vec3 [Fintype n] [Fintype m] [Fintype p] [DecidableEq m] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (α β : R)
    (x : n → R) (y : m → R) (z : p → R) :
    bptQ A B C D α β *ᵥ vec3 x y z =
      vec3 (A *ᵥ x + α • (Bᵀ *ᵥ (B *ᵥ x)) + Bᵀ *ᵥ y)
        (B *ᵥ x - β • y) (C *ᵥ x - D *ᵥ z) := by
  rw [bptQ_def, fromBlocks3_mulVec_vec3]
  simp [add_mulVec, smul_mulVec, mulVec_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Action of `bptL B C α β` on `vec3 x y z`. -/
@[simp]
theorem bptL_mulVec_vec3 [Fintype n] [Fintype m] [Fintype p] [DecidableEq m] [CommRing R]
    (B : Matrix m n R) (C : Matrix p n R) (α β : R)
    (x : n → R) (y : m → R) (z : p → R) :
    bptL B C α β *ᵥ vec3 x y z =
      vec3 (α • (Bᵀ *ᵥ (B *ᵥ x)) - Cᵀ *ᵥ z) (-(β • y)) 0 := by
  rw [bptL_def, fromBlocks3_mulVec_vec3]
  simp [smul_mulVec, mulVec_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Exact splitting identity `\tilde{\mathcal{A}} = \mathcal{Q}_{\mathrm{BPT}} -
\mathcal{L}_{\mathrm{BPT}}`. -/
theorem dspMatrix_eq_bptQ_sub_bptL [Fintype m] [DecidableEq m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (α β : R) :
    dspMatrix A B C D = bptQ A B C D α β - bptL B C α β := by
  rw [dspMatrix_def, bptQ_def, bptL_def, fromBlocks3_sub]
  simp

/-- The augmented primal matrix `M = A + (α + 1 / β) • (Bᵀ * B)`. -/
def bptAugMatrix [Fintype m] [DivisionRing R]
    (A : Matrix n n R) (B : Matrix m n R) (α β : R) : Matrix n n R :=
  A + (α + 1 / β) • (Bᵀ * B)

/-- Definitional expansion of `bptAugMatrix`. -/
theorem bptAugMatrix_def [Fintype m] [DivisionRing R]
    (A : Matrix n n R) (B : Matrix m n R) (α β : R) :
    bptAugMatrix A B α β = A + (α + 1 / β) • (Bᵀ * B) := by
  rfl

/-- Action of `bptAugMatrix A B α β` on a primal vector `x : n → R`. -/
@[simp]
theorem bptAugMatrix_mulVec [Fintype n] [Fintype m] [Field R]
    (A : Matrix n n R) (B : Matrix m n R) (α β : R) (x : n → R) :
    bptAugMatrix A B α β *ᵥ x = A *ᵥ x + (α + 1 / β) • (Bᵀ *ᵥ (B *ᵥ x)) := by
  rw [bptAugMatrix_def, add_mulVec, smul_mulVec, mulVec_mulVec]

end BPTDefs

section BPTPosDef

variable {n m : Type*} [Finite n] [Fintype m]

/-- For SPD `A` and `γ ≥ 0`, `A + γ • (Bᵀ * B)` is symmetric positive definite. -/
theorem posDef_add_smul_transpose_mul_self {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (A + γ • (Bᵀ * B)).PosDef := by
  let _ := ‹Finite n›
  have hBtB : (Bᵀ * B).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  exact hA.add_posSemidef (hBtB.smul hγ)

/-- For SPD `A`, `α > 0`, and `β > 0`, the augmented primal matrix
`M = A + (α + 1 / β) Bᵀ B` is symmetric positive definite. -/
theorem posDef_bptAugMatrix {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (bptAugMatrix A B α β).PosDef := by
  rw [bptAugMatrix_def]
  exact posDef_add_smul_transpose_mul_self hA B (by positivity)

end BPTPosDef

section BPTSplittingAndSolver

variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Exact three-step block-elimination solver computing `z = (z₁; z₂; z₃)` for `r = (r₁; r₂; r₃)`:
1. `z₁ = M⁻¹ *ᵥ (r₁ + (1 / β) • (Bᵀ *ᵥ r₂))` where `M = A + (α + 1 / β) Bᵀ B`,
2. `z₂ = (1 / β) • (B *ᵥ z₁ - r₂)`,
3. `z₃ = D⁻¹ *ᵥ (C *ᵥ z₁ - r₃)`. -/
noncomputable def bptSolve [DecidableEq n] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ)
    (r : (n ⊕ m) ⊕ p → ℝ) : (n ⊕ m) ⊕ p → ℝ :=
  let r₁ : n → ℝ := fun i ↦ r (Sum.inl (Sum.inl i))
  let r₂ : m → ℝ := fun j ↦ r (Sum.inl (Sum.inr j))
  let r₃ : p → ℝ := fun k ↦ r (Sum.inr k)
  let z₁ : n → ℝ := (bptAugMatrix A B α β)⁻¹ *ᵥ (r₁ + (1 / β) • (Bᵀ *ᵥ r₂))
  let z₂ : m → ℝ := (1 / β) • (B *ᵥ z₁ - r₂)
  let z₃ : p → ℝ := D⁻¹ *ᵥ (C *ᵥ z₁ - r₃)
  vec3 z₁ z₂ z₃

/-- Expansion of `bptSolve` evaluated on `vec3 r₁ r₂ r₃`. -/
theorem bptSolve_vec3 [DecidableEq n] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ)
    (α β : ℝ) (r₁ : n → ℝ) (r₂ : m → ℝ) (r₃ : p → ℝ) :
    bptSolve A B C D α β (vec3 r₁ r₂ r₃) =
      let z₁ := (bptAugMatrix A B α β)⁻¹ *ᵥ (r₁ + (1 / β) • (Bᵀ *ᵥ r₂))
      vec3 z₁ ((1 / β) • (B *ᵥ z₁ - r₂)) (D⁻¹ *ᵥ (C *ᵥ z₁ - r₃)) := by
  dsimp [bptSolve]
  have h1 : (fun i ↦ vec3 r₁ r₂ r₃ (Sum.inl (Sum.inl i))) = r₁ := funext (vec3_inl_inl r₁ r₂ r₃)
  have h2 : (fun j ↦ vec3 r₁ r₂ r₃ (Sum.inl (Sum.inr j))) = r₂ := funext (vec3_inl_inr r₁ r₂ r₃)
  have h3 : (fun k ↦ vec3 r₁ r₂ r₃ (Sum.inr k)) = r₃ := funext (vec3_inr r₁ r₂ r₃)
  rw [h1, h2, h3]

/-- **Block-elimination solver correctness**: for SPD `A` and `D` and `α, β > 0`,
`bptQ A B C D α β *ᵥ bptSolve A B C D α β r = r` for every right-hand side `r`. -/
theorem bptQ_mulVec_bptSolve [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (r : (n ⊕ m) ⊕ p → ℝ) :
    bptQ A B C D α β *ᵥ bptSolve A B C D α β r = r := by
  set r₁ : n → ℝ := fun i ↦ r (Sum.inl (Sum.inl i))
  set r₂ : m → ℝ := fun j ↦ r (Sum.inl (Sum.inr j))
  set r₃ : p → ℝ := fun k ↦ r (Sum.inr k)
  set M : Matrix n n ℝ := bptAugMatrix A B α β
  set z₁ : n → ℝ := M⁻¹ *ᵥ (r₁ + (1 / β) • (Bᵀ *ᵥ r₂))
  set z₂ : m → ℝ := (1 / β) • (B *ᵥ z₁ - r₂)
  set z₃ : p → ℝ := D⁻¹ *ᵥ (C *ᵥ z₁ - r₃)
  have hM_unit : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (posDef_bptAugMatrix hA B hα hβ).isUnit
  have hD_unit : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD.isUnit
  have hMz₁ : M *ᵥ z₁ = r₁ + (1 / β) • (Bᵀ *ᵥ r₂) := by
    dsimp only [z₁]
    rw [mulVec_mulVec, mul_nonsing_inv M hM_unit, one_mulVec]
  have hDz₃ : D *ᵥ z₃ = C *ᵥ z₁ - r₃ := by
    dsimp only [z₃]
    rw [mulVec_mulVec, mul_nonsing_inv D hD_unit, one_mulVec]
  have hhr : vec3 r₁ r₂ r₃ = r := vec3_surjective r
  change bptQ A B C D α β *ᵥ vec3 z₁ z₂ z₃ = r
  rw [bptQ_mulVec_vec3, ← hhr, vec3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hBy : Bᵀ *ᵥ z₂ = (1 / β) • (Bᵀ *ᵥ (B *ᵥ z₁)) - (1 / β) • (Bᵀ *ᵥ r₂) := by
      dsimp only [z₂]
      rw [mulVec_smul, mulVec_sub, smul_sub]
    calc
      A *ᵥ z₁ + α • (Bᵀ *ᵥ (B *ᵥ z₁)) + Bᵀ *ᵥ z₂
          = (A *ᵥ z₁ + (α + 1 / β) • (Bᵀ *ᵥ (B *ᵥ z₁))) - (1 / β) • (Bᵀ *ᵥ r₂) := by
            rw [hBy, add_smul]
            abel
      _ = M *ᵥ z₁ - (1 / β) • (Bᵀ *ᵥ r₂) := by rw [← bptAugMatrix_mulVec]
      _ = r₁ := by rw [hMz₁, add_sub_cancel_right]
  · dsimp only [z₂]
    rw [smul_smul, mul_one_div_cancel hβ.ne', one_smul, sub_sub_cancel]
  · rw [hDz₃, sub_sub_cancel]

private theorem bptQ_mul_explicitInv [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let M := bptAugMatrix A B α β
    bptQ A B C D α β *
      fromBlocks3
        M⁻¹ ((1 / β) • (M⁻¹ * Bᵀ)) 0
        ((1 / β) • (B * M⁻¹)) (((1 / β) ^ 2) • (B * M⁻¹ * Bᵀ) - (1 / β) • (1 : Matrix m m ℝ)) 0
        (D⁻¹ * C * M⁻¹) ((1 / β) • (D⁻¹ * C * M⁻¹ * Bᵀ)) (-D⁻¹) = 1 := by
  intro M
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (posDef_bptAugMatrix hA B hα hβ).isUnit
  have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD.isUnit
  have hMM : M * M⁻¹ = 1 := mul_nonsing_inv M hM_det
  have hDD : D * D⁻¹ = 1 := mul_nonsing_inv D hD_det
  have hM_eq : A + α • (Bᵀ * B) + (1 / β) • (Bᵀ * B) = M := by
    change A + α • (Bᵀ * B) + (1 / β) • (Bᵀ * B) = bptAugMatrix A B α β
    rw [bptAugMatrix_def, add_assoc, ← add_smul]
  rw [bptQ_def, fromBlocks3_mul, ← fromBlocks3_one, fromBlocks3_ext_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.zero_mul, add_zero, Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [← smul_mul_assoc, ← add_mul, hM_eq, hMM]
  · simp only [Matrix.zero_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
    have h1 :
        (1 / β) • ((A + α • (Bᵀ * B)) * (M⁻¹ * Bᵀ)) +
          (1 / β) ^ 2 • (Bᵀ * (B * M⁻¹ * Bᵀ)) =
        (1 / β) • Bᵀ := by
      rw [sq, mul_smul, ← smul_add]
      congr 1
      calc
        (A + α • (Bᵀ * B)) * (M⁻¹ * Bᵀ) + (1 / β) • (Bᵀ * (B * M⁻¹ * Bᵀ))
            = (A + α • (Bᵀ * B)) * (M⁻¹ * Bᵀ) + ((1 / β) • (Bᵀ * B)) * (M⁻¹ * Bᵀ) := by
              rw [Matrix.smul_mul]
              simp only [Matrix.mul_assoc]
        _ = (A + α • (Bᵀ * B) + (1 / β) • (Bᵀ * B)) * (M⁻¹ * Bᵀ) := (Matrix.add_mul _ _ _).symm
        _ = Bᵀ := by rw [hM_eq, ← Matrix.mul_assoc, hMM, Matrix.one_mul]
    rw [smul_zero, add_zero, ← add_sub_assoc, h1, sub_self]
  · simp
  · simp [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, hβ.ne']
  · simp only [Matrix.zero_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.smul_mul,
      smul_sub, smul_smul, Matrix.one_mul, sq]
    have hcancel : β * (1 / β * (1 / β)) = 1 / β := by field_simp [hβ.ne']
    have hcancel2 : β * (1 / β) = 1 := mul_one_div_cancel hβ.ne'
    rw [hcancel, hcancel2, one_smul, neg_sub]
    simp [Matrix.mul_assoc]
  · simp
  · simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul]
    have hd : D * (D⁻¹ * C * M⁻¹) = C * M⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
    rw [hd, add_neg_cancel]
  · simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_smul]
    have hd : D * (D⁻¹ * C * M⁻¹ * Bᵀ) = C * M⁻¹ * Bᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
    rw [add_zero, hd, smul_neg, Matrix.mul_assoc, add_neg_cancel]
  · simp [hDD]

/-- **Nonsingularity of `\mathcal{Q}_{\mathrm{BPT}}`**: for SPD `A` and `D` and `α, β > 0`,
`bptQ A B C D α β` is invertible (without rank assumptions on `B` or `C`). -/
theorem isUnit_bptQ [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsUnit (bptQ A B C D α β) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact IsUnit.of_mul_eq_one _ (by
    rw [← Matrix.det_mul, bptQ_mul_explicitInv hA hD B C hα hβ, Matrix.det_one])

/-- Explicit matrix formula for `\mathcal{Q}_{\mathrm{BPT}}⁻¹` in `3 × 3` block form for SPD `A`
and `D` and `α, β > 0`. -/
theorem bptQ_inv_eq_fromBlocks3 [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let M := bptAugMatrix A B α β
    (bptQ A B C D α β)⁻¹ =
      fromBlocks3
        M⁻¹ ((1 / β) • (M⁻¹ * Bᵀ)) 0
        ((1 / β) • (B * M⁻¹)) (((1 / β) ^ 2) • (B * M⁻¹ * Bᵀ) - (1 / β) • (1 : Matrix m m ℝ)) 0
        (D⁻¹ * C * M⁻¹) ((1 / β) • (D⁻¹ * C * M⁻¹ * Bᵀ)) (-D⁻¹) :=
  Matrix.inv_eq_right_inv (bptQ_mul_explicitInv hA hD B C hα hβ)

/-- **Block-elimination solver equals `\mathcal{Q}_{\mathrm{BPT}}⁻¹ r`**: under `A.PosDef`,
`D.PosDef`, `α > 0`, and `β > 0`, `bptSolve` computes `(bptQ A B C D α β)⁻¹ *ᵥ r`. -/
theorem bptSolve_eq_bptQ_inv_mulVec [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (r : (n ⊕ m) ⊕ p → ℝ) :
    bptSolve A B C D α β r = (bptQ A B C D α β)⁻¹ *ᵥ r := by
  have hQ_det : IsUnit (bptQ A B C D α β).det :=
    (bptQ A B C D α β).isUnit_iff_isUnit_det.mp (isUnit_bptQ hA hD B C hα hβ)
  have h := congr_arg ((bptQ A B C D α β)⁻¹ *ᵥ ·) (bptQ_mulVec_bptSolve hA hD B C hα hβ r)
  rwa [mulVec_mulVec, nonsing_inv_mul _ hQ_det, one_mulVec] at h

/-- `dspMatrix A B C D = bptQ A B C D α β - bptL B C α β` forms a canonical nonsingular matrix
splitting (`Matrix.IsMatrixSplitting`) whenever `A` and `D` are SPD and `α, β > 0`. -/
theorem isMatrixSplitting_bpt [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (dspMatrix A B C D).IsMatrixSplitting (bptQ A B C D α β) (bptL B C α β) :=
  isMatrixSplitting_iff.mpr ⟨isUnit_bptQ hA hD B C hα hβ, dspMatrix_eq_bptQ_sub_bptL A B C D α β⟩

/-- The BPT iteration matrix `\mathcal{G}_{α,β} = \mathcal{Q}_{\mathrm{BPT}}⁻¹
\mathcal{L}_{\mathrm{BPT}}`, defined via `Matrix.splittingIterMatrix`. -/
noncomputable def bptIterMatrix [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ :=
  splittingIterMatrix (bptQ A B C D α β) (bptL B C α β)

/-- Unfolding of `bptIterMatrix` into `(bptQ A B C D α β)⁻¹ * bptL B C α β`. -/
theorem bptIterMatrix_def [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    bptIterMatrix A B C D α β = (bptQ A B C D α β)⁻¹ * bptL B C α β := by
  rw [bptIterMatrix, splittingIterMatrix_def]

/-- Equality between `bptIterMatrix` and `Matrix.splittingIterMatrix`. -/
theorem bptIterMatrix_eq_splittingIterMatrix [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    bptIterMatrix A B C D α β = splittingIterMatrix (bptQ A B C D α β) (bptL B C α β) := by
  rfl

/-- One stationary BPT iteration step `u^{(k+1)} = \mathcal{G}_{α,β} u^{(k)} +
\mathcal{Q}_{\mathrm{BPT}}⁻¹ d`, defined via `Matrix.splittingStep`. -/
noncomputable def bptStep [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ)
    (d u : (n ⊕ m) ⊕ p → ℝ) : (n ⊕ m) ⊕ p → ℝ :=
  splittingStep (bptQ A B C D α β) (bptL B C α β) d u

/-- Definitional unfolding of `bptStep` as `Matrix.splittingStep`. -/
theorem bptStep_def [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ)
    (d u : (n ⊕ m) ⊕ p → ℝ) :
    bptStep A B C D α β d u = splittingStep (bptQ A B C D α β) (bptL B C α β) d u := by
  rfl

/-- Affine expansion `bptStep A B C D α β d u = \mathcal{G}_{α,β} u + \mathcal{Q}_{\mathrm{BPT}}⁻¹
d`. -/
theorem bptStep_eq_bptIterMatrix_mulVec_add [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ)
    (d u : (n ⊕ m) ⊕ p → ℝ) :
    bptStep A B C D α β d u = bptIterMatrix A B C D α β *ᵥ u + (bptQ A B C D α β)⁻¹ *ᵥ d :=
  splittingStep_eq_splittingIterMatrix_mulVec_add (bptQ A B C D α β) (bptL B C α β) d u

/-- Left-preconditioned matrix `\mathcal{Q}_{\mathrm{BPT}}⁻¹ \tilde{\mathcal{A}}`. -/
noncomputable def bptPrecondMatrix [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ :=
  (bptQ A B C D α β)⁻¹ * dspMatrix A B C D

/-- Definitional expansion of `bptPrecondMatrix`. -/
theorem bptPrecondMatrix_def [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    bptPrecondMatrix A B C D α β = (bptQ A B C D α β)⁻¹ * dspMatrix A B C D := by
  rfl

/-- Splitting relation `1 - \mathcal{G}_{α,β} = \mathcal{Q}_{\mathrm{BPT}}⁻¹
\tilde{\mathcal{A}}` for SPD `A` and `D` and `α, β > 0`. -/
theorem one_sub_bptIterMatrix_eq_bptPrecondMatrix [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {D : Matrix p p ℝ} (hA : A.PosDef) (hD : D.PosDef)
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    1 - bptIterMatrix A B C D α β = bptPrecondMatrix A B C D α β :=
  one_sub_splittingIterMatrix (isMatrixSplitting_bpt hA hD B C hα hβ)

/-- The `2 × 2` reduced spectral block matrix `Γ` on `n ⊕ m`. -/
noncomputable def bptGamma [DecidableEq n] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  let M := bptAugMatrix A B α β
  fromBlocks
    (1 + (Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) * M⁻¹)
    ((1 / β) • ((Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) * M⁻¹ * Bᵀ))
    (B * M⁻¹)
    ((1 / β) • (B * M⁻¹ * Bᵀ))

/-- Definitional expansion of `bptGamma`. -/
theorem bptGamma_def [DecidableEq n] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    bptGamma A B C D α β =
      fromBlocks
        (1 + (Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) * (bptAugMatrix A B α β)⁻¹)
        ((1 / β) • ((Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) * (bptAugMatrix A B α β)⁻¹ * Bᵀ))
        (B * (bptAugMatrix A B α β)⁻¹)
        ((1 / β) • (B * (bptAugMatrix A B α β)⁻¹ * Bᵀ)) := by
  rfl

end BPTSplittingAndSolver

end Papers.arxiv_2608_09603
