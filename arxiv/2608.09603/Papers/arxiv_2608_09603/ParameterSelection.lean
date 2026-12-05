module

public import Papers.arxiv_2608_09603.Defs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Preconditioner Parameter Selection and Baseline Estimators

This module formalizes the parameter selection theory (Section 4) and baseline algebraic parameter
estimators (Section 5) from `arXiv:2608.09603v1`: Mehdi Makhdomi, Davod Khojasteh Salkuyeh, and
Morad Ahmadnasab, *"A block preconditioner with two parameters for double saddle point systems in
liquid crystal director modeling"*, under standard Lean axioms. All declarations reside inside
`namespace Papers.arxiv_2608_09603`.

Both the general formulas for arbitrary full-row-rank `B` and the Section 1 unit-director
specializations under `B * Bᵀ = 1` (used in the Frobenius approximation `Φ(α, β)` and Eq. (54))
are formalized together with a counterexample when `B * Bᵀ ≠ 1`; see
`README.md#formalization-notes`.

## Main declarations

- `bptQ_sub_dspMatrix_eq_bptL`, `frobenius_norm_sq_bptQ_sub_dspMatrix`,
  `frobenius_norm_sq_bptQ_sub_dspMatrix_of_mul_transpose_eq_one`,
  `frobenius_norm_sq_bptQ_sub_dspMatrix_ne_of_mul_transpose_ne_one`: Frobenius approximation
  identities and `B * Bᵀ ≠ 1` counterexample.
- `trace_bptPrecondMatrix_sub_one`, `trace_bptGamma_sub_one`: preconditioned shift trace reduction.
- `bptAlphaEst`, `bptAlphaEst_eq_div_trace_mul_transpose`,
  `bptAlphaEst_eq_div_card_of_mul_transpose_eq_one`, `trace_sub_bptAlphaEst_smul_eq_zero`,
  `sq_trace_sub_bptAlphaEst_smul_le`, `bptAlphaEst_nonneg`, `bptAlphaEst_pos`: estimator
  `α_est^BPT`, three-way chain under `B * Bᵀ = 1`, trace vanishing, and positivity.
- `mul_bptAugMatrix_inv_mul_transpose_mul_one_add`, `mul_bptAugMatrix_inv_mul_transpose_eq`,
  `one_div_smul_mul_bptAugMatrix_inv_mul_transpose_eq_iff`, `bptBetaEst`,
  `trace_eq_iff_eq_bptBetaEst`, `bptBetaEst_pos`: Sherman–Morrison–Woodbury Schur-complement
  relation, estimator `β_est^BPT`, trace characterization, and strict positivity on `θ ∈ (0, 1)`.
- `tpbtAlphaEst`, `tpbtBetaEst`, `butAlphaEst`, `butBetaEst`: baseline TPBT and BUT parameter
  estimators with `_def` and positivity theorems.

## Source correspondence (`arXiv:2608.09603v1`)

- Section 4, Frobenius approximation `Φ(α, β)`: `frobenius_norm_sq_bptQ_sub_dspMatrix` and
  `B * Bᵀ = 1` / `B * Bᵀ ≠ 1` cases.
- Section 4, Eqs. (51)–(53): `trace_bptPrecondMatrix_sub_one`, `trace_bptGamma_sub_one`.
- Section 4, Eq. (54): `bptAlphaEst` and trace/positivity theorems.
- Section 4, Eq. (55): Sherman–Morrison–Woodbury theorems and `bptBetaEst`.
- Section 5: `tpbtAlphaEst`, `tpbtBetaEst`, `butAlphaEst`, `butBetaEst`.
-/

public section

namespace Papers.arxiv_2608_09603

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Frobenius Norm Approximation Identities -/

/-- Subtracting `dspMatrix` from `bptQ` yields the splitting remainder matrix `bptL`. -/
theorem bptQ_sub_dspMatrix_eq_bptL {n m p R : Type*} [Fintype m] [DecidableEq m] [Ring R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix p n R) (D : Matrix p p R) (α β : R) :
    bptQ A B C D α β - dspMatrix A B C D = bptL B C α β := by
  rw [dspMatrix_eq_bptQ_sub_bptL, sub_sub_cancel]

private lemma frobenius_norm_sq {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    ‖M‖ ^ 2 = ∑ i : I, ∑ j : J, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : I, ∑ j : J, ‖M i j‖ ^ (2 : ℝ)) = ∑ i : I, ∑ j : J, (M i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma frobenius_norm_sq_eq_trace_transpose_mul {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply, sq]

private lemma frobenius_norm_sq_fromBlocks3_sparse {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] (A₁₁ : Matrix n n ℝ) (A₁₃ : Matrix n p ℝ) (A₂₂ : Matrix m m ℝ) :
    ‖(fromBlocks3 A₁₁ 0 A₁₃ 0 A₂₂ 0 0 0 0 : Matrix ((n ⊕ m) ⊕ p) ((n ⊕ m) ⊕ p) ℝ)‖ ^ 2 =
      ‖A₁₁‖ ^ 2 + ‖A₁₃‖ ^ 2 + ‖A₂₂‖ ^ 2 := by
  simp only [frobenius_norm_sq, Fintype.sum_sum_type, fromBlocks3_apply₁₁, fromBlocks3_apply₁₂,
    fromBlocks3_apply₁₃, fromBlocks3_apply₂₁, fromBlocks3_apply₂₂, fromBlocks3_apply₂₃,
    fromBlocks3_apply₃₁, fromBlocks3_apply₃₂, fromBlocks3_apply₃₃, Matrix.zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib]
  ring

/-- When `B * Bᵀ = 1`, `Bᵀ * B` has squared Frobenius norm `Fintype.card m`. -/
theorem frobenius_norm_sq_transpose_mul_self_of_mul_transpose_eq_one {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq m] {B : Matrix m n ℝ} (hB : B * Bᵀ = 1) :
    ‖Bᵀ * B‖ ^ 2 = (Fintype.card m : ℝ) := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul]
  have hprod : (Bᵀ * B)ᵀ * (Bᵀ * B) = Bᵀ * B := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B Bᵀ B, hB, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_comm, hB, Matrix.trace_one]

section FrobeniusMain
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m]

/-- General squared Frobenius norm identity for `bptQ A B C D α β - dspMatrix A B C D`. -/
theorem frobenius_norm_sq_bptQ_sub_dspMatrix (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    ‖bptQ A B C D α β - dspMatrix A B C D‖ ^ 2 =
      α ^ 2 * ‖Bᵀ * B‖ ^ 2 + β ^ 2 * (Fintype.card m : ℝ) + ‖C‖ ^ 2 := by
  rw [bptQ_sub_dspMatrix_eq_bptL, bptL_def, frobenius_norm_sq_fromBlocks3_sparse]
  have h11 : ‖α • (Bᵀ * B)‖ ^ 2 = α ^ 2 * ‖Bᵀ * B‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h13 : ‖-Cᵀ‖ ^ 2 = ‖C‖ ^ 2 := by rw [norm_neg, Matrix.frobenius_norm_transpose]
  have h22 : ‖-(β • (1 : Matrix m m ℝ))‖ ^ 2 = β ^ 2 * (Fintype.card m : ℝ) := by
    have hone : ‖(1 : Matrix m m ℝ)‖ ^ 2 = (Fintype.card m : ℝ) := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul, transpose_one, Matrix.mul_one, Matrix.trace_one]
    rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hone]
  rw [h11, h13, h22]; ring

/-- When `B * Bᵀ = 1`, `‖bptQ - dspMatrix‖ ^ 2 = (α ^ 2 + β ^ 2) * card m + ‖C‖ ^ 2`. -/
theorem frobenius_norm_sq_bptQ_sub_dspMatrix_of_mul_transpose_eq_one (A : Matrix n n ℝ)
    {B : Matrix m n ℝ} (hB : B * Bᵀ = 1) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    ‖bptQ A B C D α β - dspMatrix A B C D‖ ^ 2 =
      (α ^ 2 + β ^ 2) * (Fintype.card m : ℝ) + ‖C‖ ^ 2 := by
  rw [frobenius_norm_sq_bptQ_sub_dspMatrix,
    frobenius_norm_sq_transpose_mul_self_of_mul_transpose_eq_one hB]; ring

end FrobeniusMain

/-- Counterexample on `Fin 4`/`Fin 1`/`Fin 2` (`B = Matrix.of ![![2, 0, 0, 0]]`, `B * Bᵀ` diagonal,
`IsRankDeficient C`) showing `(α ^ 2 + β ^ 2) * card m + ‖C‖ ^ 2` fails when `B * Bᵀ ≠ 1`. -/
theorem frobenius_norm_sq_bptQ_sub_dspMatrix_ne_of_mul_transpose_ne_one :
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1
    let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![2, 0, 0, 0]]
    let C : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.PosDef ∧ D.PosDef ∧ B.HasFullRowRank ∧ B * Bᵀ = diagonal ![4] ∧ B * Bᵀ ≠ 1 ∧
      C ≠ 0 ∧ IsRankDeficient C ∧
      ‖bptQ A B C D 1 1 - dspMatrix A B C D‖ ^ 2 ≠
        ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) * (Fintype.card (Fin 1) : ℝ) + ‖C‖ ^ 2 := by
  intro A B C D
  have hB_rank : B.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]; intro y; refine ⟨![y 0 / 2, 0, 0, 0], ?_⟩
    ext i; fin_cases i; simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hBBt : B * Bᵀ = diagonal ![4] := by
    ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hBBt_ne : B * Bᵀ ≠ 1 := fun h ↦ by
    have h00 := congr_arg (fun M ↦ M 0 0) h; rw [hBBt] at h00; norm_num at h00
  have hC_ne : C ≠ 0 := fun h ↦ by
    have h00 : C 0 0 = 0 := by rw [h]; rfl
    simp [C] at h00
  have hC_def : IsRankDeficient C := by
    rw [isRankDeficient_iff]; change C.rank < min 2 4
    have hlt : C.rank < 2 := by
      by_contra hge; push Not at hge
      have hle : C.rank ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
        Submodule.finrank_le (LinearMap.range C.mulVecLin)
      have hfin2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
      have heq : Module.finrank ℝ (LinearMap.range C.mulVecLin) =
          Module.finrank ℝ (Fin 2 → ℝ) := by change C.rank = _; omega
      have htop := Submodule.eq_top_of_finrank_eq heq
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top (x := ![(0 : ℝ), 1]))
      have hx1 : (C *ᵥ x) 1 = 1 := congr_fun hx 1
      simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hx1
    omega
  have hBtB_norm : ‖Bᵀ * B‖ ^ 2 = 16 := by
    rw [frobenius_norm_sq]; simp [B, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, hB_rank, hBBt, hBBt_ne, hC_ne, hC_def, ?_⟩
  rw [frobenius_norm_sq_bptQ_sub_dspMatrix, hBtB_norm]
  simp only [Fintype.card_fin, Nat.cast_one]; linarith

/-! ### 2. Preconditioned Trace Reduction and Alpha Estimator -/

private lemma posDef_diag_pos {I : Type*} [Finite I] {M : Matrix I I ℝ} (hM : M.PosDef)
    (i : I) : 0 < M i i := by
  classical
  have := Fintype.ofFinite I
  have hne : (Pi.single i 1 : I → ℝ) ≠ 0 :=
    fun h ↦ one_ne_zero (α := ℝ) (by simpa using congr_fun h i)
  simpa [Matrix.mulVec_single, mul_one] using hM.dotProduct_mulVec_pos hne

private lemma posDef_diagPart {I : Type*} [Finite I] [DecidableEq I] {M : Matrix I I ℝ}
    (hM : M.PosDef) : M.diagPart.PosDef := by
  have := Fintype.ofFinite I
  rw [diagPart_def, posDef_diagonal_iff]; exact fun i ↦ posDef_diag_pos hM i

private lemma posDef_trace_pos {I : Type*} [Fintype I] [Nonempty I] {M : Matrix I I ℝ}
    (hM : M.PosDef) : 0 < M.trace :=
  Finset.sum_pos (fun i _ ↦ posDef_diag_pos hM i) Finset.univ_nonempty

private lemma trace_transpose_mul_posSemidef_mul_nonneg {n p : Type*} [Fintype n] [Fintype p]
    {P : Matrix p p ℝ} (hP : P.PosSemidef) (C : Matrix p n ℝ) : 0 ≤ (Cᵀ * P * C).trace := by
  have hpsd : (Cᵀ * P * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same C
  refine Finset.sum_nonneg fun j _ ↦ ?_
  classical
  simpa [Matrix.diag_apply, Matrix.mulVec_single, mul_one] using
    hpsd.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))

private lemma trace_transpose_mul_posDef_mul_pos {n p : Type*} [Fintype n] [Fintype p]
    {P : Matrix p p ℝ} (hP : P.PosDef) {C : Matrix p n ℝ} (hC : C ≠ 0) :
    0 < (Cᵀ * P * C).trace := by
  have hne : ∃ k : p, ∃ j : n, C k j ≠ 0 := by
    by_contra hall; push Not at hall; exact hC (Matrix.ext hall)
  obtain ⟨k₀, j₀, hkj⟩ := hne
  have hcol_ne : (fun k : p ↦ C k j₀) ≠ 0 := fun h0 ↦ hkj (congr_fun h0 k₀)
  have hdiag_eq : ∀ j : n, (Cᵀ * P * C) j j = (fun k ↦ C k j) ⬝ᵥ (P *ᵥ fun k ↦ C k j) := fun j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · simpa [Matrix.diag_apply, hdiag_eq, star_trivial] using
      hP.posSemidef.dotProduct_mulVec_nonneg (fun k ↦ C k j)
  · simpa [Matrix.diag_apply, hdiag_eq, star_trivial] using hP.dotProduct_mulVec_pos hcol_ne

private lemma trace_fromBlocks_eq {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I I ℝ) (Y : Matrix I J ℝ) (Z : Matrix J I ℝ) (W : Matrix J J ℝ) :
    (fromBlocks X Y Z W).trace = X.trace + W.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

section TraceReduction
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p]

/-- Trace identity `(bptPrecondMatrix A B C D α β - 1).trace = (bptGamma A B C D α β - 1).trace`
for symmetric positive definite `A` and `D` and `α, β > 0`. -/
theorem trace_bptPrecondMatrix_sub_one {A : Matrix n n ℝ} {D : Matrix p p ℝ}
    (hA : A.PosDef) (hD : D.PosDef) (B : Matrix m n ℝ) (C : Matrix p n ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (bptPrecondMatrix A B C D α β - 1).trace = (bptGamma A B C D α β - 1).trace := by
  have htr_prod : (dspMatrix A B C D * (bptQ A B C D α β)⁻¹).trace =
      (bptGamma A B C D α β).trace + (Fintype.card p : ℝ) := by
    rw [dspMatrix_def, bptQ_inv_eq_fromBlocks3 hA hD B C hα hβ, fromBlocks3_mul, fromBlocks3_def,
      trace_fromBlocks_eq, trace_fromBlocks_eq, bptGamma_def, trace_fromBlocks_eq]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    set M := bptAugMatrix A B α β
    have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (posDef_bptAugMatrix hA B hα hβ).isUnit
    have hD_det : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD.isUnit
    have h11 : A * M⁻¹ + Bᵀ * ((1 / β) • (B * M⁻¹)) + Cᵀ * (D⁻¹ * C * M⁻¹) =
        1 + (Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) * M⁻¹ := by
      have hA_eq : A + (1 / β) • (Bᵀ * B) + Cᵀ * D⁻¹ * C = M + (Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) := by
        change _ = bptAugMatrix A B α β + _; rw [bptAugMatrix_def, add_smul]; abel
      calc
        A * M⁻¹ + Bᵀ * ((1 / β) • (B * M⁻¹)) + Cᵀ * (D⁻¹ * C * M⁻¹)
            = (A + (1 / β) • (Bᵀ * B) + Cᵀ * D⁻¹ * C) * M⁻¹ := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 + (Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) * M⁻¹ := by
              rw [hA_eq, Matrix.add_mul, mul_nonsing_inv M hM_det]
    have h22 : B * ((1 / β) • (M⁻¹ * Bᵀ)) = (1 / β) • (B * M⁻¹ * Bᵀ) := by
      simp [Matrix.mul_smul, Matrix.mul_assoc]
    have h33 : (-D) * (-D⁻¹) = (1 : Matrix p p ℝ) := by simp [mul_nonsing_inv D hD_det]
    rw [h11, h22, h33, Matrix.trace_one]
  rw [bptPrecondMatrix_def, Matrix.trace_sub, Matrix.trace_mul_comm, htr_prod, Matrix.trace_sub,
    Matrix.trace_one, Matrix.trace_one, Fintype.card_sum, Nat.cast_add]; ring

/-- Diagonal-block trace decomposition of `(bptGamma A B C D α β - 1).trace`. -/
theorem trace_bptGamma_sub_one
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α β : ℝ) :
    (bptGamma A B C D α β - 1).trace =
      ((Cᵀ * D⁻¹ * C - α • (Bᵀ * B)) * (bptAugMatrix A B α β)⁻¹).trace +
        ((1 / β) • (B * (bptAugMatrix A B α β)⁻¹ * Bᵀ) - 1).trace := by
  rw [Matrix.trace_sub, bptGamma_def, trace_fromBlocks_eq, ← Matrix.fromBlocks_one,
    trace_fromBlocks_eq, Matrix.trace_add, Matrix.trace_sub]; ring

end TraceReduction

private lemma trace_transpose_mul_self_pos {n m : Type*} [Fintype n] [Fintype m] [Nonempty m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) : 0 < (Bᵀ * B).trace := by
  rw [Matrix.trace_mul_comm]; exact posDef_trace_pos hB.posDef_mul_transpose

section AlphaEstimator
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]

/-- Algebraic parameter estimator `α_est^BPT = tr(Cᵀ * D.diagPart⁻¹ * C) / tr(Bᵀ * B)`. -/
noncomputable def bptAlphaEst (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) : ℝ :=
  (Cᵀ * D.diagPart⁻¹ * C).trace / (Bᵀ * B).trace

/-- Definitional expansion of `bptAlphaEst`. -/
theorem bptAlphaEst_def (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) :
    bptAlphaEst B C D = (Cᵀ * D.diagPart⁻¹ * C).trace / (Bᵀ * B).trace := by rfl

/-- Cyclic trace identity `bptAlphaEst B C D = (Cᵀ * D.diagPart⁻¹ * C).trace / (B * Bᵀ).trace`. -/
theorem bptAlphaEst_eq_div_trace_mul_transpose
    (B : Matrix m n ℝ) (C : Matrix p n ℝ) (D : Matrix p p ℝ) :
    bptAlphaEst B C D = (Cᵀ * D.diagPart⁻¹ * C).trace / (B * Bᵀ).trace := by
  rw [bptAlphaEst_def, Matrix.trace_mul_comm Bᵀ B]

/-- Three-way equality chain for `bptAlphaEst` when `B * Bᵀ = 1`. -/
theorem bptAlphaEst_eq_div_card_of_mul_transpose_eq_one [DecidableEq m]
    {B : Matrix m n ℝ} (hB : B * Bᵀ = 1) (C : Matrix p n ℝ) (D : Matrix p p ℝ) :
    bptAlphaEst B C D = (Cᵀ * D.diagPart⁻¹ * C).trace / (B * Bᵀ).trace ∧
      (Cᵀ * D.diagPart⁻¹ * C).trace / (B * Bᵀ).trace =
        (Cᵀ * D.diagPart⁻¹ * C).trace / (Fintype.card m : ℝ) := by
  refine ⟨bptAlphaEst_eq_div_trace_mul_transpose B C D, ?_⟩; rw [hB, Matrix.trace_one]

/-- Direct evaluation `bptAlphaEst B C D = (Cᵀ * D.diagPart⁻¹ * C).trace / card m` when
`B * Bᵀ = 1`. -/
theorem bptAlphaEst_of_mul_transpose_eq_one [DecidableEq m]
    {B : Matrix m n ℝ} (hB : B * Bᵀ = 1) (C : Matrix p n ℝ) (D : Matrix p p ℝ) :
    bptAlphaEst B C D = (Cᵀ * D.diagPart⁻¹ * C).trace / (Fintype.card m : ℝ) :=
  (bptAlphaEst_eq_div_card_of_mul_transpose_eq_one hB C D).1.trans
    (bptAlphaEst_eq_div_card_of_mul_transpose_eq_one hB C D).2

/-- Exact vanishing `(Cᵀ * D.diagPart⁻¹ * C - bptAlphaEst B C D • (Bᵀ * B)).trace = 0` under
`[Nonempty m]` and `B.HasFullRowRank`. -/
theorem trace_sub_bptAlphaEst_smul_eq_zero [Nonempty m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) (C : Matrix p n ℝ) (D : Matrix p p ℝ) :
    (Cᵀ * D.diagPart⁻¹ * C - bptAlphaEst B C D • (Bᵀ * B)).trace = 0 := by
  have htr : (Bᵀ * B).trace ≠ 0 := (trace_transpose_mul_self_pos hB).ne'
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, bptAlphaEst_def, div_mul_cancel₀ _ htr,
    sub_self]

/-- Uniqueness characterization of `bptAlphaEst` as the zero of the diagonal-approximated trace. -/
theorem trace_sub_smul_eq_zero_iff_eq_bptAlphaEst [Nonempty m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α : ℝ) :
    (Cᵀ * D.diagPart⁻¹ * C - α • (Bᵀ * B)).trace = 0 ↔ α = bptAlphaEst B C D := by
  have htr : (Bᵀ * B).trace ≠ 0 := (trace_transpose_mul_self_pos hB).ne'
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_eq_zero, bptAlphaEst_def,
    eq_div_iff htr, eq_comm]

/-- Global minimization of the squared trace residual at `α = bptAlphaEst B C D`. -/
theorem sq_trace_sub_bptAlphaEst_smul_le [Nonempty m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) (C : Matrix p n ℝ) (D : Matrix p p ℝ) (α : ℝ) :
    ((Cᵀ * D.diagPart⁻¹ * C - bptAlphaEst B C D • (Bᵀ * B)).trace) ^ 2 ≤
      ((Cᵀ * D.diagPart⁻¹ * C - α • (Bᵀ * B)).trace) ^ 2 := by
  rw [trace_sub_bptAlphaEst_smul_eq_zero hB C D, zero_pow two_ne_zero]; exact sq_nonneg _

/-- Nonnegativity of `bptAlphaEst B C D` for symmetric positive definite `D`. -/
theorem bptAlphaEst_nonneg (B : Matrix m n ℝ) (C : Matrix p n ℝ) {D : Matrix p p ℝ}
    (hD : D.PosDef) : 0 ≤ bptAlphaEst B C D := by
  classical
  rw [bptAlphaEst_def]
  have hden : 0 ≤ (Bᵀ * B).trace := by
    simpa only [Matrix.mul_one] using
      trace_transpose_mul_posSemidef_mul_nonneg Matrix.PosDef.one.posSemidef B
  exact div_nonneg (trace_transpose_mul_posSemidef_mul_nonneg (posDef_diagPart hD).inv.posSemidef C)
    hden

/-- Strict positivity of `bptAlphaEst B C D` for `[Nonempty m]`, `B.HasFullRowRank`, `C ≠ 0`, and
`D.PosDef`. -/
theorem bptAlphaEst_pos [Nonempty m] {B : Matrix m n ℝ} (hB : B.HasFullRowRank)
    {C : Matrix p n ℝ} (hC : C ≠ 0) {D : Matrix p p ℝ} (hD : D.PosDef) :
    0 < bptAlphaEst B C D := by
  rw [bptAlphaEst_def]
  exact div_pos (trace_transpose_mul_posDef_mul_pos (posDef_diagPart hD).inv hC)
    (trace_transpose_mul_self_pos hB)
end AlphaEstimator

/-! ### 3. Sherman–Morrison–Woodbury Identity and Beta Estimator -/

private lemma posDef_one_add_smul_mul_inv_mul_transpose {n m : Type*} [Fintype n] [Finite m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) : (1 + γ • (B * A⁻¹ * Bᵀ)).PosDef := by
  have := Fintype.ofFinite m
  have hBABt : (B * A⁻¹ * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hA.inv.posSemidef.conjTranspose_mul_mul_same Bᵀ
  exact Matrix.PosDef.one.add_posSemidef (hBABt.smul hγ)

section WoodburyAndBetaEstimator
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Exact Sherman–Morrison–Woodbury Schur-complement factor identity for `A.PosDef` and
`α, β > 0`. -/
theorem mul_bptAugMatrix_inv_mul_transpose_mul_one_add [DecidableEq m] {A : Matrix n n ℝ}
    (hA : A.PosDef) (B : Matrix m n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (B * (bptAugMatrix A B α β)⁻¹ * Bᵀ) * (1 + (α + 1 / β) • (B * A⁻¹ * Bᵀ)) = B * A⁻¹ * Bᵀ := by
  set M := bptAugMatrix A B α β
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (posDef_bptAugMatrix hA B hα hβ).isUnit
  calc (B * M⁻¹ * Bᵀ) * (1 + (α + 1 / β) • (B * A⁻¹ * Bᵀ))
      = B * M⁻¹ * (A * A⁻¹) * Bᵀ + B * M⁻¹ * ((α + 1 / β) • (Bᵀ * B)) * A⁻¹ * Bᵀ := by
        rw [mul_nonsing_inv A hA_det, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = B * M⁻¹ * (A + (α + 1 / β) • (Bᵀ * B)) * A⁻¹ * Bᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = B * (M⁻¹ * M) * A⁻¹ * Bᵀ := by rw [← bptAugMatrix_def]; simp only [M, Matrix.mul_assoc]
    _ = B * A⁻¹ * Bᵀ := by rw [nonsing_inv_mul M hM_det, Matrix.mul_one]

/-- Resolved Sherman–Morrison–Woodbury identity for `B * (bptAugMatrix A B α β)⁻¹ * Bᵀ`. -/
theorem mul_bptAugMatrix_inv_mul_transpose_eq [DecidableEq m] {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    B * (bptAugMatrix A B α β)⁻¹ * Bᵀ =
      (B * A⁻¹ * Bᵀ) * (1 + (α + 1 / β) • (B * A⁻¹ * Bᵀ))⁻¹ := by
  set S : Matrix m m ℝ := 1 + (α + 1 / β) • (B * A⁻¹ * Bᵀ)
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp
    (posDef_one_add_smul_mul_inv_mul_transpose hA B (by positivity)).isUnit
  have h := congr_arg (· * S⁻¹) (mul_bptAugMatrix_inv_mul_transpose_mul_one_add hA B hα hβ)
  rwa [Matrix.mul_assoc _ S S⁻¹, mul_nonsing_inv S hS_det, Matrix.mul_one] at h

/-- Equivalence `(1 / β) • (B * M⁻¹ * Bᵀ) = (1 - θ) • 1 ↔
B * A⁻¹ * Bᵀ = (β * (1 - θ)) • (1 + (α + 1 / β) • (B * A⁻¹ * Bᵀ))`. -/
theorem one_div_smul_mul_bptAugMatrix_inv_mul_transpose_eq_iff [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : ℝ) :
    (1 / β) • (B * (bptAugMatrix A B α β)⁻¹ * Bᵀ) = (1 - θ) • (1 : Matrix m m ℝ) ↔
      B * A⁻¹ * Bᵀ = (β * (1 - θ)) • (1 + (α + 1 / β) • (B * A⁻¹ * Bᵀ)) := by
  set M := bptAugMatrix A B α β; set S : Matrix m m ℝ := 1 + (α + 1 / β) • (B * A⁻¹ * Bᵀ)
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp
    (posDef_one_add_smul_mul_inv_mul_transpose hA B (by positivity)).isUnit
  have hmul := mul_bptAugMatrix_inv_mul_transpose_mul_one_add hA B hα hβ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congr_arg (β • ·) h
    rw [smul_smul, mul_one_div_cancel hβ.ne', one_smul, smul_smul] at h1
    rw [← hmul, h1, Matrix.smul_mul, Matrix.one_mul]
  · have heq : (B * M⁻¹ * Bᵀ) * S = ((β * (1 - θ)) • (1 : Matrix m m ℝ)) * S := by
      rw [hmul, h, Matrix.smul_mul, Matrix.one_mul]
    have hBM := congr_arg (· * S⁻¹) heq
    rw [Matrix.mul_assoc _ S S⁻¹, Matrix.mul_assoc _ S S⁻¹, mul_nonsing_inv S hS_det,
      Matrix.mul_one, Matrix.mul_one] at hBM
    rw [hBM, smul_smul]; congr 1; field_simp [hβ.ne']

/-- Algebraic parameter estimator `β_est^BPT` using `A.diagPart`. -/
noncomputable def bptBetaEst (A : Matrix n n ℝ) (B : Matrix m n ℝ) (α θ : ℝ) : ℝ :=
  (θ * (B * A.diagPart⁻¹ * Bᵀ).trace) /
    ((1 - θ) * ((Fintype.card m : ℝ) + α * (B * A.diagPart⁻¹ * Bᵀ).trace))

/-- Definitional expansion of `bptBetaEst`. -/
theorem bptBetaEst_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) (α θ : ℝ) :
    bptBetaEst A B α θ = (θ * (B * A.diagPart⁻¹ * Bᵀ).trace) /
      ((1 - θ) * ((Fintype.card m : ℝ) + α * (B * A.diagPart⁻¹ * Bᵀ).trace)) := by rfl

/-- Exact trace-level equivalence characterizing `bptBetaEst`. -/
theorem trace_eq_iff_eq_bptBetaEst [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    {α β θ : ℝ} (hβ : β ≠ 0) (hθ : 1 - θ ≠ 0)
    (hden : (Fintype.card m : ℝ) + α * (B * A.diagPart⁻¹ * Bᵀ).trace ≠ 0) :
    (B * A.diagPart⁻¹ * Bᵀ).trace =
        ((β * (1 - θ)) • (1 + (α + 1 / β) • (B * A.diagPart⁻¹ * Bᵀ))).trace ↔
      β = bptBetaEst A B α θ := by
  set t := (B * A.diagPart⁻¹ * Bᵀ).trace; set mc := (Fintype.card m : ℝ)
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, bptBetaEst_def]
  change t = β * (1 - θ) * (mc + (α + 1 / β) * t) ↔ β = θ * t / ((1 - θ) * (mc + α * t))
  have hrhs : β * (1 - θ) * (mc + (α + 1 / β) * t) =
      β * ((1 - θ) * (mc + α * t)) + (1 - θ) * t := by
    have h1 : β * (α + 1 / β) = β * α + 1 := by rw [mul_add, mul_one_div_cancel hβ]
    calc β * (1 - θ) * (mc + (α + 1 / β) * t)
        = (1 - θ) * (β * mc + (β * (α + 1 / β)) * t) := by ring
      _ = (1 - θ) * (β * mc + (β * α + 1) * t) := by rw [h1]
      _ = β * ((1 - θ) * (mc + α * t)) + (1 - θ) * t := by ring
  rw [hrhs, eq_div_iff (mul_ne_zero hθ hden)]; constructor <;> intro h <;> linarith

/-- Strict positivity `0 < bptBetaEst A B α θ` for `[Nonempty m]`, `A.PosDef`,
`B.HasFullRowRank`, `0 ≤ α`, and `θ ∈ Set.Ioo 0 1`. -/
theorem bptBetaEst_pos [Nonempty m] {A : Matrix n n ℝ} (hA : A.PosDef)
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) {α θ : ℝ} (hα : 0 ≤ α)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : 0 < bptBetaEst A B α θ := by
  rw [bptBetaEst_def]
  have htr := posDef_trace_pos (hB.posDef_mul_inv_mul_transpose (posDef_diagPart hA))
  have hmc : 0 < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden := add_pos_of_pos_of_nonneg hmc (mul_nonneg hα htr.le)
  exact div_pos (mul_pos hθ.1 htr) (mul_pos (sub_pos.mpr hθ.2) hden)
end WoodburyAndBetaEstimator

/-! ### 4. Baseline TPBT and BUT Parameter Estimators -/

section BaselineTPBTBeta
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Baseline TPBT second parameter estimator `β_est^TPBT = tr(A.diagPart⁻¹)`. -/
noncomputable def tpbtBetaEst (A : Matrix n n ℝ) : ℝ := (A.diagPart⁻¹).trace

/-- Definitional expansion of `tpbtBetaEst`. -/
theorem tpbtBetaEst_def (A : Matrix n n ℝ) : tpbtBetaEst A = (A.diagPart⁻¹).trace := by rfl

/-- Strict positivity of `tpbtBetaEst A` for `[Nonempty n]` and `A.PosDef`. -/
theorem tpbtBetaEst_pos [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    0 < tpbtBetaEst A := by
  rw [tpbtBetaEst_def]; exact posDef_trace_pos (posDef_diagPart hA).inv

end BaselineTPBTBeta

section BaselineAlpha
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Baseline TPBT first parameter estimator `α_est^TPBT = tr(B * A.diagPart⁻¹ * Bᵀ) / card m`. -/
noncomputable def tpbtAlphaEst (A : Matrix n n ℝ) (B : Matrix m n ℝ) : ℝ :=
  (B * A.diagPart⁻¹ * Bᵀ).trace / (Fintype.card m : ℝ)

/-- Definitional expansion of `tpbtAlphaEst`. -/
theorem tpbtAlphaEst_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) :
    tpbtAlphaEst A B = (B * A.diagPart⁻¹ * Bᵀ).trace / (Fintype.card m : ℝ) := by rfl

/-- Strict positivity of `tpbtAlphaEst A B` for `[Nonempty m]`, `A.PosDef`, and
`B.HasFullRowRank`. -/
theorem tpbtAlphaEst_pos [Nonempty m] {A : Matrix n n ℝ} (hA : A.PosDef)
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) : 0 < tpbtAlphaEst A B := by
  rw [tpbtAlphaEst_def]
  exact div_pos (posDef_trace_pos (hB.posDef_mul_inv_mul_transpose (posDef_diagPart hA)))
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- Baseline BUT first parameter estimator
`α_est^BUT = (ε / (card m * (1 - ε))) * tr(B * A.diagPart⁻¹ * Bᵀ)`. -/
noncomputable def butAlphaEst (A : Matrix n n ℝ) (B : Matrix m n ℝ) (ε : ℝ) : ℝ :=
  (ε / ((Fintype.card m : ℝ) * (1 - ε))) * (B * A.diagPart⁻¹ * Bᵀ).trace

/-- Definitional expansion of `butAlphaEst`. -/
theorem butAlphaEst_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) (ε : ℝ) :
    butAlphaEst A B ε =
      (ε / ((Fintype.card m : ℝ) * (1 - ε))) * (B * A.diagPart⁻¹ * Bᵀ).trace := by rfl

/-- Identity `butAlphaEst A B ε = (ε / (1 - ε)) * tpbtAlphaEst A B`. -/
theorem butAlphaEst_eq_div_mul_tpbtAlphaEst (A : Matrix n n ℝ) (B : Matrix m n ℝ) (ε : ℝ) :
    butAlphaEst A B ε = (ε / (1 - ε)) * tpbtAlphaEst A B := by
  rw [butAlphaEst_def, tpbtAlphaEst_def, div_mul_eq_mul_div, div_mul_div_comm,
    mul_comm (Fintype.card m : ℝ)]

/-- Strict positivity of `butAlphaEst A B ε` for `[Nonempty m]`, `A.PosDef`, `B.HasFullRowRank`,
and `ε ∈ Set.Ioo 0 1`. -/
theorem butAlphaEst_pos [Nonempty m] {A : Matrix n n ℝ} (hA : A.PosDef)
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < butAlphaEst A B ε := by
  rw [butAlphaEst_eq_div_mul_tpbtAlphaEst]
  exact mul_pos (div_pos hε.1 (sub_pos.mpr hε.2)) (tpbtAlphaEst_pos hA hB)

end BaselineAlpha

section BaselineBUTBeta
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]

/-- Baseline BUT second parameter estimator
`β_est^BUT = (1 / card m) * tr(C * (A + (1 / β) • (Bᵀ * B)).diagPart⁻¹ * Cᵀ)`. -/
noncomputable def butBetaEst (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (β : ℝ) : ℝ :=
  (1 / (Fintype.card m : ℝ)) * (C * (A + (1 / β) • (Bᵀ * B)).diagPart⁻¹ * Cᵀ).trace

/-- Definitional expansion of `butBetaEst`. -/
theorem butBetaEst_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix p n ℝ) (β : ℝ) :
    butBetaEst A B C β = (1 / (Fintype.card m : ℝ)) *
      (C * (A + (1 / β) • (Bᵀ * B)).diagPart⁻¹ * Cᵀ).trace := by rfl

/-- Nonnegativity of `butBetaEst A B C β` for `A.PosDef` and `β > 0`. -/
theorem butBetaEst_nonneg {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix p n ℝ)
    {β : ℝ} (hβ : 0 < β) : 0 ≤ butBetaEst A B C β := by
  rw [butBetaEst_def]
  have hSA := posDef_add_smul_transpose_mul_self hA B (show 0 ≤ 1 / β by positivity)
  have htr : 0 ≤ (C * (A + (1 / β) • (Bᵀ * B)).diagPart⁻¹ * Cᵀ).trace := by
    simpa only [transpose_transpose] using
      trace_transpose_mul_posSemidef_mul_nonneg (posDef_diagPart hSA).inv.posSemidef Cᵀ
  exact mul_nonneg (by positivity) htr

/-- Strict positivity of `butBetaEst A B C β` for `[Nonempty m]`, `A.PosDef`, `C ≠ 0`, and
`β > 0`. -/
theorem butBetaEst_pos [Nonempty m] {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ)
    {C : Matrix p n ℝ} (hC : C ≠ 0) {β : ℝ} (hβ : 0 < β) : 0 < butBetaEst A B C β := by
  rw [butBetaEst_def]
  have hSA := posDef_add_smul_transpose_mul_self hA B (show 0 ≤ 1 / β by positivity)
  have hCt_ne : Cᵀ ≠ 0 := fun h ↦ hC (by rw [← transpose_transpose C, h, transpose_zero])
  have htr : 0 < (C * (A + (1 / β) • (Bᵀ * B)).diagPart⁻¹ * Cᵀ).trace := by
    simpa only [transpose_transpose] using
      trace_transpose_mul_posDef_mul_pos (posDef_diagPart hSA).inv hCt_ne
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) htr
end BaselineBUTBeta

end Papers.arxiv_2608_09603
