module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Citro, Davide Palitta, "Residual
   Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of
   BoostConv", arXiv:2603.20749 (v2), https://arxiv.org/abs/2603.20749. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20749.BroydenEquivalence
public import Papers.arxiv_2603_20749.GivensDowndating

/-!
# Robust BoostConv via Sequential Givens QR Downdating and Updating

This module formalizes the QR-downdated and thresholded Gram-Schmidt `Robust BoostConv` algorithm
from Section 3.1 (`Stabilized`, `alg:stabilizedBoostConv`, and `remark_stabilizedBoost`) of
`arXiv:2603.20749v2` under standard Lean axioms. The state definitions (`RobustBoostConvState`,
`robustBoostConvInit`) live in `Papers.«arxiv-2603.20749».Defs`, Givens QR downdating and
upper-triangular column-append operations (`downdateQ`, `downdateR`, `appendUpperTriang`) live in
`Papers.«arxiv-2603.20749».GivensDowndating`, and generalized Broyden optimality (`broydenUpdate`)
lives in `Papers.«arxiv-2603.20749».BroydenEquivalence`.

## Main declarations

- `robustBoostConvStep`, `robustBoostConvRun`, `robustBoostConvRun_zero`,
  `robustBoostConvRun_succ`, `robustBoostConvStep_step`, `robustBoostConvRun_step`,
  `robustBoostConvRun_x_succ`: state machine for stabilized `BoostConv` (`alg:stabilizedBoostConv`,
  `main.tex:553--586`).
- `robustBoostConvRun_invariants`, `robustBoostConvRun_isUnit_R`, `robustBoostConvRun_angle_R`:
  inductive proof of active index bounds, orthonormal columns of `Q_k`, positive-diagonal
  upper-triangular `R_k`, skinny QR factorization `ΔF_k^{ℐ_k} = Q_k R_k`, the exact secant
  relation `B W_k = ΔX_k^{ℐ_k} - B ΔF_k^{ℐ_k}`, and the strict acceptance angle bound
  `τ ‖R_k e_j‖₂ < (R_k)_{j,j}` (`main.tex:515, 572`).
- `robustBoostConvRun_one_of_ne`, `robustBoostConvRun_one_of_eq`,
  `robustBoostConvStep_deltaX_deltaF`: `k = 1` base-step QR characterization (`main.tex:507--509`)
  and column-history update rules (`main.tex:598--599`).
- `robustBoostConv_pinv_deltaFIndexed`, `robustBoostConv_step_eq_stabilized`,
  `robustBoostConv_broydenUpdate_mul_deltaFIndexed`, `robustBoostConv_broydenUpdate_no_change`,
  `robustBoostConv_broydenUpdate_min_frobNorm`: Moore-Penrose representation, stabilized Broyden
  update formula (`eq:iteration_boostconv_stabilized`), multisecant and no-change conditions, and
  unique Frobenius minimum-norm characterization (`remark_stabilizedBoost`).
-/

public section

namespace Papers.arxiv_2603_20749

open Matrix
open scoped ComplexOrder InnerProductSpace

/-! ### 1. Robust BoostConv state machine (`alg:stabilizedBoostConv`) -/

section RobustBoostConvAlgorithm

private lemma toLp_col_eq_toEuclideanLin_single {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (j : Fin d) :
    WithLp.toLp 2 (M.col j) = M.toEuclideanLin (EuclideanSpace.single j 1) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toLpLin_apply]

private lemma norm_toEuclideanLin_of_isUnitaryCols {n d : ℕ}
    {Q : Matrix (Fin n) (Fin d) ℝ} (hQ : Q.IsUnitaryCols) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hQT : Qᵀ * Q = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin Q (1 : Matrix (Fin n) (Fin n) ℝ) v
  have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (Q.toEuclideanLin v) =
      Q.toEuclideanLin v := by
    simp [Matrix.toEuclideanLin]
  have hprod : Qᴴ * (1 : Matrix (Fin n) (Fin n) ℝ) * Q = 1 := by
    rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hQT]
  have hid1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin]
  rw [hid, hprod, hid1] at hinner
  rw [sq, sq, ← real_inner_self_eq_norm_mul_norm, ← real_inner_self_eq_norm_mul_norm, hinner]

private lemma norm_col_appendUpperTriang_castSucc {d : ℕ}
    (R₀ : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (j : Fin d) :
    ‖WithLp.toLp 2 ((appendUpperTriang R₀ u ρ).col j.castSucc)‖ =
      ‖WithLp.toLp 2 (R₀.col j)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Matrix.col_apply]

/-- One transition step of stabilized `BoostConv` (`alg:stabilizedBoostConv`,
`main.tex:551, 557--585`) with maximum window `N` and orthogonalization threshold `τ`. -/
noncomputable def robustBoostConvStep {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (s : RobustBoostConvState n) : RobustBoostConvState n :=
  let xNext := s.x + B.toEuclideanLin s.xi
  let rCur := residual F s.x
  let rNext := residual F xNext
  let wCol := s.xi + rNext - rCur
  let vCol := rCur - rNext
  if N = 0 then
    { step := s.step + 1
      activeCount := 0
      activeIdx := Fin.elim0
      x := xNext
      W := 0
      Q := 0
      R := 0
      xi := rNext }
  else if hfull : s.activeCount = N then
    let idxTilde : Fin (s.activeCount - 1) → ℕ := fun j ↦ s.activeIdx ⟨j.1 + 1, by omega⟩
    let WTilde := dropFirstCol s.W
    let QTilde := downdateQ s.Q s.R
    let RTilde := downdateR s.R
    let qTilde := (1 - QTilde * QTildeᵀ).toEuclideanLin vCol
    if ‖vCol‖ = 0 ∨ ‖qTilde‖ ≤ τ * ‖vCol‖ then
      { step := s.step + 1
        activeCount := s.activeCount
        activeIdx := s.activeIdx
        x := xNext
        W := s.W
        Q := s.Q
        R := s.R
        xi := rNext + s.W.toEuclideanLin (s.R⁻¹.toEuclideanLin (s.Qᵀ.toEuclideanLin rNext)) }
    else
      let WNext := appendCol WTilde wCol
      let QNext := appendCol QTilde (‖qTilde‖⁻¹ • qTilde)
      let RNext := appendUpperTriang RTilde (QTildeᵀ.toEuclideanLin vCol) ‖qTilde‖
      { step := s.step + 1
        activeCount := (s.activeCount - 1) + 1
        activeIdx := Fin.lastCases (s.step + 1) idxTilde
        x := xNext
        W := WNext
        Q := QNext
        R := RNext
        xi := rNext + WNext.toEuclideanLin (RNext⁻¹.toEuclideanLin (QNextᵀ.toEuclideanLin rNext)) }
  else
    let qTilde := (1 - s.Q * s.Qᵀ).toEuclideanLin vCol
    if ‖vCol‖ = 0 ∨ ‖qTilde‖ ≤ τ * ‖vCol‖ then
      { step := s.step + 1
        activeCount := s.activeCount
        activeIdx := s.activeIdx
        x := xNext
        W := s.W
        Q := s.Q
        R := s.R
        xi := rNext + s.W.toEuclideanLin (s.R⁻¹.toEuclideanLin (s.Qᵀ.toEuclideanLin rNext)) }
    else
      let WNext := appendCol s.W wCol
      let QNext := appendCol s.Q (‖qTilde‖⁻¹ • qTilde)
      let RNext := appendUpperTriang s.R (s.Qᵀ.toEuclideanLin vCol) ‖qTilde‖
      { step := s.step + 1
        activeCount := s.activeCount + 1
        activeIdx := Fin.lastCases (s.step + 1) s.activeIdx
        x := xNext
        W := WNext
        Q := QNext
        R := RNext
        xi := rNext + WNext.toEuclideanLin (RNext⁻¹.toEuclideanLin (QNextᵀ.toEuclideanLin rNext)) }

/-- Run `k` steps of stabilized `BoostConv` (`alg:stabilizedBoostConv`) starting from `x₀`. -/
noncomputable def robustBoostConvRun {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → RobustBoostConvState n
  | 0 => robustBoostConvInit F x₀
  | k + 1 => robustBoostConvStep F B N τ (robustBoostConvRun F B N τ x₀ k)

/-- Definitional equation for `robustBoostConvRun` at `0`. -/
theorem robustBoostConvRun_zero {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    robustBoostConvRun F B N τ x₀ 0 = robustBoostConvInit F x₀ := by
  unfold robustBoostConvRun; rfl

/-- Definitional equation for `robustBoostConvRun` at `k + 1`. -/
theorem robustBoostConvRun_succ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    robustBoostConvRun F B N τ x₀ (k + 1) =
      robustBoostConvStep F B N τ (robustBoostConvRun F B N τ x₀ k) := by
  conv_lhs => unfold robustBoostConvRun

@[simp, grind =]
theorem robustBoostConvStep_step {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (s : RobustBoostConvState n) :
    (robustBoostConvStep F B N τ s).step = s.step + 1 := by
  dsimp [robustBoostConvStep]
  split_ifs <;> rfl

@[simp, grind =]
theorem robustBoostConvRun_step {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (robustBoostConvRun F B N τ x₀ k).step = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [robustBoostConvRun_succ, robustBoostConvStep_step, ih]

theorem robustBoostConvRun_x_succ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (robustBoostConvRun F B N τ x₀ (k + 1)).x =
      (robustBoostConvRun F B N τ x₀ k).x +
        B.toEuclideanLin (robustBoostConvRun F B N τ x₀ k).xi := by
  rw [robustBoostConvRun_succ]
  dsimp [robustBoostConvStep]
  split_ifs <;> rfl

private theorem gramSchmidt_orth_and_reconstruct {n d : ℕ}
    {Q₀ : Matrix (Fin n) (Fin d) ℝ} (hQ₀ : Q₀.IsUnitaryCols)
    (v : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ_eq : ‖(1 - Q₀ * Q₀ᵀ).toEuclideanLin v‖ = ρ) :
    let qTilde := (1 - Q₀ * Q₀ᵀ).toEuclideanLin v
    let q := ρ⁻¹ • qTilde
    (appendCol Q₀ q).IsUnitaryCols ∧
      Q₀.toEuclideanLin (Q₀ᵀ.toEuclideanLin v) + ρ • q = v := by
  intro qTilde q
  have hQT : Q₀ᵀ * Q₀ = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ₀
  have horth_mat : Q₀ᵀ * (1 - Q₀ * Q₀ᵀ) = 0 := by
    calc Q₀ᵀ * (1 - Q₀ * Q₀ᵀ)
        = Q₀ᵀ - Q₀ᵀ * (Q₀ * Q₀ᵀ) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Q₀ᵀ - (Q₀ᵀ * Q₀) * Q₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQT, Matrix.one_mul, sub_self]
  have horth : Q₀ᵀ.toEuclideanLin q = 0 := by
    rw [show q = ρ⁻¹ • qTilde from rfl, map_smul,
      show qTilde = (1 - Q₀ * Q₀ᵀ).toEuclideanLin v from rfl,
      ← toEuclideanLin_mul_apply, horth_mat, map_zero, LinearMap.zero_apply, smul_zero]
  have hnorm : ‖q‖ = 1 := by
    rw [show q = ρ⁻¹ • qTilde from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      hρ_eq, inv_mul_cancel₀ hρ.ne']
  refine ⟨appendCol_isUnitaryCols hQ₀ horth hnorm, ?_⟩
  have hsmul : ρ • q = qTilde := by
    rw [show q = ρ⁻¹ • qTilde from rfl, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  rw [hsmul, ← toEuclideanLin_mul_apply]
  have hlin : (1 - Q₀ * Q₀ᵀ).toEuclideanLin v = v - (Q₀ * Q₀ᵀ).toEuclideanLin v := by
    simp [Matrix.toEuclideanLin]
  rw [show qTilde = (1 - Q₀ * Q₀ᵀ).toEuclideanLin v from rfl, hlin]
  abel

private lemma robustBoostConvInit_eq {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    robustBoostConvInit F x₀ =
      { step := 0
        activeCount := 0
        activeIdx := Fin.elim0
        x := x₀
        W := 0
        Q := 0
        R := 0
        xi := residual F x₀ } := rfl

/-- **Stabilized `BoostConv` QR, Secant & Angle Invariant Theorem** (`alg:stabilizedBoostConv`):
for `0 < N`, `0 < τ`, and every `k : ℕ`, the state `s = robustBoostConvRun F B N τ x₀ k`
maintains active index bounds, orthonormal columns `s.Q.IsUnitaryCols`, positive-diagonal
upper-triangular `s.R`, the exact skinny QR factorization `ΔF_k^{ℐ_k} = s.Q * s.R`, the exact
secant identity `B * s.W = ΔX_k^{ℐ_k} - B * ΔF_k^{ℐ_k}`, and the strict acceptance angle bound
`τ * ‖s.R.col j‖₂ < s.R j j`. -/
theorem robustBoostConvRun_invariants {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let s := robustBoostConvRun F B N τ x₀ k
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    s.step = k ∧
    s.activeCount ≤ N ∧
    s.activeCount ≤ k ∧
    (∀ p : Fin s.activeCount, 1 ≤ s.activeIdx p ∧ s.activeIdx p ≤ k) ∧
    s.Q.IsUnitaryCols ∧
    s.R.IsUpperTriangular ∧
    (∀ j : Fin s.activeCount, 0 < s.R j j) ∧
    deltaFIndexed F xseq s.activeIdx = s.Q * s.R ∧
    B * s.W = deltaXIndexed xseq s.activeIdx - B * deltaFIndexed F xseq s.activeIdx ∧
    (∀ j : Fin s.activeCount, τ * ‖WithLp.toLp 2 (s.R.col j)‖ < s.R j j) := by
  induction k with
  | zero =>
    dsimp only
    rw [robustBoostConvRun_zero, robustBoostConvInit_eq]
    dsimp only
    refine ⟨rfl, Nat.zero_le N, le_rfl, fun p ↦ Fin.elim0 p, ?_, ?_, fun j ↦ Fin.elim0 j, ?_, ?_,
      fun j ↦ Fin.elim0 j⟩
    · change (0 : Matrix (Fin n) (Fin 0) ℝ).IsUnitaryCols
      rw [Matrix.isUnitaryCols_iff]
      ext i j; exact Fin.elim0 i
    · intro i j; exact Fin.elim0 i
    · ext i j; exact Fin.elim0 j
    · ext i j; exact Fin.elim0 j
  | succ k ih =>
    let s := robustBoostConvRun F B N τ x₀ k
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    change s.step = k ∧ s.activeCount ≤ N ∧ s.activeCount ≤ k ∧
      (∀ p : Fin s.activeCount, 1 ≤ s.activeIdx p ∧ s.activeIdx p ≤ k) ∧
      s.Q.IsUnitaryCols ∧ s.R.IsUpperTriangular ∧ (∀ j : Fin s.activeCount, 0 < s.R j j) ∧
      deltaFIndexed F xseq s.activeIdx = s.Q * s.R ∧
      B * s.W = deltaXIndexed xseq s.activeIdx - B * deltaFIndexed F xseq s.activeIdx ∧
      (∀ j : Fin s.activeCount, τ * ‖WithLp.toLp 2 (s.R.col j)‖ < s.R j j) at ih
    obtain ⟨ih_step, ih_leN, ih_lek, ih_idx, ih_Q, ih_R, ih_diag, ih_QR, ih_sec, ih_angle⟩ := ih
    let xNext := s.x + B.toEuclideanLin s.xi
    let rCur := residual F s.x
    let rNext := residual F xNext
    let wCol := s.xi + rNext - rCur
    let vCol := rCur - rNext
    have hxseq_succ : xseq (k + 1) = xNext := robustBoostConvRun_x_succ F B N τ x₀ k
    have hvCol_eq : vCol = F (xseq (k + 1)) - F (xseq ((k + 1) - 1)) := by
      simp only [vCol, rCur, rNext, residual_def, hxseq_succ, Nat.add_sub_cancel, xseq, s]
      abel
    have hBwCol : B.toEuclideanLin wCol =
        (xseq (k + 1) - xseq ((k + 1) - 1)) -
          B.toEuclideanLin (F (xseq (k + 1)) - F (xseq ((k + 1) - 1))) := by
      have hBxi : B.toEuclideanLin s.xi = xseq (k + 1) - xseq k := by
        rw [hxseq_succ]
        simp [xNext, xseq, s]
      have hw : wCol = s.xi - (F (xseq (k + 1)) - F (xseq k)) := by
        simp only [wCol, rCur, rNext, residual_def, hxseq_succ, xseq, s]
        abel
      rw [hw, map_sub, hBxi, Nat.add_sub_cancel]
    have hstep_lift : ∀ {d : ℕ} {idxTilde : Fin d → ℕ}
        {WTilde : Matrix (Fin n) (Fin d) ℝ} {QTilde : Matrix (Fin n) (Fin d) ℝ}
        {RTilde : Matrix (Fin d) (Fin d) ℝ}
        (hQT : QTilde.IsUnitaryCols) (hRT : RTilde.IsUpperTriangular)
        (hdiagT : ∀ j : Fin d, 0 < RTilde j j)
        (hQRT : deltaFIndexed F xseq idxTilde = QTilde * RTilde)
        (hsecT : B * WTilde = deltaXIndexed xseq idxTilde - B * deltaFIndexed F xseq idxTilde)
        (hangleT : ∀ j : Fin d, τ * ‖WithLp.toLp 2 (RTilde.col j)‖ < RTilde j j)
        {ρ : ℝ} (hρ : 0 < ρ) (hρ_angle : τ * ‖vCol‖ < ρ)
        (hρ_eq : ‖(1 - QTilde * QTildeᵀ).toEuclideanLin vCol‖ = ρ),
        let qTilde := (1 - QTilde * QTildeᵀ).toEuclideanLin vCol
        let WNext := appendCol WTilde wCol
        let QNext := appendCol QTilde (ρ⁻¹ • qTilde)
        let RNext := appendUpperTriang RTilde (QTildeᵀ.toEuclideanLin vCol) ρ
        let idxNext := Fin.lastCases (k + 1) idxTilde
        QNext.IsUnitaryCols ∧
        RNext.IsUpperTriangular ∧
        (∀ j : Fin (d + 1), 0 < RNext j j) ∧
        deltaFIndexed F xseq idxNext = QNext * RNext ∧
        B * WNext = deltaXIndexed xseq idxNext - B * deltaFIndexed F xseq idxNext ∧
        (∀ j : Fin (d + 1), τ * ‖WithLp.toLp 2 (RNext.col j)‖ < RNext j j) := by
      intro d idxTilde WTilde QTilde RTilde hQT hRT hdiagT hQRT hsecT hangleT ρ hρ hρ_angle hρ_eq
      dsimp only
      let qTilde := (1 - QTilde * QTildeᵀ).toEuclideanLin vCol
      let QNext := appendCol QTilde (ρ⁻¹ • qTilde)
      let RNext := appendUpperTriang RTilde (QTildeᵀ.toEuclideanLin vCol) ρ
      obtain ⟨hQNext, hrec⟩ := gramSchmidt_orth_and_reconstruct hQT vCol hρ hρ_eq
      refine ⟨hQNext, appendUpperTriang_isUpperTriangular hRT _ ρ,
        appendUpperTriang_diag_pos hdiagT _ hρ, ?_, ?_, ?_⟩
      · rw [appendCol_mul_appendUpperTriang, ← hQRT, hrec, deltaFIndexed_def, deltaFIndexed_def,
          appendCol_ofCols, hvCol_eq]
        congr 1
        ext j
        cases j using Fin.lastCases <;> simp
      · rw [mul_appendCol, hsecT, hBwCol]
        ext i j
        cases j using Fin.lastCases <;>
          simp [Matrix.sub_apply, deltaXIndexed_def, deltaFIndexed_def, mul_ofCols]
      · intro j
        cases j using Fin.lastCases with
        | last =>
          have hcol_last : WithLp.toLp 2 ((QNext * RNext).col (Fin.last d)) = vCol := by
            dsimp only [QNext, RNext]
            rw [appendCol_mul_appendUpperTriang, hrec]
            apply WithLp.ofLp_injective 2
            ext i
            simp [Matrix.col_apply]
          have hnorm_last : ‖WithLp.toLp 2 (RNext.col (Fin.last d))‖ = ‖vCol‖ := by
            rw [← norm_toEuclideanLin_of_isUnitaryCols hQNext, toLp_col_eq_toEuclideanLin_single,
              ← toEuclideanLin_mul_apply, ← toLp_col_eq_toEuclideanLin_single, hcol_last]
          rw [hnorm_last]
          change τ * ‖vCol‖ < appendUpperTriang RTilde (QTildeᵀ.toEuclideanLin vCol) ρ
            (Fin.last d) (Fin.last d)
          simpa using hρ_angle
        | cast j' =>
          rw [norm_col_appendUpperTriang_castSucc, appendUpperTriang_apply_castSucc_castSucc]
          exact hangleT j'
    rw [robustBoostConvRun_succ]
    generalize hs' : robustBoostConvStep F B N τ s = s'
    dsimp only [robustBoostConvStep] at hs'
    split_ifs at hs' with hN0 hfull hdep1 hdep2
    · exact False.elim (hN.ne' hN0)
    · subst hs'; dsimp only
      refine ⟨by omega, ih_leN, Nat.le_succ_of_le ih_lek, ?_, ih_Q, ih_R, ih_diag, ih_QR, ih_sec,
        ih_angle⟩
      intro p
      exact ⟨(ih_idx p).1, Nat.le_succ_of_le (ih_idx p).2⟩
    · subst hs'; dsimp only
      have hvpos : 0 < ‖vCol‖ := lt_of_le_of_ne (norm_nonneg _)
        (fun h ↦ hdep1 (Or.inl h.symm))
      have hqgt : τ * ‖vCol‖ <
          ‖(1 - downdateQ s.Q s.R * (downdateQ s.Q s.R)ᵀ).toEuclideanLin vCol‖ :=
        lt_of_not_ge fun hle ↦ hdep1 (Or.inr hle)
      have hqpos : 0 < ‖(1 - downdateQ s.Q s.R * (downdateQ s.Q s.R)ᵀ).toEuclideanLin vCol‖ :=
        lt_trans (mul_pos hτ hvpos) hqgt
      let idxTilde : Fin (s.activeCount - 1) → ℕ := fun j ↦ s.activeIdx ⟨j.1 + 1, by omega⟩
      have hQRT : deltaFIndexed F xseq idxTilde = downdateQ s.Q s.R * downdateR s.R := by
        have hdrop : deltaFIndexed F xseq idxTilde =
            dropFirstCol (deltaFIndexed F xseq s.activeIdx) := by
          ext i j; simp [deltaFIndexed_def, idxTilde]
        rw [hdrop]
        exact downdateQ_mul_downdateR ih_QR ih_R
      have hsecT : B * dropFirstCol s.W =
          deltaXIndexed xseq idxTilde - B * deltaFIndexed F xseq idxTilde := by
        rw [mul_dropFirstCol, ih_sec]
        ext i j
        simp [Matrix.sub_apply, deltaXIndexed_def, deltaFIndexed_def, idxTilde, mul_ofCols]
      have hangleT : ∀ j : Fin (s.activeCount - 1),
          τ * ‖WithLp.toLp 2 ((downdateR s.R).col j)‖ < downdateR s.R j j := by
        intro j
        rw [norm_col_downdateR ih_R j]
        exact lt_of_lt_of_le (ih_angle ⟨j.1 + 1, by omega⟩) (le_downdateR_diag ih_R ih_diag j)
      have hstepF := hstep_lift (downdateQ_isUnitaryCols ih_Q s.R)
        (downdateR_isUpperTriangular ih_R) (downdateR_diag_pos ih_R ih_diag)
        hQRT hsecT hangleT hqpos hqgt rfl
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · intro p
        cases p using Fin.lastCases with
        | last => simp [ih_step]
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          exact ⟨(ih_idx _).1, Nat.le_succ_of_le (ih_idx _).2⟩
      · rw [← ih_step] at hstepF
        exact hstepF
    · subst hs'; dsimp only
      refine ⟨by omega, ih_leN, Nat.le_succ_of_le ih_lek, ?_, ih_Q, ih_R, ih_diag, ih_QR, ih_sec,
        ih_angle⟩
      intro p
      exact ⟨(ih_idx p).1, Nat.le_succ_of_le (ih_idx p).2⟩
    · subst hs'; dsimp only
      have hvpos : 0 < ‖vCol‖ := lt_of_le_of_ne (norm_nonneg _)
        (fun h ↦ hdep2 (Or.inl h.symm))
      have hqgt : τ * ‖vCol‖ < ‖(1 - s.Q * s.Qᵀ).toEuclideanLin vCol‖ :=
        lt_of_not_ge fun hle ↦ hdep2 (Or.inr hle)
      have hqpos : 0 < ‖(1 - s.Q * s.Qᵀ).toEuclideanLin vCol‖ :=
        lt_trans (mul_pos hτ hvpos) hqgt
      have hstepN := hstep_lift ih_Q ih_R ih_diag ih_QR ih_sec ih_angle hqpos hqgt rfl
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · intro p
        cases p using Fin.lastCases with
        | last => simp [ih_step]
        | cast j =>
          simp only [Fin.lastCases_castSucc]
          exact ⟨(ih_idx j).1, Nat.le_succ_of_le (ih_idx j).2⟩
      · rw [← ih_step] at hstepN
        exact hstepN

/-- Invertibility `IsUnit s.R` of the upper-triangular factor `s.R` at every step of stabilized
`BoostConv`. -/
theorem robustBoostConvRun_isUnit_R {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    IsUnit (robustBoostConvRun F B N τ x₀ k).R := by
  have hinv := robustBoostConvRun_invariants F B hN hτ x₀ k
  exact isUnit_of_isUpperTriangular_of_diag_pos hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2.1

/-- Strict acceptance angle bound `τ * ‖R_k e_j‖₂ < (R_k)_{j,j}` maintained at every step of
stabilized `BoostConv` (`main.tex:515, 572`). -/
theorem robustBoostConvRun_angle_R {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (j : Fin (robustBoostConvRun F B N τ x₀ k).activeCount) :
    τ * ‖WithLp.toLp 2 ((robustBoostConvRun F B N τ x₀ k).R.col j)‖ <
      (robustBoostConvRun F B N τ x₀ k).R j j :=
  (robustBoostConvRun_invariants F B hN hτ x₀ k).2.2.2.2.2.2.2.2.2 j

/-- Base-step characterization at `k = 1` when `r₀ ≠ r₁` (`main.tex:507`): for `0 < N` and
`τ ∈ (0, 1)`, stabilized `BoostConv` accepts the first difference `r₀ - r₁`, yielding
`activeCount = 1`, `Q₁ = [(r₀ - r₁) / ‖r₀ - r₁‖]`, and `R₁ = [[‖r₀ - r₁‖]]`. -/
theorem robustBoostConvRun_one_of_ne {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (x₀ : EuclideanSpace ℝ (Fin n))
    (hne : residual F x₀ ≠ residual F (x₀ + B.toEuclideanLin (residual F x₀))) :
    let s₁ := robustBoostConvRun F B N τ x₀ 1
    let r₀ := residual F x₀
    let r₁ := residual F (x₀ + B.toEuclideanLin r₀)
    s₁.activeCount = 1 ∧
    s₁.activeIdx = (fun _ : Fin s₁.activeCount ↦ 1) ∧
    s₁.Q = ofCols (fun _ : Fin s₁.activeCount ↦ ‖r₀ - r₁‖⁻¹ • (r₀ - r₁)) ∧
    s₁.R = Matrix.of (fun _ _ : Fin s₁.activeCount ↦ ‖r₀ - r₁‖) ∧
    s₁.xi = r₁ + s₁.W.toEuclideanLin (s₁.R⁻¹.toEuclideanLin (s₁.Qᵀ.toEuclideanLin r₁)) := by
  let r₀ := residual F x₀
  let r₁ := residual F (x₀ + B.toEuclideanLin r₀)
  let vCol := r₀ - r₁
  let wCol := r₀ + r₁ - r₀
  let W₁ := appendCol (0 : Matrix (Fin n) (Fin 0) ℝ) wCol
  let Q₁ := appendCol (0 : Matrix (Fin n) (Fin 0) ℝ) (‖vCol‖⁻¹ • vCol)
  let R₁ := appendUpperTriang (0 : Matrix (Fin 0) (Fin 0) ℝ)
    ((0 : Matrix (Fin n) (Fin 0) ℝ)ᵀ.toEuclideanLin vCol) ‖vCol‖
  have hq :
      (1 - (0 : Matrix (Fin n) (Fin 0) ℝ) * (0 : Matrix (Fin n) (Fin 0) ℝ)ᵀ).toEuclideanLin
          vCol = vCol := by
    simp [Matrix.toEuclideanLin]
  have hv_pos : 0 < ‖vCol‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hcond : ¬ (‖vCol‖ = 0 ∨
      ‖(1 - (0 : Matrix (Fin n) (Fin 0) ℝ) * (0 : Matrix (Fin n) (Fin 0) ℝ)ᵀ).toEuclideanLin
          vCol‖ ≤ τ * ‖vCol‖) := by
    rw [hq]
    rintro (h0 | hle)
    · exact hv_pos.ne' h0
    · have hlt : τ * ‖vCol‖ < 1 * ‖vCol‖ := mul_lt_mul_of_pos_right hτ.2 hv_pos
      linarith
  have hstep_eq : robustBoostConvRun F B N τ x₀ 1 =
      { step := 1
        activeCount := 1
        activeIdx := Fin.lastCases 1 Fin.elim0
        x := x₀ + B.toEuclideanLin r₀
        W := W₁
        Q := Q₁
        R := R₁
        xi := r₁ + W₁.toEuclideanLin (R₁⁻¹.toEuclideanLin (Q₁ᵀ.toEuclideanLin r₁)) } := by
    rw [robustBoostConvRun_succ, robustBoostConvRun_zero, robustBoostConvInit_eq]
    dsimp only [robustBoostConvStep]
    split_ifs with hN0 hfull _hdep1
    · exact absurd hN0 hN.ne'
    · exact absurd hfull.symm hN.ne'
    · exact absurd hfull.symm hN.ne'
    · have hq_lhs := hq
      dsimp only [vCol, r₀, r₁] at hq_lhs
      dsimp only [W₁, Q₁, R₁, wCol, vCol, r₀, r₁]
      rw [hq_lhs]
  dsimp only
  rw [hstep_eq]
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · ext j; fin_cases j; rfl
  · ext i j; fin_cases j
    dsimp only [Q₁, ofCols_apply]
    exact appendCol_apply_last (0 : Matrix (Fin n) (Fin 0) ℝ) _ i
  · ext i j; fin_cases i; fin_cases j
    dsimp only [R₁, Matrix.of_apply]
    exact appendUpperTriang_apply_last_last (0 : Matrix (Fin 0) (Fin 0) ℝ) _ ‖vCol‖

/-- Base-step characterization at `k = 1` when `r₀ = r₁` (`main.tex:509`): no column is retained
(`activeCount = 0`) and `ξ₁ = r₁`. -/
theorem robustBoostConvRun_one_of_eq {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (heq : residual F x₀ = residual F (x₀ + B.toEuclideanLin (residual F x₀))) :
    let s₁ := robustBoostConvRun F B N τ x₀ 1
    s₁.activeCount = 0 ∧
    s₁.xi = residual F (x₀ + B.toEuclideanLin (residual F x₀)) := by
  have hv_zero : residual F x₀ - residual F (x₀ + B.toEuclideanLin (residual F x₀)) = 0 :=
    sub_eq_zero.mpr heq
  have hv0 : ‖residual F x₀ - residual F (x₀ + B.toEuclideanLin (residual F x₀))‖ = 0 := by
    rw [hv_zero, norm_zero]
  rw [robustBoostConvRun_succ, robustBoostConvRun_zero, robustBoostConvInit_eq]
  dsimp only [robustBoostConvStep]
  split_ifs with hN0 hfull hdep1 hdep2
  · exact ⟨rfl, rfl⟩
  · exact absurd hfull.symm hN0
  · exact absurd hfull.symm hN0
  · refine ⟨rfl, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.toEuclideanLin, toLpLin_apply]
  · exact absurd (Or.inl hv0) hdep2

/-- Column-history update identity for stabilized `BoostConv` (`remark_stabilizedBoost`,
`main.tex:598--599`): for `0 < N` and `k : ℕ`, let `s = robustBoostConvRun F B N τ x₀ k`,
`s' = robustBoostConvRun F B N τ x₀ (k + 1)`, and `xseq j = (robustBoostConvRun F B N τ x₀ j).x`.
If the candidate column is discarded (`‖vCol‖ = 0 ∨ ‖qTilde‖ ≤ τ * ‖vCol‖`), then
`ΔX_k^{ℐ_k}` and `ΔF_k^{ℐ_k}` remain unchanged; otherwise they append `x_{k+1} - x_k` and
`F(x_{k+1}) - F(x_k)` (after dropping the first column when `s.activeCount = N`). -/
theorem robustBoostConvStep_deltaX_deltaF {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let s := robustBoostConvRun F B N τ x₀ k
    let s' := robustBoostConvRun F B N τ x₀ (k + 1)
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    let vCol := residual F s.x - residual F s'.x
    let qTilde : EuclideanSpace ℝ (Fin n) :=
      if s.activeCount = N then
        (1 - downdateQ s.Q s.R * (downdateQ s.Q s.R)ᵀ).toEuclideanLin vCol
      else
        (1 - s.Q * s.Qᵀ).toEuclideanLin vCol
    let dxCol := xseq (k + 1) - xseq k
    let dfCol := F (xseq (k + 1)) - F (xseq k)
    (‖vCol‖ = 0 ∨ ‖qTilde‖ ≤ τ * ‖vCol‖ →
      ∃ h : s.activeCount = s'.activeCount,
        deltaXIndexed xseq s'.activeIdx = castCols h (deltaXIndexed xseq s.activeIdx) ∧
        deltaFIndexed F xseq s'.activeIdx = castCols h (deltaFIndexed F xseq s.activeIdx)) ∧
    (¬ (‖vCol‖ = 0 ∨ ‖qTilde‖ ≤ τ * ‖vCol‖) → s.activeCount < N →
      ∃ h : s.activeCount + 1 = s'.activeCount,
        deltaXIndexed xseq s'.activeIdx =
          castCols h (appendCol (deltaXIndexed xseq s.activeIdx) dxCol) ∧
        deltaFIndexed F xseq s'.activeIdx =
          castCols h (appendCol (deltaFIndexed F xseq s.activeIdx) dfCol)) ∧
    (¬ (‖vCol‖ = 0 ∨ ‖qTilde‖ ≤ τ * ‖vCol‖) → s.activeCount = N →
      ∃ h : (s.activeCount - 1) + 1 = s'.activeCount,
        deltaXIndexed xseq s'.activeIdx =
          castCols h (appendCol (dropFirstCol (deltaXIndexed xseq s.activeIdx)) dxCol) ∧
        deltaFIndexed F xseq s'.activeIdx =
          castCols h (appendCol (dropFirstCol (deltaFIndexed F xseq s.activeIdx)) dfCol)) := by
  intro s s' xseq vCol qTilde dxCol dfCol
  have hs'x : s'.x = s.x + B.toEuclideanLin s.xi := robustBoostConvRun_x_succ F B N τ x₀ k
  have hvCol : vCol = residual F s.x - residual F (s.x + B.toEuclideanLin s.xi) := by
    simp only [vCol, hs'x]
  have hdxCol : dxCol = xseq (k + 1) - xseq ((k + 1) - 1) := by
    simp [dxCol]
  have hdfCol : dfCol = F (xseq (k + 1)) - F (xseq ((k + 1) - 1)) := by
    simp [dfCol]
  have hstep_k : s.step + 1 = k + 1 := by
    simp [s, robustBoostConvRun_step]
  change (‖vCol‖ = 0 ∨ ‖qTilde‖ ≤ τ * ‖vCol‖ → _) ∧ _
  rw [hvCol]
  have hs' : s' = robustBoostConvStep F B N τ s := robustBoostConvRun_succ F B N τ x₀ k
  dsimp only [robustBoostConvStep] at hs'
  split_ifs at hs' with hN0 hfull hdep1 hdep2
  · exact False.elim (hN.ne' hN0)
  · have hq : qTilde = (1 - downdateQ s.Q s.R * (downdateQ s.Q s.R)ᵀ).toEuclideanLin
        (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi)) := by
      dsimp only [qTilde]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hfull h, hvCol]
    rw [hq]
    refine ⟨fun _ ↦ ?_, fun hnot _ ↦ absurd hdep1 hnot, fun hnot _ ↦ absurd hdep1 hnot⟩
    rw [hs']
    exact ⟨rfl, (castCols_rfl _).symm, (castCols_rfl _).symm⟩
  · have hq : qTilde = (1 - downdateQ s.Q s.R * (downdateQ s.Q s.R)ᵀ).toEuclideanLin
        (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi)) := by
      dsimp only [qTilde]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hfull h, hvCol]
    rw [hq]
    refine ⟨fun h ↦ absurd h hdep1, fun _ hlt ↦ absurd hfull hlt.ne, fun _ _ ↦ ?_⟩
    rw [hs']
    refine ⟨rfl, ?_, ?_⟩
    · rw [castCols_rfl, deltaXIndexed_def, deltaXIndexed_def, dropFirstCol_ofCols,
        appendCol_ofCols, hdxCol, hstep_k]
      congr 1
      ext j
      cases j using Fin.lastCases <;> simp
    · rw [castCols_rfl, deltaFIndexed_def, deltaFIndexed_def, dropFirstCol_ofCols,
        appendCol_ofCols, hdfCol, hstep_k]
      congr 1
      ext j
      cases j using Fin.lastCases <;> simp
  · have hq : qTilde = (1 - s.Q * s.Qᵀ).toEuclideanLin
        (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi)) := by
      dsimp only [qTilde]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfull, hvCol]
    rw [hq]
    refine ⟨fun _ ↦ ?_, fun hnot _ ↦ absurd hdep2 hnot, fun hnot _ ↦ absurd hdep2 hnot⟩
    rw [hs']
    exact ⟨rfl, (castCols_rfl _).symm, (castCols_rfl _).symm⟩
  · have hq : qTilde = (1 - s.Q * s.Qᵀ).toEuclideanLin
        (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi)) := by
      dsimp only [qTilde]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfull, hvCol]
    rw [hq]
    refine ⟨fun h ↦ absurd h hdep2, fun _ _ ↦ ?_, fun _ heq ↦ absurd heq hfull⟩
    rw [hs']
    refine ⟨rfl, ?_, ?_⟩
    · rw [castCols_rfl, deltaXIndexed_def, deltaXIndexed_def, appendCol_ofCols, hdxCol, hstep_k]
      congr 1
      ext j
      cases j using Fin.lastCases <;> simp
    · rw [castCols_rfl, deltaFIndexed_def, deltaFIndexed_def, appendCol_ofCols, hdfCol, hstep_k]
      congr 1
      ext j
      cases j using Fin.lastCases <;> simp

end RobustBoostConvAlgorithm

/-! ### 2. Stabilized Broyden representation and minimum-norm property (`remark_stabilizedBoost`) -/

section StabilizedBroydenRemark

/-- Moore-Penrose pseudoinverse formula `(ΔF_k^{ℐ_k})† = R_k⁻¹ Q_kᵀ` for stabilized `BoostConv`
(`main.tex:598`). -/
theorem robustBoostConv_pinv_deltaFIndexed {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let s := robustBoostConvRun F B N τ x₀ k
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    (deltaFIndexed F xseq s.activeIdx).pinv = s.R⁻¹ * s.Qᵀ := by
  intro s xseq
  have hinv := robustBoostConvRun_invariants F B hN hτ x₀ k
  have hunit := robustBoostConvRun_isUnit_R F B hN hτ x₀ k
  rw [hinv.2.2.2.2.2.2.2.1]
  exact pinv_mul_of_isUnitaryCols_of_isUnit hinv.2.2.2.2.1 hunit

private theorem robustBoostConvRun_xi_of_activeCount_zero {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : RobustBoostConvState n) (hs0 : s.activeCount = 0) (hxi : s.xi = residual F s.x) :
    s.xi = residual F s.x +
      s.W.toEuclideanLin (s.R⁻¹.toEuclideanLin (s.Qᵀ.toEuclideanLin (residual F s.x))) := by
  rcases s with ⟨step, d, idx, x, W, Q, R, xi⟩
  dsimp only at hs0 hxi ⊢
  subst hs0
  apply WithLp.ofLp_injective 2
  ext i
  rw [hxi, WithLp.ofLp_add, Matrix.toEuclideanLin, toLpLin_apply, Matrix.mulVec_eq_sum]
  simp

private theorem robustBoostConvStep_xi {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (s : RobustBoostConvState n) :
    (robustBoostConvStep F B N τ s).xi =
      residual F (robustBoostConvStep F B N τ s).x +
        (robustBoostConvStep F B N τ s).W.toEuclideanLin
          ((robustBoostConvStep F B N τ s).R⁻¹.toEuclideanLin
            ((robustBoostConvStep F B N τ s).Qᵀ.toEuclideanLin
              (residual F (robustBoostConvStep F B N τ s).x))) := by
  generalize hs' : robustBoostConvStep F B N τ s = s'
  dsimp only [robustBoostConvStep] at hs'
  split_ifs at hs' with hN0 hfull hdep1 hdep2
  · subst hs'
    exact robustBoostConvRun_xi_of_activeCount_zero F _ rfl rfl
  · subst hs'; dsimp
  · subst hs'; dsimp
  · subst hs'; dsimp
  · subst hs'; dsimp

private theorem robustBoostConvRun_xi {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (robustBoostConvRun F B N τ x₀ k).xi =
      residual F (robustBoostConvRun F B N τ x₀ k).x +
        (robustBoostConvRun F B N τ x₀ k).W.toEuclideanLin
          ((robustBoostConvRun F B N τ x₀ k).R⁻¹.toEuclideanLin
            ((robustBoostConvRun F B N τ x₀ k).Qᵀ.toEuclideanLin
              (residual F (robustBoostConvRun F B N τ x₀ k).x))) := by
  cases k with
  | zero =>
    exact robustBoostConvRun_xi_of_activeCount_zero F _ rfl rfl
  | succ m =>
    exact robustBoostConvStep_xi F B N τ (robustBoostConvRun F B N τ x₀ m)

/-- Stabilized `BoostConv` update formula (`eq:iteration_boostconv_stabilized`,
`main.tex:595--596`):
`x_{k+1} = x_k - B F(x_k) - (ΔX_k^{ℐ_k} - B ΔF_k^{ℐ_k}) (ΔF_k^{ℐ_k})† F(x_k)`. -/
theorem robustBoostConv_step_eq_stabilized {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let s := robustBoostConvRun F B N τ x₀ k
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    (robustBoostConvRun F B N τ x₀ (k + 1)).x =
      xseq k - B.toEuclideanLin (F (xseq k)) -
        (deltaXIndexed xseq s.activeIdx - B * deltaFIndexed F xseq s.activeIdx).toEuclideanLin
          ((deltaFIndexed F xseq s.activeIdx).pinv.toEuclideanLin (F (xseq k))) := by
  intro s xseq
  have hinv := robustBoostConvRun_invariants F B hN hτ x₀ k
  have hpinv : (deltaFIndexed F xseq s.activeIdx).pinv = s.R⁻¹ * s.Qᵀ :=
    robustBoostConv_pinv_deltaFIndexed F B hN hτ x₀ k
  have hsec : B * s.W = deltaXIndexed xseq s.activeIdx - B * deltaFIndexed F xseq s.activeIdx :=
    hinv.2.2.2.2.2.2.2.2.1
  have hxi : s.xi =
      residual F s.x +
        s.W.toEuclideanLin (s.R⁻¹.toEuclideanLin (s.Qᵀ.toEuclideanLin (residual F s.x))) :=
    robustBoostConvRun_xi F B N τ x₀ k
  have hx : (robustBoostConvRun F B N τ x₀ (k + 1)).x = s.x + B.toEuclideanLin s.xi :=
    robustBoostConvRun_x_succ F B N τ x₀ k
  have hxk : xseq k = s.x := rfl
  clear_value s xseq
  rw [hx, hxk, hxi, map_add]
  have hr : residual F s.x = -F s.x := residual_def F s.x
  rw [hr, map_neg, map_neg, map_neg, map_neg, map_neg,
    sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
  congr 1
  rw [← hsec, hpinv, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Multisecant condition for stabilized `BoostConv` (`main.tex:600`):
`(B + (ΔX_k^{ℐ_k} - B ΔF_k^{ℐ_k}) (ΔF_k^{ℐ_k})†) * ΔF_k^{ℐ_k} = ΔX_k^{ℐ_k}`. -/
theorem robustBoostConv_broydenUpdate_mul_deltaFIndexed {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let s := robustBoostConvRun F B N τ x₀ k
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    let ΔX := deltaXIndexed xseq s.activeIdx
    let ΔF := deltaFIndexed F xseq s.activeIdx
    (B + (ΔX - B * ΔF) * ΔF.pinv) * ΔF = ΔX := by
  intro s xseq ΔX ΔF
  have hinv := robustBoostConvRun_invariants F B hN hτ x₀ k
  have hunit := robustBoostConvRun_isUnit_R F B hN hτ x₀ k
  have hQT : s.Qᵀ * s.Q = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hinv.2.2.2.2.1
  have hdet : IsUnit s.R.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hleft : (s.R⁻¹ * s.Qᵀ) * ΔF = 1 := by
    dsimp only [ΔF]
    rw [hinv.2.2.2.2.2.2.2.1]
    calc (s.R⁻¹ * s.Qᵀ) * (s.Q * s.R)
        = s.R⁻¹ * (s.Qᵀ * s.Q) * s.R := by simp only [Matrix.mul_assoc]
      _ = s.R⁻¹ * s.R := by rw [hQT, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul s.R hdet
  have hΔF_inj : Function.Injective ΔF.mulVec := by
    intro u v huv
    have hmul := congrArg ((s.R⁻¹ * s.Qᵀ) *ᵥ ·) huv
    simpa [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using hmul
  rw [← broydenUpdate_def]
  exact broydenUpdate_mul_right_of_injective B ΔX hΔF_inj

/-- No-change condition for stabilized `BoostConv` on `ker((ΔF_k^{ℐ_k})ᵀ)` (`main.tex:603`). -/
theorem robustBoostConv_broydenUpdate_no_change {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    {q : EuclideanSpace ℝ (Fin n)}
    (hq : (deltaFIndexed F (fun j ↦ (robustBoostConvRun F B N τ x₀ j).x)
      (robustBoostConvRun F B N τ x₀ k).activeIdx)ᵀ.toEuclideanLin q = 0) :
    let s := robustBoostConvRun F B N τ x₀ k
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    let ΔX := deltaXIndexed xseq s.activeIdx
    let ΔF := deltaFIndexed F xseq s.activeIdx
    ((B + (ΔX - B * ΔF) * ΔF.pinv) - B).toEuclideanLin q = 0 := by
  intro s xseq ΔX ΔF
  have hq' : ΔFᵀ *ᵥ q.ofLp = 0 := congrArg (WithLp.ofLp (p := 2)) hq
  have hmv : (broydenUpdate B ΔX ΔF - B) *ᵥ q.ofLp = 0 :=
    broydenUpdate_sub_mulVec_of_transpose_mulVec_eq_zero B ΔX ΔF hq'
  rw [← broydenUpdate_def]
  exact WithLp.ofLp_injective 2 hmv

/-- Frobenius minimum-norm characterization for stabilized `BoostConv` (`main.tex:606`): among all
matrices `G` satisfying `G * ΔF_k^{ℐ_k} = ΔX_k^{ℐ_k}`, the stabilized Broyden update
`G₀ = B + (ΔX_k^{ℐ_k} - B ΔF_k^{ℐ_k}) (ΔF_k^{ℐ_k})†` uniquely minimizes `‖G - B‖_F`. -/
theorem robustBoostConv_broydenUpdate_min_frobNorm {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (τ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G * deltaFIndexed F (fun j ↦ (robustBoostConvRun F B N τ x₀ j).x)
      (robustBoostConvRun F B N τ x₀ k).activeIdx =
        deltaXIndexed (fun j ↦ (robustBoostConvRun F B N τ x₀ j).x)
          (robustBoostConvRun F B N τ x₀ k).activeIdx) :
    let s := robustBoostConvRun F B N τ x₀ k
    let xseq := fun j ↦ (robustBoostConvRun F B N τ x₀ j).x
    let ΔX := deltaXIndexed xseq s.activeIdx
    let ΔF := deltaFIndexed F xseq s.activeIdx
    let G₀ := B + (ΔX - B * ΔF) * ΔF.pinv
    (G₀ - B).frobNorm ≤ (G - B).frobNorm ∧
      ((G - B).frobNorm = (G₀ - B).frobNorm ↔ G = G₀) := by
  intro s xseq ΔX ΔF G₀
  dsimp only [G₀]
  rw [← broydenUpdate_def]
  refine ⟨frobNorm_broydenUpdate_sub_le B G hG, ?_⟩
  rw [eq_comm]
  exact frobNorm_broydenUpdate_sub_eq_iff B G hG

end StabilizedBroydenRemark

end Papers.arxiv_2603_20749
