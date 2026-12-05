module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Data-informed posterior
   approximation for Bayesian linear inverse problems", arXiv:2605.20770,
   https://arxiv.org/abs/2605.20770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20770.DataSpace

import PaperLib.Analysis.Matrix.MetricEquivalence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quotient-Space Golub--Kahan Bidiagonalization Recursion, Orthonormality, and Bidiagonal Relations

This module formalizes the quotient-space Tikhonov problem on `(ℝ^m / ker(M), ⟨·, ·⟩_M)`,
the practical quotient-space Golub--Kahan bidiagonalization (`Q-GKB`) recursion
`(r_k, β_k, u_k, s_k, α_k, v_k)` using 0-based Lean indexing (`0 ↦ step 1`), the breakdown step
`k_b`, `M`- and `Γ⁻¹`-orthonormality of `V_k` and `U_{k+1}`, and the Q-GKB bidiagonal matrix
identities.

At an `α_{k_b+1} = 0`, `β_{k_b+1} > 0` breakdown step (1-based paper indexing), the unnormalized
residual `s_{k_b+1} = Γ⁻¹ u_{k_b+1} - β_{k_b+1} v_{k_b}` can be nonzero in `ker(M)`, so the
third bidiagonal relation of Proposition 3.1 Part (a) holds unconditionally with raw remainder
`s_{k_b+1}`, holds in normalized form under `k < k_b ∨ α_k ≠ 0 ∨ β_k = 0`, and holds
unconditionally after left multiplication by `M` or `Gᵀ` (with the boundary counterexample
formalized in `not_qgkb_third_bidiag_at_breakdown`; see `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2605_20770.quotientObjective`, `Papers.arxiv_2605_20770.quotientObjective_mkQuot`,
  `Papers.arxiv_2605_20770.isMinOn_quotientObjective_iff`: quotient-space Tikhonov objective on
  `DataQuotientSpace` and its unique minimizer `[z_λ]`.
* `Papers.arxiv_2605_20770.QGKBStep`, `Papers.arxiv_2605_20770.qgkbRec`,
  `Papers.arxiv_2605_20770.qgkbBeta`, `Papers.arxiv_2605_20770.qgkbU`,
  `Papers.arxiv_2605_20770.qgkbRawS`, `Papers.arxiv_2605_20770.qgkbAlpha`,
  `Papers.arxiv_2605_20770.qgkbV`, `Papers.arxiv_2605_20770.qgkbRawR`: 0-based Q-GKB state
  sequence and scalars/vectors (`0` corresponds to paper subscript `1`).
* `Papers.arxiv_2605_20770.qgkbBreakdownStep`,
  `Papers.arxiv_2605_20770.qgkbBreakdownStep_le_rank_dataGram`,
  `Papers.arxiv_2605_20770.qgkbBreakdownStep_le_rank`: finite termination step
  `k_b ≤ rank(M) = rank(G)`.
* `Papers.arxiv_2605_20770.qgkbMatU`, `Papers.arxiv_2605_20770.qgkbMatV`,
  `Papers.arxiv_2605_20770.qgkbBidiag`,
  `Papers.arxiv_2605_20770.qgkbMatV_transpose_mul_mul_qgkbMatV`,
  `Papers.arxiv_2605_20770.qgkbMatU_transpose_mul_inv_mul`,
  `Papers.arxiv_2605_20770.qgkbMatU_transpose_mul_inv_mul_qgkbBidiag`,
  `Papers.arxiv_2605_20770.posDef_transpose_mul_self_qgkbBidiag`: bidiagonal and basis matrices
  together with `M`- and `Γ⁻¹`-orthonormality and positivity of `B_kᵀ B_k`.
* `Papers.arxiv_2605_20770.qgkbBeta_smul_qgkbMatU_mulVec_single`,
  `Papers.arxiv_2605_20770.mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag`,
  `Papers.arxiv_2605_20770.inv_mul_qgkbMatU_eq_raw`,
  `Papers.arxiv_2605_20770.inv_mul_qgkbMatU_eq`,
  `Papers.arxiv_2605_20770.mul_inv_mul_qgkbMatU_eq`,
  `Papers.arxiv_2605_20770.transpose_mul_inv_mul_qgkbMatU_eq`,
  `Papers.arxiv_2605_20770.transpose_mul_inv_mul_qgkbMatU_breakdown`,
  `Papers.arxiv_2605_20770.not_qgkb_third_bidiag_at_breakdown`: Q-GKB bidiagonal relations,
  breakdown-step boundary refinements, and concrete boundary counterexample.

## Source correspondence

Corresponds to `arXiv:2605.20770v1`, Section 3.1:
* Quotient-space Tikhonov formulation: `Papers.arxiv_2605_20770.quotientObjective`,
  `Papers.arxiv_2605_20770.isMinOn_quotientObjective_iff`.
* Abstract and practical Q-GKB recursions and Algorithm 1:
  `Papers.arxiv_2605_20770.QGKBStep`, `Papers.arxiv_2605_20770.qgkbRec`,
  `Papers.arxiv_2605_20770.qgkb_abstract_zero`, `Papers.arxiv_2605_20770.qgkb_abstract_succ`.
* Breakdown step `k_b`, basis matrices `U_{k+1}, V_k`, and lower bidiagonal matrix `B_k`:
  `Papers.arxiv_2605_20770.qgkbBreakdownStep`, `Papers.arxiv_2605_20770.qgkbMatU`,
  `Papers.arxiv_2605_20770.qgkbMatV`, `Papers.arxiv_2605_20770.qgkbBidiag`.
* Proposition 3.1 Part (a):
  `Papers.arxiv_2605_20770.qgkbBeta_smul_qgkbMatU_mulVec_single`,
  `Papers.arxiv_2605_20770.mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag`,
  `Papers.arxiv_2605_20770.inv_mul_qgkbMatU_eq_raw`,
  `Papers.arxiv_2605_20770.inv_mul_qgkbMatU_eq`,
  `Papers.arxiv_2605_20770.mul_inv_mul_qgkbMatU_eq`,
  `Papers.arxiv_2605_20770.transpose_mul_inv_mul_qgkbMatU_eq`,
  `Papers.arxiv_2605_20770.transpose_mul_inv_mul_qgkbMatU_breakdown`.
-/

@[expose] public section

open scoped ComplexOrder Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_20770

section QuotientObjectiveSection

variable {m n : ℕ}

/-- Quotient-space Tikhonov regularization objective on `DataQuotientSpace G S hS`:
`‖𝒯([z]) - y‖_{Γ⁻¹}² + l ‖[z]‖_M²`. -/
noncomputable def quotientObjective (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (l : ℝ) (y : EuclideanSpace ℝ (Fin m))
    (z : DataQuotientSpace G S hS) : ℝ :=
  Matrix.weightedNorm Γ⁻¹ ((dataForward G hS hΓ z).toEuclidean - y) ^ 2 + l * ‖z‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2605_20770.quotientObjective`. -/
theorem quotientObjective_def (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (l : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (z : DataQuotientSpace G S hS) :
    quotientObjective G hS hΓ l y z =
      Matrix.weightedNorm Γ⁻¹ ((dataForward G hS hΓ z).toEuclidean - y) ^ 2 + l * ‖z‖ ^ 2 := rfl

/-- On a quotient class `[w]`, `quotientObjective` equals `dataObjective` evaluated at `w`. -/
@[simp]
theorem quotientObjective_mkQuot (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (l : ℝ) (y w : EuclideanSpace ℝ (Fin m)) :
    quotientObjective G hS hΓ l y (DataQuotientSpace.mkQuot G S hS w) =
      dataObjective G S Γ l y w := by
  rw [quotientObjective_def, dataForward_mkQuot, DataQuotientSpace.norm_mkQuot_sq,
    dataObjective_def]

/-- Global optimality of `[z_λ]` for `quotientObjective`. -/
theorem quotientObjective_dataVar_le (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) {l : ℝ} (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m))
    (z : DataQuotientSpace G S hS) :
    quotientObjective G hS hΓ l y (DataQuotientSpace.mkQuot G S hS (dataVar G S Γ l y)) ≤
      quotientObjective G hS hΓ l y z := by
  obtain ⟨w, rfl⟩ := DataQuotientSpace.mkQuot_surjective z
  rw [quotientObjective_mkQuot, quotientObjective_mkQuot]
  exact dataObjective_dataVar_le G hS hΓ hl y w

/-- Uniqueness of the global minimizer `[z_λ]` on `DataQuotientSpace`. -/
theorem isMinOn_quotientObjective_iff (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) {l : ℝ} (hl : 0 < l) (y : EuclideanSpace ℝ (Fin m))
    (z : DataQuotientSpace G S hS) :
    (∀ w : DataQuotientSpace G S hS,
        quotientObjective G hS hΓ l y z ≤ quotientObjective G hS hΓ l y w) ↔
      z = DataQuotientSpace.mkQuot G S hS (dataVar G S Γ l y) := by
  obtain ⟨u, rfl⟩ := DataQuotientSpace.mkQuot_surjective z
  rw [DataQuotientSpace.mkQuot_eq_iff, ← isMinOn_dataObjective_iff G hS hΓ hl y u]
  refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · simpa only [quotientObjective_mkQuot] using h (DataQuotientSpace.mkQuot G S hS w)
  · obtain ⟨w', rfl⟩ := DataQuotientSpace.mkQuot_surjective w
    simpa only [quotientObjective_mkQuot] using h w'

end QuotientObjectiveSection

section QGKBRecursion

variable {m n : ℕ}

/-- One iteration state of Quotient-Space Golub--Kahan Bidiagonalization (Q-GKB) at 0-based
index `i` (representing paper step `i + 1`). -/
@[ext]
structure QGKBStep (m : ℕ) where
  /-- Residual data-space vector `r_{i+1}` before `Γ⁻¹`-normalization. -/
  rawR : Fin m → ℝ
  /-- Scalar normalization factor `β_{i+1} = ‖r_{i+1}‖_{Γ⁻¹}`. -/
  beta : ℝ
  /-- `Γ⁻¹`-normalized vector `u_{i+1}` (`0` when `β_{i+1} = 0`). -/
  u : Fin m → ℝ
  /-- Residual vector `s_{i+1} = Γ⁻¹ u_{i+1} - β_{i+1} v_i` before `M`-normalization. -/
  rawS : Fin m → ℝ
  /-- Scalar normalization factor `α_{i+1} = ‖s_{i+1}‖_M`. -/
  alpha : ℝ
  /-- `M`-normalized representative vector `v_{i+1}` (`0` when `α_{i+1} = 0`). -/
  v : Fin m → ℝ

/-- Full 0-based Q-GKB state sequence generated by `(M, Γ, y)`. -/
noncomputable def qgkbRec (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    ℕ → QGKBStep m
  | 0 =>
    let b := Real.sqrt (y ⬝ᵥ Γ⁻¹ *ᵥ y)
    let u := if b = 0 then 0 else b⁻¹ • y
    let s := Γ⁻¹ *ᵥ u
    let a := Real.sqrt (s ⬝ᵥ M *ᵥ s)
    let v := if a = 0 then 0 else a⁻¹ • s
    ⟨y, b, u, s, a, v⟩
  | i + 1 =>
    let prev := qgkbRec M Γ y i
    let r := M *ᵥ prev.v - prev.alpha • prev.u
    let b := Real.sqrt (r ⬝ᵥ Γ⁻¹ *ᵥ r)
    let u := if b = 0 then 0 else b⁻¹ • r
    let s := Γ⁻¹ *ᵥ u - b • prev.v
    let a := Real.sqrt (s ⬝ᵥ M *ᵥ s)
    let v := if a = 0 then 0 else a⁻¹ • s
    ⟨r, b, u, s, a, v⟩

/-- Q-GKB subdiagonal / initialization scalar `β_{i+1}` (0-based index `i`). -/
noncomputable def qgkbBeta (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) : ℝ :=
  (qgkbRec M Γ y i).beta

/-- Q-GKB `Γ⁻¹`-normalized vector `u_{i+1}` (0-based index `i`). -/
noncomputable def qgkbU (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    Fin m → ℝ :=
  (qgkbRec M Γ y i).u

/-- Q-GKB unnormalized step vector `s_{i+1}` (0-based index `i`). -/
noncomputable def qgkbRawS (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    Fin m → ℝ :=
  (qgkbRec M Γ y i).rawS

/-- Q-GKB diagonal scalar `α_{i+1}` (0-based index `i`). -/
noncomputable def qgkbAlpha (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) : ℝ :=
  (qgkbRec M Γ y i).alpha

/-- Q-GKB `M`-normalized representative vector `v_{i+1}` (0-based index `i`). -/
noncomputable def qgkbV (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    Fin m → ℝ :=
  (qgkbRec M Γ y i).v

/-- Q-GKB unnormalized residual vector `r_{i+1}` (0-based index `i`). -/
noncomputable def qgkbRawR (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    Fin m → ℝ :=
  (qgkbRec M Γ y i).rawR

/-- Nonnegativity of `qgkbBeta`. -/
theorem qgkbBeta_nonneg (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    0 ≤ qgkbBeta M Γ y i := by
  cases i <;> exact Real.sqrt_nonneg _

/-- Nonnegativity of `qgkbAlpha`. -/
theorem qgkbAlpha_nonneg (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    0 ≤ qgkbAlpha M Γ y i := by
  cases i <;> exact Real.sqrt_nonneg _

/-- Initialization formula `r_0 = y`. -/
@[simp]
theorem qgkbRawR_zero (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    qgkbRawR M Γ y 0 = y := rfl

/-- Recursion formula `r_{i+1} = M v_i - α_i u_i`. -/
theorem qgkbRawR_succ (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    qgkbRawR M Γ y (i + 1) = M *ᵥ qgkbV M Γ y i - qgkbAlpha M Γ y i • qgkbU M Γ y i := rfl

/-- Initialization formula `s_0 = Γ⁻¹ u_0`. -/
theorem qgkbRawS_zero (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    qgkbRawS M Γ y 0 = Γ⁻¹ *ᵥ qgkbU M Γ y 0 := rfl

/-- Recursion formula `s_{i+1} = Γ⁻¹ u_{i+1} - β_{i+1} v_i`. -/
theorem qgkbRawS_succ (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    qgkbRawS M Γ y (i + 1) =
      Γ⁻¹ *ᵥ qgkbU M Γ y (i + 1) - qgkbBeta M Γ y (i + 1) • qgkbV M Γ y i := rfl

/-- Explicit expansion `u_i = (if β_i = 0 then 0 else β_i⁻¹ • r_i)`. -/
theorem qgkbU_eq_ite (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    qgkbU M Γ y i =
      if qgkbBeta M Γ y i = 0 then 0 else (qgkbBeta M Γ y i)⁻¹ • qgkbRawR M Γ y i := by
  cases i <;> rfl

/-- Explicit expansion `v_i = (if α_i = 0 then 0 else α_i⁻¹ • s_i)`. -/
theorem qgkbV_eq_ite (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    qgkbV M Γ y i =
      if qgkbAlpha M Γ y i = 0 then 0 else (qgkbAlpha M Γ y i)⁻¹ • qgkbRawS M Γ y i := by
  cases i <;> rfl

/-- Squared norm formula `β_i² = r_iᵀ Γ⁻¹ r_i` when `Γ.PosDef`. -/
theorem qgkbBeta_sq (M : Matrix (Fin m) (Fin m) ℝ) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) (i : ℕ) :
    qgkbBeta M Γ y i ^ 2 = qgkbRawR M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y i := by
  have hnn : 0 ≤ qgkbRawR M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y i := by
    simpa only [star_trivial] using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg _
  cases i <;> exact Real.sq_sqrt hnn

/-- Squared norm formula `α_i² = s_iᵀ M s_i` when `M.PosSemidef`. -/
theorem qgkbAlpha_sq {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    qgkbAlpha M Γ y i ^ 2 = qgkbRawS M Γ y i ⬝ᵥ M *ᵥ qgkbRawS M Γ y i := by
  have hnn : 0 ≤ qgkbRawS M Γ y i ⬝ᵥ M *ᵥ qgkbRawS M Γ y i := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg _
  cases i <;> exact Real.sq_sqrt hnn

/-- Exact vector equality `β_i u_i = r_i` when `Γ.PosDef` (including `β_i = 0`). -/
theorem qgkbBeta_smul_qgkbU (M : Matrix (Fin m) (Fin m) ℝ) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) (i : ℕ) :
    qgkbBeta M Γ y i • qgkbU M Γ y i = qgkbRawR M Γ y i := by
  have hb_zero : qgkbBeta M Γ y i = 0 → qgkbRawR M Γ y i = 0 := fun hb ↦ by
    have hdot : qgkbRawR M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y i = 0 := by
      rw [← qgkbBeta_sq M hΓ y i, hb]; norm_num
    by_contra hne
    have hpos : 0 < qgkbRawR M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y i := by
      simpa only [star_trivial] using hΓ.inv.dotProduct_mulVec_pos hne
    linarith
  by_cases hb : qgkbBeta M Γ y i = 0
  · rw [qgkbU_eq_ite, ite_eq_left hb, hb, zero_smul, (hb_zero hb).symm]
  · rw [qgkbU_eq_ite, ite_eq_right hb, smul_smul, mul_inv_cancel₀ hb, one_smul]

/-- Initialization identity `β_0 u_0 = y` when `Γ.PosDef`. -/
theorem qgkbBeta_smul_qgkbU_zero (M : Matrix (Fin m) (Fin m) ℝ) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    qgkbBeta M Γ y 0 • qgkbU M Γ y 0 = y :=
  qgkbBeta_smul_qgkbU M hΓ y 0

/-- Step identity `β_{i+1} u_{i+1} = M v_i - α_i u_i` when `Γ.PosDef`. -/
theorem qgkbBeta_smul_qgkbU_succ (M : Matrix (Fin m) (Fin m) ℝ) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) (i : ℕ) :
    qgkbBeta M Γ y (i + 1) • qgkbU M Γ y (i + 1) =
      M *ᵥ qgkbV M Γ y i - qgkbAlpha M Γ y i • qgkbU M Γ y i :=
  qgkbBeta_smul_qgkbU M hΓ y (i + 1)

/-- Conditional vector identity `α_i v_i = s_i` when `α_i ≠ 0`. -/
theorem qgkbAlpha_smul_qgkbV_of_ne_zero (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {i : ℕ} (ha : qgkbAlpha M Γ y i ≠ 0) :
    qgkbAlpha M Γ y i • qgkbV M Γ y i = qgkbRawS M Γ y i := by
  rw [qgkbV_eq_ite, ite_eq_right ha, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma posSemidef_mulVec_eq_zero_of_dotProduct {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) {s : Fin m → ℝ} (hs : s ⬝ᵥ M *ᵥ s = 0) : M *ᵥ s = 0 := by
  have hsym : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  ext j
  by_contra hne
  let e : Fin m → ℝ := Pi.single j 1
  have hnonneg : ∀ t : ℝ, 0 ≤ (s + t • e) ⬝ᵥ M *ᵥ (s + t • e) := fun t ↦ by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (s + t • e)
  have hsym_e : e ⬝ᵥ M *ᵥ s = s ⬝ᵥ M *ᵥ e := by
    conv_lhs => rw [← hsym]
    exact Matrix.dotProduct_transpose_mulVec M e s
  have hexp : ∀ t : ℝ, (s + t • e) ⬝ᵥ M *ᵥ (s + t • e) =
      2 * (e ⬝ᵥ M *ᵥ s) * t + (e ⬝ᵥ M *ᵥ e) * t ^ 2 := fun t ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hs, hsym_e]
    simp only [smul_eq_mul]
    ring
  have hdot_e : e ⬝ᵥ M *ᵥ s = (M *ᵥ s) j := by
    simp [e, dotProduct, Pi.single_apply]
  rw [hdot_e] at hexp
  have he : 0 ≤ e ⬝ᵥ M *ᵥ e := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg e
  set c := (M *ᵥ s) j
  set a := e ⬝ᵥ M *ᵥ e
  have hc0 : c ≠ 0 := hne
  have hquad := hnonneg (-(c / (a + 1)))
  rw [hexp] at hquad
  have hpos : 0 < a + 1 := by linarith
  have hneg : 2 * c * -(c / (a + 1)) + a * (-(c / (a + 1))) ^ 2 =
      -(c ^ 2 * (a + 2) / (a + 1) ^ 2) := by field_simp [hpos.ne']; ring
  rw [hneg] at hquad
  have hc2 : 0 < c ^ 2 * (a + 2) / (a + 1) ^ 2 := by positivity
  linarith

/-- Unconditional matrix-vector identity `α_i (M v_i) = M s_i` when `M.PosSemidef`. -/
theorem qgkbAlpha_smul_mulVec_qgkbV {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (i : ℕ) :
    qgkbAlpha M Γ y i • (M *ᵥ qgkbV M Γ y i) = M *ᵥ qgkbRawS M Γ y i := by
  by_cases ha : qgkbAlpha M Γ y i = 0
  · have hMs : M *ᵥ qgkbRawS M Γ y i = 0 := by
      refine posSemidef_mulVec_eq_zero_of_dotProduct hM ?_
      rw [← qgkbAlpha_sq hM Γ y i, ha]; norm_num
    rw [ha, zero_smul, hMs]
  · rw [← Matrix.mulVec_smul, qgkbAlpha_smul_qgkbV_of_ne_zero M Γ y ha]

/-- When `M = dataGram G S` with `S.PosDef`, `α_i (Gᵀ v_i) = Gᵀ s_i` holds unconditionally. -/
theorem qgkbAlpha_smul_transpose_mulVec_qgkbV (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (i : ℕ) :
    qgkbAlpha (dataGram G S) Γ y i • (Gᵀ *ᵥ qgkbV (dataGram G S) Γ y i) =
      Gᵀ *ᵥ qgkbRawS (dataGram G S) Γ y i := by
  by_cases ha : qgkbAlpha (dataGram G S) Γ y i = 0
  · have hs : qgkbRawS (dataGram G S) Γ y i ⬝ᵥ
        (dataGram G S) *ᵥ qgkbRawS (dataGram G S) Γ y i = 0 := by
      rw [← qgkbAlpha_sq (posSemidef_dataGram G hS.posSemidef) Γ y i, ha]; norm_num
    have hGt : Gᵀ *ᵥ qgkbRawS (dataGram G S) Γ y i = 0 := by
      have hm : (WithLp.toLp 2 (qgkbRawS (dataGram G S) Γ y i)) ∈ dataNullspace G S := by
        rw [mem_dataNullspace_iff_inner_eq_zero G hS.posSemidef]
        simpa only [Matrix.toEuclideanCLM_apply] using
          (Matrix.inner_toEuclideanCLM (dataGram G S)
            (WithLp.toLp 2 (qgkbRawS (dataGram G S) Γ y i))
            (WithLp.toLp 2 (qgkbRawS (dataGram G S) Γ y i))).trans hs
      have hlin := (mem_dataNullspace_iff_transpose G hS _).mp hm
      exact congrArg WithLp.ofLp hlin
    rw [ha, zero_smul, hGt]
  · rw [← Matrix.mulVec_smul, qgkbAlpha_smul_qgkbV_of_ne_zero _ Γ y ha]

/-- Abstract quotient-space GKB step 1 (Section 3.1):
`β_0 • ⟨u_0⟩ = ⟨y⟩`, `α_0 • [v_0] = 𝒯^* ⟨u_0⟩`. -/
theorem qgkb_abstract_zero (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) :
    (qgkbBeta (dataGram G S) Γ y.ofLp 0 •
        (⟨WithLp.toLp 2 (qgkbU (dataGram G S) Γ y.ofLp 0)⟩ : WeightedSpace Γ⁻¹ hΓ.inv) = ⟨y⟩) ∧
      (qgkbAlpha (dataGram G S) Γ y.ofLp 0 •
        DataQuotientSpace.mkQuot G S hS (WithLp.toLp 2 (qgkbV (dataGram G S) Γ y.ofLp 0)) =
        LinearMap.adjoint (dataForward G hS hΓ)
          ⟨WithLp.toLp 2 (qgkbU (dataGram G S) Γ y.ofLp 0)⟩) := by
  refine ⟨WeightedSpace.ext ?_, ?_⟩
  · apply WithLp.ofLp_injective 2
    exact qgkbBeta_smul_qgkbU_zero (dataGram G S) hΓ y.ofLp
  · rw [adjoint_dataForward, ← map_smul]
    have hM := posSemidef_dataGram G hS
    rw [DataQuotientSpace.mkQuot_eq_iff, mem_dataNullspace_iff]
    apply WithLp.ofLp_injective 2
    change (dataGram G S) *ᵥ
        (qgkbAlpha (dataGram G S) Γ y.ofLp 0 • qgkbV (dataGram G S) Γ y.ofLp 0 -
          Γ⁻¹ *ᵥ qgkbU (dataGram G S) Γ y.ofLp 0) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, qgkbAlpha_smul_mulVec_qgkbV hM Γ y.ofLp 0,
      ← qgkbRawS_zero (dataGram G S) Γ y.ofLp, sub_self]

/-- Abstract quotient-space GKB recursion (Section 3.1): for every `i : ℕ`,
`β_{i+1} ⟨u_{i+1}⟩ = 𝒯 [v_i] - α_i ⟨u_i⟩` and
`α_{i+1} [v_{i+1}] = 𝒯^* ⟨u_{i+1}⟩ - β_{i+1} [v_i]`. -/
theorem qgkb_abstract_succ (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    (qgkbBeta (dataGram G S) Γ y.ofLp (i + 1) •
        (⟨WithLp.toLp 2 (qgkbU (dataGram G S) Γ y.ofLp (i + 1))⟩ : WeightedSpace Γ⁻¹ hΓ.inv) =
      dataForward G hS hΓ
          (DataQuotientSpace.mkQuot G S hS (WithLp.toLp 2 (qgkbV (dataGram G S) Γ y.ofLp i))) -
        qgkbAlpha (dataGram G S) Γ y.ofLp i •
          ⟨WithLp.toLp 2 (qgkbU (dataGram G S) Γ y.ofLp i)⟩) ∧
      (qgkbAlpha (dataGram G S) Γ y.ofLp (i + 1) •
        DataQuotientSpace.mkQuot G S hS (WithLp.toLp 2 (qgkbV (dataGram G S) Γ y.ofLp (i + 1))) =
      LinearMap.adjoint (dataForward G hS hΓ)
          ⟨WithLp.toLp 2 (qgkbU (dataGram G S) Γ y.ofLp (i + 1))⟩ -
        qgkbBeta (dataGram G S) Γ y.ofLp (i + 1) •
          DataQuotientSpace.mkQuot G S hS (WithLp.toLp 2 (qgkbV (dataGram G S) Γ y.ofLp i))) := by
  refine ⟨WeightedSpace.ext ?_, ?_⟩
  · rw [dataForward_mkQuot, WeightedSpace.toEuclidean_sub, WeightedSpace.toEuclidean_smul,
      WeightedSpace.toEuclidean_smul]
    apply WithLp.ofLp_injective 2
    exact qgkbBeta_smul_qgkbU_succ (dataGram G S) hΓ y.ofLp i
  · rw [adjoint_dataForward, ← map_smul, ← map_smul, ← map_sub, DataQuotientSpace.mkQuot_eq_iff,
      mem_dataNullspace_iff]
    apply WithLp.ofLp_injective 2
    have hM := posSemidef_dataGram G hS
    change (dataGram G S) *ᵥ
        (qgkbAlpha (dataGram G S) Γ y.ofLp (i + 1) • qgkbV (dataGram G S) Γ y.ofLp (i + 1) -
          (Γ⁻¹ *ᵥ qgkbU (dataGram G S) Γ y.ofLp (i + 1) -
            qgkbBeta (dataGram G S) Γ y.ofLp (i + 1) • qgkbV (dataGram G S) Γ y.ofLp i)) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, qgkbAlpha_smul_mulVec_qgkbV hM Γ y.ofLp (i + 1),
      ← qgkbRawS_succ (dataGram G S) Γ y.ofLp i, sub_self]

/-- Unconditional unit norm check: whenever `β_i ≠ 0`, `u_iᵀ Γ⁻¹ u_i = 1`. -/
theorem qgkbU_dotProduct_inv_self (M : Matrix (Fin m) (Fin m) ℝ) {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {i : ℕ} (hb : qgkbBeta M Γ y i ≠ 0) :
    qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y i = 1 := by
  rw [qgkbU_eq_ite, ite_eq_right hb, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← qgkbBeta_sq M hΓ y i]
  field_simp [hb]

/-- Unconditional unit norm check: whenever `α_i ≠ 0`, `v_iᵀ M v_i = 1`. -/
theorem qgkbV_dotProduct_mulVec_self {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) {i : ℕ} (ha : qgkbAlpha M Γ y i ≠ 0) :
    qgkbV M Γ y i ⬝ᵥ M *ᵥ qgkbV M Γ y i = 1 := by
  rw [qgkbV_eq_ite, ite_eq_right ha, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← qgkbAlpha_sq hM Γ y i]
  field_simp [ha]

end QGKBRecursion

section OrthonormalityAndBreakdown

variable {m n : ℕ}

private lemma symm_dotProduct_mulVec_comm {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M)
    (a b : Fin m → ℝ) : a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := by
  conv_lhs => rw [← hM]
  exact Matrix.dotProduct_transpose_mulVec M a b

private lemma symm_dotProduct_mulVec_left {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M)
    (a b : Fin m → ℝ) : a ⬝ᵥ M *ᵥ b = (M *ᵥ a) ⬝ᵥ b :=
  (symm_dotProduct_mulVec_comm hM a b).trans (dotProduct_comm _ _)

private lemma qgkbAlpha_zero_of_beta_zero (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (hb : qgkbBeta M Γ y 0 = 0) : qgkbAlpha M Γ y 0 = 0 := by
  have hu0 : qgkbU M Γ y 0 = 0 := by rw [qgkbU_eq_ite, ite_eq_left hb]
  have hs0 : qgkbRawS M Γ y 0 = 0 := by rw [qgkbRawS_zero, hu0, Matrix.mulVec_zero]
  change Real.sqrt (qgkbRawS M Γ y 0 ⬝ᵥ M *ᵥ qgkbRawS M Γ y 0) = 0
  rw [hs0, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]

private lemma qgkb_orthonormality_induction {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    ∀ k : ℕ, (∀ i < k, qgkbAlpha M Γ y i ≠ 0 ∧ qgkbBeta M Γ y i ≠ 0) →
      (∀ i < k, ∀ j < k,
        qgkbV M Γ y i ⬝ᵥ M *ᵥ qgkbV M Γ y j = if i = j then 1 else 0) ∧
      (∀ i < k, ∀ j < k,
        qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y j = if i = j then 1 else 0) ∧
      (qgkbBeta M Γ y k ≠ 0 →
        (∀ i < k, qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y k = 0) ∧
        qgkbU M Γ y k ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y k = 1) := by
  have hMsym : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hΓisym : Γ⁻¹ᵀ = Γ⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian).eq
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim,
      fun i hi ↦ (Nat.not_lt_zero i hi).elim, fun hbk ↦ ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim,
        qgkbU_dotProduct_inv_self M hΓ y hbk⟩⟩
  | succ k ih =>
    intro hact
    have hact_k : ∀ i < k, qgkbAlpha M Γ y i ≠ 0 ∧ qgkbBeta M Γ y i ≠ 0 :=
      fun i hi ↦ hact i (Nat.lt_succ_of_lt hi)
    obtain ⟨hVk, hUk, hUk_next⟩ := ih hact_k
    have hak : qgkbAlpha M Γ y k ≠ 0 := (hact k (Nat.lt_succ_self k)).1
    have hbk : qgkbBeta M Γ y k ≠ 0 := (hact k (Nat.lt_succ_self k)).2
    obtain ⟨hU_orth, hU_norm⟩ := hUk_next hbk
    have hU_succ : ∀ i < k + 1, ∀ j < k + 1,
        qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y j = if i = j then 1 else 0 := by
      intro i hi j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hUk i hi' j hj'
        · rw [ite_eq_right hi'.ne]; exact hU_orth i hi'
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · rw [ite_eq_right hj'.ne', symm_dotProduct_mulVec_comm hΓisym]
          exact hU_orth j hj'
        · rw [ite_eq_left rfl]; exact hU_norm
    have hs_orth : ∀ i < k, qgkbV M Γ y i ⬝ᵥ M *ᵥ qgkbRawS M Γ y k = 0 := by
      intro i hi
      cases k with
      | zero => exact (Nat.not_lt_zero i hi).elim
      | succ p =>
        have hMvi : M *ᵥ qgkbV M Γ y i =
            qgkbBeta M Γ y (i + 1) • qgkbU M Γ y (i + 1) +
              qgkbAlpha M Γ y i • qgkbU M Γ y i := by
          rw [qgkbBeta_smul_qgkbU_succ M hΓ y i, sub_add_cancel]
        have hdot_left :
            qgkbV M Γ y i ⬝ᵥ M *ᵥ qgkbRawS M Γ y (p + 1) =
              (M *ᵥ qgkbV M Γ y i) ⬝ᵥ
                (Γ⁻¹ *ᵥ qgkbU M Γ y (p + 1) - qgkbBeta M Γ y (p + 1) • qgkbV M Γ y p) := by
          rw [symm_dotProduct_mulVec_left hMsym, qgkbRawS_succ]
        rw [hdot_left, dotProduct_sub, hMvi, add_dotProduct, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, ← hMvi]
        have h1 : qgkbU M Γ y (i + 1) ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y (p + 1) =
            if i + 1 = p + 1 then 1 else 0 :=
          hU_succ (i + 1) (by omega) (p + 1) (Nat.lt_succ_self (p + 1))
        have h2 : qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y (p + 1) = 0 := by
          have := hU_succ i (by omega) (p + 1) (Nat.lt_succ_self (p + 1))
          rwa [ite_eq_right (by omega)] at this
        have h3 : (M *ᵥ qgkbV M Γ y i) ⬝ᵥ qgkbV M Γ y p = if i = p then 1 else 0 := by
          rw [dotProduct_comm, hVk p (Nat.lt_succ_self p) i (by omega)]
          simp only [eq_comm]
        rw [h1, h2, h3]
        by_cases hip : i = p
        · subst hip; simp
        · simp [hip]
    have hV_orth : ∀ i < k, qgkbV M Γ y i ⬝ᵥ M *ᵥ qgkbV M Γ y k = 0 := fun i hi ↦ by
      conv_lhs => rhs; rw [qgkbV_eq_ite, ite_eq_right hak, Matrix.mulVec_smul]
      rw [dotProduct_smul, hs_orth i hi, smul_zero]
    have hV_norm : qgkbV M Γ y k ⬝ᵥ M *ᵥ qgkbV M Γ y k = 1 :=
      qgkbV_dotProduct_mulVec_self hM Γ y hak
    have hV_succ : ∀ i < k + 1, ∀ j < k + 1,
        qgkbV M Γ y i ⬝ᵥ M *ᵥ qgkbV M Γ y j = if i = j then 1 else 0 := by
      intro i hi j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hVk i hi' j hj'
        · rw [ite_eq_right hi'.ne]; exact hV_orth i hi'
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · rw [ite_eq_right hj'.ne', symm_dotProduct_mulVec_comm hMsym]
          exact hV_orth j hj'
        · rw [ite_eq_left rfl]; exact hV_norm
    refine ⟨hV_succ, hU_succ,
      fun hbk_next ↦ ⟨fun i hi ↦ ?_, qgkbU_dotProduct_inv_self M hΓ y hbk_next⟩⟩
    have hΓui : Γ⁻¹ *ᵥ qgkbU M Γ y i =
        qgkbAlpha M Γ y i • qgkbV M Γ y i +
          if i = 0 then 0 else qgkbBeta M Γ y i • qgkbV M Γ y (i - 1) := by
      cases i with
      | zero =>
        simp only [↓reduceIte, add_zero, ← qgkbRawS_zero]
        exact (qgkbAlpha_smul_qgkbV_of_ne_zero M Γ y (hact 0 (Nat.zero_lt_succ k)).1).symm
      | succ p =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [qgkbAlpha_smul_qgkbV_of_ne_zero M Γ y (hact (p + 1) (by omega)).1, qgkbRawS_succ]
        abel
    have hrdot : qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y (k + 1) = 0 := by
      have hl : qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y (k + 1) =
          (Γ⁻¹ *ᵥ qgkbU M Γ y i) ⬝ᵥ (M *ᵥ qgkbV M Γ y k - qgkbAlpha M Γ y k • qgkbU M Γ y k) := by
        rw [symm_dotProduct_mulVec_left hΓisym, qgkbRawR_succ]
      rw [hl, dotProduct_sub]
      have hterm1 :
          (Γ⁻¹ *ᵥ qgkbU M Γ y i) ⬝ᵥ (M *ᵥ qgkbV M Γ y k) =
            if i = k then qgkbAlpha M Γ y k else 0 := by
        rw [hΓui, add_dotProduct, smul_dotProduct, hV_succ i hi k (Nat.lt_succ_self k)]
        have hprev : (if i = 0 then 0 else qgkbBeta M Γ y i • qgkbV M Γ y (i - 1)) ⬝ᵥ
            M *ᵥ qgkbV M Γ y k = 0 := by
          split_ifs with h0
          · exact zero_dotProduct _
          · rw [smul_dotProduct, hV_succ (i - 1) (by omega) k (Nat.lt_succ_self k),
              ite_eq_right (by omega), smul_zero]
        rw [hprev, add_zero]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      have hterm2 :
          (Γ⁻¹ *ᵥ qgkbU M Γ y i) ⬝ᵥ (qgkbAlpha M Γ y k • qgkbU M Γ y k) =
            if i = k then qgkbAlpha M Γ y k else 0 := by
        rw [dotProduct_smul, ← symm_dotProduct_mulVec_left hΓisym,
          hU_succ i hi k (Nat.lt_succ_self k)]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      rw [hterm1, hterm2, sub_self]
    conv_lhs => rhs; rw [qgkbU_eq_ite, ite_eq_right hbk_next, Matrix.mulVec_smul]
    rw [dotProduct_smul, hrdot, smul_zero]

private lemma rank_le_of_mulVec_orthonormal {M : Matrix (Fin m) (Fin m) ℝ} {k : ℕ}
    {v : ℕ → Fin m → ℝ}
    (hv : ∀ i < k, ∀ j < k, v i ⬝ᵥ M *ᵥ v j = if i = j then 1 else 0) :
    k ≤ M.rank := by
  let f : Fin k → EuclideanSpace ℝ (Fin m) := fun j ↦ M.toEuclideanLin (WithLp.toLp 2 (v j.1))
  have hind : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
    have hdot : (WithLp.toLp 2 (v j.1)).ofLp ⬝ᵥ (∑ i : Fin k, c i • f i).ofLp = 0 := by
      rw [hc]; simp
    have hsum : (∑ i : Fin k, c i • f i).ofLp = ∑ i : Fin k, c i • (M *ᵥ v i.1) := by
      rw [WithLp.ofLp_sum]; refine Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsum, dotProduct_sum] at hdot
    have hj : (∑ i : Fin k, (v j.1 ⬝ᵥ c i • (M *ᵥ v i.1))) = c j := by
      have hterm : ∀ i : Fin k, v j.1 ⬝ᵥ c i • (M *ᵥ v i.1) = if i = j then c j else 0 := fun i ↦ by
        rw [dotProduct_smul, hv j.1 j.2 i.1 i.2, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
          simp [hij, hne]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hj ▸ hdot
  have hspan : Submodule.span ℝ (Set.range f) ≤ LinearMap.range M.toEuclideanLin :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ⟨WithLp.toLp 2 (v j.1), rfl⟩)
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := (finrank_span_eq_card hind).symm
    _ ≤ Module.finrank ℝ (LinearMap.range M.toEuclideanLin) := Submodule.finrank_mono hspan
    _ = M.rank := (Matrix.rank_eq_finrank_range_toEuclideanLin M).symm

/-- Existence and rank upper bound of the finite Q-GKB breakdown step: when `M.PosSemidef`,
`Γ.PosDef`, and `α_0 ≠ 0`, there exists `1 ≤ k ≤ M.rank` with `α_k β_k = 0`. -/
theorem exists_qgkbBreakdown_le_rank {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) (ha0 : qgkbAlpha M Γ y 0 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M.rank ∧ qgkbAlpha M Γ y k * qgkbBeta M Γ y k = 0 := by
  by_contra hnone
  push Not at hnone
  have hb0 : qgkbBeta M Γ y 0 ≠ 0 := fun hb ↦ ha0 (qgkbAlpha_zero_of_beta_zero M Γ y hb)
  have hact : ∀ i < M.rank + 1, qgkbAlpha M Γ y i ≠ 0 ∧ qgkbBeta M Γ y i ≠ 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact ⟨ha0, hb0⟩
    · exact mul_ne_zero_iff.mp (hnone i hipos (Nat.lt_succ_iff.mp hi))
  obtain ⟨hV, -, -⟩ := qgkb_orthonormality_induction hM hΓ y (M.rank + 1) hact
  have hle := rank_le_of_mulVec_orthonormal hV
  omega

/-- Q-GKB breakdown step `k_b` (Section 3.1): `0` if `α_0 = 0`, otherwise
`min {k ≥ 1 | α_k β_k = 0}`. -/
noncomputable def qgkbBreakdownStep (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) : ℕ :=
  @ite ℕ (qgkbAlpha M Γ y 0 = 0) (Classical.propDecidable _) 0
    (@dite ℕ (∃ k : ℕ, 1 ≤ k ∧ qgkbAlpha M Γ y k * qgkbBeta M Γ y k = 0)
      (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
      (fun _ ↦ 0))

/-- Upper bound `k_b ≤ k` whenever `k ≥ 1` and `α_k β_k = 0`. -/
theorem qgkbBreakdownStep_le_of_mul_eq_zero (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hmul : qgkbAlpha M Γ y k * qgkbBeta M Γ y k = 0) :
    qgkbBreakdownStep M Γ y ≤ k := by
  classical
  by_cases ha0 : qgkbAlpha M Γ y 0 = 0
  · simp only [qgkbBreakdownStep, ite_eq_left ha0]; exact Nat.zero_le _
  · have hex : ∃ j : ℕ, 1 ≤ j ∧ qgkbAlpha M Γ y j * qgkbBeta M Γ y j = 0 := ⟨k, hk1, hmul⟩
    rw [qgkbBreakdownStep, ite_eq_right ha0, dite_eq_left hex]
    exact @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex _ ⟨hk1, hmul⟩

/-- At breakdown step `k_b = 0`, `α_0 = 0` (when `M.PosSemidef`, `Γ.PosDef`). -/
theorem qgkbBreakdownStep_eq_zero_iff {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    qgkbBreakdownStep M Γ y = 0 ↔ qgkbAlpha M Γ y 0 = 0 := by
  classical
  refine ⟨fun hkb ↦ ?_, fun ha0 ↦ by simp only [qgkbBreakdownStep, ite_eq_left ha0]⟩
  by_contra ha0
  obtain ⟨k₀, hk₀1, -, hk₀mul⟩ := exists_qgkbBreakdown_le_rank hM hΓ y ha0
  have hex : ∃ k : ℕ, 1 ≤ k ∧ qgkbAlpha M Γ y k * qgkbBeta M Γ y k = 0 := ⟨k₀, hk₀1, hk₀mul⟩
  have hdef : qgkbBreakdownStep M Γ y =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex := by
    simp only [qgkbBreakdownStep, ite_eq_right ha0, dite_eq_left hex]
  have h1 : 1 ≤ qgkbBreakdownStep M Γ y :=
    hdef ▸ (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex).1
  omega

/-- For `k_b ≥ 1` (`α_0 ≠ 0`), `α_{k_b} β_{k_b} = 0` and `k_b ≤ M.rank`. -/
theorem qgkbBreakdownStep_spec {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) (ha0 : qgkbAlpha M Γ y 0 ≠ 0) :
    1 ≤ qgkbBreakdownStep M Γ y ∧
      qgkbBreakdownStep M Γ y ≤ M.rank ∧
      qgkbAlpha M Γ y (qgkbBreakdownStep M Γ y) *
        qgkbBeta M Γ y (qgkbBreakdownStep M Γ y) = 0 := by
  classical
  obtain ⟨k₀, hk₀1, hk₀rank, hk₀mul⟩ := exists_qgkbBreakdown_le_rank hM hΓ y ha0
  have hex : ∃ k : ℕ, 1 ≤ k ∧ qgkbAlpha M Γ y k * qgkbBeta M Γ y k = 0 := ⟨k₀, hk₀1, hk₀mul⟩
  have hdef : qgkbBreakdownStep M Γ y =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex := by
    simp only [qgkbBreakdownStep, ite_eq_right ha0, dite_eq_left hex]
  rw [hdef]
  have hspec := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  exact ⟨hspec.1,
    (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex _ ⟨hk₀1, hk₀mul⟩).trans hk₀rank,
    hspec.2⟩

/-- Unconditional upper bound `k_b ≤ M.rank` when `M.PosSemidef`, `Γ.PosDef`. -/
theorem qgkbBreakdownStep_le_rank_dataGram {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    qgkbBreakdownStep M Γ y ≤ M.rank := by
  by_cases ha0 : qgkbAlpha M Γ y 0 = 0
  · rw [(qgkbBreakdownStep_eq_zero_iff hM hΓ y).mpr ha0]; exact Nat.zero_le _
  · exact (qgkbBreakdownStep_spec hM hΓ y ha0).2.1

/-- Rank upper bound `k_b ≤ rank(G)` when `M = dataGram G S` with `S, Γ ≻ 0`. -/
theorem qgkbBreakdownStep_le_rank (G : Matrix (Fin m) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    qgkbBreakdownStep (dataGram G S) Γ y ≤ G.rank := by
  calc qgkbBreakdownStep (dataGram G S) Γ y
      ≤ (dataGram G S).rank := qgkbBreakdownStep_le_rank_dataGram
        (posSemidef_dataGram G hS.posSemidef) hΓ y
    _ = G.rank := rank_dataGram_eq_rank G hS

/-- At `k = k_b`, `α_{k_b} = 0` unconditionally when `M.PosSemidef`, `Γ.PosDef`. -/
theorem qgkbAlpha_breakdown_eq_zero {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    qgkbAlpha M Γ y (qgkbBreakdownStep M Γ y) = 0 := by
  by_cases ha0 : qgkbAlpha M Γ y 0 = 0
  · rwa [(qgkbBreakdownStep_eq_zero_iff hM hΓ y).mpr ha0]
  · obtain ⟨-, -, hmul⟩ := qgkbBreakdownStep_spec hM hΓ y ha0
    rcases mul_eq_zero.mp hmul with ha | hb
    · exact ha
    · have hu : qgkbU M Γ y (qgkbBreakdownStep M Γ y) = 0 := by
        rw [qgkbU_eq_ite, ite_eq_left hb]
      have hpos : 1 ≤ qgkbBreakdownStep M Γ y := (qgkbBreakdownStep_spec hM hΓ y ha0).1
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hpos)
      rw [hp, Nat.succ_eq_add_one]
      have hs : qgkbRawS M Γ y (p + 1) = 0 := by
        rw [qgkbRawS_succ, ← Nat.succ_eq_add_one, ← hp, hu, hb, Matrix.mulVec_zero, zero_smul,
          sub_zero]
      change Real.sqrt (qgkbRawS M Γ y (p + 1) ⬝ᵥ M *ᵥ qgkbRawS M Γ y (p + 1)) = 0
      rw [hs, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]

/-- For every `i < k_b`, both `α_i ≠ 0` and `β_i ≠ 0` hold (hence `0 < α_i` and `0 < β_i`). -/
theorem qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {i : ℕ}
    (hi : i < qgkbBreakdownStep M Γ y) :
    qgkbAlpha M Γ y i ≠ 0 ∧ qgkbBeta M Γ y i ≠ 0 := by
  classical
  have ha0 : qgkbAlpha M Γ y 0 ≠ 0 := by
    intro h0
    rw [(qgkbBreakdownStep_eq_zero_iff hM hΓ y).mpr h0] at hi
    omega
  obtain ⟨k₀, hk₀1, -, hk₀mul⟩ := exists_qgkbBreakdown_le_rank hM hΓ y ha0
  have hex : ∃ k : ℕ, 1 ≤ k ∧ qgkbAlpha M Γ y k * qgkbBeta M Γ y k = 0 := ⟨k₀, hk₀1, hk₀mul⟩
  have hdef : qgkbBreakdownStep M Γ y =
      @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex := by
    simp only [qgkbBreakdownStep, ite_eq_right ha0, dite_eq_left hex]
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact ⟨ha0, fun hb ↦ ha0 (qgkbAlpha_zero_of_beta_zero M Γ y hb)⟩
  · have hmin := @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex _ (hdef ▸ hi)
    push Not at hmin
    exact mul_ne_zero_iff.mp (hmin hipos)

/-- Every `α_i` with `i < k_b` is strictly positive. -/
theorem qgkbAlpha_pos_of_lt {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {i : ℕ} (hi : i < qgkbBreakdownStep M Γ y) :
    0 < qgkbAlpha M Γ y i :=
  lt_of_le_of_ne (qgkbAlpha_nonneg M Γ y i)
    (qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt hM hΓ y hi).1.symm

/-- Every `β_i` with `i < k_b` is strictly positive. -/
theorem qgkbBeta_pos_of_lt {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {i : ℕ} (hi : i < qgkbBreakdownStep M Γ y) :
    0 < qgkbBeta M Γ y i :=
  lt_of_le_of_ne (qgkbBeta_nonneg M Γ y i)
    (qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt hM hΓ y hi).2.symm

/-- `M`-orthonormality of `{v_i}_{i < k}` for every `k ≤ k_b`. -/
theorem qgkbV_dotProduct_mulVec_of_le {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk : k ≤ qgkbBreakdownStep M Γ y)
    {i j : ℕ} (hi : i < k) (hj : j < k) :
    qgkbV M Γ y i ⬝ᵥ M *ᵥ qgkbV M Γ y j = if i = j then 1 else 0 :=
  (qgkb_orthonormality_induction hM hΓ y k
    (fun _ ht ↦ qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt hM hΓ y (ht.trans_le hk))).1
    i hi j hj

/-- `Γ⁻¹`-orthonormality of `{u_i}_{i < k}` for every `k ≤ k_b`. -/
theorem qgkbU_dotProduct_inv_of_le {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk : k ≤ qgkbBreakdownStep M Γ y)
    {i j : ℕ} (hi : i < k) (hj : j < k) :
    qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y j = if i = j then 1 else 0 :=
  (qgkb_orthonormality_induction hM hΓ y k
    (fun _ ht ↦ qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt hM hΓ y (ht.trans_le hk))).2.1
    i hi j hj

/-- `Γ⁻¹`-orthonormality of `{u_i}_{i ≤ k}` whenever `k ≤ k_b` and `β_k ≠ 0`. -/
theorem qgkbU_dotProduct_inv_succ_of_le {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk : k ≤ qgkbBreakdownStep M Γ y)
    (hbk : qgkbBeta M Γ y k ≠ 0) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    qgkbU M Γ y i ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y j = if i = j then 1 else 0 := by
  have hΓisym : Γ⁻¹ᵀ = Γ⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hΓ.inv.isHermitian).eq
  obtain ⟨-, hUk, hUk_next⟩ := qgkb_orthonormality_induction hM hΓ y k
    (fun _ ht ↦ qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt hM hΓ y (ht.trans_le hk))
  obtain ⟨horth, hnorm⟩ := hUk_next hbk
  rcases Nat.eq_or_lt_of_le hi with rfl | hi'
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · rw [ite_eq_left rfl]; exact hnorm
    · rw [ite_eq_right hj'.ne', symm_dotProduct_mulVec_comm hΓisym]
      exact horth j hj'
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · rw [ite_eq_right hi'.ne]; exact horth i hi'
    · exact hUk i hi' j hj'

end OrthonormalityAndBreakdown

section QGKBMatricesAndBidiag

variable {m n : ℕ}

/-- Matrix `U_{k+1} = (u_0, ..., u_k) ∈ ℝ^{m × (k + 1)}` (Section 3.1). -/
noncomputable def qgkbMatU (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin (k + 1)) ℝ :=
  Matrix.of fun r j ↦ qgkbU M Γ y j.1 r

/-- Matrix `V_k = (v_0, ..., v_{k-1}) ∈ ℝ^{m × k}` (Section 3.1). -/
noncomputable def qgkbMatV (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun r j ↦ qgkbV M Γ y j.1 r

/-- Lower bidiagonal matrix `B_k ∈ ℝ^{(k+1) × k}` (Section 3.1):
`B_k(j, j) = α_j`, `B_k(j+1, j) = β_{j+1}`. -/
noncomputable def qgkbBidiag (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then qgkbAlpha M Γ y j.1
    else if i.1 = j.1 + 1 then qgkbBeta M Γ y (j.1 + 1)
    else 0

@[simp]
theorem qgkbMatU_apply (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ)
    (r : Fin m) (j : Fin (k + 1)) :
    qgkbMatU M Γ y k r j = qgkbU M Γ y j.1 r := rfl

@[simp]
theorem qgkbMatV_apply (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ)
    (r : Fin m) (j : Fin k) :
    qgkbMatV M Γ y k r j = qgkbV M Γ y j.1 r := rfl

@[simp]
theorem qgkbBidiag_apply (M Γ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (k : ℕ)
    (i : Fin (k + 1)) (j : Fin k) :
    qgkbBidiag M Γ y k i j =
      if i.1 = j.1 then qgkbAlpha M Γ y j.1
      else if i.1 = j.1 + 1 then qgkbBeta M Γ y (j.1 + 1)
      else 0 := rfl

/-- `M`-orthonormality of `V_k` for every `k ≤ k_b`: `V_kᵀ M V_k = 1`. -/
theorem qgkbMatV_transpose_mul_mul_qgkbMatV {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) :
    (qgkbMatV M Γ y k)ᵀ * M * qgkbMatV M Γ y k = 1 := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
  have hcol : (M * qgkbMatV M Γ y k) = Matrix.of fun r c ↦ (M *ᵥ qgkbV M Γ y c.1) r := by
    ext r c; rfl
  rw [hcol]
  simpa only [Matrix.transpose_apply, qgkbMatV, Matrix.of_apply, dotProduct, Fin.ext_iff] using
    qgkbV_dotProduct_mulVec_of_le hM hΓ y hk i.2 j.2

/-- `Γ⁻¹`-orthonormality of the leading `k` columns of `U_{k+1}` for every `k ≤ k_b`. -/
theorem qgkbMatU_castSucc_transpose_mul_inv_mul {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) :
    ((qgkbMatU M Γ y k).submatrix id Fin.castSucc)ᵀ * Γ⁻¹ *
        ((qgkbMatU M Γ y k).submatrix id Fin.castSucc) = 1 := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Fin.val_castSucc, qgkbMatU_apply, Matrix.one_apply, Fin.ext_iff]
  exact qgkbU_dotProduct_inv_of_le hM hΓ y hk i.2 j.2

/-- `Γ⁻¹`-orthonormality of `U_{k+1}` whenever `k ≤ k_b` and `β_k ≠ 0`. -/
theorem qgkbMatU_transpose_mul_inv_mul {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk : k ≤ qgkbBreakdownStep M Γ y)
    (hbk : qgkbBeta M Γ y k ≠ 0) :
    (qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k = 1 := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, qgkbMatU_apply, Matrix.one_apply,
    Fin.ext_iff]
  exact qgkbU_dotProduct_inv_succ_of_le hM hΓ y hk hbk
    (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)

/-- Unconditional product identity `U_{k+1}ᵀ Γ⁻¹ U_{k+1} B_k = B_k` for all `k ≤ k_b`,
holding even when `k = k_b` and `β_{k_b} = 0`. -/
theorem qgkbMatU_transpose_mul_inv_mul_qgkbBidiag {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) :
    (qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k * qgkbBidiag M Γ y k = qgkbBidiag M Γ y k := by
  by_cases hbk : qgkbBeta M Γ y k = 0
  · have huk : qgkbU M Γ y k = 0 := by rw [qgkbU_eq_ite, ite_eq_left hbk]
    ext i j
    rw [Matrix.mul_apply]
    have hdot : ∀ r : Fin (k + 1),
        ((qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k) i r * qgkbBidiag M Γ y k r j =
          if r = i then qgkbBidiag M Γ y k i j else 0 := fun r ↦ by
      have hG : ((qgkbMatU M Γ y k)ᵀ * Γ⁻¹ * qgkbMatU M Γ y k) i r =
          qgkbU M Γ y i.1 ⬝ᵥ Γ⁻¹ *ᵥ qgkbU M Γ y r.1 := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, qgkbMatU_apply]
        rfl
      rw [hG]
      by_cases hrk : r.1 = k
      · have hB0 : qgkbBidiag M Γ y k r j = 0 := by
          simp only [qgkbBidiag_apply]
          have hne1 : r.1 ≠ j.1 := by omega
          rw [ite_eq_right hne1]
          by_cases hrj : r.1 = j.1 + 1
          · have hjk : j.1 + 1 = k := by omega
            rw [ite_eq_left hrj, hjk, hbk]
          · rw [ite_eq_right hrj]
        rw [hB0, mul_zero]
        split_ifs with hri
        · subst hri; exact hB0.symm
        · rfl
      · by_cases hik : i.1 = k
        · have hui0 : qgkbU M Γ y i.1 = 0 := by rw [hik, huk]
          rw [hui0, zero_dotProduct, zero_mul]
          split_ifs with hri
          · subst hri; contradiction
          · rfl
        · rw [qgkbU_dotProduct_inv_of_le hM hΓ y hk (by omega) (by omega)]
          split_ifs with hri hri' <;> simp_all [Fin.ext_iff]
    rw [Finset.sum_congr rfl fun r _ ↦ hdot r]
    simp
  · rw [qgkbMatU_transpose_mul_inv_mul hM hΓ y hk hbk, Matrix.one_mul]

/-- First bidiagonal relation (Proposition 3.1 Part (a)): `β_0 U_{k+1} e_0 = y` for every
`k : ℕ` when `Γ.PosDef`. -/
theorem qgkbBeta_smul_qgkbMatU_mulVec_single (M : Matrix (Fin m) (Fin m) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : Fin m → ℝ) (k : ℕ) :
    qgkbBeta M Γ y 0 • (qgkbMatU M Γ y k *ᵥ Pi.single 0 1) = y := by
  ext r
  rw [Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  change qgkbBeta M Γ y 0 * qgkbU M Γ y 0 r = y r
  exact congrFun (qgkbBeta_smul_qgkbU_zero M hΓ y) r

/-- Second bidiagonal relation (Proposition 3.1 Part (a)): `M V_k = U_{k+1} B_k` for
every `k : ℕ` when `Γ.PosDef`. -/
theorem mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag (M : Matrix (Fin m) (Fin m) ℝ)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) (y : Fin m → ℝ) (k : ℕ) :
    M * qgkbMatV M Γ y k = qgkbMatU M Γ y k * qgkbBidiag M Γ y k := by
  ext r j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hcol : (∑ s : Fin m, M r s * qgkbMatV M Γ y k s j) = (M *ᵥ qgkbV M Γ y j.1) r := rfl
  rw [hcol]
  have hstep : M *ᵥ qgkbV M Γ y j.1 =
      qgkbAlpha M Γ y j.1 • qgkbU M Γ y j.1 +
        qgkbBeta M Γ y (j.1 + 1) • qgkbU M Γ y (j.1 + 1) := by
    rw [qgkbBeta_smul_qgkbU_succ M hΓ y j.1]; abel
  have hsum :
      (∑ i : Fin (k + 1), qgkbMatU M Γ y k r i * qgkbBidiag M Γ y k i j) =
        qgkbAlpha M Γ y j.1 * qgkbU M Γ y j.1 r +
          qgkbBeta M Γ y (j.1 + 1) * qgkbU M Γ y (j.1 + 1) r := by
    let j₀ : Fin (k + 1) := ⟨j.1, by omega⟩
    let j₁ : Fin (k + 1) := ⟨j.1 + 1, by omega⟩
    have hjne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1)))
      (fun i ↦ qgkbMatU M Γ y k r i * qgkbBidiag M Γ y k i j) (Finset.mem_univ j₀)
    rw [← hsplit]
    have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ :=
      Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₁⟩
    have hsplit2 := Finset.add_sum_erase _
      (fun i ↦ qgkbMatU M Γ y k r i * qgkbBidiag M Γ y k i j) hj₁_mem
    rw [← hsplit2]
    have hrest :
        (∑ i ∈ (Finset.univ.erase j₀).erase j₁,
          qgkbMatU M Γ y k r i * qgkbBidiag M Γ y k i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ j₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hne0 : i.1 ≠ j.1 := fun h ↦ hi0 (Fin.ext h)
      have hne1 : i.1 ≠ j.1 + 1 := fun h ↦ hi1 (Fin.ext h)
      simp [qgkbBidiag_apply, hne0, hne1]
    rw [hrest, add_zero]
    have hB0 : qgkbBidiag M Γ y k j₀ j = qgkbAlpha M Γ y j.1 := by
      simp [qgkbBidiag_apply, j₀]
    have hB1 : qgkbBidiag M Γ y k j₁ j = qgkbBeta M Γ y (j.1 + 1) := by
      simp [qgkbBidiag_apply, j₁]
    rw [hB0, hB1]
    simp only [qgkbMatU, Matrix.of_apply, j₀, j₁]
    ring
  rw [hsum, hstep]
  rfl

/-- Unconditional positivity of `B_kᵀ B_k` for all `k ≤ k_b`. -/
theorem posDef_transpose_mul_self_qgkbBidiag {M Γ : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep M Γ y) :
    ((qgkbBidiag M Γ y k)ᵀ * qgkbBidiag M Γ y k).PosDef := by
  have hpsd : ((qgkbBidiag M Γ y k)ᵀ * qgkbBidiag M Γ y k).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (qgkbBidiag M Γ y k)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hnorm : x ⬝ᵥ x ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by
    have hi : x i ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_self_nonneg (x a))).mp h0 i
        (Finset.mem_univ i)
      simpa [sq] using this
    exact sq_eq_zero_iff.mp hi)
  have hBne : qgkbBidiag M Γ y k *ᵥ x ≠ 0 := by
    intro hBx
    have h1 : (qgkbMatU M Γ y k * qgkbBidiag M Γ y k) *ᵥ x = 0 := by
      rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero]
    rw [← mul_qgkbMatV_eq_qgkbMatU_mul_qgkbBidiag M hΓ y k] at h1
    have h2 : x ⬝ᵥ ((qgkbMatV M Γ y k)ᵀ * M * qgkbMatV M Γ y k) *ᵥ x = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, dotProduct_zero]
    rw [qgkbMatV_transpose_mul_mul_qgkbMatV hM hΓ y hk, Matrix.one_mulVec] at h2
    exact hnorm h2
  have hpos : 0 < (qgkbBidiag M Γ y k *ᵥ x) ⬝ᵥ (qgkbBidiag M Γ y k *ᵥ x) := by
    have hle := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
      mul_self_nonneg ((qgkbBidiag M Γ y k *ᵥ x) i)
    refine lt_of_le_of_ne hle fun heq ↦ hBne (funext fun i ↦ ?_)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_self_nonneg ((qgkbBidiag M Γ y k *ᵥ x) j))).mp heq.symm i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  simpa only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose] using hpos

/-- Unconditional raw third bidiagonal relation (Proposition 3.1 Part (a), raw residual form):
for all `k ≤ k_b`, `Γ⁻¹ U_{k+1} = V_k B_kᵀ + s_{k+1} e_{k+1}ᵀ`. -/
theorem inv_mul_qgkbMatU_eq_raw {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk : k ≤ qgkbBreakdownStep M Γ y) :
    Γ⁻¹ * qgkbMatU M Γ y k =
      qgkbMatV M Γ y k * (qgkbBidiag M Γ y k)ᵀ +
        Matrix.vecMulVec (qgkbRawS M Γ y k) (Pi.single (Fin.last k) 1) := by
  ext r j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  change (Γ⁻¹ *ᵥ qgkbU M Γ y j.1) r =
      (∑ a : Fin k, qgkbV M Γ y a.1 r * qgkbBidiag M Γ y k j a) +
        qgkbRawS M Γ y k r * (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℝ) j
  by_cases hjk : j.1 = k
  · have hj_last : j = Fin.last k := Fin.ext hjk
    subst hj_last
    cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.last_zero, Fin.val_zero,
        Pi.single_eq_same, mul_one]
      rw [qgkbRawS_zero]
    | succ p =>
      have hp_mem : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hp_mem]
      have hrest :
          ∑ a ∈ Finset.univ.erase ⟨p, Nat.lt_succ_self p⟩,
              qgkbV M Γ y a.1 r * qgkbBidiag M Γ y (p + 1) (Fin.last (p + 1)) a = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hne : a ≠ ⟨p, Nat.lt_succ_self p⟩ := (Finset.mem_erase.mp ha).1
        have hne1 : (Fin.last (p + 1) : Fin (p + 2)).1 ≠ a.1 := by
          simp only [Fin.val_last]; omega
        have hne2 : (Fin.last (p + 1) : Fin (p + 2)).1 ≠ a.1 + 1 := by
          simp only [Fin.val_last, ne_eq, Nat.add_right_cancel_iff]
          intro h
          exact hne (Fin.ext h.symm)
        rw [Fin.val_last] at hne1 hne2
        rw [qgkbBidiag_apply, Fin.val_last, ite_eq_right hne1, ite_eq_right hne2, mul_zero]
      rw [hrest, add_zero, Pi.single_eq_same, mul_one]
      have hBlast : qgkbBidiag M Γ y (p + 1) (Fin.last (p + 1)) ⟨p, Nat.lt_succ_self p⟩ =
          qgkbBeta M Γ y (p + 1) := by
        simp [qgkbBidiag_apply]
      rw [hBlast, qgkbRawS_succ]
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hj_lt : j.1 < k := by omega
    have hj_ne_last : j ≠ Fin.last k := fun h ↦ hjk (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hj_ne_last, mul_zero, add_zero]
    have ha_j : (⟨j.1, hj_lt⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ ha_j]
    have haj : qgkbV M Γ y j.1 r * qgkbBidiag M Γ y k j ⟨j.1, hj_lt⟩ =
        qgkbV M Γ y j.1 r * qgkbAlpha M Γ y j.1 := by
      simp [qgkbBidiag_apply]
    rw [haj]
    have hak : qgkbAlpha M Γ y j.1 ≠ 0 :=
      (qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt hM hΓ y (hj_lt.trans_le hk)).1
    have hsm : qgkbV M Γ y j.1 r * qgkbAlpha M Γ y j.1 = qgkbRawS M Γ y j.1 r := by
      have := congrFun (qgkbAlpha_smul_qgkbV_of_ne_zero M Γ y hak) r
      simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using this
    rw [hsm]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hrest :
          ∑ a ∈ Finset.univ.erase ⟨j.1, hj_lt⟩, qgkbV M Γ y a.1 r * qgkbBidiag M Γ y k j a = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hne : a ≠ ⟨j.1, hj_lt⟩ := (Finset.mem_erase.mp ha).1
        have hne1 : j.1 ≠ a.1 := fun h ↦ hne (Fin.ext h.symm)
        have hne2 : j.1 ≠ a.1 + 1 := by omega
        rw [qgkbBidiag_apply, ite_eq_right hne1, ite_eq_right hne2, mul_zero]
      rw [hrest, add_zero, hj0, qgkbRawS_zero]
    · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
      have hp_eq : j.1 = p + 1 := hp
      have hp_lt : p < k := by omega
      have hp_ne : (⟨p, hp_lt⟩ : Fin k) ≠ ⟨j.1, hj_lt⟩ := by simp [Fin.ext_iff, hp_eq]
      have hp_mem : (⟨p, hp_lt⟩ : Fin k) ∈ Finset.univ.erase ⟨j.1, hj_lt⟩ :=
        Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hp_mem]
      have hrest :
          ∑ a ∈ (Finset.univ.erase ⟨j.1, hj_lt⟩).erase ⟨p, hp_lt⟩,
              qgkbV M Γ y a.1 r * qgkbBidiag M Γ y k j a = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hne_p : a ≠ ⟨p, hp_lt⟩ := (Finset.mem_erase.mp ha).1
        have hne_j : a ≠ ⟨j.1, hj_lt⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have hne1 : j.1 ≠ a.1 := fun h ↦ hne_j (Fin.ext h.symm)
        have hne2 : j.1 ≠ a.1 + 1 := fun h ↦ hne_p (Fin.ext (show a.1 = p by omega))
        rw [qgkbBidiag_apply, ite_eq_right hne1, ite_eq_right hne2, mul_zero]
      rw [hrest, add_zero]
      have hBp : qgkbBidiag M Γ y k j ⟨p, hp_lt⟩ = qgkbBeta M Γ y (p + 1) := by
        simp [qgkbBidiag_apply, hp_eq]
      rw [hBp]
      have hss : qgkbRawS M Γ y (p + 1) r =
          (Γ⁻¹ *ᵥ qgkbU M Γ y (p + 1)) r - qgkbBeta M Γ y (p + 1) * qgkbV M Γ y p r := rfl
      rw [hp_eq, hss]
      ring

/-- Conditional normalized third bidiagonal relation (Proposition 3.1 Part (a)):
`Γ⁻¹ U_{k+1} = V_k B_kᵀ + α_k v_k e_kᵀ` holds whenever `k ≤ k_b` and
`k < k_b ∨ α_k ≠ 0 ∨ β_k = 0`. -/
theorem inv_mul_qgkbMatU_eq {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk : k ≤ qgkbBreakdownStep M Γ y)
    (hcond : k < qgkbBreakdownStep M Γ y ∨ qgkbAlpha M Γ y k ≠ 0 ∨ qgkbBeta M Γ y k = 0) :
    Γ⁻¹ * qgkbMatU M Γ y k =
      qgkbMatV M Γ y k * (qgkbBidiag M Γ y k)ᵀ +
        qgkbAlpha M Γ y k • Matrix.vecMulVec (qgkbV M Γ y k) (Pi.single (Fin.last k) 1) := by
  have hraw := inv_mul_qgkbMatU_eq_raw hM hΓ y hk
  have hs_eq : qgkbRawS M Γ y k = qgkbAlpha M Γ y k • qgkbV M Γ y k := by
    rcases hcond with hlt | ha | hb
    · exact (qgkbAlpha_smul_qgkbV_of_ne_zero M Γ y
        (qgkbAlpha_ne_zero_and_beta_ne_zero_of_lt hM hΓ y hlt).1).symm
    · exact (qgkbAlpha_smul_qgkbV_of_ne_zero M Γ y ha).symm
    · have hu : qgkbU M Γ y k = 0 := by rw [qgkbU_eq_ite, ite_eq_left hb]
      have hsz : qgkbRawS M Γ y k = 0 := by
        cases k with
        | zero => rw [qgkbRawS_zero, hu, Matrix.mulVec_zero]
        | succ p => rw [qgkbRawS_succ, hu, hb, Matrix.mulVec_zero, zero_smul, sub_zero]
      have haz : qgkbAlpha M Γ y k = 0 := by
        cases k with
        | zero => exact qgkbAlpha_zero_of_beta_zero M Γ y hb
        | succ p =>
          change Real.sqrt (qgkbRawS M Γ y (p + 1) ⬝ᵥ M *ᵥ qgkbRawS M Γ y (p + 1)) = 0
          rw [hsz, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]
      rw [hsz, haz, zero_smul]
  rw [hraw, hs_eq]
  congr 1
  ext r j
  simp [Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]

/-- Left-multiplied third bidiagonal relation (`M`): left multiplication by `M` eliminates any
`ker(M)` remainder `s_{k_b+1}`, holding unconditionally for all `k ≤ k_b`. -/
theorem mul_inv_mul_qgkbMatU_eq {M Γ : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ} (hk : k ≤ qgkbBreakdownStep M Γ y) :
    M * (Γ⁻¹ * qgkbMatU M Γ y k) =
      M * (qgkbMatV M Γ y k * (qgkbBidiag M Γ y k)ᵀ +
        qgkbAlpha M Γ y k • Matrix.vecMulVec (qgkbV M Γ y k) (Pi.single (Fin.last k) 1)) := by
  have hraw := congrArg (M * ·) (inv_mul_qgkbMatU_eq_raw hM hΓ y hk)
  refine hraw.trans ?_
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul]
  congr 1
  ext r j
  let e : Fin (k + 1) → ℝ := Pi.single (Fin.last k) 1
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ s : Fin m, M r s * (qgkbRawS M Γ y k s * e j) =
    qgkbAlpha M Γ y k * ∑ s : Fin m, M r s * (qgkbV M Γ y k s * e j)
  calc ∑ s : Fin m, M r s * (qgkbRawS M Γ y k s * e j)
      = (M *ᵥ qgkbRawS M Γ y k) r * e j := by
          simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; rfl
    _ = (qgkbAlpha M Γ y k • (M *ᵥ qgkbV M Γ y k)) r * e j := by
          rw [qgkbAlpha_smul_mulVec_qgkbV hM Γ y k]
    _ = qgkbAlpha M Γ y k * ∑ s : Fin m, M r s * (qgkbV M Γ y k s * e j) := by
          simp_rw [← mul_assoc (M r _)]; rw [← Finset.sum_mul]
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]; ring

/-- Unconditional `Gᵀ`-left-multiplied identity `Gᵀ Γ⁻¹ U_{k+1} = Gᵀ V_k B_kᵀ` at `k = k_b`
(and `... + Gᵀ α_k v_k e_kᵀ` for any `k ≤ k_b`). -/
theorem transpose_mul_inv_mul_qgkbMatU_eq (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) {k : ℕ}
    (hk : k ≤ qgkbBreakdownStep (dataGram G S) Γ y) :
    Gᵀ * (Γ⁻¹ * qgkbMatU (dataGram G S) Γ y k) =
      Gᵀ * (qgkbMatV (dataGram G S) Γ y k * (qgkbBidiag (dataGram G S) Γ y k)ᵀ +
        qgkbAlpha (dataGram G S) Γ y k •
          Matrix.vecMulVec (qgkbV (dataGram G S) Γ y k) (Pi.single (Fin.last k) 1)) := by
  have hraw := congrArg (Gᵀ * ·)
    (inv_mul_qgkbMatU_eq_raw (posSemidef_dataGram G hS.posSemidef) hΓ y hk)
  refine hraw.trans ?_
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul]
  congr 1
  ext r j
  let e : Fin (k + 1) → ℝ := Pi.single (Fin.last k) 1
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ s : Fin m, Gᵀ r s * (qgkbRawS (dataGram G S) Γ y k s * e j) =
    qgkbAlpha (dataGram G S) Γ y k *
      ∑ s : Fin m, Gᵀ r s * (qgkbV (dataGram G S) Γ y k s * e j)
  calc ∑ s : Fin m, Gᵀ r s * (qgkbRawS (dataGram G S) Γ y k s * e j)
      = (Gᵀ *ᵥ qgkbRawS (dataGram G S) Γ y k) r * e j := by
          simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; rfl
    _ = (qgkbAlpha (dataGram G S) Γ y k • (Gᵀ *ᵥ qgkbV (dataGram G S) Γ y k)) r * e j := by
          rw [qgkbAlpha_smul_transpose_mulVec_qgkbV G hS Γ y k]
    _ = qgkbAlpha (dataGram G S) Γ y k *
          ∑ s : Fin m, Gᵀ r s * (qgkbV (dataGram G S) Γ y k s * e j) := by
          simp_rw [← mul_assoc (Gᵀ r _)]; rw [← Finset.sum_mul]
          simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]; ring

/-- At breakdown `k = k_b`, the remainder `α_{k_b}` vanishes so
`Gᵀ (Γ⁻¹ U_{k_b+1}) = Gᵀ V_{k_b} B_{k_b}ᵀ` unconditionally. -/
theorem transpose_mul_inv_mul_qgkbMatU_breakdown (G : Matrix (Fin m) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (hΓ : Γ.PosDef) (y : Fin m → ℝ) :
    Gᵀ * (Γ⁻¹ * qgkbMatU (dataGram G S) Γ y (qgkbBreakdownStep (dataGram G S) Γ y)) =
      Gᵀ * (qgkbMatV (dataGram G S) Γ y (qgkbBreakdownStep (dataGram G S) Γ y) *
        (qgkbBidiag (dataGram G S) Γ y (qgkbBreakdownStep (dataGram G S) Γ y))ᵀ) := by
  rw [transpose_mul_inv_mul_qgkbMatU_eq G hS hΓ y le_rfl,
    qgkbAlpha_breakdown_eq_zero (posSemidef_dataGram G hS.posSemidef) hΓ y, zero_smul, add_zero]

/-- Boundary counterexample for the literal third bidiagonal relation of Proposition 3.1 Part (a)
at breakdown: on `m = 2`, `n = 1`, `G = (1; 0)`, `S = 1`, `Γ = 1`, `y = (1, 1)`, we have `S ≻ 0`,
`Γ ≻ 0`, `y ≠ 0`, and breakdown step `k_b = 1`, yet the normalized third bidiagonal identity
`Γ⁻¹ U_2 = V_1 B_1ᵀ + α_2 v_2 e_2ᵀ` fails because `s_2 = (0, -√2) ∈ ker(M)` is nonzero while
`α_2 v_2 = 0`. -/
theorem not_qgkb_third_bidiag_at_breakdown :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
      (Γ : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ),
      S.PosDef ∧ Γ.PosDef ∧ y ≠ 0 ∧ qgkbBreakdownStep (dataGram G S) Γ y = 1 ∧
        Γ⁻¹ * qgkbMatU (dataGram G S) Γ y 1 ≠
          qgkbMatV (dataGram G S) Γ y 1 * (qgkbBidiag (dataGram G S) Γ y 1)ᵀ +
            qgkbAlpha (dataGram G S) Γ y 1 •
              Matrix.vecMulVec (qgkbV (dataGram G S) Γ y 1) (Pi.single (Fin.last 1) 1) := by
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := dataGram G S
  have hM : M = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, dataGram_def, G, S, Matrix.mul_apply]
  have hy0 : y ≠ 0 := fun h ↦ by have := congrFun h 0; simp [y] at this
  have hΓi : Γ⁻¹ = 1 := inv_one
  have hb0_val : qgkbBeta M Γ y 0 = Real.sqrt 2 := by
    change Real.sqrt (y ⬝ᵥ Γ⁻¹ *ᵥ y) = Real.sqrt 2
    rw [hΓi, Matrix.one_mulVec]
    have hdot : y ⬝ᵥ y = 2 := by simp [y, dotProduct]
    rw [hdot]
  have hb0_ne : qgkbBeta M Γ y 0 ≠ 0 := by rw [hb0_val]; positivity
  have hu0_val : qgkbU M Γ y 0 = fun _ ↦ (Real.sqrt 2)⁻¹ := by
    rw [qgkbU_eq_ite, ite_eq_right hb0_ne, qgkbRawR_zero, hb0_val]; ext i; simp [y]
  have hs0_val : qgkbRawS M Γ y 0 = fun _ ↦ (Real.sqrt 2)⁻¹ := by
    rw [qgkbRawS_zero, hΓi, Matrix.one_mulVec, hu0_val]
  have ha0_val : qgkbAlpha M Γ y 0 = (Real.sqrt 2)⁻¹ := by
    change Real.sqrt (qgkbRawS M Γ y 0 ⬝ᵥ M *ᵥ qgkbRawS M Γ y 0) = _
    have hdot : qgkbRawS M Γ y 0 ⬝ᵥ M *ᵥ qgkbRawS M Γ y 0 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [hs0_val, hM]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sq]
    rw [hdot, Real.sqrt_sq (by positivity)]
  have ha0_ne : qgkbAlpha M Γ y 0 ≠ 0 := by rw [ha0_val]; positivity
  have hv0_val : qgkbV M Γ y 0 = fun _ ↦ 1 := by
    rw [qgkbV_eq_ite, ite_eq_right ha0_ne, hs0_val, ha0_val]
    ext i; simp [inv_inv]
  have hs2_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hr1_val : qgkbRawR M Γ y 1 = fun i ↦ if i = 0 then (1 / 2 : ℝ) else -(1 / 2) := by
    rw [qgkbRawR_succ, hv0_val, ha0_val, hu0_val, hM]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, hs2_inv]; ring
  have hb1_val : qgkbBeta M Γ y 1 = (Real.sqrt 2)⁻¹ := by
    change Real.sqrt (qgkbRawR M Γ y 1 ⬝ᵥ Γ⁻¹ *ᵥ qgkbRawR M Γ y 1) = _
    rw [hΓi, Matrix.one_mulVec, hr1_val]
    have hdot : (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) ⬝ᵥ
        (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) = ((Real.sqrt 2)⁻¹) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hdot, Real.sqrt_sq (by positivity)]
  have hb1_ne : qgkbBeta M Γ y 1 ≠ 0 := by rw [hb1_val]; positivity
  have hu1_val : qgkbU M Γ y 1 = fun i ↦ if i = 0 then (Real.sqrt 2)⁻¹ else -((Real.sqrt 2)⁻¹) := by
    rw [qgkbU_eq_ite, ite_eq_right hb1_ne, hr1_val, hb1_val]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    have hinv2 : Real.sqrt 2 * (2⁻¹ : ℝ) = (Real.sqrt 2)⁻¹ := by
      field_simp [hsq2]; rw [Real.sq_sqrt (by norm_num)]
    ext i
    fin_cases i
    · simp [inv_inv, hinv2]
    · simp [inv_inv, mul_neg, hinv2]
  have hs1_val : qgkbRawS M Γ y 1 = fun i ↦ if i = 0 then 0 else -Real.sqrt 2 := by
    rw [qgkbRawS_succ, hΓi, Matrix.one_mulVec, hu1_val, hb1_val, hv0_val]
    have hsum2 : -((Real.sqrt 2)⁻¹) - (Real.sqrt 2)⁻¹ = -Real.sqrt 2 := by
      have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp [hsq]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    ext i; fin_cases i <;> simp [hsum2]
  have ha1_val : qgkbAlpha M Γ y 1 = 0 := by
    change Real.sqrt (qgkbRawS M Γ y 1 ⬝ᵥ M *ᵥ qgkbRawS M Γ y 1) = 0
    rw [hs1_val, hM]
    have hdot : (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else -Real.sqrt 2) ⬝ᵥ
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else -Real.sqrt 2) = 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [hdot, Real.sqrt_zero]
  have hkb : qgkbBreakdownStep M Γ y = 1 :=
    le_antisymm
      (qgkbBreakdownStep_le_of_mul_eq_zero M Γ y le_rfl (by rw [ha1_val, zero_mul]))
      (qgkbBreakdownStep_spec
        (posSemidef_dataGram G Matrix.PosDef.one.posSemidef)
        Matrix.PosDef.one y ha0_ne).1
  refine ⟨G, S, Γ, y, Matrix.PosDef.one, Matrix.PosDef.one, hy0, hkb, fun heq ↦ ?_⟩
  have h11 := congrFun (congrFun heq (1 : Fin 2)) (1 : Fin 2)
  rw [hΓi, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, ha1_val, zero_smul, add_zero, Fin.sum_univ_one] at h11
  simp only [qgkbMatU_apply, qgkbMatV_apply, Matrix.transpose_apply, Fin.val_one,
    Fin.val_zero] at h11
  have hB10 : qgkbBidiag M Γ y 1 1 0 = (Real.sqrt 2)⁻¹ := by
    simp [qgkbBidiag_apply, hb1_val]
  rw [hu1_val, hv0_val, hB10] at h11
  simp only [one_ne_zero, ↓reduceIte, one_mul] at h11
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  linarith


end QGKBMatricesAndBidiag

end Papers.arxiv_2605_20770
