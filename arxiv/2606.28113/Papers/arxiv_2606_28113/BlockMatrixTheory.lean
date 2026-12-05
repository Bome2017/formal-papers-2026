module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_28113.LinearSplitting
public import Papers.arxiv_2606_28113.ProjectionSchemes

import Mathlib.Order.Prod.Lex.Basic

/-!
# Section 4 Block-Matrix Theory (`arXiv:2606.28113` §4)

Formalization of the PDE-increment equivalences, $3 \times 3$ block matrix representations
`\eqref{eq-M}`, `\eqref{GS-matrix}`, and repaired `\eqref{SGS-matrix}`, and the lexicographic
`Lex (Fin 3 × ι)` splitting bridge connecting the linearized block operator `\eqref{eq-M}` to the
Gauss–Seidel and symmetric Gauss–Seidel splittings of Section 3 in Yingxi
Miao and Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method for
Micromagnetics Simulations* (`arXiv:2606.28113v1`).

## Main declarations

- **Block packing & exchange sweeps**:
  `Papers.arxiv_2606_28113.packVec3`, `Papers.arxiv_2606_28113.block3x3Matrix`,
  `Papers.arxiv_2606_28113.gspmStep1Exchange`,
  `Papers.arxiv_2606_28113.sgspmBackwardExchange`,
  `Papers.arxiv_2606_28113.gspmStep1Exchange_increment`,
  `Papers.arxiv_2606_28113.sgspmBackwardExchange_increment`.
- **$3 \times 3$ block matrix systems (`\eqref{eq-M}`, `\eqref{GS-matrix}`, `\eqref{SGS-matrix}`)**:
  `Papers.arxiv_2606_28113.llgFrozenMatrix`, `Papers.arxiv_2606_28113.gsBlockLhs`,
  `Papers.arxiv_2606_28113.gsBlockRhs`, `Papers.arxiv_2606_28113.isUnit_gsBlockLhs`,
  `Papers.arxiv_2606_28113.gspm_eq_GS_matrix`,
  `Papers.arxiv_2606_28113.sgsBlockLhsRepaired`,
  `Papers.arxiv_2606_28113.sgsBlockLhsPrinted`, `Papers.arxiv_2606_28113.sgsBlockRhs`,
  `Papers.arxiv_2606_28113.isUnit_sgsBlockLhsRepaired`,
  `Papers.arxiv_2606_28113.sgspm_eq_SGS_matrix_repaired`.
- **Lexicographic `Lex (Fin 3 × ι)` splitting alignment**:
  `Papers.arxiv_2606_28113.llgFrozenMatrixLex`,
  `Papers.arxiv_2606_28113.llgFrozenMatrixLex_sub_strictLowerNegPart_eq_gsBlockLhs`,
  `Papers.arxiv_2606_28113.llgFrozenMatrixLex_strictUpperNegPart_eq_gsBlockRhs`,
  `Papers.arxiv_2606_28113.llgFrozenMatrixLex_sub_strictUpperNegPart_eq_sgsBlockLhsRepaired`,
  `Papers.arxiv_2606_28113.llgFrozenMatrixLex_strictLowerNegPart_eq_sgsBlockRhs`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`, Section 4
(, `lines 564–721`):
- PDE-increment forms (`lines 567–585`): `gspmStep1Exchange_increment`,
  `sgspmBackwardExchange_increment`.
- Forward GS matrix form (`\eqref{GS-matrix}`, `lines 588–642, 675–690`): `gsBlockLhs`,
  `gsBlockRhs`, `gspm_eq_GS_matrix`, `llgFrozenMatrixLex_sub_strictLowerNegPart_eq_gsBlockLhs`,
  `llgFrozenMatrixLex_strictUpperNegPart_eq_gsBlockRhs`.
- Linearized coefficient matrix (`\eqref{eq-M}`, `lines 608–635`): `llgFrozenMatrix`,
  `llgFrozenMatrixLex`.
- Backward & composite SGS matrix form (`\eqref{SGS-matrix}`, `lines 646–721`):
  `sgsBlockLhsRepaired`, `sgsBlockRhs`, `sgspm_eq_SGS_matrix_repaired`, `sgsBlockLhsPrinted`,
  `llgFrozenMatrixLex_sub_strictUpperNegPart_eq_sgsBlockLhsRepaired`,
  `llgFrozenMatrixLex_strictLowerNegPart_eq_sgsBlockRhs`.

## Formalization Notes

See `README.md#formalization-notes` (Section 4, `\eqref{SGS-matrix}`, lines 660–664 and
697–701): `sgsBlockLhsPrinted` writes the upper-triangular signs of $D + U$ instead of
`sgsBlockLhsRepaired` ($D - U$); see `SchemeWitnesses.lean` for the compiling counterexample.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_28113

/-! ### 1. Block vector and $3 \times 3$ block matrix packing -/

section BlockPacking

variable {ι : Type*}

/-- Pack a 3-component grid vector field `Fin 3 → ι → ℝ` into `Fin 3 × ι → ℝ`. -/
def packVec3 (m : Fin 3 → ι → ℝ) : Fin 3 × ι → ℝ :=
  fun p ↦ m p.1 p.2

theorem packVec3_def (m : Fin 3 → ι → ℝ) : packVec3 m = fun p ↦ m p.1 p.2 := rfl

@[simp]
theorem packVec3_apply (m : Fin 3 → ι → ℝ) (i : Fin 3) (p : ι) :
    packVec3 m (i, p) = m i p :=
  rfl

/-- Assemble a $3 \times 3$ grid-block operator into `Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ`. -/
def block3x3Matrix (B : Fin 3 → Fin 3 → Matrix ι ι ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

theorem block3x3Matrix_def (B : Fin 3 → Fin 3 → Matrix ι ι ℝ) :
    block3x3Matrix B = Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2 := rfl

@[simp]
theorem block3x3Matrix_apply (B : Fin 3 → Fin 3 → Matrix ι ι ℝ) (i j : Fin 3) (p q : ι) :
    block3x3Matrix B (i, p) (j, q) = B i j p q :=
  rfl

/-- Action of a block $3 \times 3$ matrix on a packed vector `packVec3 m`. -/
theorem block3x3Matrix_mulVec [Fintype ι] (B : Fin 3 → Fin 3 → Matrix ι ι ℝ)
    (m : Fin 3 → ι → ℝ) (i : Fin 3) (p : ι) :
    (block3x3Matrix B *ᵥ packVec3 m) (i, p) = ∑ j : Fin 3, (B i j *ᵥ m j) p := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type]

end BlockPacking

/-! ### 2. PDE-increment forms and $3 \times 3$ GS / SGS matrix equivalences -/

section TheorySection4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exchange-only forward Gauss–Seidel sweep (`ε = 1, f = 0`). -/
noncomputable def gspmStep1Exchange (L : Matrix ι ι ℝ) (dt : ℝ) (m_n : Fin 3 → ι → ℝ) :
    Fin 3 → ι → ℝ :=
  gspmStep1 L 1 dt 0 0 m_n

theorem gspmStep1Exchange_def (L : Matrix ι ι ℝ) (dt : ℝ) (m_n : Fin 3 → ι → ℝ) :
    gspmStep1Exchange L dt m_n = gspmStep1 L 1 dt 0 0 m_n := rfl

/-- Exchange-only backward symmetric Gauss–Seidel sweep (`ε = 1, f = 0`). -/
noncomputable def sgspmBackwardExchange (L : Matrix ι ι ℝ) (dt : ℝ)
    (m_n m_star : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  sgspmBackwardSweep L 1 dt 0 0 m_n m_star

theorem sgspmBackwardExchange_def (L : Matrix ι ι ℝ) (dt : ℝ) (m_n m_star : Fin 3 → ι → ℝ) :
    sgspmBackwardExchange L dt m_n m_star = sgspmBackwardSweep L 1 dt 0 0 m_n m_star := rfl

private lemma helmholtz_diff_pair {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {dt : ℝ}
    (hdt : 0 ≤ dt) (u v a b : ι → ℝ) :
    let gu := helmholtzSolve L (1 * dt) (u + dt • (0 : ι → ℝ))
    let gv := helmholtzSolve L (1 * dt) (v + dt • (0 : ι → ℝ))
    gu * b - gv * a =
      dt • (-a * ((-L) *ᵥ gv) + b * ((-L) *ᵥ gu)) + (u * b - v * a) := by
  intro gu gv
  have hu : gu = u + dt • ((-L) *ᵥ gu) := by
    dsimp only [gu]
    simpa only [one_smul, smul_zero, add_zero] using
      helmholtzSolve_eq_add_smul_lap hL zero_le_one hdt u 0
  have hv : gv = v + dt • ((-L) *ᵥ gv) := by
    dsimp only [gv]
    simpa only [one_smul, smul_zero, add_zero] using
      helmholtzSolve_eq_add_smul_lap hL zero_le_one hdt v 0
  ext p
  have hup := congrFun hu p
  have hvp := congrFun hv p
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul] at hup hvp ⊢
  rw [hup, hvp]
  ring

private lemma helmholtz_diff_self_pair {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {dt : ℝ}
    (hdt : 0 ≤ dt) (a b : ι → ℝ) :
    let ga := helmholtzSolve L (1 * dt) (a + dt • (0 : ι → ℝ))
    let gb := helmholtzSolve L (1 * dt) (b + dt • (0 : ι → ℝ))
    ga * b - gb * a = dt • (-a * ((-L) *ᵥ gb) + b * ((-L) *ᵥ ga)) := by
  intro ga gb
  rw [helmholtz_diff_pair hL hdt a b a b, mul_comm b a, sub_self, add_zero]

/-- **PDE-increment equivalence for forward Gauss–Seidel**:
with `g_i^s = (I - dt Δ_h)⁻¹ m_i^s` and `Δ_h = -L`, `gspmStep1Exchange` satisfies
`m_1^* - m_1^n = dt (-m_2^n Δ_h g_3^n + m_3^n Δ_h g_2^n)`,
`m_2^* - m_2^n = dt (-m_3^n Δ_h g_1^* + m_1^* Δ_h g_3^n)`, and
`m_3^* - m_3^n = dt (-m_1^* Δ_h g_2^* + m_2^* Δ_h g_1^*)`. -/
theorem gspmStep1Exchange_increment {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {dt : ℝ}
    (hdt : 0 ≤ dt) (m_n : Fin 3 → ι → ℝ) :
    let m_star := gspmStep1Exchange L dt m_n
    let g1n := helmholtzSolve L (1 * dt) (m_n 1 + dt • (0 : ι → ℝ))
    let g2n := helmholtzSolve L (1 * dt) (m_n 2 + dt • (0 : ι → ℝ))
    let g0s := helmholtzSolve L (1 * dt) (m_star 0 + dt • (0 : ι → ℝ))
    let g1s := helmholtzSolve L (1 * dt) (m_star 1 + dt • (0 : ι → ℝ))
    m_star 0 - m_n 0 = dt • (-m_n 1 * ((-L) *ᵥ g2n) + m_n 2 * ((-L) *ᵥ g1n)) ∧
      m_star 1 - m_n 1 = dt • (-m_n 2 * ((-L) *ᵥ g0s) + m_star 0 * ((-L) *ᵥ g2n)) ∧
      m_star 2 - m_n 2 = dt • (-m_star 0 * ((-L) *ᵥ g1s) + m_star 1 * ((-L) *ᵥ g0s)) := by
  intro m_star g1n g2n g0s g1s
  refine ⟨?_, ?_, ?_⟩
  · have h0 : m_star 0 = m_n 0 + (g1n * m_n 2 - g2n * m_n 1) := by
      rw [show m_star = gspmStep1 L 1 dt 0 0 m_n from gspmStep1Exchange_def L dt m_n]
      exact gspmStep1_apply_0 L 1 dt 0 0 m_n
    rw [h0, add_sub_cancel_left]
    exact helmholtz_diff_self_pair hL hdt (m_n 1) (m_n 2)
  · have h1 : m_star 1 = m_n 1 + (g2n * m_star 0 - g0s * m_n 2) := by
      rw [show m_star = gspmStep1 L 1 dt 0 0 m_n from gspmStep1Exchange_def L dt m_n]
      exact gspmStep1_apply_1 L 1 dt 0 0 m_n
    rw [h1, add_sub_cancel_left]
    exact helmholtz_diff_self_pair hL hdt (m_n 2) (m_star 0)
  · have h2 : m_star 2 = m_n 2 + (g0s * m_star 1 - g1s * m_star 0) := by
      rw [show m_star = gspmStep1 L 1 dt 0 0 m_n from gspmStep1Exchange_def L dt m_n]
      exact gspmStep1_apply_2 L 1 dt 0 0 m_n
    rw [h2, add_sub_cancel_left]
    exact helmholtz_diff_self_pair hL hdt (m_star 0) (m_star 1)

/-- **PDE-increment equivalence for backward symmetric Gauss–Seidel**:
with `g_i^s = (I - dt Δ_h)⁻¹ m_i^s` and `Δ_h = -L`, `sgspmBackwardExchange` satisfies
`m_3^{**} - m_3^n = dt (-m_1^* Δ_h g_2^* + m_2^* Δ_h g_1^*)`,
`m_2^{**} - m_2^n = dt (-m_3^{**} Δ_h g_1^* + m_1^* Δ_h g_3^{**})`, and
`m_1^{**} - m_1^n = dt (-m_2^{**} Δ_h g_3^{**} + m_3^{**} Δ_h g_2^{**})`. -/
theorem sgspmBackwardExchange_increment {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {dt : ℝ}
    (hdt : 0 ≤ dt) (m_n m_star : Fin 3 → ι → ℝ) :
    let m_ss := sgspmBackwardExchange L dt m_n m_star
    let g0s := helmholtzSolve L (1 * dt) (m_star 0 + dt • (0 : ι → ℝ))
    let g1s := helmholtzSolve L (1 * dt) (m_star 1 + dt • (0 : ι → ℝ))
    let g2ss := helmholtzSolve L (1 * dt) (m_ss 2 + dt • (0 : ι → ℝ))
    let g1ss := helmholtzSolve L (1 * dt) (m_ss 1 + dt • (0 : ι → ℝ))
    m_ss 2 - m_n 2 = dt • (-m_star 0 * ((-L) *ᵥ g1s) + m_star 1 * ((-L) *ᵥ g0s)) ∧
      m_ss 1 - m_n 1 = dt • (-m_ss 2 * ((-L) *ᵥ g0s) + m_star 0 * ((-L) *ᵥ g2ss)) ∧
      m_ss 0 - m_n 0 = dt • (-m_ss 1 * ((-L) *ᵥ g2ss) + m_ss 2 * ((-L) *ᵥ g1ss)) := by
  intro m_ss g0s g1s g2ss g1ss
  refine ⟨?_, ?_, ?_⟩
  · have h2 : m_ss 2 = m_n 2 + (g0s * m_star 1 - g1s * m_star 0) := by
      rw [show m_ss = sgspmBackwardSweep L 1 dt 0 0 m_n m_star from
        sgspmBackwardExchange_def L dt m_n m_star]
      exact sgspmBackwardSweep_apply_2 L 1 dt 0 0 m_n m_star
    rw [h2, add_sub_cancel_left]
    exact helmholtz_diff_self_pair hL hdt (m_star 0) (m_star 1)
  · have h1 : m_ss 1 = m_n 1 + (g2ss * m_star 0 - g0s * m_ss 2) := by
      rw [show m_ss = sgspmBackwardSweep L 1 dt 0 0 m_n m_star from
        sgspmBackwardExchange_def L dt m_n m_star]
      exact sgspmBackwardSweep_apply_1 L 1 dt 0 0 m_n m_star
    rw [h1, add_sub_cancel_left]
    exact helmholtz_diff_self_pair hL hdt (m_ss 2) (m_star 0)
  · have h0 : m_ss 0 = m_n 0 + (g1ss * m_ss 2 - g2ss * m_ss 1) := by
      rw [show m_ss = sgspmBackwardSweep L 1 dt 0 0 m_n m_star from
        sgspmBackwardExchange_def L dt m_n m_star]
      exact sgspmBackwardSweep_apply_0 L 1 dt 0 0 m_n m_star
    rw [h0, add_sub_cancel_left]
    exact helmholtz_diff_self_pair hL hdt (m_ss 1) (m_ss 2)

/-- Frozen-coefficient `3 × 3` block operator with diagonal `I` and off-diagonal blocks
`± diag (dt • Δ_h g_k)` (`Δ_h = -L`). -/
def llgFrozenMatrix (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  let c0 := diagonal (dt • ((-L) *ᵥ g 0))
  let c1 := diagonal (dt • ((-L) *ᵥ g 1))
  let c2 := diagonal (dt • ((-L) *ᵥ g 2))
  block3x3Matrix ![
    ![1, c2, -c1],
    ![-c2, 1, c0],
    ![c1, -c0, 1]
  ]

theorem llgFrozenMatrix_def (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    llgFrozenMatrix dt L g =
      let c0 := diagonal (dt • ((-L) *ᵥ g 0))
      let c1 := diagonal (dt • ((-L) *ᵥ g 1))
      let c2 := diagonal (dt • ((-L) *ᵥ g 2))
      block3x3Matrix ![
        ![1, c2, -c1],
        ![-c2, 1, c0],
        ![c1, -c0, 1]
      ] := rfl

/-- Forward Gauss–Seidel lower-triangular left-hand-side block matrix `D - L`. -/
def gsBlockLhs (dt : ℝ) (L : Matrix ι ι ℝ) (g2n g0s g1s : ι → ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  let d2n := diagonal (dt • ((-L) *ᵥ g2n))
  let d0s := diagonal (dt • ((-L) *ᵥ g0s))
  let d1s := diagonal (dt • ((-L) *ᵥ g1s))
  block3x3Matrix ![
    ![1, 0, 0],
    ![-d2n, 1, 0],
    ![d1s, -d0s, 1]
  ]

theorem gsBlockLhs_def (dt : ℝ) (L : Matrix ι ι ℝ) (g2n g0s g1s : ι → ℝ) :
    gsBlockLhs dt L g2n g0s g1s =
      let d2n := diagonal (dt • ((-L) *ᵥ g2n))
      let d0s := diagonal (dt • ((-L) *ᵥ g0s))
      let d1s := diagonal (dt • ((-L) *ᵥ g1s))
      block3x3Matrix ![
        ![1, 0, 0],
        ![-d2n, 1, 0],
        ![d1s, -d0s, 1]
      ] := rfl

/-- Forward Gauss–Seidel strictly-upper right-hand-side block matrix `U`. -/
def gsBlockRhs (dt : ℝ) (L : Matrix ι ι ℝ) (g1n g2n g0s : ι → ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  let d1n := diagonal (dt • ((-L) *ᵥ g1n))
  let d2n := diagonal (dt • ((-L) *ᵥ g2n))
  let d0s := diagonal (dt • ((-L) *ᵥ g0s))
  block3x3Matrix ![
    ![0, -d2n, d1n],
    ![0, 0, -d0s],
    ![0, 0, 0]
  ]

theorem gsBlockRhs_def (dt : ℝ) (L : Matrix ι ι ℝ) (g1n g2n g0s : ι → ℝ) :
    gsBlockRhs dt L g1n g2n g0s =
      let d1n := diagonal (dt • ((-L) *ᵥ g1n))
      let d2n := diagonal (dt • ((-L) *ᵥ g2n))
      let d0s := diagonal (dt • ((-L) *ᵥ g0s))
      block3x3Matrix ![
        ![0, -d2n, d1n],
        ![0, 0, -d0s],
        ![0, 0, 0]
      ] := rfl

/-- Invertibility of the lower-triangular matrix `gsBlockLhs` (its inverse is given explicitly
via forward substitution, so `det = 1`). -/
theorem isUnit_gsBlockLhs (dt : ℝ) (L : Matrix ι ι ℝ) (g2n g0s g1s : ι → ℝ) :
    IsUnit (gsBlockLhs dt L g2n g0s g1s) := by
  let d2n := diagonal (dt • ((-L) *ᵥ g2n))
  let d0s := diagonal (dt • ((-L) *ᵥ g0s))
  let d1s := diagonal (dt • ((-L) *ᵥ g1s))
  let invM := block3x3Matrix ![
    ![1, 0, 0],
    ![d2n, 1, 0],
    ![d0s * d2n - d1s, d0s, 1]
  ]
  refine isUnit_iff_exists_inv.mpr ⟨invM, ?_⟩
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, gsBlockLhs, invM,
    block3x3Matrix_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;>
    simp [d2n, d0s, d1s, Matrix.diagonal_apply, Matrix.one_apply]
  all_goals by_cases hpq : p = q <;> simp [hpq]
  ring

/-- **Matrix equivalence for the forward Gauss–Seidel sweep**:
for `m_star = gspmStep1Exchange L dt m_n` with `L.PosSemidef` and `0 ≤ dt`,
`(D - L) m^* = U m^n + m^n` and `m^* = (D - L)⁻¹ U m^n + (D - L)⁻¹ m^n`. -/
theorem gspm_eq_GS_matrix {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {dt : ℝ}
    (hdt : 0 ≤ dt) (m_n : Fin 3 → ι → ℝ) :
    let m_star := gspmStep1Exchange L dt m_n
    let g1n := helmholtzSolve L (1 * dt) (m_n 1 + dt • (0 : ι → ℝ))
    let g2n := helmholtzSolve L (1 * dt) (m_n 2 + dt • (0 : ι → ℝ))
    let g0s := helmholtzSolve L (1 * dt) (m_star 0 + dt • (0 : ι → ℝ))
    let g1s := helmholtzSolve L (1 * dt) (m_star 1 + dt • (0 : ι → ℝ))
    let lhs := gsBlockLhs dt L g2n g0s g1s
    let rhs := gsBlockRhs dt L g1n g2n g0s
    lhs *ᵥ packVec3 m_star = rhs *ᵥ packVec3 m_n + packVec3 m_n ∧
      packVec3 m_star = (lhs⁻¹ * rhs) *ᵥ packVec3 m_n + lhs⁻¹ *ᵥ packVec3 m_n := by
  intro m_star g1n g2n g0s g1s lhs rhs
  obtain ⟨h0, h1, h2⟩ := gspmStep1Exchange_increment hL hdt m_n
  have heq1 : lhs *ᵥ packVec3 m_star = rhs *ᵥ packVec3 m_n + packVec3 m_n := by
    suffices h : ∀ i : Fin 3, ∀ p : ι,
        (lhs *ᵥ packVec3 m_star) (i, p) = (rhs *ᵥ packVec3 m_n + packVec3 m_n) (i, p) by
      ext ⟨i, p⟩; exact h i p
    intro i p
    fin_cases i
    · change (lhs *ᵥ packVec3 m_star) (0, p) = (rhs *ᵥ packVec3 m_n + packVec3 m_n) (0, p)
      have hp := congrFun h0 p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Matrix.neg_mulVec, Pi.neg_apply] at hp
      simp only [Pi.add_apply, lhs, rhs, gsBlockLhs, gsBlockRhs, block3x3Matrix_mulVec,
        Fin.sum_univ_three, packVec3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, Pi.zero_apply,
        Pi.neg_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      linarith
    · change (lhs *ᵥ packVec3 m_star) (1, p) = (rhs *ᵥ packVec3 m_n + packVec3 m_n) (1, p)
      have hp := congrFun h1 p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Matrix.neg_mulVec, Pi.neg_apply] at hp
      simp only [Pi.add_apply, lhs, rhs, gsBlockLhs, gsBlockRhs, block3x3Matrix_mulVec,
        Fin.sum_univ_three, packVec3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, Pi.zero_apply,
        Pi.neg_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      linarith
    · change (lhs *ᵥ packVec3 m_star) (2, p) = (rhs *ᵥ packVec3 m_n + packVec3 m_n) (2, p)
      have hp := congrFun h2 p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Matrix.neg_mulVec, Pi.neg_apply] at hp
      simp only [Pi.add_apply, lhs, rhs, gsBlockLhs, gsBlockRhs, block3x3Matrix_mulVec,
        Fin.sum_univ_three, packVec3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, Pi.zero_apply,
        Pi.neg_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      linarith
  refine ⟨heq1, ?_⟩
  have hdet : IsUnit lhs.det := lhs.isUnit_iff_isUnit_det.mp (isUnit_gsBlockLhs dt L g2n g0s g1s)
  have hinv := congrArg (lhs⁻¹ *ᵥ ·) heq1
  rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_add, mulVec_mulVec] at hinv
  exact hinv

/-- **Repaired** backward symmetric Gauss–Seidel upper-triangular LHS matrix `D - U`, with
entries `(0, 1) = +diag(dt • Δ_h g_3^{**})`, `(0, 2) = -diag(dt • Δ_h g_2^{**})`, and
`(1, 2) = +diag(dt • Δ_h g_1^*)`. -/
def sgsBlockLhsRepaired (dt : ℝ) (L : Matrix ι ι ℝ) (g0s g1ss g2ss : ι → ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  let d0s := diagonal (dt • ((-L) *ᵥ g0s))
  let d1ss := diagonal (dt • ((-L) *ᵥ g1ss))
  let d2ss := diagonal (dt • ((-L) *ᵥ g2ss))
  block3x3Matrix ![
    ![1, d2ss, -d1ss],
    ![0, 1, d0s],
    ![0, 0, 1]
  ]

theorem sgsBlockLhsRepaired_def (dt : ℝ) (L : Matrix ι ι ℝ) (g0s g1ss g2ss : ι → ℝ) :
    sgsBlockLhsRepaired dt L g0s g1ss g2ss =
      let d0s := diagonal (dt • ((-L) *ᵥ g0s))
      let d1ss := diagonal (dt • ((-L) *ᵥ g1ss))
      let d2ss := diagonal (dt • ((-L) *ᵥ g2ss))
      block3x3Matrix ![
        ![1, d2ss, -d1ss],
        ![0, 1, d0s],
        ![0, 0, 1]
      ] := rfl

/-- **Negated-sign** (`D + U`) backward symmetric Gauss–Seidel upper-triangular matrix with
entries `-d2ss`, `+d1ss`, and `-d0s` in the strictly upper blocks. -/
def sgsBlockLhsPrinted (dt : ℝ) (L : Matrix ι ι ℝ) (g0s g1ss g2ss : ι → ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  let d0s := diagonal (dt • ((-L) *ᵥ g0s))
  let d1ss := diagonal (dt • ((-L) *ᵥ g1ss))
  let d2ss := diagonal (dt • ((-L) *ᵥ g2ss))
  block3x3Matrix ![
    ![1, -d2ss, d1ss],
    ![0, 1, -d0s],
    ![0, 0, 1]
  ]

theorem sgsBlockLhsPrinted_def (dt : ℝ) (L : Matrix ι ι ℝ) (g0s g1ss g2ss : ι → ℝ) :
    sgsBlockLhsPrinted dt L g0s g1ss g2ss =
      let d0s := diagonal (dt • ((-L) *ᵥ g0s))
      let d1ss := diagonal (dt • ((-L) *ᵥ g1ss))
      let d2ss := diagonal (dt • ((-L) *ᵥ g2ss))
      block3x3Matrix ![
        ![1, -d2ss, d1ss],
        ![0, 1, -d0s],
        ![0, 0, 1]
      ] := rfl

/-- Backward symmetric Gauss–Seidel strictly-lower right-hand-side block matrix `L`. -/
def sgsBlockRhs (dt : ℝ) (L : Matrix ι ι ℝ) (g0s g1s g2ss : ι → ℝ) :
    Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ :=
  let d0s := diagonal (dt • ((-L) *ᵥ g0s))
  let d1s := diagonal (dt • ((-L) *ᵥ g1s))
  let d2ss := diagonal (dt • ((-L) *ᵥ g2ss))
  block3x3Matrix ![
    ![0, 0, 0],
    ![d2ss, 0, 0],
    ![-d1s, d0s, 0]
  ]

theorem sgsBlockRhs_def (dt : ℝ) (L : Matrix ι ι ℝ) (g0s g1s g2ss : ι → ℝ) :
    sgsBlockRhs dt L g0s g1s g2ss =
      let d0s := diagonal (dt • ((-L) *ᵥ g0s))
      let d1s := diagonal (dt • ((-L) *ᵥ g1s))
      let d2ss := diagonal (dt • ((-L) *ᵥ g2ss))
      block3x3Matrix ![
        ![0, 0, 0],
        ![d2ss, 0, 0],
        ![-d1s, d0s, 0]
      ] := rfl

/-- Invertibility of `sgsBlockLhsRepaired` (upper triangular with `1` on the diagonal). -/
theorem isUnit_sgsBlockLhsRepaired (dt : ℝ) (L : Matrix ι ι ℝ) (g0s g1ss g2ss : ι → ℝ) :
    IsUnit (sgsBlockLhsRepaired dt L g0s g1ss g2ss) := by
  let d0s := diagonal (dt • ((-L) *ᵥ g0s))
  let d1ss := diagonal (dt • ((-L) *ᵥ g1ss))
  let d2ss := diagonal (dt • ((-L) *ᵥ g2ss))
  let invM := block3x3Matrix ![
    ![1, -d2ss, d2ss * d0s + d1ss],
    ![0, 1, -d0s],
    ![0, 0, 1]
  ]
  refine isUnit_iff_exists_inv.mpr ⟨invM, ?_⟩
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, sgsBlockLhsRepaired,
    invM, block3x3Matrix_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;>
    simp [d0s, d1ss, d2ss, Matrix.diagonal_apply, Matrix.one_apply]
  all_goals by_cases hpq : p = q <;> simp [hpq]
  ring

/-- **Repaired matrix equivalence for the backward and composite SGS sweeps**:
`(D - U) m^{**} = L m^* + m^n` and the eliminated two-sweep affine update
`m^{**} = (D - U)⁻¹ L (D - L)⁻¹ U m^n + (D - U)⁻¹ (L (D - L)⁻¹ + I) m^n` hold with
`sgsBlockLhsRepaired = D - U`. -/
theorem sgspm_eq_SGS_matrix_repaired {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {dt : ℝ}
    (hdt : 0 ≤ dt) (m_n : Fin 3 → ι → ℝ) :
    let m_star := gspmStep1Exchange L dt m_n
    let m_ss := sgspmBackwardExchange L dt m_n m_star
    let g1n := helmholtzSolve L (1 * dt) (m_n 1 + dt • (0 : ι → ℝ))
    let g2n := helmholtzSolve L (1 * dt) (m_n 2 + dt • (0 : ι → ℝ))
    let g0s := helmholtzSolve L (1 * dt) (m_star 0 + dt • (0 : ι → ℝ))
    let g1s := helmholtzSolve L (1 * dt) (m_star 1 + dt • (0 : ι → ℝ))
    let g2ss := helmholtzSolve L (1 * dt) (m_ss 2 + dt • (0 : ι → ℝ))
    let g1ss := helmholtzSolve L (1 * dt) (m_ss 1 + dt • (0 : ι → ℝ))
    let lhsGS := gsBlockLhs dt L g2n g0s g1s
    let rhsGS := gsBlockRhs dt L g1n g2n g0s
    let lhsSGS := sgsBlockLhsRepaired dt L g0s g1ss g2ss
    let rhsSGS := sgsBlockRhs dt L g0s g1s g2ss
    lhsSGS *ᵥ packVec3 m_ss = rhsSGS *ᵥ packVec3 m_star + packVec3 m_n ∧
      packVec3 m_ss =
        (lhsSGS⁻¹ * rhsSGS * lhsGS⁻¹ * rhsGS) *ᵥ packVec3 m_n +
          (lhsSGS⁻¹ * (rhsSGS * lhsGS⁻¹ + 1)) *ᵥ packVec3 m_n := by
  intro m_star m_ss g1n g2n g0s g1s g2ss g1ss lhsGS rhsGS lhsSGS rhsSGS
  obtain ⟨_, hGS_aff⟩ := gspm_eq_GS_matrix hL hdt m_n
  obtain ⟨hb2, hb1, hb0⟩ := sgspmBackwardExchange_increment hL hdt m_n m_star
  have heq_b : lhsSGS *ᵥ packVec3 m_ss = rhsSGS *ᵥ packVec3 m_star + packVec3 m_n := by
    suffices h : ∀ i : Fin 3, ∀ p : ι,
        (lhsSGS *ᵥ packVec3 m_ss) (i, p) =
          (rhsSGS *ᵥ packVec3 m_star + packVec3 m_n) (i, p) by
      ext ⟨i, p⟩; exact h i p
    intro i p
    fin_cases i
    · change (lhsSGS *ᵥ packVec3 m_ss) (0, p) =
        (rhsSGS *ᵥ packVec3 m_star + packVec3 m_n) (0, p)
      have hp := congrFun hb0 p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Matrix.neg_mulVec, Pi.neg_apply] at hp
      simp only [Pi.add_apply, lhsSGS, rhsSGS, sgsBlockLhsRepaired, sgsBlockRhs,
        block3x3Matrix_mulVec, Fin.sum_univ_three, packVec3_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.one_mulVec, Matrix.zero_mulVec,
        Matrix.neg_mulVec, Pi.zero_apply, Pi.neg_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul]
      linarith
    · change (lhsSGS *ᵥ packVec3 m_ss) (1, p) =
        (rhsSGS *ᵥ packVec3 m_star + packVec3 m_n) (1, p)
      have hp := congrFun hb1 p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Matrix.neg_mulVec, Pi.neg_apply] at hp
      simp only [Pi.add_apply, lhsSGS, rhsSGS, sgsBlockLhsRepaired, sgsBlockRhs,
        block3x3Matrix_mulVec, Fin.sum_univ_three, packVec3_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.one_mulVec, Matrix.zero_mulVec,
        Matrix.neg_mulVec, Pi.zero_apply, Pi.neg_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul]
      linarith
    · change (lhsSGS *ᵥ packVec3 m_ss) (2, p) =
        (rhsSGS *ᵥ packVec3 m_star + packVec3 m_n) (2, p)
      have hp := congrFun hb2 p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
        Matrix.neg_mulVec, Pi.neg_apply] at hp
      simp only [Pi.add_apply, lhsSGS, rhsSGS, sgsBlockLhsRepaired, sgsBlockRhs,
        block3x3Matrix_mulVec, Fin.sum_univ_three, packVec3_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.one_mulVec, Matrix.zero_mulVec,
        Matrix.neg_mulVec, Pi.zero_apply, Pi.neg_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul]
      linarith
  refine ⟨heq_b, ?_⟩
  have hdet : IsUnit lhsSGS.det :=
    lhsSGS.isUnit_iff_isUnit_det.mp (isUnit_sgsBlockLhsRepaired dt L g0s g1ss g2ss)
  have hinv := congrArg (lhsSGS⁻¹ *ᵥ ·) heq_b
  rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_add] at hinv
  change packVec3 m_ss =
    lhsSGS⁻¹ *ᵥ (rhsSGS *ᵥ packVec3 m_star) + lhsSGS⁻¹ *ᵥ packVec3 m_n at hinv
  have hm_star : packVec3 m_star = (lhsGS⁻¹ * rhsGS) *ᵥ packVec3 m_n + lhsGS⁻¹ *ᵥ packVec3 m_n :=
    hGS_aff
  rw [hm_star, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec, ← Matrix.mul_assoc (lhsSGS⁻¹ * rhsSGS) lhsGS⁻¹ rhsGS, add_assoc] at hinv
  rw [Matrix.mul_add, Matrix.mul_one, add_mulVec, ← Matrix.mul_assoc lhsSGS⁻¹ rhsSGS lhsGS⁻¹]
  exact hinv

end TheorySection4

/-! ### 3. Lexicographic `Lex (Fin 3 × ι)` splitting alignment -/

section LexSplittingBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lexicographic reindexing of `llgFrozenMatrix` onto `Lex (Fin 3 × ι)`, ordering blocks
`(0, ·) < (1, ·) < (2, ·)` so that `D - L - U` aligns block-for-block with `gsBlockLhs`,
`gsBlockRhs`, `sgsBlockLhsRepaired`, and `sgsBlockRhs`. -/
def llgFrozenMatrixLex (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    Matrix (Lex (Fin 3 × ι)) (Lex (Fin 3 × ι)) ℝ :=
  (llgFrozenMatrix dt L g).reindex toLex toLex

theorem llgFrozenMatrixLex_def (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    llgFrozenMatrixLex dt L g =
      (llgFrozenMatrix dt L g).reindex toLex toLex := rfl

@[simp]
theorem llgFrozenMatrixLex_apply (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ)
    (a b : Lex (Fin 3 × ι)) :
    llgFrozenMatrixLex dt L g a b = llgFrozenMatrix dt L g (ofLex a) (ofLex b) := by
  simp [llgFrozenMatrixLex_def, Matrix.reindex_apply, toLex_symm_eq]

end LexSplittingBridge

section LexSplittingAlignment

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Diagonal-block alignment: the forward Gauss–Seidel lower factor `D - L` of
`llgFrozenMatrixLex` equals the reindexing of `gsBlockLhs` evaluated at frozen `g`. -/
theorem llgFrozenMatrixLex_sub_strictLowerNegPart_eq_gsBlockLhs
    (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    (llgFrozenMatrixLex dt L g).diagPart - (llgFrozenMatrixLex dt L g).strictLowerNegPart =
      (gsBlockLhs dt L (g 2) (g 0) (g 1)).reindex toLex toLex := by
  ext a b
  obtain ⟨⟨i, p⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨j, q⟩, rfl⟩ := toLex.surjective b
  simp only [Matrix.sub_apply, Matrix.diagPart_def, Matrix.diagonal_apply,
    Matrix.strictLowerNegPart_apply, llgFrozenMatrixLex_apply, Matrix.reindex_apply,
    toLex_symm_eq, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
  fin_cases i <;> fin_cases j <;>
    simp only [llgFrozenMatrix, gsBlockLhs, block3x3Matrix_apply]
  all_goals by_cases hpq : p = q <;> simp [hpq, llgFrozenMatrix]

/-- Upper-block alignment: `U` of `llgFrozenMatrixLex` equals the reindexing of `gsBlockRhs`
evaluated at frozen `g`. -/
theorem llgFrozenMatrixLex_strictUpperNegPart_eq_gsBlockRhs
    (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    (llgFrozenMatrixLex dt L g).strictUpperNegPart =
      (gsBlockRhs dt L (g 1) (g 2) (g 0)).reindex toLex toLex := by
  ext a b
  obtain ⟨⟨i, p⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨j, q⟩, rfl⟩ := toLex.surjective b
  simp only [Matrix.strictUpperNegPart_apply, llgFrozenMatrixLex_apply, Matrix.reindex_apply,
    toLex_symm_eq, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
  fin_cases i <;> fin_cases j <;>
    simp only [llgFrozenMatrix, gsBlockRhs, block3x3Matrix_apply]
  all_goals by_cases hpq : p = q <;> simp [hpq]

/-- Backward-sweep LHS alignment: `D - U` of `llgFrozenMatrixLex` equals the reindexing of
`sgsBlockLhsRepaired` evaluated at frozen `g`. -/
theorem llgFrozenMatrixLex_sub_strictUpperNegPart_eq_sgsBlockLhsRepaired
    (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    (llgFrozenMatrixLex dt L g).diagPart - (llgFrozenMatrixLex dt L g).strictUpperNegPart =
      (sgsBlockLhsRepaired dt L (g 0) (g 1) (g 2)).reindex toLex toLex := by
  ext a b
  obtain ⟨⟨i, p⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨j, q⟩, rfl⟩ := toLex.surjective b
  simp only [Matrix.sub_apply, Matrix.diagPart_def, Matrix.diagonal_apply,
    Matrix.strictUpperNegPart_apply, llgFrozenMatrixLex_apply, Matrix.reindex_apply,
    toLex_symm_eq, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
  fin_cases i <;> fin_cases j <;>
    simp only [llgFrozenMatrix, sgsBlockLhsRepaired, block3x3Matrix_apply]
  all_goals by_cases hpq : p = q <;> simp [hpq, llgFrozenMatrix]

/-- Backward-sweep RHS alignment: `L` of `llgFrozenMatrixLex` equals the reindexing of
`sgsBlockRhs` evaluated at frozen `g`. -/
theorem llgFrozenMatrixLex_strictLowerNegPart_eq_sgsBlockRhs
    (dt : ℝ) (L : Matrix ι ι ℝ) (g : Fin 3 → ι → ℝ) :
    (llgFrozenMatrixLex dt L g).strictLowerNegPart =
      (sgsBlockRhs dt L (g 0) (g 1) (g 2)).reindex toLex toLex := by
  ext a b
  obtain ⟨⟨i, p⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨j, q⟩, rfl⟩ := toLex.surjective b
  simp only [Matrix.strictLowerNegPart_apply, llgFrozenMatrixLex_apply, Matrix.reindex_apply,
    toLex_symm_eq, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
  fin_cases i <;> fin_cases j <;>
    simp only [llgFrozenMatrix, sgsBlockRhs, block3x3Matrix_apply]
  all_goals by_cases hpq : p = q <;> simp [hpq]

end LexSplittingAlignment

end Papers.arxiv_2606_28113
