module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2608_12135.RangeWitness

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Explicit Qutrit–Qutrit Counterexample (Sections 3 and 4)

This module formalizes Section 3 (`thm:qutrit-counterexample`, `main.tex` lines 590–980) and the
weighted triangle-cycle family of Section 4 (`eq:weighted-cycle-family` and
`eq:exact-cycle-parameters`, `main.tex` lines 994–1063), proving unconditionally under standard
Lean axioms that the min-Rains relative entropy is strictly larger than the regularized exact
PPT distillable entanglement for every bipartite qutrit–qutrit state supported on the rank-three
projection `P = ∑_{j=0}^2 |u_j⟩⟨u_j|`.

## Main definitions

* `Papers.arxiv_2608_12135.counterexampleU`, `counterexampleProj`, `counterexampleState`:
  the three orthonormal qutrit–qutrit vectors `u₀, u₁, u₂`, rank-three projection `P`, and
  canonical state `ρ_⋆ = P / 3` (`main.tex` Eqs. (3.1)–(3.2)).
* `Papers.arxiv_2608_12135.counterexampleT`: exact one-sided range witness `T`
  (`main.tex` Eqs. (3.10)–(3.13)).
* `Papers.arxiv_2608_12135.counterexampleR`: exact min-Rains dual certificate `R`
  (`main.tex` Eqs. (3.28)–(3.30)).
* `Papers.arxiv_2608_12135.cycleVec` and `cycleProj`: the six-parameter weighted triangle-cycle
  family (`main.tex` Eq. (4.1)).

## Main results

* `Papers.arxiv_2608_12135.qutrit_counterexample` (**Theorem 3.1**, Eq. (3.9)): for every
  bipartite state `ρ` on `ℂ^3 ⊗ ℂ^3` with support projection `counterexampleProj`,
  `E_{0,PPT}^∞(ρ) ≤ log₂ ‖T^Γ‖₁ < log₂ (391 / 250) < -log₂ (6393 / 10000) ≤ R_min(ρ)`.
* `Papers.arxiv_2608_12135.qutrit_counterexample_strict`: `E_{0,PPT}^∞(ρ) < R_min(ρ)`.
* `Papers.arxiv_2608_12135.qutrit_counterexample_witness`: unconditional non-degenerate
  instantiation on `counterexampleState`.
* `Papers.arxiv_2608_12135.cycleVec_counterexample_params`: exact recovery of `u₀, u₁, u₂` from
  the weighted cycle parameters `(arctan(7/8), arctan(8/7), π/4)` and `(0, 0, π/2)`.
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Finset Polynomial
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### Block decompositions of `ℂ^3 ⊗ ℂ^3` -/

section BlockDecompositions

/-- Coordinate equivalence implementing `ℂ^3 ⊗ ℂ^3 = ℋ_diag ⊕ ((ℋ_01 ⊕ ℋ_12) ⊕ ℋ_02)`
(`main.tex` Eqs. (3.3)–(3.4)). -/
@[expose] def qutritEdgeEquiv :
    Fin 3 × Fin 3 ≃ Fin 3 ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) where
  toFun
    | (0, 0) => Sum.inl 0
    | (1, 1) => Sum.inl 1
    | (2, 2) => Sum.inl 2
    | (0, 1) => Sum.inr (Sum.inl (Sum.inl 0))
    | (1, 0) => Sum.inr (Sum.inl (Sum.inl 1))
    | (1, 2) => Sum.inr (Sum.inl (Sum.inr 0))
    | (2, 1) => Sum.inr (Sum.inl (Sum.inr 1))
    | (0, 2) => Sum.inr (Sum.inr 0)
    | (2, 0) => Sum.inr (Sum.inr 1)
  invFun
    | Sum.inl 0 => (0, 0)
    | Sum.inl 1 => (1, 1)
    | Sum.inl 2 => (2, 2)
    | Sum.inr (Sum.inl (Sum.inl 0)) => (0, 1)
    | Sum.inr (Sum.inl (Sum.inl 1)) => (1, 0)
    | Sum.inr (Sum.inl (Sum.inr 0)) => (1, 2)
    | Sum.inr (Sum.inl (Sum.inr 1)) => (2, 1)
    | Sum.inr (Sum.inr 0) => (0, 2)
    | Sum.inr (Sum.inr 1) => (2, 0)
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by
    rintro (i | ((j | j) | j))
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl

/-- Coordinate equivalence separating the six edge basis vectors from `ℋ_diag` for partial
transposes (`main.tex` lines 742–758 and 905–917). -/
@[expose] def qutritPTEquiv : Fin 3 × Fin 3 ≃ Fin 6 ⊕ Fin 3 where
  toFun
    | (0, 1) => Sum.inl 0
    | (1, 0) => Sum.inl 1
    | (1, 2) => Sum.inl 2
    | (2, 1) => Sum.inl 3
    | (0, 2) => Sum.inl 4
    | (2, 0) => Sum.inl 5
    | (0, 0) => Sum.inr 0
    | (1, 1) => Sum.inr 1
    | (2, 2) => Sum.inr 2
  invFun
    | Sum.inl 0 => (0, 1)
    | Sum.inl 1 => (1, 0)
    | Sum.inl 2 => (1, 2)
    | Sum.inl 3 => (2, 1)
    | Sum.inl 4 => (0, 2)
    | Sum.inl 5 => (2, 0)
    | Sum.inr 0 => (0, 0)
    | Sum.inr 1 => (1, 1)
    | Sum.inr 2 => (2, 2)
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by rintro (i | j) <;> [fin_cases i; fin_cases j] <;> rfl

/-- Helper assembling a block-diagonal operator on `ℂ^3 ⊗ ℂ^3` that vanishes on `ℋ_diag` and acts
by `B01`, `B12`, `B02` on `ℋ_01`, `ℋ_12`, `ℋ_02`. -/
@[expose] def mkEdgeBlockOp (B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  reindex qutritEdgeEquiv.symm qutritEdgeEquiv.symm
    (fromBlocks 0 0 0 (fromBlocks (fromBlocks B01 0 0 B12) 0 0 B02))

theorem mkEdgeBlockOp_mul (A01 A12 A02 B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    mkEdgeBlockOp A01 A12 A02 * mkEdgeBlockOp B01 B12 B02 =
      mkEdgeBlockOp (A01 * B01) (A12 * B12) (A02 * B02) := by
  unfold mkEdgeBlockOp
  change reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _ *
      reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _ =
    reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _
  rw [← map_mul]
  congr 1
  simp [fromBlocks_multiply]

theorem mkEdgeBlockOp_add (A01 A12 A02 B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    mkEdgeBlockOp A01 A12 A02 + mkEdgeBlockOp B01 B12 B02 =
      mkEdgeBlockOp (A01 + B01) (A12 + B12) (A02 + B02) := by
  unfold mkEdgeBlockOp
  change reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _ +
      reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _ =
    reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _
  rw [← map_add]
  congr 1
  ext (i | ((j | j) | j)) (k | ((l | l) | l)) <;> simp

theorem mkEdgeBlockOp_sub (A01 A12 A02 B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    mkEdgeBlockOp A01 A12 A02 - mkEdgeBlockOp B01 B12 B02 =
      mkEdgeBlockOp (A01 - B01) (A12 - B12) (A02 - B02) := by
  unfold mkEdgeBlockOp
  change reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _ -
      reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _ =
    reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _
  rw [← map_sub]
  congr 1
  ext (i | ((j | j) | j)) (k | ((l | l) | l)) <;> simp

theorem mkEdgeBlockOp_conjTranspose (B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    (mkEdgeBlockOp B01 B12 B02)ᴴ = mkEdgeBlockOp B01ᴴ B12ᴴ B02ᴴ := by
  unfold mkEdgeBlockOp
  change star (reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _) =
    reindexStarAlgEquiv ℂ ℂ qutritEdgeEquiv.symm _
  rw [← map_star]
  congr 1
  ext (i | ((j | j) | j)) (k | ((l | l) | l)) <;> simp

theorem mkEdgeBlockOp_trace (B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    (mkEdgeBlockOp B01 B12 B02).trace = B01.trace + B12.trace + B02.trace := by
  unfold mkEdgeBlockOp
  rw [trace_reindex]
  simp [Matrix.trace, diag_apply, Fintype.sum_sum_type]

theorem mkEdgeBlockOp_posSemidef_iff (B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    (mkEdgeBlockOp B01 B12 B02).PosSemidef ↔
      B01.PosSemidef ∧ B12.PosSemidef ∧ B02.PosSemidef := by
  unfold mkEdgeBlockOp
  rw [posSemidef_reindex_iff]
  constructor
  · intro h
    have h1 : (fromBlocks (fromBlocks B01 0 0 B12) 0 0 B02).PosSemidef := by
      have hsub := h.submatrix (fun i => Sum.inr i)
      convert hsub using 1
      ext i j; rfl
    have h12 : (fromBlocks B01 0 0 B12).PosSemidef := by
      have hsub := h1.submatrix (fun i => Sum.inl i)
      convert hsub using 1
      ext i j; rfl
    refine ⟨?_, ?_, ?_⟩
    · convert h12.submatrix (fun i => Sum.inl i) using 1; ext i j; rfl
    · convert h12.submatrix (fun i => Sum.inr i) using 1; ext i j; rfl
    · convert h1.submatrix (fun i => Sum.inr i) using 1; ext i j; rfl
  · rintro ⟨h01, h12, h02⟩
    exact fromBlocks_posSemidef_diagonal _ _ PosSemidef.zero
      (fromBlocks_posSemidef_diagonal _ _
        (fromBlocks_posSemidef_diagonal _ _ h01 h12) h02)

/-- Every edge-respecting operator on `ℂ^3 ⊗ ℂ^3` becomes six scalar blocks plus one `3 × 3`
coherence block on `ℋ_diag` after partial transpose (`main.tex` lines 742–758, 905–917,
1010–1012). -/
theorem partialTranspose_mkEdgeBlockOp (B01 B12 B02 : Matrix (Fin 2) (Fin 2) ℂ) :
    reindex qutritPTEquiv qutritPTEquiv (partialTranspose (mkEdgeBlockOp B01 B12 B02)) =
      fromBlocks
        (diagonal ![B01 0 0, B01 1 1, B12 0 0, B12 1 1, B02 0 0, B02 1 1])
        0 0
        !![0, B01 0 1, B02 0 1;
           B01 1 0, 0, B12 0 1;
           B02 1 0, B12 1 0, 0] := by
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

end BlockDecompositions

/-! ### Support projection `P` and canonical state `ρ_⋆ = P / 3` -/

section CounterexampleSupport

/-- The three orthonormal vectors `u₀, u₁, u₂ ∈ ℂ^3 ⊗ ℂ^3` (`main.tex` Eqs. (3.1)–(3.2)). -/
@[expose] noncomputable def counterexampleU : Fin 3 → Fin 3 × Fin 3 → ℂ
  | 0 => fun p =>
      if p = (0, 1) then ((8 / Real.sqrt 113 : ℝ) : ℂ)
      else if p = (1, 0) then ((7 / Real.sqrt 113 : ℝ) : ℂ)
      else 0
  | 1 => fun p =>
      if p = (1, 2) then ((7 / Real.sqrt 113 : ℝ) : ℂ)
      else if p = (2, 1) then ((8 / Real.sqrt 113 : ℝ) : ℂ)
      else 0
  | 2 => fun p =>
      if p = (2, 0) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else if p = (0, 2) then Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0

/-- The three vectors `u₀, u₁, u₂` are orthonormal (`main.tex` line 610). -/
theorem counterexampleU_orthonormal (j k : Fin 3) :
    star (counterexampleU j) ⬝ᵥ counterexampleU k = if j = k then 1 else 0 := by
  have h113 : (Real.sqrt 113 : ℂ) ^ 2 = 113 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases j <;> fin_cases k <;>
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, counterexampleU, map_ofNat]
  · ring_nf; rw [inv_pow, h113]; norm_num
  · ring_nf; rw [inv_pow, h113]; norm_num
  · ring_nf; rw [inv_pow, h2, Complex.I_sq]; norm_num

/-- The rank-three support projection `P = ∑_{j=0}^2 |u_j⟩⟨u_j|` (`main.tex` Eq. (3.2)). -/
@[expose] noncomputable def counterexampleProj :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ j : Fin 3, vecMulVec (counterexampleU j) (star (counterexampleU j))

/-- The canonical rank-three state `ρ_⋆ = P / 3` (`main.tex` Eq. (3.2)). -/
@[expose] noncomputable def counterexampleState :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((3⁻¹ : ℝ) : ℂ) • counterexampleProj

/-- The `2 × 2` block of `P` on `ℋ_01` (`main.tex` Eq. (3.5)). -/
@[expose] noncomputable def counterexampleP01 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(64 / 113 : ℂ), (56 / 113 : ℂ); (56 / 113 : ℂ), (49 / 113 : ℂ)]

/-- The `2 × 2` block of `P` on `ℋ_12` (`main.tex` Eq. (3.6)). -/
@[expose] noncomputable def counterexampleP12 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(49 / 113 : ℂ), (56 / 113 : ℂ); (56 / 113 : ℂ), (64 / 113 : ℂ)]

/-- The `2 × 2` block of `P` on `ℋ_02` (`main.tex` Eq. (3.7)). -/
@[expose] noncomputable def counterexampleP02 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 / 2 : ℂ), Complex.I / 2; -Complex.I / 2, (1 / 2 : ℂ)]

/-- Explicit block decomposition of `counterexampleProj` (`main.tex` Eqs. (3.5)–(3.7)). -/
theorem counterexampleProj_eq_mkEdgeBlockOp :
    counterexampleProj =
      mkEdgeBlockOp counterexampleP01 counterexampleP12 counterexampleP02 := by
  have h113 : (Real.sqrt 113 : ℂ) * (Real.sqrt 113 : ℂ) = 113 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2R : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : vecMulVec (counterexampleU 0) (star (counterexampleU 0)) =
      mkEdgeBlockOp counterexampleP01 0 0 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [mkEdgeBlockOp, qutritEdgeEquiv, counterexampleU, counterexampleP01, vecMulVec_apply,
        div_mul_div_comm, h113]
    all_goals norm_num
  have h1 : vecMulVec (counterexampleU 1) (star (counterexampleU 1)) =
      mkEdgeBlockOp 0 counterexampleP12 0 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [mkEdgeBlockOp, qutritEdgeEquiv, counterexampleU, counterexampleP12, vecMulVec_apply,
        div_mul_div_comm, h113]
    all_goals norm_num
  have h2op : vecMulVec (counterexampleU 2) (star (counterexampleU 2)) =
      mkEdgeBlockOp 0 0 counterexampleP02 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      apply Complex.ext <;>
        simp [mkEdgeBlockOp, qutritEdgeEquiv, counterexampleU, counterexampleP02, vecMulVec_apply,
          mul_assoc, div_mul_div_comm, h2R]
    norm_num
  unfold counterexampleProj
  rw [Fin.sum_univ_three, h0, h1, h2op, mkEdgeBlockOp_add, mkEdgeBlockOp_add]
  simp only [add_zero, zero_add]

/-- `counterexampleProj` is an orthogonal projection of trace `3`. -/
theorem isOrthProj_counterexampleProj : IsOrthProj counterexampleProj := by
  rw [counterexampleProj_eq_mkEdgeBlockOp]
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, mkEdgeBlockOp_conjTranspose]
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleP01]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleP12]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleP02]
  · rw [mkEdgeBlockOp_mul]
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [counterexampleP01, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [counterexampleP12, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [counterexampleP02, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num

theorem counterexampleProj_trace : counterexampleProj.trace = 3 := by
  rw [counterexampleProj_eq_mkEdgeBlockOp, mkEdgeBlockOp_trace]
  simp [Matrix.trace, Fin.sum_univ_two, counterexampleP01, counterexampleP12, counterexampleP02]
  norm_num

theorem counterexampleProj_ne_zero : counterexampleProj ≠ 0 := by
  intro h0
  have htr := congrArg Matrix.trace h0
  rw [counterexampleProj_trace, trace_zero] at htr
  norm_num at htr

/-- `counterexampleState = P / 3` is a density matrix with support projection `P`. -/
theorem isDensityMatrix_counterexampleState :
    Cslib.Quantum.IsDensityMatrix counterexampleState := by
  refine ⟨isOrthProj_counterexampleProj.posSemidef.smul
    (Complex.zero_le_real.mpr (by norm_num)), ?_⟩
  unfold counterexampleState
  rw [trace_smul, counterexampleProj_trace, smul_eq_mul]
  norm_num

theorem supportProj_counterexampleState :
    supportProj counterexampleState = counterexampleProj := by
  unfold counterexampleState
  rw [supportProj_smul_of_ne_zero (by norm_num),
    supportProj_eq_self_of_isOrthProj isOrthProj_counterexampleProj]

end CounterexampleSupport

/-! ### Section 3.1: Range witness `T` and exact bound `‖T^Γ‖₁ < 391 / 250` -/

section RangeCertificate

/-- Rational witness parameter `x = 1319/5000` (`main.tex` Eq. (3.10)). -/
noncomputable abbrev tx : ℝ := 1319 / 5000

/-- Rational witness parameter `y = 444/5000` (`main.tex` Eq. (3.10)). -/
noncomputable abbrev ty : ℝ := 444 / 5000

/-- Rational witness parameter `z = 737/5000` (`main.tex` Eq. (3.10)). -/
noncomputable abbrev tz : ℝ := 737 / 5000

/-- Off-diagonal coherence weight `α = 8y/7` (`main.tex` line 738). -/
noncomputable abbrev tα : ℝ := 8 * ty / 7

/-- Off-diagonal coherence weight `β = 7x/8` (`main.tex` line 738). -/
noncomputable abbrev tβ : ℝ := 7 * tx / 8

/-- Edge block of the range witness `T` on `ℋ_01` (`main.tex` Eq. (3.11)). -/
@[expose] noncomputable def counterexampleT01 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tx : ℂ), (tα : ℂ); (tβ : ℂ), (ty : ℂ)]

/-- Edge block of the range witness `T` on `ℋ_12` (`main.tex` Eq. (3.12)). -/
@[expose] noncomputable def counterexampleT12 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ty : ℂ), (tβ : ℂ); (tα : ℂ), (tx : ℂ)]

/-- Edge block of the range witness `T` on `ℋ_02` (`main.tex` Eq. (3.13)). -/
@[expose] noncomputable def counterexampleT02 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tz : ℂ), Complex.I * (tz : ℂ); -Complex.I * (tz : ℂ), (tz : ℂ)]

/-- The explicit one-sided range witness `T` (`main.tex` Eqs. (3.10)–(3.13)). -/
@[expose] noncomputable def counterexampleT :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  mkEdgeBlockOp counterexampleT01 counterexampleT12 counterexampleT02

/-- `P * T = T` (`main.tex` Eq. (3.17)). -/
theorem counterexampleProj_mul_T : counterexampleProj * counterexampleT = counterexampleT := by
  rw [counterexampleProj_eq_mkEdgeBlockOp, counterexampleT, mkEdgeBlockOp_mul]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterexampleP01, counterexampleT01, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterexampleP12, counterexampleT12, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterexampleP02, counterexampleT02, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- `Tr(T) = 1` (`main.tex` Eq. (3.18)). -/
theorem trace_counterexampleT : counterexampleT.trace = 1 := by
  rw [counterexampleT, mkEdgeBlockOp_trace]
  simp [Matrix.trace, Fin.sum_univ_two, counterexampleT01, counterexampleT12, counterexampleT02]
  norm_num

/-- The `3 × 3` coherence block `K = [T^Γ|_{ℋ_diag}]_{ℬ_diag}` (`main.tex` Eq. (3.19)). -/
@[expose] noncomputable def counterexampleK : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (tα : ℂ), Complex.I * (tz : ℂ);
     (tβ : ℂ), 0, (tβ : ℂ);
     -Complex.I * (tz : ℂ), (tα : ℂ), 0]

/-- Block diagonalization of `T^Γ` as `diag(x, y, y, x, z, z) ⊕ K` (`main.tex` line 758). -/
theorem partialTranspose_counterexampleT_reindex :
    reindex qutritPTEquiv qutritPTEquiv (partialTranspose counterexampleT) =
      fromBlocks (diagonal ![(tx : ℂ), (ty : ℂ), (ty : ℂ), (tx : ℂ), (tz : ℂ), (tz : ℂ)])
        0 0 counterexampleK :=
  partialTranspose_mkEdgeBlockOp counterexampleT01 counterexampleT12 counterexampleT02

/-- Rank-one outer-product multiplication identity:
`(u vᴴ) * (x yᴴ) = (vᴴ x) • (u yᴴ)`. -/
private theorem vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (u v x y : ι → ℂ) :
    vecMulVec u (star v) * vecMulVec x (star y) = (star v ⬝ᵥ x) • vecMulVec u (star y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, dotProduct, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Conjugate transpose of `vecMulVec u (star v)` is `vecMulVec v (star u)`. -/
private theorem conjTranspose_vecMulVec_star {ι : Type*} (u v : ι → ℂ) :
    (vecMulVec u (star v))ᴴ = vecMulVec v (star u) := by
  ext i j
  simp [conjTranspose_apply, vecMulVec_apply, mul_comm]

/-- Trace of `vecMulVec u (star v)` equals `star v ⬝ᵥ u`. -/
private theorem trace_vecMulVec_star {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (vecMulVec u (star v)).trace = star v ⬝ᵥ u := by
  simp only [Matrix.trace, diag_apply, vecMulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Exact trace norm of `K`: `‖K‖₁ = √(2β² + z²) + √(2α² + z²)` (`main.tex` Eq. (3.22)). -/
theorem traceNorm_counterexampleK :
    counterexampleK.traceNorm =
      Real.sqrt (2 * tβ ^ 2 + tz ^ 2) + Real.sqrt (2 * tα ^ 2 + tz ^ 2) := by
  let σ₁ : ℝ := Real.sqrt (2 * tβ ^ 2 + tz ^ 2)
  let σ₂ : ℝ := Real.sqrt (2 * tα ^ 2 + tz ^ 2)
  have hσ₁_sq : σ₁ ^ 2 = 2 * tβ ^ 2 + tz ^ 2 := Real.sq_sqrt (by norm_num)
  have hσ₂_sq : σ₂ ^ 2 = 2 * tα ^ 2 + tz ^ 2 := Real.sq_sqrt (by norm_num)
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr (by norm_num)
  have hσ₂_pos : 0 < σ₂ := Real.sqrt_pos.mpr (by norm_num)
  let a₁ : Fin 3 → ℂ := ![Complex.I * ((tz / 2 : ℝ) : ℂ), (tβ : ℂ), -Complex.I * ((tz / 2 : ℝ) : ℂ)]
  let b₁ : Fin 3 → ℂ := ![1, 0, 1]
  let a₂ : Fin 3 → ℂ := ![1, 0, 1]
  let b₂ : Fin 3 → ℂ := ![Complex.I * ((tz / 2 : ℝ) : ℂ), (tα : ℂ), -Complex.I * ((tz / 2 : ℝ) : ℂ)]
  -- Verify orthogonal rank-one decomposition `K = a₁ b₁ᴴ + a₂ b₂ᴴ` (`main.tex` Eq. (3.20)).
  have hK_eq : counterexampleK = vecMulVec a₁ (star b₁) + vecMulVec a₂ (star b₂) := by
    ext i j
    rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply]
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleK, a₁, b₁, a₂, b₂] <;> ring
  have ha12 : star a₁ ⬝ᵥ a₂ = 0 := by
    simp [dotProduct, Fin.sum_univ_three, a₁, a₂]
  have ha21 : star a₂ ⬝ᵥ a₁ = 0 := by
    simp [dotProduct, Fin.sum_univ_three, a₁, a₂]
  have hb12 : star b₁ ⬝ᵥ b₂ = 0 := by
    simp [dotProduct, Fin.sum_univ_three, b₁, b₂]
  have hb21 : star b₂ ⬝ᵥ b₁ = 0 := by
    simp [dotProduct, Fin.sum_univ_three, b₁, b₂]
  have hσ₁_sqC : (σ₁ : ℂ) ^ 2 = 2 * (tβ : ℂ) ^ 2 + (tz : ℂ) ^ 2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hσ₁_sq
    simpa [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul] using this
  have hσ₂_sqC : (σ₂ : ℂ) ^ 2 = 2 * (tα : ℂ) ^ 2 + (tz : ℂ) ^ 2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hσ₂_sq
    simpa [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul] using this
  have ha11 : star a₁ ⬝ᵥ a₁ = (σ₁ : ℂ) ^ 2 / 2 := by
    rw [hσ₁_sqC]
    simp [dotProduct, Fin.sum_univ_three, a₁, map_ofNat]
    ring_nf; rw [Complex.I_sq]; norm_num
  have ha22 : star a₂ ⬝ᵥ a₂ = 2 := by
    simp [dotProduct, Fin.sum_univ_three, a₂]; norm_num
  have hb11 : star b₁ ⬝ᵥ b₁ = 2 := by
    simp [dotProduct, Fin.sum_univ_three, b₁]; norm_num
  have hb22 : star b₂ ⬝ᵥ b₂ = (σ₂ : ℂ) ^ 2 / 2 := by
    rw [hσ₂_sqC]
    simp [dotProduct, Fin.sum_univ_three, b₂, map_ofNat]
    ring_nf; rw [Complex.I_sq]; norm_num
  -- Define `H := (σ₁ / 2) b₁ b₁ᴴ + (2 / σ₂) b₂ b₂ᴴ ≥ 0` and verify `H * H = Kᴴ * K`.
  let c₁ : ℝ := σ₁ / 2
  let c₂ : ℝ := 2 / σ₂
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by positivity
  let H : Matrix (Fin 3) (Fin 3) ℂ :=
    (c₁ : ℂ) • vecMulVec b₁ (star b₁) + (c₂ : ℂ) • vecMulVec b₂ (star b₂)
  have hH_psd : H.PosSemidef :=
    ((posSemidef_vecMulVec_self_star b₁).smul (Complex.zero_le_real.mpr hc₁_nn)).add
      ((posSemidef_vecMulVec_self_star b₂).smul (Complex.zero_le_real.mpr hc₂_nn))
  have hσ₂_neC : (σ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ₂_pos.ne'
  have hKK : counterexampleKᴴ * counterexampleK =
      ((σ₁ : ℂ) ^ 2 / 2) • vecMulVec b₁ (star b₁) + (2 : ℂ) • vecMulVec b₂ (star b₂) := by
    rw [hK_eq, conjTranspose_add, conjTranspose_vecMulVec_star, conjTranspose_vecMulVec_star,
      add_mul, mul_add, mul_add, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
      vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, ha11, ha12, ha21, ha22,
      zero_smul, zero_smul, add_zero, zero_add]
  have hHH : H * H =
      ((σ₁ : ℂ) ^ 2 / 2) • vecMulVec b₁ (star b₁) + (2 : ℂ) • vecMulVec b₂ (star b₂) := by
    dsimp only [H]
    rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
      vecMulVec_mul_vecMulVec, hb11, hb12, hb21, hb22]
    simp only [zero_smul, smul_zero, add_zero, zero_add, smul_smul]
    congr 1
    · congr 1; dsimp only [c₁]; push_cast; ring
    · congr 1; dsimp only [c₂]; push_cast; field_simp [hσ₂_neC]
  have hsqrt : CFC.sqrt (counterexampleKᴴ * counterexampleK) = H :=
    CFC.sqrt_unique (hHH.trans hKK.symm) hH_psd.nonneg
  unfold Matrix.traceNorm
  rw [hsqrt]
  have htrH : H.trace = ((σ₁ + σ₂ : ℝ) : ℂ) := by
    dsimp only [H]
    rw [trace_add, trace_smul, trace_smul, trace_vecMulVec_star, trace_vecMulVec_star,
      hb11, hb22, smul_eq_mul, smul_eq_mul]
    dsimp only [c₁, c₂]
    push_cast
    field_simp [hσ₂_neC]
  rw [htrH, Complex.ofReal_re]

/-- Exact trace-norm evaluation `‖T^Γ‖₁ = 1 + σ₁ + σ₂` and strict rational upper bound
`‖T^Γ‖₁ < 391 / 250` (`main.tex` Eqs. (3.24)–(3.25)). -/
theorem traceNorm_partialTranspose_counterexampleT :
    (partialTranspose counterexampleT).traceNorm =
        1 + Real.sqrt (2 * tβ ^ 2 + tz ^ 2) + Real.sqrt (2 * tα ^ 2 + tz ^ 2) ∧
      (partialTranspose counterexampleT).traceNorm < 391 / 250 := by
  have hval : (partialTranspose counterexampleT).traceNorm =
      1 + Real.sqrt (2 * tβ ^ 2 + tz ^ 2) + Real.sqrt (2 * tα ^ 2 + tz ^ 2) := by
    rw [← traceNorm_reindex qutritPTEquiv, partialTranspose_counterexampleT_reindex,
      fromBlocks_traceNorm_diagonal, traceNorm_diagonal, traceNorm_counterexampleK]
    have hdiag : (∑ i : Fin 6,
        ‖(![(tx : ℂ), (ty : ℂ), (ty : ℂ), (tx : ℂ), (tz : ℂ), (tz : ℂ)] : Fin 6 → ℂ) i‖) = 1 := by
      simp [Fin.sum_univ_six]
      norm_num
    rw [hdiag, add_assoc]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hσ₁ : Real.sqrt (2 * tβ ^ 2 + tz ^ 2) < 1791 / 5000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hσ₂ : Real.sqrt (2 * tα ^ 2 + tz ^ 2) < 1029 / 5000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end RangeCertificate

/-! ### Section 3.2: Min-Rains dual certificate `R` and exact norm `‖R^Γ‖_∞ = 6393 / 10000` -/

section DualCertificate

/-- Rational dual-certificate parameter `m = 6393/10000` (`main.tex` Eq. (3.28)). -/
noncomputable abbrev rm : ℝ := 6393 / 10000

/-- Rational dual-certificate parameter `r = 933/2500` (`main.tex` Eq. (3.28)). -/
noncomputable abbrev rr : ℝ := 933 / 2500

/-- Rational dual-certificate parameter `e = 3607/10000` (`main.tex` Eq. (3.28)). -/
noncomputable abbrev re : ℝ := 3607 / 10000

/-- Real edge block of the min-Rains dual certificate `R` on `ℋ_01` and `ℋ_12`
(`main.tex` Eq. (3.29)). -/
@[expose] noncomputable def counterexampleRReal : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(rm : ℂ), (rr : ℂ); (rr : ℂ), (rm : ℂ)]

/-- Complex edge block of the min-Rains dual certificate `R` on `ℋ_02`
(`main.tex` Eq. (3.30)). -/
@[expose] noncomputable def counterexampleRComplex : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(rm : ℂ), Complex.I * (re : ℂ); -Complex.I * (re : ℂ), (rm : ℂ)]

/-- The explicit min-Rains dual certificate `R` (`main.tex` Eqs. (3.28)–(3.30)). -/
@[expose] noncomputable def counterexampleR :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  mkEdgeBlockOp counterexampleRReal counterexampleRReal counterexampleRComplex

/-- `R` is Hermitian (`main.tex` line 852). -/
theorem isHermitian_counterexampleR : counterexampleR.IsHermitian := by
  rw [IsHermitian, counterexampleR, mkEdgeBlockOp_conjTranspose]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleRReal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleRReal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleRComplex]

/-- `R` exceeds the identity (`¬ (R ≤ 1)`), since `m + r = 81/80 > 1` (`main.tex` line 855). -/
theorem not_counterexampleR_le_one : ¬ (counterexampleR ≤ 1) := by
  intro hR1
  have hpsd : (1 - counterexampleR).PosSemidef := Matrix.le_iff.mp hR1
  let v : Fin 3 × Fin 3 → ℂ := fun p => if p = (0, 1) ∨ p = (1, 0) then 1 else 0
  have hnn := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
  have hval : (star v ⬝ᵥ ((1 - counterexampleR) *ᵥ v)).re = -(1 : ℝ) / 40 := by
    have hcalc : star v ⬝ᵥ ((1 - counterexampleR) *ᵥ v) = ((-(1 : ℝ) / 40 : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        counterexampleR, mkEdgeBlockOp, qutritEdgeEquiv, counterexampleRReal,
        counterexampleRComplex, v]
      norm_num
    rw [hcalc, Complex.ofReal_re]
  linarith

/-- Block-by-block semidefinite domination `P ≤ R` (`main.tex` Eq. (3.35)). -/
theorem counterexampleProj_le_R : counterexampleProj ≤ counterexampleR := by
  rw [Matrix.le_iff, counterexampleProj_eq_mkEdgeBlockOp, counterexampleR, mkEdgeBlockOp_sub,
    mkEdgeBlockOp_posSemidef_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Block `ℋ_01`: real symmetric `2 × 2` matrix with positive diagonal and determinant.
    have hpsd := (posSemidef_fin_two_ofReal_iff (𝕜 := ℂ)
      (rm - 64 / 113) (rr - 56 / 113) (rm - 49 / 113)).mpr (by norm_num)
    convert hpsd using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterexampleRReal, counterexampleP01]
  · -- Block `ℋ_12`: symmetric permutation of `ℋ_01`.
    have hpsd := (posSemidef_fin_two_ofReal_iff (𝕜 := ℂ)
      (rm - 49 / 113) (rr - 56 / 113) (rm - 64 / 113)).mpr (by norm_num)
    convert hpsd using 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterexampleRReal, counterexampleP12]
  · -- Block `ℋ_02`: equals `h |v⟩⟨v|` with `h = 1393/10000 > 0` and `v = (1, i)^T`.
    let h : ℝ := 1393 / 10000
    let v : Fin 2 → ℂ := ![1, Complex.I]
    have heq : counterexampleRComplex - counterexampleP02 = (h : ℂ) • vecMulVec v (star v) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply]
      fin_cases i <;> fin_cases j <;>
        simp [counterexampleRComplex, counterexampleP02, v, h] <;>
        ring
    rw [heq]
    exact (posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr (by norm_num))

/-- The `3 × 3` coherence block `G = [R^Γ|_{ℋ_diag}]_{ℬ_diag}` (`main.tex` Eq. (3.36)). -/
@[expose] noncomputable def counterexampleG : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (rr : ℂ), Complex.I * (re : ℂ);
     (rr : ℂ), 0, (rr : ℂ);
     -Complex.I * (re : ℂ), (rr : ℂ), 0]

/-- `G` is Hermitian. -/
theorem isHermitian_counterexampleG : counterexampleG.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [counterexampleG]

/-- Block diagonalization of `R^Γ` as `m I_6 ⊕ G` (`main.tex` line 908). -/
theorem partialTranspose_counterexampleR_reindex :
    reindex qutritPTEquiv qutritPTEquiv (partialTranspose counterexampleR) =
      fromBlocks (diagonal (fun _ : Fin 6 => (rm : ℂ))) 0 0 counterexampleG := by
  rw [counterexampleR, partialTranspose_mkEdgeBlockOp]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [counterexampleRReal, counterexampleRComplex]

/-- Characteristic polynomial of `G`: `det(λ I - G) = λ (λ² - (2r² + e²))`
(`main.tex` Eq. (3.37)). -/
theorem counterexampleG_charpoly :
    counterexampleG.charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (((2 * rr ^ 2 + re ^ 2 : ℝ) : ℂ))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [charmatrix_apply, counterexampleG, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, diagonal_apply_eq, diagonal_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true, zero_sub, sub_zero, map_zero, map_neg, map_mul,
    map_add, map_pow, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  have hI : Polynomial.C Complex.I ^ 2 = -1 := by
    rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  ring_nf
  rw [hI]
  ring

/-- Spectral radius bound `‖G‖ < m = 6393/10000` (`main.tex` Eqs. (3.38)–(3.39)), proved via the
exact rank-one factorization `(2r² + e²) I - Gᴴ G = v vᴴ ≥ 0` with `v = (r, ie, -r)^T`. -/
theorem l2_opNorm_counterexampleG_lt : ‖counterexampleG‖ < rm := by
  let s : ℝ := 2 * rr ^ 2 + re ^ 2
  let v : Fin 3 → ℂ := ![(rr : ℂ), Complex.I * (re : ℂ), -(rr : ℂ)]
  have hfactor : (s : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - counterexampleGᴴ * counterexampleG =
      vecMulVec v (star v) := by
    have hgen (r e : ℝ) :
        let G : Matrix (Fin 3) (Fin 3) ℂ :=
          !![0, (r : ℂ), Complex.I * (e : ℂ);
             (r : ℂ), 0, (r : ℂ);
             -Complex.I * (e : ℂ), (r : ℂ), 0]
        let w : Fin 3 → ℂ := ![(r : ℂ), Complex.I * (e : ℂ), -(r : ℂ)]
        (((2 * r ^ 2 + e ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) - Gᴴ * G =
          vecMulVec w (star w) := by
      intro G w
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply]
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [G, w, Matrix.mul_apply, Fin.sum_univ_three, -Complex.ofReal_pow]
      all_goals ring
    exact hgen rr re
  have hle : counterexampleGᴴ * counterexampleG ≤ (s : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Matrix.le_iff, hfactor]
    exact posSemidef_vecMulVec_self_star v
  have hnorm_sq : ‖counterexampleG‖ ^ 2 ≤ s := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self]
    have hpsd : (counterexampleGᴴ * counterexampleG).PosSemidef :=
      posSemidef_conjTranspose_mul_self counterexampleG
    have hs_nn : 0 ≤ s := by positivity
    refine (l2_opNorm_le_iff_of_isHermitian hpsd.isHermitian hs_nn).mpr ⟨?_, hle⟩
    have hneg : -(s : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, neg_smul, neg_neg]
      exact PosSemidef.one.smul (Complex.zero_le_real.mpr hs_nn)
    exact hneg.trans hpsd.nonneg
  have hmargin : s < rm ^ 2 := by
    dsimp only [s]
    norm_num
  have hsq_lt : ‖counterexampleG‖ ^ 2 < rm ^ 2 := lt_of_le_of_lt hnorm_sq hmargin
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ rm)).mp hsq_lt

/-- Exact partial-transpose operator norm `‖R^Γ‖_∞ = 6393/10000` (`main.tex` Eq. (3.40)). -/
theorem l2_opNorm_partialTranspose_counterexampleR :
    ‖partialTranspose counterexampleR‖ = 6393 / 10000 := by
  rw [← l2_opNorm_reindex qutritPTEquiv, partialTranspose_counterexampleR_reindex,
    l2_opNorm_fromBlocks_diagonal]
  have hdiag : ‖diagonal (fun _ : Fin 6 => (rm : ℂ))‖ = rm := by
    have hD_eq :
        diagonal (fun _ : Fin 6 => (rm : ℂ)) = (rm : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]
    rw [hD_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖(1 : Matrix (Fin 6) (Fin 6) ℂ)‖ = 1 := by
      apply le_antisymm Matrix.l2_opNorm_one_le
      have hv := (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin 6) (Fin 6) ℂ)).le_opNorm
        (WithLp.toLp 2 (Pi.single (0 : Fin 6) (1 : ℂ)))
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hv
      have hnorm : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) (1 : ℂ)) : EuclideanSpace ℂ (Fin 6))‖ =
          1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
        simp
      have happ : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin 6) (Fin 6) ℂ)
          (WithLp.toLp 2 (Pi.single (0 : Fin 6) (1 : ℂ))) =
          WithLp.toLp 2 (Pi.single (0 : Fin 6) (1 : ℂ)) := by
        ext i; simp [Pi.single_apply]
      rw [happ, hnorm, mul_one] at hv
      exact hv
    rw [h1, mul_one]
  rw [hdiag, max_eq_left l2_opNorm_counterexampleG_lt.le]

/-- Dual feasibility yields `M(P) ≤ 6393/10000` (`main.tex` Eq. (3.41)). -/
theorem minRainsVal_counterexampleProj_le :
    minRainsVal counterexampleProj ≤ 6393 / 10000 := by
  calc minRainsVal counterexampleProj
      ≤ ‖partialTranspose counterexampleR‖ := minRainsVal_le_of_le counterexampleProj_le_R
    _ = 6393 / 10000 := l2_opNorm_partialTranspose_counterexampleR

end DualCertificate

/-! ### Theorem 3.1: Strict qutrit–qutrit separation -/

section MainTheorem

/-- **Theorem 3.1 (Explicit qutrit–qutrit separation)** (`main.tex` `thm:qutrit-counterexample`,
Eq. (3.9)): every bipartite state `ρ` on `ℂ^3 ⊗ ℂ^3` with support projection `counterexampleProj`
satisfies the full strict chain
`E_{0,PPT}^∞(ρ) ≤ log₂ ‖T^Γ‖₁ < log₂ (391 / 250) < -log₂ (6393 / 10000) ≤ R_min(ρ)`. -/
theorem qutrit_counterexample {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : supportProj ρ = counterexampleProj) :
    regularizedDistillable ρ ≤ Real.logb 2 (partialTranspose counterexampleT).traceNorm ∧
      Real.logb 2 (partialTranspose counterexampleT).traceNorm < Real.logb 2 (391 / 250) ∧
      Real.logb 2 (391 / 250) < -Real.logb 2 (6393 / 10000) ∧
      -Real.logb 2 (6393 / 10000) ≤ minRainsRelativeEntropy ρ := by
  have hT_pos : 0 < (partialTranspose counterexampleT).traceNorm :=
    lt_of_lt_of_le zero_lt_one
      (one_le_traceNorm_partialTranspose_of_trace_eq_one trace_counterexampleT)
  have hT_lt : (partialTranspose counterexampleT).traceNorm < 391 / 250 :=
    traceNorm_partialTranspose_counterexampleT.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact range_supported_witness_rate isOrthProj_counterexampleProj counterexampleProj_mul_T
      trace_counterexampleT hρ hsupp
  · exact Real.logb_lt_logb one_lt_two hT_pos hT_lt
  · rw [← Real.logb_inv]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  · rw [← l2_opNorm_partialTranspose_counterexampleR]
    exact neg_logb_le_minRainsRelativeEntropy_of_le hρ (hsupp.symm ▸ counterexampleProj_le_R)

/-- **Theorem 3.1 (strict separation conclusion)**: for every bipartite state `ρ` on `ℂ^3 ⊗ ℂ^3`
with support projection `counterexampleProj`, `E_{0,PPT}^∞(ρ) < R_min(ρ)`. -/
theorem qutrit_counterexample_strict {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : supportProj ρ = counterexampleProj) :
    regularizedDistillable ρ < minRainsRelativeEntropy ρ := by
  obtain ⟨h1, h2, h3, h4⟩ := qutrit_counterexample hρ hsupp
  exact lt_of_le_of_lt h1 (lt_trans h2 (lt_of_lt_of_le h3 h4))

/-- Unconditional non-degenerate instantiation of Theorem 3.1 on the canonical rank-three state
`ρ_⋆ = P / 3` (`counterexampleState`), witnessing that the min-Rains relative entropy is not
tight for exact PPT entanglement distillation. -/
theorem qutrit_counterexample_witness :
    ∃ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      Cslib.Quantum.IsDensityMatrix ρ ∧
      supportProj ρ = counterexampleProj ∧
      regularizedDistillable ρ < minRainsRelativeEntropy ρ :=
  ⟨counterexampleState, isDensityMatrix_counterexampleState, supportProj_counterexampleState,
    qutrit_counterexample_strict isDensityMatrix_counterexampleState
      supportProj_counterexampleState⟩

end MainTheorem

/-! ### Section 4: Weighted triangle-cycle family and exact specialization -/

section WeightedCycleFamily

/-- The weighted triangle-cycle vectors
`u_j(θ_j, φ_j) = cos θ_j |j, j+1⟩ + e^{i φ_j} sin θ_j |j+1, j⟩` (`j ∈ ℤ_3`,
`main.tex` Eq. (4.1)). -/
@[expose] noncomputable def cycleVec (θ φ : Fin 3 → ℝ) (j : Fin 3) : Fin 3 × Fin 3 → ℂ :=
  fun p =>
    if p = (j, j + 1) then (Real.cos (θ j) : ℂ)
    else if p = (j + 1, j) then Complex.exp (Complex.I * (φ j : ℂ)) * (Real.sin (θ j) : ℂ)
    else 0

/-- For every choice of angles `θ, φ : Fin 3 → ℝ`, the three cycle vectors are orthonormal
(`main.tex` line 1006). -/
theorem cycleVec_orthonormal (θ φ : Fin 3 → ℝ) (j k : Fin 3) :
    star (cycleVec θ φ j) ⬝ᵥ cycleVec θ φ k = if j = k then 1 else 0 := by
  have hexp (x : ℝ) : (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) *
      Complex.exp (Complex.I * (x : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have h0 : -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have htrig (x : ℝ) : (Real.cos x : ℂ) * (Real.cos x : ℂ) +
      (Real.sin x : ℂ) * (Real.sin x : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hdiag (j : Fin 3) :
      star (cycleVec θ φ j) ⬝ᵥ cycleVec θ φ j =
        (Real.cos (θ j) : ℂ) * (Real.cos (θ j) : ℂ) +
          ((starRingEnd ℂ) (Complex.exp (Complex.I * (φ j : ℂ))) *
            Complex.exp (Complex.I * (φ j : ℂ))) *
            ((Real.sin (θ j) : ℂ) * (Real.sin (θ j) : ℂ)) := by
    fin_cases j <;>
      (simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, cycleVec,
        -Complex.ofReal_cos, -Complex.ofReal_sin]; ring)
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, hdiag j, hexp, one_mul, htrig]
  · rw [ite_eq_right hjk]
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, cycleVec]

/-- Support projection `P(θ, φ) = ∑_{j=0}^2 |u_j(θ_j, φ_j)⟩⟨u_j(θ_j, φ_j)|` (`main.tex` line
1004). -/
@[expose] noncomputable def cycleProj (θ φ : Fin 3 → ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ j : Fin 3, vecMulVec (cycleVec θ φ j) (star (cycleVec θ φ j))

/-- `cycleProj θ φ` is an orthogonal projection for every choice of parameters `θ, φ`. -/
theorem isOrthProj_cycleProj (θ φ : Fin 3 → ℝ) : IsOrthProj (cycleProj θ φ) := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, cycleProj, conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext p q
    simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
  · unfold cycleProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · ext p q
      simp only [Matrix.mul_apply, vecMulVec_apply]
      have hdot : ∑ r : Fin 3 × Fin 3,
          cycleVec θ φ j p * star (cycleVec θ φ j) r *
            (cycleVec θ φ j r * star (cycleVec θ φ j) q) =
          cycleVec θ φ j p * (star (cycleVec θ φ j) ⬝ᵥ cycleVec θ φ j) *
            star (cycleVec θ φ j) q := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hdot, cycleVec_orthonormal, ite_eq_left rfl, mul_one]
    · intro k _ hkj
      ext p q
      simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
      have hdot : ∑ r : Fin 3 × Fin 3,
          cycleVec θ φ j p * star (cycleVec θ φ j) r *
            (cycleVec θ φ k r * star (cycleVec θ φ k) q) =
          cycleVec θ φ j p * (star (cycleVec θ φ j) ⬝ᵥ cycleVec θ φ k) *
            star (cycleVec θ φ k) q := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hdot, cycleVec_orthonormal, ite_eq_right (Ne.symm hkj), mul_zero, zero_mul]
    · simp

/-- Exact parameter specialization (`main.tex` Eq. (4.6)): evaluating the weighted cycle family at
`θ = (arctan(7/8), arctan(8/7), π/4)` and `φ = (0, 0, π/2)` recovers `counterexampleU` and
`counterexampleProj`. -/
theorem cycleVec_counterexample_params :
    let θ : Fin 3 → ℝ := ![Real.arctan (7 / 8), Real.arctan (8 / 7), Real.pi / 4]
    let φ : Fin 3 → ℝ := ![0, 0, Real.pi / 2]
    (∀ j : Fin 3, cycleVec θ φ j = counterexampleU j) ∧
      cycleProj θ φ = counterexampleProj := by
  intro θ φ
  have hsqrt64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt49 : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcos0 : Real.cos (Real.arctan (7 / 8)) = 8 / Real.sqrt 113 := by
    rw [Real.cos_arctan]
    have h1 : (1 : ℝ) + (7 / 8 : ℝ) ^ 2 = 113 / 64 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), hsqrt64]
    field_simp
  have hsin0 : Real.sin (Real.arctan (7 / 8)) = 7 / Real.sqrt 113 := by
    rw [Real.sin_arctan]
    have h1 : (1 : ℝ) + (7 / 8 : ℝ) ^ 2 = 113 / 64 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), hsqrt64]
    field_simp
  have hcos1 : Real.cos (Real.arctan (8 / 7)) = 7 / Real.sqrt 113 := by
    rw [Real.cos_arctan]
    have h1 : (1 : ℝ) + (8 / 7 : ℝ) ^ 2 = 113 / 49 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), hsqrt49]
    field_simp
  have hsin1 : Real.sin (Real.arctan (8 / 7)) = 8 / Real.sqrt 113 := by
    rw [Real.sin_arctan]
    have h1 : (1 : ℝ) + (8 / 7 : ℝ) ^ 2 = 113 / 49 := by norm_num
    rw [h1, Real.sqrt_div (by norm_num), hsqrt49]
    field_simp
  have hcos2 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [h2]
    rw [Real.sq_sqrt zero_le_two]
  have hsin2 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [h2]
    rw [Real.sq_sqrt zero_le_two]
  have hexp2 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have hvec : ∀ j : Fin 3, cycleVec θ φ j = counterexampleU j := by
    intro j
    fin_cases j
    · ext p; simp [cycleVec, counterexampleU, θ, φ, hcos0, hsin0]
    · ext p; simp [cycleVec, counterexampleU, θ, φ, hcos1, hsin1]
    · ext p; simp [cycleVec, counterexampleU, θ, φ, hcos2, hsin2, hexp2]
  refine ⟨hvec, ?_⟩
  unfold cycleProj counterexampleProj
  refine Finset.sum_congr rfl fun j _ => by rw [hvec j]

end WeightedCycleFamily

end Papers.arxiv_2608_12135
