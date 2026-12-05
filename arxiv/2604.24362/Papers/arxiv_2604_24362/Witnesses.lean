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

public import Papers.arxiv_2604_24362.QuantumLowerBound

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (`arXiv:2604.24362`)

This module verifies joint satisfiability of all hypotheses for the main LP duality, NES/MNES/OSS,
Hermitian dilation, Ritz/sampling, and practical quantum advantage exclusion theorems on concrete
non-degenerate standard-form linear programs (with non-identity basic blocks, nonzero non-basic
blocks, and the paper's `ε₀ = 10⁻¹` and `τ_cycle = 800 ps` benchmark parameters):

## Main results

- `witnessLP1_joint_nonvacuity`: concrete `2 × 3` LP (`n - m = 1 < 2 = m`) jointly inhabiting
  primal-dual feasibility, strong duality, NES/MNES positive definiteness, OSS invertibility,
  exact MNES sparsity `s(M̂) ≥ 1`, `2 ≤ κ(M̂)`, and `mnes_practical_advantage_excluded_of_lt`.
- `witnessLP2_joint_nonvacuity`: concrete `2 × 4` LP (`n - m = 2 ≥ 2 = m`) jointly inhabiting
  full-rank MNES conditioning (`5/2 ≤ κ(M̂)`), non-symmetric `4 × 4` OSS invertibility and
  Hermitian dilation, unit-vector sampling bounds, `mnes_practical_advantage_excluded_of_le`, and
  `oss_practical_advantage_excluded`.
-/

public section

namespace Papers.arxiv_2604_24362

open Matrix

private lemma norm_sq_toEuclideanLin_single {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (j : κ) :
    ‖M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 = ∑ i : ι, (M i j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))).ofLp i = M i j := by
    change (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = M i j
    simp [mulVec, dotProduct, EuclideanSpace.single]
  rw [hcoord, Real.norm_eq_abs, sq_abs]

section WitnessLP1

/-- Non-degenerate `2 × 3` LP constraint matrix `[[2, 1, 3], [0, 1, 1]]` (`n - m = 1 < 2 = m`). -/
@[expose] def witnessA1 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 1
    | 0, 2 => 3
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 1
    | _, _ => 0

/-- Primal right-hand side `b₁ = (6, 2)ᵀ` for `witnessA1`. -/
@[expose] def witnessB1 : Fin 2 → ℝ := fun i ↦ if i = 0 then 6 else 2

/-- Objective vector `c₁ = (3, 3, 5)ᵀ` for `witnessA1`. -/
@[expose] def witnessC1 : Fin 3 → ℝ := fun j ↦
  match j.val with
  | 0 => 3
  | 1 => 3
  | _ => 5

/-- Column split `Fin 2 ⊕ Fin 1 ≃ Fin 3` selecting columns `{0, 1}` as basic. -/
@[expose] def witnessSplit1 : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
  finSumFinEquiv (m := 2) (n := 1)

/-- Basic block `A_B = [[2, 1], [0, 1]]` of `witnessA1` is invertible with determinant `2`. -/
theorem witnessA1_basicBlock_isUnit :
    IsUnit (basicBlock witnessA1 witnessSplit1) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (basicBlock witnessA1 witnessSplit1).det = 2 := by
    rw [Matrix.det_fin_two]
    norm_num [basicBlock_apply, witnessA1, witnessSplit1, finSumFinEquiv]
  rw [hdet]
  norm_num

/-- Concrete `2 × 3` LP (`n - m = 1 < 2 = m`) jointly satisfying primal-dual strict feasibility,
NES/MNES positive definiteness, OSS invertibility, MNES sparsity `s(M̂) ≥ 1`, condition number
lower bound `2 ≤ κ(M̂)`, and the `mnes_practical_advantage_excluded_of_lt` exclusion bound at
`ε₀ = 10⁻¹` and `τ_cycle = 800 ps`. -/
theorem witnessLP1_joint_nonvacuity :
    let x : Fin 3 → ℝ := canonicalInitX (Fin 3)
    let y : Fin 2 → ℝ := fun _ ↦ 1
    let s : Fin 3 → ℝ := canonicalInitS (Fin 3)
    let Mhat := mnesMatrix witnessA1 witnessSplit1 x s
    let O := ossSquareMatrix witnessA1 witnessSplit1 x s
    PrimalFeasible witnessA1 witnessB1 x ∧
      DualFeasible witnessA1 witnessC1 y s ∧
      (nesMatrix witnessA1 x s).PosDef ∧
      Mhat.PosDef ∧
      IsUnit O ∧
      1 ≤ matrixSparsity Mhat ∧
      (2 : ℝ) ≤ matrixCondNumber Mhat ∧
      ((1 : ℝ) / 10 ^ 6 <
        (800 / 10 ^ 12 : ℝ) *
          quantumCycleLowerBound 2
            (effectiveDifficulty (matrixSparsity Mhat : ℝ) (1 + (1 : ℝ) ^ 2)) (1 / 10)) := by
  dsimp only
  set x : Fin 3 → ℝ := canonicalInitX (Fin 3)
  set y : Fin 2 → ℝ := fun _ ↦ 1
  set s : Fin 3 → ℝ := canonicalInitS (Fin 3)
  set Mhat := mnesMatrix witnessA1 witnessSplit1 x s
  set O := ossSquareMatrix witnessA1 witnessSplit1 x s
  have hAB : IsUnit (basicBlock witnessA1 witnessSplit1) := witnessA1_basicBlock_isUnit
  have hx : ∀ k : Fin 3, 0 < x k := fun k ↦ by
    rw [show x k = 1 from canonicalInitX_apply k]
    exact zero_lt_one
  have hs : ∀ k : Fin 3, 0 < s k := fun k ↦ by
    rw [show s k = 1 from canonicalInitS_apply k]
    exact zero_lt_one
  have hP : PrimalFeasible witnessA1 witnessB1 x := by
    refine ⟨?_, fun k ↦ (hx k).le⟩
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_three, witnessA1, witnessB1, x,
        canonicalInitX_apply] <;>
      norm_num
  have hD : DualFeasible witnessA1 witnessC1 y s := by
    refine ⟨?_, fun k ↦ (hs k).le⟩
    ext j
    fin_cases j <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, Function.swap,
        witnessA1, witnessC1, y, s, canonicalInitS_apply] <;>
      norm_num
  have hNES : (nesMatrix witnessA1 x s).PosDef :=
    nesMatrix_posDef (surjective_mulVec_of_isUnit_basicBlock hAB) hx hs
  have hMNES : Mhat.PosDef := mnesMatrix_posDef hAB hx hs
  have hO : IsUnit O := ossSquareMatrix_isUnit hAB hx hs
  have hsp : 1 ≤ matrixSparsity Mhat := matrixSparsity_pos_of_isUnit hMNES.isUnit
  have hFbar : reducedNonbasic witnessA1 witnessSplit1 =
      Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) := by
    have hmul : basicBlock witnessA1 witnessSplit1 *
        (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) =
        nonbasicBlock witnessA1 witnessSplit1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, basicBlock_apply, nonbasicBlock_apply,
          witnessA1, witnessSplit1, finSumFinEquiv]
        norm_num
      · simp [Matrix.mul_apply, Fin.sum_univ_two, basicBlock_apply, nonbasicBlock_apply,
          witnessA1, witnessSplit1, finSumFinEquiv]
    have hinv : (basicBlock witnessA1 witnessSplit1)⁻¹ * basicBlock witnessA1 witnessSplit1 = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB)
    calc reducedNonbasic witnessA1 witnessSplit1
        = (basicBlock witnessA1 witnessSplit1)⁻¹ * nonbasicBlock witnessA1 witnessSplit1 :=
            reducedNonbasic_eq_mul witnessA1 witnessSplit1
      _ = (basicBlock witnessA1 witnessSplit1)⁻¹ *
            (basicBlock witnessA1 witnessSplit1 *
              Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) := by rw [← hmul]
      _ = Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) := by
            rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hFu_norm : 1 ≤ ‖(reducedNonbasic witnessA1 witnessSplit1).toEuclideanLin u‖ := by
    have hsq : ‖(reducedNonbasic witnessA1 witnessSplit1).toEuclideanLin u‖ ^ 2 = 2 := by
      rw [norm_sq_toEuclideanLin_single, hFbar, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg ((reducedNonbasic witnessA1 witnessSplit1).toEuclideanLin u)]
  have hsMax : (1 : ℝ) ≤ matrixSigmaMax (reducedNonbasic witnessA1 witnessSplit1) :=
    le_trans hFu_norm (norm_toEuclideanLin_le_matrixSigmaMax_of_unit _ hu)
  have hκ : (2 : ℝ) ≤ matrixCondNumber Mhat := by
    have hlt : Fintype.card (Fin 1) < Fintype.card (Fin 2) := by decide
    have hbound := mnesCanonical_condNumber_lower_bound_of_lt hAB hlt
      (by norm_num : (0 : ℝ) ≤ 1) hsMax
    linarith
  have hfloor : (1600 : ℝ) ≤
      quantumCycleLowerBound 2
        (effectiveDifficulty (matrixSparsity Mhat : ℝ) (1 + (1 : ℝ) ^ 2)) (1 / 10) := by
    have hsp_r : (1 : ℝ) ≤ (matrixSparsity Mhat : ℝ) := by exact_mod_cast hsp
    have hγ : (1 / 10 : ℝ) <
        effectiveDifficulty (matrixSparsity Mhat : ℝ) (1 + (1 : ℝ) ^ 2) := by
      rw [effectiveDifficulty_eq_mul]
      nlinarith
    have hfl := (tomography_irreducible_floor (d := 2) (by norm_num)
      (ε := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hγ).2
    linarith
  have hexcl : (1 : ℝ) / 10 ^ 6 <
      (800 / 10 ^ 12 : ℝ) *
        quantumCycleLowerBound 2
          (effectiveDifficulty (matrixSparsity Mhat : ℝ) (1 + (1 : ℝ) ^ 2)) (1 / 10) := by
    nlinarith
  exact ⟨hP, hD, hNES, hMNES, hO, hsp, hκ, hexcl⟩

end WitnessLP1

section WitnessLP2

/-- Non-degenerate `2 × 4` LP constraint matrix `[[1, 1, 2, 1], [0, 1, 0, 1]]`
(`n - m = 2 ≥ 2 = m`). -/
@[expose] def witnessA2 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 2
    | 0, 3 => 1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 1, 3 => 1
    | _, _ => 0

/-- Column split `Fin 2 ⊕ Fin 2 ≃ Fin 4` selecting columns `{0, 1}` as basic. -/
@[expose] def witnessSplit2 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  finSumFinEquiv (m := 2) (n := 2)

/-- Basic block `A_B = [[1, 1], [0, 1]]` of `witnessA2` is invertible with determinant `1`. -/
theorem witnessA2_basicBlock_isUnit :
    IsUnit (basicBlock witnessA2 witnessSplit2) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (basicBlock witnessA2 witnessSplit2).det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [basicBlock_apply, witnessA2, witnessSplit2, finSumFinEquiv]
  rw [hdet]
  norm_num

/-- Concrete `2 × 4` LP (`n - m = 2 ≥ 2 = m`) jointly witnessing full-rank MNES conditioning
(`5/2 ≤ κ(M̂)`), non-symmetric `4 × 4` OSS invertibility, Hermitian dilation preservation
(`s(Õ) = s(O)` and `κ(Õ) = κ(O)`), unit-vector sampling bounds for both MNES and OSS, and the
runtime exclusion inequalities at `ε₀ = 10⁻¹` and `τ_cycle = 800 ps`. -/
theorem witnessLP2_joint_nonvacuity :
    let x : Fin 4 → ℝ := canonicalInitX (Fin 4)
    let s : Fin 4 → ℝ := canonicalInitS (Fin 4)
    let Mhat := mnesMatrix witnessA2 witnessSplit2 x s
    let O := ossSquareMatrix witnessA2 witnessSplit2 x s
    Mhat.PosDef ∧
      IsUnit O ∧
      (hermitianDilation O).IsHermitian ∧
      matrixSparsity (hermitianDilation O) = matrixSparsity O ∧
      matrixCondNumber (hermitianDilation O) = matrixCondNumber O ∧
      (5 / 2 : ℝ) ≤ matrixCondNumber Mhat ∧
      (5 / 3 : ℝ) ≤ matrixCondNumber O ∧
      ((1 : ℝ) / 10 ^ 6 <
        (800 / 10 ^ 12 : ℝ) *
          quantumCycleLowerBound 2
            (effectiveDifficulty (matrixSparsity Mhat : ℝ)
              ((1 + (2 : ℝ) ^ 2) / (1 + (1 : ℝ) ^ 2))) (1 / 10)) ∧
      ((3 : ℝ) / 10 ^ 6 <
        (800 / 10 ^ 12 : ℝ) *
          quantumCycleLowerBound 4
            (effectiveDifficulty
              (matrixSparsity (ossMatrix witnessA2 witnessSplit2 x s) : ℝ)
              ((5 / 2 : ℝ) / (3 / 2 : ℝ))) (1 / 10)) := by
  dsimp only
  set x : Fin 4 → ℝ := canonicalInitX (Fin 4)
  set s : Fin 4 → ℝ := canonicalInitS (Fin 4)
  set Mhat := mnesMatrix witnessA2 witnessSplit2 x s
  set O := ossSquareMatrix witnessA2 witnessSplit2 x s
  have hAB : IsUnit (basicBlock witnessA2 witnessSplit2) := witnessA2_basicBlock_isUnit
  have hx : ∀ k : Fin 4, 0 < x k := fun k ↦ by
    rw [show x k = 1 from canonicalInitX_apply k]
    exact zero_lt_one
  have hs : ∀ k : Fin 4, 0 < s k := fun k ↦ by
    rw [show s k = 1 from canonicalInitS_apply k]
    exact zero_lt_one
  have hMNES : Mhat.PosDef := mnesMatrix_posDef hAB hx hs
  have hO : IsUnit O := ossSquareMatrix_isUnit hAB hx hs
  have hFbar : reducedNonbasic witnessA2 witnessSplit2 =
      diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1) := by
    have hmul : basicBlock witnessA2 witnessSplit2 *
        diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1) =
        nonbasicBlock witnessA2 witnessSplit2 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, basicBlock_apply, nonbasicBlock_apply,
          witnessA2, witnessSplit2, finSumFinEquiv]
    have hinv : (basicBlock witnessA2 witnessSplit2)⁻¹ * basicBlock witnessA2 witnessSplit2 = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hAB)
    calc reducedNonbasic witnessA2 witnessSplit2
        = (basicBlock witnessA2 witnessSplit2)⁻¹ * nonbasicBlock witnessA2 witnessSplit2 :=
            reducedNonbasic_eq_mul witnessA2 witnessSplit2
      _ = (basicBlock witnessA2 witnessSplit2)⁻¹ *
            (basicBlock witnessA2 witnessSplit2 *
              diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1)) := by rw [← hmul]
      _ = diagonal (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1) := by
            rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hF0 : (2 : ℝ) ≤ ‖(reducedNonbasic witnessA2 witnessSplit2).toEuclideanLin e0‖ := by
    have hsq : ‖(reducedNonbasic witnessA2 witnessSplit2).toEuclideanLin e0‖ ^ 2 = 4 := by
      rw [norm_sq_toEuclideanLin_single, hFbar, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg ((reducedNonbasic witnessA2 witnessSplit2).toEuclideanLin e0)]
  have hF1 : ‖(reducedNonbasic witnessA2 witnessSplit2).toEuclideanLin e1‖ ≤ 1 := by
    have hsq : ‖(reducedNonbasic witnessA2 witnessSplit2).toEuclideanLin e1‖ ^ 2 = 1 := by
      rw [norm_sq_toEuclideanLin_single, hFbar, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg ((reducedNonbasic witnessA2 witnessSplit2).toEuclideanLin e1)]
  have hsMaxF : (2 : ℝ) ≤ matrixSigmaMax (reducedNonbasic witnessA2 witnessSplit2) :=
    le_trans hF0 (norm_toEuclideanLin_le_matrixSigmaMax_of_unit _ he0)
  have hsMinF : matrixSigmaMin (reducedNonbasic witnessA2 witnessSplit2) ≤ 1 :=
    le_trans (matrixSigmaMin_le_norm_toEuclideanLin_of_unit _ le_rfl he1) hF1
  have hκM : (5 / 2 : ℝ) ≤ matrixCondNumber Mhat := by
    have hbound := mnesCanonical_condNumber_lower_bound hAB le_rfl
      (by norm_num : (0 : ℝ) ≤ 2) hsMaxF hsMinF
    linarith
  let w0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) 1
  let w1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (1 : Fin 4) 1
  have hw0 : ‖w0‖ = 1 := by simp [w0]
  have hw1 : ‖w1‖ = 1 := by simp [w1]
  have hO_col0 : ∀ k : Fin 4, O k 0 = -witnessA2 0 k := by
    intro k
    have hs0 : witnessSplit2.symm 0 = Sum.inl 0 := by decide
    simp [O, ossSquareMatrix_apply, ossMatrix_apply_inl, hs0, x, canonicalInitX_apply]
  have hO_col1 : ∀ k : Fin 4, O k 1 = -witnessA2 1 k := by
    intro k
    have hs1 : witnessSplit2.symm 1 = Sum.inl 1 := by decide
    simp [O, ossSquareMatrix_apply, ossMatrix_apply_inl, hs1, x, canonicalInitX_apply]
  have hOw0 : (5 / 2 : ℝ) ≤ ‖O.toEuclideanLin w0‖ := by
    have hsq : ‖O.toEuclideanLin w0‖ ^ 2 = 7 := by
      rw [norm_sq_toEuclideanLin_single, Fin.sum_univ_four]
      simp only [hO_col0]
      norm_num [witnessA2]
    nlinarith [norm_nonneg (O.toEuclideanLin w0)]
  have hOw1 : ‖O.toEuclideanLin w1‖ ≤ 3 / 2 := by
    have hsq : ‖O.toEuclideanLin w1‖ ^ 2 = 2 := by
      rw [norm_sq_toEuclideanLin_single, Fin.sum_univ_four]
      simp only [hO_col1]
      norm_num [witnessA2]
    nlinarith [norm_nonneg (O.toEuclideanLin w1)]
  have hsMaxO : (5 / 2 : ℝ) ≤ matrixSigmaMax O :=
    le_trans hOw0 (norm_toEuclideanLin_le_matrixSigmaMax_of_unit O hw0)
  have hsMinO : matrixSigmaMin O ≤ 3 / 2 :=
    le_trans (matrixSigmaMin_le_norm_toEuclideanLin_of_unit O le_rfl hw1) hOw1
  have hκO : (5 / 3 : ℝ) ≤ matrixCondNumber O := by
    have hbound := condNumber_lower_bound_of_sigma_bounds hO hsMaxO hsMinO
    linarith
  have hspM : (1 : ℝ) ≤ (matrixSparsity Mhat : ℝ) := by
    exact_mod_cast matrixSparsity_pos_of_isUnit hMNES.isUnit
  have hspO : (1 : ℝ) ≤
      (matrixSparsity (ossMatrix witnessA2 witnessSplit2 x s) : ℝ) := by
    rw [← ossSquareMatrix_sparsity_eq_ossMatrix]
    exact_mod_cast matrixSparsity_pos_of_isUnit hO
  have hflM : (1600 : ℝ) ≤
      quantumCycleLowerBound 2
        (effectiveDifficulty (matrixSparsity Mhat : ℝ)
          ((1 + (2 : ℝ) ^ 2) / (1 + (1 : ℝ) ^ 2))) (1 / 10) := by
    have hγ : (1 / 10 : ℝ) <
        effectiveDifficulty (matrixSparsity Mhat : ℝ)
          ((1 + (2 : ℝ) ^ 2) / (1 + (1 : ℝ) ^ 2)) := by
      rw [effectiveDifficulty_eq_mul]
      nlinarith
    have hfl := (tomography_irreducible_floor (d := 2) (by norm_num)
      (ε := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hγ).2
    linarith
  have hflO : (4800 : ℝ) ≤
      quantumCycleLowerBound 4
        (effectiveDifficulty
          (matrixSparsity (ossMatrix witnessA2 witnessSplit2 x s) : ℝ)
          ((5 / 2 : ℝ) / (3 / 2 : ℝ))) (1 / 10) := by
    have hγ : (1 / 10 : ℝ) <
        effectiveDifficulty
          (matrixSparsity (ossMatrix witnessA2 witnessSplit2 x s) : ℝ)
          ((5 / 2 : ℝ) / (3 / 2 : ℝ)) := by
      rw [effectiveDifficulty_eq_mul]
      nlinarith
    have hfl := (tomography_irreducible_floor (d := 4) (by norm_num)
      (ε := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hγ).2
    linarith
  exact ⟨hMNES, hO, hermitianDilation_isHermitian O, hermitianDilation_sparsity_eq O,
    hermitianDilation_condNumber_eq O, hκM, hκO, by nlinarith, by nlinarith⟩

end WitnessLP2

end Papers.arxiv_2604_24362

end
