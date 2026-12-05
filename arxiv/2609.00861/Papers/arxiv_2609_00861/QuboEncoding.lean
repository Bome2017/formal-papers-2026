module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Analysis.Normed.Group.Real

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Binary Encoding, QUBO Reduction, and Exact Discrete Penalty Separation

Formalization of Section 3.1 (Eqs. 25–27 and Problem 3) and Section 3.2 (Eq. 28) of Carmine
Giordano, *Low-Thrust Trajectory Optimization with Quantum Computing and Sequential Convex
Programming* (`arXiv:2609.00861`), built directly on `UnitCommitment.IsBinaryVec`,
`Optimization.Qubo.binaryAncillaVal`, `Optimization.Qubo.binaryAncillaOfNat`,
`Optimization.Qubo.quboObj`, `Optimization.Qubo.IsQUBOMinSol`,
`Optimization.Qubo.exists_isQUBOMinSol`, and `Optimization.Qubo.isSlackEquality_of_penalized_le`.

## Main declarations

- **Fixed-point encoding (Eq. 25)**: `fixedPointStep`, `fixedPointStep_nonneg`,
  `fixedPointStep_pos`, `fixedPointDecode`, `fixedPointDecode_zero`, `fixedPointDecode_one`,
  `fixedPointDecode_mem_Icc`, `fixedPointDecode_binaryAncillaOfNat`,
  `exists_isBinaryVec_fixedPointDecode_eq`, `exists_lt_two_pow_binaryAncillaVal_eq`,
  `fixedPointDecode_grid_separation`, `exists_isBinaryVec_abs_sub_fixedPointDecode_le`.
- **Vector matrix encoding (Eqs. 26–27)**: `encodingMatrix`, `vecFixedPointDecode`,
  `vecFixedPointDecode_eq_fixedPointDecode`, `vecFixedPointDecode_zero`,
  `vecFixedPointDecode_one`, `vecFixedPointDecode_mem_Icc`,
  `exists_isBinaryVec_vecFixedPointDecode_eq`,
  `exists_isBinaryVec_abs_sub_vecFixedPointDecode_le`.
- **Problem 3 QUBO reduction**: `quadSubstMat`, `quadSubstMat_isSymm`, `quadSubstLin`,
  `quadSubstConst`, `quadSubst_eq`, `quboObj_affine_subst`, `absorbDiag`,
  `quboObj_absorbDiag_eq`, `isQUBOMinSol_absorbDiag_iff`,
  `isQUBOMinSol_absorbDiag_quadSubst_iff`, `exists_isQUBOMinSol_problem3`,
  `exists_isQUBOMinSol_fixedPoint_problem3`.
- **Exact penalty separation & witnesses (Eq. 28)**: `exists_min_nonzero_violation_gap`,
  `exact_penalty_separation`, `isGlobalBinaryMin_penalized_iff`,
  `isSlackEquality_and_min_of_penalized_le`, `penalty_threshold_sharp_witness`,
  `erratum_delta_wN_without_virtual_control_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00861`):
- Section 3.1, `\label{eq:binenc}`: `fixedPointStep`, `fixedPointDecode`, `fixedPointDecode_zero`,
  `fixedPointDecode_one`, `fixedPointDecode_mem_Icc`, `exists_isBinaryVec_fixedPointDecode_eq`,
  `fixedPointDecode_grid_separation`, `exists_isBinaryVec_abs_sub_fixedPointDecode_le`.
- Section 3.1, `\label{eq:ztos}`: `encodingMatrix`,
  `vecFixedPointDecode`, `vecFixedPointDecode_eq_fixedPointDecode`, `vecFixedPointDecode_mem_Icc`,
  `exists_isBinaryVec_vecFixedPointDecode_eq`, `exists_isBinaryVec_abs_sub_vecFixedPointDecode_le`.
- Section 3.1, Problem 3: `quadSubstMat`, `quadSubstLin`, `quadSubstConst`, `quadSubst_eq`,
  `quboObj_affine_subst`, `absorbDiag`, `quboObj_absorbDiag_eq`, `isQUBOMinSol_absorbDiag_iff`,
  `isQUBOMinSol_absorbDiag_quadSubst_iff`, `exists_isQUBOMinSol_problem3`,
  `exists_isQUBOMinSol_fixedPoint_problem3`.
- Section 3.2, `\label{tab:SCPpar}`: `exists_min_nonzero_violation_gap`,
  `exact_penalty_separation`, `isGlobalBinaryMin_penalized_iff`,
  `isSlackEquality_and_min_of_penalized_le`, `penalty_threshold_sharp_witness`,
  `erratum_delta_wN_without_virtual_control_witness`.

## Formalization Notes

- **Section 3.2, Eq. `\label{eq:rho}` (missing virtual-control contribution in penalty spread)**:
  The paper states that any $\rho > \Delta w_N / \delta^2$, where $\Delta w_N$ bounds only the
  mass-logarithm variation $-w_N$, guarantees that every global QUBO minimizer is feasible.
  However, the base objective entering Problem 2 is
  $J_0 = -w_N + \kappa^2 \|\boldsymbol{\nu}\|_2^2$ with $\kappa = 1000$.
  When every feasible discretized configuration requires $\boldsymbol{\nu} \neq \mathbf{0}$,
  bounding only $\Delta w_N$ omits the $\kappa^2 \|\boldsymbol{\nu}\|_2^2$ cost gap and permits
  an infeasible $\boldsymbol{\nu} = \mathbf{0}$ state to strictly beat all feasible states even
  when $\rho > \Delta w_N / \delta^2$ (`erratum_delta_wN_without_virtual_control_witness`). The
  repaired theorem `exact_penalty_separation` uses the full spread $\Delta J$ of $J_0$ together
  with $\rho \ge 0$.
- **Routine formalization notes**: Eq. `\label{eq:binenc}` requires $1 \le n_b$ so that
  $2^{n_b} - 1 > 0$; and the source alternates between $w_N$ and $z_N$ in notation.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2609_00861

/-! ### Fixed-point binary encoding (Section 3.1, Eq. 25) -/

section FixedPointEncoding

private lemma two_pow_sub_one_pos {nb : ℕ} (hnb : 1 ≤ nb) : (0 : ℝ) < (2 : ℝ) ^ nb - 1 := by
  have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ nb := pow_le_pow_right₀ (by norm_num) hnb
  linarith

/-- Fixed-point quantization step `Δ = (yMax - yMin) / (2^nb - 1)` from Eq. (25). -/
noncomputable def fixedPointStep (yMin yMax : ℝ) (nb : ℕ) : ℝ :=
  (yMax - yMin) / ((2 : ℝ) ^ nb - 1)
lemma fixedPointStep_def (yMin yMax : ℝ) (nb : ℕ) :
    fixedPointStep yMin yMax nb = (yMax - yMin) / ((2 : ℝ) ^ nb - 1) := rfl
@[simp, grind =] lemma fixedPointStep_apply (yMin yMax : ℝ) (nb : ℕ) :
    fixedPointStep yMin yMax nb = (yMax - yMin) / ((2 : ℝ) ^ nb - 1) := rfl

/-- When `1 ≤ nb` and `yMin ≤ yMax`, `fixedPointStep yMin yMax nb` is nonnegative. -/
theorem fixedPointStep_nonneg {yMin yMax : ℝ} {nb : ℕ} (hnb : 1 ≤ nb) (hy : yMin ≤ yMax) :
    0 ≤ fixedPointStep yMin yMax nb :=
  div_nonneg (sub_nonneg.mpr hy) (two_pow_sub_one_pos hnb).le

/-- When `1 ≤ nb` and `yMin < yMax`, `fixedPointStep yMin yMax nb` is strictly positive. -/
theorem fixedPointStep_pos {yMin yMax : ℝ} {nb : ℕ} (hnb : 1 ≤ nb) (hy : yMin < yMax) :
    0 < fixedPointStep yMin yMax nb :=
  div_pos (sub_pos.mpr hy) (two_pow_sub_one_pos hnb)

/-- Scalar fixed-point binary decoding map from Eq. (25):
`yMin + fixedPointStep yMin yMax nb * Optimization.Qubo.binaryAncillaVal z`. -/
noncomputable def fixedPointDecode (yMin yMax : ℝ) (nb : ℕ) (z : Fin nb → ℝ) : ℝ :=
  yMin + fixedPointStep yMin yMax nb * Optimization.Qubo.binaryAncillaVal z
lemma fixedPointDecode_def (yMin yMax : ℝ) (nb : ℕ) (z : Fin nb → ℝ) :
    fixedPointDecode yMin yMax nb z =
      yMin + fixedPointStep yMin yMax nb * Optimization.Qubo.binaryAncillaVal z := rfl
@[simp, grind =] lemma fixedPointDecode_apply (yMin yMax : ℝ) (nb : ℕ) (z : Fin nb → ℝ) :
    fixedPointDecode yMin yMax nb z =
      yMin + fixedPointStep yMin yMax nb * Optimization.Qubo.binaryAncillaVal z := rfl

/-- The all-zeros `nb`-bit vector decodes to the lower bound `yMin`. -/
theorem fixedPointDecode_zero (yMin yMax : ℝ) (nb : ℕ) :
    fixedPointDecode yMin yMax nb 0 = yMin := by
  rw [fixedPointDecode_def, Optimization.Qubo.binaryAncillaVal_zero, mul_zero, add_zero]

/-- For `1 ≤ nb`, the all-ones `nb`-bit vector decodes to the upper bound `yMax`. -/
theorem fixedPointDecode_one (yMin yMax : ℝ) {nb : ℕ} (hnb : 1 ≤ nb) :
    fixedPointDecode yMin yMax nb 1 = yMax := by
  rw [fixedPointDecode_def, Optimization.Qubo.binaryAncillaVal_one, fixedPointStep_def,
    div_mul_cancel₀ _ (two_pow_sub_one_pos hnb).ne']
  ring

/-- For `1 ≤ nb` and `yMin ≤ yMax`, any binary vector `z` decodes into `[yMin, yMax]`. -/
theorem fixedPointDecode_mem_Icc {yMin yMax : ℝ} {nb : ℕ} {z : Fin nb → ℝ}
    (hnb : 1 ≤ nb) (hy : yMin ≤ yMax) (hz : UnitCommitment.IsBinaryVec z) :
    fixedPointDecode yMin yMax nb z ∈ Set.Icc yMin yMax := by
  have hstep : 0 ≤ fixedPointStep yMin yMax nb := fixedPointStep_nonneg hnb hy
  have hval_nonneg : 0 ≤ Optimization.Qubo.binaryAncillaVal z :=
    Optimization.Qubo.binaryAncillaVal_nonneg fun k ↦ hz.nonneg k
  have hval_le : Optimization.Qubo.binaryAncillaVal z ≤ (2 : ℝ) ^ nb - 1 :=
    Optimization.Qubo.binaryAncillaVal_le fun k ↦ hz.le_one k
  refine ⟨by rw [fixedPointDecode_def]; linarith [mul_nonneg hstep hval_nonneg], ?_⟩
  have hmul_le : fixedPointStep yMin yMax nb * Optimization.Qubo.binaryAncillaVal z ≤
      fixedPointStep yMin yMax nb * ((2 : ℝ) ^ nb - 1) := by gcongr
  have hmax : fixedPointStep yMin yMax nb * ((2 : ℝ) ^ nb - 1) = yMax - yMin := by
    rw [fixedPointStep_def, div_mul_cancel₀ _ (two_pow_sub_one_pos hnb).ne']
  rw [fixedPointDecode_def]; linarith

/-- When `k < 2^nb`, `binaryAncillaOfNat nb k` decodes to `yMin + fixedPointStep * k`. -/
theorem fixedPointDecode_binaryAncillaOfNat (yMin yMax : ℝ) {nb k : ℕ} (hk : k < 2 ^ nb) :
    fixedPointDecode yMin yMax nb (Optimization.Qubo.binaryAncillaOfNat nb k) =
      yMin + fixedPointStep yMin yMax nb * (k : ℝ) := by
  rw [fixedPointDecode_def, Optimization.Qubo.binaryAncillaVal_binaryAncillaOfNat hk]

/-- Every integer grid index `k < 2^nb` is attained by a binary vector under
`fixedPointDecode`. -/
theorem exists_isBinaryVec_fixedPointDecode_eq (yMin yMax : ℝ) {nb k : ℕ} (hk : k < 2 ^ nb) :
    ∃ z : Fin nb → ℝ, UnitCommitment.IsBinaryVec z ∧
      fixedPointDecode yMin yMax nb z = yMin + fixedPointStep yMin yMax nb * (k : ℝ) := by
  obtain ⟨z, hz, hval⟩ := Optimization.Qubo.exists_isBinaryVec_binaryAncillaVal_eq_iff.mpr hk
  exact ⟨z, hz, by rw [fixedPointDecode_def, hval]⟩

/-- Every `nb`-bit binary vector `z` has `binaryAncillaVal z` equal to some `k < 2^nb`. -/
theorem exists_lt_two_pow_binaryAncillaVal_eq {nb : ℕ} {z : Fin nb → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) :
    ∃ k : ℕ, k < 2 ^ nb ∧ Optimization.Qubo.binaryAncillaVal z = (k : ℝ) := by
  let bitNat : Fin nb → ℕ := fun i ↦ if z i = 1 then 1 else 0
  let k : ℕ := ∑ i : Fin nb, 2 ^ (i : ℕ) * bitNat i
  have hval : Optimization.Qubo.binaryAncillaVal z = (k : ℝ) := by
    rw [Optimization.Qubo.binaryAncillaVal_def]
    simp only [k, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (UnitCommitment.isBinaryVec_iff z).mp hz i with h0 | h1 <;>
      [simp [bitNat, h0]; simp [bitNat, h1]]
  have hle : (k : ℝ) ≤ (2 : ℝ) ^ nb - 1 :=
    hval ▸ Optimization.Qubo.binaryAncillaVal_le fun i ↦ hz.le_one i
  exact ⟨k, by exact_mod_cast (by linarith : (k : ℝ) < (2 : ℝ) ^ nb), hval⟩

/-- **Quantization Grid Separation**: when `1 ≤ nb` and `yMin ≤ yMax`, any two binary vectors
decoding to distinct values are separated by at least `fixedPointStep yMin yMax nb`. -/
theorem fixedPointDecode_grid_separation {yMin yMax : ℝ} {nb : ℕ} {z₁ z₂ : Fin nb → ℝ}
    (hnb : 1 ≤ nb) (hy : yMin ≤ yMax)
    (hz₁ : UnitCommitment.IsBinaryVec z₁) (hz₂ : UnitCommitment.IsBinaryVec z₂)
    (hne : fixedPointDecode yMin yMax nb z₁ ≠ fixedPointDecode yMin yMax nb z₂) :
    fixedPointStep yMin yMax nb ≤
      |fixedPointDecode yMin yMax nb z₁ - fixedPointDecode yMin yMax nb z₂| := by
  obtain ⟨k₁, _, hk₁⟩ := exists_lt_two_pow_binaryAncillaVal_eq hz₁
  obtain ⟨k₂, _, hk₂⟩ := exists_lt_two_pow_binaryAncillaVal_eq hz₂
  have hk_ne : k₁ ≠ k₂ := fun heq ↦
    hne (by rw [fixedPointDecode_def, fixedPointDecode_def, hk₁, hk₂, heq])
  have hnat_sep : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hstep : 0 ≤ fixedPointStep yMin yMax nb := fixedPointStep_nonneg hnb hy
  have hdiff : fixedPointDecode yMin yMax nb z₁ - fixedPointDecode yMin yMax nb z₂ =
      fixedPointStep yMin yMax nb * ((k₁ : ℝ) - (k₂ : ℝ)) := by
    rw [fixedPointDecode_def, fixedPointDecode_def, hk₁, hk₂]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hstep]
  simpa using mul_le_mul_of_nonneg_left hnat_sep hstep

/-- **Quantization Error Bound**: when `1 ≤ nb`, every point `y ∈ [yMin, yMax]` lies within
`fixedPointStep yMin yMax nb / 2` of some binary-encoded grid point. -/
theorem exists_isBinaryVec_abs_sub_fixedPointDecode_le {yMin yMax y : ℝ} {nb : ℕ}
    (hnb : 1 ≤ nb) (hy : y ∈ Set.Icc yMin yMax) :
    ∃ z : Fin nb → ℝ, UnitCommitment.IsBinaryVec z ∧
      |y - fixedPointDecode yMin yMax nb z| ≤ fixedPointStep yMin yMax nb / 2 := by
  have hy_ord : yMin ≤ yMax := hy.1.trans hy.2
  rcases eq_or_lt_of_le hy_ord with hEq | hLt
  · refine ⟨0, UnitCommitment.isBinaryVec_zero, ?_⟩
    rw [le_antisymm (hEq ▸ hy.2) hy.1, fixedPointDecode_zero, sub_self, abs_zero]
    exact div_nonneg (fixedPointStep_nonneg hnb hy_ord) (by norm_num)
  · have hstep_pos : 0 < fixedPointStep yMin yMax nb := fixedPointStep_pos hnb hLt
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · refine ⟨1, UnitCommitment.isBinaryVec_one, ?_⟩
      rw [fixedPointDecode_one yMin y hnb, sub_self, abs_zero]; linarith
    · set Δ : ℝ := fixedPointStep yMin yMax nb
      set N : ℕ := 2 ^ nb - 1
      have hpow_ge : 1 < 2 ^ nb :=
        lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hnb)
      have hN_cast : (N : ℝ) = (2 : ℝ) ^ nb - 1 := by simp [N, Nat.cast_sub (Nat.le_of_lt hpow_ge)]
      have hΔ_mul : Δ * (N : ℝ) = yMax - yMin := by
        rw [hN_cast]; exact div_mul_cancel₀ _ (two_pow_sub_one_pos hnb).ne'
      let t : ℝ := (y - yMin) / Δ
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hstep_pos.le
      have ht_lt_N : t < (N : ℝ) := by rw [div_lt_iff₀ hstep_pos, mul_comm, hΔ_mul]; linarith
      let k : ℕ := Nat.floor t
      have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt_succ : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
      have hk_lt_N : k < N := by exact_mod_cast lt_of_le_of_lt hk_le ht_lt_N
      have hy_eq : y - yMin = Δ * t := (mul_div_cancel₀ _ hstep_pos.ne').symm
      by_cases hhalf : t - (k : ℝ) ≤ 1 / 2
      · obtain ⟨z, hz, hdec⟩ :=
          exists_isBinaryVec_fixedPointDecode_eq yMin yMax (lt_of_lt_of_le hk_lt_N (Nat.sub_le _ 1))
        refine ⟨z, hz, ?_⟩
        rw [hdec, show y - (yMin + Δ * (k : ℝ)) = Δ * (t - (k : ℝ)) by linarith,
          abs_mul, abs_of_pos hstep_pos, abs_of_nonneg (sub_nonneg.mpr hk_le)]
        linarith [mul_le_mul_of_nonneg_left hhalf hstep_pos.le]
      · push Not at hhalf
        obtain ⟨z, hz, hdec⟩ :=
          exists_isBinaryVec_fixedPointDecode_eq yMin yMax (by omega : k + 1 < 2 ^ nb)
        refine ⟨z, hz, ?_⟩
        have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hdec, show y - (yMin + Δ * ((k + 1 : ℕ) : ℝ)) = -(Δ * ((k : ℝ) + 1 - t)) by
          rw [hk1_cast]; linarith, abs_neg, abs_mul, abs_of_pos hstep_pos,
          abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) + 1 - t)]
        linarith [mul_le_mul_of_nonneg_left (by linarith : (k : ℝ) + 1 - t ≤ 1 / 2) hstep_pos.le]

end FixedPointEncoding

/-! ### Vector matrix encoding (Section 3.1, Eqs. 26–27) -/

section VectorMatrixEncoding

/-- Block-diagonal fixed-point encoding matrix `D` from Eq. (27) mapping binary vectors
`z : Fin m × Fin nb → ℝ` to coordinatewise binary-weighted offsets over `[yMin i, yMax i]`. -/
noncomputable def encodingMatrix {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ) :
    Matrix (Fin m) (Fin m × Fin nb) ℝ :=
  Matrix.of fun i p ↦
    if i = p.1 then fixedPointStep (yMin i) (yMax i) nb * (2 : ℝ) ^ (p.2 : ℕ) else 0
lemma encodingMatrix_def {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ) :
    encodingMatrix yMin yMax nb = Matrix.of fun i p ↦
      if i = p.1 then fixedPointStep (yMin i) (yMax i) nb * (2 : ℝ) ^ (p.2 : ℕ) else 0 := rfl
@[simp, grind =] lemma encodingMatrix_apply {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ)
    (i : Fin m) (p : Fin m × Fin nb) :
    encodingMatrix yMin yMax nb i p =
      if i = p.1 then fixedPointStep (yMin i) (yMax i) nb * (2 : ℝ) ^ (p.2 : ℕ) else 0 := rfl

/-- Decoded continuous decision vector `yMin + encodingMatrix yMin yMax nb *ᵥ z` from Eq. (26). -/
noncomputable def vecFixedPointDecode {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ)
    (z : Fin m × Fin nb → ℝ) : Fin m → ℝ :=
  yMin + encodingMatrix yMin yMax nb *ᵥ z
lemma vecFixedPointDecode_def {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ)
    (z : Fin m × Fin nb → ℝ) :
    vecFixedPointDecode yMin yMax nb z = yMin + encodingMatrix yMin yMax nb *ᵥ z := rfl
@[simp, grind =] lemma vecFixedPointDecode_apply {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ)
    (z : Fin m × Fin nb → ℝ) (i : Fin m) :
    vecFixedPointDecode yMin yMax nb z i = yMin i + (encodingMatrix yMin yMax nb *ᵥ z) i := rfl

/-- Coordinate `i` of `vecFixedPointDecode yMin yMax nb z` agrees with
`fixedPointDecode (yMin i) (yMax i) nb (fun k ↦ z (i, k))`. -/
theorem vecFixedPointDecode_eq_fixedPointDecode {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ)
    (z : Fin m × Fin nb → ℝ) (i : Fin m) :
    vecFixedPointDecode yMin yMax nb z i =
      fixedPointDecode (yMin i) (yMax i) nb (fun k ↦ z (i, k)) := by
  rw [vecFixedPointDecode_apply, fixedPointDecode_def, Optimization.Qubo.binaryAncillaVal_def]
  congr 1
  simp only [Matrix.mulVec, dotProduct, encodingMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [ite_true]; ring
  · intro j _ hji; exact Finset.sum_eq_zero fun k _ ↦ by simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The all-zeros binary vector decodes to `yMin`. -/
theorem vecFixedPointDecode_zero {m : ℕ} (yMin yMax : Fin m → ℝ) (nb : ℕ) :
    vecFixedPointDecode yMin yMax nb 0 = yMin := by
  ext i; rw [vecFixedPointDecode_eq_fixedPointDecode]; exact fixedPointDecode_zero _ _ _

/-- For `1 ≤ nb`, the all-ones binary vector decodes to `yMax`. -/
theorem vecFixedPointDecode_one {m : ℕ} (yMin yMax : Fin m → ℝ) {nb : ℕ} (hnb : 1 ≤ nb) :
    vecFixedPointDecode yMin yMax nb 1 = yMax := by
  ext i; rw [vecFixedPointDecode_eq_fixedPointDecode]; exact fixedPointDecode_one _ _ hnb

/-- For `1 ≤ nb` and `yMin i ≤ yMax i` for all `i`, every binary vector `z` decodes into
`∏ i, [yMin i, yMax i]`. -/
theorem vecFixedPointDecode_mem_Icc {m : ℕ} {yMin yMax : Fin m → ℝ} {nb : ℕ}
    {z : Fin m × Fin nb → ℝ} (hnb : 1 ≤ nb) (hy : ∀ i, yMin i ≤ yMax i)
    (hz : UnitCommitment.IsBinaryVec z) (i : Fin m) :
    vecFixedPointDecode yMin yMax nb z i ∈ Set.Icc (yMin i) (yMax i) := by
  rw [vecFixedPointDecode_eq_fixedPointDecode]
  have hzi : UnitCommitment.IsBinaryVec (fun k ↦ z (i, k)) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun k ↦ (UnitCommitment.isBinaryVec_iff z).mp hz (i, k)
  exact fixedPointDecode_mem_Icc hnb (hy i) hzi

/-- Every multi-index tuple `k : Fin m → ℕ` with `k i < 2^nb` is decoded coordinatewise by a
binary vector `z : Fin m × Fin nb → ℝ`. -/
theorem exists_isBinaryVec_vecFixedPointDecode_eq {m nb : ℕ} (yMin yMax : Fin m → ℝ)
    {k : Fin m → ℕ} (hk : ∀ i, k i < 2 ^ nb) :
    ∃ z : Fin m × Fin nb → ℝ, UnitCommitment.IsBinaryVec z ∧
      ∀ i, vecFixedPointDecode yMin yMax nb z i =
        yMin i + fixedPointStep (yMin i) (yMax i) nb * (k i : ℝ) := by
  refine ⟨fun p ↦ Optimization.Qubo.binaryAncillaOfNat nb (k p.1) p.2, ?_, fun i ↦ ?_⟩
  · exact (UnitCommitment.isBinaryVec_iff _).mpr fun p ↦
      (UnitCommitment.isBinaryVec_iff _).mp
        (Optimization.Qubo.isBinaryVec_binaryAncillaOfNat nb (k p.1)) p.2
  · have heta : (fun j : Fin nb ↦ Optimization.Qubo.binaryAncillaOfNat nb (k i) j) =
        Optimization.Qubo.binaryAncillaOfNat nb (k i) := funext fun _ ↦ rfl
    rw [vecFixedPointDecode_eq_fixedPointDecode, heta]
    exact fixedPointDecode_binaryAncillaOfNat (yMin i) (yMax i) (hk i)

/-- **Vector Quantization Error Bound**: when `1 ≤ nb`, every point `y` in `∏ i, [yMin i, yMax i]`
lies within `fixedPointStep (yMin i) (yMax i) nb / 2` in each coordinate `i` of some
binary-encoded vector `vecFixedPointDecode yMin yMax nb z`. -/
theorem exists_isBinaryVec_abs_sub_vecFixedPointDecode_le {m nb : ℕ}
    {yMin yMax y : Fin m → ℝ} (hnb : 1 ≤ nb) (hy : ∀ i, y i ∈ Set.Icc (yMin i) (yMax i)) :
    ∃ z : Fin m × Fin nb → ℝ, UnitCommitment.IsBinaryVec z ∧
      ∀ i, |y i - vecFixedPointDecode yMin yMax nb z i| ≤
        fixedPointStep (yMin i) (yMax i) nb / 2 := by
  classical
  choose zCoord hzCoord using fun i : Fin m ↦
    exists_isBinaryVec_abs_sub_fixedPointDecode_le hnb (hy i)
  refine ⟨fun p ↦ zCoord p.1 p.2, ?_, fun i ↦ ?_⟩
  · exact (UnitCommitment.isBinaryVec_iff _).mpr fun p ↦
      (UnitCommitment.isBinaryVec_iff _).mp (hzCoord p.1).1 p.2
  · rw [vecFixedPointDecode_eq_fixedPointDecode]
    exact (hzCoord i).2

end VectorMatrixEncoding

/-! ### Affine quadratic substitution and diagonal linear absorption (Problem 3) -/

section Problem3Reduction

variable {α ι : Type*}

/-- Pulled-back quadratic matrix `Dᵀ Q D` obtained by substituting `y = y0 + D *ᵥ z`. -/
def quadSubstMat [Fintype α] (D : Matrix α ι ℝ) (Q : Matrix α α ℝ) : Matrix ι ι ℝ :=
  Dᵀ * Q * D
lemma quadSubstMat_def [Fintype α] (D : Matrix α ι ℝ) (Q : Matrix α α ℝ) :
    quadSubstMat D Q = Dᵀ * Q * D := rfl
@[simp, grind =] lemma quadSubstMat_apply [Fintype α] (D : Matrix α ι ℝ) (Q : Matrix α α ℝ)
    (i j : ι) : quadSubstMat D Q i j = (Dᵀ * Q * D) i j := rfl

/-- Affine substitution preserves symmetry: if `Q` is symmetric, then `quadSubstMat D Q` is
symmetric. -/
theorem quadSubstMat_isSymm [Fintype α] (D : Matrix α ι ℝ) {Q : Matrix α α ℝ}
    (hQ : Q.IsSymm) : (quadSubstMat D Q).IsSymm := by
  rw [Matrix.IsSymm, quadSubstMat_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

/-- Pulled-back linear vector `Dᵀ *ᵥ ((Q + Qᵀ) *ᵥ y0 + q)` from `y = y0 + D *ᵥ z`. -/
def quadSubstLin [Fintype α] (y0 : α → ℝ) (D : Matrix α ι ℝ) (Q : Matrix α α ℝ) (q : α → ℝ) :
    ι → ℝ :=
  Dᵀ *ᵥ ((Q + Qᵀ) *ᵥ y0 + q)
lemma quadSubstLin_def [Fintype α] (y0 : α → ℝ) (D : Matrix α ι ℝ) (Q : Matrix α α ℝ)
    (q : α → ℝ) : quadSubstLin y0 D Q q = Dᵀ *ᵥ ((Q + Qᵀ) *ᵥ y0 + q) := rfl
@[simp, grind =] lemma quadSubstLin_apply [Fintype α] (y0 : α → ℝ) (D : Matrix α ι ℝ)
    (Q : Matrix α α ℝ) (q : α → ℝ) (i : ι) :
    quadSubstLin y0 D Q q i = (Dᵀ *ᵥ ((Q + Qᵀ) *ᵥ y0 + q)) i := rfl

/-- Pulled-back constant offset `y0 ⬝ᵥ (Q *ᵥ y0) + q ⬝ᵥ y0 + c` from `y = y0 + D *ᵥ z`. -/
def quadSubstConst [Fintype α] (y0 : α → ℝ) (Q : Matrix α α ℝ) (q : α → ℝ) (c : ℝ) : ℝ :=
  y0 ⬝ᵥ (Q *ᵥ y0) + q ⬝ᵥ y0 + c
lemma quadSubstConst_def [Fintype α] (y0 : α → ℝ) (Q : Matrix α α ℝ) (q : α → ℝ) (c : ℝ) :
    quadSubstConst y0 Q q c = y0 ⬝ᵥ (Q *ᵥ y0) + q ⬝ᵥ y0 + c := rfl
@[simp, grind =] lemma quadSubstConst_apply [Fintype α] (y0 : α → ℝ) (Q : Matrix α α ℝ)
    (q : α → ℝ) (c : ℝ) : quadSubstConst y0 Q q c = y0 ⬝ᵥ (Q *ᵥ y0) + q ⬝ᵥ y0 + c := rfl

private lemma mulVec_dotProduct_eq [Fintype α] [Fintype ι] (D : Matrix α ι ℝ) (z : ι → ℝ)
    (w : α → ℝ) : (D *ᵥ z) ⬝ᵥ w = (Dᵀ *ᵥ w) ⬝ᵥ z := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- **Affine Quadratic Substitution Identity**: substituting `y = y0 + D *ᵥ z` into
`y ⬝ᵥ (Q *ᵥ y) + q ⬝ᵥ y + c` yields the exact pulled-back quadratic form in `z`. -/
theorem quadSubst_eq [Fintype α] [Fintype ι] (y0 q : α → ℝ) (D : Matrix α ι ℝ)
    (Q : Matrix α α ℝ) (c : ℝ) (z : ι → ℝ) :
    (y0 + D *ᵥ z) ⬝ᵥ (Q *ᵥ (y0 + D *ᵥ z)) + q ⬝ᵥ (y0 + D *ᵥ z) + c =
      z ⬝ᵥ (quadSubstMat D Q *ᵥ z) + quadSubstLin y0 D Q q ⬝ᵥ z +
        quadSubstConst y0 Q q c := by
  have h1 : (D *ᵥ z) ⬝ᵥ (Q *ᵥ (D *ᵥ z)) = z ⬝ᵥ (quadSubstMat D Q *ᵥ z) := by
    rw [mulVec_dotProduct_eq, dotProduct_comm, quadSubstMat_def,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h2 : y0 ⬝ᵥ (Q *ᵥ (D *ᵥ z)) = (Dᵀ *ᵥ (Qᵀ *ᵥ y0)) ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have h3 : (D *ᵥ z) ⬝ᵥ (Q *ᵥ y0) = (Dᵀ *ᵥ (Q *ᵥ y0)) ⬝ᵥ z := mulVec_dotProduct_eq D z (Q *ᵥ y0)
  have h4 : q ⬝ᵥ (D *ᵥ z) = (Dᵀ *ᵥ q) ⬝ᵥ z := by
    rw [dotProduct_comm q, mulVec_dotProduct_eq]
  have hlin : quadSubstLin y0 D Q q = Dᵀ *ᵥ (Q *ᵥ y0) + Dᵀ *ᵥ (Qᵀ *ᵥ y0) + Dᵀ *ᵥ q := by
    rw [quadSubstLin_def, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    hlin, add_dotProduct, add_dotProduct, h1, h2, h3, h4, quadSubstConst_def]
  ring

/-- `Optimization.Qubo.quboObj` bridge for `quadSubst_eq`. -/
theorem quboObj_affine_subst [Fintype α] [Fintype ι] (y0 q : α → ℝ) (D : Matrix α ι ℝ)
    (Q : Matrix α α ℝ) (c : ℝ) (z : ι → ℝ) :
    Optimization.Qubo.quboObj Q q c (y0 + D *ᵥ z) =
      Optimization.Qubo.quboObj (quadSubstMat D Q) (quadSubstLin y0 D Q q)
        (quadSubstConst y0 Q q c) z := by
  rw [Optimization.Qubo.quboObj_apply, Optimization.Qubo.quboObj_apply]
  exact quadSubst_eq y0 q D Q c z

/-- Purely quadratic QUBO matrix `Q̃ = Qhat + diag(qhat)` absorbing linear coefficients onto the
diagonal (Problem 3, line 357). -/
def absorbDiag [DecidableEq ι] (Qhat : Matrix ι ι ℝ) (qhat : ι → ℝ) : Matrix ι ι ℝ :=
  Qhat + Matrix.diagonal qhat
lemma absorbDiag_def [DecidableEq ι] (Qhat : Matrix ι ι ℝ) (qhat : ι → ℝ) :
    absorbDiag Qhat qhat = Qhat + Matrix.diagonal qhat := rfl
@[simp, grind =] lemma absorbDiag_apply [DecidableEq ι] (Qhat : Matrix ι ι ℝ) (qhat : ι → ℝ)
    (i j : ι) : absorbDiag Qhat qhat i j = (Qhat + Matrix.diagonal qhat) i j := rfl

/-- On every binary vector `z ∈ {0, 1}^ι` (where `z i ^ 2 = z i`), absorbing `qhat` into the
diagonal preserves `Optimization.Qubo.quboObj`. -/
theorem quboObj_absorbDiag_eq [DecidableEq ι] [Fintype ι]
    (Qhat : Matrix ι ι ℝ) (qhat : ι → ℝ) (c : ℝ) {z : ι → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) :
    Optimization.Qubo.quboObj (absorbDiag Qhat qhat) 0 c z =
      Optimization.Qubo.quboObj Qhat qhat c z := by
  rw [Optimization.Qubo.quboObj_apply, Optimization.Qubo.quboObj_apply, absorbDiag_def,
    Matrix.add_mulVec, dotProduct_add, zero_dotProduct, add_zero]
  have hdiag : z ⬝ᵥ (Matrix.diagonal qhat *ᵥ z) = qhat ⬝ᵥ z := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      z i * (qhat i * z i) = qhat i * (z i ^ 2) := by ring
      _ = qhat i * z i := by rw [hz.sq_eq i]
  rw [hdiag]

/-- Dropping the constant term `c` and absorbing `qhat` into the diagonal yields an equivalent
`Optimization.Qubo.IsQUBOMinSol` problem (Problem 3). -/
theorem isQUBOMinSol_absorbDiag_iff [DecidableEq ι] [Fintype ι]
    (Qhat : Matrix ι ι ℝ) (qhat : ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (absorbDiag Qhat qhat) 0 0 z ↔
      Optimization.Qubo.IsQUBOMinSol Qhat qhat c z := by
  rw [Optimization.Qubo.isQUBOMinSol_iff, Optimization.Qubo.isQUBOMinSol_iff]
  refine and_congr_right fun hz ↦ forall₂_congr fun z' hz' ↦ ?_
  rw [quboObj_absorbDiag_eq Qhat qhat 0 hz, quboObj_absorbDiag_eq Qhat qhat 0 hz',
    Optimization.Qubo.quboObj_apply, Optimization.Qubo.quboObj_apply,
    Optimization.Qubo.quboObj_apply, Optimization.Qubo.quboObj_apply]
  constructor <;> intro h <;> linarith

/-- Equivalence between Problem 3 QUBO minimizers of
`absorbDiag (quadSubstMat D Q) (quadSubstLin y0 D Q q)` and binary minimizers of
`Optimization.Qubo.quboObj Q q c (y0 + D *ᵥ z)`. -/
theorem isQUBOMinSol_absorbDiag_quadSubst_iff [Fintype α] [Fintype ι] [DecidableEq ι]
    (y0 q : α → ℝ) (D : Matrix α ι ℝ) (Q : Matrix α α ℝ) (c : ℝ) (z : ι → ℝ) :
    Optimization.Qubo.IsQUBOMinSol
        (absorbDiag (quadSubstMat D Q) (quadSubstLin y0 D Q q)) 0 0 z ↔
      UnitCommitment.IsBinaryVec z ∧
        ∀ z', UnitCommitment.IsBinaryVec z' →
          Optimization.Qubo.quboObj Q q c (y0 + D *ᵥ z) ≤
            Optimization.Qubo.quboObj Q q c (y0 + D *ᵥ z') := by
  rw [isQUBOMinSol_absorbDiag_iff _ _ (quadSubstConst y0 Q q c),
    Optimization.Qubo.isQUBOMinSol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z' _ ↦ ?_
  rw [quboObj_affine_subst, quboObj_affine_subst]

/-- **Existence of Problem 3 QUBO Minimizers**: via `Optimization.Qubo.exists_isQUBOMinSol`, the
purely quadratic matrix `absorbDiag (quadSubstMat D Q) (quadSubstLin y0 D Q q)` admits a global
binary minimizer that minimizes `quboObj Q q c (y0 + D *ᵥ z)` over `{0, 1}^ι`. -/
theorem exists_isQUBOMinSol_problem3 [Fintype α] [Fintype ι] [DecidableEq ι]
    (y0 q : α → ℝ) (D : Matrix α ι ℝ) (Q : Matrix α α ℝ) (c : ℝ) :
    ∃ z : ι → ℝ,
      Optimization.Qubo.IsQUBOMinSol
        (absorbDiag (quadSubstMat D Q) (quadSubstLin y0 D Q q)) 0 0 z ∧
      UnitCommitment.IsBinaryVec z ∧
      ∀ z', UnitCommitment.IsBinaryVec z' →
        Optimization.Qubo.quboObj Q q c (y0 + D *ᵥ z) ≤
          Optimization.Qubo.quboObj Q q c (y0 + D *ᵥ z') := by
  obtain ⟨z, hz⟩ := Optimization.Qubo.exists_isQUBOMinSol
    (absorbDiag (quadSubstMat D Q) (quadSubstLin y0 D Q q)) 0 0
  have hopt := (isQUBOMinSol_absorbDiag_quadSubst_iff y0 q D Q c z).mp hz
  exact ⟨z, hz, hopt.1, hopt.2⟩

/-- Combined fixed-point and Problem 3 existence theorem: for `1 ≤ nb` and `yMin i ≤ yMax i`,
there exists a binary QUBO minimizer `z` whose decoded decision vector
`vecFixedPointDecode yMin yMax nb z` lies in `∏ i, [yMin i, yMax i]` and minimizes the continuous
quadratic cost over the encoded binary grid. -/
theorem exists_isQUBOMinSol_fixedPoint_problem3 {m nb : ℕ} (hnb : 1 ≤ nb)
    {yMin yMax : Fin m → ℝ} (hy : ∀ i, yMin i ≤ yMax i)
    (q : Fin m → ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    ∃ z : Fin m × Fin nb → ℝ,
      Optimization.Qubo.IsQUBOMinSol
        (absorbDiag (quadSubstMat (encodingMatrix yMin yMax nb) Q)
          (quadSubstLin yMin (encodingMatrix yMin yMax nb) Q q)) 0 0 z ∧
      UnitCommitment.IsBinaryVec z ∧
      (∀ i, vecFixedPointDecode yMin yMax nb z i ∈ Set.Icc (yMin i) (yMax i)) ∧
      ∀ z', UnitCommitment.IsBinaryVec z' →
        Optimization.Qubo.quboObj Q q c (vecFixedPointDecode yMin yMax nb z) ≤
          Optimization.Qubo.quboObj Q q c (vecFixedPointDecode yMin yMax nb z') := by
  obtain ⟨z, hz_qubo, hz_bin, hz_opt⟩ :=
    exists_isQUBOMinSol_problem3 yMin q (encodingMatrix yMin yMax nb) Q c
  refine ⟨z, hz_qubo, hz_bin, fun i ↦ vecFixedPointDecode_mem_Icc hnb hy hz_bin i, fun z' hz' ↦ ?_⟩
  simpa only [vecFixedPointDecode_def] using hz_opt z' hz'

end Problem3Reduction

/-! ### Exact discrete penalty separation and witnesses (Section 3.2, Eq. 28) -/

section ExactPenaltySeparation

/-- Over any finite binary grid `{z : ι → ℝ | UnitCommitment.IsBinaryVec z}`, if at least one
infeasible binary configuration exists (`V z ≠ 0`) and `V` is nonnegative on binary vectors, then
a strictly positive minimum nonzero violation gap `δ > 0` exists (attained at some infeasible binary
point) such that `δ ^ 2 ≤ V z` for all infeasible binary `z`. -/
theorem exists_min_nonzero_violation_gap {ι : Type*} [Finite ι] {V : (ι → ℝ) → ℝ}
    (hV_nonneg : ∀ z, UnitCommitment.IsBinaryVec z → 0 ≤ V z)
    (hInfeas : ∃ z, UnitCommitment.IsBinaryVec z ∧ V z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∃ z₀, UnitCommitment.IsBinaryVec z₀ ∧ V z₀ ≠ 0 ∧ V z₀ = δ ^ 2) ∧
      ∀ z, UnitCommitment.IsBinaryVec z → V z ≠ 0 → δ ^ 2 ≤ V z := by
  have hfin : {z : ι → ℝ | UnitCommitment.IsBinaryVec z ∧ V z ≠ 0}.Finite :=
    UnitCommitment.finite_isBinaryVec.subset fun _ hz ↦ hz.1
  obtain ⟨zInit, hzInit_bin, hzInit_ne⟩ := hInfeas
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr ⟨zInit, hzInit_bin, hzInit_ne⟩
  obtain ⟨z₀, hz₀_mem, hmin⟩ := Finset.exists_min_image hfin.toFinset V hne
  obtain ⟨hz₀_bin, hz₀_ne⟩ := hfin.mem_toFinset.mp hz₀_mem
  have hz₀_pos : 0 < V z₀ := lt_of_le_of_ne (hV_nonneg z₀ hz₀_bin) hz₀_ne.symm
  refine ⟨Real.sqrt (V z₀), Real.sqrt_pos.mpr hz₀_pos,
    ⟨z₀, hz₀_bin, hz₀_ne, (Real.sq_sqrt hz₀_pos.le).symm⟩, fun z hz_bin hz_ne ↦ ?_⟩
  rw [Real.sq_sqrt hz₀_pos.le]
  exact hmin z (hfin.mem_toFinset.mpr ⟨hz_bin, hz_ne⟩)

/-- **Exact Discrete Penalty Separation Theorem (Section 3.2, Eq. 28)**: given a feasible binary
point `zFeas`, a positive violation gap `δ > 0` (`V z ≥ δ^2` when `V z ≠ 0`), an objective
spread `ΔJ` (`J₀ z₁ - J₀ z₂ ≤ ΔJ` between feasible and infeasible binary points), and a
nonnegative penalty `ρ > ΔJ / δ^2`, every global binary minimizer of `J₀ z + ρ * V z` is feasible
(`V z = 0`) and minimizes `J₀` among feasible binary points. -/
theorem exact_penalty_separation {ι : Type*}
    (J₀ V : (ι → ℝ) → ℝ) (zFeas : ι → ℝ) (δ ΔJ ρ : ℝ)
    (hzFeas_bin : UnitCommitment.IsBinaryVec zFeas) (hzFeas_feas : V zFeas = 0)
    (hδ : 0 < δ) (hgap : ∀ z, UnitCommitment.IsBinaryVec z → V z ≠ 0 → δ ^ 2 ≤ V z)
    (hspread : ∀ z₁ z₂, UnitCommitment.IsBinaryVec z₁ → UnitCommitment.IsBinaryVec z₂ →
      V z₁ = 0 → V z₂ ≠ 0 → J₀ z₁ - J₀ z₂ ≤ ΔJ)
    (hρ_nonneg : 0 ≤ ρ) (hρ : ΔJ / δ ^ 2 < ρ)
    {z : ι → ℝ} (hz_bin : UnitCommitment.IsBinaryVec z)
    (hz_min : ∀ z', UnitCommitment.IsBinaryVec z' →
      J₀ z + ρ * V z ≤ J₀ z' + ρ * V z') :
    V z = 0 ∧ ∀ z', UnitCommitment.IsBinaryVec z' → V z' = 0 → J₀ z ≤ J₀ z' := by
  have hz_feas : V z = 0 := by
    by_contra hne
    have hmul_lt : ΔJ < ρ * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hρ
    have hpen_ge : ρ * δ ^ 2 ≤ ρ * V z := mul_le_mul_of_nonneg_left (hgap z hz_bin hne) hρ_nonneg
    have hle_feas : J₀ z + ρ * V z ≤ J₀ zFeas + ρ * V zFeas := hz_min zFeas hzFeas_bin
    rw [hzFeas_feas, mul_zero, add_zero] at hle_feas
    linarith [hspread zFeas z hzFeas_bin hz_bin hzFeas_feas hne]
  refine ⟨hz_feas, fun z' hz'_bin hz'_feas ↦ ?_⟩
  have hle := hz_min z' hz'_bin
  rw [hz_feas, hz'_feas, mul_zero, add_zero, add_zero] at hle; exact hle

/-- Full biconditional characterization of exact discrete penalty separation under `0 ≤ ρ` and
`ΔJ / δ^2 < ρ`. -/
theorem isGlobalBinaryMin_penalized_iff {ι : Type*}
    (J₀ V : (ι → ℝ) → ℝ) (zFeas : ι → ℝ) (δ ΔJ ρ : ℝ)
    (hzFeas_bin : UnitCommitment.IsBinaryVec zFeas) (hzFeas_feas : V zFeas = 0)
    (hδ : 0 < δ) (hgap : ∀ z, UnitCommitment.IsBinaryVec z → V z ≠ 0 → δ ^ 2 ≤ V z)
    (hspread : ∀ z₁ z₂, UnitCommitment.IsBinaryVec z₁ → UnitCommitment.IsBinaryVec z₂ →
      V z₁ = 0 → V z₂ ≠ 0 → J₀ z₁ - J₀ z₂ ≤ ΔJ)
    (hρ_nonneg : 0 ≤ ρ) (hρ : ΔJ / δ ^ 2 < ρ) (z : ι → ℝ) :
    (UnitCommitment.IsBinaryVec z ∧
      ∀ z', UnitCommitment.IsBinaryVec z' → J₀ z + ρ * V z ≤ J₀ z' + ρ * V z') ↔
      (UnitCommitment.IsBinaryVec z ∧ V z = 0 ∧
        ∀ z', UnitCommitment.IsBinaryVec z' → V z' = 0 → J₀ z ≤ J₀ z') := by
  refine ⟨fun ⟨hz_bin, hz_min⟩ ↦ ⟨hz_bin, exact_penalty_separation J₀ V zFeas δ ΔJ ρ hzFeas_bin
    hzFeas_feas hδ hgap hspread hρ_nonneg hρ hz_bin hz_min⟩, fun ⟨hz_bin, hz_feas, hz_opt⟩ ↦ ?_⟩
  refine ⟨hz_bin, fun z' hz'_bin ↦ ?_⟩
  by_cases hz'_feas : V z' = 0
  · rw [hz_feas, hz'_feas, mul_zero, add_zero, add_zero]; exact hz_opt z' hz'_bin hz'_feas
  · have hmul_lt : ΔJ < ρ * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hρ
    have hpen_ge : ρ * δ ^ 2 ≤ ρ * V z' :=
      mul_le_mul_of_nonneg_left (hgap z' hz'_bin hz'_feas) hρ_nonneg
    rw [hz_feas, mul_zero, add_zero]
    linarith [hspread z z' hz_bin hz'_bin hz_feas hz'_feas]

/-- Bridge to `Optimization.Qubo.isSlackEquality_of_penalized_le`: when
`IsSlackEquality zFeas α s₀`, `slackPenaltySq` has positive gap `δ^2` off feasibility, and
`J₀ zFeas - ΔJ ≤ J₀ z`, any global binary minimizer of `J₀ z + scalarSlackPenalty ρ z α s₀` for
`ΔJ / δ^2 < ρ` satisfies `IsSlackEquality z α s₀` and minimizes `J₀` among feasible binary
vectors. -/
theorem isSlackEquality_and_min_of_penalized_le {ι : Type*} [Fintype ι]
    (J₀ : (ι → ℝ) → ℝ) (α s₀ zFeas : ι → ℝ) (δ ΔJ ρ : ℝ)
    (hzFeas_bin : UnitCommitment.IsBinaryVec zFeas)
    (hzFeas_eq : Optimization.Qubo.IsSlackEquality zFeas α s₀)
    (hδ : 0 < δ)
    (hgap : ∀ z, UnitCommitment.IsBinaryVec z →
      ¬ Optimization.Qubo.IsSlackEquality z α s₀ →
        δ ^ 2 ≤ Optimization.Qubo.slackPenaltySq z α s₀)
    (hspread : ∀ z, UnitCommitment.IsBinaryVec z → J₀ zFeas - ΔJ ≤ J₀ z)
    (hρ : ΔJ / δ ^ 2 < ρ)
    {z : ι → ℝ} (hz_bin : UnitCommitment.IsBinaryVec z)
    (hz_min : ∀ z', UnitCommitment.IsBinaryVec z' →
      J₀ z + Optimization.Qubo.scalarSlackPenalty ρ z α s₀ ≤
        J₀ z' + Optimization.Qubo.scalarSlackPenalty ρ z' α s₀) :
    Optimization.Qubo.IsSlackEquality z α s₀ ∧
      ∀ z', UnitCommitment.IsBinaryVec z' →
        Optimization.Qubo.IsSlackEquality z' α s₀ → J₀ z ≤ J₀ z' := by
  have hz_eq : Optimization.Qubo.IsSlackEquality z α s₀ := by
    refine Optimization.Qubo.isSlackEquality_of_penalized_le J₀ α zFeas s₀ z s₀
      (J₀ zFeas - ΔJ) (δ ^ 2) ρ hzFeas_bin hzFeas_eq hz_bin hspread
      (sq_pos_of_pos hδ) (hgap z hz_bin) ?_ (hz_min zFeas hzFeas_bin)
    rwa [show J₀ zFeas - (J₀ zFeas - ΔJ) = ΔJ by ring]
  have hρ_pos : 0 < ρ :=
    lt_of_le_of_lt (div_nonneg (by linarith [hspread zFeas hzFeas_bin]) (sq_nonneg δ)) hρ
  refine ⟨hz_eq, fun z' hz'_bin hz'_eq ↦ ?_⟩
  have hpen_z := (Optimization.Qubo.scalarSlackPenalty_eq_zero_iff hρ_pos.ne' z α s₀).mpr hz_eq
  have hpen_z' := (Optimization.Qubo.scalarSlackPenalty_eq_zero_iff hρ_pos.ne' z' α s₀).mpr hz'_eq
  linarith [hz_min z' hz'_bin]

private lemma isBinaryVec_fin2_eq_or {z : Fin 2 → ℝ} (hz : UnitCommitment.IsBinaryVec z) :
    z = ![0, 0] ∨ z = ![0, 1] ∨ z = ![1, 0] ∨ z = ![1, 1] := by
  rcases (UnitCommitment.isBinaryVec_iff z).mp hz 0 with h0 | h1 <;>
    rcases (UnitCommitment.isBinaryVec_iff z).mp hz 1 with h2 | h3
  · left; ext i; fin_cases i <;> [exact h0; exact h2]
  · right; left; ext i; fin_cases i <;> [exact h0; exact h3]
  · right; right; left; ext i; fin_cases i <;> [exact h1; exact h2]
  · right; right; right; ext i; fin_cases i <;> [exact h1; exact h3]

private lemma fin2_sq_sum_eq_zero {z : Fin 2 → ℝ} (h : (1 - z 0) ^ 2 + (1 - z 1) ^ 2 = 0) :
    z = ![1, 1] := by
  have h0 : z 0 = 1 :=
    by linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (1 - z 1)] : (1 - z 0) ^ 2 = 0)]
  have h1 : z 1 = 1 :=
    by linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (1 - z 0)] : (1 - z 1) ^ 2 = 0)]
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- **Sharpness witness on `Fin 2` for `exact_penalty_separation`**:
at equality `ρ = ΔJ / δ^2`, an infeasible binary vector can tie the global penalized minimum;
for every `ρ < ΔJ / δ^2`, it strictly beats all feasible binary vectors. -/
theorem penalty_threshold_sharp_witness :
    let J₀ : (Fin 2 → ℝ) → ℝ := fun z ↦ 6 * z 0
    let V : (Fin 2 → ℝ) → ℝ := fun z ↦ 4 * ((1 - z 0) ^ 2 + (1 - z 1) ^ 2)
    let δ : ℝ := 2
    let ΔJ : ℝ := 6
    let zFeas : Fin 2 → ℝ := ![1, 1]
    let zInfeas : Fin 2 → ℝ := ![0, 1]
    0 < δ ∧ (∀ z, 0 ≤ V z) ∧
      UnitCommitment.IsBinaryVec zFeas ∧ V zFeas = 0 ∧
      (∀ z, UnitCommitment.IsBinaryVec z → V z ≠ 0 → δ ^ 2 ≤ V z) ∧
      (∀ z₁ z₂, UnitCommitment.IsBinaryVec z₁ → UnitCommitment.IsBinaryVec z₂ →
        V z₁ = 0 → V z₂ ≠ 0 → J₀ z₁ - J₀ z₂ ≤ ΔJ) ∧
      UnitCommitment.IsBinaryVec zInfeas ∧ V zInfeas ≠ 0 ∧
      (∀ z, UnitCommitment.IsBinaryVec z →
        J₀ zInfeas + (ΔJ / δ ^ 2) * V zInfeas ≤ J₀ z + (ΔJ / δ ^ 2) * V z) ∧
      (∀ ρ : ℝ, ρ < ΔJ / δ ^ 2 →
        ∀ z, UnitCommitment.IsBinaryVec z → V z = 0 →
          J₀ zInfeas + ρ * V zInfeas < J₀ z + ρ * V z) := by
  intro J₀ V δ ΔJ zFeas zInfeas
  have hzFeas_bin : UnitCommitment.IsBinaryVec zFeas :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> exact Or.inr rfl
  have hzInfeas_bin : UnitCommitment.IsBinaryVec zInfeas :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hfeas_eq : ∀ z, V z = 0 → z = zFeas := fun z hVz ↦
    fin2_sq_sum_eq_zero (by dsimp [V] at hVz; linarith)
  refine ⟨by norm_num, fun z ↦ by dsimp [V]; positivity, hzFeas_bin, by norm_num [V, zFeas],
    ?_, ?_, hzInfeas_bin, by norm_num [V, zInfeas], ?_, ?_⟩
  · intro z hz; rcases isBinaryVec_fin2_eq_or hz with rfl | rfl | rfl | rfl <;> norm_num [V, δ]
  · intro z₁ z₂ _ hz₂ hVz₁ _
    have hz₁_eq : z₁ = zFeas := hfeas_eq z₁ hVz₁; subst hz₁_eq
    dsimp [J₀, zFeas, ΔJ]; linarith [hz₂.nonneg 0]
  · intro z hz
    rcases isBinaryVec_fin2_eq_or hz with rfl | rfl | rfl | rfl <;>
      norm_num [J₀, V, ΔJ, δ, zInfeas]
  · intro ρ hρ z _ hVz
    have hz_eq : z = zFeas := hfeas_eq z hVz; subst hz_eq
    dsimp [J₀, V, ΔJ, δ, zInfeas, zFeas] at hρ ⊢; linarith

/-- **Erratum witness on `Fin 2` for Section 3.2 Eq. (28)**: when `J₀ z = -w z + κ^2 * ‖ν z‖^2`
with `κ = 1000` (Table 2), bounding only the mass-log variation `Δw_N` without the virtual-control
term `κ^2 * ‖ν z‖^2` gives `ρ > Δw_N / δ^2` for which an infeasible `ν = 0` configuration
strictly beats the unique feasible `ν ≠ 0` configuration (and is the global binary minimizer). -/
theorem erratum_delta_wN_without_virtual_control_witness :
    let κ : ℝ := 1000
    let w : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0
    let ν : (Fin 2 → ℝ) → ℝ := fun z ↦ z 1
    let J₀ : (Fin 2 → ℝ) → ℝ := fun z ↦ -w z + κ ^ 2 * ‖ν z‖ ^ 2
    let V : (Fin 2 → ℝ) → ℝ := fun z ↦ (1 - z 0) ^ 2 + (1 - z 1) ^ 2
    let δ : ℝ := 1
    let ΔwN : ℝ := 1
    let ρ : ℝ := 2
    0 < δ ∧ (∀ z, 0 ≤ V z) ∧
      (∀ z, UnitCommitment.IsBinaryVec z → V z ≠ 0 → δ ^ 2 ≤ V z) ∧
      (∀ z₁ z₂, UnitCommitment.IsBinaryVec z₁ → UnitCommitment.IsBinaryVec z₂ →
        (-w z₁) - (-w z₂) ≤ ΔwN) ∧
      ΔwN / δ ^ 2 < ρ ∧
      (∃ zFeas, UnitCommitment.IsBinaryVec zFeas ∧ V zFeas = 0 ∧ ν zFeas ≠ 0 ∧
        ∀ z, UnitCommitment.IsBinaryVec z → V z = 0 → z = zFeas) ∧
      (∃ zInfeas, UnitCommitment.IsBinaryVec zInfeas ∧ V zInfeas ≠ 0 ∧ ν zInfeas = 0 ∧
        (∀ z, UnitCommitment.IsBinaryVec z → J₀ zInfeas + ρ * V zInfeas ≤ J₀ z + ρ * V z) ∧
        ∀ zFeas, UnitCommitment.IsBinaryVec zFeas → V zFeas = 0 →
          J₀ zInfeas + ρ * V zInfeas < J₀ zFeas + ρ * V zFeas) := by
  intro κ w ν J₀ V δ ΔwN ρ
  have hzFeas_bin : UnitCommitment.IsBinaryVec (![(1 : ℝ), 1]) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> exact Or.inr rfl
  have hzInfeas_bin : UnitCommitment.IsBinaryVec (![(1 : ℝ), 0]) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
      fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl]
  refine ⟨by norm_num, fun z ↦ by dsimp [V]; positivity, ?_, ?_, by norm_num [ΔwN, δ, ρ], ?_, ?_⟩
  · intro z hz; rcases isBinaryVec_fin2_eq_or hz with rfl | rfl | rfl | rfl <;> norm_num [V, δ]
  · intro z₁ z₂ hz₁ hz₂; dsimp [w, ΔwN]; linarith [hz₁.nonneg 0, hz₂.le_one 0]
  · refine ⟨![1, 1], hzFeas_bin, by norm_num [V], by norm_num [ν],
      fun z _ hVz ↦ fin2_sq_sum_eq_zero hVz⟩
  · refine ⟨![1, 0], hzInfeas_bin, by norm_num [V], by norm_num [ν], ?_, ?_⟩
    · intro z hz
      rcases isBinaryVec_fin2_eq_or hz with rfl | rfl | rfl | rfl <;>
        norm_num [J₀, w, ν, V, κ, ρ, Real.norm_eq_abs]
    · intro zFeas _ hVFeas
      have hz_eq := fin2_sq_sum_eq_zero hVFeas; subst hz_eq
      norm_num [J₀, w, ν, V, κ, ρ, Real.norm_eq_abs]

end ExactPenaltySeparation

end Papers.arxiv_2609_00861
