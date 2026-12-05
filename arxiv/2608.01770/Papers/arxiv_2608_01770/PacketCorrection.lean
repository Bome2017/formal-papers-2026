module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Quantitative Packet Correction (Section 3.1.2)

This module formalizes the quantitative packet-correction lemma (`lem:packet-correction`) and the
counterexample establishing the necessity of `1 ≤ B` (or replacing `B` by `max B 1`, as noted at
`main.tex:544`) in *Fidelity Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller
Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `controlNode`: equally spaced control packet locations `t_j = 1 + (j + 1) / (K + 1)`.

## Main results

* `packet_correction_counterexample_of_lt_one`: counterexample when `0 < B < 1`.
* `quantitative_packet_correction`: sharp repaired quantitative packet correction
  (`lem:packet-correction`) for `1 ≤ B`.
-/

public section

open Polynomial Filter
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2608_01770

/-! ### Counterexample to literal `lem:packet-correction` when `0 < B < 1` -/

section PacketCorrectionCounterexample

/-- Control packet location `t_j = 1 + (j + 1) / (K + 1)` (`main.tex:477`). -/
noncomputable def controlNode (K : ℕ) (j : Fin K) : ℝ :=
  1 + ((j : ℕ) + 1 : ℝ) / ((K : ℝ) + 1)

/-- Every control node lies strictly in `(1, 2)`. -/
theorem controlNode_bounds {K : ℕ} (j : Fin K) :
    1 < controlNode K j ∧ controlNode K j < 2 := by
  unfold controlNode
  have h1 : 0 < ((j : ℕ) + 1 : ℝ) / ((K : ℝ) + 1) := by positivity
  have h2 : ((j : ℕ) + 1 : ℝ) / ((K : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.succ_lt_succ j.isLt
  exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that Lemma 3.4 (`lem:packet-correction`, `main.tex:474-508`) requires
`1 ≤ B` (or replacing `B` by `max B 1`, as noted inside the proof at `main.tex:544`): for every
constant `C_pc ≥ 10`, there exist `K = 2`, `M = 6`, `η = 1/20`, `0 < B < 1`, `r = 200`, and
two probability distributions supported on `≤ K + 2 = 4` atoms in `[0, B]` with identical
moments through degree `K` satisfying the size condition `eq:packet-explicit-size`, such that NO
non-control integer rounding within `K + 2` of the target masses and NO `b = 1` control packet
displacements `δ` achieving exact first-moment matching can satisfy the literal bound
`‖δ‖_∞ ≤ 2 η⁻¹ (C_pc K)^K (K B^K / r)`. -/
theorem packet_correction_counterexample_of_lt_one (C_pc : ℝ) (hC : 10 ≤ C_pc) :
    ∃ (K M r : ℕ) (η B : ℝ) (z₀ z₁ p₀ p₁ : Fin (K + 2) → ℝ),
      K = 2 ∧ M = 6 ∧ 0 < η ∧ η < 1 / 10 ∧ 0 < B ∧ B < 1 ∧
      (∀ i, z₀ i ∈ Set.Icc 0 B) ∧ (∀ i, z₁ i ∈ Set.Icc 0 B) ∧
      (∀ i, 0 ≤ p₀ i) ∧ (∀ i, 0 ≤ p₁ i) ∧
      (∑ i, p₀ i = 1) ∧ (∑ i, p₁ i = 1) ∧
      (∀ k ≤ K, ∑ i, p₀ i * (z₀ i) ^ k = ∑ i, p₁ i * (z₁ i) ^ k) ∧
      (η⁻¹ * B ^ K * (C_pc * K) ^ (5 * K) ≤ r) ∧
      (4 * (K : ℝ) / η ≤ r) ∧
      ∀ (n₀ n₁ : Fin (K + 2) → ℕ) (δ : Fin K → ℝ),
        let N : ℕ := Nat.floor (η * (r : ℝ) / (K : ℝ))
        (∑ i, n₀ i + K * N = r) →
        (∑ i, n₁ i + K * N = r) →
        (∀ i, |(n₀ i : ℝ) - (r : ℝ) * (1 - η) * p₀ i| ≤ (K : ℝ) + 2) →
        (∀ i, |(n₁ i : ℝ) - (r : ℝ) * (1 - η) * p₁ i| ≤ (K : ℝ) + 2) →
        ((∑ i, (n₀ i : ℝ) * z₀ i) + (N : ℝ) * ∑ j : Fin K, controlNode K j =
          (∑ i, (n₁ i : ℝ) * z₁ i) + (N : ℝ) * ∑ j : Fin K, (controlNode K j + δ j)) →
        ¬ (∀ j : Fin K,
            |δ j| ≤ 2 * η⁻¹ * (C_pc * K) ^ K * ((K : ℝ) * B ^ K / (r : ℝ))) := by
  -- Choose `ε > 0` tiny enough that `2ε < 1`, the size condition holds, and `O(ε²) < ε / 8000`.
  let D : ℝ := max (20 * (2 * C_pc) ^ 10) (1600000 * (2 * C_pc) ^ 2)
  have hD_pos : 0 < D := by
    have h1 : (0 : ℝ) < 20 * (2 * C_pc) ^ 10 := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  let ε : ℝ := (4 * D + 4)⁻¹
  have hε_pos : 0 < ε := by positivity
  let B : ℝ := 2 * ε
  have hB_pos : 0 < B := by positivity
  have hB_lt : B < 1 := by
    dsimp [B, ε]
    rw [show 2 * (4 * D + 4)⁻¹ = 2 / (4 * D + 4) by ring, div_lt_one (by linarith)]
    linarith
  let s : ℝ := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lo : (1.4 : ℝ) < s := by
    have : (1.4 : ℝ) ^ 2 < 2 := by norm_num
    have h1 := Real.sqrt_lt_sqrt (by positivity) this
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hs_hi : s < 1.5 := by
    have : (2 : ℝ) < (1.5 : ℝ) ^ 2 := by norm_num
    have h1 := Real.sqrt_lt_sqrt (by positivity) this
    rwa [Real.sqrt_sq (by norm_num)] at h1
  -- Four atoms `0, ε, √2 * ε, 2 * ε ∈ [0, 2ε]`.
  let z₀ : Fin 4 → ℝ := fun i ↦ if i = 2 then s * ε else 0
  let z₁ : Fin 4 → ℝ := fun i ↦ if i = 0 then ε else if i = 1 then 2 * ε else 0
  let p₀ : Fin 4 → ℝ := fun i ↦
    if i = 0 then (5 - 3 * s) / 7 else if i = 2 then (2 + 3 * s) / 7 else 0
  let p₁ : Fin 4 → ℝ := fun i ↦
    if i = 0 then (8 - 2 * s) / 7 else if i = 1 then (2 * s - 1) / 7 else 0
  refine ⟨2, 6, 200, (1 / 20 : ℝ), B, z₀, z₁, p₀, p₁, rfl, rfl, by norm_num, by norm_num, hB_pos,
    hB_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> constructor <;> simp [z₀, B] <;> nlinarith
  · intro i; fin_cases i <;> constructor <;> simp [z₁, B] <;> nlinarith
  · intro i; fin_cases i <;> simp [p₀] <;> linarith
  · intro i; fin_cases i <;> simp [p₁] <;> linarith
  · rw [Fin.sum_univ_four]; simp [p₀]; ring
  · rw [Fin.sum_univ_four]; simp [p₁]; ring
  · intro k hk
    interval_cases k
    · rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [p₀, p₁]; ring
    · rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [p₀, p₁, z₀, z₁, pow_one]
      norm_num
      have : s * s = 2 := by nlinarith [hs_sq]
      nlinarith
    · rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp only [p₀, p₁, z₀, z₁]
      norm_num
      have : (s * ε) ^ 2 = 2 * ε ^ 2 := by rw [mul_pow, hs_sq]
      rw [this]
      ring
  · have hD1 : 20 * (2 * C_pc) ^ 10 ≤ D := le_max_left _ _
    have hB_sq : B ^ 2 ≤ D⁻¹ := by
      dsimp [B, ε]
      have h1 : (4 * D + 4) ^ 2 ≥ 4 * D := by nlinarith
      rw [mul_pow, inv_pow, show (2 : ℝ) ^ 2 * ((4 * D + 4) ^ 2)⁻¹ = 4 / (4 * D + 4) ^ 2 by ring,
        div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hD_pos]
      nlinarith
    have hgoal :
        (1 / 20 : ℝ)⁻¹ * B ^ 2 * (C_pc * (2 : ℕ)) ^ (5 * 2) =
          B ^ 2 * (20 * (2 * C_pc) ^ 10) := by
      norm_num; ring
    rw [hgoal]
    calc
      B ^ 2 * (20 * (2 * C_pc) ^ 10) ≤ D⁻¹ * D :=
        mul_le_mul hB_sq hD1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hD_pos)
      _ ≤ (200 : ℕ) := by norm_num
  · norm_num
  · intro n₀ n₁ δ N hsum0 hsum1 hclose0 hclose1 hmom hbound
    have hN : N = 5 := by
      dsimp [N]
      norm_num
    -- `n₀ 2` is at least `1` and at most `200`.
    have hn02_ge : 1 ≤ n₀ 2 := by
      have h := hclose0 2
      have hp02 : p₀ 2 = (2 + 3 * s) / 7 := by simp [p₀]
      rw [hp02] at h
      have hlo : (190 : ℝ) * ((2 + 3 * s) / 7) - 4 ≤ (n₀ 2 : ℝ) := by
        have := (abs_le.mp h).1; norm_num at this; linarith
      have hgt1 : (1 : ℝ) < (n₀ 2 : ℝ) := by nlinarith
      exact_mod_cast hgt1.le
    have hn02_le : n₀ 2 ≤ 200 := by
      have h1 : n₀ 2 ≤ ∑ i : Fin (2 + 2), n₀ i :=
        Finset.single_le_sum (f := n₀) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    have hn10_le : n₁ 0 ≤ 200 := by
      have h1 : n₁ 0 ≤ ∑ i : Fin (2 + 2), n₁ i :=
        Finset.single_le_sum (f := n₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    have hn11_le : n₁ 1 ≤ 200 := by
      have h1 : n₁ 1 ≤ ∑ i : Fin (2 + 2), n₁ i :=
        Finset.single_le_sum (f := n₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      omega
    -- Extract the first-moment equation: `5 * (δ 0 + δ 1) = (n₀ 2 * √2 - (n₁ 0 + 2 n₁ 1)) * ε`.
    have hfirst :
        (5 : ℝ) * (δ 0 + δ 1) =
        ((n₀ 2 : ℝ) * s - ((n₁ 0 + 2 * n₁ 1 : ℕ) : ℝ)) * ε := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, hN] at hmom
      have hz00 : z₀ 0 = 0 := by simp [z₀]
      have hz01 : z₀ 1 = 0 := by simp [z₀]
      have hz02 : z₀ 2 = s * ε := by simp [z₀]
      have hz03 : z₀ 3 = 0 := by simp [z₀]
      have hz10 : z₁ 0 = ε := by simp [z₁]
      have hz11 : z₁ 1 = 2 * ε := by simp [z₁]
      have hz12 : z₁ 2 = 0 := by simp [z₁]
      have hz13 : z₁ 3 = 0 := by simp [z₁]
      rw [hz00, hz01, hz02, hz03, hz10, hz11, hz12, hz13] at hmom
      push_cast at hmom ⊢
      linarith
    -- Irrationality of `√2` forces `|n₀ 2 * √2 - m| ≥ 1 / 900`.
    set a : ℕ := n₀ 2
    set b : ℕ := n₁ 0 + 2 * n₁ 1
    have hneq_sq : 2 * a ^ 2 ≠ b ^ 2 := by
      intro heq
      have hreal : ((2 : ℝ) * (a : ℝ) ^ 2) = (b : ℝ) ^ 2 := by exact_mod_cast heq
      have hsqrt : s = (b : ℝ) / (a : ℝ) := by
        have ha : (0 : ℝ) < a := by exact_mod_cast hn02_ge
        have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
        have hsq' : (s * (a : ℝ)) ^ 2 = (b : ℝ) ^ 2 := by rw [mul_pow, hs_sq]; linarith
        have heq' : s * (a : ℝ) = (b : ℝ) :=
          (sq_eq_sq₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ s) ha.le) hb).mp hsq'
        exact eq_div_of_mul_eq (ne_of_gt ha) heq'
      have hrat : (((b : ℚ) / (a : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
        push_cast; exact hsqrt.symm
      exact irrational_sqrt_two ⟨(b : ℚ) / (a : ℚ), hrat⟩
    have hdiff_ge1 : (1 : ℝ) ≤ |(2 : ℝ) * (a : ℝ) ^ 2 - (b : ℝ) ^ 2| := by
      have hz : ((2 * a ^ 2 : ℤ) - (b ^ 2 : ℤ)) ≠ 0 := by
        intro h0
        apply hneq_sq
        exact_mod_cast sub_eq_zero.mp h0
      have h1 : (1 : ℤ) ≤ |(2 * a ^ 2 : ℤ) - (b ^ 2 : ℤ)| := Int.one_le_abs hz
      exact_mod_cast h1
    have hsum_le : (a : ℝ) * s + (b : ℝ) ≤ 900 := by
      have ha200 : (a : ℝ) ≤ 200 := by exact_mod_cast hn02_le
      have hb600 : (b : ℝ) ≤ 600 := by
        have : b ≤ 600 := by omega
        exact_mod_cast this
      nlinarith
    have hsum_pos : 0 < (a : ℝ) * s + (b : ℝ) := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hn02_ge
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      nlinarith
    have hdioph : (1 / 900 : ℝ) ≤ |(a : ℝ) * s - (b : ℝ)| := by
      have hfac : |(a : ℝ) * s - (b : ℝ)| * ((a : ℝ) * s + (b : ℝ)) =
          |(2 : ℝ) * (a : ℝ) ^ 2 - (b : ℝ) ^ 2| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul]
        congr 1
        nlinarith [hs_sq]
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    -- On the other hand, `|5 * (δ 0 + δ 1)| ≤ 10 * rhs < ε / 900`.
    have hb0 := hbound 0
    have hb1 := hbound 1
    have hupper : |5 * (δ 0 + δ 1)| ≤
        10 * (2 * (1 / 20 : ℝ)⁻¹ * (C_pc * (2 : ℕ)) ^ 2 *
          (((2 : ℕ) : ℝ) * B ^ 2 / ((200 : ℕ) : ℝ))) := by
      have htri : |δ 0 + δ 1| ≤ |δ 0| + |δ 1| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      linarith
    have hlower : ε / 900 ≤ |5 * (δ 0 + δ 1)| := by
      rw [hfirst, abs_mul, abs_of_pos hε_pos]
      nlinarith
    have hD2 : 1600000 * (2 * C_pc) ^ 2 ≤ D := le_max_right _ _
    have hcontra :
        10 * (2 * (1 / 20 : ℝ)⁻¹ * (C_pc * (2 : ℕ)) ^ 2 *
          (((2 : ℕ) : ℝ) * B ^ 2 / ((200 : ℕ) : ℝ))) < ε / 900 := by
      have hrew :
          10 * (2 * (1 / 20 : ℝ)⁻¹ * (C_pc * (2 : ℕ)) ^ 2 *
            (((2 : ℕ) : ℝ) * B ^ 2 / ((200 : ℕ) : ℝ))) =
            (16 * (2 * C_pc) ^ 2) * ε ^ 2 := by
        dsimp [B]; norm_num; ring
      rw [hrew]
      have hε_lt : ε < (4 * D)⁻¹ := by
        dsimp [ε]
        exact inv_strictAnti₀ (by positivity) (by linarith)
      have hstep : 16 * (2 * C_pc) ^ 2 * ε < 1 / 900 := by
        calc
          16 * (2 * C_pc) ^ 2 * ε < 16 * (2 * C_pc) ^ 2 * (4 * D)⁻¹ :=
            mul_lt_mul_of_pos_left hε_lt (by positivity)
          _ ≤ 16 * (2 * C_pc) ^ 2 * (4 * (1600000 * (2 * C_pc) ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left
              (inv_anti₀ (by positivity) (by linarith)) (by positivity)
          _ = 1 / 400000 := by
              have hne : (2 * C_pc) ^ 2 ≠ 0 := by positivity
              field_simp [hne]; ring
          _ < 1 / 900 := by norm_num
      calc
        16 * (2 * C_pc) ^ 2 * ε ^ 2 = (16 * (2 * C_pc) ^ 2 * ε) * ε := by ring
        _ < (1 / 900) * ε := mul_lt_mul_of_pos_right hstep hε_pos
        _ = ε / 900 := by ring
    linarith

end PacketCorrectionCounterexample

/-! ### Quantitative packet correction (`lem:packet-correction`) -/

section PacketCorrection

/-- Rounding non-negative weights summing to `1` to integers summing to `R` within `< 1` of
each target `R * p i`. -/
private lemma exists_round_counts {m : ℕ} (R : ℕ) (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∃ n : Fin m → ℕ, ∑ i, n i = R ∧ ∀ i, |(n i : ℝ) - (R : ℝ) * p i| < 1 := by
  let f : Fin m → ℕ := fun i ↦ Nat.floor ((R : ℝ) * p i)
  have hf_le (i : Fin m) : (f i : ℝ) ≤ (R : ℝ) * p i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg R) (hp i))
  have hf_lt (i : Fin m) : (R : ℝ) * p i < (f i : ℝ) + 1 :=
    Nat.lt_floor_add_one ((R : ℝ) * p i)
  have hsum_le : ∑ i, f i ≤ R := by
    have hreal : (∑ i, (f i : ℝ)) ≤ (R : ℝ) := by
      calc
        ∑ i, (f i : ℝ) ≤ ∑ i, (R : ℝ) * p i := Finset.sum_le_sum fun i _ ↦ hf_le i
        _ = (R : ℝ) * ∑ i, p i := by rw [← Finset.mul_sum]
        _ = (R : ℝ) := by rw [hsum, mul_one]
    exact_mod_cast hreal
  set d : ℕ := R - ∑ i, f i
  let T : Finset (Fin m) := Finset.univ.filter fun i ↦ (f i : ℝ) < (R : ℝ) * p i
  have hd_le_card : d ≤ T.card := by
    by_contra hlt
    push Not at hlt
    have hreal_d : (d : ℝ) = ∑ i, ((R : ℝ) * p i - (f i : ℝ)) := by
      rw [Nat.cast_sub hsum_le, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one,
        Nat.cast_sum]
    have hstrict : ∑ i, ((R : ℝ) * p i - (f i : ℝ)) ≤ (T.card : ℝ) := by
      calc
        ∑ i, ((R : ℝ) * p i - (f i : ℝ))
          = ∑ i ∈ T, ((R : ℝ) * p i - (f i : ℝ)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            linarith [hf_le i]
        _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by linarith [hf_lt i]
        _ = (T.card : ℝ) := by simp
    have : (T.card : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    linarith
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hd_le_card
  refine ⟨fun i ↦ f i + if i ∈ S then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      smul_eq_mul, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
    omega
  · intro i
    by_cases hi : i ∈ S
    · have hiT : (f i : ℝ) < (R : ℝ) * p i := (Finset.mem_filter.mp (hST hi)).2
      simp only [hi, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [abs_lt]
      constructor <;> linarith [hf_lt i]
    · simp only [hi, ↓reduceIte, add_zero]
      rw [abs_lt]
      constructor <;> linarith [hf_le i, hf_lt i]

/-- Bound on the sum of absolute values of coefficients of a product of linear factors
`∏_{l ∈ s} (X - C (t l))`. -/
private lemma sum_abs_coeff_prod_X_sub_C {ι : Type*}
    (s : Finset ι) (t : ι → ℝ) :
    ∑ k ∈ Finset.range (s.card + 1), |(∏ l ∈ s, (X - C (t l))).coeff k| ≤
      ∏ l ∈ s, (1 + |t l|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    set P : Polynomial ℝ := ∏ l ∈ s, (X - C (t l))
    have hPdeg : P.natDegree ≤ s.card := by
      calc
        P.natDegree ≤ ∑ l ∈ s, (X - C (t l)).natDegree := Polynomial.natDegree_prod_le _ _
        _ = s.card := by simp
    have hcoeff (k : ℕ) :
        ((X - C (t a)) * P).coeff k =
          (if k = 0 then 0 else P.coeff (k - 1)) - t a * P.coeff k := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      cases k with
      | zero => simp
      | succ m => simp
    have hstep :
        ∑ k ∈ Finset.range (s.card + 1 + 1), |((X - C (t a)) * P).coeff k| ≤
        (∑ k ∈ Finset.range (s.card + 1), |P.coeff k|) +
        |t a| * (∑ k ∈ Finset.range (s.card + 1), |P.coeff k|) := by
      have htri :
          ∑ k ∈ Finset.range (s.card + 1 + 1), |((X - C (t a)) * P).coeff k| ≤
          ∑ k ∈ Finset.range (s.card + 1 + 1),
            (|if k = 0 then 0 else P.coeff (k - 1)| + |t a| * |P.coeff k|) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hcoeff k]
        calc
          |(if k = 0 then 0 else P.coeff (k - 1)) - t a * P.coeff k|
            ≤ |if k = 0 then 0 else P.coeff (k - 1)| + |t a * P.coeff k| := abs_sub _ _
          _ = |if k = 0 then 0 else P.coeff (k - 1)| + |t a| * |P.coeff k| := by rw [abs_mul]
      refine htri.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 :
          ∑ k ∈ Finset.range (s.card + 1 + 1), |if k = 0 then 0 else P.coeff (k - 1)| =
          ∑ k ∈ Finset.range (s.card + 1), |P.coeff k| := by
        rw [Finset.sum_range_succ']
        simp
      have h2 :
          ∑ k ∈ Finset.range (s.card + 1 + 1), |P.coeff k| =
          ∑ k ∈ Finset.range (s.card + 1), |P.coeff k| := by
        rw [Finset.sum_range_succ]
        have hzero : P.coeff (s.card + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hzero]
      rw [h1, h2]
    calc
      ∑ k ∈ Finset.range (s.card + 1 + 1), |((X - C (t a)) * P).coeff k|
        ≤ (1 + |t a|) * ∑ k ∈ Finset.range (s.card + 1), |P.coeff k| := by linarith
      _ ≤ (1 + |t a|) * ∏ l ∈ s, (1 + |t l|) :=
        mul_le_mul_of_nonneg_left ih (by positivity)

/-- Polynomial mean-value remainder bound: for `t ∈ [1, 2]`, `|δ₁|, |δ₂| ≤ ρ ≤ 1/2`, and `k ≥ 1`,
`|(t + δ₁)^k - (t + δ₂)^k - k t^(k-1) (δ₁ - δ₂)| ≤ k * (k - 1) * 3^(k - 1) * ρ * |δ₁ - δ₂|`. -/
private lemma pow_sub_linear_bound {t δ₁ δ₂ ρ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (hρ : ρ ≤ 1 / 2)
    (h1 : |δ₁| ≤ ρ) (h2 : |δ₂| ≤ ρ) :
    |(t + δ₁) ^ k - (t + δ₂) ^ k - (k : ℝ) * t ^ (k - 1) * (δ₁ - δ₂)| ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (k - 1) * ρ * |δ₁ - δ₂| := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg δ₁) h1
  set u := t + δ₁
  set v := t + δ₂
  have hu_le : |u| ≤ 3 := by
    have := abs_le.mp h1; rw [abs_le]; constructor <;> linarith
  have hv_le : |v| ≤ 3 := by
    have := abs_le.mp h2; rw [abs_le]; constructor <;> linarith
  have ht_le : |t| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have hu_sub : |u - t| ≤ ρ := by simpa [u] using h1
  have hv_sub : |v - t| ≤ ρ := by simpa [v] using h2
  have hgeom : u ^ k - v ^ k = (δ₁ - δ₂) * ∑ q ∈ Finset.range k, u ^ q * v ^ (k - 1 - q) := by
    have h := geom_sum₂_mul u v k
    have huv : u - v = δ₁ - δ₂ := by dsimp [u, v]; ring
    rw [huv] at h
    linarith
  have hkt : (k : ℝ) * t ^ (k - 1) = ∑ _q ∈ Finset.range k, t ^ (k - 1) := by
    simp
  have hfactor :
      u ^ k - v ^ k - (k : ℝ) * t ^ (k - 1) * (δ₁ - δ₂) =
        (δ₁ - δ₂) * ∑ q ∈ Finset.range k, (u ^ q * v ^ (k - 1 - q) - t ^ (k - 1)) := by
    rw [hgeom, hkt, Finset.sum_sub_distrib]
    ring
  have hterm (q : ℕ) (hq : q < k) :
      |u ^ q * v ^ (k - 1 - q) - t ^ (k - 1)| ≤ ((k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (k - 1) * ρ := by
    have hpow_diff (x : ℝ) (m : ℕ) (hx3 : |x| ≤ 3) (hxt : |x - t| ≤ ρ) :
        |x ^ m - t ^ m| ≤ (m : ℝ) * (3 : ℝ) ^ m * ρ := by
      cases m with
      | zero => simp
      | succ n =>
        have hg := geom_sum₂_mul x t (n + 1)
        have hsum_le :
            |∑ r ∈ Finset.range (n + 1), x ^ r * t ^ (n - r)| ≤
              ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n := by
          calc
            |∑ r ∈ Finset.range (n + 1), x ^ r * t ^ (n - r)|
              ≤ ∑ r ∈ Finset.range (n + 1), |x ^ r * t ^ (n - r)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r ∈ Finset.range (n + 1), (3 : ℝ) ^ n := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                rw [abs_mul, abs_pow, abs_pow]
                calc
                  |x| ^ r * |t| ^ (n - r) ≤ (3 : ℝ) ^ r * (3 : ℝ) ^ (n - r) :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx3 r)
                      (pow_le_pow_left₀ (abs_nonneg _) ht_le (n - r))
                      (by positivity) (by positivity)
                  _ = (3 : ℝ) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hrn]
            _ = ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n := by simp
        have heq : x ^ (n + 1) - t ^ (n + 1) =
            (x - t) * ∑ r ∈ Finset.range (n + 1), x ^ r * t ^ (n - r) := by
          rw [← hg, mul_comm]; simp only [Nat.add_sub_cancel]
        rw [heq, abs_mul]
        calc
          |x - t| * |∑ r ∈ Finset.range (n + 1), x ^ r * t ^ (n - r)|
            ≤ ρ * (((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n) :=
              mul_le_mul hxt hsum_le (abs_nonneg _) hρ0
          _ ≤ ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (n + 1) * ρ := by
              rw [pow_succ]
              have h3n : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n := by positivity
              nlinarith
    have hsplit : u ^ q * v ^ (k - 1 - q) - t ^ (k - 1) =
        (u ^ q - t ^ q) * v ^ (k - 1 - q) + t ^ q * (v ^ (k - 1 - q) - t ^ (k - 1 - q)) := by
      have ht : t ^ (k - 1) = t ^ q * t ^ (k - 1 - q) := by
        rw [← pow_add, show q + (k - 1 - q) = k - 1 by omega]
      rw [ht]
      ring
    rw [hsplit]
    have h1' := hpow_diff u q hu_le hu_sub
    have h2' := hpow_diff v (k - 1 - q) hv_le hv_sub
    have hsum_cast : (q : ℝ) + ((k - 1 - q : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q + (k - 1 - q) = k - 1)
    have hpow_add : (3 : ℝ) ^ q * (3 : ℝ) ^ (k - 1 - q) = (3 : ℝ) ^ (k - 1) := by
      rw [← pow_add, show q + (k - 1 - q) = k - 1 by omega]
    calc
      |(u ^ q - t ^ q) * v ^ (k - 1 - q) + t ^ q * (v ^ (k - 1 - q) - t ^ (k - 1 - q))|
        ≤ |(u ^ q - t ^ q) * v ^ (k - 1 - q)| + |t ^ q * (v ^ (k - 1 - q) - t ^ (k - 1 - q))| :=
          abs_add_le _ _
      _ = |u ^ q - t ^ q| * |v| ^ (k - 1 - q) + |t| ^ q * |v ^ (k - 1 - q) - t ^ (k - 1 - q)| := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow]
      _ ≤ ((q : ℝ) * (3 : ℝ) ^ q * ρ) * (3 : ℝ) ^ (k - 1 - q) +
          (3 : ℝ) ^ q * (((k - 1 - q : ℕ) : ℝ) * (3 : ℝ) ^ (k - 1 - q) * ρ) :=
          add_le_add
            (mul_le_mul h1' (pow_le_pow_left₀ (abs_nonneg _) hv_le _)
              (by positivity) (by positivity))
            (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht_le _) h2'
              (abs_nonneg _) (by positivity))
      _ = ((q : ℝ) + ((k - 1 - q : ℕ) : ℝ)) * ((3 : ℝ) ^ q * (3 : ℝ) ^ (k - 1 - q)) * ρ := by ring
      _ = ((k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (k - 1) * ρ := by rw [hsum_cast, hpow_add]
  rw [hfactor, abs_mul]
  calc
    |δ₁ - δ₂| * |∑ q ∈ Finset.range k, (u ^ q * v ^ (k - 1 - q) - t ^ (k - 1))|
      ≤ |δ₁ - δ₂| * ∑ q ∈ Finset.range k, |u ^ q * v ^ (k - 1 - q) - t ^ (k - 1)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |δ₁ - δ₂| * ∑ _q ∈ Finset.range k, (((k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (k - 1) * ρ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q hq ↦ hterm q (Finset.mem_range.mp hq)) (abs_nonneg _)
    _ = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (k - 1) * ρ * |δ₁ - δ₂| := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Lemma 3.4 (Quantitative packet correction, `lem:packet-correction`, sharp repair with
`1 ≤ B`)**: given `K ≥ 2`, `M ≥ 6`, `0 < η < 1/10`, `1 ≤ B`, and two probability measures
`(z₀, p₀), (z₁, p₁)` supported on at most `K + 2` points in `[0, B]` with matching moments
through degree `K`, for any `r` satisfying `eq:packet-explicit-size` there exist integer
non-control counts `n₀, n₁` differing from `r (1 - η) p_b` by at most `K + 1` (so at most
`K + 2` even if an atom coincides with a control node) and control displacements `δ : Fin K → ℝ`
with `‖δ‖_∞ ≤ 2 η⁻¹ (C_pc K)^K (K B^K / r) ≤ 1/2` such that the resulting `r`-point empirical
multisets have identical moments through degree `K` and lie in `[0, max B (5/2)]`. -/
theorem quantitative_packet_correction :
    ∃ C_pc : ℝ, 10 ≤ C_pc ∧
      ∀ {K M r : ℕ} {η B : ℝ} {z₀ z₁ p₀ p₁ : Fin (K + 2) → ℝ},
        2 ≤ K → 6 ≤ M → 0 < η → η < 1 / 10 → 1 ≤ B →
        (∀ i, z₀ i ∈ Set.Icc 0 B) → (∀ i, z₁ i ∈ Set.Icc 0 B) →
        (∀ i, 0 ≤ p₀ i) → (∀ i, 0 ≤ p₁ i) →
        (∑ i, p₀ i = 1) → (∑ i, p₁ i = 1) →
        (∀ k ≤ K, ∑ i, p₀ i * (z₀ i) ^ k = ∑ i, p₁ i * (z₁ i) ^ k) →
        (η⁻¹ * B ^ K * (C_pc * K) ^ (5 * K) ≤ r) →
        (4 * (K : ℝ) / η ≤ r) →
        let N : ℕ := Nat.floor (η * (r : ℝ) / (K : ℝ))
        ∃ (n₀ n₁ : Fin (K + 2) → ℕ) (δ : Fin K → ℝ),
          (∑ i, n₀ i + K * N = r) ∧
          (∑ i, n₁ i + K * N = r) ∧
          (∀ i, |(n₀ i : ℝ) - (r : ℝ) * (1 - η) * p₀ i| ≤ (K : ℝ) + 1) ∧
          (∀ i, |(n₁ i : ℝ) - (r : ℝ) * (1 - η) * p₁ i| ≤ (K : ℝ) + 1) ∧
          (∀ k ≤ K,
            (∑ i, (n₀ i : ℝ) * (z₀ i) ^ k) + (N : ℝ) * ∑ j : Fin K, (controlNode K j) ^ k =
            (∑ i, (n₁ i : ℝ) * (z₁ i) ^ k) + (N : ℝ) * ∑ j : Fin K, (controlNode K j + δ j) ^ k) ∧
          (∀ j : Fin K, |δ j| ≤ 2 * η⁻¹ * (C_pc * K) ^ K * ((K : ℝ) * B ^ K / (r : ℝ))) ∧
          (∀ j : Fin K, |δ j| ≤ 1 / 2) ∧
          (∀ j : Fin K, controlNode K j + δ j ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)) := by
  refine ⟨100, by norm_num, ?_⟩
  intro K M r η B z₀ z₁ p₀ p₁ hK hM hη0 hη1 hB1 hz₀ hz₁ hp₀ hp₁ hp₀sum hp₁sum hmatch hr1 hr2
  dsimp only
  set N : ℕ := Nat.floor (η * (r : ℝ) / (K : ℝ))
  have hKpos : (0 : ℝ) < K := by positivity
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hr_pos : (0 : ℝ) < r := by
    have : (0 : ℝ) < 4 * (K : ℝ) / η := by positivity
    linarith
  have hηrK_ge : (4 : ℝ) ≤ η * (r : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    have := (div_le_iff₀ hη0).mp hr2
    linarith
  have hN_le : (N : ℝ) ≤ η * (r : ℝ) / (K : ℝ) := Nat.floor_le (by positivity)
  have hN_gt : η * (r : ℝ) / (K : ℝ) - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (η * (r : ℝ) / (K : ℝ))
    linarith
  have hKN_le_r : K * N ≤ r := by
    have hreal : ((K * N : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      have h1 : (K : ℝ) * (N : ℝ) ≤ η * (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN_le hKpos.le
        rwa [mul_div_cancel₀ _ (ne_of_gt hKpos)] at this
      nlinarith
    exact_mod_cast hreal
  set R : ℕ := r - K * N
  set w : ℝ := (N : ℝ) / (r : ℝ)
  have hw_hi : w ≤ η / (K : ℝ) := by
    dsimp [w]
    rw [div_le_div_iff₀ hr_pos hKpos]
    have := mul_le_mul_of_nonneg_left hN_le hKpos.le
    rw [mul_div_cancel₀ _ (ne_of_gt hKpos)] at this
    linarith
  have hw_lo : η / (2 * (K : ℝ)) ≤ w := by
    dsimp [w]
    have hN_ge_half : η * (r : ℝ) / (2 * (K : ℝ)) ≤ (N : ℝ) := by
      have : η * (r : ℝ) / (2 * (K : ℝ)) = (η * (r : ℝ) / (K : ℝ)) / 2 := by ring
      linarith
    rw [le_div_iff₀ hr_pos]
    have : η / (2 * (K : ℝ)) * (r : ℝ) = η * (r : ℝ) / (2 * (K : ℝ)) := by ring
    linarith
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_lo
  have hR_close : |(R : ℝ) - (1 - η) * (r : ℝ)| < (K : ℝ) := by
    have hRcast : (R : ℝ) = (r : ℝ) - (K : ℝ) * (N : ℝ) := by
      rw [Nat.cast_sub hKN_le_r]; push_cast; rfl
    rw [hRcast, abs_lt]
    have hKN_le : (K : ℝ) * (N : ℝ) ≤ η * (r : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN_le hKpos.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hKpos)] at this
    have hKN_gt : η * (r : ℝ) - (K : ℝ) < (K : ℝ) * (N : ℝ) := by
      have := mul_lt_mul_of_pos_left hN_gt hKpos
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hKpos), mul_one] at this
      linarith
    constructor <;> linarith
  -- Round base counts for `b = 0, 1`.
  obtain ⟨n₀, hn₀sum, hn₀close⟩ := exists_round_counts R p₀ hp₀ hp₀sum
  obtain ⟨n₁, hn₁sum, hn₁close⟩ := exists_round_counts R p₁ hp₁ hp₁sum
  have hclose0 (i : Fin (K + 2)) : |(n₀ i : ℝ) - (r : ℝ) * (1 - η) * p₀ i| ≤ (K : ℝ) + 1 := by
    have hp_le1 : p₀ i ≤ 1 := by
      rw [← hp₀sum]
      exact Finset.single_le_sum (fun j _ ↦ hp₀ j) (Finset.mem_univ i)
    have hsplit : (n₀ i : ℝ) - (r : ℝ) * (1 - η) * p₀ i =
        ((n₀ i : ℝ) - (R : ℝ) * p₀ i) + ((R : ℝ) - (1 - η) * (r : ℝ)) * p₀ i := by ring
    rw [hsplit]
    calc
      |((n₀ i : ℝ) - (R : ℝ) * p₀ i) + ((R : ℝ) - (1 - η) * (r : ℝ)) * p₀ i|
        ≤ |(n₀ i : ℝ) - (R : ℝ) * p₀ i| + |((R : ℝ) - (1 - η) * (r : ℝ)) * p₀ i| := abs_add_le _ _
      _ = |(n₀ i : ℝ) - (R : ℝ) * p₀ i| + |(R : ℝ) - (1 - η) * (r : ℝ)| * p₀ i := by
          rw [abs_mul, abs_of_nonneg (hp₀ i)]
      _ ≤ 1 + (K : ℝ) * 1 :=
          add_le_add (hn₀close i).le (mul_le_mul hR_close.le hp_le1 (hp₀ i) (by positivity))
      _ = (K : ℝ) + 1 := by ring
  have hclose1 (i : Fin (K + 2)) : |(n₁ i : ℝ) - (r : ℝ) * (1 - η) * p₁ i| ≤ (K : ℝ) + 1 := by
    have hp_le1 : p₁ i ≤ 1 := by
      rw [← hp₁sum]
      exact Finset.single_le_sum (fun j _ ↦ hp₁ j) (Finset.mem_univ i)
    have hsplit : (n₁ i : ℝ) - (r : ℝ) * (1 - η) * p₁ i =
        ((n₁ i : ℝ) - (R : ℝ) * p₁ i) + ((R : ℝ) - (1 - η) * (r : ℝ)) * p₁ i := by ring
    rw [hsplit]
    calc
      |((n₁ i : ℝ) - (R : ℝ) * p₁ i) + ((R : ℝ) - (1 - η) * (r : ℝ)) * p₁ i|
        ≤ |(n₁ i : ℝ) - (R : ℝ) * p₁ i| + |((R : ℝ) - (1 - η) * (r : ℝ)) * p₁ i| := abs_add_le _ _
      _ = |(n₁ i : ℝ) - (R : ℝ) * p₁ i| + |(R : ℝ) - (1 - η) * (r : ℝ)| * p₁ i := by
          rw [abs_mul, abs_of_nonneg (hp₁ i)]
      _ ≤ 1 + (K : ℝ) * 1 :=
          add_le_add (hn₁close i).le (mul_le_mul hR_close.le hp_le1 (hp₁ i) (by positivity))
      _ = (K : ℝ) + 1 := by ring
  -- Rounding moment discrepancy vector `e : Fin K → ℝ` (`eq:rounding-error`).
  let e : Fin K → ℝ := fun k ↦
    ((∑ i, (n₁ i : ℝ) * (z₁ i) ^ ((k : ℕ) + 1)) -
     (∑ i, (n₀ i : ℝ) * (z₀ i) ^ ((k : ℕ) + 1))) / (r : ℝ)
  have he_bound (k : Fin K) : |e k| ≤ 4 * (K : ℝ) * B ^ K / (r : ℝ) := by
    have hk_le : (k : ℕ) + 1 ≤ K := k.isLt
    have hideal := hmatch ((k : ℕ) + 1) hk_le
    have hsub :
        (∑ i, (n₁ i : ℝ) * (z₁ i) ^ ((k : ℕ) + 1)) -
        (∑ i, (n₀ i : ℝ) * (z₀ i) ^ ((k : ℕ) + 1)) =
        (∑ i, ((n₁ i : ℝ) - (R : ℝ) * p₁ i) * (z₁ i) ^ ((k : ℕ) + 1)) -
        (∑ i, ((n₀ i : ℝ) - (R : ℝ) * p₀ i) * (z₀ i) ^ ((k : ℕ) + 1)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hideal]
      ring
    have hz_pow (x : ℝ) (hx : x ∈ Set.Icc 0 B) : |x ^ ((k : ℕ) + 1)| ≤ B ^ K := by
      rw [abs_of_nonneg (pow_nonneg hx.1 _)]
      exact (pow_le_pow_left₀ hx.1 hx.2 _).trans (pow_le_pow_right₀ hB1 hk_le)
    have hb1 :
        |∑ i, ((n₁ i : ℝ) - (R : ℝ) * p₁ i) * (z₁ i) ^ ((k : ℕ) + 1)| ≤
          ((K + 2 : ℕ) : ℝ) * B ^ K := by
      calc
        |∑ i, ((n₁ i : ℝ) - (R : ℝ) * p₁ i) * (z₁ i) ^ ((k : ℕ) + 1)|
          ≤ ∑ i, |((n₁ i : ℝ) - (R : ℝ) * p₁ i) * (z₁ i) ^ ((k : ℕ) + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (K + 2), B ^ K := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            calc
              |(n₁ i : ℝ) - (R : ℝ) * p₁ i| * |(z₁ i) ^ ((k : ℕ) + 1)|
                ≤ 1 * B ^ K := mul_le_mul (hn₁close i).le (hz_pow _ (hz₁ i))
                  (abs_nonneg _) zero_le_one
              _ = B ^ K := one_mul _
        _ = ((K + 2 : ℕ) : ℝ) * B ^ K := by simp
    have hb0 :
        |∑ i, ((n₀ i : ℝ) - (R : ℝ) * p₀ i) * (z₀ i) ^ ((k : ℕ) + 1)| ≤
          ((K + 2 : ℕ) : ℝ) * B ^ K := by
      calc
        |∑ i, ((n₀ i : ℝ) - (R : ℝ) * p₀ i) * (z₀ i) ^ ((k : ℕ) + 1)|
          ≤ ∑ i, |((n₀ i : ℝ) - (R : ℝ) * p₀ i) * (z₀ i) ^ ((k : ℕ) + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (K + 2), B ^ K := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            calc
              |(n₀ i : ℝ) - (R : ℝ) * p₀ i| * |(z₀ i) ^ ((k : ℕ) + 1)|
                ≤ 1 * B ^ K := mul_le_mul (hn₀close i).le (hz_pow _ (hz₀ i))
                  (abs_nonneg _) zero_le_one
              _ = B ^ K := one_mul _
        _ = ((K + 2 : ℕ) : ℝ) * B ^ K := by simp
    dsimp [e]
    rw [hsub, abs_div, abs_of_pos hr_pos]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    calc
      |(∑ i, ((n₁ i : ℝ) - (R : ℝ) * p₁ i) * (z₁ i) ^ ((k : ℕ) + 1)) -
        (∑ i, ((n₀ i : ℝ) - (R : ℝ) * p₀ i) * (z₀ i) ^ ((k : ℕ) + 1))|
        ≤ |∑ i, ((n₁ i : ℝ) - (R : ℝ) * p₁ i) * (z₁ i) ^ ((k : ℕ) + 1)| +
          |∑ i, ((n₀ i : ℝ) - (R : ℝ) * p₀ i) * (z₀ i) ^ ((k : ℕ) + 1)| := abs_sub _ _
      _ ≤ 2 * ((K + 2 : ℕ) : ℝ) * B ^ K := by linarith
      _ ≤ 4 * (K : ℝ) * B ^ K := by
          have hBK : 0 ≤ B ^ K := by positivity
          push_cast
          nlinarith
  -- Jacobian `A_{k,j} = w * (k + 1) * t_j^k` and its exact inverse `Ainv` via Lagrange basis.
  let t : Fin K → ℝ := controlNode K
  have ht_bounds (j : Fin K) : 1 < t j ∧ t j < 2 := by
    dsimp [t, controlNode]
    have h1 : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) / ((K : ℝ) + 1) := by positivity
    have h2 : ((j : ℕ) + 1 : ℝ) / ((K : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : (j : ℕ) + 1 < K + 1)
    exact ⟨by linarith, by linarith⟩
  have ht_inj : Set.InjOn t (Finset.univ : Finset (Fin K)) := by
    intro a _ b _ hab
    dsimp [t, controlNode] at hab
    have h1 : ((a : ℕ) + 1 : ℝ) = ((b : ℕ) + 1 : ℝ) := by
      have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
      have := add_left_cancel hab
      exact (div_left_inj₀ hK1).mp this
    exact Fin.ext (by exact_mod_cast (by linarith : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ)))
  let A : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun k j ↦ w * ((k : ℕ) + 1 : ℝ) * (t j) ^ (k : ℕ)
  let Ainv : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun j k ↦ (w * ((k : ℕ) + 1 : ℝ))⁻¹ * (Lagrange.basis Finset.univ t j).coeff k
  have hAinvA : Ainv * A = 1 := by
    ext j j'
    simp only [Matrix.mul_apply, Ainv, A, Matrix.of_apply, Matrix.one_apply]
    have hcancel (k : Fin K) :
        (w * ((k : ℕ) + 1 : ℝ))⁻¹ * (Lagrange.basis Finset.univ t j).coeff k *
          (w * ((k : ℕ) + 1 : ℝ) * (t j') ^ (k : ℕ)) =
        (Lagrange.basis Finset.univ t j).coeff k * (t j') ^ (k : ℕ) := by
      have hne : w * ((k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    simp_rw [hcancel]
    have hdeg : (Lagrange.basis Finset.univ t j).natDegree < K := by
      rw [Lagrange.natDegree_basis ht_inj (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    have heval :
        ∑ k : Fin K, (Lagrange.basis Finset.univ t j).coeff k * (t j') ^ (k : ℕ) =
          (Lagrange.basis Finset.univ t j).eval (t j') := by
      rw [Polynomial.eval_eq_sum_range' hdeg]
      exact Fin.sum_univ_eq_sum_range
        (fun i ↦ (Lagrange.basis Finset.univ t j).coeff i * (t j') ^ i) K
    rw [heval]
    by_cases hjj : j = j'
    · subst hjj; simp [Lagrange.eval_basis_self ht_inj]
    · simp [hjj, Lagrange.eval_basis_of_ne hjj]
  have hAinv_row (j : Fin K) :
      ∑ k : Fin K, |Ainv j k| ≤ η⁻¹ * (18 * (K : ℝ)) ^ K := by
    have hfac :
        Lagrange.basis Finset.univ t j =
        C (∏ l ∈ Finset.univ.erase j, (t j - t l)⁻¹) *
          ∏ l ∈ Finset.univ.erase j, (X - C (t l)) := by
      rw [Lagrange.basis, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [Lagrange.basisDivisor, mul_comm]
    have hdenom :
        ∏ l ∈ Finset.univ.erase j, |t j - t l|⁻¹ ≤ ((K : ℝ) + 1) ^ (K - 1) := by
      have hcard : (Finset.univ.erase j : Finset (Fin K)).card = K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l hl ↦ ?_
      have hne : (j : ℕ) ≠ (l : ℕ) := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h.symm)
      have hdiff : |t j - t l| = |((j : ℤ) - (l : ℤ) : ℝ)| / ((K : ℝ) + 1) := by
        dsimp [t, controlNode]
        rw [show (1 + ((j : ℕ) + 1 : ℝ) / ((K : ℝ) + 1)) -
            (1 + ((l : ℕ) + 1 : ℝ) / ((K : ℝ) + 1)) =
            (((j : ℤ) - (l : ℤ) : ℝ)) / ((K : ℝ) + 1) by push_cast; ring,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
      have hge1 : (1 : ℝ) ≤ |((j : ℤ) - (l : ℤ) : ℝ)| := by
        have hz : ((j : ℤ) - (l : ℤ)) ≠ 0 := by omega
        exact_mod_cast Int.one_le_abs hz
      rw [hdiff, inv_div]
      exact div_le_self (by positivity) hge1
    have hnum :
        ∑ k : Fin K, |(∏ l ∈ Finset.univ.erase j, (X - C (t l))).coeff k| ≤ (3 : ℝ) ^ (K - 1) := by
      have hcard : (Finset.univ.erase j : Finset (Fin K)).card = K - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      let Q : Polynomial ℝ := ∏ l ∈ Finset.univ.erase j, (X - C (t l))
      change ∑ k : Fin K, |Q.coeff k| ≤ (3 : ℝ) ^ (K - 1)
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ |Q.coeff i|) K,
        show K = (Finset.univ.erase j).card + 1 by omega]
      refine (sum_abs_coeff_prod_X_sub_C (Finset.univ.erase j) t).trans ?_
      rw [Nat.add_sub_cancel, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ ?_
      have hlt := ht_bounds l
      rw [abs_of_pos (by linarith)]
      linarith
    have hcoeff_sum :
        ∑ k : Fin K, |(Lagrange.basis Finset.univ t j).coeff k| ≤
          ((K : ℝ) + 1) ^ (K - 1) * (3 : ℝ) ^ (K - 1) := by
      have hrewrite (k : Fin K) :
          |(Lagrange.basis Finset.univ t j).coeff k| =
          (∏ l ∈ Finset.univ.erase j, |t j - t l|⁻¹) *
            |(∏ l ∈ Finset.univ.erase j, (X - C (t l))).coeff k| := by
        rw [hfac, Polynomial.coeff_C_mul, abs_mul, Finset.abs_prod]
        congr 1
        exact Finset.prod_congr rfl fun l _ ↦ abs_inv _
      simp_rw [hrewrite, ← Finset.mul_sum]
      exact mul_le_mul hdenom hnum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    calc
      ∑ k : Fin K, |Ainv j k|
        ≤ ∑ k : Fin K, w⁻¹ * |(Lagrange.basis Finset.univ t j).coeff k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp [Ainv]
          rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < w * ((k : ℕ) + 1 : ℝ)),
            mul_inv]
          have hk1 : (((k : ℕ) + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
            have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _; linarith)
          have := mul_le_mul_of_nonneg_left hk1 (inv_nonneg.mpr hw_pos.le)
          rw [mul_one] at this
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = w⁻¹ * ∑ k : Fin K, |(Lagrange.basis Finset.univ t j).coeff k| := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (K : ℝ) / η) * (((K : ℝ) + 1) ^ (K - 1) * (3 : ℝ) ^ (K - 1)) := by
          have hwinv : w⁻¹ ≤ 2 * (K : ℝ) / η :=
            (inv_anti₀ (by positivity : 0 < η / (2 * (K : ℝ))) hw_lo).trans_eq
              (inv_div η (2 * (K : ℝ)))
          exact mul_le_mul hwinv hcoeff_sum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (by positivity)
      _ ≤ η⁻¹ * (18 * (K : ℝ)) ^ K := by
          have hK1_le : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
          have hstep :
              ((K : ℝ) + 1) ^ (K - 1) * (3 : ℝ) ^ (K - 1) ≤ (6 * (K : ℝ)) ^ (K - 1) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by linarith) (K - 1)
          have hpowK : (2 * (K : ℝ)) * (6 * (K : ℝ)) ^ (K - 1) ≤ (18 * (K : ℝ)) ^ K := by
            have hKeq : (K - 1) + 1 = K := by omega
            calc
              (2 * (K : ℝ)) * (6 * (K : ℝ)) ^ (K - 1)
                ≤ (18 * (K : ℝ)) * (18 * (K : ℝ)) ^ (K - 1) :=
                  mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _)
                    (by positivity) (by positivity)
              _ = (18 * (K : ℝ)) ^ ((K - 1) + 1) := (pow_succ' _ _).symm
              _ = (18 * (K : ℝ)) ^ K := congrArg ((18 * (K : ℝ)) ^ ·) hKeq
          rw [div_eq_mul_inv, mul_comm (2 * (K : ℝ)) η⁻¹, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans hpowK) (by positivity)
  -- Helper: sup-norm of `Ainv *ᵥ v`.
  have hAinv_mulVec (v : Fin K → ℝ) :
      ‖Ainv *ᵥ v‖ ≤ η⁻¹ * (18 * (K : ℝ)) ^ K * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Matrix.mulVec, dotProduct]
    calc
      ‖∑ k : Fin K, Ainv j k * v k‖
        ≤ ∑ k : Fin K, ‖Ainv j k * v k‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin K, |Ainv j k| * ‖v‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)
      _ = (∑ k : Fin K, |Ainv j k|) * ‖v‖ := by rw [← Finset.sum_mul]
      _ ≤ η⁻¹ * (18 * (K : ℝ)) ^ K * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hAinv_row j) (norm_nonneg v)
  -- Nonlinear system `G(δ)_k = w ∑_j ((t_j + δ_j)^(k+1) - t_j^(k+1))` and Newton map `T`.
  let G : (Fin K → ℝ) → (Fin K → ℝ) := fun δ k ↦
    w * ∑ j : Fin K, ((t j + δ j) ^ ((k : ℕ) + 1) - (t j) ^ ((k : ℕ) + 1))
  let T : (Fin K → ℝ) → (Fin K → ℝ) := fun δ ↦ -(Ainv *ᵥ e) + δ - Ainv *ᵥ G δ
  -- Radius `ρ = ((20 * K)^(3 * K))⁻¹`.
  set ρ : ℝ := ((20 * (K : ℝ)) ^ (3 * K))⁻¹
  have hρ_pos : 0 < ρ := by positivity
  have hρ_half : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have h40 : (40 : ℝ) ≤ 20 * (K : ℝ) := by linarith
    have h6 : 6 ≤ 3 * K := by omega
    calc
      (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      _ ≤ (40 : ℝ) ^ 6 := by norm_num
      _ ≤ (40 : ℝ) ^ (3 * K) := pow_le_pow_right₀ (by norm_num) h6
      _ ≤ (20 * (K : ℝ)) ^ (3 * K) := pow_le_pow_left₀ (by positivity) h40 _
  -- Initial step bound `L₀ = ‖Ainv *ᵥ e‖ ≤ min(ρ/2, η⁻¹ (100 K)^K (K B^K / r))`.
  have hL0_le : ‖Ainv *ᵥ e‖ ≤ η⁻¹ * (100 * (K : ℝ)) ^ K * ((K : ℝ) * B ^ K / (r : ℝ)) := by
    have he_norm : ‖e‖ ≤ 4 * (K : ℝ) * B ^ K / (r : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k; simpa [Real.norm_eq_abs] using he_bound k
    calc
      ‖Ainv *ᵥ e‖ ≤ η⁻¹ * (18 * (K : ℝ)) ^ K * (4 * (K : ℝ) * B ^ K / (r : ℝ)) :=
        (hAinv_mulVec e).trans (mul_le_mul_of_nonneg_left he_norm (by positivity))
      _ = η⁻¹ * (4 * (18 * (K : ℝ)) ^ K) * ((K : ℝ) * B ^ K / (r : ℝ)) := by ring
      _ ≤ η⁻¹ * (100 * (K : ℝ)) ^ K * ((K : ℝ) * B ^ K / (r : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          have h4 : (4 : ℝ) ≤ (100 / 18 : ℝ) ^ K := by
            calc
              (4 : ℝ) ≤ (100 / 18 : ℝ) ^ 2 := by norm_num
              _ ≤ (100 / 18 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
          have hrew : (100 * (K : ℝ)) ^ K = (100 / 18 : ℝ) ^ K * (18 * (K : ℝ)) ^ K := by
            rw [← mul_pow]; congr 1; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hL0_half_ρ : ‖Ainv *ᵥ e‖ ≤ ρ / 2 := by
    have hK_pow : (K : ℝ) * (100 * (K : ℝ)) ^ K * (20 * (K : ℝ)) ^ (3 * K) * 2 ≤
        (100 * (K : ℝ)) ^ (5 * K) := by
      have h1 : (20 * (K : ℝ)) ^ (3 * K) ≤ (100 * (K : ℝ)) ^ (3 * K) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 : 2 * (K : ℝ) ≤ (100 * (K : ℝ)) ^ K := by
        calc
          2 * (K : ℝ) ≤ 100 * (K : ℝ) := by linarith
          _ = (100 * (K : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (100 * (K : ℝ)) ^ K := pow_le_pow_right₀ (by linarith) (by omega)
      calc
        (K : ℝ) * (100 * (K : ℝ)) ^ K * (20 * (K : ℝ)) ^ (3 * K) * 2
          = (2 * (K : ℝ)) * (100 * (K : ℝ)) ^ K * (20 * (K : ℝ)) ^ (3 * K) := by ring
        _ ≤ (100 * (K : ℝ)) ^ K * (100 * (K : ℝ)) ^ K * (100 * (K : ℝ)) ^ (3 * K) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) h1
              (by positivity) (by positivity)
        _ = (100 * (K : ℝ)) ^ (5 * K) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      ‖Ainv *ᵥ e‖ ≤ η⁻¹ * (100 * (K : ℝ)) ^ K * ((K : ℝ) * B ^ K / (r : ℝ)) := hL0_le
      _ ≤ ρ / 2 := by
          dsimp [ρ]
          rw [show η⁻¹ * (100 * (K : ℝ)) ^ K * ((K : ℝ) * B ^ K / (r : ℝ)) =
              (η⁻¹ * B ^ K * ((K : ℝ) * (100 * (K : ℝ)) ^ K)) / (r : ℝ) by ring,
            div_le_iff₀ hr_pos]
          rw [show ((20 * (K : ℝ)) ^ (3 * K))⁻¹ / 2 * (r : ℝ) =
              (r : ℝ) / (2 * (20 * (K : ℝ)) ^ (3 * K)) by ring,
            le_div_iff₀ (by positivity)]
          calc
            η⁻¹ * B ^ K * ((K : ℝ) * (100 * (K : ℝ)) ^ K) * (2 * (20 * (K : ℝ)) ^ (3 * K))
              = η⁻¹ * B ^ K * ((K : ℝ) * (100 * (K : ℝ)) ^ K * (20 * (K : ℝ)) ^ (3 * K) * 2) := by
                ring
            _ ≤ η⁻¹ * B ^ K * (100 * (K : ℝ)) ^ (5 * K) :=
                mul_le_mul_of_nonneg_left hK_pow (by positivity)
            _ ≤ (r : ℝ) := hr1
  -- Show `T` is `(1/2)`-Lipschitz on `Metric.closedBall 0 ρ`.
  let sBall : Set (Fin K → ℝ) := Metric.closedBall 0 ρ
  have hT_lip : ∀ δ₁ ∈ sBall, ∀ δ₂ ∈ sBall, ‖T δ₁ - T δ₂‖ ≤ (1 / 2 : ℝ) * ‖δ₁ - δ₂‖ := by
    intro δ₁ hδ₁ δ₂ hδ₂
    have h1_le : ∀ j, |δ₁ j| ≤ ρ := fun j ↦ by
      have := norm_le_pi_norm δ₁ j
      rw [Metric.mem_closedBall, dist_zero_right] at hδ₁
      simpa [Real.norm_eq_abs] using this.trans hδ₁
    have h2_le : ∀ j, |δ₂ j| ≤ ρ := fun j ↦ by
      have := norm_le_pi_norm δ₂ j
      rw [Metric.mem_closedBall, dist_zero_right] at hδ₂
      simpa [Real.norm_eq_abs] using this.trans hδ₂
    have hTdiff : T δ₁ - T δ₂ = Ainv *ᵥ (A *ᵥ (δ₁ - δ₂) - (G δ₁ - G δ₂)) := by
      have hId : Ainv *ᵥ (A *ᵥ (δ₁ - δ₂)) = δ₁ - δ₂ := by
        rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
      dsimp [T]
      rw [Matrix.mulVec_sub, hId, Matrix.mulVec_sub]
      abel
    have hrem : ‖A *ᵥ (δ₁ - δ₂) - (G δ₁ - G δ₂)‖ ≤
        η * (K : ℝ) ^ 2 * (3 : ℝ) ^ K * ρ * ‖δ₁ - δ₂‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      have hentry :
          (A *ᵥ (δ₁ - δ₂) - (G δ₁ - G δ₂)) k =
          - w * ∑ j : Fin K,
              ((t j + δ₁ j) ^ ((k : ℕ) + 1) - (t j + δ₂ j) ^ ((k : ℕ) + 1) -
                (((k : ℕ) + 1 : ℕ) : ℝ) * (t j) ^ (k : ℕ) * (δ₁ j - δ₂ j)) := by
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, A, G, Matrix.of_apply,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      rw [Real.norm_eq_abs, hentry, abs_mul, abs_neg, abs_of_pos hw_pos]
      calc
        w * |∑ j : Fin K, ((t j + δ₁ j) ^ ((k : ℕ) + 1) - (t j + δ₂ j) ^ ((k : ℕ) + 1) -
            (((k : ℕ) + 1 : ℕ) : ℝ) * (t j) ^ (k : ℕ) * (δ₁ j - δ₂ j))|
          ≤ w * ∑ j : Fin K, |(t j + δ₁ j) ^ ((k : ℕ) + 1) - (t j + δ₂ j) ^ ((k : ℕ) + 1) -
              (((k : ℕ) + 1 : ℕ) : ℝ) * (t j) ^ (k : ℕ) * (δ₁ j - δ₂ j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw_pos.le
        _ ≤ w * ∑ _j : Fin K,
              ((K : ℝ) * (K : ℝ) * (3 : ℝ) ^ K * ρ * ‖δ₁ - δ₂‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hw_pos.le
            have hmv := pow_sub_linear_bound (k := (k : ℕ) + 1) (by omega)
              (ht_bounds j).1.le (ht_bounds j).2.le hρ_half (h1_le j) (h2_le j)
            simp only [Nat.add_sub_cancel] at hmv
            have hk1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt
            have hk0 : ((k : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt.le
            have h3k : (3 : ℝ) ^ (k : ℕ) ≤ (3 : ℝ) ^ K :=
              pow_le_pow_right₀ (by norm_num) k.isLt.le
            have hδj : |δ₁ j - δ₂ j| ≤ ‖δ₁ - δ₂‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (δ₁ - δ₂) j
            refine hmv.trans ?_
            have hprod :
                (((k : ℕ) + 1 : ℕ) : ℝ) * ((k : ℕ) : ℝ) * (3 : ℝ) ^ (k : ℕ) ≤
                  (K : ℝ) * (K : ℝ) * (3 : ℝ) ^ K :=
              mul_le_mul (mul_le_mul hk1 hk0 (Nat.cast_nonneg _) hKpos.le) h3k
                (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hprod hρ_pos.le) hδj
              (abs_nonneg _) (by positivity)
        _ = (w * (K : ℝ)) * ((K : ℝ) ^ 2 * (3 : ℝ) ^ K * ρ * ‖δ₁ - δ₂‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ η * ((K : ℝ) ^ 2 * (3 : ℝ) ^ K * ρ * ‖δ₁ - δ₂‖) := by
            have hwK : w * (K : ℝ) ≤ η := by
              have := mul_le_mul_of_nonneg_right hw_hi hKpos.le
              rwa [div_mul_cancel₀ _ (ne_of_gt hKpos)] at this
            exact mul_le_mul_of_nonneg_right hwK (by positivity)
        _ = η * (K : ℝ) ^ 2 * (3 : ℝ) ^ K * ρ * ‖δ₁ - δ₂‖ := by ring
    have hcoeff_half : (18 * (K : ℝ)) ^ K * (K : ℝ) ^ 2 * (3 : ℝ) ^ K * ρ ≤ 1 / 2 := by
      dsimp [ρ]
      rw [mul_inv_le_iff₀ (by positivity)]
      have h54 : (18 * (K : ℝ)) ^ K * (3 : ℝ) ^ K = (54 * (K : ℝ)) ^ K := by
        rw [← mul_pow]; congr 1; ring
      have hK2_le : (K : ℝ) ^ 2 ≤ (5 * (K : ℝ)) ^ K := by
        calc
          (K : ℝ) ^ 2 ≤ (5 * (K : ℝ)) ^ 2 := pow_le_pow_left₀ hKpos.le (by linarith) 2
          _ ≤ (5 * (K : ℝ)) ^ K := pow_le_pow_right₀ (by linarith) hK
      have h270 : (270 : ℝ) * (K : ℝ) ^ 2 ≤ (20 * (K : ℝ)) ^ 3 / 2 := by
        -- Actually `270 K^2 ≤ 4000 K^3` for `K ≥ 2`!
        nlinarith
      calc
        (18 * (K : ℝ)) ^ K * (K : ℝ) ^ 2 * (3 : ℝ) ^ K
          = (54 * (K : ℝ)) ^ K * (K : ℝ) ^ 2 := by rw [← h54]; ring
        _ ≤ (54 * (K : ℝ)) ^ K * (5 * (K : ℝ)) ^ K :=
            mul_le_mul_of_nonneg_left hK2_le (by positivity)
        _ = (270 * (K : ℝ) ^ 2) ^ K := by rw [← mul_pow]; congr 1; ring
        _ ≤ (20 * (K : ℝ)) ^ (3 * K) / 2 := by
            have hle1 : (270 * (K : ℝ) ^ 2) ^ K ≤ ((20 * (K : ℝ)) ^ 3 / 2) ^ K :=
              pow_le_pow_left₀ (by positivity) h270 K
            have hle2 : ((20 * (K : ℝ)) ^ 3 / 2) ^ K =
                (20 * (K : ℝ)) ^ (3 * K) / (2 : ℝ) ^ K := by
              rw [div_pow, ← pow_mul]
            have h2K : (2 : ℝ) ≤ (2 : ℝ) ^ K :=
              le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
            refine hle1.trans (hle2.le.trans ?_)
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2K
        _ = 1 / 2 * (20 * (K : ℝ)) ^ (3 * K) := by ring
    rw [hTdiff]
    calc
      ‖Ainv *ᵥ (A *ᵥ (δ₁ - δ₂) - (G δ₁ - G δ₂))‖
        ≤ η⁻¹ * (18 * (K : ℝ)) ^ K * (η * (K : ℝ) ^ 2 * (3 : ℝ) ^ K * ρ * ‖δ₁ - δ₂‖) :=
          (hAinv_mulVec _).trans (mul_le_mul_of_nonneg_left hrem (by positivity))
      _ = ((18 * (K : ℝ)) ^ K * (K : ℝ) ^ 2 * (3 : ℝ) ^ K * ρ) * ‖δ₁ - δ₂‖ := by
          field_simp [ne_of_gt hη0]
      _ ≤ (1 / 2 : ℝ) * ‖δ₁ - δ₂‖ :=
          mul_le_mul_of_nonneg_right hcoeff_half (norm_nonneg _)
  have hT0 : T 0 = -(Ainv *ᵥ e) := by
    have hG0 : G 0 = 0 := by ext k; simp [G]
    simp [T, hG0]
  have hmaps : Set.MapsTo T sBall sBall := by
    intro δ hδ
    have hδ_le : ‖δ‖ ≤ ρ := by rwa [Metric.mem_closedBall, dist_zero_right] at hδ
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0mem : (0 : Fin K → ℝ) ∈ sBall := Metric.mem_closedBall_self hρ_pos.le
    calc
      ‖T δ‖ = ‖T 0 + (T δ - T 0)‖ := by abel_nf
      _ ≤ ‖T 0‖ + ‖T δ - T 0‖ := norm_add_le _ _
      _ ≤ ‖Ainv *ᵥ e‖ + (1 / 2 : ℝ) * ‖δ - 0‖ := by
          have hlip := hT_lip δ hδ 0 h0mem
          have hn0 : ‖T 0‖ = ‖Ainv *ᵥ e‖ := by rw [hT0, norm_neg]
          linarith
      _ ≤ ρ / 2 + (1 / 2 : ℝ) * ρ := by rw [sub_zero]; linarith
      _ = ρ := by ring
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T sBall sBall) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa [Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  have hcomplete : IsComplete sBall := Metric.isClosed_closedBall.isComplete
  obtain ⟨δ, hδ_mem, hδ_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' hcomplete hmaps (Metric.mem_closedBall_self hρ_pos.le)
      (edist_ne_top _ _)
  -- Verify `G δ = -e` from `T δ = δ`.
  have hG_eq : G δ = -e := by
    have h1 : Ainv *ᵥ (e + G δ) = 0 := by
      have hfix : -(Ainv *ᵥ e) + δ - Ainv *ᵥ G δ = δ := hδ_fix
      rw [Matrix.mulVec_add]
      ext j
      have hj := congrFun hfix j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hj
      simp only [Pi.add_apply, Pi.zero_apply]
      linarith
    have hAAinv : A * Ainv = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin K))).mp hAinvA
    have h2 : e + G δ = 0 := by
      have := congrArg (A *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact eq_neg_of_add_eq_zero_right h2
  -- Displacement bound `‖δ‖ ≤ 2 ‖Ainv *ᵥ e‖`.
  have hδ_norm : ‖δ‖ ≤ 2 * ‖Ainv *ᵥ e‖ := by
    have h0mem : (0 : Fin K → ℝ) ∈ sBall := Metric.mem_closedBall_self hρ_pos.le
    have h1 : ‖δ‖ ≤ ‖Ainv *ᵥ e‖ + (1 / 2 : ℝ) * ‖δ‖ := by
      calc
        ‖δ‖ = ‖T δ‖ := by rw [hδ_fix]
        _ = ‖T 0 + (T δ - T 0)‖ := by abel_nf
        _ ≤ ‖T 0‖ + ‖T δ - T 0‖ := norm_add_le _ _
        _ ≤ ‖Ainv *ᵥ e‖ + (1 / 2 : ℝ) * ‖δ‖ := by
            have hlip := hT_lip δ hδ_mem 0 h0mem
            rw [sub_zero] at hlip
            have hn0 : ‖T 0‖ = ‖Ainv *ᵥ e‖ := by rw [hT0, norm_neg]
            linarith
    linarith
  have hδ_half : ‖δ‖ ≤ 1 / 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hδ_mem
    exact hδ_mem.trans hρ_half
  refine ⟨n₀, n₁, δ, ?_, ?_, hclose0, hclose1, ?_, ?_, ?_, ?_⟩
  · rw [hn₀sum]; omega
  · rw [hn₁sum]; omega
  · intro k hk
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, hn₀sum, hn₁sum]
    | succ m =>
      have hm_lt : m < K := by omega
      have hGm := congrFun hG_eq ⟨m, hm_lt⟩
      simp only [G, e, Pi.neg_apply, w] at hGm
      have hscaled := congrArg (fun x ↦ (r : ℝ) * x) hGm
      have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
      field_simp [hrne] at hscaled
      simp only [Finset.sum_sub_distrib, mul_sub] at hscaled
      linarith
  · intro j
    have hj : |δ j| ≤ ‖δ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm δ j
    calc
      |δ j| ≤ 2 * ‖Ainv *ᵥ e‖ := hj.trans hδ_norm
      _ ≤ 2 * (η⁻¹ * (100 * (K : ℝ)) ^ K * ((K : ℝ) * B ^ K / (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hL0_le (by norm_num)
      _ = 2 * η⁻¹ * (100 * (K : ℝ)) ^ K * ((K : ℝ) * B ^ K / (r : ℝ)) := by ring
  · intro j
    have hj : |δ j| ≤ ‖δ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm δ j
    exact hj.trans hδ_half
  · intro j
    have hj : |δ j| ≤ 1 / 2 :=
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm δ j : |δ j| ≤ ‖δ‖).trans hδ_half
    have htb := ht_bounds j
    rw [abs_le] at hj
    exact ⟨by linarith, by linarith⟩

/-- Unpacking a count-allocated multiset on `Fin m` plus `K` control packets of size `N` into a
vector `Fin r → ℝ`. -/
theorem exists_vector_of_counts {m K N r : ℕ}
    (n : Fin m → ℕ) (z : Fin m → ℝ) (c : Fin K → ℝ) (hsum : ∑ i, n i + K * N = r) :
    ∃ x : Fin r → ℝ,
      (∀ k : ℕ, ∑ i : Fin r, (x i) ^ k =
        (∑ i : Fin m, (n i : ℝ) * (z i) ^ k) + (N : ℝ) * ∑ j : Fin K, (c j) ^ k) ∧
      (∀ p : ℝ → Prop, [DecidablePred p] →
        (Finset.univ.filter fun i : Fin r ↦ p (x i)).card =
          (∑ i : Fin m, if p (z i) then n i else 0) +
          (∑ j : Fin K, if p (c j) then N else 0)) ∧
      (∀ i : Fin r, (∃ a : Fin m, x i = z a) ∨ (∃ j : Fin K, x i = c j)) := by
  classical
  let α := (Σ a : Fin m, Fin (n a)) ⊕ (Fin K × Fin N)
  have hcard : Fintype.card α = r := by
    simp [α, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, hsum]
  let e : Fin r ≃ α := (Fintype.equivFinOfCardEq hcard).symm
  let val : α → ℝ := Sum.elim (fun p ↦ z p.1) (fun q ↦ c q.1)
  refine ⟨fun i ↦ val (e i), ?_, ?_, ?_⟩
  · intro k
    rw [Equiv.sum_comp e (fun u : α ↦ (val u) ^ k), Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_sigma]
      simp [val]
    · rw [Fintype.sum_prod_type]
      simp [val, Finset.mul_sum, mul_comm]
  · intro p _
    have hbij :
        (Finset.univ.filter fun i : Fin r ↦ p (val (e i))).card =
        (Finset.univ.filter fun u : α ↦ p (val u)).card :=
      Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa using hi)
        (fun a _ b _ h ↦ e.injective h)
        (fun u hu ↦ ⟨e.symm u, by simpa using hu, by simp⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hp : p (z a)
      · have h1 : ∀ y : Fin (n a), (if p (val (Sum.inl ⟨a, y⟩)) then (1 : ℕ) else 0) = 1 :=
          fun y ↦ by simp [val, hp]
        simp_rw [h1]
        simp [hp]
      · have h0 : ∀ y : Fin (n a), (if p (val (Sum.inl ⟨a, y⟩)) then (1 : ℕ) else 0) = 0 :=
          fun y ↦ by simp [val, hp]
        simp_rw [h0]
        simp [hp]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hp : p (c j)
      · have h1 : ∀ y : Fin N, (if p (val (Sum.inr (j, y))) then (1 : ℕ) else 0) = 1 :=
          fun y ↦ by simp [val, hp]
        simp_rw [h1]
        simp [hp]
      · have h0 : ∀ y : Fin N, (if p (val (Sum.inr (j, y))) then (1 : ℕ) else 0) = 0 :=
          fun y ↦ by simp [val, hp]
        simp_rw [h0]
        simp [hp]
  · intro i
    cases he : e i with
    | inl p => exact Or.inl ⟨p.1, by simp [val, he]⟩
    | inr q => exact Or.inr ⟨q.1, by simp [val, he]⟩


end PacketCorrection

end Papers.arxiv_2608_01770
