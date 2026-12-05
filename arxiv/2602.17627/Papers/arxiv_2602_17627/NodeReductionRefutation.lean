module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17627.Branching
public import Papers.arxiv_2602_17627.LevelMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutation of the Single-Block Node-Reduction Proof Step in Proposition 7

Faithful formal disproof (under standard Lean axioms) of the single-block node-reduction proof
step in Section 3.2 (Proposition 7, `jdl_gabardo_plain.tex:410-418`)
of Lakey (`arXiv:2602.17627v1`) at `N = 3`, `L = 1`, `b = 0`:
1. `node_reduction_standing_nonvacuous` proves that `r₀ = ![0, 3, 0, 3, 1, 1, 2, 3]` satisfies all
   standing hypotheses at deepest nodal level `L = 1` on `B = dyadicBlock 3 1 0 = {0, 1, 2, 3}`.
2. `node_reduction_norm_nondecrease_refuted` and `single_block_node_reduction_false` refute the
   claim `‖W_{\Phi'}‖ ≥ ‖W_{\Phi}‖` across all `r < 1`-preserving node eliminations on `B`, all
   complete single-branch replacements on `B`, and all XOR shifts of `W_2^{opt}` on `B`.

## Main declarations

* `Papers.arxiv_2602_17627.node_reduction_standing_nonvacuous`,
  `Papers.arxiv_2602_17627.node_reduction_norm_nondecrease_refuted`,
  `Papers.arxiv_2602_17627.single_block_node_reduction_false`

## Source correspondence

* `\label{prop:strong_dyad}` (`jdl_gabardo_plain.tex:410-418`):
  `node_reduction_standing_nonvacuous`, `node_reduction_norm_nondecrease_refuted`,
  `single_block_node_reduction_false`.
-/

public section

open MeasureTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2602_17627

private def walshSignInt3 (n j : Fin 8) : ℤ :=
  ((-1 : ℤ) ^ (n.val / 4)) ^ (j.val % 2) *
    ((-1 : ℤ) ^ (n.val / 2)) ^ ((j.val / 2) % 2) *
    ((-1 : ℤ) ^ n.val) ^ ((j.val / 4) % 2)

private theorem cast_walshSignInt3 (n j : Fin 8) :
    (walshSignInt3 n j : ℝ) = walshSign 3 n.val j.val := by
  rw [walshSignInt3, walshSign_def, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  push_cast
  norm_num [Nat.div_one, Nat.pow_zero, Nat.pow_one]

private def dtwhInt3 (r : Fin 8 → Fin 4) (n j : Fin 8) : ℤ :=
  if n.val < 2 ^ (r j).val then walshSignInt3 n j else 0

private def dot8Int (a b : Fin 8 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 +
    a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7

private theorem sum_fin8_eq_dot8Int (a b : Fin 8 → ℤ) :
    ∑ i : Fin 8, a i * b i = dot8Int a b := by
  rw [Fin.sum_univ_eight, dot8Int]

private def dtwhGramInt3 (r : Fin 8 → Fin 4) (j k : Fin 8) : ℤ :=
  dot8Int (fun n ↦ dtwhInt3 r n j) (fun n ↦ dtwhInt3 r n k)

private theorem dyadicTruncatedWH_three_apply (r : Fin (2 ^ 3) → Fin 4) (n j : Fin 8) :
    dyadicTruncatedWH 3 r n j = ((2 : ℝ) ^ 3)⁻¹.sqrt * (dtwhInt3 r n j : ℝ) := by
  rw [dyadicTruncatedWH_apply, walshHadamard_apply, dtwhInt3]
  split_ifs with h
  · rw [← cast_walshSignInt3 n j]
  · simp

private theorem gram_dyadicTruncatedWH_three_apply (r : Fin 8 → Fin 4) (j k : Fin 8) :
    ((dyadicTruncatedWH 3 r)ᵀ * dyadicTruncatedWH 3 r) j k =
      ((dtwhGramInt3 r j k : ℤ) : ℝ) / 8 := by
  rw [Matrix.mul_apply]
  have hsq : (((2 : ℝ) ^ 3)⁻¹.sqrt) ^ 2 = (1 : ℝ) / 8 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hterm : ∀ n : Fin 8,
      (dyadicTruncatedWH 3 r)ᵀ j n * dyadicTruncatedWH 3 r n k =
        ((dtwhInt3 r n j * dtwhInt3 r n k : ℤ) : ℝ) / 8 := fun n ↦ by
    rw [Matrix.transpose_apply, dyadicTruncatedWH_three_apply, dyadicTruncatedWH_three_apply]
    push_cast
    calc (((2 : ℝ) ^ 3)⁻¹.sqrt * (dtwhInt3 r n j : ℝ)) *
          (((2 : ℝ) ^ 3)⁻¹.sqrt * (dtwhInt3 r n k : ℝ))
        = ((((2 : ℝ) ^ 3)⁻¹.sqrt) ^ 2) *
            ((dtwhInt3 r n j : ℝ) * (dtwhInt3 r n k : ℝ)) := by ring
      _ = ((dtwhInt3 r n j : ℝ) * (dtwhInt3 r n k : ℝ)) / 8 := by rw [hsq]; ring
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum]
  congr 2
  exact sum_fin8_eq_dot8Int _ _

private theorem gram_dyadicTruncatedWH_three_nonneg (r : Fin 8 → Fin 4) (j k : Fin 8) :
    0 ≤ ((dyadicTruncatedWH 3 r)ᵀ * dyadicTruncatedWH 3 r) j k := by
  rw [gram_dyadicTruncatedWH_apply]
  split_ifs <;> positivity

private theorem isSymm_gram_dyadicTruncatedWH_three (r : Fin 8 → Fin 4) :
    (((dyadicTruncatedWH 3 r)ᵀ * dyadicTruncatedWH 3 r)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem le_opNorm_sq_of_witness {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) {c : ℝ} (hv : 0 < ∑ j : Fin n, v j ^ 2)
    (h : c * ∑ j : Fin n, v j ^ 2 ≤ ∑ i : Fin m, (∑ j : Fin n, A i j * v j) ^ 2) :
    c ≤ ‖A‖ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin n, v j ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [x]
  have hAx_sq : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 =
      ∑ i : Fin m, (∑ j : Fin n, A i j * v j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, x]
  have hle : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
  rw [hAx_sq, mul_pow, hx_sq] at hle; nlinarith

private theorem opNorm_dyadicTruncatedWH_three_sq_lt_of_cert (r : Fin 8 → Fin 4)
    (v : Fin 8 → ℤ) (hv : ∀ i : Fin 8, 0 < v i) {num den : ℤ} (hden : 0 < den)
    (hnum : 0 ≤ num)
    (hcert : ∀ i : Fin 8, den * dot8Int (dtwhGramInt3 r i) v < num * 8 * v i) :
    ‖dyadicTruncatedWH 3 r‖ ^ 2 < (num : ℝ) / den := by
  let vR : Fin 8 → ℝ := fun i ↦ (v i : ℝ)
  have hvR : ∀ i : Fin 8, 0 < vR i := fun i ↦ Int.cast_pos.mpr (hv i)
  let G : Matrix (Fin 8) (Fin 8) ℝ := (dyadicTruncatedWH 3 r)ᵀ * dyadicTruncatedWH 3 r
  have hG_lt : ‖G‖ < (num : ℝ) / den := by
    refine opNorm_lt_of_mulVec_lt_of_isSymm_nonneg (m := 8) (by positivity)
      (isSymm_gram_dyadicTruncatedWH_three r) (gram_dyadicTruncatedWH_three_nonneg r) hvR
      fun i ↦ ?_
    have hmul : (G *ᵥ vR) i = ((dot8Int (dtwhGramInt3 r i) v : ℤ) : ℝ) / 8 := by
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ j : Fin 8, G i j * vR j = ((dtwhGramInt3 r i j * v j : ℤ) : ℝ) / 8 := by
        intro j
        rw [show G i j = ((dtwhGramInt3 r i j : ℤ) : ℝ) / 8 from
          gram_dyadicTruncatedWH_three_apply r i j, div_mul_eq_mul_div]
        simp [vR]
      simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, sum_fin8_eq_dot8Int]
    rw [hmul, div_mul_eq_mul_div]
    have hq : (den : ℝ) * (dot8Int (dtwhGramInt3 r i) v : ℝ) < (num : ℝ) * 8 * (v i : ℝ) := by
      exact_mod_cast hcert i
    have hdenR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
    rw [div_lt_div_iff₀ (by norm_num) hdenR]
    change (dot8Int (dtwhGramInt3 r i) v : ℝ) * (den : ℝ) < (num : ℝ) * (v i : ℝ) * 8
    linarith
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (dyadicTruncatedWH 3 r)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsq
  change ‖G‖ = ‖dyadicTruncatedWH 3 r‖ * ‖dyadicTruncatedWH 3 r‖ at hsq
  rw [← sq] at hsq
  have hnn : (0 : ℝ) ≤ (num : ℝ) / den :=
    div_nonneg (Int.cast_nonneg hnum) (Int.cast_nonneg hden.le)
  linarith [hsq, hG_lt, hnn]

private def anyFin4 (f : Fin 4 → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3

private theorem anyFin4_eq_true (f : Fin 4 → Bool) :
    anyFin4 f = true ↔ ∃ j : Fin 4, f j = true := by
  rw [anyFin4, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  refine ⟨fun h ↦ by rcases h with ((h | h) | h) | h <;> exact ⟨_, h⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  fin_cases j
  · exact Or.inl (Or.inl (Or.inl hj))
  · exact Or.inl (Or.inl (Or.inr hj))
  · exact Or.inl (Or.inr hj)
  · exact Or.inr hj

private def allFin4 (f : Fin 4 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3

private theorem allFin4_eq_true (f : Fin 4 → Bool) :
    allFin4 f = true ↔ ∀ j : Fin 4, f j = true := by
  rw [allFin4, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ j ↦ by fin_cases j <;> assumption,
    fun h ↦ ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩⟩

private def blockExtend3 (p : Fin 4 → Fin 4) : Fin 8 → Fin 4 :=
  ![p 0, p 1, p 2, p 3, 1, 1, 2, 3]

private def hasNodeB3 (p : Fin 4 → Fin 4) (L : ℕ) : Bool :=
  anyFin4 fun j ↦
    anyFin4 fun k ↦
      decide (L < (p j).val ∧ L < (p k).val ∧
        j.val / 2 ^ (3 - L) = k.val / 2 ^ (3 - L) ∧
        j.val / 2 ^ (3 - (L + 1)) ≠ k.val / 2 ^ (3 - (L + 1)))

private def isRefutedTargetBlock (p : Fin 4 → Fin 4) : Bool :=
  (decide (1 ≤ (p 1).val ∧ 1 ≤ (p 3).val) && !hasNodeB3 p 1 && !hasNodeB3 p 2) ||
  decide (p = ![2, 1, 0, 0] ∨ p = ![1, 2, 0, 0] ∨ p = ![0, 0, 2, 1] ∨ p = ![0, 0, 1, 2])

private def blockCertVec3 (p0 p1 p2 p3 : Fin 4) : Fin 8 → ℤ :=
  match p0.val, p1.val, p2.val, p3.val with
  | 0, 1, 0, _ => ![17705, 4863, 17705, 9033, 30546, 30546, 48967, 70738]
  | 0, 2, 0, 1 => ![17705, 9033, 17705, 4863, 30546, 30546, 48967, 70738]
  | 0, 3, 0, 1 => ![17705, 9033, 17705, 4863, 30546, 30546, 48967, 70738]
  | 0, 1, 3, 1 => ![18391, 7025, 16790, 11489, 29758, 29758, 48669, 71125]
  | 0, 1, 3, 2 => ![18391, 7025, 16790, 11489, 29758, 29758, 48669, 71125]
  | 0, 1, _, _ => ![18391, 7025, 11489, 16790, 29758, 29758, 48669, 71125]
  | 0, 2, 1, 1 => ![16952, 6692, 3514, 3514, 30391, 30391, 49818, 72898]
  | 0, 3, 1, 1 => ![16952, 6692, 3514, 3514, 30391, 30391, 49818, 72898]
  | 1, 1, 0, 2 => ![3514, 3514, 16952, 6692, 30391, 30391, 49818, 72898]
  | 1, 1, 0, 3 => ![3514, 3514, 16952, 6692, 30391, 30391, 49818, 72898]
  | 3, 1, 0, 1 => ![16790, 11489, 18391, 7025, 29758, 29758, 48669, 71125]
  | 3, 2, 0, 1 => ![16790, 11489, 18391, 7025, 29758, 29758, 48669, 71125]
  | _, _, 0, 1 => ![11489, 16790, 18391, 7025, 29758, 29758, 48669, 71125]
  | 1, 3, 1, 1 => ![60150, 60150, 37175, 37175, 30203, 30203, 50594, 74939]
  | 2, 2, 1, 1 => ![60150, 60150, 37175, 37175, 30203, 30203, 50594, 74939]
  | 3, 1, 1, 1 => ![60150, 60150, 37175, 37175, 30203, 30203, 50594, 74939]
  | 1, 1, 2, 3 => ![30203, 30203, 50594, 74939, 30203, 30203, 50594, 74939]
  | 1, 1, 3, 2 => ![30203, 30203, 74939, 50594, 30203, 30203, 50594, 74939]
  | 2, 3, 1, 1 => ![50594, 74939, 30203, 30203, 30203, 30203, 50594, 74939]
  | 3, 2, 1, 1 => ![74939, 50594, 30203, 30203, 30203, 30203, 50594, 74939]
  | 2, 1, 0, 0 => ![4760, 4026, 17344, 17344, 30663, 30663, 49203, 71121]
  | 1, 2, 0, 0 => ![4026, 4760, 17344, 17344, 30663, 30663, 49203, 71121]
  | 0, 0, 2, 1 => ![17344, 17344, 4760, 4026, 30663, 30663, 49203, 71121]
  | 0, 0, 1, 2 => ![17344, 17344, 4026, 4760, 30663, 30663, 49203, 71121]
  | _, _, _, _ => ![37175, 37175, 60150, 60150, 30203, 30203, 50594, 74939]

private theorem blockCertVec3_valid :
    ∀ p0 p1 p2 p3 : Fin 4,
      isRefutedTargetBlock ![p0, p1, p2, p3] = true →
      let r' := blockExtend3 ![p0, p1, p2, p3]
      let v := blockCertVec3 p0 p1 p2 p3
      (∀ i : Fin 8, 0 < v i) ∧
      (∀ i : Fin 8, 100000 * dot8Int (dtwhGramInt3 r' i) v < 162465 * 8 * v i) := by
  decide

private theorem opNorm_r0_refuted_gt :
    let r₀ : Fin 8 → Fin 4 := ![0, 3, 0, 3, 1, 1, 2, 3]
    (162465 : ℝ) / 100000 < ‖dyadicTruncatedWH 3 r₀‖ ^ 2 := by
  intro r₀
  let v₀ : Fin 8 → ℤ := ![35, 14, 35, 14, 61, 61, 98, 141]
  have hpos : (0 : ℤ) < dot8Int v₀ v₀ := by decide
  have hq : 16247 * 8 * dot8Int v₀ v₀ ≤
      10000 * dot8Int (fun n ↦ dot8Int (dtwhInt3 r₀ n) v₀)
        (fun n ↦ dot8Int (dtwhInt3 r₀ n) v₀) := by decide
  have hle : (16247 : ℝ) / 10000 ≤ ‖dyadicTruncatedWH 3 r₀‖ ^ 2 := by
    refine le_opNorm_sq_of_witness (m := 8) (n := 8) (dyadicTruncatedWH 3 r₀)
      (fun j ↦ (v₀ j : ℝ)) ?_ ?_
    · have hv : (∑ j : Fin 8, (v₀ j : ℝ) ^ 2) = ((dot8Int v₀ v₀ : ℤ) : ℝ) := by
        rw [← sum_fin8_eq_dot8Int]; push_cast; simp [sq]
      rw [hv]; exact Int.cast_pos.mpr hpos
    · have hsum_v : (∑ j : Fin 8, (v₀ j : ℝ) ^ 2) = ((dot8Int v₀ v₀ : ℤ) : ℝ) := by
        rw [← sum_fin8_eq_dot8Int]; push_cast; simp [sq]
      have hrow : ∀ n : Fin 8,
          (∑ j : Fin 8, dyadicTruncatedWH 3 r₀ n j * (v₀ j : ℝ)) ^ 2 =
            ((dot8Int (dtwhInt3 r₀ n) v₀ : ℤ) : ℝ) ^ 2 / 8 := by
        intro n
        have hs : ∑ j : Fin 8, dyadicTruncatedWH 3 r₀ n j * (v₀ j : ℝ) =
            ((2 : ℝ) ^ 3)⁻¹.sqrt * ((dot8Int (dtwhInt3 r₀ n) v₀ : ℤ) : ℝ) := by
          have hterm : ∀ j : Fin 8,
              dyadicTruncatedWH 3 r₀ n j * (v₀ j : ℝ) =
                ((2 : ℝ) ^ 3)⁻¹.sqrt * ((dtwhInt3 r₀ n j * v₀ j : ℤ) : ℝ) := fun j ↦ by
            rw [dyadicTruncatedWH_three_apply]; push_cast; ring
          simp_rw [hterm, ← Finset.mul_sum, ← Int.cast_sum, sum_fin8_eq_dot8Int]
        rw [hs, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [Finset.sum_congr rfl fun n _ ↦ hrow n, ← Finset.sum_div]
      have hnum : (∑ n : Fin 8, ((dot8Int (dtwhInt3 r₀ n) v₀ : ℤ) : ℝ) ^ 2) =
          ((dot8Int (fun n ↦ dot8Int (dtwhInt3 r₀ n) v₀)
            (fun n ↦ dot8Int (dtwhInt3 r₀ n) v₀) : ℤ) : ℝ) := by
        rw [← sum_fin8_eq_dot8Int]; push_cast; simp [sq]
      rw [hsum_v, hnum]
      have hqR : (16247 : ℝ) * 8 * (dot8Int v₀ v₀ : ℝ) ≤
          10000 * ((dot8Int (fun n ↦ dot8Int (dtwhInt3 r₀ n) v₀)
            (fun n ↦ dot8Int (dtwhInt3 r₀ n) v₀) : ℤ) : ℝ) := by
        exact_mod_cast hq
      linarith
  linarith

private theorem walshSignInt3_two_ne (j k : Fin 4)
    (h1 : j.val / 4 = k.val / 4) (h2 : j.val / 2 ≠ k.val / 2) :
    walshSignInt3 2 ⟨j.val, by omega⟩ ≠ walshSignInt3 2 ⟨k.val, by omega⟩ := by
  revert j k; decide

private theorem walshSignInt3_four_ne (j k : Fin 4)
    (h1 : j.val / 2 = k.val / 2) (h2 : j.val ≠ k.val) :
    walshSignInt3 4 ⟨j.val, by omega⟩ ≠ walshSignInt3 4 ⟨k.val, by omega⟩ := by
  revert j k; decide

private theorem hasNodeB3_sound {p : Fin 4 → Fin 4} {r' : Fin 8 → Fin 4}
    (hp : ∀ j : Fin 4, r' ⟨j.val, by omega⟩ = p j) {L : ℕ} (hL : L = 1 ∨ L = 2)
    (hnode : hasNodeB3 p L = true) :
    HasNodeAtLevelOn 3 r' (dyadicBlock 3 1 0) L := by
  simp only [hasNodeB3, anyFin4_eq_true, decide_eq_true_eq] at hnode
  obtain ⟨j, k, hrj, hrk, hdivL, hdivL1⟩ := hnode
  let j' : Fin 8 := ⟨j.val, by omega⟩
  let k' : Fin 8 := ⟨k.val, by omega⟩
  have hjB : j' ∈ dyadicBlock 3 1 0 := by
    rw [mem_dyadicBlock_iff, Fin.val_zero]; dsimp only [j']; norm_num
  have hkB : k' ∈ dyadicBlock 3 1 0 := by
    rw [mem_dyadicBlock_iff, Fin.val_zero]; dsimp only [k']; norm_num
  have hrj' : L < (r' j').val := by dsimp only [j']; rw [hp j]; exact hrj
  have hrk' : L < (r' k').val := by dsimp only [k']; rw [hp k]; exact hrk
  have hmin : 2 ^ L < min (2 ^ (r' j').val) (2 ^ (r' k').val) :=
    lt_min (Nat.pow_lt_pow_right (by omega) hrj') (Nat.pow_lt_pow_right (by omega) hrk')
  have hdot : (fun n ↦ dyadicTruncatedWH 3 r' n j') ⬝ᵥ
      (fun n ↦ dyadicTruncatedWH 3 r' n k') = 0 := by
    by_contra hne0
    have hdivm := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff 3 r' j' k').mp hne0
    let m := min (r' j').val (r' k').val
    have hmL1 : L + 1 ≤ m := by omega
    have hm3 : m ≤ 3 := le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (r' j').isLt)
    have hpow : 2 ^ (3 - (L + 1)) = 2 ^ (3 - m) * 2 ^ ((3 - (L + 1)) - (3 - m)) := by
      rw [← pow_add]; congr 1; omega
    apply hdivL1
    change j'.val / 2 ^ (3 - (L + 1)) = k'.val / 2 ^ (3 - (L + 1))
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivm]
  have hLN : L < 3 := by rcases hL with rfl | rfl <;> omega
  have hL2N : 2 ^ L < 2 ^ 3 := Nat.pow_lt_pow_right (by omega) hLN
  have heq_rows : ∀ n : Fin (2 ^ 3), n.val < 2 ^ L →
      dyadicTruncatedWH 3 r' n j' = dyadicTruncatedWH 3 r' n k' := by
    intro n hn
    simp only [dyadicTruncatedWH_apply, lt_trans hn (lt_min_iff.mp hmin).1,
      lt_trans hn (lt_min_iff.mp hmin).2, ↓reduceIte, walshHadamard_apply]
    rw [walshSign_prefix hLN.le hn, walshSign_prefix hLN.le hn]
    change _ * walshSign L n.val (j.val / 2 ^ (3 - L)) =
      _ * walshSign L n.val (k.val / 2 ^ (3 - L))
    rw [hdivL]
  have hdiff_row : dyadicTruncatedWH 3 r' ⟨2 ^ L, hL2N⟩ j' ≠
      dyadicTruncatedWH 3 r' ⟨2 ^ L, hL2N⟩ k' := by
    simp only [dyadicTruncatedWH_three_apply, dtwhInt3, (lt_min_iff.mp hmin).1,
      (lt_min_iff.mp hmin).2, ↓reduceIte]
    have hsqrt : ((2 : ℝ) ^ 3)⁻¹.sqrt ≠ 0 := by positivity
    intro heq
    have hs := mul_left_cancel₀ hsqrt heq
    have hsInt : walshSignInt3 ⟨2 ^ L, hL2N⟩ j' = walshSignInt3 ⟨2 ^ L, hL2N⟩ k' :=
      Int.cast_injective hs
    rcases hL with rfl | rfl
    · have hfin2 : (⟨2 ^ 1, hL2N⟩ : Fin 8) = 2 := rfl
      rw [hfin2] at hsInt
      exact walshSignInt3_two_ne j k hdivL hdivL1 hsInt
    · have hfin4 : (⟨2 ^ 2, hL2N⟩ : Fin 8) = 4 := rfl
      rw [hfin4] at hsInt
      exact walshSignInt3_four_ne j k hdivL (by simpa using hdivL1) hsInt
  exact (hasNodeAtLevelOn_def 3 r' (dyadicBlock 3 1 0) L).mpr
    ⟨j', hjB, k', hkB, hmin, hdot, heq_rows, hL2N, hdiff_row⟩

private def isCompleteB3 (p : Fin 4 → Fin 4) : Bool :=
  (allFin4 fun j ↦
    allFin4 fun k ↦
      decide (dtwhGramInt3 (blockExtend3 p) ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ ≠ 0)) &&
  (allFin4 fun j ↦
    allFin4 fun v ↦
      !decide ((p j).val < v.val) ||
      anyFin4 fun k ↦
        decide (dtwhGramInt3 (blockExtend3 (Function.update p j v))
          ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ = 0))

private theorem isCompleteB3_complete_list :
    ∀ p0 p1 p2 p3 : Fin 4,
      isCompleteB3 ![p0, p1, p2, p3] = true →
      ![p0, p1, p2, p3] = ![3, 2, 1, 1] ∨ ![p0, p1, p2, p3] = ![2, 3, 1, 1] ∨
      ![p0, p1, p2, p3] = ![1, 1, 3, 2] ∨ ![p0, p1, p2, p3] = ![1, 1, 2, 3] := by
  decide

private theorem isCompleteB3_of_isCompleteBranch {r' : Fin 8 → Fin 4}
    (hcomp : IsCompleteBranch 3 r' (dyadicBlock 3 1 0)) :
    isCompleteB3 (fun j : Fin 4 ↦ r' ⟨j.val, by omega⟩) = true := by
  let p : Fin 4 → Fin 4 := fun j ↦ r' ⟨j.val, by omega⟩
  rw [isCompleteBranch_def, isBranch_def] at hcomp
  rcases hcomp with ⟨hbr, hmax⟩
  simp only [isCompleteB3, Bool.and_eq_true, allFin4_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    anyFin4_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨fun j k ↦ ?_, fun j v ↦ ?_⟩
  · have hjB : (⟨j.val, by omega⟩ : Fin 8) ∈ dyadicBlock 3 1 0 := by
      rw [mem_dyadicBlock_iff, Fin.val_zero]; norm_num
    have hkB : (⟨k.val, by omega⟩ : Fin 8) ∈ dyadicBlock 3 1 0 := by
      rw [mem_dyadicBlock_iff, Fin.val_zero]; norm_num
    have hdot := hbr ⟨j.val, by omega⟩ hjB ⟨k.val, by omega⟩ hkB
    have hgram : ((dyadicTruncatedWH 3 r')ᵀ * dyadicTruncatedWH 3 r')
        ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ ≠ 0 := by
      simpa [Matrix.mul_apply, dotProduct] using hdot
    have hsame : ∀ a b : Fin 4,
        dtwhGramInt3 (blockExtend3 p) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ =
          dtwhGramInt3 r' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := fun a b ↦ by
      simp only [dtwhGramInt3, dot8Int, dtwhInt3]
      congr 1; all_goals
        fin_cases a <;> fin_cases b <;> simp [p, blockExtend3]
    rw [hsame j k]
    rw [gram_dyadicTruncatedWH_three_apply] at hgram
    intro hzero
    rw [hzero] at hgram
    simp at hgram
  · by_cases hlt : (p j).val < v.val
    · right
      have hjB : (⟨j.val, by omega⟩ : Fin 8) ∈ dyadicBlock 3 1 0 := by
        rw [mem_dyadicBlock_iff, Fin.val_zero]; norm_num
      obtain ⟨k, hkB, hkdot⟩ := hmax ⟨j.val, by omega⟩ hjB v hlt
      rw [mem_dyadicBlock_iff] at hkB
      have hk4 : k.val < 4 := by
        change k.val / 2 ^ 2 = 0 at hkB; omega
      refine ⟨⟨k.val, hk4⟩, ?_⟩
      have hupd : ∀ a : Fin 4,
          Function.update r' ⟨j.val, by omega⟩ v ⟨a.val, by omega⟩ =
            blockExtend3 (Function.update p j v) ⟨a.val, by omega⟩ := fun a ↦ by
        fin_cases a <;> fin_cases j <;> simp [p, blockExtend3, Function.update]
      have hgram : ((dyadicTruncatedWH 3 (Function.update r' ⟨j.val, by omega⟩ v))ᵀ *
          dyadicTruncatedWH 3 (Function.update r' ⟨j.val, by omega⟩ v))
            ⟨j.val, by omega⟩ k = 0 := by
        simpa [Matrix.mul_apply, dotProduct] using hkdot
      rw [gram_dyadicTruncatedWH_three_apply, div_eq_zero_iff] at hgram
      rcases hgram with hcast | h8
      · have hzero := Int.cast_eq_zero.mp hcast
        have hk_fin : (⟨(⟨k.val, hk4⟩ : Fin 4).val, by omega⟩ : Fin 8) = k := Fin.ext rfl
        have hsame : dtwhGramInt3 (blockExtend3 (Function.update p j v))
            ⟨j.val, by omega⟩ ⟨(⟨k.val, hk4⟩ : Fin 4).val, by omega⟩ =
            dtwhGramInt3 (Function.update r' ⟨j.val, by omega⟩ v) ⟨j.val, by omega⟩ k := by
          rw [hk_fin]
          simp only [dtwhGramInt3, dot8Int, dtwhInt3]
          have hj0 := hupd j
          have hk0 := hupd ⟨k.val, hk4⟩
          dsimp only at hj0 hk0
          simp only [Fin.eta] at hk0
          rw [hj0, hk0]
        rw [hsame]; exact hzero
      · norm_num at h8
    · left; exact hlt

/-- Non-vacuity witness for the standing hypotheses of the single-block node-reduction step in
Proposition 7 (`\label{prop:strong_dyad}`, `jdl_gabardo_plain.tex:410-418`): at `N = 3`, `L = 1`,
`b = 0`, `r₀ = ![0, 3, 0, 3, 1, 1, 2, 3]` has deepest nodal level `L = 1`, a unique node on
`B = dyadicBlock 3 1 0 = {0, 1, 2, 3}`, every branch above the node complete
(`IsCompleteAboveNodeOn`), and no column outside `B` branch-aligned with `B`. -/
theorem node_reduction_standing_nonvacuous :
    let r₀ : Fin (2 ^ 3) → Fin 4 := ![0, 3, 0, 3, 1, 1, 2, 3]
    let B := dyadicBlock 3 1 0
    HasNodeAtLevel 3 r₀ 1 ∧
    (∀ L', HasNodeAtLevel 3 r₀ L' → L' ≤ 1) ∧
    HasNodeAtLevelOn 3 r₀ B 1 ∧
    (∀ L', HasNodeAtLevelOn 3 r₀ B L' → L' = 1) ∧
    IsCompleteAboveNodeOn 3 r₀ B 1 ∧
    (∀ j ∉ B, (r₀ j).val ≤ 1 → ∀ g ∈ B,
      (fun n ↦ dyadicTruncatedWH 3 r₀ n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH 3 r₀ n g) ≠
        (2 : ℝ) ^ (r₀ j).val / 2 ^ 3) := by
  intro r₀ B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hasNodeAtLevel_iff 3 r₀ 1).mpr
      ⟨by omega, 1, 3, by decide, by decide, by decide, by decide⟩
  · intro L' hL'
    obtain ⟨hL'3, j, k, hrj, hrk, hdiv, hne⟩ := (hasNodeAtLevel_iff 3 r₀ L').mp hL'
    interval_cases L'
    · omega
    · omega
    · fin_cases j <;> fin_cases k <;> simp [r₀] at hrj hrk hdiv hne
  · refine (hasNodeAtLevelOn_def 3 r₀ B 1).mpr
      ⟨1, by rw [mem_dyadicBlock_iff]; decide, 3, by rw [mem_dyadicBlock_iff]; decide,
        by decide, ?_, ?_, by decide, ?_⟩
    · have hgram : ((dyadicTruncatedWH 3 r₀)ᵀ * dyadicTruncatedWH 3 r₀) 1 3 = 0 := by
        rw [gram_dyadicTruncatedWH_three_apply]
        have hz : dtwhGramInt3 r₀ 1 3 = 0 := by decide
        rw [hz]; simp
      simpa [Matrix.mul_apply, dotProduct] using hgram
    · intro n hn
      have hn2 : n.val < 2 := hn
      interval_cases hval : n.val <;>
        simp only [dyadicTruncatedWH_three_apply, dtwhInt3]
      · have hs : walshSignInt3 0 1 = walshSignInt3 0 3 := by decide
        have hn0 : n = 0 := Fin.ext hval
        subst hn0; simp [r₀, hs]
      · have hs : walshSignInt3 1 1 = walshSignInt3 1 3 := by decide
        have hn1 : n = 1 := Fin.ext hval
        subst hn1; simp [r₀, hs]
    · simp only [dyadicTruncatedWH_three_apply, dtwhInt3]
      have hne : walshSignInt3 2 1 ≠ walshSignInt3 2 3 := by decide
      have h1 : (⟨2 ^ 1, by decide⟩ : Fin 8).val < 2 ^ (r₀ 1).val := by decide
      have h3 : (⟨2 ^ 1, by decide⟩ : Fin 8).val < 2 ^ (r₀ 3).val := by decide
      simp only [h1, h3, ↓reduceIte]
      intro heq
      have hsqrt : ((2 : ℝ) ^ 3)⁻¹.sqrt ≠ 0 := by positivity
      exact hne (Int.cast_injective (mul_left_cancel₀ hsqrt heq))
  · intro L' hL'
    obtain ⟨j, hjB, k, hkB, hmin, hdot, _, hL'2N, hdiff⟩ :=
      (hasNodeAtLevelOn_def 3 r₀ B L').mp hL'
    rw [mem_dyadicBlock_iff] at hjB hkB
    have hL'3 : L' < 3 := by
      by_contra hge
      have hpow : 2 ^ 3 ≤ 2 ^ L' := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hrj : L' < (r₀ j).val := (Nat.pow_lt_pow_iff_right (by omega)).mp (lt_min_iff.mp hmin).1
    have hrk : L' < (r₀ k).val := (Nat.pow_lt_pow_iff_right (by omega)).mp (lt_min_iff.mp hmin).2
    interval_cases L'
    · have hj_or : j = 1 ∨ j = 3 := by revert hjB hrj; fin_cases j <;> decide
      have hk_or : k = 1 ∨ k = 3 := by revert hkB hrk; fin_cases k <;> decide
      have hfin1 : (⟨2 ^ 0, hL'2N⟩ : Fin 8) = 1 := rfl
      rcases hj_or with rfl | rfl <;> rcases hk_or with rfl | rfl
      · exact False.elim (hdiff rfl)
      · exfalso; apply hdiff
        simp only [dyadicTruncatedWH_three_apply, dtwhInt3, hfin1]
        have hs : walshSignInt3 1 1 = walshSignInt3 1 3 := by decide
        have h1 : (1 : Fin 8).val < 2 ^ (r₀ 1).val := by decide
        have h3 : (1 : Fin 8).val < 2 ^ (r₀ 3).val := by decide
        simp only [h1, h3, ↓reduceIte, hs]
      · exfalso; apply hdiff
        simp only [dyadicTruncatedWH_three_apply, dtwhInt3, hfin1]
        have hs : walshSignInt3 1 3 = walshSignInt3 1 1 := by decide
        have h1 : (1 : Fin 8).val < 2 ^ (r₀ 1).val := by decide
        have h3 : (1 : Fin 8).val < 2 ^ (r₀ 3).val := by decide
        simp only [h1, h3, ↓reduceIte, hs]
      · exact False.elim (hdiff rfl)
    · rfl
    · have hj_or : j = 1 ∨ j = 3 := by revert hjB hrj; fin_cases j <;> decide
      have hk_or : k = 1 ∨ k = 3 := by revert hkB hrk; fin_cases k <;> decide
      have hfin4 : (⟨2 ^ 2, hL'2N⟩ : Fin 8) = 4 := rfl
      rcases hj_or with rfl | rfl <;> rcases hk_or with rfl | rfl
      · exact False.elim (hdiff rfl)
      · exfalso; apply hdiff
        simp only [dyadicTruncatedWH_three_apply, dtwhInt3, hfin4]
        have hs : walshSignInt3 4 1 = walshSignInt3 4 3 := by decide
        have h1 : (4 : Fin 8).val < 2 ^ (r₀ 1).val := by decide
        have h3 : (4 : Fin 8).val < 2 ^ (r₀ 3).val := by decide
        simp only [h1, h3, ↓reduceIte, hs]
      · exfalso; apply hdiff
        simp only [dyadicTruncatedWH_three_apply, dtwhInt3, hfin4]
        have hs : walshSignInt3 4 3 = walshSignInt3 4 1 := by decide
        have h1 : (4 : Fin 8).val < 2 ^ (r₀ 1).val := by decide
        have h3 : (4 : Fin 8).val < 2 ^ (r₀ 3).val := by decide
        simp only [h1, h3, ↓reduceIte, hs]
      · exact False.elim (hdiff rfl)
  · rw [isCompleteAboveNodeOn_def]
    intro Babove S hS_sub hS_br hS_max
    have hBab_eq : Babove = ({1, 3} : Finset (Fin 8)) := by
      ext j
      simp only [Babove, B, Finset.mem_filter, mem_dyadicBlock_iff, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j <;> decide
    have h13_orth : (fun n ↦ dyadicTruncatedWH 3 r₀ n 1) ⬝ᵥ
        (fun n ↦ dyadicTruncatedWH 3 r₀ n 3) = 0 := by
      have hgram : ((dyadicTruncatedWH 3 r₀)ᵀ * dyadicTruncatedWH 3 r₀) 1 3 = 0 := by
        rw [gram_dyadicTruncatedWH_three_apply]
        have hz : dtwhGramInt3 r₀ 1 3 = 0 := by decide
        rw [hz]; simp
      simpa [Matrix.mul_apply, dotProduct] using hgram
    have h1_br : IsBranch 3 r₀ {1} := by
      rw [isBranch_iff_div]
      intro j hj k hk; simp only [Finset.mem_singleton] at hj hk; subst hj hk; rfl
    have hS_cases : S = {1} ∨ S = {3} := by
      by_cases h1 : (1 : Fin 8) ∈ S
      · left; refine Finset.Subset.antisymm (fun j hj ↦ ?_) (Finset.singleton_subset_iff.mpr h1)
        have hjB := hS_sub hj
        rw [hBab_eq, Finset.mem_insert, Finset.mem_singleton] at hjB
        rcases hjB with rfl | rfl
        · exact Finset.mem_singleton.mpr rfl
        · exact False.elim ((isBranch_def 3 r₀ S).mp hS_br 1 h1 3 hj h13_orth)
      · have hsub3 : S ⊆ {3} := by
          intro j hj
          have hjB := hS_sub hj
          rw [hBab_eq, Finset.mem_insert, Finset.mem_singleton] at hjB
          rcases hjB with rfl | rfl
          · exact False.elim (h1 hj)
          · exact Finset.mem_singleton.mpr rfl
        by_cases h3 : (3 : Fin 8) ∈ S
        · right; exact Finset.Subset.antisymm hsub3 (Finset.singleton_subset_iff.mpr h3)
        · exfalso
          have h1ab : (1 : Fin 8) ∈ Babove := by rw [hBab_eq]; decide
          have hS_empty : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
            have := Finset.mem_singleton.mp (hsub3 hx); subst this; exact h3 hx
          subst hS_empty
          exact hS_max 1 h1ab (Finset.notMem_empty 1) (by simpa using h1_br)
    rcases hS_cases with rfl | rfl
    · refine (isCompleteBranch_def 3 r₀ {1}).mpr ⟨h1_br, fun j hj r'' hr'' ↦ ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      have h1 : (r₀ 1).val = 3 := rfl
      rw [h1] at hr''; have := r''.isLt; omega
    · refine (isCompleteBranch_def 3 r₀ {3}).mpr ⟨?_, fun j hj r'' hr'' ↦ ?_⟩
      · rw [isBranch_iff_div]; intro j hj k hk
        simp only [Finset.mem_singleton] at hj hk; subst hj hk; rfl
      · simp only [Finset.mem_singleton] at hj; subst hj
        have h3 : (r₀ 3).val = 3 := rfl
        rw [h3] at hr''; have := r''.isLt; omega
  · intro j hjB hjle g hgB hdot
    have hdot_gram : ((dyadicTruncatedWH 3 r₀)ᵀ * dyadicTruncatedWH 3 r₀) j g =
        (2 : ℝ) ^ (r₀ j).val / 2 ^ 3 := by
      simpa [Matrix.mul_apply, dotProduct] using hdot
    rw [gram_dyadicTruncatedWH_three_apply] at hdot_gram
    rw [mem_dyadicBlock_iff] at hjB hgB
    have hcon : (dtwhGramInt3 r₀ j g : ℝ) = 2 ^ (r₀ j).val := by linarith
    have hconZ : dtwhGramInt3 r₀ j g = (2 : ℤ) ^ (r₀ j).val := by
      exact_mod_cast hcon
    revert hjB hjle hgB hconZ
    fin_cases j <;> fin_cases g <;> decide

/-- Faithful Case-2 disproof of the node-reduction norm-nondecrease proof step in Proposition 7
(`\label{prop:strong_dyad}`, `jdl_gabardo_plain.tex:410-418`): for `N = 3`, `L = 1`, `b = 0`,
`r₀ = ![0, 3, 0, 3, 1, 1, 2, 3]`, and `B = dyadicBlock 3 1 0 = {0, 1, 2, 3}` (whose standing
hypotheses are proved inhabited by `node_reduction_standing_nonvacuous`), every modification `r'`
fixing columns outside `B` strictly decreases `‖dyadicTruncatedWH 3 r'‖ < ‖dyadicTruncatedWH 3 r₀‖`
across (a) all node eliminations on `B` preserving `1 ≤ (r' j).val` on `{1, 3}`, (b) all complete
single-branch replacements (`IsCompleteBranch 3 r' B`), and (c) all XOR-equivalent shifts of
`standardTruncatedExp 2` onto `B`. -/
theorem node_reduction_norm_nondecrease_refuted :
    let r₀ : Fin (2 ^ 3) → Fin 4 := ![0, 3, 0, 3, 1, 1, 2, 3]
    let B := dyadicBlock 3 1 0
    (¬ ∃ r' : Fin (2 ^ 3) → Fin 4,
      (∀ j ∉ B, r' j = r₀ j) ∧
      (∀ j ∈ B, 1 ≤ (r₀ j).val → 1 ≤ (r' j).val) ∧
      (∀ L', 1 ≤ L' → ¬ HasNodeAtLevelOn 3 r' B L') ∧
      ‖dyadicTruncatedWH 3 r₀‖ ≤ ‖dyadicTruncatedWH 3 r'‖) ∧
    (¬ ∃ r' : Fin (2 ^ 3) → Fin 4,
      (∀ j ∉ B, r' j = r₀ j) ∧
      IsCompleteBranch 3 r' B ∧
      ‖dyadicTruncatedWH 3 r₀‖ ≤ ‖dyadicTruncatedWH 3 r'‖) ∧
    (∀ r' : Fin (2 ^ 3) → Fin 4,
      (∀ j ∉ B, r' j = r₀ j) →
      (∃ m : Fin (2 ^ 2), ∀ j : Fin (2 ^ 2),
        (r' ⟨j.val, by omega⟩).val = (standardTruncatedExp 2 (xorFin 2 m j)).val) →
      ‖dyadicTruncatedWH 3 r'‖ < ‖dyadicTruncatedWH 3 r₀‖) := by
  intro r₀ B
  have hlt_of_target : ∀ r' : Fin 8 → Fin 4, (∀ j ∉ B, r' j = r₀ j) →
      isRefutedTargetBlock (fun j : Fin 4 ↦ r' ⟨j.val, by omega⟩) = true →
      ‖dyadicTruncatedWH 3 r'‖ < ‖dyadicTruncatedWH 3 r₀‖ := by
    intro r' hout htarg
    let p : Fin 4 → Fin 4 := fun j ↦ r' ⟨j.val, by omega⟩
    have hr'_eq : r' = blockExtend3 p := by
      funext j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only; exact hout ⟨4, by decide⟩ (by rw [mem_dyadicBlock_iff]; decide)
      · dsimp only; exact hout ⟨5, by decide⟩ (by rw [mem_dyadicBlock_iff]; decide)
      · dsimp only; exact hout ⟨6, by decide⟩ (by rw [mem_dyadicBlock_iff]; decide)
      · dsimp only; exact hout ⟨7, by decide⟩ (by rw [mem_dyadicBlock_iff]; decide)
    have hcert := blockCertVec3_valid (p 0) (p 1) (p 2) (p 3)
      (by simpa [show ![p 0, p 1, p 2, p 3] = p from
        funext fun i ↦ by fin_cases i <;> rfl] using htarg)
    have hr'norm : ‖dyadicTruncatedWH 3 r'‖ ^ 2 < (162465 : ℝ) / 100000 := by
      rw [hr'_eq, show blockExtend3 p = blockExtend3 ![p 0, p 1, p 2, p 3] from by
        congr 1; ext i; fin_cases i <;> rfl]
      exact opNorm_dyadicTruncatedWH_three_sq_lt_of_cert _
        (blockCertVec3 (p 0) (p 1) (p 2) (p 3)) hcert.1 (by norm_num) (by norm_num) hcert.2
    have hsq_lt : ‖dyadicTruncatedWH 3 r'‖ ^ 2 < ‖dyadicTruncatedWH 3 r₀‖ ^ 2 :=
      hr'norm.trans opNorm_r0_refuted_gt
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_lt
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r', hout, hge1, hno, hle⟩
    let p : Fin 4 → Fin 4 := fun j ↦ r' ⟨j.val, by omega⟩
    have hp1 : 1 ≤ (p 1).val := hge1 1 (by rw [mem_dyadicBlock_iff]; decide) (by decide)
    have hp3 : 1 ≤ (p 3).val := hge1 3 (by rw [mem_dyadicBlock_iff]; decide) (by decide)
    have hn1 : hasNodeB3 p 1 = false := by
      by_contra h1
      rw [Bool.not_eq_false] at h1
      exact hno 1 le_rfl (hasNodeB3_sound (fun _ ↦ rfl) (Or.inl rfl) h1)
    have hn2 : hasNodeB3 p 2 = false := by
      by_contra h2
      rw [Bool.not_eq_false] at h2
      exact hno 2 (by omega) (hasNodeB3_sound (fun _ ↦ rfl) (Or.inr rfl) h2)
    have htarg : isRefutedTargetBlock p = true := by
      simp [isRefutedTargetBlock, hp1, hp3, hn1, hn2]
    exact (hlt_of_target r' hout htarg).not_ge hle
  · rintro ⟨r', hout, hcomp, hle⟩
    let p : Fin 4 → Fin 4 := fun j ↦ r' ⟨j.val, by omega⟩
    have hc := isCompleteB3_complete_list (p 0) (p 1) (p 2) (p 3)
      (by simpa [show ![p 0, p 1, p 2, p 3] = p from
        funext fun i ↦ by fin_cases i <;> rfl] using isCompleteB3_of_isCompleteBranch hcomp)
    have hp_eq : p = ![p 0, p 1, p 2, p 3] := funext fun i ↦ by fin_cases i <;> rfl
    have htarg : isRefutedTargetBlock p = true := by
      rw [hp_eq]
      rcases hc with h | h | h | h <;> rw [h] <;> decide
    exact (hlt_of_target r' hout htarg).not_ge hle
  · rintro r' hout ⟨m, hm⟩
    let p : Fin 4 → Fin 4 := fun j ↦ r' ⟨j.val, by omega⟩
    have he0 : standardTruncatedExp 2 0 = 2 := by
      rw [Fin.ext_iff, standardTruncatedExp_zero]; rfl
    have he1 : standardTruncatedExp 2 1 = 1 := by
      rw [Fin.ext_iff, show (1 : Fin (2 ^ 2)) = ⟨1, by omega⟩ from rfl,
        standardTruncatedExp_one (N := 2) (by omega)]; rfl
    have he2 : standardTruncatedExp 2 2 = 0 := by
      rw [Fin.ext_iff, standardTruncatedExp_of_pow_le (N := 2) (k := 1) (j := (2 : Fin 4))
        (by norm_num) (by norm_num)]; rfl
    have he3 : standardTruncatedExp 2 3 = 0 := by
      rw [Fin.ext_iff, standardTruncatedExp_of_pow_le (N := 2) (k := 1) (j := (3 : Fin 4))
        (by norm_num) (by norm_num)]; rfl
    have hshift : ∀ b c : Fin 4, xorFin 2 m b = c →
        (p b).val = (standardTruncatedExp 2 c).val := fun b c hxc ↦ by
      dsimp only [p]; rw [← hxc]; exact hm b
    have htarg : isRefutedTargetBlock p = true := by
      fin_cases m
      · have hp : p = ![2, 1, 0, 0] := funext fun i ↦ by
          fin_cases i
          · exact Fin.ext ((hshift 0 0 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he0))
          · exact Fin.ext ((hshift 1 1 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he1))
          · exact Fin.ext ((hshift 2 2 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he2))
          · exact Fin.ext ((hshift 3 3 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he3))
        rw [hp]; decide
      · have hp : p = ![1, 2, 0, 0] := funext fun i ↦ by
          fin_cases i
          · exact Fin.ext ((hshift 0 1 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he1))
          · exact Fin.ext ((hshift 1 0 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he0))
          · exact Fin.ext ((hshift 2 3 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he3))
          · exact Fin.ext ((hshift 3 2 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he2))
        rw [hp]; decide
      · have hp : p = ![0, 0, 2, 1] := funext fun i ↦ by
          fin_cases i
          · exact Fin.ext ((hshift 0 2 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he2))
          · exact Fin.ext ((hshift 1 3 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he3))
          · exact Fin.ext ((hshift 2 0 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he0))
          · exact Fin.ext ((hshift 3 1 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he1))
        rw [hp]; decide
      · have hp : p = ![0, 0, 1, 2] := funext fun i ↦ by
          fin_cases i
          · exact Fin.ext ((hshift 0 3 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he3))
          · exact Fin.ext ((hshift 1 2 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he2))
          · exact Fin.ext ((hshift 2 1 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he1))
          · exact Fin.ext ((hshift 3 0 (Fin.ext (by rw [val_xorFin]; decide))).trans
              (congrArg Fin.val he0))
        rw [hp]; decide
    exact hlt_of_target r' hout htarg

/-- Direct universal refutation of the single-block node-reduction norm-nondecrease claim across all
dimensions `N` (`jdl_gabardo_plain.tex:410-418`). -/
theorem single_block_node_reduction_false :
    ¬ (∀ (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (L : ℕ) (_hL : L < N) (b : Fin (2 ^ L)),
      (∀ L', HasNodeAtLevel N r L' → L' ≤ L) →
      HasNodeAtLevelOn N r (dyadicBlock N L b) L →
      IsCompleteAboveNodeOn N r (dyadicBlock N L b) L →
      ∃ r' : Fin (2 ^ N) → Fin (N + 1),
        (∀ j ∉ dyadicBlock N L b, r' j = r j) ∧
        (∀ j ∈ dyadicBlock N L b, (r j).val < L → r' j = r j) ∧
        (∀ j ∈ dyadicBlock N L b, L ≤ (r j).val → L ≤ (r' j).val) ∧
        (∀ L', L ≤ L' → ¬ HasNodeAtLevelOn N r' (dyadicBlock N L b) L') ∧
        ‖dyadicTruncatedWH N r‖ ≤ ‖dyadicTruncatedWH N r'‖) := by
  intro hall
  obtain ⟨_, hdeep, hnodeB, _, hcomp, _⟩ := node_reduction_standing_nonvacuous
  obtain ⟨r', hout, _, hge, hno, hle⟩ :=
    hall 3 ![0, 3, 0, 3, 1, 1, 2, 3] 1 (by omega) 0 hdeep hnodeB hcomp
  exact node_reduction_norm_nondecrease_refuted.1 ⟨r', hout, hge, hno, hle⟩

end Papers.arxiv_2602_17627
