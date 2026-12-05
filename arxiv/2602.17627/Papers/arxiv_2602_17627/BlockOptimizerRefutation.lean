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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutation of the Block-Optimizer $\ell^1$-Sum Step in Proposition 7

Faithful formal disproof (under standard Lean axioms) of the block-optimizer $\ell^1$-coefficient
sum claim in the proof of Proposition 7 (`\label{prop:strong_dyad}`, `jdl_gabardo_plain.tex` lines
415–417) of Lakey (`arXiv:2602.17627v1`) on `B = dyadicBlock 3 1 0 = {0,1,2,3}`:
1. `exists_unit_maximizer_dyadicBlock310` guarantees non-vacuous existence of nonnegative unit
   maximizers `c` of `‖W_{r, B} c‖` for every `N = 3` DTWH matrix `W_{3, r}`.
2. `block_optimizer_l1_sum_refuted` certifies by Frobenius eigenvector-perturbation bounds that
   both `r₀ = ![0, 3, 0, 3, 1, 1, 2, 3]` (strictly above and at/above level `1`) and
   `r₁ = ![3, 1, 3, 1, 1, 1, 2, 3]` (over all of `B`) achieve strictly larger `ℓ¹` and
   signed coefficient sums than the corresponding node-eliminated or complete-branch replacements.

## Main declarations

* `Papers.arxiv_2602_17627.exists_unit_maximizer_dyadicBlock310`,
  `Papers.arxiv_2602_17627.block_optimizer_l1_sum_refuted`

## Source correspondence

* `\label{prop:strong_dyad}` (`jdl_gabardo_plain.tex:415-417`):
  `exists_unit_maximizer_dyadicBlock310`, `block_optimizer_l1_sum_refuted`.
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

private theorem walshSignInt3_two_ne (j k : Fin 4)
    (h1 : j.val / 4 = k.val / 4) (h2 : j.val / 2 ≠ k.val / 2) :
    walshSignInt3 2 ⟨j.val, by omega⟩ ≠ walshSignInt3 2 ⟨k.val, by omega⟩ := by
  revert j k; decide

private theorem hasNodeB3_level1_sound {p : Fin 4 → Fin 4} {r' : Fin 8 → Fin 4}
    (hp : ∀ j : Fin 4, r' ⟨j.val, by omega⟩ = p j) (hnode : hasNodeB3 p 1 = true) :
    HasNodeAtLevelOn 3 r' (dyadicBlock 3 1 0) 1 := by
  simp only [hasNodeB3, anyFin4_eq_true, decide_eq_true_eq] at hnode
  obtain ⟨j, k, hrj, hrk, hdivL, hdivL1⟩ := hnode
  let j' : Fin 8 := ⟨j.val, by omega⟩
  let k' : Fin 8 := ⟨k.val, by omega⟩
  have hjB : j' ∈ dyadicBlock 3 1 0 := by
    rw [mem_dyadicBlock_iff, Fin.val_zero]; dsimp only [j']; norm_num
  have hkB : k' ∈ dyadicBlock 3 1 0 := by
    rw [mem_dyadicBlock_iff, Fin.val_zero]; dsimp only [k']; norm_num
  have hrj' : 1 < (r' j').val := by dsimp only [j']; rw [hp j]; exact hrj
  have hrk' : 1 < (r' k').val := by dsimp only [k']; rw [hp k]; exact hrk
  have hmin : 2 ^ 1 < min (2 ^ (r' j').val) (2 ^ (r' k').val) :=
    lt_min (Nat.pow_lt_pow_right (by omega) hrj') (Nat.pow_lt_pow_right (by omega) hrk')
  have hdot : (fun n ↦ dyadicTruncatedWH 3 r' n j') ⬝ᵥ
      (fun n ↦ dyadicTruncatedWH 3 r' n k') = 0 := by
    by_contra hne0
    have hdivm := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff 3 r' j' k').mp hne0
    let m := min (r' j').val (r' k').val
    have hmL1 : 1 + 1 ≤ m := by omega
    have hm3 : m ≤ 3 := le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (r' j').isLt)
    have hpow : 2 ^ (3 - (1 + 1)) = 2 ^ (3 - m) * 2 ^ ((3 - (1 + 1)) - (3 - m)) := by
      rw [← pow_add]; congr 1; omega
    apply hdivL1
    change j'.val / 2 ^ (3 - (1 + 1)) = k'.val / 2 ^ (3 - (1 + 1))
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivm]
  have heq_rows : ∀ n : Fin (2 ^ 3), n.val < 2 ^ 1 →
      dyadicTruncatedWH 3 r' n j' = dyadicTruncatedWH 3 r' n k' := by
    intro n hn
    simp only [dyadicTruncatedWH_apply, lt_trans hn (lt_min_iff.mp hmin).1,
      lt_trans hn (lt_min_iff.mp hmin).2, ↓reduceIte, walshHadamard_apply]
    rw [walshSign_prefix (N := 3) (by omega) hn, walshSign_prefix (N := 3) (by omega) hn]
    change _ * walshSign 1 n.val (j.val / 2 ^ (3 - 1)) =
      _ * walshSign 1 n.val (k.val / 2 ^ (3 - 1))
    rw [hdivL]
  have hdiff_row : dyadicTruncatedWH 3 r' ⟨2 ^ 1, by decide⟩ j' ≠
      dyadicTruncatedWH 3 r' ⟨2 ^ 1, by decide⟩ k' := by
    simp only [dyadicTruncatedWH_three_apply, dtwhInt3, (lt_min_iff.mp hmin).1,
      (lt_min_iff.mp hmin).2, ↓reduceIte]
    have hsqrt : ((2 : ℝ) ^ 3)⁻¹.sqrt ≠ 0 := by positivity
    intro heq
    have hsInt : walshSignInt3 ⟨2 ^ 1, by decide⟩ j' = walshSignInt3 ⟨2 ^ 1, by decide⟩ k' :=
      Int.cast_injective (mul_left_cancel₀ hsqrt heq)
    have hfin2 : (⟨2 ^ 1, by decide⟩ : Fin 8) = 2 := rfl
    rw [hfin2] at hsInt
    exact walshSignInt3_two_ne j k hdivL hdivL1 hsInt
  exact (hasNodeAtLevelOn_def 3 r' (dyadicBlock 3 1 0) 1).mpr
    ⟨j', hjB, k', hkB, hmin, hdot, heq_rows, by decide, hdiff_row⟩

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

private noncomputable def blockMat3 (p : Fin 4 → Fin 4) : Matrix (Fin 8) (Fin 4) ℝ :=
  Matrix.of fun n j ↦ ((2 : ℝ) ^ 3)⁻¹.sqrt * (dtwhInt3 (blockExtend3 p) n ⟨j.val, by omega⟩ : ℝ)

private def blockGramInt3 (p : Fin 4 → Fin 4) (j k : Fin 4) : ℤ :=
  dtwhGramInt3 (blockExtend3 p) ⟨j.val, by omega⟩ ⟨k.val, by omega⟩

private theorem blockGramInt3_symm (p : Fin 4 → Fin 4) (j k : Fin 4) :
    blockGramInt3 p j k = blockGramInt3 p k j := by
  simp only [blockGramInt3, dtwhGramInt3, dot8Int]
  ring

private theorem eight_mul_blockMat3_norm_sq (p : Fin 4 → Fin 4) (x : Fin 4 → ℝ) :
    8 * ‖WithLp.toLp 2 (blockMat3 p *ᵥ x)‖ ^ 2 =
      ∑ i : Fin 4, x i * ∑ j : Fin 4, (blockGramInt3 p i j : ℝ) * x j := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, blockMat3, Matrix.of_apply]
  have hsq : (((2 : ℝ) ^ 3)⁻¹.sqrt) ^ 2 = (1 : ℝ) / 8 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hterm : ∀ n : Fin 8,
      (∑ j : Fin 4, ((2 : ℝ) ^ 3)⁻¹.sqrt *
        (dtwhInt3 (blockExtend3 p) n ⟨j.val, by omega⟩ : ℝ) * x j) ^ 2 =
      (∑ i : Fin 4, ∑ j : Fin 4,
        (dtwhInt3 (blockExtend3 p) n ⟨i.val, by omega⟩ : ℝ) *
        (dtwhInt3 (blockExtend3 p) n ⟨j.val, by omega⟩ : ℝ) * (x i * x j)) / 8 := by
    intro n
    have hmul : ∑ j : Fin 4, ((2 : ℝ) ^ 3)⁻¹.sqrt *
        (dtwhInt3 (blockExtend3 p) n ⟨j.val, by omega⟩ : ℝ) * x j =
        ((2 : ℝ) ^ 3)⁻¹.sqrt * ∑ j : Fin 4,
          (dtwhInt3 (blockExtend3 p) n ⟨j.val, by omega⟩ : ℝ) * x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, mul_pow, hsq, sq, Finset.sum_mul_sum]
    have hs : (∑ i : Fin 4, ∑ j : Fin 4,
        ((dtwhInt3 (blockExtend3 p) n ⟨i.val, by omega⟩ : ℝ) * x i) *
        ((dtwhInt3 (blockExtend3 p) n ⟨j.val, by omega⟩ : ℝ) * x j)) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (dtwhInt3 (blockExtend3 p) n ⟨i.val, by omega⟩ : ℝ) *
          (dtwhInt3 (blockExtend3 p) n ⟨j.val, by omega⟩ : ℝ) * (x i * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs, one_div, mul_comm, div_eq_mul_inv]
  simp_rw [hterm, ← Finset.sum_div, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [blockGramInt3, dtwhGramInt3, ← Finset.sum_mul, ← sum_fin8_eq_dot8Int, Int.cast_sum,
    Int.cast_mul]
  ring

private theorem block_sum_bounds_of_cert (p : Fin 4 → Fin 4) (S : Finset (Fin 4))
    (u₀ : Fin 4 → ℤ) (rN fN eN loN hiN dN : ℤ)
    (hfN_nn : 0 ≤ fN) (heN_nn : 0 ≤ eN) (hdN_pos : 0 < dN) (hdN_lt : dN < 1000)
    (hgap : fN < rN) (hd_eq : 200 * eN ≤ dN * (rN - fN))
    (hloN_nn : 0 ≤ loN) (hhiN_nn : 0 ≤ hiN)
    (hu₀_pos : ∀ i : Fin 4, 0 < u₀ i)
    (hcert : let D : ℤ := ∑ i : Fin 4, u₀ i ^ 2
      let Au₀ : Fin 4 → ℤ := fun i ↦ ∑ j : Fin 4, blockGramInt3 p i j * u₀ j
      let numR : ℤ := ∑ i : Fin 4, u₀ i * Au₀ i
      let res2 : ℤ := ∑ i : Fin 4, (D * Au₀ i - numR * u₀ i) ^ 2
      let N2 : ℤ := ∑ i : Fin 4, ∑ j : Fin 4, (D ^ 2 * blockGramInt3 p i j - numR * u₀ i * u₀ j) ^ 2
      let sumS : ℤ := ∑ j ∈ S, u₀ j
      rN * D ≤ 1000 * numR ∧
      10000 ^ 2 * res2 ≤ eN ^ 2 * D ^ 3 ∧
      1000 ^ 2 * N2 ≤ fN ^ 2 * D ^ 4 ∧
      loN ^ 2 * D ≤ 1000 ^ 2 * sumS ^ 2 ∧
      1000 ^ 2 * sumS ^ 2 ≤ hiN ^ 2 * D ∧
      ∀ j : Fin 4, dN ^ 2 * 1000000 * D < (1000000 - dN ^ 2) ^ 2 * u₀ j ^ 2)
    {x : Fin 4 → ℝ} (hx_norm : ∑ i : Fin 4, x i ^ 2 = 1)
    (hx_max : ∀ y : Fin 4 → ℝ, ∑ i : Fin 4, y i ^ 2 = 1 →
      ‖WithLp.toLp 2 (blockMat3 p *ᵥ y)‖ ≤ ‖WithLp.toLp 2 (blockMat3 p *ᵥ x)‖) :
    ((1 - ((dN : ℝ) / 1000) ^ 2) * ((loN : ℝ) / 1000) - 2 * ((dN : ℝ) / 1000) ≤
        ∑ j ∈ S, |x j|) ∧
      (∑ j ∈ S, |x j| ≤ (hiN : ℝ) / 1000 + 2 * ((dN : ℝ) / 1000)) ∧
      |∑ j ∈ S, x j| = ∑ j ∈ S, |x j| := by
  dsimp only at hcert
  set D_int : ℤ := ∑ i : Fin 4, u₀ i ^ 2
  set Au₀ : Fin 4 → ℤ := fun i ↦ ∑ j : Fin 4, blockGramInt3 p i j * u₀ j
  set numR_int : ℤ := ∑ i : Fin 4, u₀ i * Au₀ i
  set res2_int : ℤ := ∑ i : Fin 4, (D_int * Au₀ i - numR_int * u₀ i) ^ 2
  set N2_int : ℤ :=
    ∑ i : Fin 4, ∑ j : Fin 4, (D_int ^ 2 * blockGramInt3 p i j - numR_int * u₀ i * u₀ j) ^ 2
  set sumS_int : ℤ := ∑ j ∈ S, u₀ j
  rcases hcert with ⟨hcR, hcEps, hcF, hcLo, hcHi, hcSign⟩
  have hD_int_pos : 0 < D_int :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hu₀_pos i)) ⟨0, Finset.mem_univ 0⟩
  let D : ℝ := (D_int : ℝ)
  have hD_pos : 0 < D := Int.cast_pos.mpr hD_int_pos
  have hsD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  let u : Fin 4 → ℝ := fun i ↦ (u₀ i : ℝ) / Real.sqrt D
  have hu_pos : ∀ i : Fin 4, 0 < u i := fun i ↦ div_pos (Int.cast_pos.mpr (hu₀_pos i)) hsD_pos
  have hu_norm : ∑ i : Fin 4, u i ^ 2 = 1 := by
    have hs : ∑ i : Fin 4, u i ^ 2 = (∑ i : Fin 4, (u₀ i : ℝ) ^ 2) / Real.sqrt D ^ 2 := by
      simp_rw [u, div_pow, ← Finset.sum_div]
    have hD_eq : ∑ i : Fin 4, (u₀ i : ℝ) ^ 2 = D := by
      dsimp only [D, D_int]; push_cast; rfl
    rw [hs, Real.sq_sqrt hD_pos.le, hD_eq, div_self hD_pos.ne']
  let G : Fin 4 → Fin 4 → ℝ := fun i j ↦ (blockGramInt3 p i j : ℝ)
  have hG_symm : ∀ i j, G i j = G j i := fun i j ↦ by
    dsimp only [G]; exact congrArg Int.cast (blockGramInt3_symm p i j)
  let Au : Fin 4 → ℝ := fun i ↦ ∑ j : Fin 4, G i j * u j
  let R : ℝ := ∑ i : Fin 4, u i * Au i
  have hR_eq : R = (numR_int : ℝ) / D := by
    simp only [R, Au, G, u, numR_int, Au₀, Int.cast_sum, Int.cast_mul]
    have hterm : ∀ i : Fin 4,
        ((u₀ i : ℝ) / Real.sqrt D) *
          ∑ j : Fin 4, (blockGramInt3 p i j : ℝ) * ((u₀ j : ℝ) / Real.sqrt D) =
        ((u₀ i : ℝ) * ∑ j : Fin 4, (blockGramInt3 p i j : ℝ) * (u₀ j : ℝ)) / D := fun i ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
      have hs_ne : Real.sqrt D ≠ 0 := hsD_pos.ne'
      field_simp; rw [hsq]; ring
    simp_rw [hterm, ← Finset.sum_div]
  let qR : ℝ := (rN : ℝ) / 1000
  let qF : ℝ := (fN : ℝ) / 1000
  let qEps : ℝ := (eN : ℝ) / 10000
  let δ : ℝ := (dN : ℝ) / 1000
  let qLo : ℝ := (loN : ℝ) / 1000
  let qHi : ℝ := (hiN : ℝ) / 1000
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by norm_num)]; exact_mod_cast hdN_lt
  have hqR_le : qR ≤ R := by
    rw [hR_eq]; dsimp only [qR]
    rw [div_le_div_iff₀ (by norm_num) hD_pos]
    have hcR' := (Int.cast_le (R := ℝ)).mpr hcR
    push_cast at hcR'
    dsimp only [D]
    linarith
  have hxR : R ≤ ∑ i : Fin 4, x i * ∑ j : Fin 4, G i j * x j := by
    have hle_norm := hx_max u hu_norm
    have hsq : 8 * ‖WithLp.toLp 2 (blockMat3 p *ᵥ u)‖ ^ 2 ≤
        8 * ‖WithLp.toLp 2 (blockMat3 p *ᵥ x)‖ ^ 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (blockMat3 p *ᵥ u)),
        norm_nonneg (WithLp.toLp 2 (blockMat3 p *ᵥ x))]
    rwa [eight_mul_blockMat3_norm_sq, eight_mul_blockMat3_norm_sq] at hsq
  let res : Fin 4 → ℝ := fun i ↦ Au i - R * u i
  have hres_sq : ∑ i : Fin 4, res i ^ 2 ≤ qEps ^ 2 := by
    have hAu_eq : ∀ i : Fin 4, res i =
        ((D_int * Au₀ i - numR_int * u₀ i : ℤ) : ℝ) / (D * Real.sqrt D) := fun i ↦ by
      have hAu : Au i = (Au₀ i : ℝ) / Real.sqrt D := by
        simp only [Au, G, u, Au₀, Int.cast_sum, Int.cast_mul, mul_div_assoc', ← Finset.sum_div]
      dsimp only [res, u]
      rw [hAu, hR_eq]
      dsimp only [D]
      have hD_ne : (D_int : ℝ) ≠ 0 := by exact_mod_cast hD_int_pos.ne'
      have hs_ne : Real.sqrt (D_int : ℝ) ≠ 0 := hsD_pos.ne'
      field_simp
      push_cast
      ring
    have hsum_res : ∑ i : Fin 4, res i ^ 2 = (res2_int : ℝ) / D ^ 3 := by
      simp_rw [hAu_eq, div_pow, ← Finset.sum_div]
      simp only [res2_int, Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_mul]
      congr 1
      rw [mul_pow, Real.sq_sqrt hD_pos.le]
      ring
    rw [hsum_res]; dsimp only [qEps]
    rw [div_pow, div_le_div_iff₀ (pow_pos hD_pos 3) (by norm_num)]
    have hcEps' := (Int.cast_le (R := ℝ)).mpr hcEps
    push_cast at hcEps'
    dsimp only [D]
    norm_num at hcEps' ⊢
    linarith
  let Nmat : Fin 4 → Fin 4 → ℝ := fun i j ↦ G i j - R * (u i * u j)
  have hN_sq : ∑ i : Fin 4, ∑ j : Fin 4, Nmat i j ^ 2 ≤ qF ^ 2 := by
    have hN_eq : ∀ i j : Fin 4, Nmat i j =
        ((D_int ^ 2 * blockGramInt3 p i j - numR_int * u₀ i * u₀ j : ℤ) : ℝ) / D ^ 2 :=
      fun i j ↦ by
        dsimp only [Nmat, G, u]
        rw [hR_eq]
        dsimp only [D]
        push_cast
        have hD_ne : (D_int : ℝ) ≠ 0 := by exact_mod_cast hD_int_pos.ne'
        have hs_ne : Real.sqrt (D_int : ℝ) ≠ 0 := hsD_pos.ne'
        field_simp
        rw [Real.sq_sqrt hD_pos.le]
        ring
    have hsum_N : ∑ i : Fin 4, ∑ j : Fin 4, Nmat i j ^ 2 = (N2_int : ℝ) / D ^ 4 := by
      simp_rw [hN_eq, div_pow, ← Finset.sum_div]
      simp only [N2_int, Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_mul]
      congr 1; ring
    rw [hsum_N]; dsimp only [qF]
    rw [div_pow, div_le_div_iff₀ (pow_pos hD_pos 4) (by norm_num)]
    have hcF' := (Int.cast_le (R := ℝ)).mpr hcF
    push_cast at hcF'
    dsimp only [D]
    norm_num at hcF' ⊢
    linarith
  let α : ℝ := ∑ i : Fin 4, x i * u i
  let w : Fin 4 → ℝ := fun i ↦ x i - α * u i
  have hw_orth : ∑ i : Fin 4, w i * u i = 0 := by
    have hterm : ∀ i : Fin 4, w i * u i = x i * u i - α * (u i ^ 2) := fun i ↦ by
      dsimp only [w]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_norm, mul_one]
    exact sub_self α
  have hw_norm_sq : α ^ 2 + ∑ i : Fin 4, w i ^ 2 = 1 := by
    have hterm : ∀ i : Fin 4, x i ^ 2 = α ^ 2 * u i ^ 2 + 2 * α * (w i * u i) + w i ^ 2 := by
      intro i
      have hx : x i = α * u i + w i := by simp only [w, add_sub_cancel]
      rw [hx]; ring
    calc α ^ 2 + ∑ i : Fin 4, w i ^ 2
        = α ^ 2 * (∑ i : Fin 4, u i ^ 2) + 2 * α * (∑ i : Fin 4, w i * u i) +
            ∑ i : Fin 4, w i ^ 2 := by
          rw [hu_norm, hw_orth]; ring
      _ = ∑ i : Fin 4, (α ^ 2 * u i ^ 2 + 2 * α * (w i * u i) + w i ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i : Fin 4, x i ^ 2 := Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
      _ = 1 := hx_norm
  have hα_abs_le : |α| ≤ 1 := by
    have hwnn : 0 ≤ ∑ i : Fin 4, w i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hαsq : α ^ 2 ≤ 1 := by linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using hαsq) zero_le_one)
  have hquad : ∑ i : Fin 4, x i * ∑ j : Fin 4, G i j * x j =
      α ^ 2 * R + 2 * α * (∑ i : Fin 4, w i * res i) +
        ∑ i : Fin 4, ∑ j : Fin 4, w i * Nmat i j * w j := by
    have hx_split : ∀ i, x i = α * u i + w i := fun i ↦ by simp only [w, add_sub_cancel]
    have hAu_sum : ∑ i : Fin 4, w i * Au i = ∑ i : Fin 4, w i * res i := by
      have hterm : ∀ i, w i * res i = w i * Au i - R * (w i * u i) := fun i ↦ by
        dsimp only [res]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_orth, mul_zero, sub_zero]
    have hcross : ∑ i : Fin 4, w i * ∑ j : Fin 4, G i j * (α * u j) =
        α * ∑ i : Fin 4, w i * res i := by
      rw [← hAu_sum]
      dsimp only [Au]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hcross2 : ∑ i : Fin 4, (α * u i) * ∑ j : Fin 4, G i j * w j =
        α * ∑ i : Fin 4, w i * res i := by
      rw [← hcross]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hG_symm]; ring
    have hww : ∑ i : Fin 4, w i * ∑ j : Fin 4, G i j * w j =
        ∑ i : Fin 4, ∑ j : Fin 4, w i * Nmat i j * w j := by
      have hRww : ∑ i : Fin 4, ∑ j : Fin 4, w i * (R * (u i * u j)) * w j = 0 := by
        have ht : ∀ i j : Fin 4, w i * (R * (u i * u j)) * w j =
            R * ((w i * u i) * (w j * u j)) := fun i j ↦ by ring
        simp_rw [ht, ← Finset.mul_sum, ← Finset.sum_mul, hw_orth, zero_mul, mul_zero]
      have hNexp : ∑ i : Fin 4, ∑ j : Fin 4, w i * Nmat i j * w j =
          (∑ i : Fin 4, ∑ j : Fin 4, w i * G i j * w j) -
            ∑ i : Fin 4, ∑ j : Fin 4, w i * (R * (u i * u j)) * w j := by
        simp_rw [Nmat, mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hNexp, hRww, sub_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have huu : ∑ i : Fin 4, (α * u i) * ∑ j : Fin 4, G i j * (α * u j) = α ^ 2 * R := by
      dsimp only [R, Au]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc ∑ i : Fin 4, x i * ∑ j : Fin 4, G i j * x j
        = ∑ i : Fin 4, (α * u i + w i) * ∑ j : Fin 4, G i j * (α * u j + w j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hx_split i]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hx_split j]
      _ = (∑ i : Fin 4, (α * u i) * ∑ j : Fin 4, G i j * (α * u j)) +
            (∑ i : Fin 4, (α * u i) * ∑ j : Fin 4, G i j * w j) +
            (∑ i : Fin 4, w i * ∑ j : Fin 4, G i j * (α * u j)) +
            (∑ i : Fin 4, w i * ∑ j : Fin 4, G i j * w j) := by
          have hexp : ∀ i : Fin 4, (α * u i + w i) * ∑ j : Fin 4, G i j * (α * u j + w j) =
              ((α * u i) * ∑ j : Fin 4, G i j * (α * u j)) +
              ((α * u i) * ∑ j : Fin 4, G i j * w j) +
              (w i * ∑ j : Fin 4, G i j * (α * u j)) +
              (w i * ∑ j : Fin 4, G i j * w j) := fun i ↦ by
            have hin : ∑ j : Fin 4, G i j * (α * u j + w j) =
                (∑ j : Fin 4, G i j * (α * u j)) + ∑ j : Fin 4, G i j * w j := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hin]; ring
          simp_rw [hexp, Finset.sum_add_distrib]
      _ = α ^ 2 * R + 2 * α * (∑ i : Fin 4, w i * res i) +
            ∑ i : Fin 4, ∑ j : Fin 4, w i * Nmat i j * w j := by
          rw [huu, hcross2, hcross, hww]; ring
  let W : ℝ := Real.sqrt (∑ i : Fin 4, w i ^ 2)
  have hW_nn : 0 ≤ W := Real.sqrt_nonneg _
  have hW_sq : W ^ 2 = ∑ i : Fin 4, w i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hqEps_nn : 0 ≤ qEps := div_nonneg (Int.cast_nonneg heN_nn) (by norm_num)
  have hqF_nn : 0 ≤ qF := div_nonneg (Int.cast_nonneg hfN_nn) (by norm_num)
  have hres_bd : |∑ i : Fin 4, w i * res i| ≤ qEps * W := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w res
    have hsq : (∑ i : Fin 4, w i * res i) ^ 2 ≤ (qEps * W) ^ 2 := by
      rw [mul_pow, hW_sq, mul_comm (qEps ^ 2)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hres_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg hqEps_nn hW_nn))
  have hN_bd : ∑ i : Fin 4, ∑ j : Fin 4, w i * Nmat i j * w j ≤ qF * W ^ 2 := by
    have hflat : ∑ i : Fin 4, ∑ j : Fin 4, w i * Nmat i j * w j =
        ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), (w p.1 * w p.2) * Nmat p.1 p.2 := by
      rw [← Finset.univ_product_univ,
        Finset.sum_product' Finset.univ Finset.univ (fun i j ↦ (w i * w j) * Nmat i j)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 × Fin 4))
      (fun q ↦ w q.1 * w q.2) (fun q ↦ Nmat q.1 q.2)
    have hwprod : ∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), (w q.1 * w q.2) ^ 2 = W ^ 4 := by
      rw [← Finset.univ_product_univ,
        Finset.sum_product' Finset.univ Finset.univ (fun i j ↦ (w i * w j) ^ 2)]
      have ht : ∑ i : Fin 4, ∑ j : Fin 4, (w i * w j) ^ 2 =
          (∑ i : Fin 4, w i ^ 2) * (∑ j : Fin 4, w j ^ 2) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [ht, ← hW_sq]; ring
    have hNflat : ∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), Nmat q.1 q.2 ^ 2 =
        ∑ i : Fin 4, ∑ j : Fin 4, Nmat i j ^ 2 := by
      rw [← Finset.univ_product_univ]
      exact Finset.sum_product' Finset.univ Finset.univ (fun i j ↦ Nmat i j ^ 2)
    rw [hflat]
    have hsq : (∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        (w q.1 * w q.2) * Nmat q.1 q.2) ^ 2 ≤ (qF * W ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul]
      calc (∑ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), (w q.1 * w q.2) * Nmat q.1 q.2) ^ 2
          ≤ W ^ 4 * (∑ i : Fin 4, ∑ j : Fin 4, Nmat i j ^ 2) := by
            simpa [hwprod, hNflat] using hcs
        _ ≤ W ^ 4 * qF ^ 2 := mul_le_mul_of_nonneg_left hN_sq (by positivity)
        _ = qF ^ 2 * W ^ (2 * 2) := by ring
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hqF_nn (sq_nonneg W))).2
  have h2α : 2 * α * (∑ i : Fin 4, w i * res i) ≤ 2 * qEps * W := by
    calc 2 * α * (∑ i : Fin 4, w i * res i)
        ≤ |2 * α * (∑ i : Fin 4, w i * res i)| := le_abs_self _
      _ = 2 * |α| * |∑ i : Fin 4, w i * res i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ 2 * 1 * (qEps * W) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_abs_le (by norm_num)) hres_bd
            (abs_nonneg _) (by norm_num)
      _ = 2 * qEps * W := by ring
  have hW_ineq : (qR - qF) * W ^ 2 ≤ 2 * qEps * W := by
    have hα2_eq : α ^ 2 = 1 - W ^ 2 := by linarith [hw_norm_sq, hW_sq]
    rw [hquad, hα2_eq] at hxR
    have hstep : R ≤ (1 - W ^ 2) * R + 2 * qEps * W + qF * W ^ 2 := by linarith [hxR, h2α, hN_bd]
    have hW_gap : (R - qF) * W ^ 2 ≤ 2 * qEps * W := by linarith
    have hq_gap : (qR - qF) * W ^ 2 ≤ (R - qF) * W ^ 2 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hqR_le qF) (sq_nonneg W)
    exact hq_gap.trans hW_gap
  have hW_le_δ : W ≤ δ := by
    have hgap_pos : 0 < qR - qF := by
      dsimp only [qR, qF]; rw [← sub_div, div_pos_iff]
      left; exact ⟨sub_pos.mpr (Int.cast_lt.mpr hgap), by norm_num⟩
    have hd_real : 2 * qEps ≤ δ * (qR - qF) := by
      have h : 200 * (eN : ℝ) ≤ (dN : ℝ) * ((rN : ℝ) - (fN : ℝ)) := by
        exact_mod_cast hd_eq
      dsimp only [qEps, δ, qR, qF]
      rw [mul_div_assoc', ← sub_div, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
    · rw [← hW0]; exact hδ_pos.le
    · have hW_le_ratio : W ≤ 2 * qEps / (qR - qF) := by
        rw [le_div_iff₀ hgap_pos]
        have : (qR - qF) * W * W ≤ (2 * qEps) * W := by linarith [hW_ineq]
        exact (mul_le_mul_iff_left₀ hWpos).mp (by linarith)
      exact hW_le_ratio.trans ((div_le_iff₀ hgap_pos).mpr (by linarith))
  have hw_abs_le : ∀ i : Fin 4, |w i| ≤ δ := fun i ↦ by
    have hsq : w i ^ 2 ≤ W ^ 2 := by
      rw [hW_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
    exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans (pow_le_pow_left₀ hW_nn hW_le_δ 2)) hδ_pos.le)
  have h1δ_nn : 0 ≤ 1 - δ ^ 2 := by
    have hδ2 : δ ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_pos hδ_pos]; exact hδ_lt.le
    exact sub_nonneg.mpr hδ2
  have hw_l1_le : ∑ j ∈ S, |w j| ≤ 2 * δ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ |w j|)
    have hcard_le : (S.card : ℝ) ≤ 4 := by
      have : S.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ S
      rw [Finset.card_fin] at this; exact_mod_cast this
    have hsq_sum : ∑ j ∈ S, |w j| ^ 2 ≤ W ^ 2 := by
      rw [hW_sq]
      simp_rw [sq_abs]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦ sq_nonneg _
    have hsq : (∑ j ∈ S, |w j|) ^ 2 ≤ (2 * δ) ^ 2 := by
      calc (∑ j ∈ S, |w j|) ^ 2
          = (∑ j ∈ S, (1 : ℝ) * |w j|) ^ 2 := by simp
        _ ≤ (∑ _j ∈ S, (1 : ℝ) ^ 2) * ∑ j ∈ S, |w j| ^ 2 := hcs
        _ = (S.card : ℝ) * ∑ j ∈ S, |w j| ^ 2 := by simp
        _ ≤ 4 * (δ ^ 2) :=
            mul_le_mul hcard_le (hsq_sum.trans (pow_le_pow_left₀ hW_nn hW_le_δ 2))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
        _ = (2 * δ) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg zero_le_two hδ_pos.le)).2
  have hα_lower : 1 - δ ^ 2 ≤ |α| := by
    have hsq : (1 - δ ^ 2) ^ 2 ≤ α ^ 2 := by
      have hα2 : α ^ 2 = 1 - W ^ 2 := by linarith [hw_norm_sq, hW_sq]
      have hW2 : W ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hW_nn hW_le_δ 2
      have hle1 : (1 - δ ^ 2) ^ 2 ≤ 1 - δ ^ 2 :=
        mul_le_of_le_one_left h1δ_nn (sub_le_self 1 (sq_nonneg δ)) |> fun h ↦ by
          simpa [sq] using h
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg h1δ_nn] at habs
  have huS_nn : 0 ≤ ∑ j ∈ S, u j := Finset.sum_nonneg fun j _ ↦ (hu_pos j).le
  have hsum_sq_u : (∑ j ∈ S, u j) ^ 2 = (sumS_int : ℝ) ^ 2 / D := by
    have hs : ∑ j ∈ S, u j = (sumS_int : ℝ) / Real.sqrt D := by
      simp only [u, sumS_int, ← Finset.sum_div, Int.cast_sum]
    rw [hs, div_pow, Real.sq_sqrt hD_pos.le]
  have huS_lo : qLo ≤ ∑ j ∈ S, u j := by
    have hcLo' := (Int.cast_le (R := ℝ)).mpr hcLo
    push_cast at hcLo'
    have hqLo_nn : 0 ≤ qLo := div_nonneg (Int.cast_nonneg hloN_nn) (by norm_num)
    have hsq : qLo ^ 2 ≤ (∑ j ∈ S, u j) ^ 2 := by
      rw [hsum_sq_u]; dsimp only [qLo]; rw [div_pow, div_le_div_iff₀ (by norm_num) hD_pos]
      dsimp only [D]
      norm_num at hcLo' ⊢
      linarith
    exact (sq_le_sq₀ hqLo_nn huS_nn).mp hsq
  have huS_hi : ∑ j ∈ S, u j ≤ qHi := by
    have hcHi' := (Int.cast_le (R := ℝ)).mpr hcHi
    push_cast at hcHi'
    have hqHi_nn : 0 ≤ qHi := div_nonneg (Int.cast_nonneg hhiN_nn) (by norm_num)
    have hsq : (∑ j ∈ S, u j) ^ 2 ≤ qHi ^ 2 := by
      rw [hsum_sq_u]; dsimp only [qHi]; rw [div_pow, div_le_div_iff₀ hD_pos (by norm_num)]
      dsimp only [D]
      norm_num at hcHi' ⊢
      linarith
    exact (sq_le_sq₀ huS_nn hqHi_nn).mp hsq
  have hx_lo : (1 - δ ^ 2) * qLo - 2 * δ ≤ ∑ j ∈ S, |x j| := by
    have hstep : ∑ j ∈ S, (|α| * u j - |w j|) ≤ ∑ j ∈ S, |x j| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hx : x j = α * u j + w j := by simp only [w, add_sub_cancel]
      rw [hx]
      have htri : |α * u j| - |w j| ≤ |α * u j + w j| := by
        have h := abs_sub_abs_le_abs_sub (α * u j) (-w j)
        simpa [sub_neg_eq_add, abs_neg] using h
      rwa [abs_mul, abs_of_pos (hu_pos j)] at htri
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hstep
    have hαu : (1 - δ ^ 2) * qLo ≤ |α| * ∑ j ∈ S, u j :=
      mul_le_mul hα_lower huS_lo (div_nonneg (Int.cast_nonneg hloN_nn) (by norm_num)) (abs_nonneg α)
    linarith
  have hx_hi : ∑ j ∈ S, |x j| ≤ qHi + 2 * δ := by
    have hstep : ∑ j ∈ S, |x j| ≤ ∑ j ∈ S, (|α| * u j + |w j|) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hx : x j = α * u j + w j := by simp only [w, add_sub_cancel]
      rw [hx]
      calc |α * u j + w j| ≤ |α * u j| + |w j| := abs_add_le _ _
        _ = |α| * u j + |w j| := by rw [abs_mul, abs_of_pos (hu_pos j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
    have hαu : |α| * ∑ j ∈ S, u j ≤ 1 * qHi :=
      mul_le_mul hα_abs_le huS_hi huS_nn zero_le_one
    linarith
  have hx_sign : |∑ j ∈ S, x j| = ∑ j ∈ S, |x j| := by
    have hlt_min : ∀ j : Fin 4, δ < (1 - δ ^ 2) * u j := fun j ↦ by
      have hc : (dN : ℝ) ^ 2 * 1000000 * D < (1000000 - (dN : ℝ) ^ 2) ^ 2 * (u₀ j : ℝ) ^ 2 := by
        have h := (Int.cast_lt (R := ℝ)).mpr (hcSign j)
        push_cast at h
        exact h
      have hsq : δ ^ 2 < ((1 - δ ^ 2) * u j) ^ 2 := by
        dsimp only [u, δ]
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hD_pos.le,
          ← mul_div_assoc, div_lt_div_iff₀ (by norm_num) hD_pos]
        have hlhs : (dN : ℝ) ^ 2 * D =
            ((dN : ℝ) ^ 2 * 1000000 * D) / 1000000 := by ring
        have hrhs : (1 - (dN : ℝ) ^ 2 / 1000 ^ 2) ^ 2 * (u₀ j : ℝ) ^ 2 * 1000 ^ 2 =
            ((1000000 - (dN : ℝ) ^ 2) ^ 2 * (u₀ j : ℝ) ^ 2) / 1000000 := by ring
        rw [hlhs, hrhs]
        exact div_lt_div_of_pos_right hc (by norm_num)
      exact (sq_lt_sq₀ hδ_pos.le (mul_nonneg h1δ_nn (hu_pos j).le)).mp hsq
    have hwx : ∀ j : Fin 4, |w j| < |α| * u j := fun j ↦
      (hw_abs_le j).trans_lt ((hlt_min j).trans_le
        (mul_le_mul_of_nonneg_right hα_lower (hu_pos j).le))
    rcases le_or_gt 0 α with hα_nn | hα_neg
    · have hx_pos : ∀ j : Fin 4, 0 ≤ x j := fun j ↦ by
        have h1 : |w j| < α * u j := by
          have h := hwx j
          rwa [abs_of_nonneg hα_nn] at h
        have hx : x j = α * u j + w j := by simp only [w, add_sub_cancel]
        linarith [(abs_le.mp h1.le).1]
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hx_pos j)]
      exact Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hx_pos j)).symm
    · have hx_neg : ∀ j : Fin 4, x j ≤ 0 := fun j ↦ by
        have h1 : |w j| < (-α) * u j := by
          have h := hwx j
          rwa [abs_of_neg hα_neg] at h
        have hx : x j = α * u j + w j := by simp only [w, add_sub_cancel]
        linarith [(abs_le.mp h1.le).2]
      rw [abs_of_nonpos (Finset.sum_nonpos fun j _ ↦ hx_neg j), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (abs_of_nonpos (hx_neg j)).symm
  exact ⟨hx_lo, hx_hi, hx_sign⟩

/-- Existence of a nonnegative unit vector maximizing `‖W_{r, B} c‖` on the level-1 block
`B = dyadicBlock 3 1 0` (confirming non-vacuity of `block_optimizer_l1_sum_refuted`). -/
theorem exists_unit_maximizer_dyadicBlock310 (r : Fin 8 → Fin 4) :
    ∃ c : dyadicBlock 3 1 0 → ℝ,
      (∀ j, 0 ≤ c j) ∧
      ‖WithLp.toLp 2 c‖ = 1 ∧
      ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r).submatrix id
          (fun j : dyadicBlock 3 1 0 ↦ j.1) *ᵥ c)‖ =
        ‖(dyadicTruncatedWH 3 r).submatrix id (fun j : dyadicBlock 3 1 0 ↦ j.1)‖ := by
  let B := dyadicBlock 3 1 0
  let W_B := (dyadicTruncatedWH 3 r).submatrix id (fun j : B ↦ j.1)
  let T : EuclideanSpace ℝ B →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
    ((WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin W_B).comp
        (WithLp.linearEquiv 2 ℝ (B → ℝ)).toLinearMap)).toContinuousLinearMap
  have hT_apply : ∀ u : EuclideanSpace ℝ B, T u = WithLp.toLp 2 (W_B *ᵥ u.ofLp) := fun _ ↦ rfl
  have hT_norm : ‖T‖ = ‖W_B‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W_B) fun u ↦ ?_
      rw [hT_apply]; exact W_B.l2_opNorm_mulVec u
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ ?_
      change ‖T u‖ ≤ ‖T‖ * ‖u‖; exact T.le_opNorm u
  have hB0 : (0 : Fin 8) ∈ B := by rw [mem_dyadicBlock_iff]; decide
  have : Nonempty B := ⟨⟨0, hB0⟩⟩
  obtain ⟨u₀, hu₀S, hu₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ B) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀S
  have hmax_eq : ‖T u₀‖ = ‖W_B‖ := by
    rw [← hT_norm]
    refine le_antisymm ((T.le_opNorm u₀).trans (by rw [hu₀_norm, mul_one])) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ B) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T u₀‖ := hu₀_max hmem
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_le_iff₀ hx_pos, mul_comm] at hle; exact hle
  let c : B → ℝ := fun j ↦ |u₀.ofLp j|
  have hc_norm : ‖WithLp.toLp 2 c‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    have h1 := (sq_eq_sq₀ (norm_nonneg u₀) zero_le_one).mpr hu₀_norm
    rw [EuclideanSpace.norm_sq_eq] at h1
    rw [EuclideanSpace.norm_sq_eq]
    simpa [c, Real.norm_eq_abs, sq_abs] using h1
  have hG_nn : ∀ j k : B, 0 ≤ (W_Bᵀ * W_B) j k := fun j k ↦ by
    have h : (W_Bᵀ * W_B) j k = ((dyadicTruncatedWH 3 r)ᵀ * dyadicTruncatedWH 3 r) j.1 k.1 := by
      simp [W_B, Matrix.mul_apply]
    rw [h, gram_dyadicTruncatedWH_apply]; split_ifs <;> positivity
  have hle_c : ‖T u₀‖ ≤ ‖WithLp.toLp 2 (W_B *ᵥ c)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hT_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq_form : ∀ v : B → ℝ,
        ∑ i : Fin (2 ^ 3), ((W_B *ᵥ v) i) ^ 2 = ∑ j : B, ∑ k : B, v j * (W_Bᵀ * W_B) j k * v k := by
      intro v
      simp only [Matrix.mulVec, dotProduct, sq]
      calc ∑ i : Fin (2 ^ 3), (∑ j : B, W_B i j * v j) * (∑ k : B, W_B i k * v k)
          = ∑ i : Fin (2 ^ 3), ∑ j : B, ∑ k : B, v j * (W_Bᵀ j i * W_B i k) * v k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              rw [Matrix.transpose_apply]; ring
        _ = ∑ j : B, ∑ k : B, v j * (W_Bᵀ * W_B) j k * v k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hsq_form u₀.ofLp, hsq_form c]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have habs : u₀.ofLp j * u₀.ofLp k ≤ |u₀.ofLp j| * |u₀.ofLp k| := by
      calc u₀.ofLp j * u₀.ofLp k ≤ |u₀.ofLp j * u₀.ofLp k| := le_abs_self _
        _ = |u₀.ofLp j| * |u₀.ofLp k| := abs_mul _ _
    nlinarith [hG_nn j k]
  refine ⟨c, fun j ↦ abs_nonneg _, hc_norm, le_antisymm ?_ (hmax_eq ▸ hle_c)⟩
  calc ‖WithLp.toLp 2 (W_B *ᵥ c)‖
      ≤ ‖W_B‖ * ‖WithLp.toLp 2 c‖ := W_B.l2_opNorm_mulVec (WithLp.toLp 2 c)
    _ = ‖W_B‖ := by rw [hc_norm, mul_one]

private theorem subB_maximizer_to_blockMat3 {r : Fin 8 → Fin 4}
    {c : dyadicBlock 3 1 0 → ℝ} (hc_norm : ‖WithLp.toLp 2 c‖ = 1)
    (hc_max : ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r).submatrix id
      (fun j : dyadicBlock 3 1 0 ↦ j.1) *ᵥ c)‖ =
        ‖(dyadicTruncatedWH 3 r).submatrix id (fun j : dyadicBlock 3 1 0 ↦ j.1)‖) :
    let p : Fin 4 → Fin 4 := fun j ↦ r ⟨j.val, by omega⟩
    let x : Fin 4 → ℝ :=
      fun j ↦ c ⟨⟨j.val, by omega⟩, by rw [mem_dyadicBlock_iff, Fin.val_zero]; norm_num⟩
    (∑ i : Fin 4, x i ^ 2 = 1) ∧
    (∀ y : Fin 4 → ℝ, ∑ i : Fin 4, y i ^ 2 = 1 →
      ‖WithLp.toLp 2 (blockMat3 p *ᵥ y)‖ ≤ ‖WithLp.toLp 2 (blockMat3 p *ᵥ x)‖) := by
  intro p x
  let B := dyadicBlock 3 1 0
  let W_B := (dyadicTruncatedWH 3 r).submatrix id (fun j : B ↦ j.1)
  let e : Fin 4 ≃ B :=
    { toFun := fun j ↦
        ⟨⟨j.val, by omega⟩, by rw [mem_dyadicBlock_iff, Fin.val_zero]; norm_num⟩
      invFun := fun j ↦ ⟨j.1.val, by
        have hj := j.2; rw [mem_dyadicBlock_iff] at hj
        change j.1.val / 2 ^ 2 = 0 at hj; omega⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  have hx_eq : x = fun j ↦ c (e j) := rfl
  have hmul_eq : ∀ v : Fin 4 → ℝ,
      blockMat3 p *ᵥ v = W_B *ᵥ (fun j : B ↦ v (e.symm j)) := fun v ↦ by
    ext n
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp e (fun j : B ↦ W_B n j * v (e.symm j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [blockMat3, W_B, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
      dyadicTruncatedWH_three_apply, dtwhInt3, blockExtend3, e, Equiv.symm_apply_apply]
    fin_cases j <;> simp [p]
  have hx_norm : ∑ i : Fin 4, x i ^ 2 = 1 := by
    have h1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr hc_norm
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [← Equiv.sum_comp e (fun j : B ↦ c j ^ 2)] at h1
    simpa [x, e] using h1
  refine ⟨hx_norm, fun y hy_norm ↦ ?_⟩
  let yB : B → ℝ := fun j ↦ y (e.symm j)
  have hyB_norm : ‖WithLp.toLp 2 yB‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, yB]
    rw [← Equiv.sum_comp e (fun j : B ↦ y (e.symm j) ^ 2)]
    simpa [e] using hy_norm
  have hcx : blockMat3 p *ᵥ x = W_B *ᵥ c := by
    have heq : (fun j : B ↦ x (e.symm j)) = c := funext fun j ↦ by simp [hx_eq]
    rw [hmul_eq x, heq]
  rw [hmul_eq y, hcx, hc_max]
  calc ‖WithLp.toLp 2 (W_B *ᵥ yB)‖
      ≤ ‖W_B‖ * ‖WithLp.toLp 2 yB‖ := W_B.l2_opNorm_mulVec (WithLp.toLp 2 yB)
    _ = ‖W_B‖ := by rw [hyB_norm, mul_one]

/-- Faithful Case-2 disproof of the block-optimizer `ℓ¹`-sum claim in the proof of Proposition 7
(`\label{prop:strong_dyad}`, `jdl_gabardo_plain.tex` lines 415–417): on
`B = dyadicBlock 3 1 0 = {0,1,2,3}` at `N = 3, L = 1`, for every unit maximizer `c` of
`‖W_{r, B} c‖` (which exist by `exists_unit_maximizer_dyadicBlock310`) and `c'` of `‖W_{r', B} c'‖`:
1. On `r₀ = ![0, 3, 0, 3, 1, 1, 2, 3]`, both sums over columns strictly above the node (`1 < r j`)
   and at/above the node (`1 ≤ r j`) are strictly larger for `r₀` (`≈ 1.3535`) than for every
   single-branch modification `r'` preserving `r₀ < 1` (`≤ 1.2554`), and strictly above the node
   (`1 < r j`) `r₀` also beats every complete single-branch replacement (`≤ 1.2554`).
2. On `r₁ = ![3, 1, 3, 1, 1, 1, 2, 3]` (all 4 columns at or above level `1`), the total `ℓ¹` and
   signed sums on `B` (`≈ 1.9465`) strictly exceed every complete single-branch replacement
   (`≈ 1.8594`). -/
theorem block_optimizer_l1_sum_refuted :
    let r₀ : Fin 8 → Fin 4 := ![0, 3, 0, 3, 1, 1, 2, 3]
    let r₁ : Fin 8 → Fin 4 := ![3, 1, 3, 1, 1, 1, 2, 3]
    let B := dyadicBlock 3 1 0
    (∀ (c : B → ℝ), ‖WithLp.toLp 2 c‖ = 1 →
      ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r₀).submatrix id (fun j : B ↦ j.1) *ᵥ c)‖ =
        ‖(dyadicTruncatedWH 3 r₀).submatrix id (fun j : B ↦ j.1)‖ →
      ∀ (r' : Fin 8 → Fin 4) (c' : B → ℝ),
        (∀ j ∈ B, (r₀ j).val < 1 → r' j = r₀ j) →
        (∀ j ∈ B, 1 ≤ (r₀ j).val → 1 ≤ (r' j).val) →
        (∀ L', 1 ≤ L' → ¬ HasNodeAtLevelOn 3 r' B L') →
        ‖WithLp.toLp 2 c'‖ = 1 →
        ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1) *ᵥ c')‖ =
          ‖(dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1)‖ →
        (|∑ j : B with 1 < (r' j.1).val, c' j| <
            |∑ j : B with 1 < (r₀ j.1).val, c j|) ∧
        (∑ j : B with 1 < (r' j.1).val, |c' j| <
            ∑ j : B with 1 < (r₀ j.1).val, |c j|) ∧
        (|∑ j : B with 1 ≤ (r' j.1).val, c' j| <
            |∑ j : B with 1 ≤ (r₀ j.1).val, c j|) ∧
        (∑ j : B with 1 ≤ (r' j.1).val, |c' j| <
            ∑ j : B with 1 ≤ (r₀ j.1).val, |c j|)) ∧
    (∀ (c : B → ℝ), ‖WithLp.toLp 2 c‖ = 1 →
      ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r₀).submatrix id (fun j : B ↦ j.1) *ᵥ c)‖ =
        ‖(dyadicTruncatedWH 3 r₀).submatrix id (fun j : B ↦ j.1)‖ →
      ∀ (r' : Fin 8 → Fin 4) (c' : B → ℝ),
        IsCompleteBranch 3 r' B →
        ‖WithLp.toLp 2 c'‖ = 1 →
        ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1) *ᵥ c')‖ =
          ‖(dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1)‖ →
        (|∑ j : B with 1 < (r' j.1).val, c' j| <
            |∑ j : B with 1 < (r₀ j.1).val, c j|) ∧
        (∑ j : B with 1 < (r' j.1).val, |c' j| <
            ∑ j : B with 1 < (r₀ j.1).val, |c j|)) ∧
    (∀ (c : B → ℝ), ‖WithLp.toLp 2 c‖ = 1 →
      ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r₁).submatrix id (fun j : B ↦ j.1) *ᵥ c)‖ =
        ‖(dyadicTruncatedWH 3 r₁).submatrix id (fun j : B ↦ j.1)‖ →
      ∀ (r' : Fin 8 → Fin 4) (c' : B → ℝ),
        IsCompleteBranch 3 r' B →
        ‖WithLp.toLp 2 c'‖ = 1 →
        ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1) *ᵥ c')‖ =
          ‖(dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1)‖ →
        (|∑ j : B, c' j| < |∑ j : B, c j|) ∧
        (∑ j : B, |c' j| < ∑ j : B, |c j|)) := by
  intro r₀ r₁ B
  let e : Fin 4 ≃ B :=
    { toFun := fun j ↦
        ⟨⟨j.val, by omega⟩, by rw [mem_dyadicBlock_iff, Fin.val_zero]; norm_num⟩
      invFun := fun j ↦ ⟨j.1.val, by
        have hj := j.2; rw [mem_dyadicBlock_iff] at hj
        change j.1.val / 2 ^ 2 = 0 at hj; omega⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  have sum_B_filter : ∀ (f : B → ℝ) (P : B → Prop) [DecidablePred P] (S : Finset (Fin 4)),
      (∀ j : Fin 4, P (e j) ↔ j ∈ S) →
      (∑ j : B with P j, f j) = ∑ j ∈ S, f (e j) := by
    intro f P _ S hiff
    rw [Finset.sum_filter, ← Equiv.sum_comp e (fun j : B ↦ if P j then f j else 0)]
    simp_rw [hiff, ← Finset.sum_filter]
    congr 1; ext j; simp
  have hr₀_lower : ∀ (c : B → ℝ), ‖WithLp.toLp 2 c‖ = 1 →
      ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r₀).submatrix id (fun j : B ↦ j.1) *ᵥ c)‖ =
        ‖(dyadicTruncatedWH 3 r₀).submatrix id (fun j : B ↦ j.1)‖ →
      (134 : ℝ) / 100 ≤ ∑ j : B with 1 < (r₀ j.1).val, |c j| ∧
      |∑ j : B with 1 < (r₀ j.1).val, c j| = ∑ j : B with 1 < (r₀ j.1).val, |c j| ∧
      (134 : ℝ) / 100 ≤ ∑ j : B with 1 ≤ (r₀ j.1).val, |c j| ∧
      |∑ j : B with 1 ≤ (r₀ j.1).val, c j| = ∑ j : B with 1 ≤ (r₀ j.1).val, |c j| := by
    intro c hc_norm hc_max
    obtain ⟨hx_norm, hx_max⟩ := subB_maximizer_to_blockMat3 hc_norm hc_max
    have hbd := block_sum_bounds_of_cert (fun j : Fin 4 ↦ r₀ ⟨j.val, by omega⟩) {1, 3}
      ![123, 406, 123, 406] 8605 8121 12 1353 1354 5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by decide) hx_norm hx_max
    have hgt : ∑ j : B with 1 < (r₀ j.1).val, |c j| = ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        |c (e j)| := sum_B_filter _ _ {1, 3} fun j ↦ by fin_cases j <;> decide
    have hgt_s : ∑ j : B with 1 < (r₀ j.1).val, c j = ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        c (e j) := sum_B_filter _ _ {1, 3} fun j ↦ by fin_cases j <;> decide
    have hge : ∑ j : B with 1 ≤ (r₀ j.1).val, |c j| = ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        |c (e j)| := sum_B_filter _ _ {1, 3} fun j ↦ by fin_cases j <;> decide
    have hge_s : ∑ j : B with 1 ≤ (r₀ j.1).val, c j = ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        c (e j) := sum_B_filter _ _ {1, 3} fun j ↦ by fin_cases j <;> decide
    rw [hgt, hgt_s, hge, hge_s]
    have hlo : (134 : ℝ) / 100 ≤ ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c (e j)| := by
      calc (134 : ℝ) / 100 ≤ (1 - ((5 : ℝ) / 1000) ^ 2) * ((1353 : ℝ) / 1000) -
            2 * ((5 : ℝ) / 1000) := by norm_num
        _ ≤ ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c (e j)| := hbd.1
    exact ⟨hlo, hbd.2.2, hlo, hbd.2.2⟩
  have hsingle_upper : ∀ (r' : Fin 8 → Fin 4) (c' : B → ℝ),
      (∀ j ∈ B, (r₀ j).val < 1 → r' j = r₀ j) →
      (∀ j ∈ B, 1 ≤ (r₀ j).val → 1 ≤ (r' j).val) →
      (∀ L', 1 ≤ L' → ¬ HasNodeAtLevelOn 3 r' B L') →
      ‖WithLp.toLp 2 c'‖ = 1 →
      ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1) *ᵥ c')‖ =
        ‖(dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1)‖ →
      (∑ j : B with 1 < (r' j.1).val, |c' j| < (134 : ℝ) / 100) ∧
      (|∑ j : B with 1 < (r' j.1).val, c' j| < (134 : ℝ) / 100) ∧
      (∑ j : B with 1 ≤ (r' j.1).val, |c' j| < (134 : ℝ) / 100) ∧
      (|∑ j : B with 1 ≤ (r' j.1).val, c' j| < (134 : ℝ) / 100) := by
    intro r' c' hlt1 hge1 hno hc'_norm hc'_max
    obtain ⟨hx_norm, hx_max⟩ := subB_maximizer_to_blockMat3 hc'_norm hc'_max
    let p : Fin 4 → Fin 4 := fun j ↦ r' ⟨j.val, by omega⟩
    have hp0 : p 0 = 0 := hlt1 0 (by rw [mem_dyadicBlock_iff]; decide) (by decide)
    have hp2 : p 2 = 0 := hlt1 2 (by rw [mem_dyadicBlock_iff]; decide) (by decide)
    have hp1 : 1 ≤ (p 1).val := hge1 1 (by rw [mem_dyadicBlock_iff]; decide) (by decide)
    have hp3 : 1 ≤ (p 3).val := hge1 3 (by rw [mem_dyadicBlock_iff]; decide) (by decide)
    have hn1 : hasNodeB3 p 1 = false := by
      by_contra h1; rw [Bool.not_eq_false] at h1
      exact hno 1 le_rfl (hasNodeB3_level1_sound (fun _ ↦ rfl) h1)
    have hge_eq : ∑ j : B with 1 ≤ (r' j.1).val, |c' j| =
        ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c' (e j)| :=
      sum_B_filter _ _ {1, 3} fun j ↦ by
        fin_cases j
        · simp [e]; simpa [p] using hp0
        · simpa [e, p] using hp1
        · simp [e]; simpa [p] using hp2
        · simpa [e, p] using hp3
    have hgt_le_ge : ∑ j : B with 1 < (r' j.1).val, |c' j| ≤
        ∑ j : B with 1 ≤ (r' j.1).val, |c' j| := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_le_sum fun j _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (Nat.le_of_lt h1))
        · exact abs_nonneg _
        · exact le_rfl
    have habs_gt_le : |∑ j : B with 1 < (r' j.1).val, c' j| ≤
        ∑ j : B with 1 < (r' j.1).val, |c' j| := Finset.abs_sum_le_sum_abs _ _
    have habs_ge_le : |∑ j : B with 1 ≤ (r' j.1).val, c' j| ≤
        ∑ j : B with 1 ≤ (r' j.1).val, |c' j| := Finset.abs_sum_le_sum_abs _ _
    have hcases : p = ![0, 1, 0, 1] ∨ p = ![0, 1, 0, 2] ∨ p = ![0, 2, 0, 1] ∨
        p = ![0, 1, 0, 3] ∨ p = ![0, 3, 0, 1] := by
      have hp_cases : ∀ q0 q1 q2 q3 : Fin 4, q0 = 0 → q2 = 0 → 1 ≤ q1.val → 1 ≤ q3.val →
          hasNodeB3 ![q0, q1, q2, q3] 1 = false →
          ![q0, q1, q2, q3] = ![0, 1, 0, 1] ∨ ![q0, q1, q2, q3] = ![0, 1, 0, 2] ∨
          ![q0, q1, q2, q3] = ![0, 2, 0, 1] ∨ ![q0, q1, q2, q3] = ![0, 1, 0, 3] ∨
          ![q0, q1, q2, q3] = ![0, 3, 0, 1] := by decide
      have hp_vec : p = ![p 0, p 1, p 2, p 3] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hp_vec]
      exact hp_cases (p 0) (p 1) (p 2) (p 3) hp0 hp2 hp1 hp3 (by simpa [← hp_vec] using hn1)
    have hsum_ge_lt : ∑ j : B with 1 ≤ (r' j.1).val, |c' j| < (134 : ℝ) / 100 := by
      rw [hge_eq]
      rcases hcases with hp | hp | hp | hp | hp
      · have hbd := block_sum_bounds_of_cert p {1, 3} ![45, 72, 45, 72]
          5235 765 225 1199 1200 11
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by decide) (by rw [hp]; decide) hx_norm hx_max
        calc ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c' (e j)|
            ≤ (1200 : ℝ) / 1000 + 2 * ((11 : ℝ) / 1000) := hbd.2.1
          _ < 134 / 100 := by norm_num
      · have hbd := block_sum_bounds_of_cert p {1, 3} ![36, 61, 36, 90]
          6156 1450 207 1257 1258 9
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by decide) (by rw [hp]; decide) hx_norm hx_max
        calc ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c' (e j)|
            ≤ (1258 : ℝ) / 1000 + 2 * ((9 : ℝ) / 1000) := hbd.2.1
          _ < 134 / 100 := by norm_num
      · have hbd := block_sum_bounds_of_cert p {1, 3} ![36, 90, 36, 61]
          6156 1450 207 1257 1258 9
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by decide) (by rw [hp]; decide) hx_norm hx_max
        calc ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c' (e j)|
            ≤ (1258 : ℝ) / 1000 + 2 * ((9 : ℝ) / 1000) := hbd.2.1
          _ < 134 / 100 := by norm_num
      · have hbd := block_sum_bounds_of_cert p {1, 3} ![21, 37, 21, 110]
          9053 2456 158 1227 1228 5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by decide) (by rw [hp]; decide) hx_norm hx_max
        calc ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c' (e j)|
            ≤ (1228 : ℝ) / 1000 + 2 * ((5 : ℝ) / 1000) := hbd.2.1
          _ < 134 / 100 := by norm_num
      · have hbd := block_sum_bounds_of_cert p {1, 3} ![21, 110, 21, 37]
          9053 2456 158 1227 1228 5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by decide) (by rw [hp]; decide) hx_norm hx_max
        calc ∑ j ∈ ({1, 3} : Finset (Fin 4)), |c' (e j)|
            ≤ (1228 : ℝ) / 1000 + 2 * ((5 : ℝ) / 1000) := hbd.2.1
          _ < 134 / 100 := by norm_num
    exact ⟨hgt_le_ge.trans_lt hsum_ge_lt, habs_gt_le.trans_lt (hgt_le_ge.trans_lt hsum_ge_lt),
      hsum_ge_lt, habs_ge_le.trans_lt hsum_ge_lt⟩
  have hcomplete_bounds : ∀ (r' : Fin 8 → Fin 4) (c' : B → ℝ),
      IsCompleteBranch 3 r' B →
      ‖WithLp.toLp 2 c'‖ = 1 →
      ‖WithLp.toLp 2 ((dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1) *ᵥ c')‖ =
        ‖(dyadicTruncatedWH 3 r').submatrix id (fun j : B ↦ j.1)‖ →
      (∑ j : B with 1 < (r' j.1).val, |c' j| < (134 : ℝ) / 100) ∧
      (|∑ j : B with 1 < (r' j.1).val, c' j| < (134 : ℝ) / 100) ∧
      (∑ j : B, |c' j| < (190 : ℝ) / 100) ∧
      (|∑ j : B, c' j| < (190 : ℝ) / 100) := by
    intro r' c' hcomp hc'_norm hc'_max
    obtain ⟨hx_norm, hx_max⟩ := subB_maximizer_to_blockMat3 hc'_norm hc'_max
    let p : Fin 4 → Fin 4 := fun j ↦ r' ⟨j.val, by omega⟩
    have hc := isCompleteB3_complete_list (p 0) (p 1) (p 2) (p 3)
      (by simpa [show ![p 0, p 1, p 2, p 3] = p from
        funext fun i ↦ by fin_cases i <;> rfl] using isCompleteB3_of_isCompleteBranch hcomp)
    have hp_vec : p = ![p 0, p 1, p 2, p 3] := funext fun i ↦ by fin_cases i <;> rfl
    have hsum_all_eq : ∑ j : B, |c' j| = ∑ j ∈ (Finset.univ : Finset (Fin 4)), |c' (e j)| :=
      (Equiv.sum_comp e (fun j : B ↦ |c' j|)).symm
    have habs_all_le : |∑ j : B, c' j| ≤ ∑ j : B, |c' j| := Finset.abs_sum_le_sum_abs _ _
    have habs_gt_le : |∑ j : B with 1 < (r' j.1).val, c' j| ≤
        ∑ j : B with 1 < (r' j.1).val, |c' j| := Finset.abs_sum_le_sum_abs _ _
    have hcomp_case : ∀ (q : Fin 4 → Fin 4) (S : Finset (Fin 4)) (u₀ : Fin 4 → ℤ),
        p = q → (∀ j : Fin 4, 1 < (r' (e j).1).val ↔ j ∈ S) →
        (∀ i : Fin 4, 0 < u₀ i) →
        (let D := ∑ i : Fin 4, u₀ i ^ 2
         let Au₀ : Fin 4 → ℤ := fun i ↦ ∑ j : Fin 4, blockGramInt3 q i j * u₀ j
         let numR := ∑ i : Fin 4, u₀ i * Au₀ i
         let res2 := ∑ i : Fin 4, (D * Au₀ i - numR * u₀ i) ^ 2
         let N2 := ∑ i : Fin 4, ∑ j : Fin 4,
           (D ^ 2 * blockGramInt3 q i j - numR * u₀ i * u₀ j) ^ 2
         12312 * D ≤ 1000 * numR ∧
         10000 ^ 2 * res2 ≤ 413 ^ 2 * D ^ 3 ∧
         1000 ^ 2 * N2 ≤ 2899 ^ 2 * D ^ 4 ∧
         1257 ^ 2 * D ≤ 1000 ^ 2 * (∑ j ∈ S, u₀ j) ^ 2 ∧
         1000 ^ 2 * (∑ j ∈ S, u₀ j) ^ 2 ≤ 1258 ^ 2 * D ∧
         1857 ^ 2 * D ≤ 1000 ^ 2 * (∑ j ∈ Finset.univ, u₀ j) ^ 2 ∧
         1000 ^ 2 * (∑ j ∈ Finset.univ, u₀ j) ^ 2 ≤ 1858 ^ 2 * D ∧
         ∀ j : Fin 4, 9 ^ 2 * 1000000 * D < (1000000 - 9 ^ 2) ^ 2 * u₀ j ^ 2) →
        ∑ j : B with 1 < (r' j.1).val, |c' j| < (134 : ℝ) / 100 ∧
          ∑ j : B, |c' j| < (190 : ℝ) / 100 := by
      intro q S u₀ hp hiff hu₀_pos ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hgt_eq : ∑ j : B with 1 < (r' j.1).val, |c' j| = ∑ j ∈ S, |c' (e j)| :=
        sum_B_filter _ _ S hiff
      have hbdS := block_sum_bounds_of_cert p S u₀ 12312 2899 413 1257 1258 9
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hu₀_pos (by subst hp; exact ⟨h1, h2, h3, h4, h5, h8⟩)
        hx_norm hx_max
      have hbdA := block_sum_bounds_of_cert p Finset.univ u₀ 12312 2899 413 1857 1858 9
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hu₀_pos (by subst hp; exact ⟨h1, h2, h3, h6, h7, h8⟩)
        hx_norm hx_max
      rw [hgt_eq, hsum_all_eq]
      refine ⟨?_, ?_⟩
      · calc ∑ j ∈ S, |c' (e j)| ≤ (1258 : ℝ) / 1000 + 2 * ((9 : ℝ) / 1000) := hbdS.2.1
          _ < 134 / 100 := by norm_num
      · calc ∑ j : Fin 4, |c' (e j)| ≤ (1858 : ℝ) / 1000 + 2 * ((9 : ℝ) / 1000) := hbdA.2.1
          _ < 190 / 100 := by norm_num
    have hgt_and_all : ∑ j : B with 1 < (r' j.1).val, |c' j| < (134 : ℝ) / 100 ∧
        ∑ j : B, |c' j| < (190 : ℝ) / 100 := by
      rw [hp_vec] at hc
      rcases hc with h | h | h | h
      · have hp := hp_vec.trans h
        exact hcomp_case ![3, 2, 1, 1] {0, 1} ![90, 61, 36, 36] hp
          (fun j ↦ by have hj := congrFun hp j; fin_cases j <;> simp [e, p] at hj ⊢ <;> simp [hj])
          (by decide) (by decide)
      · have hp := hp_vec.trans h
        exact hcomp_case ![2, 3, 1, 1] {0, 1} ![61, 90, 36, 36] hp
          (fun j ↦ by have hj := congrFun hp j; fin_cases j <;> simp [e, p] at hj ⊢ <;> simp [hj])
          (by decide) (by decide)
      · have hp := hp_vec.trans h
        exact hcomp_case ![1, 1, 3, 2] {2, 3} ![36, 36, 90, 61] hp
          (fun j ↦ by have hj := congrFun hp j; fin_cases j <;> simp [e, p] at hj ⊢ <;> simp [hj])
          (by decide) (by decide)
      · have hp := hp_vec.trans h
        exact hcomp_case ![1, 1, 2, 3] {2, 3} ![36, 36, 61, 90] hp
          (fun j ↦ by have hj := congrFun hp j; fin_cases j <;> simp [e, p] at hj ⊢ <;> simp [hj])
          (by decide) (by decide)
    exact ⟨hgt_and_all.1, habs_gt_le.trans_lt hgt_and_all.1, hgt_and_all.2,
      habs_all_le.trans_lt hgt_and_all.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c hc_norm hc_max r' c' hlt1 hge1 hno hc'_norm hc'_max
    obtain ⟨h1, h2, h3, h4⟩ := hr₀_lower c hc_norm hc_max
    obtain ⟨g1, g2, g3, g4⟩ := hsingle_upper r' c' hlt1 hge1 hno hc'_norm hc'_max
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro c hc_norm hc_max r' c' hcomp hc'_norm hc'_max
    obtain ⟨h1, h2, _, _⟩ := hr₀_lower c hc_norm hc_max
    obtain ⟨g1, g2, _, _⟩ := hcomplete_bounds r' c' hcomp hc'_norm hc'_max
    exact ⟨by linarith, by linarith⟩
  · intro c hc_norm hc_max r' c' hcomp hc'_norm hc'_max
    obtain ⟨hx_norm, hx_max⟩ := subB_maximizer_to_blockMat3 hc_norm hc_max
    have hbd := block_sum_bounds_of_cert (fun j : Fin 4 ↦ r₁ ⟨j.val, by omega⟩) Finset.univ
      ![120, 74, 120, 74] 10472 8145 89 1946 1947 8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by decide) hx_norm hx_max
    have hsum_all_eq : ∑ j : B, |c j| = ∑ j ∈ (Finset.univ : Finset (Fin 4)), |c (e j)| :=
      (Equiv.sum_comp e (fun j : B ↦ |c j|)).symm
    have hsum_all_s : ∑ j : B, c j = ∑ j ∈ (Finset.univ : Finset (Fin 4)), c (e j) :=
      (Equiv.sum_comp e c).symm
    obtain ⟨_, _, g3, g4⟩ := hcomplete_bounds r' c' hcomp hc'_norm hc'_max
    have hlo : (190 : ℝ) / 100 ≤ ∑ j ∈ (Finset.univ : Finset (Fin 4)), |c (e j)| := by
      calc (190 : ℝ) / 100 ≤ (1 - ((8 : ℝ) / 1000) ^ 2) * ((1946 : ℝ) / 1000) -
            2 * ((8 : ℝ) / 1000) := by norm_num
        _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 4)), |c (e j)| := hbd.1
    have hsgn : |∑ j : Fin 4, c (e j)| = ∑ j : Fin 4, |c (e j)| := hbd.2.2
    rw [hsum_all_eq, hsum_all_s, hsgn]
    exact ⟨g4.trans_le hlo, g3.trans_le hlo⟩

end Papers.arxiv_2602_17627
