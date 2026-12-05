module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.Model
public import Papers.arxiv_2608_20152.QuasiArc

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Generalized Random Access Problem: Balanced Quasi-Arc Expectations and Asymptotics

Formalizes under standard Lean axioms the closed expected recovery times, worst-case and average
parameters, and large-weight asymptotic limits (`x → ∞`) for balanced quasi-arcs in dimension
three from Section 7 of Gruica, Petrillo, and Zullo,
"The Generalized Random Access Problem for Linear Codes" (`arXiv:2608.20152v1`).

## Main declarations

- **Closed expected recovery times (`|I| ∈ {1, 2, 3}`)**:
  `expectedRecoveryTime_quasiArc_singleton`, `expectedRecoveryTime_quasiArc_pair`,
  `expectedRecoveryTime_quasiArc_univ`, `maxExpectedRecoveryTime_quasiArc_singleton`,
  `avgExpectedRecoveryTime_quasiArc_singleton`, `maxExpectedRecoveryTime_quasiArc_pair`,
  `avgExpectedRecoveryTime_quasiArc_pair`, `maxExpectedRecoveryTime_quasiArc_univ`,
  `avgExpectedRecoveryTime_quasiArc_univ`.
- **Large-weight asymptotic limits (`x → ∞`)**:
  `tendsto_quasiArcExpectedValue_one` (`17 / 6`),
  `tendsto_quasiArcExpectedValue_two` (`3`),
  `tendsto_quasiArcExpectedValue_three` (`19 / 6`).

## Source correspondence

- `generalized_random_access.tex`:
  - Section 7:
    - Proposition 7.2 (`\label{prop:quasi-alpha-single}`, `\eqref{eq:quasi-m1}`):
      `expectedRecoveryTime_quasiArc_singleton`, `maxExpectedRecoveryTime_quasiArc_singleton`,
      `avgExpectedRecoveryTime_quasiArc_singleton`.
    - Proposition 7.3 (`\label{prop:quasi-m2}`, `\eqref{eq:quasi-m2}`):
      `expectedRecoveryTime_quasiArc_pair`, `maxExpectedRecoveryTime_quasiArc_pair`,
      `avgExpectedRecoveryTime_quasiArc_pair`.
    - Proposition 7.4 (`\label{prop:quasi-m3}`, `\eqref{eq:quasi-m3}`):
      `expectedRecoveryTime_quasiArc_univ`, `maxExpectedRecoveryTime_quasiArc_univ`,
      `avgExpectedRecoveryTime_quasiArc_univ`.
    - Corollary 7.5:
      `tendsto_quasiArcExpectedValue_one`, `tendsto_quasiArcExpectedValue_two`,
      `tendsto_quasiArcExpectedValue_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20152

open Finset Function Filter
open scoped Topology

section QuasiArcExpectationProofs

private lemma sum_Ico_choose_div_choose_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ s ∈ Finset.Ico 1 n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic n : ℝ) - 1 := by
  have hterm : ∀ s ∈ Finset.range n,
      (n.choose s : ℝ) / ((n - 1).choose s : ℝ) = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
    intro s hs
    have hs_lt : s < n := Finset.mem_range.mp hs
    have hid := Nat.choose_mul_succ_eq (n - 1) s
    rw [show n - 1 + 1 = n from by omega] at hid
    have hidR : ((n - 1).choose s : ℝ) * (n : ℝ) = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
      exact_mod_cast hid
    have hc1 : ((n - 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2 : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_div_iff hc1 hc2, ← hidR, mul_comm]
  have hrange : ∑ s ∈ Finset.range n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic n : ℝ) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect]
    have href : ∑ s ∈ Finset.range n, (n : ℝ) / ((n - (n - 1 - s) : ℕ) : ℝ) =
        (n : ℝ) * ∑ s ∈ Finset.range n, ((s + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < n := Finset.mem_range.mp hs
      rw [show n - (n - 1 - s) = s + 1 from by omega, div_eq_mul_inv]
    rw [href]
    congr 1
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  have hico0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hico0, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.choose_zero_right,
    Nat.cast_one, div_one] at hrange
  linarith

private lemma choose_two_cast (a : ℕ) :
    (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

private lemma choose_div_choose_eq_prod {a b s : ℕ} (hsa : s ≤ a) (hab : a ≤ b) :
    (a.choose s : ℝ) / (b.choose s : ℝ) =
      ∏ j ∈ Finset.range s, ((a - j : ℕ) : ℝ) / ((b - j : ℕ) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hca := Nat.choose_succ_right_eq a s
    have hcb := Nat.choose_succ_right_eq b s
    have hcaR : (a.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
        (a.choose s : ℝ) * ((a - s : ℕ) : ℝ) := by exact_mod_cast hca
    have hcbR : (b.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
        (b.choose s : ℝ) * ((b - s : ℕ) : ℝ) := by exact_mod_cast hcb
    have hb1 : (b.choose (s + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hb0 : (b.choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hs1 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
    have hbs : ((b - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    calc
      (a.choose (s + 1) : ℝ) * (b.choose s : ℝ) * ((b - s : ℕ) : ℝ)
        = (a.choose (s + 1) : ℝ) * ((b.choose s : ℝ) * ((b - s : ℕ) : ℝ)) := by ring
      _ = (a.choose (s + 1) : ℝ) * ((b.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) := by rw [hcbR]
      _ = ((a.choose (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) * (b.choose (s + 1) : ℝ) := by ring
      _ = ((a.choose s : ℝ) * ((a - s : ℕ) : ℝ)) * (b.choose (s + 1) : ℝ) := by rw [hcaR]
      _ = (b.choose (s + 1) : ℝ) * (a.choose s : ℝ) * ((a - s : ℕ) : ℝ) := by ring

private lemma expectedRecoveryTime_quasiArc_sub_eq
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.Nonempty) :
    expectedRecoveryTime Q.generatorMatrix I =
      1 + (((3 * x + 3).choose 1 - alphaCount Q.generatorMatrix I 1 : ℕ) : ℝ) /
          (((3 * x + 2).choose 1 : ℕ) : ℝ) +
        (((3 * x + 3).choose 2 - alphaCount Q.generatorMatrix I 2 : ℕ) : ℝ) /
          (((3 * x + 2).choose 2 : ℕ) : ℝ) +
        ∑ s ∈ Finset.Ico 3 (3 * x + 3),
          (((3 * x + 3).choose s - alphaCount Q.generatorMatrix I s : ℕ) : ℝ) /
            (((3 * x + 2).choose s : ℕ) : ℝ) := by
  have hG : Q.generatorMatrix.rank = 3 := Q.rank_generatorMatrix
  rw [expectedRecoveryTime_eq Q.generatorMatrix hG I hI]
  have hsub1 : (3 * x + 3) - 1 = 3 * x + 2 := by omega
  rw [hsub1]
  have h1 := sum_Ico_choose_div_choose_pred_eq (n := 3 * x + 3) (by omega)
  rw [hsub1] at h1
  have hdiff : ∑ s ∈ Finset.Ico 1 (3 * x + 3),
      (((3 * x + 3).choose s - alphaCount Q.generatorMatrix I s : ℕ) : ℝ) /
        (((3 * x + 2).choose s : ℕ) : ℝ) =
      ((3 * x + 3 : ℕ) : ℝ) * (harmonic (3 * x + 3) : ℝ) - 1 -
        ∑ s ∈ Finset.Ico 1 (3 * x + 3),
          (alphaCount Q.generatorMatrix I s : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ) := by
    rw [← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hle : alphaCount Q.generatorMatrix I s ≤ (3 * x + 3).choose s := by
      simpa [Q.card_points] using alphaCount_le_choose Q.generatorMatrix I s
    rw [Nat.cast_sub hle, sub_div]
  have hico1 : Finset.Ico 1 (3 * x + 3) =
      insert 1 (insert 2 (Finset.Ico 3 (3 * x + 3))) := by
    ext s
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hsum_ico1 : ∑ s ∈ Finset.Ico 1 (3 * x + 3),
      (alphaCount Q.generatorMatrix I s : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ) =
      (alphaCount Q.generatorMatrix I 1 : ℝ) / (((3 * x + 2).choose 1 : ℕ) : ℝ) +
        ((alphaCount Q.generatorMatrix I 2 : ℝ) / (((3 * x + 2).choose 2 : ℕ) : ℝ) +
          ∑ s ∈ Finset.Ico 3 (3 * x + 3),
            (alphaCount Q.generatorMatrix I s : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ)) := by
    rw [hico1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  rw [hsum_ico1] at hdiff ⊢
  rw [hico1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hdiff
  linarith

private lemma sum_Ico_three_choose_div_eq_tail (c x : ℕ) :
    ∑ s ∈ Finset.Ico 3 (3 * x + 3),
      ((c * (x + 2).choose s : ℕ) : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ) =
      (c : ℝ) * ∑ s ∈ Finset.Ico 3 (x + 3),
        ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) := by
  have hsplit : Finset.Ico 3 (3 * x + 3) =
      Finset.Ico 3 (x + 3) ∪ Finset.Ico (x + 3) (3 * x + 3) := by
    ext s
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 3 (x + 3)) (Finset.Ico (x + 3) (3 * x + 3)) :=
    Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1 h2
      omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ s ∈ Finset.Ico (x + 3) (3 * x + 3),
      ((c * (x + 2).choose s : ℕ) : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_gt : x + 2 < s := by
      rw [Finset.mem_Ico] at hs
      omega
    rw [Nat.choose_eq_zero_of_lt hs_gt, mul_zero, Nat.cast_zero, zero_div]
  rw [hzero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Ico] at hs
  rw [Nat.cast_mul, mul_div_assoc, choose_div_choose_eq_prod (by omega) (by omega)]

private lemma three_mul_choose_le {x s : ℕ} (hs : 3 ≤ s) :
    3 * (x + 2).choose s ≤ (3 * x + 3).choose s := by
  by_cases hsx : s ≤ x + 2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have hdiv := choose_div_choose_eq_prod hsx (by omega : x + 2 ≤ 3 * x + 3)
    rw [Nat.add_comm k 3, Finset.prod_range_add] at hdiv
    have htail : (∏ j ∈ Finset.range k,
        ((x + 2 - (3 + j) : ℕ) : ℝ) / ((3 * x + 3 - (3 + j) : ℕ) : ℝ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
    have hhead : (∏ j ∈ Finset.range 3,
        ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 3 - j : ℕ) : ℝ)) ≤ 1 / 3 := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
      rw [show x + 2 - 1 = x + 1 by omega, show x + 2 - 2 = x by omega,
        show 3 * x + 3 - 1 = 3 * x + 2 by omega, show 3 * x + 3 - 2 = 3 * x + 1 by omega]
      have hd0 : (0 : ℝ) < ((3 * x + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd1 : (0 : ℝ) < ((3 * x + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd2 : (0 : ℝ) < ((3 * x + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_mul_div_comm, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos (mul_pos hd0 hd1) hd2) (by norm_num)]
      have hnat : ((x + 2) * (x + 1) * x) * 3 ≤
          1 * ((3 * x + 3) * (3 * x + 2) * (3 * x + 1)) := by
        rw [one_mul, Nat.mul_assoc ((x + 2) * (x + 1)) x 3]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      exact_mod_cast hnat
    have hprod : ((x + 2).choose (k + 3) : ℝ) / ((3 * x + 3).choose (k + 3) : ℝ) ≤ 1 / 3 := by
      rw [Nat.add_comm k 3, hdiv]
      calc (∏ j ∈ Finset.range 3, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 3 - j : ℕ) : ℝ)) *
            (∏ j ∈ Finset.range k,
              ((x + 2 - (3 + j) : ℕ) : ℝ) / ((3 * x + 3 - (3 + j) : ℕ) : ℝ))
          ≤ (1 / 3 : ℝ) * 1 :=
            mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 1 / 3 := mul_one _
    have hden_pos : (0 : ℝ) < ((3 * x + 3).choose (k + 3) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [div_le_div_iff₀ hden_pos (by norm_num), one_mul] at hprod
    have hR : 3 * ((x + 2).choose (k + 3) : ℝ) ≤ ((3 * x + 3).choose (k + 3) : ℝ) := by linarith
    exact_mod_cast hR
  · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    exact Nat.zero_le _

/-- Expected recovery time `𝔼[τ_I(G)]` for a balanced quasi-arc of weight `x` when `|I| = 1`. -/
theorem expectedRecoveryTime_quasiArc_singleton
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) (i : Fin 3) :
    expectedRecoveryTime Q.generatorMatrix {i} = quasiArcExpectedValue 1 x := by
  rw [expectedRecoveryTime_quasiArc_sub_eq Q (Finset.singleton_nonempty i)]
  rw [alphaCount_quasiArc_singleton Q i (by decide), ite_eq_left rfl]
  rw [alphaCount_quasiArc_singleton Q i (by decide),
    ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl]
  have hsum3 : ∑ s ∈ Finset.Ico 3 (3 * x + 3),
      (((3 * x + 3).choose s - alphaCount Q.generatorMatrix {i} s : ℕ) : ℝ) /
        (((3 * x + 2).choose s : ℕ) : ℝ) =
      ∑ s ∈ Finset.Ico 3 (3 * x + 3),
        ((1 * (x + 2).choose s : ℕ) : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [alphaCount_quasiArc_singleton Q i (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    have hle : (x + 2).choose s ≤ (3 * x + 3).choose s := by
      have h3 := three_mul_choose_le (x := x) hs.1
      omega
    rw [one_mul, Nat.sub_sub_self hle]
  rw [hsum3, sum_Ico_three_choose_div_eq_tail 1 x, Nat.cast_one, one_mul]
  rw [quasiArcExpectedValue_def]
  dsimp only []
  rw [ite_eq_left rfl]
  have hsub1 : (3 * x + 3).choose 1 - 1 = 3 * x + 2 := by
    rw [Nat.choose_one_right]
    omega
  have hc1 : (((3 * x + 2).choose 1 : ℕ) : ℝ) = ((3 * x + 2 : ℕ) : ℝ) := by
    rw [Nat.choose_one_right]
  have hle2 : 2 * (x + 2).choose 2 + x ≤ (3 * x + 3).choose 2 := by
    have h := alphaCount_le_choose Q.generatorMatrix {i} 2
    rw [alphaCount_quasiArc_singleton Q i (by decide),
      ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl] at h
    exact h
  have hsub2 : (((3 * x + 3).choose 2 - (2 * (x + 2).choose 2 + x) : ℕ) : ℝ) =
      ((3 * x + 3).choose 2 : ℝ) - (2 * ((x + 2).choose 2 : ℝ) + (x : ℝ)) := by
    rw [Nat.cast_sub hle2]
    push_cast
    ring
  rw [hsub1, hc1, hsub2, choose_two_cast (3 * x + 3), choose_two_cast (3 * x + 2),
    choose_two_cast (x + 2)]
  set T : ℝ := ∑ s ∈ Finset.Ico 3 (x + 3),
    ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
  push_cast
  rw [show (3 : ℝ) * (x : ℝ) + 2 - 1 = 3 * (x : ℝ) + 1 by ring,
    show (3 : ℝ) * (x : ℝ) + 3 - 1 = 3 * (x : ℝ) + 2 by ring,
    show (x : ℝ) + 2 - 1 = (x : ℝ) + 1 by ring]
  field_simp
  ring

/-- Expected recovery time `𝔼[τ_I(G)]` for a balanced quasi-arc of weight `x` when `|I| = 2`. -/
theorem expectedRecoveryTime_quasiArc_pair
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 2) :
    expectedRecoveryTime Q.generatorMatrix I = quasiArcExpectedValue 2 x := by
  rw [expectedRecoveryTime_quasiArc_sub_eq Q (Finset.card_pos.mp (by omega))]
  rw [alphaCount_quasiArc_pair Q hI (by decide), ite_eq_left rfl]
  rw [alphaCount_quasiArc_pair Q hI (by decide),
    ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl]
  have hsum3 : ∑ s ∈ Finset.Ico 3 (3 * x + 3),
      (((3 * x + 3).choose s - alphaCount Q.generatorMatrix I s : ℕ) : ℝ) /
        (((3 * x + 2).choose s : ℕ) : ℝ) =
      ∑ s ∈ Finset.Ico 3 (3 * x + 3),
        ((2 * (x + 2).choose s : ℕ) : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [alphaCount_quasiArc_pair Q hI (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    have hle : 2 * (x + 2).choose s ≤ (3 * x + 3).choose s := by
      have h3 := three_mul_choose_le (x := x) hs.1
      omega
    rw [Nat.sub_sub_self hle]
  rw [hsum3, sum_Ico_three_choose_div_eq_tail 2 x, Nat.cast_two]
  rw [quasiArcExpectedValue_def]
  dsimp only []
  rw [ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl]
  have hsub1 : (3 * x + 3).choose 1 - 0 = 3 * x + 3 := by simp
  have hc1 : (((3 * x + 2).choose 1 : ℕ) : ℝ) = ((3 * x + 2 : ℕ) : ℝ) := by
    rw [Nat.choose_one_right]
  have hle2 : (x + 2).choose 2 ≤ (3 * x + 3).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hsub2 : (((3 * x + 3).choose 2 - (x + 2).choose 2 : ℕ) : ℝ) =
      ((3 * x + 3).choose 2 : ℝ) - ((x + 2).choose 2 : ℝ) := by
    rw [Nat.cast_sub hle2]
  rw [hsub1, hc1, hsub2, choose_two_cast (3 * x + 3), choose_two_cast (3 * x + 2),
    choose_two_cast (x + 2)]
  set T : ℝ := ∑ s ∈ Finset.Ico 3 (x + 3),
    ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
  push_cast
  rw [show (3 : ℝ) * (x : ℝ) + 2 - 1 = 3 * (x : ℝ) + 1 by ring,
    show (3 : ℝ) * (x : ℝ) + 3 - 1 = 3 * (x : ℝ) + 2 by ring,
    show (x : ℝ) + 2 - 1 = (x : ℝ) + 1 by ring]
  field_simp
  ring

/-- Expected recovery time `𝔼[τ_I(G)]` for a balanced quasi-arc of weight `x` when `|I| = 3`. -/
theorem expectedRecoveryTime_quasiArc_univ
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) {I : Finset (Fin 3)} (hI : I.card = 3) :
    expectedRecoveryTime Q.generatorMatrix I = quasiArcExpectedValue 3 x := by
  rw [expectedRecoveryTime_quasiArc_sub_eq Q (Finset.card_pos.mp (by omega))]
  rw [alphaCount_quasiArc_univ Q hI (by decide), ite_eq_left (by decide : (1 : ℕ) ≤ 2)]
  rw [alphaCount_quasiArc_univ Q hI (by decide), ite_eq_left (by decide : (2 : ℕ) ≤ 2)]
  have hsum3 : ∑ s ∈ Finset.Ico 3 (3 * x + 3),
      (((3 * x + 3).choose s - alphaCount Q.generatorMatrix I s : ℕ) : ℝ) /
        (((3 * x + 2).choose s : ℕ) : ℝ) =
      ∑ s ∈ Finset.Ico 3 (3 * x + 3),
        ((3 * (x + 2).choose s : ℕ) : ℝ) / (((3 * x + 2).choose s : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [alphaCount_quasiArc_univ Q hI (by omega), ite_eq_right (by omega)]
    rw [Nat.sub_sub_self (three_mul_choose_le hs.1)]
  rw [hsum3, sum_Ico_three_choose_div_eq_tail 3 x, Nat.cast_ofNat]
  rw [quasiArcExpectedValue_def]
  dsimp only []
  rw [ite_eq_right (by decide : (3 : ℕ) ≠ 1), ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
  have hsub1 : (3 * x + 3).choose 1 - 0 = 3 * x + 3 := by simp
  have hsub2 : (3 * x + 3).choose 2 - 0 = (3 * x + 3).choose 2 := by simp
  have hc1 : (((3 * x + 2).choose 1 : ℕ) : ℝ) = ((3 * x + 2 : ℕ) : ℝ) := by
    rw [Nat.choose_one_right]
  rw [hsub1, hsub2, hc1, choose_two_cast (3 * x + 3), choose_two_cast (3 * x + 2)]
  set T : ℝ := ∑ s ∈ Finset.Ico 3 (x + 3),
    ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
  push_cast
  rw [show (3 : ℝ) * (x : ℝ) + 2 - 1 = 3 * (x : ℝ) + 1 by ring,
    show (3 : ℝ) * (x : ℝ) + 3 - 1 = 3 * (x : ℝ) + 2 by ring]
  field_simp
  ring

private lemma maxExpectedRecoveryTime_eq_of_const_val {F : Type*} [Field F] {k n m : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hm : m ≤ k) (c : ℝ)
    (hc : ∀ I : Finset (Fin k), I.card = m → expectedRecoveryTime G I = c) :
    maxExpectedRecoveryTime G m = c := by
  refine le_antisymm (maxExpectedRecoveryTime_le G hm fun I hI ↦ (hc I hI).le) ?_
  have hpos : 0 < ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hm
  obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp hpos
  exact (hc I₀ (Finset.mem_powersetCard.mp hI₀).2).symm.trans_le
    (expectedRecoveryTime_le_maxExpectedRecoveryTime G (Finset.mem_powersetCard.mp hI₀).2)

private lemma avgExpectedRecoveryTime_eq_of_const_val {F : Type*} [Field F] {k n m : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hm : m ≤ k) (c : ℝ)
    (hc : ∀ I : Finset (Fin k), I.card = m → expectedRecoveryTime G I = c) :
    avgExpectedRecoveryTime G m = c := by
  rw [avgExpectedRecoveryTime_def,
    Finset.sum_congr rfl fun I hI ↦ hc I (Finset.mem_powersetCard.mp hI).2,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')]

/-- Worst-case expected recovery time `T_{max}^{(1)}(G)` for a balanced quasi-arc. -/
theorem maxExpectedRecoveryTime_quasiArc_singleton
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) :
    maxExpectedRecoveryTime Q.generatorMatrix 1 = quasiArcExpectedValue 1 x :=
  maxExpectedRecoveryTime_eq_of_const_val Q.generatorMatrix (by decide) _
    (fun I hI ↦ by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
      exact expectedRecoveryTime_quasiArc_singleton Q i)

/-- Average-case expected recovery time `T_{avg}^{(1)}(G)` for a balanced quasi-arc. -/
theorem avgExpectedRecoveryTime_quasiArc_singleton
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) :
    avgExpectedRecoveryTime Q.generatorMatrix 1 = quasiArcExpectedValue 1 x :=
  avgExpectedRecoveryTime_eq_of_const_val Q.generatorMatrix (by decide) _
    (fun I hI ↦ by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
      exact expectedRecoveryTime_quasiArc_singleton Q i)

/-- Worst-case expected recovery time `T_{max}^{(2)}(G)` for a balanced quasi-arc. -/
theorem maxExpectedRecoveryTime_quasiArc_pair
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) :
    maxExpectedRecoveryTime Q.generatorMatrix 2 = quasiArcExpectedValue 2 x :=
  maxExpectedRecoveryTime_eq_of_const_val Q.generatorMatrix (by decide) _
    (fun _ hI ↦ expectedRecoveryTime_quasiArc_pair Q hI)

/-- Average-case expected recovery time `T_{avg}^{(2)}(G)` for a balanced quasi-arc. -/
theorem avgExpectedRecoveryTime_quasiArc_pair
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) :
    avgExpectedRecoveryTime Q.generatorMatrix 2 = quasiArcExpectedValue 2 x :=
  avgExpectedRecoveryTime_eq_of_const_val Q.generatorMatrix (by decide) _
    (fun _ hI ↦ expectedRecoveryTime_quasiArc_pair Q hI)

/-- Worst-case expected recovery time `T_{max}^{(3)}(G)` for a balanced quasi-arc. -/
theorem maxExpectedRecoveryTime_quasiArc_univ
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) :
    maxExpectedRecoveryTime Q.generatorMatrix 3 = quasiArcExpectedValue 3 x :=
  maxExpectedRecoveryTime_eq_of_const_val Q.generatorMatrix (by decide) _
    (fun _ hI ↦ expectedRecoveryTime_quasiArc_univ Q hI)

/-- Average-case expected recovery time `T_{avg}^{(3)}(G)` for a balanced quasi-arc. -/
theorem avgExpectedRecoveryTime_quasiArc_univ
    {F : Type*} [Field F] {x : ℕ}
    (Q : BalancedQuasiArc F x) :
    avgExpectedRecoveryTime Q.generatorMatrix 3 = quasiArcExpectedValue 3 x :=
  avgExpectedRecoveryTime_eq_of_const_val Q.generatorMatrix (by decide) _
    (fun _ hI ↦ expectedRecoveryTime_quasiArc_univ Q hI)

end QuasiArcExpectationProofs

section QuasiArcAsymptotics

private noncomputable def quasiArcTailTerm (x s : ℕ) : ℝ :=
  if 3 ≤ s ∧ s < x + 3 then
    ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)
  else 0

private lemma sum_Ico_tail_eq_tsum (x : ℕ) :
    (∑ s ∈ Finset.Ico 3 (x + 3),
      ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ)) =
      ∑' s : ℕ, quasiArcTailTerm x s := by
  symm
  rw [tsum_eq_sum (s := Finset.Ico 3 (x + 3))]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    exact ite_eq_left hs
  · intro s hs
    rw [Finset.mem_Ico] at hs
    exact ite_eq_right hs

private lemma norm_quasiArcTailTerm_le (x s : ℕ) :
    ‖quasiArcTailTerm x s‖ ≤ (2 / 3 : ℝ) ^ s := by
  by_cases hs : 3 ≤ s ∧ s < x + 3
  · rw [quasiArcTailTerm, ite_eq_left hs,
      Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
    have hx1 : 1 ≤ x := by omega
    calc
      (∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ))
        ≤ ∏ _j ∈ Finset.range s, (2 / 3 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hden : (0 : ℝ) < ((3 * x + 2 - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hden (by norm_num)]
          have hnat : (x + 2 - j) * 3 ≤ 2 * (3 * x + 2 - j) := by omega
          exact_mod_cast hnat
      _ = (2 / 3 : ℝ) ^ s := by rw [Finset.prod_const, Finset.card_range]
  · rw [quasiArcTailTerm, ite_eq_right hs, norm_zero]
    positivity

private lemma tendsto_range_prod {s : ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range s, Tendsto (fun x ↦ f x j) atTop (nhds (g j))) :
    Tendsto (fun x ↦ ∏ j ∈ Finset.range s, f x j) atTop (nhds (∏ j ∈ Finset.range s, g j)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp_rw [Finset.prod_range_succ]
    refine (ih fun j hj ↦ hf j (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).mul
      (hf s (Finset.mem_range.mpr (Nat.lt_succ_self s)))

private lemma tendsto_quasiArcTailTerm (s : ℕ) :
    Tendsto (fun x ↦ quasiArcTailTerm x s) atTop
      (nhds (if 3 ≤ s then (1 / 3 : ℝ) ^ s else 0)) := by
  by_cases hs3 : 3 ≤ s
  · rw [ite_eq_left hs3]
    have hev : ∀ᶠ x in atTop, quasiArcTailTerm x s =
        ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop s] with x hx
      exact ite_eq_left ⟨hs3, by omega⟩
    rw [tendsto_congr' hev]
    have hpow : (1 / 3 : ℝ) ^ s = ∏ _j ∈ Finset.range s, (1 / 3 : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    refine tendsto_range_prod fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hev_j : ∀ᶠ x in atTop,
        ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) =
          (1 + ((2 : ℝ) - (j : ℝ)) / (x : ℝ)) /
            (3 + ((2 : ℝ) - (j : ℝ)) / (x : ℝ)) := by
      filter_upwards [eventually_ge_atTop (j + 1)] with x hx
      have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnum : ((x + 2 - j : ℕ) : ℝ) = (x : ℝ) + ((2 : ℝ) - (j : ℝ)) := by
        have hnat : x + 2 - j + j = x + 2 := Nat.sub_add_cancel (by omega)
        have hR : ((x + 2 - j : ℕ) : ℝ) + (j : ℝ) = (x : ℝ) + 2 := by exact_mod_cast hnat
        linarith
      have hden : ((3 * x + 2 - j : ℕ) : ℝ) = 3 * (x : ℝ) + ((2 : ℝ) - (j : ℝ)) := by
        have hnat : 3 * x + 2 - j + j = 3 * x + 2 := Nat.sub_add_cancel (by omega)
        have hR : ((3 * x + 2 - j : ℕ) : ℝ) + (j : ℝ) = 3 * (x : ℝ) + 2 := by exact_mod_cast hnat
        linarith
      rw [hnum, hden]
      field_simp
    rw [tendsto_congr' hev_j]
    have hdiv : Tendsto (fun x : ℕ ↦ ((2 : ℝ) - (j : ℝ)) / (x : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum_lim : Tendsto (fun x : ℕ ↦ 1 + ((2 : ℝ) - (j : ℝ)) / (x : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hden_lim : Tendsto (fun x : ℕ ↦ 3 + ((2 : ℝ) - (j : ℝ)) / (x : ℝ)) atTop (nhds 3) := by
      simpa using tendsto_const_nhds.add hdiv
    exact hnum_lim.div hden_lim (by norm_num)
  · rw [ite_eq_right hs3]
    have hzero : (fun x ↦ quasiArcTailTerm x s) = fun _ ↦ (0 : ℝ) := by
      ext x
      exact ite_eq_right fun h ↦ hs3 h.1
    rw [hzero]
    exact tendsto_const_nhds

private lemma tendsto_quasiArcTail :
    Tendsto (fun x : ℕ ↦ ∑ s ∈ Finset.Ico 3 (x + 3),
      ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ))
      atTop (nhds (1 / 18 : ℝ)) := by
  simp_rw [sum_Ico_tail_eq_tsum]
  have hdom : Summable (fun s : ℕ ↦ (2 / 3 : ℝ) ^ s) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hlim := tendsto_tsum_of_dominated_convergence hdom
    tendsto_quasiArcTailTerm (Eventually.of_forall norm_quasiArcTailTerm_le)
  have hgeom : Summable (fun s : ℕ ↦ (1 / 3 : ℝ) ^ s) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hsplit := hgeom.sum_add_tsum_nat_add 3
  rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hsplit
  have htsum_eq : (∑' s : ℕ, if 3 ≤ s then (1 / 3 : ℝ) ^ s else 0) =
      ∑' s : ℕ, (1 / 3 : ℝ) ^ (s + 3) := by
    have h1 : Summable (fun s : ℕ ↦ if 3 ≤ s then (1 / 3 : ℝ) ^ s else 0) :=
      Summable.of_nonneg_of_le (fun s ↦ by split_ifs <;> positivity)
        (fun s ↦ by split_ifs <;> [exact le_rfl; positivity]) hgeom
    rw [← h1.sum_add_tsum_nat_add 3]
    have hzero3 : ∑ s ∈ Finset.range 3, (if 3 ≤ s then (1 / 3 : ℝ) ^ s else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      exact ite_eq_right (by omega)
    rw [hzero3, zero_add]
    refine tsum_congr fun s ↦ ?_
    exact ite_eq_left (by omega)
  rw [htsum_eq] at hlim
  have hval : ∑' s : ℕ, (1 / 3 : ℝ) ^ (s + 3) = 1 / 18 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    norm_num at hsplit
    linarith
  rwa [hval] at hlim

/-- Asymptotic limit `lim_{x → ∞} E_1^{QA}(x) = 17 / 6` for a balanced quasi-arc as the weight `x`
tends to infinity when `|I| = 1`. -/
theorem tendsto_quasiArcExpectedValue_one :
    Tendsto (quasiArcExpectedValue 1) atTop (nhds (17 / 6 : ℝ)) := by
  have heq : quasiArcExpectedValue 1 = fun x : ℕ ↦
      3 + 2 / (3 * (x : ℝ) + 1) -
        (2 * ((x : ℝ) + 2) * ((x : ℝ) + 1) + 2 * (x : ℝ)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) +
        ∑ s ∈ Finset.Ico 3 (x + 3),
          ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) := by
    ext x
    rw [quasiArcExpectedValue_def]
    dsimp only []
    rw [ite_eq_left rfl]
    push_cast
    rfl
  rw [heq]
  have hterm1 : Tendsto (fun x : ℕ ↦ (2 : ℝ) / (3 * (x : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hterm2 : Tendsto (fun x : ℕ ↦
      (2 * ((x : ℝ) + 2) * ((x : ℝ) + 1) + 2 * (x : ℝ)) /
        ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1))) atTop (nhds (2 / 9 : ℝ)) := by
    have hev : ∀ᶠ x : ℕ in atTop,
        (2 * ((x : ℝ) + 2) * ((x : ℝ) + 1) + 2 * (x : ℝ)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) =
          (2 + 8 / (x : ℝ) + 4 / (x : ℝ) ^ 2) /
            ((3 + 2 / (x : ℝ)) * (3 + 1 / (x : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℕ ↦ (8 : ℝ) / (x : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun x : ℕ ↦ (4 : ℝ) / (x : ℝ) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hnum : Tendsto (fun x : ℕ ↦ (2 : ℝ) + 8 / (x : ℝ) + 4 / (x : ℝ) ^ 2)
        atTop (nhds (2 + 0 + 0)) := (tendsto_const_nhds.add h1).add h2
    have ha : Tendsto (fun x : ℕ ↦ (3 : ℝ) + 2 / (x : ℝ)) atTop (nhds (3 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hb : Tendsto (fun x : ℕ ↦ (3 : ℝ) + 1 / (x : ℝ)) atTop (nhds (3 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun x : ℕ ↦ ((3 : ℝ) + 2 / (x : ℝ)) * (3 + 1 / (x : ℝ)))
        atTop (nhds ((3 + 0) * (3 + 0))) := ha.mul hb
    have hdiv := hnum.div hden (by norm_num)
    rw [show ((2 : ℝ) + 0 + 0) / ((3 + 0) * (3 + 0)) = 2 / 9 by norm_num] at hdiv
    exact hdiv
  have hlim := (((tendsto_const_nhds (x := (3 : ℝ))).add hterm1).sub hterm2).add
    tendsto_quasiArcTail
  rw [show ((3 : ℝ) + 0 - 2 / 9 + 1 / 18) = 17 / 6 by norm_num] at hlim
  exact hlim

/-- Asymptotic limit `lim_{x → ∞} E_2^{QA}(x) = 3` for a balanced quasi-arc as the weight `x`
tends to infinity when `|I| = 2`. -/
theorem tendsto_quasiArcExpectedValue_two :
    Tendsto (quasiArcExpectedValue 2) atTop (nhds (3 : ℝ)) := by
  have heq : quasiArcExpectedValue 2 = fun x : ℕ ↦
      3 + 2 / (3 * (x : ℝ) + 1) + 1 / (3 * (x : ℝ) + 2) -
        (((x : ℝ) + 2) * ((x : ℝ) + 1)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) +
        2 * ∑ s ∈ Finset.Ico 3 (x + 3),
          ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) := by
    ext x
    rw [quasiArcExpectedValue_def]
    dsimp only []
    rw [ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl]
    push_cast
    rfl
  rw [heq]
  have hterm1 : Tendsto (fun x : ℕ ↦ (2 : ℝ) / (3 * (x : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hterm2 : Tendsto (fun x : ℕ ↦ (1 : ℝ) / (3 * (x : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hterm3 : Tendsto (fun x : ℕ ↦
      (((x : ℝ) + 2) * ((x : ℝ) + 1)) /
        ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1))) atTop (nhds (1 / 9 : ℝ)) := by
    have hev : ∀ᶠ x : ℕ in atTop,
        (((x : ℝ) + 2) * ((x : ℝ) + 1)) /
          ((3 * (x : ℝ) + 2) * (3 * (x : ℝ) + 1)) =
          ((1 + 2 / (x : ℝ)) * (1 + 1 / (x : ℝ))) /
            ((3 + 2 / (x : ℝ)) * (3 + 1 / (x : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [tendsto_congr' hev]
    have ha1 : Tendsto (fun x : ℕ ↦ (1 : ℝ) + 2 / (x : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hb1 : Tendsto (fun x : ℕ ↦ (1 : ℝ) + 1 / (x : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hnum : Tendsto (fun x : ℕ ↦ ((1 : ℝ) + 2 / (x : ℝ)) * (1 + 1 / (x : ℝ)))
        atTop (nhds ((1 + 0) * (1 + 0))) := ha1.mul hb1
    have ha2 : Tendsto (fun x : ℕ ↦ (3 : ℝ) + 2 / (x : ℝ)) atTop (nhds (3 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hb2 : Tendsto (fun x : ℕ ↦ (3 : ℝ) + 1 / (x : ℝ)) atTop (nhds (3 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun x : ℕ ↦ ((3 : ℝ) + 2 / (x : ℝ)) * (3 + 1 / (x : ℝ)))
        atTop (nhds ((3 + 0) * (3 + 0))) := ha2.mul hb2
    have hdiv : Tendsto (fun x : ℕ ↦ ((1 : ℝ) + 2 / (x : ℝ)) * (1 + 1 / (x : ℝ)) /
        ((3 + 2 / (x : ℝ)) * (3 + 1 / (x : ℝ))))
        atTop (nhds (((1 + 0) * (1 + 0)) / ((3 + 0) * (3 + 0)))) :=
      hnum.div hden (by norm_num)
    rw [show (((1 : ℝ) + 0) * (1 + 0)) / ((3 + 0) * (3 + 0)) = 1 / 9 by norm_num] at hdiv
    exact hdiv
  have hlim := ((((tendsto_const_nhds (x := (3 : ℝ))).add hterm1).add hterm2).sub hterm3).add
    (tendsto_quasiArcTail.const_mul 2)
  rw [show ((3 : ℝ) + 0 + 0 - 1 / 9 + 2 * (1 / 18)) = 3 by norm_num] at hlim
  exact hlim

/-- Asymptotic limit `lim_{x → ∞} E_3^{QA}(x) = 19 / 6` for a balanced quasi-arc as the weight `x`
tends to infinity when `|I| = 3`. -/
theorem tendsto_quasiArcExpectedValue_three :
    Tendsto (quasiArcExpectedValue 3) atTop (nhds (19 / 6 : ℝ)) := by
  have heq : quasiArcExpectedValue 3 = fun x : ℕ ↦
      3 + 2 / (3 * (x : ℝ) + 1) + 1 / (3 * (x : ℝ) + 2) +
        3 * ∑ s ∈ Finset.Ico 3 (x + 3),
          ∏ j ∈ Finset.range s, ((x + 2 - j : ℕ) : ℝ) / ((3 * x + 2 - j : ℕ) : ℝ) := by
    ext x
    rw [quasiArcExpectedValue_def]
    dsimp only []
    rw [ite_eq_right (by decide : (3 : ℕ) ≠ 1), ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
    push_cast
    rfl
  rw [heq]
  have hterm1 : Tendsto (fun x : ℕ ↦ (2 : ℝ) / (3 * (x : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hterm2 : Tendsto (fun x : ℕ ↦ (1 : ℝ) / (3 * (x : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hlim := (((tendsto_const_nhds (x := (3 : ℝ))).add hterm1).add hterm2).add
    (tendsto_quasiArcTail.const_mul 3)
  rw [show ((3 : ℝ) + 0 + 0 + 3 * (1 / 18)) = 19 / 6 by norm_num] at hlim
  exact hlim

end QuasiArcAsymptotics

end Papers.arxiv_2608_20152
