module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2608_22955.Defs
public import Papers.arxiv_2608_22955.LowerBoundParams
public import Papers.arxiv_2608_22955.SingleColumnPacking

import PaperLib.Combinatorics.BoardTiling.RectTiling
import PaperLib.Combinatorics.Enumerative.PartitionAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_22955.ColumnPacking
import Papers.arxiv_2608_22955.ElementaryBounds
import Papers.arxiv_2608_22955.RestrictedPartitions

/-!
# Main Asymptotic Theorem for the Rectangle Partition Function

This module completes the proof of Theorem 1.1 of `arXiv:2608.22955v1`
under standard Lean axioms, establishing for every fixed positive integer $m \ge 1$ that
\[
  \log p(m, n) = \pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n} + O(\log n) \qquad (n \to \infty)
\]
and $p(m, n) \le \exp\bigl(\pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n}\bigr)$ for all $n \ge m$. It
also records the $o(\sqrt{n})$ corollary confirming `\eqref{eq: conjecture}`, the small-$m$
specializations for $m = 1, 2, 3$, and concrete non-vacuity and negative checks on the tiling
definitions and the $m = 5$ lower-bound column construction.

## Main declarations

* `log_rectPartitionCount_sub_isBigO`: $\log p(m, n) - \pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n} =
  O(\log n)$ as $n \to \infty$ for every $m \ge 1$.
* `rectPartitionCount_asymptotic_and_le_exp`: combined Theorem 1.1,
  pairing the $O(\log n)$ asymptotic with $p(m, n) \le \exp(\pi\sqrt{2 m H_m / 3}\sqrt{n})$ for
  all $n \ge m$.
* `log_rectPartitionCount_sub_isLittleO_sqrt`: the $o(\sqrt{n})$ asymptotic `\eqref{eq:
  conjecture}` for every $m \ge 1$.
* `log_rectPartitionCount_one_sub_isBigO`, `log_rectPartitionCount_two_sub_isBigO`,
  `log_rectPartitionCount_three_sub_isBigO`: explicit small-$m$ formulas for $m = 1, 2, 3$.
* `isRectPartition_two_three_witness`, `two_le_rectPartitionCount_two_three`,
  `not_isRectPartition_two_three_area_seven`, `exists_lowerBound_witness_five`: non-vacuity and
  negative boundary checks on real/lattice tilings and the $m = 5$ column packing.

## Source correspondence

* `main.tex` (`arXiv:2608.22955v1`):
  - Section 1 (`\label{eq: conjecture}`, lines 154--170): small-$m$ asymptotics ($m = 1, 2, 3$)
    and `log_rectPartitionCount_sub_isLittleO_sqrt`.
  - Theorem 1.1 (`\label{thm: main}`, lines 172--178) and Section 4 (`\label{sec: proof}`,
    lines 702--744): `log_rectPartitionCount_sub_isBigO` and
    `rectPartitionCount_asymptotic_and_le_exp`.
  - Figure 1 (`\label{fig: columns}`, lines 746--789): `exists_lowerBound_witness_five`.

## Formalization Notes

None.
-/

public section

open scoped Asymptotics BigOperators Finset
open Combinatorics.Grid

namespace Papers.arxiv_2608_22955

/-! ### Main Theorem (Theorem 1.1) -/

private lemma sum_fin_ite_eq_sum_Icc {m : ℕ} (f : ℕ → ℕ) :
    (∑ a : Fin m, if (a : ℕ) = 0 then 0 else f (a.1 + 1)) =
      ∑ k ∈ Finset.Icc 2 m, f k := by
  have hfilter :
      (∑ a : Fin m, if (a : ℕ) = 0 then 0 else f (a.1 + 1)) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ 1 ≤ a.1), f (a.1 + 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> omega
  rw [hfilter]
  refine Finset.sum_bij (fun a _ ↦ a.1 + 1) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact Finset.mem_Icc.mpr ⟨by omega, a.2⟩
  · intro a₁ _ a₂ _ heq
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  · intro _ _
    rfl

private lemma prod_fin_familyA_card_eq {m n : ℕ} (hm : 2 ≤ m) :
    (∏ a : Fin m, ((familyA (partA m a) (m ^ 2) (targetSize m n (a.1 + 1))).card : ℝ)) =
      ((familyA 2 (m ^ 2) (targetSize m n 1)).card : ℝ) *
        ∏ k ∈ Finset.Icc 2 m,
          ((familyA k (m ^ 2) (targetSize m n k)).card : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun a : Fin m ↦ ((familyA (partA m a) (m ^ 2) (targetSize m n (a.1 + 1))).card : ℝ))
    (Finset.mem_univ ⟨0, hm1⟩)
  rw [← hsplit]
  congr 1
  · have hp0 : partA m ⟨0, hm1⟩ = 2 := by rw [partA_def]; simp
    simp [hp0]
  · refine Finset.prod_bij (fun a _ ↦ a.1 + 1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_erase] at ha
      have ha_ne : a.1 ≠ 0 := fun h ↦ ha.1 (Fin.ext h)
      exact Finset.mem_Icc.mpr ⟨by omega, a.2⟩
    · intro a₁ _ a₂ _ heq
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨⟨k - 1, by omega⟩,
        Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
        by dsimp; omega⟩
    · intro a ha
      rw [Finset.mem_erase] at ha
      have ha_ne : a.1 ≠ 0 := fun h ↦ ha.1 (Fin.ext h)
      have hpa : partA m a = a.1 + 1 := by
        rw [partA_def]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne
      rw [hpa]

private lemma harmonic_one_cast : (harmonic 1 : ℝ) = 1 := by
  rw [harmonic_succ, harmonic_zero]
  norm_num

private lemma harmonic_two_cast : (harmonic 2 : ℝ) = 3 / 2 := by
  rw [harmonic_succ, harmonic_succ, harmonic_zero]
  norm_num

private lemma harmonic_three_cast : (harmonic 3 : ℝ) = 11 / 6 := by
  rw [harmonic_succ, harmonic_succ, harmonic_succ, harmonic_zero]
  norm_num

private lemma one_isBigO_log :
    (fun _ : ℕ ↦ (1 : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hlog1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)).eventually_ge_atTop 1
  filter_upwards [hlog1] with n hn
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num), Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  linarith

/-- Main asymptotic formula of Theorem 1.1: for every fixed integer
$m \ge 1$,
\[
  \log p(m, n) = \pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n} + O(\log n) \qquad (n \to \infty).
\] -/
theorem log_rectPartitionCount_sub_isBigO {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦ Real.log (rectPartitionCount m n : ℝ) -
        Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · have hhr : (fun n : ℕ ↦ Real.log (Fintype.card n.Partition : ℝ) -
        (Real.pi * Real.sqrt (2 * (n : ℝ) / 3) - Real.log (n : ℝ))) =O[Filter.atTop]
        fun n : ℕ ↦ Real.log (n : ℝ) :=
      Nat.Partition.log_card_sub_pi_sqrt_isBigO.trans one_isBigO_log
    have hsub := hhr.sub (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop)
    refine hsub.congr_left fun n ↦ ?_
    have hsqrt :
        Real.sqrt (2 * ((1 : ℕ) : ℝ) * (harmonic 1 : ℝ) / 3) * Real.sqrt (n : ℝ) =
          Real.sqrt (2 * (n : ℝ) / 3) := by
      rw [harmonic_one_cast, Nat.cast_one, ← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    rw [rectPartitionCount_one_eq n, mul_assoc, hsqrt]
    ring
  · have hm2 : 2 ≤ m := hm_gt
    have hL := sum_log_card_familyA_targetSize_sub_isBigO hm2
    rcases hL.bound with ⟨C, hC_ev⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop m, eventually_sum_colWidth_le hm2,
      eventually_sigma_one_add_le_targetSize hm, hC_ev] with
      n hmn hcol_sum hsig_one hC_n
    let T : Fin m → ℕ := fun a ↦ targetSize m n (a.1 + 1)
    let c : Fin m → ℕ := fun a ↦ colWidth m n (a.1 + 1)
    have hc_sum : (∑ a : Fin m, if (a : ℕ) = 0 then 0 else c a) ≤ n := by
      rw [sum_fin_ite_eq_sum_Icc (colWidth m n)]
      exact hcol_sum
    have hcap_col : ∀ a : Fin m, 1 ≤ (a : ℕ) →
        sigmaParam (m ^ 2) (T a) + (m / (a.1 + 1)) * nuParam (m ^ 2) (T a) ≤
          (m / (a.1 + 1)) * c a := fun a ha ↦ by
      dsimp only [T, c]
      rw [← colNu_def]
      exact col_capacity_le (by omega) a.2
    have hT_one_le : T ⟨0, hm⟩ +
        (∑ a : Fin m, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ m * n := by
      rw [sum_fin_ite_eq_sum_Icc (fun k ↦ k * targetSize m n k)]
      exact targetSize_one_add_weighted_sum_le hm
    have hsigma_one : sigmaParam (m ^ 2) (T ⟨0, hm⟩) +
        m ^ 2 * nuParam (m ^ 2) (T ⟨0, hm⟩) ≤ T ⟨0, hm⟩ := by
      simpa [T, colNu_def] using hsig_one
    have hprod_le :
        ∏ a : Fin m, (familyA (partA m a) (m ^ 2) (T a)).card ≤ rectPartitionCount m n :=
      lowerBound_product_le_rectPartitionCount hm2 T c hc_sum hcap_col hT_one_le hsigma_one
    have hprod_pos :
        (0 : ℝ) <
          ∏ a : Fin m, ((familyA (partA m a) (m ^ 2) (T a)).card : ℝ) :=
      Finset.prod_pos fun a _ ↦ Nat.cast_pos.mpr (card_familyA_pos _ _ _)
    have hprod_le_real :
        (∏ a : Fin m, ((familyA (partA m a) (m ^ 2) (T a)).card : ℝ)) ≤
          (rectPartitionCount m n : ℝ) := by
      exact_mod_cast hprod_le
    have hlog_le_main := Real.log_le_log hprod_pos hprod_le_real
    have hlog_prod_eq :
        Real.log (∏ a : Fin m, ((familyA (partA m a) (m ^ 2) (T a)).card : ℝ)) =
          Real.log ((familyA 2 (m ^ 2) (targetSize m n 1)).card : ℝ) +
            ∑ k ∈ Finset.Icc 2 m,
              Real.log ((familyA k (m ^ 2) (targetSize m n k)).card : ℝ) := by
      rw [prod_fin_familyA_card_eq hm2]
      have h1_ne : ((familyA 2 (m ^ 2) (targetSize m n 1)).card : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (card_familyA_pos _ _ _)).ne'
      have hprod_ne :
          (∏ k ∈ Finset.Icc 2 m, ((familyA k (m ^ 2) (targetSize m n k)).card : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (card_familyA_pos _ _ _)).ne'
      rw [Real.log_mul h1_ne hprod_ne, Real.log_prod]
      intro k _
      exact (Nat.cast_pos.mpr (card_familyA_pos _ _ _)).ne'
    rw [hlog_prod_eq] at hlog_le_main
    have hup := log_rectPartitionCount_le hm hmn
    let L : ℝ := Real.log ((familyA 2 (m ^ 2) (targetSize m n 1)).card : ℝ) +
      ∑ k ∈ Finset.Icc 2 m, Real.log ((familyA k (m ^ 2) (targetSize m n k)).card : ℝ)
    let M : ℝ := Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ)
    have hlo_diff : L - M ≤ Real.log (rectPartitionCount m n : ℝ) - M := by linarith
    have hhi_diff : Real.log (rectPartitionCount m n : ℝ) - M ≤ 0 := by linarith
    have hC_nn : 0 ≤ C * ‖Real.log (n : ℝ)‖ := le_trans (norm_nonneg _) hC_n
    rw [Real.norm_eq_abs] at hC_n ⊢
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    have h1 : -(C * ‖Real.log (n : ℝ)‖) ≤ L - M := (abs_le.mp hC_n).1
    linarith

/-- Full statement of Theorem 1.1: for every fixed integer $m \ge 1$,
$\log p(m, n) = \pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n} + O(\log n)$ as $n \to \infty$, and
$p(m, n) \le \exp\bigl(\pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n}\bigr)$ for all $n \ge m$. -/
theorem rectPartitionCount_asymptotic_and_le_exp {m : ℕ} (hm : 1 ≤ m) :
    ((fun n : ℕ ↦ Real.log (rectPartitionCount m n : ℝ) -
        Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ Real.log (n : ℝ)) ∧
    (∀ n : ℕ, m ≤ n →
      (rectPartitionCount m n : ℝ) ≤
        Real.exp (Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ))) :=
  ⟨log_rectPartitionCount_sub_isBigO hm, fun _ hmn ↦ rectPartitionCount_le_exp hm hmn⟩

/-- Confirmation of the conjectured asymptotic `\eqref{eq: conjecture}`: for every fixed integer
$m \ge 1$, $\log p(m, n) = \pi\sqrt{\frac{2 m H_m}{3}}\sqrt{n} + o(\sqrt{n})$ as $n \to \infty$.
-/
theorem log_rectPartitionCount_sub_isLittleO_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (fun n : ℕ ↦ Real.log (rectPartitionCount m n : ℝ) -
        Real.pi * Real.sqrt (2 * (m : ℝ) * (harmonic m : ℝ) / 3) * Real.sqrt (n : ℝ))
      =o[Filter.atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
  have hlog_rpow : Real.log =o[Filter.atTop] fun x : ℝ ↦ Real.sqrt x :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr_right fun x ↦
      (Real.sqrt_eq_rpow x).symm
  have hlog_nat : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ Real.sqrt (n : ℝ) :=
    hlog_rpow.comp_tendsto (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)
  exact (log_rectPartitionCount_sub_isBigO hm).trans_isLittleO hlog_nat

/-! ### Small-$m$ Specializations ($m = 1, 2, 3$) -/

/-- Specialization $m = 1$: $\log p(1, n) = \pi\sqrt{\frac{2n}{3}} + O(\log n)$ as $n \to \infty$.
-/
theorem log_rectPartitionCount_one_sub_isBigO :
    (fun n : ℕ ↦ Real.log (rectPartitionCount 1 n : ℝ) -
        Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine (log_rectPartitionCount_sub_isBigO (m := 1) le_rfl).congr_left fun n ↦ ?_
  have hsqrt :
      Real.sqrt (2 * ((1 : ℕ) : ℝ) * (harmonic 1 : ℝ) / 3) * Real.sqrt (n : ℝ) =
        Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [harmonic_one_cast, Nat.cast_one, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  rw [mul_assoc, hsqrt]

/-- Specialization $m = 2$: $\log p(2, n) = \pi\sqrt{2n} + O(\log n)$ as $n \to \infty$. -/
theorem log_rectPartitionCount_two_sub_isBigO :
    (fun n : ℕ ↦ Real.log (rectPartitionCount 2 n : ℝ) -
        Real.pi * Real.sqrt (2 * (n : ℝ))) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine (log_rectPartitionCount_sub_isBigO (m := 2) (by norm_num)).congr_left fun n ↦ ?_
  have hsqrt :
      Real.sqrt (2 * ((2 : ℕ) : ℝ) * (harmonic 2 : ℝ) / 3) * Real.sqrt (n : ℝ) =
        Real.sqrt (2 * (n : ℝ)) := by
    rw [harmonic_two_cast, Nat.cast_ofNat, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  rw [mul_assoc, hsqrt]

/-- Specialization $m = 3$: $\log p(3, n) = \pi\sqrt{\frac{11n}{3}} + O(\log n)$ as
$n \to \infty$. -/
theorem log_rectPartitionCount_three_sub_isBigO :
    (fun n : ℕ ↦ Real.log (rectPartitionCount 3 n : ℝ) -
        Real.pi * Real.sqrt (11 * (n : ℝ) / 3)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine (log_rectPartitionCount_sub_isBigO (m := 3) (by norm_num)).congr_left fun n ↦ ?_
  have hsqrt :
      Real.sqrt (2 * ((3 : ℕ) : ℝ) * (harmonic 3 : ℝ) / 3) * Real.sqrt (n : ℝ) =
        Real.sqrt (11 * (n : ℝ) / 3) := by
    rw [harmonic_three_cast, Nat.cast_ofNat, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  rw [mul_assoc, hsqrt]

/-! ### Concrete Non-Vacuity and Boundary Checks -/

private def exTile22 : RectTile := ⟨2, 2, by norm_num, by norm_num⟩

private def exTile21 : RectTile := ⟨2, 1, by norm_num, by norm_num⟩

private def exMultiset23 : Multiset CanonRect :=
  Multiset.ofList [⟨2, 2, by norm_num, by norm_num⟩, ⟨1, 2, by norm_num, by norm_num⟩]

/-- Non-degenerate rectangle partition of $2 \times 3$ by a $2 \times 2$ square and a rotated
$1 \times 2$ block, verified in both lattice (`IsRectPartition`) and continuous $\mathbb{R}^2$
(`IsRealRectPartition`) formulations. -/
theorem isRectPartition_two_three_witness :
    IsRectPartition 2 3
        (Multiset.ofList [⟨2, 2, by norm_num, by norm_num⟩, ⟨1, 2, by norm_num, by norm_num⟩]) ∧
      IsRealRectPartition 2 3
        (Multiset.ofList
          [⟨2, 2, by norm_num, by norm_num⟩, ⟨1, 2, by norm_num, by norm_num⟩]) := by
  have hlat : IsRectPartition 2 3 exMultiset23 := by
    rw [isRectPartition_def]
    let tiles : Fin 2 → RectTile := ![exTile22, exTile21]
    let anchors : Fin 2 → ℤ × ℤ := ![(0, 0), (0, 2)]
    refine ⟨2, tiles, anchors, ?_, ?_, ?_, ?_⟩
    · have h0 : CanonRect.ofRectTile exTile22 = ⟨2, 2, by norm_num, by norm_num⟩ := by
        ext <;> simp [exTile22]
      have h1 : CanonRect.ofRectTile exTile21 = ⟨1, 2, by norm_num, by norm_num⟩ := by
        ext <;> simp [exTile21]
      simp [tiles, List.ofFn_succ, h0, h1, exMultiset23]
    · intro i p hp
      rw [RectTile.mem_cellsAt] at hp
      rw [mem_rectBoard]
      fin_cases i <;> simp [tiles, anchors, exTile22, exTile21] at hp <;> omega
    · intro i j hij
      rw [Finset.disjoint_left]
      intro p hpi hpj
      rw [RectTile.mem_cellsAt] at hpi hpj
      fin_cases i <;> fin_cases j <;>
        simp [tiles, anchors, exTile22, exTile21] at hij hpi hpj <;> omega
    · intro p hp
      rw [mem_rectBoard] at hp
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RectTile.mem_cellsAt]
      by_cases hy : p.2 < 2
      · exact ⟨0, by simp [tiles, anchors, exTile22]; omega⟩
      · exact ⟨1, by simp [tiles, anchors, exTile21]; omega⟩
  exact ⟨hlat, (isRealRectPartition_iff_isRectPartition (by norm_num) (by norm_num) _).mpr hlat⟩

/-- The $2 \times 3$ rectangle admits at least two distinct partitions (the all-unit-squares tiling
and `[2 × 2, 1 × 2]`), establishing non-triviality of `rectPartitionCount` beyond unit squares. -/
theorem two_le_rectPartitionCount_two_three : 2 ≤ rectPartitionCount 2 3 := by
  let Punit : Multiset CanonRect := Multiset.replicate 6 ⟨1, 1, Nat.one_pos, le_rfl⟩
  have hPunit : IsRectPartition 2 3 Punit := by
    rw [isRectPartition_def]
    let tiles : Fin 6 → RectTile := fun _ ↦ ⟨1, 1, Nat.one_pos, Nat.one_pos⟩
    let anchors : Fin 6 → ℤ × ℤ := fun i ↦ ((i.1 / 3 : ℕ), (i.1 % 3 : ℕ))
    refine ⟨6, tiles, anchors, ?_, ?_, ?_, ?_⟩
    · have h1 : (List.ofFn fun i : Fin 6 ↦ CanonRect.ofRectTile (tiles i)) =
          List.replicate 6 ⟨1, 1, Nat.one_pos, le_rfl⟩ := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.getElem_ofFn, List.getElem_replicate, tiles]
        ext
        · rw [CanonRect.ofRectTile_width]; simp
        · rw [CanonRect.ofRectTile_height]; simp
      change ((List.ofFn fun i : Fin 6 ↦ CanonRect.ofRectTile (tiles i) :
          List CanonRect) : Multiset CanonRect) = Punit
      rw [h1, Multiset.coe_replicate]
    · intro i p hp
      rw [RectTile.mem_cellsAt] at hp
      rw [mem_rectBoard]
      dsimp only [tiles, anchors] at hp
      omega
    · intro i j hij
      rw [Finset.disjoint_left]
      intro p hpi hpj
      rw [RectTile.mem_cellsAt] at hpi hpj
      dsimp only [tiles, anchors] at hpi hpj
      have hdiv : i.1 / 3 = j.1 / 3 := by
        exact_mod_cast (by omega : ((i.1 / 3 : ℕ) : ℤ) = (j.1 / 3 : ℕ))
      have hmod : i.1 % 3 = j.1 % 3 := by
        exact_mod_cast (by omega : ((i.1 % 3 : ℕ) : ℤ) = (j.1 % 3 : ℕ))
      exact hij (Fin.ext (by omega))
    · intro p hp
      rw [mem_rectBoard] at hp
      let x := Int.toNat p.1
      let y := Int.toNat p.2
      have hx_eq : (x : ℤ) = p.1 := Int.toNat_of_nonneg hp.1
      have hy_eq : (y : ℤ) = p.2 := Int.toNat_of_nonneg hp.2.2.1
      let i : Fin 6 := ⟨x * 3 + y, by omega⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RectTile.mem_cellsAt]
      refine ⟨i, ?_, ?_, ?_, ?_⟩ <;> dsimp only [tiles, anchors, i] <;> omega
  have hne : exMultiset23 ≠ Punit := by
    intro h
    have hc := congrArg Multiset.card h
    simp [exMultiset23, Punit] at hc
  have hsub : ({exMultiset23, Punit} : Set (Multiset CanonRect)) ⊆
      {P : Multiset CanonRect | IsRectPartition 2 3 P} := by
    rintro P (rfl | rfl)
    · exact isRectPartition_two_three_witness.1
    · exact hPunit
  have hcard : ({exMultiset23, Punit} : Set (Multiset CanonRect)).ncard = 2 := by
    rw [← Set.coe_toFinset {exMultiset23, Punit}]
    rw [Set.ncard_coe_finset]
    simp [hne]
  rw [rectPartitionCount_def]
  calc 2 = ({exMultiset23, Punit} : Set (Multiset CanonRect)).ncard := hcard.symm
    _ ≤ {P : Multiset CanonRect | IsRectPartition 2 3 P}.ncard :=
        Set.ncard_le_ncard hsub (finite_isRectPartition 2 3)

/-- Negative check: a multiset of canonical rectangles of total area $7 \ne 2 \cdot 3$ cannot tile
the $2 \times 3$ rectangle. -/
theorem not_isRectPartition_two_three_area_seven :
    ¬ IsRectPartition 2 3
      (Multiset.ofList [⟨2, 2, by norm_num, by norm_num⟩, ⟨1, 3, by norm_num, by norm_num⟩]) := by
  intro h
  have harea := sum_area_eq_of_isRectPartition h
  simp [CanonRect.area_def] at harea

/-- Joint non-vacuity check on the $m = 5$ column-and-strip packing construction (Figure 1):
there exists $n \ge 5$ for which all column-width, part-bound, and
budget hypotheses of `lowerBoundPack` hold simultaneously and produce a valid partition of
$5 \times n$ from non-empty restricted partitions `lam a` with `2 ≤ (lam a).1.1`. -/
theorem exists_lowerBound_witness_five :
    ∃ n : ℕ, 5 ≤ n ∧
      (∑ a ∈ Finset.Icc 2 5, colWidth 5 n a ≤ n) ∧
      (∀ a ∈ Finset.Icc 1 5, 5 ≤ colNu 5 n a) ∧
      sigmaParam (5 ^ 2) (targetSize 5 n 1) + 5 ^ 2 * colNu 5 n 1 ≤ targetSize 5 n 1 ∧
      ∃ lam : ∀ a : Fin 5,
          {x : Σ t : ℕ, Nat.Partition t //
            x ∈ familyA (partA 5 a) (5 ^ 2) (targetSize 5 n (a.1 + 1))},
        (∀ a : Fin 5, 2 ≤ (lam a).1.1) ∧
        IsRectPartition 5 n (lowerBoundMultiset 5 n (fun a ↦ targetSize 5 n (a.1 + 1)) lam) := by
  have hev_sig : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ a ∈ Finset.Icc 1 5, 5 ≤ sigmaParam (5 ^ 2) (targetSize 5 n a) := by
    rw [Filter.eventually_all_finset]
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    exact ((tendsto_sigmaParam_atTop (5 ^ 2)).comp
      (tendsto_targetSize_atTop (m := 5) (by norm_num) ha1)).eventually_ge_atTop 5
  have hev := (Filter.eventually_ge_atTop 5).and
    ((eventually_sum_colWidth_le (m := 5) (by norm_num)).and
      ((eventually_le_colNu (m := 5) (by norm_num)).and
        ((eventually_sigma_one_add_le_targetSize (m := 5) (by norm_num)).and hev_sig)))
  obtain ⟨n, hn5, hsum, hnu5, hsig1, hsig5⟩ := hev.exists
  let T : Fin 5 → ℕ := fun a ↦ targetSize 5 n (a.1 + 1)
  let c : Fin 5 → ℕ := fun a ↦ colWidth 5 n (a.1 + 1)
  have hc_sum : (∑ a : Fin 5, if (a : ℕ) = 0 then 0 else c a) ≤ n := by
    rw [sum_fin_ite_eq_sum_Icc (colWidth 5 n)]
    exact hsum
  have hcap_col : ∀ a : Fin 5, 1 ≤ (a : ℕ) →
      sigmaParam (5 ^ 2) (T a) + (5 / (a.1 + 1)) * nuParam (5 ^ 2) (T a) ≤
        (5 / (a.1 + 1)) * c a := fun a ha ↦ by
    dsimp only [T, c]
    rw [← colNu_def]
    exact col_capacity_le (by omega) a.2
  have hT_one_le : T ⟨0, by norm_num⟩ +
      (∑ a : Fin 5, if (a : ℕ) = 0 then 0 else (a.1 + 1) * T a) ≤ 5 * n := by
    rw [sum_fin_ite_eq_sum_Icc (fun k ↦ k * targetSize 5 n k)]
    exact targetSize_one_add_weighted_sum_le (by norm_num)
  have hsigma_one : sigmaParam (5 ^ 2) (T ⟨0, by norm_num⟩) +
      5 ^ 2 * nuParam (5 ^ 2) (T ⟨0, by norm_num⟩) ≤ T ⟨0, by norm_num⟩ := by
    simpa [T, colNu_def] using hsig1
  let lam : ∀ a : Fin 5,
      {x : Σ t : ℕ, Nat.Partition t // x ∈ familyA (partA 5 a) (5 ^ 2) (T a)} :=
    fun a ↦ ⟨⟨partA 5 a, Nat.Partition.indiscrete (partA 5 a)⟩, by
      have ha_mem : a.1 + 1 ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨by omega, a.2⟩
      have hpart_ge : 2 ≤ partA 5 a := two_le_partA a
      have hpart_ne : partA 5 a ≠ 0 := by omega
      have hpart_le : partA 5 a ≤ 5 := by
        rw [partA_def]
        split_ifs <;> omega
      rw [mem_familyA_iff]
      refine ⟨hpart_le.trans (hsig5 (a.1 + 1) ha_mem), fun b hb ↦ ?_⟩
      rw [Nat.Partition.indiscrete_parts hpart_ne, Multiset.mem_singleton] at hb
      subst hb
      have hnu_ge : 5 ≤ nuParam (5 ^ 2) (T a) := by
        have h5 := hnu5 (a.1 + 1) ha_mem
        rwa [colNu_def] at h5
      exact ⟨le_rfl, hpart_le.trans hnu_ge⟩⟩
  refine ⟨n, hn5, hsum, hnu5, hsig1, lam, fun a ↦ two_le_partA a, ?_⟩
  have hp := (lowerBoundPack (by norm_num) T c hc_sum hcap_col hT_one_le hsigma_one lam).2
  rw [lowerBoundPack_val] at hp
  exact hp

end Papers.arxiv_2608_22955
