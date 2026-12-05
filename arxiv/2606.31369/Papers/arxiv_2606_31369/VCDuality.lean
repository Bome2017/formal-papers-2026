module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31369.Defs
public import Papers.arxiv_2606_31369.MergeWidth

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VC-Dimension from Radius-1 Merge-Width and Combinatorial Duality

Formalizes Theorems 2.4 and 2.5 from Maël Dumas, *"Constant-factor approximation of maximum
distance-2 independent set in graphs of bounded merge-width"* (`arXiv:2606.31369`, Section 2),
proved from first principles on standard Lean axioms reusing `CslibFrontier`:

- **Theorem 2.4** (`vcDim_le_of_mergeWidth_one`, `thm:vc_mw1`, `main.tex:351-353`):
  `\VC(G) ≤ 30 · \mw_1(G)`.
- **Theorem 2.5** (`hasDualityOrder_of_vcDim`, `thm:dual_vc`, `main.tex:364-366`):
  duality of order `80 · \VC(G) + 40` via LP minimax
  (`Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg`) and the `ε`-net theorem
  (`Cslib.MachineLearning.PACLearning.measure_pi_not_isEpsNet_le_of_vcSampleSize_le`).
- Combined corollary (`hasDualityOrder_of_mergeWidth_one`, `main.tex:363`):
  duality of order `2400 · \mw_1(G) + 40`.
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph
open scoped Matrix

/-! ### 1. VC-Dimension Bounded by Radius-1 Merge-Width (Theorem 2.4, `main.tex:351-353`) -/

section VCMergeWidth

variable {V : Type*}

/-- First-merge lemma: any graph `H` on at least `2` vertices with `\mw_1(H) ≤ k` has two distinct
vertices whose symmetric neighborhood difference outside `{x, y}` has size at most `2 (k - 1)`. -/
private theorem exists_near_twins_of_mergeWidth_one [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (hcard : 2 ≤ Fintype.card V) (hH : mergeWidth H 1 ≤ k) :
    ∃ x y : V, x ≠ y ∧
      (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ (H.Adj x z ↔ ¬ H.Adj y z)).card ≤
        2 * (k - 1) := by
  classical
  obtain ⟨seq0, hseq0, hw0⟩ := hasMergeWidthLe_iff.mp (mergeWidth_le_iff.mp hH)
  obtain ⟨seq, ⟨⟨hne, hhd, hlast, hall, _⟩, hsteps⟩, hw⟩ :=
    exists_isMaximalMergeSeq_of_isMergeSeq hseq0 1
  have hwk : mergeSeqRadiusWidth seq 1 ≤ k := hw.trans hw0
  have hlen2 : 2 ≤ seq.length := by
    by_contra hlt
    have hlen1 : seq.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    have hEq : (singletonPartition (V := V)) = coarsePartition (V := V) := by
      rw [← hhd, ← hlast, List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne]
      congr 2; omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hcardEq := congrArg Finset.card hEq
    rw [card_singletonPartition, coarsePartition_eq_singleton, Finset.card_singleton] at hcardEq
    omega
  have hw01 : pairRadiusWidth seq[0].1 seq[1].2 1 ≤ k :=
    (mergeSeqRadiusWidth_le_iff_of_two_le hlen2).mp hwk 0 (by omega)
  have h0eq : seq[0].1 = singletonPartition := by
    rw [← List.head_eq_getElem_zero hne]; exact hhd
  obtain ⟨X, hXP, Y, hYP, hXY, hQ⟩ := hsteps 0 (by omega)
  rw [h0eq] at hXP hYP
  obtain ⟨x, rfl⟩ := mem_singletonPartition.mp hXP
  obtain ⟨y, rfl⟩ := mem_singletonPartition.mp hYP
  have hxy : x ≠ y := fun h ↦ hXY (congrArg _ h)
  let R := seq[1].2
  have hball_le : ∀ v : V, (metricBallFinset R v 1).card ≤ k := by
    intro v
    have hPR := pairRadiusWidth_le_iff.mp hw01 v
    rw [h0eq, card_partitionRestriction_eq_card_filter
      isFinsetPartition_singletonPartition.2.1] at hPR
    have hfilt : (singletonPartition.filter fun B : Finset V ↦
        (B ∩ metricBallFinset R v 1).Nonempty) =
        (metricBallFinset R v 1).image (fun u ↦ ({u} : Finset V)) := by
      ext B
      simp only [Finset.mem_filter, mem_singletonPartition, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, rfl⟩, ⟨w, hw'⟩⟩
        rw [Finset.mem_inter, Finset.mem_singleton] at hw'
        exact ⟨u, hw'.1 ▸ hw'.2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, rfl⟩, ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hu⟩⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ Finset.singleton_injective] at hPR
    exact hPR
  have hnbr_le : ∀ v : V, (Finset.univ.filter fun z : V ↦ R.Adj v z).card ≤ k - 1 := by
    intro v
    have hsub : (Finset.univ.filter fun z : V ↦ R.Adj v z) ⊆ (metricBallFinset R v 1).erase v := by
      intro z hz
      have hadj : R.Adj v z := (Finset.mem_filter.mp hz).2
      refine Finset.mem_erase.mpr ⟨hadj.ne', ?_⟩
      rw [mem_metricBallFinset]
      exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)
    calc (Finset.univ.filter fun z : V ↦ R.Adj v z).card
        ≤ ((metricBallFinset R v 1).erase v).card := Finset.card_le_card hsub
      _ = (metricBallFinset R v 1).card - 1 :=
          Finset.card_erase_of_mem (self_mem_metricBallFinset R v 1)
      _ ≤ k - 1 := Nat.sub_le_sub_right (hball_le v) 1
  refine ⟨x, y, hxy, ?_⟩
  have hdiff_sub : (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ (H.Adj x z ↔ ¬ H.Adj y z)) ⊆
      (Finset.univ.filter fun z : V ↦ R.Adj x z) ∪ (Finset.univ.filter fun z : V ↦ R.Adj y z) := by
    intro z hz
    obtain ⟨_, hzx, hzy, hdiff⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hneither
    push Not at hneither
    have hnotRx : ¬ R.Adj x z := hneither.1 (Finset.mem_univ z)
    have hnotRy : ¬ R.Adj y z := hneither.2 (Finset.mem_univ z)
    have hXYmem : ({x} : Finset V) ∪ {y} ∈ seq[1].1 := (hQ _).mpr (Or.inl rfl)
    obtain ⟨Pz, hPz, hzPz⟩ := Finset.mem_biUnion.mp
      ((hall seq[1] (List.getElem_mem (by omega))).1.2.2.symm ▸ Finset.mem_univ z)
    have hiff : H.Adj x z ↔ H.Adj y z :=
      (hall seq[1] (List.getElem_mem (by omega))).2
        ({x} ∪ {y}) hXYmem Pz hPz
        x (Finset.mem_union_left _ (Finset.mem_singleton_self x)) z hzPz
        y (Finset.mem_union_right _ (Finset.mem_singleton_self y)) z hzPz
        hzx.symm hzy.symm hnotRx hnotRy
    exact iff_not_self (hiff.symm.trans hdiff)
  calc (Finset.univ.filter fun z : V ↦ z ≠ x ∧ z ≠ y ∧ (H.Adj x z ↔ ¬ H.Adj y z)).card
      ≤ ((Finset.univ.filter fun z : V ↦ R.Adj x z) ∪
          (Finset.univ.filter fun z : V ↦ R.Adj y z)).card := Finset.card_le_card hdiff_sub
    _ ≤ (Finset.univ.filter fun z : V ↦ R.Adj x z).card +
        (Finset.univ.filter fun z : V ↦ R.Adj y z).card := Finset.card_union_le _ _
    _ ≤ (k - 1) + (k - 1) := Nat.add_le_add (hnbr_le x) (hnbr_le y)
    _ = 2 * (k - 1) := by omega

/-- Cardinality of a Hamming ball of radius `r` in `Fin m → Bool`. -/
private theorem card_hammingBall_le (m r : ℕ) (c : Fin m → Bool) :
    (Finset.univ.filter fun v : Fin m → Bool ↦
      (Finset.univ.filter fun j : Fin m ↦ v j ≠ c j).card ≤ r).card ≤
      ∑ s ∈ Finset.range (r + 1), m.choose s := by
  let S_diff (v : Fin m → Bool) : Finset (Fin m) := Finset.univ.filter fun j ↦ v j ≠ c j
  have hmaps : Set.MapsTo S_diff
      ((Finset.univ.filter fun v : Fin m → Bool ↦ (S_diff v).card ≤ r) : Set (Fin m → Bool))
      ((Finset.range (r + 1)).biUnion fun s ↦ (Finset.univ : Finset (Fin m)).powersetCard s) := by
    intro v hv
    have hle : (S_diff v).card ≤ r := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨(S_diff v).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have hinj : Set.InjOn S_diff
      ((Finset.univ.filter fun v : Fin m → Bool ↦ (S_diff v).card ≤ r) : Set (Fin m → Bool)) := by
    intro v₁ _ v₂ _ hEq
    funext j
    have hj : (v₁ j ≠ c j) ↔ (v₂ j ≠ c j) := by
      simpa [S_diff, Finset.mem_filter] using congrArg (fun S ↦ j ∈ S) hEq
    cases h1 : v₁ j <;> cases h2 : v₂ j <;> cases hc : c j <;> simp_all
  calc (Finset.univ.filter fun v : Fin m → Bool ↦ (S_diff v).card ≤ r).card
      ≤ ((Finset.range (r + 1)).biUnion fun s ↦
          (Finset.univ : Finset (Fin m)).powersetCard s).card :=
        Finset.card_le_card_of_injOn S_diff hmaps hinj
    _ ≤ ∑ s ∈ Finset.range (r + 1),
          ((Finset.univ : Finset (Fin m)).powersetCard s).card := Finset.card_biUnion_le
    _ = ∑ s ∈ Finset.range (r + 1), m.choose s := by simp

/-- Elementary polynomial-vs-exponential bound `(t + 1)^2 * 2^t ≤ 5 * 3^t` for all `t : ℕ`. -/
private theorem add_one_sq_mul_two_pow_le (t : ℕ) : (t + 1) ^ 2 * 2 ^ t ≤ 5 * 3 ^ t := by
  induction t with
  | zero => norm_num
  | succ n ih =>
    rcases n with _ | _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have hquad : 2 * (k + 6) ^ 2 ≤ 3 * (k + 5) ^ 2 := by
        have h1 : 2 * (k + 6) ^ 2 = 2 * k ^ 2 + 24 * k + 72 := by ring
        have h2 : 3 * (k + 5) ^ 2 = 3 * k ^ 2 + 30 * k + 75 := by ring
        omega
      have ih' : (k + 5) ^ 2 * 2 ^ (k + 4) ≤ 5 * 3 ^ (k + 4) := ih
      calc (k + 4 + 1 + 1) ^ 2 * 2 ^ (k + 4 + 1)
          = 2 * (k + 6) ^ 2 * 2 ^ (k + 4) := by ring
        _ ≤ 3 * (k + 5) ^ 2 * 2 ^ (k + 4) := Nat.mul_le_mul_right _ hquad
        _ = 3 * ((k + 5) ^ 2 * 2 ^ (k + 4)) := by ring
        _ ≤ 3 * (5 * 3 ^ (k + 4)) := Nat.mul_le_mul_left 3 ih'
        _ = 5 * 3 ^ (k + 4 + 1) := by ring

/-- Elementary numeric inequality for the Hamming-separation counting argument. -/
private theorem coding_count_lt_two_pow {m k : ℕ} (hk : 1 ≤ k) (hm : 30 * k ≤ m) :
    3 * m ^ 2 * (∑ s ∈ Finset.range (2 * k + 1), m.choose s) < 2 ^ m := by
  have hbinom : 3 ^ (m - 2 * k) * (∑ s ∈ Finset.range (2 * k + 1), m.choose s) ≤ 4 ^ m := by
    have hsum_eq : ∑ s ∈ Finset.range (m + 1), m.choose s * 3 ^ (m - s) = 4 ^ m := by
      have h := add_pow (1 : ℕ) 3 m
      rw [show (1 : ℕ) + 3 = 4 by norm_num] at h
      rw [h]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [mul_comm]
    rw [← hsum_eq, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (2 * k + 1), 3 ^ (m - 2 * k) * m.choose s
        ≤ ∑ s ∈ Finset.range (2 * k + 1), m.choose s * 3 ^ (m - s) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
            (by rw [Finset.mem_range] at hs; omega))
      _ ≤ ∑ s ∈ Finset.range (m + 1), m.choose s * 3 ^ (m - s) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hk_ineq : ∀ r : ℕ, 1 ≤ r → 13500 * r ^ 2 * (9 * 2 ^ 30) ^ r < (3 ^ 30) ^ r := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _
      cases r with
      | zero => norm_num
      | succ r' =>
        have hprev := ih (by omega)
        have hstep1 : (r' + 2) ^ 2 ≤ 4 * (r' + 1) ^ 2 := by
          have h1 : (r' + 2) ^ 2 = r' ^ 2 + 4 * r' + 4 := by ring
          have h2 : 4 * (r' + 1) ^ 2 = 4 * r' ^ 2 + 8 * r' + 4 := by ring
          omega
        have hstep2 : 4 * (9 * 2 ^ 30) ≤ 3 ^ 30 := by norm_num
        calc 13500 * (r' + 2) ^ 2 * (9 * 2 ^ 30) ^ (r' + 2)
            = 13500 * (r' + 2) ^ 2 * (9 * 2 ^ 30) ^ (r' + 1) * (9 * 2 ^ 30) := by ring
          _ ≤ 13500 * (4 * (r' + 1) ^ 2) * (9 * 2 ^ 30) ^ (r' + 1) * (9 * 2 ^ 30) := by
              gcongr
          _ = (13500 * (r' + 1) ^ 2 * (9 * 2 ^ 30) ^ (r' + 1)) * (4 * (9 * 2 ^ 30)) := by ring
          _ < (3 ^ 30) ^ (r' + 1) * (4 * (9 * 2 ^ 30)) :=
              Nat.mul_lt_mul_of_pos_right hprev (by norm_num)
          _ ≤ (3 ^ 30) ^ (r' + 1) * 3 ^ 30 := Nat.mul_le_mul_left _ hstep2
          _ = (3 ^ 30) ^ (r' + 2) := by ring
  obtain ⟨t, rfl⟩ : ∃ t, m = 30 * k + t := ⟨m - 30 * k, by omega⟩
  have hmul : 3 * (30 * k + t) ^ 2 * 9 ^ k * 2 ^ (30 * k + t) < 3 ^ (30 * k + t) := by
    have hm_le : 30 * k + t ≤ 30 * k * (t + 1) := by nlinarith
    have hsq : (30 * k + t) ^ 2 ≤ (30 * k) ^ 2 * (t + 1) ^ 2 := by
      calc (30 * k + t) ^ 2 ≤ (30 * k * (t + 1)) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = (30 * k) ^ 2 * (t + 1) ^ 2 := Nat.mul_pow _ _ 2
    have hpow_comb : 9 ^ k * 2 ^ (30 * k) = (9 * 2 ^ 30) ^ k := by
      rw [pow_mul, ← mul_pow]
    calc 3 * (30 * k + t) ^ 2 * 9 ^ k * 2 ^ (30 * k + t)
        ≤ 3 * ((30 * k) ^ 2 * (t + 1) ^ 2) * 9 ^ k * 2 ^ (30 * k + t) := by gcongr
      _ = 2700 * k ^ 2 * (9 ^ k * 2 ^ (30 * k)) * ((t + 1) ^ 2 * 2 ^ t) := by
          rw [pow_add]; ring
      _ = 2700 * k ^ 2 * (9 * 2 ^ 30) ^ k * ((t + 1) ^ 2 * 2 ^ t) := by rw [hpow_comb]
      _ ≤ 2700 * k ^ 2 * (9 * 2 ^ 30) ^ k * (5 * 3 ^ t) :=
          Nat.mul_le_mul_left _ (add_one_sq_mul_two_pow_le t)
      _ = 13500 * k ^ 2 * (9 * 2 ^ 30) ^ k * 3 ^ t := by ring
      _ < (3 ^ 30) ^ k * 3 ^ t :=
          Nat.mul_lt_mul_of_pos_right (hk_ineq k hk) (by positivity)
      _ = 3 ^ (30 * k + t) := by rw [pow_add, pow_mul]
  have hpow3 : 3 ^ (30 * k + t - 2 * k) * 9 ^ k = 3 ^ (30 * k + t) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have h4eq : 4 ^ (30 * k + t) = 2 ^ (30 * k + t) * 2 ^ (30 * k + t) := by
    rw [← mul_pow]; norm_num
  refine Nat.lt_of_mul_lt_mul_left (a := 3 ^ (30 * k + t - 2 * k)) ?_
  calc 3 ^ (30 * k + t - 2 * k) *
        (3 * (30 * k + t) ^ 2 * ∑ s ∈ Finset.range (2 * k + 1), (30 * k + t).choose s)
      = 3 * (30 * k + t) ^ 2 *
          (3 ^ (30 * k + t - 2 * k) * ∑ s ∈ Finset.range (2 * k + 1), (30 * k + t).choose s) := by
        ring
    _ ≤ 3 * (30 * k + t) ^ 2 * 4 ^ (30 * k + t) := Nat.mul_le_mul_left _ hbinom
    _ = 3 * (30 * k + t) ^ 2 * 2 ^ (30 * k + t) * 2 ^ (30 * k + t) := by rw [h4eq]; ring
    _ < 3 ^ (30 * k + t - 2 * k) * 2 ^ (30 * k + t) := by
        have hlt' : 3 * (30 * k + t) ^ 2 * 2 ^ (30 * k + t) < 3 ^ (30 * k + t - 2 * k) := by
          refine Nat.lt_of_mul_lt_mul_right (a := 9 ^ k) ?_
          rw [hpow3]
          calc 3 * (30 * k + t) ^ 2 * 2 ^ (30 * k + t) * 9 ^ k
              = 3 * (30 * k + t) ^ 2 * 9 ^ k * 2 ^ (30 * k + t) := by ring
            _ < 3 ^ (30 * k + t) := hmul
        exact Nat.mul_lt_mul_of_pos_right hlt' (by positivity)

/-- Existence of a Hamming-separated `m × m` Boolean matrix against `m` target rows. -/
private theorem exists_hamming_separated_matrix {m k : ℕ} (hk : 1 ≤ k) (hm : 30 * k ≤ m)
    (adjRow : Fin m → Fin m → Bool) :
    ∃ M : Fin m → Fin m → Bool,
      (∀ i u : Fin m, 2 * k < (Finset.univ.filter fun j : Fin m ↦ M i j ≠ adjRow u j).card) ∧
      (∀ i j : Fin m, i ≠ j →
        2 * k < (Finset.univ.filter fun c : Fin m ↦ M i c ≠ M j c).card) ∧
      (∀ a b : Fin m, a ≠ b →
        2 * k < (Finset.univ.filter fun i : Fin m ↦ M i a ≠ M i b).card) := by
  let hdist (x y : Fin m → Bool) : ℕ := (Finset.univ.filter fun j : Fin m ↦ x j ≠ y j).card
  let ball := ∑ s ∈ Finset.range (2 * k + 1), m.choose s
  let B1 (i u : Fin m) : Finset (Fin m → Fin m → Bool) :=
    Finset.univ.filter fun M ↦ hdist (M i) (adjRow u) ≤ 2 * k
  let B2 (i j : Fin m) : Finset (Fin m → Fin m → Bool) :=
    Finset.univ.filter fun M ↦ hdist (M i) (M j) ≤ 2 * k
  let B3 (a b : Fin m) : Finset (Fin m → Fin m → Bool) :=
    Finset.univ.filter fun M ↦ hdist (fun i ↦ M i a) (fun i ↦ M i b) ≤ 2 * k
  have hB1_card : ∀ i u : Fin m, (B1 i u).card ≤ ball * 2 ^ (m * (m - 1)) := by
    intro i u
    let S_row := Finset.univ.filter fun v : Fin m → Bool ↦ hdist v (adjRow u) ≤ 2 * k
    let restType := {r : Fin m // r ≠ i} → (Fin m → Bool)
    let split : (Fin m → Fin m → Bool) → (Fin m → Bool) × restType :=
      fun M ↦ (M i, fun r ↦ M r.1)
    have hmaps : Set.MapsTo split (B1 i u : Set _)
        ((S_row ×ˢ (Finset.univ : Finset restType) : Finset _) : Set _) := by
      intro M hM
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_coe.mp hM)).2⟩
    have hinj : Set.InjOn split (B1 i u : Set _) := by
      intro M₁ _ M₂ _ hEq
      have h1 : M₁ i = M₂ i := congrArg Prod.fst hEq
      have h2 : (fun r : {r : Fin m // r ≠ i} ↦ M₁ r.1) = fun r ↦ M₂ r.1 :=
        congrArg Prod.snd hEq
      funext r
      by_cases hr : r = i
      · exact hr ▸ h1
      · exact congrFun h2 ⟨r, hr⟩
    have hrest_card : Fintype.card restType = 2 ^ (m * (m - 1)) := by
      simp only [restType, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_unique]
      rw [← pow_mul]
    calc (B1 i u).card
        ≤ (S_row ×ˢ (Finset.univ : Finset restType)).card :=
          Finset.card_le_card_of_injOn split hmaps hinj
      _ = S_row.card * Fintype.card restType := by simp
      _ ≤ ball * 2 ^ (m * (m - 1)) := by
          rw [hrest_card]
          exact Nat.mul_le_mul_right _ (card_hammingBall_le m (2 * k) (adjRow u))
  have hB2_card : ∀ i j : Fin m, i ≠ j → (B2 i j).card ≤ ball * 2 ^ (m * (m - 1)) := by
    intro i j hij
    let S0 := Finset.univ.filter fun v : Fin m → Bool ↦ hdist v (fun _ ↦ false) ≤ 2 * k
    let restType := {r : Fin m // r ≠ i} → (Fin m → Bool)
    let split : (Fin m → Fin m → Bool) → (Fin m → Bool) × restType :=
      fun M ↦ (fun c ↦ xor (M i c) (M j c), fun r ↦ M r.1)
    have hmaps : Set.MapsTo split (B2 i j : Set _)
        ((S0 ×ˢ (Finset.univ : Finset restType) : Finset _) : Set _) := by
      intro M hM
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hle : hdist (M i) (M j) ≤ 2 * k := (Finset.mem_filter.mp (Finset.mem_coe.mp hM)).2
      have heq : (Finset.univ.filter fun c : Fin m ↦ xor (M i c) (M j c) ≠ false) =
          (Finset.univ.filter fun c : Fin m ↦ M i c ≠ M j c) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases M i c <;> cases M j c <;> decide
      change (Finset.univ.filter fun c : Fin m ↦ xor (M i c) (M j c) ≠ false).card ≤ 2 * k
      rw [heq]
      exact hle
    have hinj : Set.InjOn split (B2 i j : Set _) := by
      intro M₁ _ M₂ _ hEq
      have h1 : (fun c ↦ xor (M₁ i c) (M₁ j c)) = fun c ↦ xor (M₂ i c) (M₂ j c) :=
        congrArg Prod.fst hEq
      have h2 : (fun r : {r : Fin m // r ≠ i} ↦ M₁ r.1) = fun r ↦ M₂ r.1 :=
        congrArg Prod.snd hEq
      have hjEq : M₁ j = M₂ j := congrFun h2 ⟨j, hij.symm⟩
      funext r
      by_cases hr : r = i
      · subst hr
        funext c
        have hx := congrFun h1 c
        have hjc := congrFun hjEq c
        rw [hjc] at hx
        cases h1c : M₁ r c <;> cases h2c : M₂ r c <;> cases hj' : M₂ j c <;> simp_all
      · exact congrFun h2 ⟨r, hr⟩
    have hrest_card : Fintype.card restType = 2 ^ (m * (m - 1)) := by
      simp only [restType, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_unique]
      rw [← pow_mul]
    calc (B2 i j).card
        ≤ (S0 ×ˢ (Finset.univ : Finset restType)).card :=
          Finset.card_le_card_of_injOn split hmaps hinj
      _ = S0.card * Fintype.card restType := by simp
      _ ≤ ball * 2 ^ (m * (m - 1)) := by
          rw [hrest_card]
          exact Nat.mul_le_mul_right _ (card_hammingBall_le m (2 * k) (fun _ ↦ false))
  have hB3_card : ∀ a b : Fin m, a ≠ b → (B3 a b).card ≤ ball * 2 ^ (m * (m - 1)) := by
    intro a b hab
    let trans : (Fin m → Fin m → Bool) → (Fin m → Fin m → Bool) := fun M i j ↦ M j i
    have hmaps : Set.MapsTo trans (B3 a b : Set _) (B2 a b : Set _) := by
      intro M hM; simpa [B3, B2, trans] using hM
    have hinj : Set.InjOn trans (B3 a b : Set _) := by
      intro M₁ _ M₂ _ hEq; funext i j; exact congrFun (congrFun hEq j) i
    exact (Finset.card_le_card_of_injOn trans hmaps hinj).trans (hB2_card a b hab)
  let bad1 : Finset (Fin m → Fin m → Bool) :=
    (Finset.univ : Finset (Fin m × Fin m)).biUnion fun p ↦ B1 p.1 p.2
  let bad2 : Finset (Fin m → Fin m → Bool) :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 ≠ p.2).biUnion fun p ↦ B2 p.1 p.2
  let bad3 : Finset (Fin m → Fin m → Bool) :=
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 ≠ p.2).biUnion fun p ↦ B3 p.1 p.2
  let bad := bad1 ∪ (bad2 ∪ bad3)
  have hbad_lt : bad.card < (Finset.univ : Finset (Fin m → Fin m → Bool)).card := by
    have h1 : bad1.card ≤ m ^ 2 * (ball * 2 ^ (m * (m - 1))) := by
      calc bad1.card
          ≤ ∑ p : Fin m × Fin m, (B1 p.1 p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _p : Fin m × Fin m, (ball * 2 ^ (m * (m - 1))) :=
            Finset.sum_le_sum fun p _ ↦ hB1_card p.1 p.2
        _ = m ^ 2 * (ball * 2 ^ (m * (m - 1))) := by simp [pow_two]
    have h2 : bad2.card ≤ m ^ 2 * (ball * 2 ^ (m * (m - 1))) := by
      calc bad2.card
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 ≠ p.2),
              (B2 p.1 p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 ≠ p.2),
              (ball * 2 ^ (m * (m - 1))) :=
            Finset.sum_le_sum fun p hp ↦ hB2_card p.1 p.2 (Finset.mem_filter.mp hp).2
        _ ≤ ∑ _p : Fin m × Fin m, (ball * 2 ^ (m * (m - 1))) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = m ^ 2 * (ball * 2 ^ (m * (m - 1))) := by simp [pow_two]
    have h3 : bad3.card ≤ m ^ 2 * (ball * 2 ^ (m * (m - 1))) := by
      calc bad3.card
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 ≠ p.2),
              (B3 p.1 p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 ≠ p.2),
              (ball * 2 ^ (m * (m - 1))) :=
            Finset.sum_le_sum fun p hp ↦ hB3_card p.1 p.2 (Finset.mem_filter.mp hp).2
        _ ≤ ∑ _p : Fin m × Fin m, (ball * 2 ^ (m * (m - 1))) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = m ^ 2 * (ball * 2 ^ (m * (m - 1))) := by simp [pow_two]
    have huniv_card : (Finset.univ : Finset (Fin m → Fin m → Bool)).card =
        2 ^ m * 2 ^ (m * (m - 1)) := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul, ← pow_add]
      congr 1
      have : m = 1 + (m - 1) := by omega
      calc m * m = m * (1 + (m - 1)) := by rw [← this]
        _ = m + m * (m - 1) := by ring
    rw [huniv_card]
    calc bad.card
        ≤ bad1.card + (bad2.card + bad3.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 3 * m ^ 2 * ball * 2 ^ (m * (m - 1)) := by linarith
      _ < 2 ^ m * 2 ^ (m * (m - 1)) :=
          Nat.mul_lt_mul_of_pos_right (coding_count_lt_two_pow hk hm) (by positivity)
  have hex : ∃ M : Fin m → Fin m → Bool, M ∉ bad := by
    by_contra hall
    push Not at hall
    exact hbad_lt.not_ge (Finset.card_le_card fun M _ ↦ hall M)
  obtain ⟨M, hMnot⟩ := hex
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i u
    by_contra hle; push Not at hle
    exact hMnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨(i, u), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩))
  · intro i j hij
    by_contra hle; push Not at hle
    exact hMnot (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)))
  · intro a b hab
    by_contra hle; push Not at hle
    exact hMnot (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)))

/-- **Theorem 2.4** (`thm:vc_mw1`, `main.tex:351-353`):
for every finite graph `G`, `\VC(G) ≤ 30 · \mw_1(G) = O(\mw_1(G))`. -/
theorem vcDim_le_of_mergeWidth_one [Fintype V] (G : SimpleGraph V) :
    vcDim G ≤ 30 * mergeWidth G 1 := by
  classical
  by_cases hV : IsEmpty V
  · rw [vcDim_le_iff]
    intro A _
    have : A = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ hV.false x
    simp [this]
  have : Nonempty V := not_isEmpty_iff.mp hV
  let k := mergeWidth G 1
  have hk : 1 ≤ k := one_le_mergeWidth G 1
  rw [vcDim_le_iff]
  intro A hAshat
  by_contra hgt
  push Not at hgt
  let m := A.card
  have hm : 30 * k ≤ m := by omega
  let e : Fin m ≃ A := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let adjRow : Fin m → Fin m → Bool := fun u j ↦ decide (G.Adj (e u).1 (e j).1)
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_hamming_separated_matrix hk hm adjRow
  have hw_ex : ∀ i : Fin m, ∃ w : V, ∀ j : Fin m, G.Adj w (e j).1 ↔ M i j = true := by
    intro i
    let Si : Finset V := (Finset.univ.filter fun j : Fin m ↦ M i j = true).image fun j ↦ (e j).1
    have hSiA : Si ⊆ A := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      exact (e j).2
    obtain ⟨w, hw⟩ := isShattered_iff.mp hAshat Si hSiA
    refine ⟨w, fun j ↦ ?_⟩
    rw [hw (e j).1 (e j).2]
    constructor
    · intro hmem
      obtain ⟨j', hj', hEq⟩ := Finset.mem_image.mp hmem
      have hjj' : j' = j := e.injective (Subtype.ext hEq)
      exact hjj' ▸ (Finset.mem_filter.mp hj').2
    · intro htrue
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩, rfl⟩
  choose w hw using hw_ex
  have hw_not_A : ∀ i : Fin m, w i ∉ A := by
    intro i hwiA
    let u := e.symm ⟨w i, hwiA⟩
    have hEq : M i = adjRow u := by
      funext j
      have h1 : G.Adj (w i) (e j).1 ↔ M i j = true := hw i j
      have h2 : (e u).1 = w i := congrArg Subtype.val (e.apply_symm_apply ⟨w i, hwiA⟩)
      have h3 : G.Adj (e u).1 (e j).1 ↔ M i j = true := h2 ▸ h1
      dsimp only [adjRow]
      rcases Bool.eq_false_or_eq_true (M i j) with hMij | hMij
      · rw [hMij, eq_comm, decide_eq_true_iff]
        exact h3.mpr hMij
      · rw [hMij, eq_comm, decide_eq_false_iff_not]
        intro hadj; have := h3.mp hadj; simp [hMij] at this
    have h0 : (Finset.univ.filter fun j : Fin m ↦ M i j ≠ adjRow u j).card = 0 := by
      simp [hEq]
    have := hM1 i u
    omega
  have hw_inj : Function.Injective w := by
    intro i j hEq
    by_contra hij
    have hMeq : M i = M j := by
      funext c
      have h1 := hw i c
      have h2 := hw j c
      rw [hEq] at h1
      have hiff : M i c = true ↔ M j c = true := h1.symm.trans h2
      rcases Bool.eq_false_or_eq_true (M i c) with h1c | h1c <;>
        rcases Bool.eq_false_or_eq_true (M j c) with h2c | h2c <;> simp_all
    have h0 : (Finset.univ.filter fun c : Fin m ↦ M i c ≠ M j c).card = 0 := by
      simp [hMeq]
    have := hM2 i j hij
    omega
  let S : Finset V := A ∪ Finset.univ.image w
  have hScard : 2 ≤ Fintype.card (S : Set V) := by
    calc 2 ≤ A.card := by omega
      _ ≤ S.card := Finset.card_le_card Finset.subset_union_left
      _ = Fintype.card (S : Set V) := by simp
  have hmwH : mergeWidth (G.induce (S : Set V)) 1 ≤ k := mergeWidth_induce_le G (S : Set V) 1
  obtain ⟨x, y, hxy, htwins⟩ :=
    exists_near_twins_of_mergeWidth_one (H := G.induce (S : Set V)) hScard hmwH
  have hmemA : ∀ j : Fin m, (e j).1 ∈ S := fun j ↦ Finset.mem_union_left _ (e j).2
  have hmemW : ∀ i : Fin m, w i ∈ S :=
    fun i ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hcase_AW : ∀ (i u : Fin m) (x' y' : (S : Set V)),
      x'.1 = w i → y'.1 = (e u).1 → x' ≠ y' →
      2 * k ≤ (Finset.univ.filter fun z : (S : Set V) ↦
        z ≠ x' ∧ z ≠ y' ∧ ((G.induce (S : Set V)).Adj x' z ↔
          ¬ (G.induce (S : Set V)).Adj y' z)).card := by
    intro i u x' y' hx' hy' _
    let D0 := Finset.univ.filter fun j : Fin m ↦ M i j ≠ adjRow u j
    let D := D0.erase u
    have hDcard : 2 * k ≤ D.card := by
      have h1 : 2 * k < D0.card := hM1 i u
      have h2 : D0.card - 1 ≤ D.card := by
        by_cases hu : u ∈ D0
        · rw [show D = D0.erase u from rfl, Finset.card_erase_of_mem hu]
        · rw [show D = D0.erase u from rfl, Finset.erase_eq_of_notMem hu]
          exact Nat.sub_le _ _
      omega
    refine hDcard.trans (Finset.card_le_card_of_injOn
      (fun j : Fin m ↦ (⟨(e j).1, hmemA j⟩ : (S : Set V))) ?_ ?_)
    · intro j hj
      have hj' := Finset.mem_coe.mp hj
      have hju : j ≠ u := (Finset.mem_erase.mp hj').1
      have hneM : M i j ≠ adjRow u j := (Finset.mem_filter.mp (Finset.mem_erase.mp hj').2).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro hEq
        have hval : (e j).1 = w i := (congrArg Subtype.val hEq).trans hx'
        exact hw_not_A i (hval ▸ (e j).2)
      · intro hEq
        have hval : (e j).1 = (e u).1 := (congrArg Subtype.val hEq).trans hy'
        exact hju (e.injective (Subtype.ext hval))
      · simp only [SimpleGraph.induce_adj, hx', hy', hw i j]
        have hadj : G.Adj (e u).1 (e j).1 ↔ adjRow u j = true := by
          simp [adjRow]
        rw [hadj]
        rcases Bool.eq_false_or_eq_true (M i j) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (adjRow u j) with h2 | h2
        · exact absurd (h1.trans h2.symm) hneM
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (h1.trans h2.symm) hneM
    · intro j₁ _ j₂ _ hEq
      have hval : (e j₁).1 = (e j₂).1 := congrArg (fun p : (S : Set V) ↦ p.1) hEq
      exact e.injective (Subtype.ext hval)
  rcases Finset.mem_union.mp x.2 with hxA | hxW <;>
    rcases Finset.mem_union.mp y.2 with hyA | hyW
  · let a := e.symm ⟨x.1, hxA⟩
    let b := e.symm ⟨y.1, hyA⟩
    have hab : a ≠ b := fun h ↦ hxy (Subtype.ext (by
      have := congrArg (fun j ↦ (e j).1) h; simpa [a, b] using this))
    have hxa : (e a).1 = x.1 := by simp [a]
    have hyb : (e b).1 = y.1 := by simp [b]
    let D := Finset.univ.filter fun i : Fin m ↦ M i a ≠ M i b
    have hDgt : 2 * k < D.card := hM3 a b hab
    have hle : D.card ≤ (Finset.univ.filter fun z : (S : Set V) ↦
        z ≠ x ∧ z ≠ y ∧ ((G.induce (S : Set V)).Adj x z ↔
          ¬ (G.induce (S : Set V)).Adj y z)).card := by
      refine Finset.card_le_card_of_injOn
        (fun i : Fin m ↦ (⟨w i, hmemW i⟩ : (S : Set V))) ?_ ?_
      · intro i hi
        have hneM : M i a ≠ M i b := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro hEq
          have hval : w i = x.1 := congrArg Subtype.val hEq
          exact hw_not_A i (hval ▸ hxA)
        · intro hEq
          have hval : w i = y.1 := congrArg Subtype.val hEq
          exact hw_not_A i (hval ▸ hyA)
        · simp only [SimpleGraph.induce_adj]
          rw [← hxa, ← hyb, G.adj_comm (e a).1 (w i), G.adj_comm (e b).1 (w i), hw i a, hw i b]
          rcases Bool.eq_false_or_eq_true (M i a) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (M i b) with h2 | h2
          · exact absurd (h1.trans h2.symm) hneM
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd (h1.trans h2.symm) hneM
      · intro i₁ _ i₂ _ hEq
        have hval : w i₁ = w i₂ := congrArg Subtype.val hEq
        exact hw_inj hval
    omega
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hyW
    let u := e.symm ⟨x.1, hxA⟩
    have hge := hcase_AW i u y x hi.symm (by simp [u]) hxy.symm
    have hsymm : (Finset.univ.filter fun z : (S : Set V) ↦
        z ≠ y ∧ z ≠ x ∧ ((G.induce (S : Set V)).Adj y z ↔
          ¬ (G.induce (S : Set V)).Adj x z)) =
        (Finset.univ.filter fun z : (S : Set V) ↦
        z ≠ x ∧ z ≠ y ∧ ((G.induce (S : Set V)).Adj x z ↔
          ¬ (G.induce (S : Set V)).Adj y z)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hsymm] at hge
    omega
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxW
    let u := e.symm ⟨y.1, hyA⟩
    have hge := hcase_AW i u x y hi.symm (by simp [u]) hxy
    omega
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxW
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hyW
    have hij : i ≠ j := fun h ↦ hxy (Subtype.ext (by rw [← hi, ← hj, h]))
    let D := Finset.univ.filter fun c : Fin m ↦ M i c ≠ M j c
    have hDgt : 2 * k < D.card := hM2 i j hij
    have hle : D.card ≤ (Finset.univ.filter fun z : (S : Set V) ↦
        z ≠ x ∧ z ≠ y ∧ ((G.induce (S : Set V)).Adj x z ↔
          ¬ (G.induce (S : Set V)).Adj y z)).card := by
      refine Finset.card_le_card_of_injOn
        (fun c : Fin m ↦ (⟨(e c).1, hmemA c⟩ : (S : Set V))) ?_ ?_
      · intro c hc
        have hneM : M i c ≠ M j c := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro hEq
          have hval : (e c).1 = w i := (congrArg Subtype.val hEq).trans hi.symm
          exact hw_not_A i (hval ▸ (e c).2)
        · intro hEq
          have hval : (e c).1 = w j := (congrArg Subtype.val hEq).trans hj.symm
          exact hw_not_A j (hval ▸ (e c).2)
        · simp only [SimpleGraph.induce_adj, ← hi, ← hj, hw i c, hw j c]
          rcases Bool.eq_false_or_eq_true (M i c) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (M j c) with h2 | h2
          · exact absurd (h1.trans h2.symm) hneM
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd (h1.trans h2.symm) hneM
      · intro c₁ _ c₂ _ hEq
        have hval : (e c₁).1 = (e c₂).1 := congrArg (fun p : (S : Set V) ↦ p.1) hEq
        exact e.injective (Subtype.ext hval)
    omega

end VCMergeWidth

/-! ### 2. Duality from VC-Dimension (Theorem 2.5, `main.tex:364-366`) -/

section DualityFromVC

variable {V : Type*}

/-- Numeric bound `vcSampleSize d (1/2) (1/2) ≤ 80 * d + 40`. -/
private theorem vcSampleSize_half_le (d : ℕ) :
    Cslib.MachineLearning.PACLearning.vcSampleSize d (1 / 2) (1 / 2) ≤ (80 * d + 40 : ℕ) := by
  rw [Cslib.MachineLearning.PACLearning.vcSampleSize]
  have hlog96 : Real.log (48 / (1 / 2 : ℝ)) ≤ 5 := by
    rw [show (48 : ℝ) / (1 / 2) = 96 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog8 : Real.log (4 / (1 / 2 : ℝ)) ≤ 2.5 := by
    rw [show (4 : ℝ) / (1 / 2) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast
  nlinarith

/-- Any concept class of VC-dimension `≤ d` on a finite type `Z` admits a `(1/2)`-hitting set of
size at most `80 * d + 40` under any probability distribution `p` on `Z`. -/
private theorem exists_half_net_of_vcDim {Z : Type*} [Fintype Z]
    (C : Cslib.MachineLearning.PACLearning.ConceptClass Z Bool) (d : ℕ)
    (hC : ∀ W : Finset Z, Cslib.MachineLearning.PACLearning.SetShatters C (W : Set Z) →
      W.card ≤ d)
    (p : Z → ℝ) (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z : Z, p z = 1) :
    ∃ S : Finset Z, S.card ≤ 80 * d + 40 ∧
      ∀ g ∈ C, (1 / 2 : ℝ) ≤ ∑ z ∈ Finset.univ.filter (fun z ↦ g z = true), p z →
        ∃ s ∈ S, g s = true := by
  classical
  let _ : MeasurableSpace Z := ⊤
  have : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let q : PMF Z := PMF.ofFintype (fun z ↦ ENNReal.ofReal (p z))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp0 z), hp1, ENNReal.ofReal_one])
  let μ : MeasureTheory.Measure Z := q.toMeasure
  have : MeasureTheory.IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure q
  let m := 80 * d + 40
  have hfail := Cslib.MachineLearning.PACLearning.measure_pi_not_isEpsNet_le_of_vcSampleSize_le
    μ hC (ε := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vcSampleSize_half_le d)
  have hex : ∃ S : Fin m → Z, Cslib.MachineLearning.PACLearning.IsEpsNet μ C (1 / 2) S := by
    by_contra hnot
    push Not at hnot
    have huniv : {S : Fin m → Z | ¬ Cslib.MachineLearning.PACLearning.IsEpsNet μ C (1 / 2) S} =
        Set.univ := Set.eq_univ_of_forall hnot
    rw [huniv, MeasureTheory.measure_univ] at hfail
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact hlt.not_ge hfail
  obtain ⟨S, hS⟩ := hex
  refine ⟨Finset.univ.image S, ?_, ?_⟩
  · calc (Finset.univ.image S).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  · intro g hg hsum
    have hmeas : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {z : Z | g z = true} := by
      rw [PMF.toMeasure_apply_fintype q {z : Z | g z = true}]
      have hset : ∑ z ∈ Finset.univ.filter (fun z ↦ g z = true), ENNReal.ofReal (p z) =
          ∑ z : Z, Set.indicator {z : Z | g z = true} (fun z ↦ q z) z := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hgz : g z = true <;> simp [q, Set.indicator, hgz]
      rw [← hset, ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp0 z)]
      exact ENNReal.ofReal_le_ofReal hsum
    obtain ⟨i, hi⟩ := hS g hg hmeas
    exact ⟨S i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-- **Theorem 2.5** (`thm:dual_vc`, `main.tex:364-366`):
every finite graph `G` has duality of order `80 · \VC(G) + 40 = O(\VC(G) + 1)`. -/
theorem hasDualityOrder_of_vcDim [Fintype V] (G : SimpleGraph V) :
    HasDualityOrder G (80 * vcDim G + 40) := by
  classical
  intro X Y
  by_cases hY : Y = ∅
  · subst hY
    exact ⟨∅, by simp, Or.inl ⟨Finset.empty_subset X, by simp⟩⟩
  by_cases hX : X = ∅
  · subst hX
    exact ⟨∅, by simp, Or.inr ⟨Finset.empty_subset Y, by simp⟩⟩
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
  have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY
  let M : Matrix X Y ℝ := fun x y ↦ (if G.Adj x.1 y.1 then 1 else 0) + 1
  have hM1 : ∀ x y, (1 : ℝ) ≤ M x y := fun x y ↦ by dsimp [M]; split_ifs <;> norm_num
  have hM2 : ∀ x y, M x y ≤ 2 := fun x y ↦ by dsimp [M]; split_ifs <;> norm_num
  have hP : ∃ q : Y → ℝ, 0 ≤ q ∧ M *ᵥ q ≤ fun _ ↦ 1 := ⟨0, le_rfl, fun x ↦ by simp⟩
  have hD : ∃ p : X → ℝ, 0 ≤ p ∧ (fun _ : Y ↦ (1 : ℝ)) ≤ p ᵥ* M := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun y ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, one_mul]
    obtain ⟨x₀, hx₀⟩ := hXne
    calc (1 : ℝ) ≤ M ⟨x₀, hx₀⟩ y := hM1 ⟨x₀, hx₀⟩ y
      _ ≤ ∑ x : X, M x y :=
          Finset.single_le_sum (f := fun x : X ↦ M x y)
            (fun x _ ↦ by linarith [hM1 x y]) (Finset.mem_univ (⟨x₀, hx₀⟩ : X))
  obtain ⟨v, ⟨⟨q, ⟨hq0, hMq⟩, hqv⟩, hPmax⟩, ⟨⟨p, ⟨hp0, hpM⟩, hpv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg M (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      hP hD
  have hv_pos : 0 < v := by
    have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast Finset.card_pos.mpr hYne
    let q₀ : Y → ℝ := fun _ ↦ 1 / (2 * (Y.card : ℝ))
    have hq₀0 : 0 ≤ q₀ := fun _ ↦ by positivity
    have hMq₀ : M *ᵥ q₀ ≤ fun _ ↦ 1 := by
      intro x
      simp only [Matrix.mulVec, dotProduct, q₀]
      calc ∑ y : Y, M x y * (1 / (2 * (Y.card : ℝ)))
          ≤ ∑ _y : Y, 2 * (1 / (2 * (Y.card : ℝ))) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hM2 x y) (by positivity)
        _ = (Y.card : ℝ) * (2 * (1 / (2 * (Y.card : ℝ)))) := by simp
        _ = 1 := by field_simp
    have hv_ge : (fun _ : Y ↦ (1 : ℝ)) ⬝ᵥ q₀ ≤ v := hPmax ⟨q₀, ⟨hq₀0, hMq₀⟩, rfl⟩
    have hval : (fun _ : Y ↦ (1 : ℝ)) ⬝ᵥ q₀ = 1 / 2 := by
      simp only [dotProduct, one_mul, q₀, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul]
      field_simp
    linarith
  have hsum_p : ∑ x : X, p x = v := by simpa [dotProduct] using hpv
  have hsum_q : ∑ y : Y, q y = v := by simpa [dotProduct] using hqv
  by_cases hcase : (3 / 2 : ℝ) ≤ 1 / v
  · let pHat : X → ℝ := fun x ↦ p x / v
    have hpHat0 : ∀ x, 0 ≤ pHat x := fun x ↦ div_nonneg (hp0 x) hv_pos.le
    have hpHat1 : ∑ x : X, pHat x = 1 := by
      simp only [pHat, ← Finset.sum_div, hsum_p, div_self hv_pos.ne']
    let C : Cslib.MachineLearning.PACLearning.ConceptClass X Bool :=
      {c | ∃ y : Y, ∀ x : X, c x = decide (G.Adj x.1 y.1)}
    have hCvc : ∀ W : Finset X, Cslib.MachineLearning.PACLearning.SetShatters C (W : Set X) →
        W.card ≤ vcDim G := by
      intro W hW
      let W' : Finset V := W.image Subtype.val
      have hW'shat : IsShattered G W' := by
        rw [isShattered_iff]
        intro S hSW'
        let SW : Set X := {x : X | x ∈ W ∧ x.1 ∈ S}
        have hSWsub : SW ⊆ (W : Set X) := fun _ hx ↦ hx.1
        obtain ⟨c, ⟨y, hy⟩, hc⟩ := hW SW hSWsub
        refine ⟨y.1, fun a ha ↦ ?_⟩
        obtain ⟨x, hxW, rfl⟩ := Finset.mem_image.mp ha
        have hmem : x ∈ c ⁻¹' {true} ∩ (W : Set X) ↔ x ∈ SW := by rw [hc]
        simpa [hy x, hxW, SW, G.adj_comm] using hmem
      have hcardEq : W'.card = W.card := Finset.card_image_of_injective W Subtype.val_injective
      exact hcardEq ▸ hW'shat.card_le_vcDim
    obtain ⟨SX, hSXcard, hSXhit⟩ := exists_half_net_of_vcDim C (vcDim G) hCvc pHat hpHat0 hpHat1
    refine ⟨SX.image Subtype.val, Finset.card_image_le.trans hSXcard, Or.inl ⟨?_, ?_⟩⟩
    · intro a ha; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; exact x.2
    · intro y hyY
      let y' : Y := ⟨y, hyY⟩
      have hge : (1 / 2 : ℝ) ≤
          ∑ x ∈ Finset.univ.filter (fun x : X ↦ decide (G.Adj x.1 y'.1) = true), pHat x := by
        have h1 : 1 ≤ (p ᵥ* M) y' := hpM y'
        have h2 : 1 / v ≤ ∑ x : X, pHat x * M x y' := by
          have : (p ᵥ* M) y' / v = ∑ x : X, pHat x * M x y' := by
            simp only [Matrix.vecMul, dotProduct, pHat, Finset.sum_div, div_mul_eq_mul_div]
          rw [← this]
          exact div_le_div_of_nonneg_right h1 hv_pos.le
        have h3 : ∑ x : X, pHat x * M x y' =
            (∑ x ∈ Finset.univ.filter (fun x : X ↦ decide (G.Adj x.1 y'.1) = true), pHat x) +
              ∑ x : X, pHat x := by
          have hsplit : ∀ x : X, pHat x * M x y' =
              (if decide (G.Adj x.1 y'.1) = true then pHat x else 0) + pHat x := by
            intro x; dsimp [M]; by_cases hadj : G.Adj x.1 y'.1 <;> simp [hadj]; ring
          simp only [hsplit, Finset.sum_add_distrib, Finset.sum_filter]
        rw [h3, hpHat1] at h2
        linarith
      obtain ⟨s, hsSX, hsadj⟩ := hSXhit (fun x ↦ decide (G.Adj x.1 y'.1)) ⟨y', fun _ ↦ rfl⟩ hge
      exact ⟨s.1, Finset.mem_image.mpr ⟨s, hsSX, rfl⟩, of_decide_eq_true hsadj⟩
  · push Not at hcase
    let qHat : Y → ℝ := fun y ↦ q y / v
    have hqHat0 : ∀ y, 0 ≤ qHat y := fun y ↦ div_nonneg (hq0 y) hv_pos.le
    have hqHat1 : ∑ y : Y, qHat y = 1 := by
      simp only [qHat, ← Finset.sum_div, hsum_q, div_self hv_pos.ne']
    let C : Cslib.MachineLearning.PACLearning.ConceptClass Y Bool :=
      {c | ∃ x : X, ∀ y : Y, c y = decide (¬ G.Adj x.1 y.1)}
    have hCvc : ∀ W : Finset Y, Cslib.MachineLearning.PACLearning.SetShatters C (W : Set Y) →
        W.card ≤ vcDim G := by
      intro W hW
      let W' : Finset V := W.image Subtype.val
      have hW'shat : IsShattered G W' := by
        rw [isShattered_iff]
        intro S hSW'
        let SW : Set Y := {y : Y | y ∈ W ∧ y.1 ∉ S}
        have hSWsub : SW ⊆ (W : Set Y) := fun _ hy ↦ hy.1
        obtain ⟨c, ⟨x, hx⟩, hc⟩ := hW SW hSWsub
        refine ⟨x.1, fun a ha ↦ ?_⟩
        obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp ha
        have hmem : y ∈ c ⁻¹' {true} ∩ (W : Set Y) ↔ y ∈ SW := by rw [hc]
        have hiff : ¬ G.Adj x.1 y.1 ↔ y.1 ∉ S := by
          simpa [hx y, hyW, SW] using hmem
        exact not_iff_not.mp hiff
      have hcardEq : W'.card = W.card := Finset.card_image_of_injective W Subtype.val_injective
      exact hcardEq ▸ hW'shat.card_le_vcDim
    obtain ⟨SY, hSYcard, hSYhit⟩ := exists_half_net_of_vcDim C (vcDim G) hCvc qHat hqHat0 hqHat1
    refine ⟨SY.image Subtype.val, Finset.card_image_le.trans hSYcard, Or.inr ⟨?_, ?_⟩⟩
    · intro a ha; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha; exact y.2
    · intro x hxX
      let x' : X := ⟨x, hxX⟩
      have hge : (1 / 2 : ℝ) ≤
          ∑ y ∈ Finset.univ.filter (fun y : Y ↦ decide (¬ G.Adj x'.1 y.1) = true), qHat y := by
        have h1 : (M *ᵥ q) x' ≤ 1 := hMq x'
        have h2 : ∑ y : Y, M x' y * qHat y ≤ 1 / v := by
          have : (M *ᵥ q) x' / v = ∑ y : Y, M x' y * qHat y := by
            simp only [Matrix.mulVec, dotProduct, qHat, Finset.sum_div, mul_div_assoc]
          rw [← this]
          exact div_le_div_of_nonneg_right h1 hv_pos.le
        have h3 : ∑ y : Y, M x' y * qHat y +
            (∑ y ∈ Finset.univ.filter (fun y : Y ↦ decide (¬ G.Adj x'.1 y.1) = true), qHat y) =
            2 * ∑ y : Y, qHat y := by
          have hsplit : ∀ y : Y, M x' y * qHat y +
              (if decide (¬ G.Adj x'.1 y.1) = true then qHat y else 0) = 2 * qHat y := by
            intro y; dsimp [M]
            by_cases hadj : G.Adj x'.1 y.1
            · simp only [hadj, ↓reduceIte, not_true_eq_false, decide_false, Bool.false_eq_true]
              ring
            · simp only [hadj, ↓reduceIte, not_false_eq_true, decide_true]
              ring
          rw [Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ hsplit y
        rw [hqHat1] at h3
        linarith
      obtain ⟨s, hsSY, hsnadj⟩ :=
        hSYhit (fun y ↦ decide (¬ G.Adj x'.1 y.1)) ⟨x', fun _ ↦ rfl⟩ hge
      exact ⟨s.1, Finset.mem_image.mpr ⟨s, hsSY, rfl⟩, of_decide_eq_true hsnadj⟩

/-- Combined linear duality bound in terms of radius-1 merge-width (`main.tex:363`). -/
theorem hasDualityOrder_of_mergeWidth_one [Finite V] (G : SimpleGraph V) :
    HasDualityOrder G (2400 * mergeWidth G 1 + 40) := by
  have := Fintype.ofFinite V
  exact (hasDualityOrder_of_vcDim G).mono (by have := vcDim_le_of_mergeWidth_one G; omega)

end DualityFromVC

end Papers.arxiv_2606_31369
