module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.OracleModel
public import Papers.arxiv_2608_19158.QuantumRestrictions
public import Papers.arxiv_2608_19158.Regularity

import Cslib.Probability.PMF
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators

/-!
# Slot-Summed Query Weights and Robust Regularity for Parallel Quantum Algorithms

This module defines the slot-summed query weight
`W̃_i(A, x) = ∑_{r, j} Pr[slot j at round r queries i]` for `d`-round `t`-parallel quantum query
algorithms, which coincides identically with `A.totalIndexWeight x i` for sequential algorithms
(`t = 1`), upper-bounds `A.totalIndexWeight x i` for all `t ≥ 1`, sums to at most `d * t`,
decomposes into a sum of `d * t` single-slot acceptance probabilities (for `claim:approx_set_sum`
and `claim:QNC-regularity`), and satisfies the exact progress identity and robust regularity lemma
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.ParallelQuantumAlg.slotRoundIndexWeight`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.slotTotalIndexWeight`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.restrictSlotWeight`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.restrictTotalSlotWeight`

## Main results

* `Papers.arxiv_2608_19158.ParallelQuantumAlg.totalIndexWeight_le_slotTotalIndexWeight`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.totalIndexWeight_eq_slotTotalIndexWeight_of_one`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.isRegular_of_restrictSlotWeight_le`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.slot_regularity_progress`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.robust_slot_regularity_lemma`
-/

public section

open scoped BigOperators ENNReal
open Finset Cslib Cslib.Probability

namespace Papers.arxiv_2608_19158

/-- Slot-summed query weight `W̃_i(A, x) = ∑_{r, j} Pr[slot j at round r queries i]` of a
`d`-round `t`-parallel quantum query algorithm `A`. For sequential algorithms (`t = 1`), this
equals `A.totalIndexWeight x i` identically; for general `t ≥ 1`, it upper-bounds
`A.totalIndexWeight x i`, sums to at most `d * t`, and satisfies the same progress and robust
regularity bounds while decomposing as a direct sum of `d * t` single-slot acceptance
probabilities. -/
noncomputable def ParallelQuantumAlg.slotRoundIndexWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (r : Fin d) (j : Fin t) (x : Fin N → Bool) (i : Fin N) : ℝ :=
  ∑ p : QueryTuple N t × W,
    if (p.1 j).1 = some i then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0

/-- Total slot-summed query weight `W̃_i(A, x)` across all rounds `r` and parallel slots `j`. -/
noncomputable def ParallelQuantumAlg.slotTotalIndexWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (i : Fin N) : ℝ :=
  ∑ r : Fin d, ∑ j : Fin t, A.slotRoundIndexWeight r j x i

/-- Unfolding lemma for `ParallelQuantumAlg.slotTotalIndexWeight`. -/
lemma ParallelQuantumAlg.slotTotalIndexWeight_eq {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (i : Fin N) :
    A.slotTotalIndexWeight x i = ∑ r : Fin d, ∑ j : Fin t, A.slotRoundIndexWeight r j x i := by
  rfl

/-- Expected slot-summed query weight of `A|_π` on coordinate `i` under a uniform input: zero on
restricted coordinates, and `𝔼_x[W̃_i(A, restrictInput π x)]` on unrestricted coordinates. -/
noncomputable def ParallelQuantumAlg.restrictSlotWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (i : Fin N) : ℝ :=
  if (π i).isSome then 0 else 𝔼 x : Fin N → Bool, A.slotTotalIndexWeight (restrictInput π x) i

/-- Unfolding lemma for `ParallelQuantumAlg.restrictSlotWeight`. -/
lemma ParallelQuantumAlg.restrictSlotWeight_eq {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (i : Fin N) :
    A.restrictSlotWeight π i =
      if (π i).isSome then 0
      else 𝔼 x : Fin N → Bool, A.slotTotalIndexWeight (restrictInput π x) i := by
  rfl

/-- Total expected slot-summed query weight of `A|_π`. -/
noncomputable def ParallelQuantumAlg.restrictTotalSlotWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) : ℝ :=
  ∑ i : Fin N, A.restrictSlotWeight π i

lemma ParallelQuantumAlg.slotRoundIndexWeight_nonneg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (r : Fin d) (j : Fin t) (x : Fin N → Bool) (i : Fin N) :
    0 ≤ A.slotRoundIndexWeight r j x i :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

lemma ParallelQuantumAlg.slotTotalIndexWeight_nonneg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (i : Fin N) :
    0 ≤ A.slotTotalIndexWeight x i :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ A.slotRoundIndexWeight_nonneg _ _ _ _

lemma ParallelQuantumAlg.restrictSlotWeight_nonneg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (i : Fin N) :
    0 ≤ A.restrictSlotWeight π i := by
  unfold restrictSlotWeight
  split_ifs
  · exact le_rfl
  · exact Finset.expect_nonneg fun x _ ↦ A.slotTotalIndexWeight_nonneg _ _

lemma ParallelQuantumAlg.sum_slotRoundIndexWeight_le_one {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (r : Fin d) (j : Fin t) (x : Fin N → Bool) :
    ∑ i : Fin N, A.slotRoundIndexWeight r j x i ≤ 1 := by
  unfold slotRoundIndexWeight
  rw [Finset.sum_comm]
  have hle : ∑ p : QueryTuple N t × W,
      ∑ i : Fin N, (if (p.1 j).1 = some i then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0) ≤
      ∑ p : QueryTuple N t × W, ‖(A.preQueryState x r).ofLp p‖ ^ 2 := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    cases h : (p.1 j).1 with
    | none => simp
    | some i₀ =>
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hle.trans_eq (by rw [← EuclideanSpace.norm_sq_eq, A.norm_preQueryState, one_pow])

lemma ParallelQuantumAlg.sum_slotTotalIndexWeight_le {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) :
    ∑ i : Fin N, A.slotTotalIndexWeight x i ≤ (d : ℝ) * (t : ℝ) := by
  unfold slotTotalIndexWeight
  rw [Finset.sum_comm]
  calc ∑ r : Fin d, ∑ i : Fin N, ∑ j : Fin t, A.slotRoundIndexWeight r j x i
      = ∑ r : Fin d, ∑ j : Fin t, ∑ i : Fin N, A.slotRoundIndexWeight r j x i := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ ≤ ∑ _r : Fin d, ∑ _j : Fin t, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦
          A.sum_slotRoundIndexWeight_le_one r j x
    _ = (d : ℝ) * (t : ℝ) := by simp

lemma ParallelQuantumAlg.restrictTotalSlotWeight_le {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) :
    A.restrictTotalSlotWeight π ≤ (d : ℝ) * (t : ℝ) := by
  unfold restrictTotalSlotWeight restrictSlotWeight
  have h1 : ∑ i : Fin N, (if (π i).isSome then (0 : ℝ) else
      𝔼 x : Fin N → Bool, A.slotTotalIndexWeight (restrictInput π x) i) ≤
      ∑ i : Fin N, 𝔼 x : Fin N → Bool, A.slotTotalIndexWeight (restrictInput π x) i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact Finset.expect_nonneg fun x _ ↦ A.slotTotalIndexWeight_nonneg _ _
    · exact le_rfl
  calc _ ≤ ∑ i : Fin N, 𝔼 x : Fin N → Bool, A.slotTotalIndexWeight (restrictInput π x) i := h1
    _ = 𝔼 x : Fin N → Bool, ∑ i : Fin N, A.slotTotalIndexWeight (restrictInput π x) i := by
        simp_rw [Finset.expect_eq_sum_div_card]
        rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ 𝔼 _x : Fin N → Bool, ((d : ℝ) * (t : ℝ)) :=
        Finset.expect_le_expect fun x _ ↦ A.sum_slotTotalIndexWeight_le _
    _ = (d : ℝ) * (t : ℝ) := by simp

lemma ParallelQuantumAlg.totalIndexWeight_le_slotTotalIndexWeight {N t d : ℕ} {W : Type*}
    [Fintype W] (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool) (i : Fin N) :
    A.totalIndexWeight x i ≤ A.slotTotalIndexWeight x i := by
  rw [A.totalIndexWeight_eq_sum]
  unfold slotTotalIndexWeight
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [roundIndexWeight_eq_sum]
  unfold slotRoundIndexWeight
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hi : i ∈ queriedSet p.1
  · simp only [hi, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := mem_queriedSet.mp hi
    calc ‖(A.preQueryState x r).ofLp p‖ ^ 2
        = (if (p.1 j₀).1 = some i then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0) := by simp [hj₀]
      _ ≤ ∑ j : Fin t, if (p.1 j).1 = some i then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0 :=
          Finset.single_le_sum
            (f := fun j : Fin t ↦
              if (p.1 j).1 = some i then ‖(A.preQueryState x r).ofLp p‖ ^ 2 else 0)
            (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity

lemma ParallelQuantumAlg.expect_restrictAlg_totalIndexWeight_le_restrictSlotWeight
    {N t d : ℕ} {W : Type*} [Fintype W] (A : ParallelQuantumAlg N t d W) (π : Restriction N)
    (i : Fin N) :
    𝔼 x : Fin N → Bool, (A.restrictAlg π).totalIndexWeight x i ≤ A.restrictSlotWeight π i := by
  unfold restrictSlotWeight
  simp_rw [A.restrictAlg_totalIndexWeight]
  split_ifs
  · simp
  · exact Finset.expect_le_expect fun x _ ↦ A.totalIndexWeight_le_slotTotalIndexWeight _ _

lemma ParallelQuantumAlg.isRegular_of_restrictSlotWeight_le {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) {η : ℝ}
    (h : ∀ i : Fin N, A.restrictSlotWeight π i ≤ η) :
    (A.restrictAlg π).IsRegular η := by
  rw [ParallelQuantumAlg.isRegular_iff]
  intro i
  exact (A.expect_restrictAlg_totalIndexWeight_le_restrictSlotWeight π i).trans (h i)

lemma ParallelQuantumAlg.totalIndexWeight_eq_slotTotalIndexWeight_of_one {N d : ℕ} {W : Type*}
    [Fintype W] (A : ParallelQuantumAlg N 1 d W) (x : Fin N → Bool) (i : Fin N) :
    A.totalIndexWeight x i = A.slotTotalIndexWeight x i := by
  rw [A.totalIndexWeight_eq_sum]
  unfold slotTotalIndexWeight
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [roundIndexWeight_eq_sum]
  unfold slotRoundIndexWeight
  rw [Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hiff : i ∈ queriedSet p.1 ↔ (p.1 0).1 = some i := by
    rw [mem_queriedSet]
    exact ⟨fun ⟨j, hj⟩ ↦ by rwa [Subsingleton.elim j 0] at hj, fun h ↦ ⟨0, h⟩⟩
  simp only [hiff]

private lemma restrictInput_update_eq {N : ℕ} (π : Restriction N) (i : Fin N) (b : Bool)
    (x : Fin N → Bool) :
    restrictInput (Function.update π i (some b)) x = Function.update (restrictInput π x) i b := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact restrictInput_eq_of_some (b := b) (by simp)
  · rw [Function.update_of_ne hj]
    cases hπ : π j with
    | none =>
      rw [restrictInput_eq_of_none (by simp [hj, hπ]), restrictInput_eq_of_none hπ]
    | some c =>
      rw [restrictInput_eq_of_some (b := c) (by simp [hj, hπ]),
        restrictInput_eq_of_some (b := c) hπ]

private lemma expect_restrictInput_split {N : ℕ} (π : Restriction N) {i : Fin N} (hi : π i = none)
    (F : (Fin N → Bool) → ℝ) :
    (𝔼 x : Fin N → Bool, F (restrictInput (Function.update π i (some false)) x) +
      𝔼 x : Fin N → Bool, F (restrictInput (Function.update π i (some true)) x)) / 2 =
    𝔼 x : Fin N → Bool, F (restrictInput π x) := by
  simp_rw [restrictInput_update_eq]
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card, Finset.card_univ]
  have hsum : (∑ x : Fin N → Bool, F (Function.update (restrictInput π x) i false)) +
      (∑ x : Fin N → Bool, F (Function.update (restrictInput π x) i true)) =
      2 * ∑ x : Fin N → Bool, F (restrictInput π x) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin N → Bool ↦ x i = false) (fun x ↦ F (restrictInput π x))).symm
    have hbij : ∀ (b : Bool),
        ∑ x : Fin N → Bool, F (Function.update (restrictInput π x) i b) =
        2 * ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x i = b), F (restrictInput π x) := by
      intro b
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N → Bool ↦ x i = b)]
      have hsame : ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x i = b),
          F (Function.update (restrictInput π x) i b) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x i = b), F (restrictInput π x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxb : x i = b := (Finset.mem_filter.mp hx).2
        have hri : restrictInput π x i = b := (restrictInput_eq_of_none hi).trans hxb
        rw [← hri, Function.update_eq_self]
      have hflip : ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ ¬ x i = b),
          F (Function.update (restrictInput π x) i b) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x i = b), F (restrictInput π x) := by
        refine Finset.sum_nbij (fun x ↦ Function.update x i b) ?_ ?_ ?_ ?_
        · intro x _; simp
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1' : x₁ i = !b := by
            have := (Finset.mem_filter.mp hx₁).2; cases hb : b <;> cases hx : x₁ i <;> simp_all
          have h2' : x₂ i = !b := by
            have := (Finset.mem_filter.mp hx₂).2; cases hb : b <;> cases hx : x₂ i <;> simp_all
          ext j
          by_cases hj : j = i
          · subst hj; rw [h1', h2']
          · have := congrFun heq j; simpa [hj] using this
        · intro y hy
          refine ⟨Function.update y i (!b), ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.update_self]; cases b <;> decide
          · ext j
            by_cases hj : j = i
            · subst hj; simp [(Finset.mem_filter.mp hy).2]
            · simp [hj]
        · intro x _
          congr 1; ext j
          by_cases hj : j = i
          · subst hj
            rw [Function.update_self, restrictInput_eq_of_none hi, Function.update_self]
          · rw [Function.update_of_ne hj]
            cases hπ : π j with
            | none =>
              rw [restrictInput_eq_of_none hπ, restrictInput_eq_of_none hπ,
                Function.update_of_ne hj]
            | some c =>
              rw [restrictInput_eq_of_some (b := c) hπ, restrictInput_eq_of_some (b := c) hπ]
      rw [hsame, hflip, two_mul]
    rw [hbij false, hbij true]
    have hnot : Finset.univ.filter (fun x : Fin N → Bool ↦ ¬ x i = false) =
        Finset.univ.filter (fun x : Fin N → Bool ↦ x i = true) := by
      ext x; simp
    rw [hnot] at hsplit
    linarith
  have hc : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
  field_simp [hc.ne']
  linarith

/-- Expected progress of total slot-summed query weight when fixing an unfixed coordinate `i`. -/
theorem ParallelQuantumAlg.slot_regularity_progress {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) {i : Fin N} (hi : π i = none) :
    (A.restrictTotalSlotWeight (Function.update π i (some false)) +
      A.restrictTotalSlotWeight (Function.update π i (some true))) / 2 =
      A.restrictTotalSlotWeight π - A.restrictSlotWeight π i := by
  unfold restrictTotalSlotWeight
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  have hterm : ∀ j : Fin N,
      (A.restrictSlotWeight (Function.update π i (some false)) j +
        A.restrictSlotWeight (Function.update π i (some true)) j) / 2 =
      if j = i then 0 else A.restrictSlotWeight π j := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [restrictSlotWeight]
    · simp only [hji, ↓reduceIte, restrictSlotWeight, Function.update_of_ne hji]
      split_ifs
      · ring
      · exact expect_restrictInput_split π hi (fun x ↦ A.slotTotalIndexWeight x j)
  simp_rw [hterm]
  have hsum : ∑ j : Fin N, (if j = i then 0 else A.restrictSlotWeight π j) =
      ∑ j ∈ Finset.univ.erase i, A.restrictSlotWeight π j := by
    have hrew : ∀ j : Fin N, (if j = i then 0 else A.restrictSlotWeight π j) =
        if j ≠ i then A.restrictSlotWeight π j else 0 := fun j ↦ by
      by_cases hji : j = i <;> simp [hji]
    simp_rw [hrew]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j; simp [Finset.mem_erase]
  have hsplit := Finset.sum_erase_add (s := Finset.univ) (f := A.restrictSlotWeight π)
    (Finset.mem_univ i)
  linarith

/-- Depth-`D` greedy restriction leaf produced by selector `choose` on input `x`. -/
def slotGreedyLeaf {N : ℕ} (choose : Restriction N → Option (Fin N)) :
    Restriction N → ℕ → (Fin N → Bool) → Restriction N
  | π, 0, _ => π
  | π, D + 1, x =>
    match choose π with
    | none => π
    | some i => slotGreedyLeaf choose (Function.update π i (some (x i))) D x

lemma slotGreedyLeaf_zero {N : ℕ} (choose : Restriction N → Option (Fin N))
    (π : Restriction N) (x : Fin N → Bool) :
    slotGreedyLeaf choose π 0 x = π := by rfl

lemma slotGreedyLeaf_succ {N : ℕ} (choose : Restriction N → Option (Fin N))
    (π : Restriction N) (D : ℕ) (x : Fin N → Bool) :
    slotGreedyLeaf choose π (D + 1) x =
      match choose π with
      | none => π
      | some i => slotGreedyLeaf choose (Function.update π i (some (x i))) D x := by rfl

/-- Restriction reached after following a coin path `h : Fin k → Bool` under selector `choose`. -/
def slotPathRestrict {N : ℕ} (choose : Restriction N → Option (Fin N)) (π₀ : Restriction N) :
    (k : ℕ) → (Fin k → Bool) → Restriction N
  | 0, _ => π₀
  | k + 1, h =>
    let π := slotPathRestrict choose π₀ k (Fin.init h)
    match choose π with
    | none => π
    | some i => Function.update π i (some (h (Fin.last k)))

/-- **Robust Regularity Lemma for Slot-Summed Query Weights**: for any `d`-round `t`-parallel
quantum query algorithm `A` (`d, t ≥ 1`) and any selector `choose` picking an unfixed coordinate
with `A.restrictSlotWeight π i ≥ c * η` whenever `∃ j, A.restrictSlotWeight π j > η` (and `none`
only when `∀ j, A.restrictSlotWeight π j ≤ η`), the depth-`D` greedy restriction tree produces an
`η`-regular restricted algorithm (`∀ j, A.restrictSlotWeight leaf j ≤ η`, hence
`(A.restrictAlg leaf).IsRegular η`) with probability at least `1 - δ`. -/
theorem ParallelQuantumAlg.robust_slot_regularity_lemma {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {η δ c : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hc : 0 < c)
    (choose : Restriction N → Option (Fin N))
    (hnone : ∀ π, choose π = none → ∀ j : Fin N, A.restrictSlotWeight π j ≤ η)
    (hsome : ∀ π i, choose π = some i → π i = none ∧ c * η ≤ A.restrictSlotWeight π i) :
    let D := Nat.ceil (8 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2) +
      Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / (c * η)) + 1
    unifProbPred (fun x : Fin N → Bool ↦
      ¬ ∀ j : Fin N, A.restrictSlotWeight
        (slotGreedyLeaf choose (fun _ ↦ none) D x) j ≤ η) ≤ δ := by
  classical
  intro D
  have hdt_pos : (0 : ℝ) < (d : ℝ) * (t : ℝ) := by positivity
  have hcη_pos : (0 : ℝ) < c * η := by positivity
  have hD_pos : 0 < D := Nat.succ_pos _
  have hD_ge1 : 2 * ((d : ℝ) * (t : ℝ)) / (c * η) ≤ (D : ℝ) := by
    have h1 : 2 * ((d : ℝ) * (t : ℝ)) / (c * η) ≤
        (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / (c * η)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / (c * η)) ≤ D := by omega
    exact h1.trans (Nat.cast_le.mpr h2)
  have hD_ge2 : 8 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2 ≤ (D : ℝ) := by
    have h1 : 8 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2 ≤
        (Nat.ceil (8 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h2 : Nat.ceil (8 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2) ≤
        D := by omega
    exact h1.trans (Nat.cast_le.mpr h2)
  have hpath_eq : ∀ (G : Restriction N → ℝ) (k : ℕ) (π₀ : Restriction N),
      𝔼 x : Fin N → Bool, G (slotGreedyLeaf choose π₀ k (restrictInput π₀ x)) =
        𝔼 h : Fin k → Bool, G (slotPathRestrict choose π₀ k h) := by
    intro G k
    induction k with
    | zero => intro π₀; simp [slotGreedyLeaf, slotPathRestrict]
    | succ k ih =>
      intro π₀
      cases hch : choose π₀ with
      | none =>
        have hL : ∀ x : Fin N → Bool,
            slotGreedyLeaf choose π₀ (k + 1) (restrictInput π₀ x) = π₀ := fun _ ↦ by
          simp [slotGreedyLeaf, hch]
        have hR : ∀ h : Fin (k + 1) → Bool, slotPathRestrict choose π₀ (k + 1) h = π₀ := by
          intro h
          have hc' : ∀ (m : ℕ) (u : Fin m → Bool), slotPathRestrict choose π₀ m u = π₀ := by
            intro m u; induction m with
            | zero => rfl
            | succ m ihm => simp only [slotPathRestrict, ihm, hch]
          exact hc' (k + 1) h
        simp_rw [hL, hR]; simp
      | some i =>
        have hi_none : π₀ i = none := (hsome π₀ i hch).1
        have hstep : ∀ (b : Bool) (x : Fin N → Bool),
            slotGreedyLeaf choose π₀ (k + 1)
              (restrictInput (Function.update π₀ i (some b)) x) =
            slotGreedyLeaf choose (Function.update π₀ i (some b)) k
              (restrictInput (Function.update π₀ i (some b)) x) := fun b x ↦ by
          simp only [slotGreedyLeaf, hch]
          have hbit : restrictInput (Function.update π₀ i (some b)) x i = b :=
            restrictInput_eq_of_some (b := b) (by simp)
          rw [hbit]
        have hL := (expect_restrictInput_split π₀ hi_none
          (fun z ↦ G (slotGreedyLeaf choose π₀ (k + 1) z))).symm
        simp_rw [hstep] at hL
        have hpath_cons : ∀ (m : ℕ) (b : Bool) (u : Fin m → Bool),
            slotPathRestrict choose π₀ (m + 1) (Fin.cons b u) =
              slotPathRestrict choose (Function.update π₀ i (some b)) m u := by
          intro m; induction m with
          | zero => intro b u; simp only [slotPathRestrict, hch]; rfl
          | succ m ihm =>
            intro b u
            have hinit : Fin.init (Fin.cons (α := fun _ ↦ Bool) b u) =
                Fin.cons (α := fun _ ↦ Bool) b (Fin.init u) := by
              ext j; cases j using Fin.cases <;> rfl
            have hlast :
                (Fin.cons (α := fun _ ↦ Bool) b u) (Fin.last (m + 1)) = u (Fin.last m) := by
              rw [← Fin.succ_last, Fin.cons_succ]
            conv_lhs => rw [slotPathRestrict]
            conv_rhs => rw [slotPathRestrict]
            rw [hinit, hlast, ihm b (Fin.init u)]
        have hR : 𝔼 h : Fin (k + 1) → Bool, G (slotPathRestrict choose π₀ (k + 1) h) =
            (𝔼 u : Fin k → Bool,
                G (slotPathRestrict choose (Function.update π₀ i (some false)) k u) +
              𝔼 u : Fin k → Bool,
                G (slotPathRestrict choose (Function.update π₀ i (some true)) k u)) /
              2 := by
          rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
            Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.card_univ]
          have hsum : ∑ h : Fin (k + 1) → Bool, G (slotPathRestrict choose π₀ (k + 1) h) =
              (∑ u : Fin k → Bool,
                G (slotPathRestrict choose (Function.update π₀ i (some false)) k u)) +
              (∑ u : Fin k → Bool,
                G (slotPathRestrict choose (Function.update π₀ i (some true)) k u)) := by
            have heq := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool))
              (fun h ↦ G (slotPathRestrict choose π₀ (k + 1) h))
            rw [← heq, Fintype.sum_prod_type, Fintype.sum_bool]
            simp only [Fin.consEquiv_apply, hpath_cons]; ring
          have hcard : (Fintype.card (Fin (k + 1) → Bool) : ℝ) =
              2 * (Fintype.card (Fin k → Bool) : ℝ) := by simp [Fintype.card_pi, pow_succ']
          have hcpos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) :=
            Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
          rw [hsum, hcard]; field_simp [hcpos.ne']
        rw [hL, hR, ih (Function.update π₀ i (some false)), ih (Function.update π₀ i (some true))]
  let π0 : Restriction N := fun _ ↦ none
  let stepDrop : (k : ℕ) → (Fin k → Bool) → ℝ := fun k h ↦
    match choose (slotPathRestrict choose π0 k h) with
    | none => 0
    | some i => A.restrictSlotWeight (slotPathRestrict choose π0 k h) i
  let Z : (k : ℕ) → (Fin k → Bool) → ℝ := fun k h ↦
    A.restrictTotalSlotWeight (slotPathRestrict choose π0 k h) +
      ∑ j : Fin k, stepDrop j.val (fun m : Fin j.val ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩)
  let fairStep : (k : ℕ) → (Fin k → Bool) → PMF Bool := fun _ _ ↦ PMF.uniformOfFintype Bool
  have hZsnoc_eq : ∀ (k : ℕ) (h : Fin k → Bool) (b : Bool),
      Z (k + 1) (Fin.snoc h b) =
        A.restrictTotalSlotWeight (slotPathRestrict choose π0 (k + 1) (Fin.snoc h b)) +
          stepDrop k h +
          ∑ j : Fin k, stepDrop j.val (fun m : Fin j.val ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩) := by
    intro k h b
    dsimp only [Z]
    rw [Fin.sum_univ_castSucc]
    have hpref : ∀ j : Fin k,
        (fun m : Fin j.val ↦ Fin.snoc (α := fun _ ↦ Bool) h b
          ⟨m.val, lt_trans m.isLt (Nat.lt_succ_of_lt j.isLt)⟩) =
        (fun m : Fin j.val ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩) := fun j ↦ by
      ext m
      have hlt : m.val < k := lt_trans m.isLt j.isLt
      change Fin.snoc (α := fun _ ↦ Bool) h b (Fin.castSucc ⟨m.val, hlt⟩) = _
      rw [Fin.snoc_castSucc]
    have hlast : (fun m : Fin k ↦ Fin.snoc (α := fun _ ↦ Bool) h b
        ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩) = h := by
      ext m
      change Fin.snoc (α := fun _ ↦ Bool) h b (Fin.castSucc m) = h m
      rw [Fin.snoc_castSucc]
    have hsum_eq : ∑ j : Fin k,
        stepDrop (Fin.castSucc j).val
          (fun m : Fin (Fin.castSucc j).val ↦ Fin.snoc (α := fun _ ↦ Bool) h b
            ⟨m.val, lt_trans m.isLt (Fin.castSucc j).isLt⟩) =
        ∑ j : Fin k, stepDrop j.val (fun m : Fin j.val ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg (stepDrop j.val) (hpref j)
    have hlast_term : stepDrop (Fin.last k).val
        (fun m : Fin (Fin.last k).val ↦ Fin.snoc (α := fun _ ↦ Bool) h b
          ⟨m.val, lt_trans m.isLt (Fin.last k).isLt⟩) = stepDrop k h :=
      congrArg (stepDrop k) hlast
    rw [hsum_eq, hlast_term]
    ring
  have hmart : ∀ k, k < D → ∀ h ∈ (PMF.seqProcess fairStep k).support,
      ∑' b : Bool, ((fairStep k h) b).toReal * Z (k + 1) (Fin.snoc h b) = Z k h := by
    intro k _ h _
    rw [tsum_fintype, Fintype.sum_bool]
    have hfair : ∀ b : Bool, ((fairStep k h) b).toReal = (2 : ℝ)⁻¹ := fun b ↦ by
      simp [fairStep, PMF.uniformOfFintype_apply]
    simp_rw [hfair]
    rw [hZsnoc_eq k h true, hZsnoc_eq k h false]
    have hinit : ∀ b : Bool, Fin.init (Fin.snoc (α := fun _ ↦ Bool) h b) = h := fun b ↦ by
      ext j; simp
    have hlast_b : ∀ b : Bool, (Fin.snoc (α := fun _ ↦ Bool) h b) (Fin.last k) = b := fun b ↦ by
      simp
    cases hch : choose (slotPathRestrict choose π0 k h) with
    | none =>
      have hnext : ∀ b : Bool, slotPathRestrict choose π0 (k + 1) (Fin.snoc h b) =
          slotPathRestrict choose π0 k h := fun b ↦ by
        simp [slotPathRestrict, hinit b, hch]
      have hdrop0 : stepDrop k h = 0 := by simp [stepDrop, hch]
      simp only [hnext, hdrop0, add_zero, Z]; ring
    | some i =>
      have hi_none : slotPathRestrict choose π0 k h i = none := (hsome _ i hch).1
      have hnext : ∀ b : Bool, slotPathRestrict choose π0 (k + 1) (Fin.snoc h b) =
          Function.update (slotPathRestrict choose π0 k h) i (some b) := fun b ↦ by
        simp [slotPathRestrict, hinit b, hlast_b b, hch]
      have hprog := A.slot_regularity_progress (slotPathRestrict choose π0 k h) hi_none
      have hdrop : stepDrop k h = A.restrictSlotWeight (slotPathRestrict choose π0 k h) i := by
        simp [stepDrop, hch]
      rw [hnext true, hnext false, hdrop]
      dsimp only [Z]
      linarith
  have hstep : ∀ k, k < D → ∀ h ∈ (PMF.seqProcess fairStep k).support,
      ∀ b ∈ (fairStep k h).support, |Z (k + 1) (Fin.snoc h b) - Z k h| ≤ (d : ℝ) * (t : ℝ) := by
    intro k _ h _ b _
    have hdiff : Z (k + 1) (Fin.snoc h b) - Z k h =
        A.restrictTotalSlotWeight (slotPathRestrict choose π0 (k + 1) (Fin.snoc h b)) -
          A.restrictTotalSlotWeight (slotPathRestrict choose π0 k h) + stepDrop k h := by
      rw [hZsnoc_eq k h b]
      dsimp only [Z]
      ring
    rw [hdiff]
    have hW1_nn :
        0 ≤ A.restrictTotalSlotWeight (slotPathRestrict choose π0 (k + 1) (Fin.snoc h b)) :=
      Finset.sum_nonneg fun _ _ ↦ A.restrictSlotWeight_nonneg _ _
    have hW1_le := A.restrictTotalSlotWeight_le (slotPathRestrict choose π0 (k + 1) (Fin.snoc h b))
    have hW0_nn : 0 ≤ A.restrictTotalSlotWeight (slotPathRestrict choose π0 k h) :=
      Finset.sum_nonneg fun _ _ ↦ A.restrictSlotWeight_nonneg _ _
    have hW0_le := A.restrictTotalSlotWeight_le (slotPathRestrict choose π0 k h)
    have hdrop_nn : 0 ≤ stepDrop k h := by
      dsimp only [stepDrop]
      cases choose (slotPathRestrict choose π0 k h) with
      | none => exact le_rfl
      | some i => exact A.restrictSlotWeight_nonneg _ _
    have hdrop_le : stepDrop k h ≤ A.restrictTotalSlotWeight (slotPathRestrict choose π0 k h) := by
      dsimp only [stepDrop]
      cases choose (slotPathRestrict choose π0 k h) with
      | none => exact hW0_nn
      | some i =>
        exact Finset.single_le_sum (fun j _ ↦ A.restrictSlotWeight_nonneg _ j) (Finset.mem_univ i)
    rw [abs_le]
    constructor <;> linarith
  have hε_nn : 0 ≤ (D : ℝ) * (c * η) / 2 := by positivity
  have haz := azuma_hoeffding_upper fairStep Z hdt_pos D hD_pos hmart hstep hε_nn
  have hsub : {h : Fin D → Bool | ¬ ∀ j : Fin N, A.restrictSlotWeight
        (slotPathRestrict choose π0 D h) j ≤ η} ⊆
      {h : Fin D → Bool | Z 0 Fin.elim0 + (D : ℝ) * (c * η) / 2 ≤ Z D h} := by
    intro h hbad
    have hall_some : ∀ k : ℕ, (hk : k ≤ D) →
        ∃ i, choose (slotPathRestrict choose π0 k
          (fun m : Fin k ↦ h ⟨m.val, lt_of_lt_of_le m.isLt hk⟩)) = some i := by
      intro k hk
      by_contra hnone_k
      have hch : choose (slotPathRestrict choose π0 k
          (fun m : Fin k ↦ h ⟨m.val, lt_of_lt_of_le m.isLt hk⟩)) = none := by
        cases h' : choose (slotPathRestrict choose π0 k
            (fun m : Fin k ↦ h ⟨m.val, lt_of_lt_of_le m.isLt hk⟩)) with
        | none => rfl
        | some i => exact (hnone_k ⟨i, h'⟩).elim
      have hconst : ∀ (m : ℕ) (hm : k + m ≤ D),
          slotPathRestrict choose π0 (k + m)
            (fun r : Fin (k + m) ↦ h ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) =
            slotPathRestrict choose π0 k
              (fun r : Fin k ↦ h ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          have hstep_m : slotPathRestrict choose π0 (k + (m + 1))
              (fun r : Fin (k + (m + 1)) ↦ h ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) =
              let π := slotPathRestrict choose π0 (k + m)
                (Fin.init (fun r : Fin (k + m + 1) ↦ h ⟨r.val, lt_of_lt_of_le r.isLt hm⟩))
              match choose π with
              | none => π
              | some i => Function.update π i (some (h ⟨k + m, by omega⟩)) := rfl
          rw [hstep_m]
          have hinit_eq : Fin.init (fun r : Fin (k + m + 1) ↦ h ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) =
              (fun r : Fin (k + m) ↦ h ⟨r.val, lt_of_lt_of_le r.isLt (by omega)⟩) := by ext r; rfl
          dsimp only
          rw [hinit_eq, ihm (by omega), hch]
      have hD_eq : slotPathRestrict choose π0 D h =
          slotPathRestrict choose π0 k (fun r : Fin k ↦ h ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) := by
        have hcast : k + (D - k) = D := Nat.add_sub_cancel' hk
        have hc := hconst (D - k) (le_of_eq hcast)
        have htr : ∀ (m : ℕ) (hm1 : m = D) (hm2 : m ≤ D),
            slotPathRestrict choose π0 m
              (fun r : Fin m ↦ h ⟨r.val, lt_of_lt_of_le r.isLt hm2⟩) =
              slotPathRestrict choose π0 D h := by
          rintro _ rfl _; rfl
        exact (htr (k + (D - k)) hcast (le_of_eq hcast)).symm.trans hc
      exact hbad (hD_eq ▸ hnone _ hch)
    have hsum_ge : (D : ℝ) * (c * η) ≤
        ∑ j : Fin D, stepDrop j.val (fun m : Fin j.val ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩) := by
      calc (D : ℝ) * (c * η) = ∑ _j : Fin D, (c * η) := by simp
        _ ≤ ∑ j : Fin D,
              stepDrop j.val (fun m : Fin j.val ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            obtain ⟨i, hi⟩ := hall_some j.val j.isLt.le
            dsimp only [stepDrop]
            rw [hi]
            exact (hsome _ i hi).2
    have hZ0_le : Z 0 Fin.elim0 ≤ (d : ℝ) * (t : ℝ) := by
      dsimp only [Z]; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact A.restrictTotalSlotWeight_le _
    have hWD_nn : 0 ≤ A.restrictTotalSlotWeight (slotPathRestrict choose π0 D h) :=
      Finset.sum_nonneg fun _ _ ↦ A.restrictSlotWeight_nonneg _ _
    have hD_half : (d : ℝ) * (t : ℝ) ≤ (D : ℝ) * (c * η) / 2 := by
      have := (div_le_iff₀ hcη_pos).mp hD_ge1
      linarith
    have hgoal : Z 0 Fin.elim0 + (D : ℝ) * (c * η) / 2 ≤ Z D h := by
      have hZD : Z D h = A.restrictTotalSlotWeight (slotPathRestrict choose π0 D h) +
          ∑ j : Fin D, stepDrop j.val (fun m : Fin j.val ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩) := rfl
      rw [hZD]
      linarith
    exact hgoal
  have hseq_unif : PMF.seqProcess fairStep D = PMF.uniformOfFintype (Fin D → Bool) := by
    have hgen : ∀ k : ℕ, PMF.seqProcess fairStep k = PMF.uniformOfFintype (Fin k → Bool) := by
      intro k
      induction k with
      | zero =>
        ext u
        simp [PMF.seqProcess, PMF.uniformOfFintype_apply, Subsingleton.elim u Fin.elim0]
      | succ k ih =>
        ext u
        rw [PMF.seqProcess, ih, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
        rw [Finset.sum_eq_single (Fin.init u)]
        · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (u (Fin.last k))]
          · have hsnoc : Fin.snoc (Fin.init u) (u (Fin.last k)) = u := Fin.snoc_init_self u
            simp only [fairStep, PMF.uniformOfFintype_apply, hsnoc, ↓reduceIte,
              Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [ENNReal.mul_inv (Or.inl (pow_ne_zero k (by norm_num)))
              (Or.inl (ENNReal.pow_ne_top (by simp)))]
          · intro b _ hb
            have hne : u ≠ Fin.snoc (Fin.init u) b := fun heq ↦ hb (by
              have := congrFun heq (Fin.last k); simpa using this.symm)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro v _ hv
          rw [PMF.map_apply, tsum_fintype]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
          have hne : u ≠ Fin.snoc v b := fun heq ↦ hv (by
            ext j; have := congrFun heq (Fin.castSucc j); simpa [Fin.init] using this.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    exact hgen D
  have hunif_eq : unifProbPred (fun x : Fin N → Bool ↦
        ¬ ∀ j : Fin N, A.restrictSlotWeight (slotGreedyLeaf choose π0 D x) j ≤ η) =
      ((PMF.seqProcess fairStep D).toOuterMeasure
        {h : Fin D → Bool | ¬ ∀ j : Fin N,
          A.restrictSlotWeight (slotPathRestrict choose π0 D h) j ≤ η}).toReal := by
    have hri : ∀ x : Fin N → Bool, restrictInput π0 x = x := fun x ↦ by
      ext i; exact restrictInput_eq_of_none (π := π0) rfl
    have h1 := hpath_eq (fun π ↦ if ¬ ∀ j : Fin N, A.restrictSlotWeight π j ≤ η then (1 : ℝ) else 0)
      D π0
    simp_rw [hri] at h1
    have hL : unifProbPred (fun x : Fin N → Bool ↦
          ¬ ∀ j : Fin N, A.restrictSlotWeight (slotGreedyLeaf choose π0 D x) j ≤ η) =
        𝔼 x : Fin N → Bool,
          if ¬ ∀ j : Fin N, A.restrictSlotWeight (slotGreedyLeaf choose π0 D x) j ≤ η
          then (1 : ℝ) else 0 := by
      rw [unifProbPred_eq_expect]
    have hR : ((PMF.seqProcess fairStep D).toOuterMeasure
          {h : Fin D → Bool | ¬ ∀ j : Fin N,
            A.restrictSlotWeight (slotPathRestrict choose π0 D h) j ≤ η}).toReal =
        𝔼 h : Fin D → Bool,
          if ¬ ∀ j : Fin N, A.restrictSlotWeight (slotPathRestrict choose π0 D h) j ≤ η
          then (1 : ℝ) else 0 := by
      rw [hseq_unif, PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
      · simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply]
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases hp : ¬ ∀ j : Fin N, A.restrictSlotWeight (slotPathRestrict choose π0 D h) j ≤ η
        · simp [hp, ENNReal.toReal_inv]
        · simp [hp]
      · intro h _
        simp only [Set.indicator]
        split_ifs
        · exact PMF.apply_ne_top _ _
        · simp
    rw [hL, h1, hR]
  have hmono : ((PMF.seqProcess fairStep D).toOuterMeasure
      {h : Fin D → Bool | ¬ ∀ j : Fin N,
        A.restrictSlotWeight (slotPathRestrict choose π0 D h) j ≤ η}).toReal ≤
      ((PMF.seqProcess fairStep D).toOuterMeasure
        {h : Fin D → Bool | Z 0 Fin.elim0 + (D : ℝ) * (c * η) / 2 ≤ Z D h}).toReal := by
    refine ENNReal.toReal_mono ?_ ((PMF.seqProcess fairStep D).toOuterMeasure.mono hsub)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply, ← (PMF.seqProcess fairStep D).tsum_coe]
      exact tsum_le_tsum fun a ↦ Set.indicator_le_self _ _ a)
  have hexp_le : Real.exp (-((D : ℝ) * (c * η) / 2) ^ 2 / (2 * (D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2)) ≤
      δ := by
    have hlog : Real.log (1 / δ) ≤
        ((D : ℝ) * (c * η) / 2) ^ 2 / (2 * (D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) := by
      have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
      have hsimp : ((D : ℝ) * (c * η) / 2) ^ 2 / (2 * (D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) =
          (D : ℝ) * (c * η) ^ 2 / (8 * ((d : ℝ) * (t : ℝ)) ^ 2) := by
        field_simp [hD_rpos.ne', hdt_pos.ne']
        ring
      rw [hsimp, le_div_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hcη_pos)).mp hD_ge2
      have hmax : Real.log (1 / δ) ≤ max 1 (Real.log (1 / δ)) := le_max_right _ _
      nlinarith [sq_nonneg ((d : ℝ) * (t : ℝ))]
    calc Real.exp (-((D : ℝ) * (c * η) / 2) ^ 2 / (2 * (D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2))
        ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by
          have : -((D : ℝ) * (c * η) / 2) ^ 2 / (2 * (D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) =
              -(((D : ℝ) * (c * η) / 2) ^ 2 / (2 * (D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2)) := by ring
          rw [this]; linarith)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  exact hunif_eq.le.trans (hmono.trans (haz.trans hexp_le))

/-- Exact expression for the single-slot query weight of `C.toParallelQuantumAlg x` in terms of
`C.preQueryState O x r.val` directly on `Qubits C.width`. -/
theorem LayeredOracleCircuit.slotRoundIndexWeight_eq_preQueryState {n : ℕ}
    {C : LayeredOracleCircuit} (hC : C.WellFormed n) (O : Oracle) (x : List Bool)
    (r : Fin C.effectiveRounds) (j : Fin C.effectiveSlots) (i : Fin (2 ^ (C.queryWidth + 1) - 1)) :
    (C.toParallelQuantumAlg x).slotRoundIndexWeight r j (oracleFinVec C.queryWidth O) i =
      ∑ z : Fin C.width → Bool,
        if (slotQueryTuple C.queryWidth C.effectiveSlots
            (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 z j).1 = some i
        then ‖(C.preQueryState O x r.val).ofLp z‖ ^ 2 else 0 := by
  unfold ParallelQuantumAlg.slotRoundIndexWeight
  rw [C.toParallelQuantumAlg_preQueryState hC O x r, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  set q₀ := slotQueryTuple C.queryWidth C.effectiveSlots
    (C.paddedSegments[r.val]'(C.length_paddedSegments.symm ▸ r.isLt)).2 z
  rw [Finset.sum_eq_single q₀]
  · rw [embedSlotsIsometry_apply, Equiv.swap_apply_right, liftDefaultState_apply]
    simp
  · intro q _ hq
    rw [embedSlotsIsometry_apply, liftDefaultState_apply]
    have hne : Equiv.swap (defaultQueryTuple (2 ^ (C.queryWidth + 1) - 1) C.effectiveSlots) q₀ q ≠
        defaultQueryTuple (2 ^ (C.queryWidth + 1) - 1) C.effectiveSlots := by
      intro heq
      apply hq
      have := congrArg (Equiv.swap (defaultQueryTuple _ C.effectiveSlots) q₀) heq
      simpa using this
    dsimp only [q₀] at hne
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end Papers.arxiv_2608_19158
