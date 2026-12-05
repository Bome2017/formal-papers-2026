module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Yuan Shen, "Concurrent Coded
   Signal-Multiplexing Ranging for Half-Duplex Asynchronous Networks", arXiv:2609.33753 (v1),
   https://arxiv.org/abs/2609.33753. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.33753/README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2609_33753.Defs
import PaperLib.Algebra.Order.FloorDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Transmit--Listen Rounds Under Concurrency Limits and Almost-Regular Constant-Weight Schedules

This module formalizes Section IV-B and Appendix A of Zhang and Shen (`arXiv:2609.33753v1`,
`CC_SMNR_v8.tex`) under standard Lean axioms: Problem `(19)` (`\label{prob:min_round}`),
its `(q = 1, KMax = 1)` and `(q = 1, KMax ≥ M)` specializations, the Appendix A load-balancing
exchange and Lemma 2 (`\label{lem:almost_regular_cw}`), Theorem 2
(`\label{thm:exact_cw_feasibility}`), `constantWeightMinRounds` (`\label{eq:exact_cw_round}`),
and Corollary 2 (`\label{cor:complete_cw_layer}`).

## Source correspondence

* `arXiv:2609.33753v1`, `CC_SMNR_v8.tex`, Section IV-B (`\label{subsec:constrained_rounds}`,
  lines 546--693) and Appendix A (`\label{app:proof_almost_regular_cw}`, lines 1185--1268).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_33753

open Finset

/-! ### Double Counting, Incomparability, and Ceiling Arithmetic Helpers -/

private lemma card_codewordSupport_eq_sum {R : ℕ} (x : Fin R → Fin 2) :
    #(codewordSupport x) = ∑ r : Fin R, (x r : ℕ) := by
  rw [codewordSupport_def, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases (by omega : x r = 0 ∨ x r = 1) with h | h <;> simp [h]

/-- Double-counting transmissions by node versus by round:
`∑_{j ∈ [M]} |supp(χ_j)| = ∑_{r ∈ [R]} K_r(X)`. -/
theorem sum_card_codewordSupport_eq_sum_roundLoad {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    ∑ j : Fin M, #(codewordSupport (nodeCodeword X j)) = ∑ r : Fin R, roundLoad X r := by
  calc ∑ j : Fin M, #(codewordSupport (nodeCodeword X j))
      = ∑ j : Fin M, ∑ r : Fin R, (X r j : ℕ) :=
        sum_congr rfl fun j _ ↦ by simp only [card_codewordSupport_eq_sum, nodeCodeword_apply]
    _ = ∑ r : Fin R, ∑ j : Fin M, (X r j : ℕ) := sum_comm
    _ = ∑ r : Fin R, roundLoad X r := sum_congr rfl fun r _ ↦ (roundLoad_apply X r).symm

/-- For an injective codeword assignment, `roundLoad X r` agrees with `familyRoundLoad` of
`scheduleFamily X`. -/
theorem roundLoad_eq_familyRoundLoad_of_injective {R M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : Function.Injective (nodeCodeword X)) (r : Fin R) :
    roundLoad X r = familyRoundLoad (scheduleFamily X) r := by
  have hsupp : Function.Injective fun j : Fin M ↦ codewordSupport (nodeCodeword X j) :=
    codewordSupport_injective.comp hX
  rw [← card_roundTransmitters_eq_roundLoad, familyRoundLoad_apply]
  have hfilter :
      {A ∈ scheduleFamily X | r ∈ A} =
        (roundTransmitters X r).image fun j : Fin M ↦ codewordSupport (nodeCodeword X j) := by
    ext A; simp only [mem_filter, mem_scheduleFamily, mem_image, mem_roundTransmitters]
    constructor
    · rintro ⟨⟨j, rfl⟩, hr⟩
      exact ⟨j, by simpa [mem_codewordSupport, nodeCodeword_apply] using hr, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, by simpa [mem_codewordSupport, nodeCodeword_apply] using hj⟩
  rw [hfilter, card_image_of_injective _ hsupp]

/-- Directional observations from `j₁` to `j₂` are bounded above by `j₁`'s transmission weight. -/
theorem dirObsCount_le_card_codewordSupport {R M : ℕ}
    (X : Matrix (Fin R) (Fin M) (Fin 2)) (j₁ j₂ : Fin M) :
    dirObsCount X j₁ j₂ ≤ #(codewordSupport (nodeCodeword X j₁)) := by
  rw [dirObsCount_eq_card_sdiff]; exact card_le_card sdiff_subset

/-- A bidirectionally feasible schedule assigns pairwise distinct codeword supports to all
non-reference nodes. -/
theorem injective_codewordSupport_of_isBidirectionallyFeasible {R M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : IsBidirectionallyFeasible X) :
    Function.Injective fun j : Fin M ↦ codewordSupport (nodeCodeword X j) := by
  intro j₁ j₂ hEq; dsimp only at hEq; by_contra hne
  have hobs : 1 ≤ dirObsCount X j₁ j₂ := (isBidirectionallyFeasible_iff.mp hX) j₁ j₂ hne
  rw [dirObsCount_eq_card_sdiff, hEq, sdiff_self, bot_eq_empty, card_empty] at hobs; omega

/-- A bidirectionally feasible schedule assigns pairwise distinct codewords to all non-reference
nodes. -/
theorem injective_nodeCodeword_of_isBidirectionallyFeasible {R M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hX : IsBidirectionallyFeasible X) :
    Function.Injective (nodeCodeword X) :=
  fun _ _ hEq ↦ injective_codewordSupport_of_isBidirectionallyFeasible hX (by simp [hEq])

/-- Distinct subsets of equal cardinality are pairwise incomparable, so their `scheduleOfSupports`
matrix is bidirectionally feasible. -/
theorem isBidirectionallyFeasible_scheduleOfSupports_of_const_card {R M w : ℕ}
    {A : Fin M → Finset (Fin R)} (hA : Function.Injective A) (hw : ∀ j : Fin M, #(A j) = w) :
    IsBidirectionallyFeasible (scheduleOfSupports A) := by
  rw [isBidirectionallyFeasible_iff]
  intro j₁ j₂ hne
  rw [dirObsCount_eq_card_sdiff, codewordSupport_nodeCodeword_scheduleOfSupports,
    codewordSupport_nodeCodeword_scheduleOfSupports]
  have hnot : ¬ A j₁ ⊆ A j₂ := fun hsub ↦
    hne (hA (Finset.eq_of_subset_of_card_le hsub (by rw [hw j₁, hw j₂])))
  rw [Nat.one_le_iff_ne_zero, card_ne_zero]; exact Finset.sdiff_nonempty.mpr hnot

private lemma add_sub_one_div_le_iff {a b R : ℕ} (hb : 1 ≤ b) :
    (a + b - 1) / b ≤ R ↔ a ≤ R * b := by
  have hadd : a + b - 1 = a + (b - 1) := by omega
  have hmul : (R + 1) * b = R * b + (b - 1) + 1 := by zify [hb]; ring
  rw [hadd, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, hmul]; omega

/-! ### Section IV-B: Problem (19) Universal Lower Bound and Special Cases -/

/-- Under `2 ≤ M` (`N ≥ 3`) and concurrency/redundancy feasibility
`IsConstrainedFeasible q KMax X`, every non-reference node transmits at least `q` times. -/
theorem card_codewordSupport_ge_of_isConstrainedFeasible {R M q KMax : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hM : 2 ≤ M) (hX : IsConstrainedFeasible q KMax X)
    (j : Fin M) :
    q ≤ #(codewordSupport (nodeCodeword X j)) := by
  have hother : ∃ j' : Fin M, j ≠ j' := by
    by_cases hj : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
  rcases hother with ⟨j', hne⟩
  exact (((isConstrainedFeasible_iff.mp hX).1) j j' hne).trans
    (dirObsCount_le_card_codewordSupport X j j')

/-- Universal lower bound for Problem `(19)` (`\label{prob:min_round}`): for `2 ≤ M` (`N ≥ 3`),
any schedule satisfying `IsConstrainedFeasible q KMax X` obeys `M * q ≤ R * KMax`. -/
theorem mul_le_mul_of_isConstrainedFeasible {R M q KMax : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hM : 2 ≤ M) (hX : IsConstrainedFeasible q KMax X) :
    M * q ≤ R * KMax := by
  have hload : ∀ r : Fin R, roundLoad X r ≤ KMax := (isConstrainedFeasible_iff.mp hX).2
  calc M * q = ∑ _ : Fin M, q := by simp
    _ ≤ ∑ j : Fin M, #(codewordSupport (nodeCodeword X j)) :=
        sum_le_sum fun j _ ↦ card_codewordSupport_ge_of_isConstrainedFeasible hM hX j
    _ = ∑ r : Fin R, roundLoad X r := sum_card_codewordSupport_eq_sum_roundLoad X
    _ ≤ ∑ _ : Fin R, KMax := sum_le_sum fun r _ ↦ hload r
    _ = R * KMax := by simp

/-- Ceiling lower bound `(M * q + KMax - 1) / KMax ≤ R` for Problem `(19)`
(`\label{prob:min_round}`) when `2 ≤ M` (`N ≥ 3`), `1 ≤ q`, and `1 ≤ KMax`. -/
theorem ceil_div_le_of_isConstrainedFeasible {R M q KMax : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hM : 2 ≤ M) (_hq : 1 ≤ q) (hK : 1 ≤ KMax)
    (hX : IsConstrainedFeasible q KMax X) :
    (M * q + KMax - 1) / KMax ≤ R :=
  (add_sub_one_div_le_iff hK).2 (mul_le_mul_of_isConstrainedFeasible hM hX)

/-- Real-ceiling form `⌈(M * q : ℝ) / KMax⌉₊ ≤ R` of the Problem `(19)` lower bound. -/
theorem natCeil_div_le_of_isConstrainedFeasible {R M q KMax : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hM : 2 ≤ M) (hq : 1 ≤ q) (hK : 1 ≤ KMax)
    (hX : IsConstrainedFeasible q KMax X) :
    ⌈(M * q : ℝ) / (KMax : ℝ)⌉₊ ≤ R := by
  rw [← Nat.cast_mul, Nat.ceil_div_eq_add_sub_one_div]
  exact ceil_div_le_of_isConstrainedFeasible hM hq hK hX

/-- Sequential `M × M` identity schedule in which non-reference node `j` transmits solely in
round `j`. -/
def identitySchedule (M : ℕ) : Matrix (Fin M) (Fin M) (Fin 2) :=
  Matrix.of fun r j ↦ if r = j then 1 else 0

theorem identitySchedule_def (M : ℕ) :
    identitySchedule M = Matrix.of fun r j ↦ if r = j then 1 else 0 := by
  rfl

@[simp]
theorem identitySchedule_apply {M : ℕ} (r j : Fin M) :
    identitySchedule M r j = if r = j then 1 else 0 := by
  rfl

/-- For `q = 1`, `KMax = 1`, and `2 ≤ M`, any feasible schedule uses at least `M` rounds. -/
theorem round_ge_of_isConstrainedFeasible_one_one {R M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hM : 2 ≤ M) (hX : IsConstrainedFeasible 1 1 X) :
    M ≤ R := by
  simpa using mul_le_mul_of_isConstrainedFeasible hM hX

/-- The `M × M` identity schedule achieves `IsConstrainedFeasible 1 1`. -/
theorem isConstrainedFeasible_one_one_identitySchedule (M : ℕ) :
    IsConstrainedFeasible 1 1 (identitySchedule M) := by
  rw [isConstrainedFeasible_iff]
  refine ⟨fun j₁ j₂ hne ↦ ?_, fun r ↦ ?_⟩
  · rw [one_le_dirObsCount_iff]
    refine ⟨j₁, ?_, ?_⟩ <;> simp [hne]
  · rw [roundLoad_apply]
    have hsum :
        (∑ j : Fin M, (identitySchedule M r j : ℕ)) = ∑ j : Fin M, if r = j then 1 else 0 :=
      sum_congr rfl fun j _ ↦ by by_cases h : r = j <;> simp [h]
    rw [hsum, sum_ite_eq]
    simp

/-- The `M × M` identity schedule has constant codeword weight `1`. -/
theorem isConstantWeight_one_identitySchedule (M : ℕ) :
    IsConstantWeight 1 (identitySchedule M) := by
  rw [isConstantWeight_iff]
  intro j
  have hsupp : codewordSupport (nodeCodeword (identitySchedule M) j) = {j} := by
    ext r; simp [eq_comm]
  rw [hsupp, card_singleton]

/-- Under `q = 1` and `KMax = 1`, `R = M` yields `protocolCycleRounds M = smnrCycleRounds M 1`
(`N + 1` occupied rounds). -/
theorem protocolCycleRounds_identitySchedule_eq_smnr (M : ℕ) :
    protocolCycleRounds M = smnrCycleRounds M 1 := by
  rw [protocolCycleRounds_apply, smnrCycleRounds_apply, mul_one]

/-- When `1 ≤ M` and `KMax = 1`, `constantWeightMinRounds M 1 = M`. -/
theorem constantWeightMinRounds_one {M : ℕ} (hM : 1 ≤ M) :
    constantWeightMinRounds M 1 = M := by
  rw [constantWeightMinRounds_def]
  let S : Set ℕ := {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * 1}
  have hmem : M ∈ S := ⟨hM, 1, mem_Icc.mpr ⟨le_rfl, hM⟩, by simp, by simp⟩
  apply le_antisymm (Nat.sInf_le hmem)
  rcases Nat.sInf_mem ⟨M, hmem⟩ with ⟨_, w, hw, _, hmul⟩
  calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * w := Nat.mul_le_mul_left M (mem_Icc.mp hw).1
    _ ≤ sInf S * 1 := hmul
    _ = sInf S := mul_one _

/-- For `q = 1` and `M ≤ KMax`, `IsConstrainedFeasible 1 KMax X ↔ IsBidirectionallyFeasible X`. -/
theorem isConstrainedFeasible_one_iff_isBidirectionallyFeasible {R M KMax : ℕ}
    (hK : M ≤ KMax) (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsConstrainedFeasible 1 KMax X ↔ IsBidirectionallyFeasible X := by
  rw [isConstrainedFeasible_iff, isBidirectionallyFeasible_iff]
  exact and_iff_left fun r ↦ (roundLoad_le X r).trans hK

/-- For `q = 1` and `KMax ≥ M`, constant-weight round minimization reduces to the unconstrained
Sperner minimum round count `unconstrainedMinRounds (M + 1)` (`R^\star_\infty`). -/
theorem constantWeightMinRounds_eq_unconstrainedMinRounds {M KMax : ℕ} (hK : M ≤ KMax) :
    constantWeightMinRounds M KMax = unconstrainedMinRounds (M + 1) := by
  rw [constantWeightMinRounds_def, unconstrainedMinRounds_def]
  dsimp only
  have hset :
      {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax} =
        {R : ℕ | 1 ≤ R ∧ (M + 1) - 1 ≤ R.choose (R / 2)} := by
    ext R
    simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel]
    constructor
    · rintro ⟨hR, w, _, hchoose, _⟩
      exact ⟨hR, hchoose.trans (Nat.choose_le_middle w R)⟩
    · rintro ⟨hR, hchoose⟩
      refine ⟨hR, ?_⟩
      by_cases hR1 : R = 1
      · subst hR1
        have hM1 : M ≤ 1 := by simpa using hchoose
        exact ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using hM1, by simpa using hK⟩
      · have hR2 : 2 ≤ R := by omega
        have hwR : R / 2 ≤ R := Nat.div_le_self R 2
        refine ⟨R / 2, mem_Icc.mpr ⟨Nat.div_pos hR2 (by omega), hwR⟩, hchoose, ?_⟩
        exact (Nat.mul_le_mul_left M hwR).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left R hK)
  rw [hset]

/-! ### Appendix A & Lemma 2: Load-Balancing Exchange and Almost-Regular Families -/

/-- Total coordinate degree sum of a weight-`w` family: `∑_{r ∈ [R]} K_r(𝒢) = |𝒢| * w`. -/
theorem sum_familyRoundLoad_eq {R w : ℕ} {𝒢 : Finset (Finset (Fin R))}
    (h𝒢 : 𝒢 ⊆ univ.powersetCard w) :
    ∑ r : Fin R, familyRoundLoad 𝒢 r = #𝒢 * w := by
  calc ∑ r : Fin R, familyRoundLoad 𝒢 r
      = ∑ r : Fin R, ∑ A ∈ 𝒢, if r ∈ A then 1 else 0 :=
        sum_congr rfl fun r _ ↦ by rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter]
    _ = ∑ A ∈ 𝒢, ∑ r : Fin R, if r ∈ A then 1 else 0 := sum_comm
    _ = ∑ A ∈ 𝒢, #A := sum_congr rfl fun A _ ↦ by simp [Finset.sum_ite_mem]
    _ = ∑ _ ∈ 𝒢, w := sum_congr rfl fun A hA ↦ (mem_powersetCard.mp (h𝒢 hA)).2
    _ = #𝒢 * w := by simp

/-- Single exchange step (`\label{app:proof_almost_regular_cw}`): if `K_a(𝒢) ≥ K_b(𝒢) + 2`,
there exists `A ∈ 𝒢` with `a ∈ A`, `b ∉ A`, and `A' := (A.erase a) ∪ {b} ∉ 𝒢`. Replacing `A`
by `A'` preserves weight `w` and `#𝒢`, updates `K_a' = K_a - 1`, `K_b' = K_b + 1`, leaves other
loads unchanged, and decreases `loadPotential` by `2 * (K_a - K_b - 1)`. -/
theorem exchange_step_decreases_loadPotential {R w : ℕ} {𝒢 : Finset (Finset (Fin R))}
    (h𝒢 : 𝒢 ⊆ univ.powersetCard w) {a b : Fin R}
    (hload : familyRoundLoad 𝒢 b + 2 ≤ familyRoundLoad 𝒢 a) :
    ∃ A ∈ 𝒢, a ∈ A ∧ b ∉ A ∧ (A.erase a ∪ {b}) ∉ 𝒢 ∧
      let 𝒢' := 𝒢.erase A ∪ {A.erase a ∪ {b}}
      𝒢' ⊆ univ.powersetCard w ∧
        #𝒢' = #𝒢 ∧
        familyRoundLoad 𝒢' a = familyRoundLoad 𝒢 a - 1 ∧
        familyRoundLoad 𝒢' b = familyRoundLoad 𝒢 b + 1 ∧
        (∀ r : Fin R, r ≠ a → r ≠ b → familyRoundLoad 𝒢' r = familyRoundLoad 𝒢 r) ∧
        loadPotential 𝒢' + 2 * (familyRoundLoad 𝒢 a - familyRoundLoad 𝒢 b - 1) =
          loadPotential 𝒢 ∧
        loadPotential 𝒢' < loadPotential 𝒢 := by
  have hab : a ≠ b := fun h ↦ by subst h; omega
  let 𝒢ab : Finset (Finset (Fin R)) := {A ∈ 𝒢 | a ∈ A ∧ b ∉ A}
  let 𝒢ba : Finset (Finset (Fin R)) := {A ∈ 𝒢 | a ∉ A ∧ b ∈ A}
  let 𝒢both : Finset (Finset (Fin R)) := {A ∈ 𝒢 | a ∈ A ∧ b ∈ A}
  have hKa : familyRoundLoad 𝒢 a = #𝒢both + #𝒢ab := by
    rw [familyRoundLoad_apply, ← card_union_of_disjoint]
    · congr 1; ext A; simp only [𝒢both, 𝒢ab, mem_union, mem_filter]; tauto
    · rw [disjoint_left]; intro A h1 h2
      simp only [𝒢both, 𝒢ab, mem_filter] at h1 h2; exact h2.2.2 h1.2.2
  have hKb : familyRoundLoad 𝒢 b = #𝒢both + #𝒢ba := by
    rw [familyRoundLoad_apply, ← card_union_of_disjoint]
    · congr 1; ext A; simp only [𝒢both, 𝒢ba, mem_union, mem_filter]; tauto
    · rw [disjoint_left]; intro A h1 h2
      simp only [𝒢both, 𝒢ba, mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  have hex : ∃ A ∈ 𝒢ab, (A.erase a ∪ {b}) ∉ 𝒢 := by
    by_contra hall; push Not at hall
    have hinj :
        Set.InjOn (fun A : Finset (Fin R) ↦ A.erase a ∪ {b}) (𝒢ab : Set (Finset (Fin R))) := by
      intro A₁ h₁ A₂ h₂ hEq
      have ha₁ : a ∈ A₁ := (mem_filter.mp h₁).2.1
      have ha₂ : a ∈ A₂ := (mem_filter.mp h₂).2.1
      have herase : A₁.erase a = A₂.erase a := by
        have h := congrArg (fun S : Finset (Fin R) ↦ S.erase b) hEq
        simpa [Finset.erase_union_distrib, Finset.erase_eq_of_notMem,
          (mem_filter.mp h₁).2.2, (mem_filter.mp h₂).2.2] using h
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, herase]
    have hmap : ∀ A ∈ 𝒢ab, A.erase a ∪ {b} ∈ 𝒢ba := fun A hA ↦
      mem_filter.mpr ⟨hall A hA, by simp [hab], by simp⟩
    have hle : #𝒢ab ≤ #𝒢ba := card_le_card_of_injOn (fun A ↦ A.erase a ∪ {b}) hmap hinj
    omega
  rcases hex with ⟨A, hAab, hA'𝒢⟩
  rcases mem_filter.mp hAab with ⟨hA𝒢, haA, hbA⟩
  let A' : Finset (Fin R) := A.erase a ∪ {b}
  let 𝒢' : Finset (Finset (Fin R)) := 𝒢.erase A ∪ {A'}
  have hA'eq : A' = insert b (A.erase a) := by simp [A']
  have h𝒢'eq : 𝒢' = insert A' (𝒢.erase A) := by simp [𝒢']
  have hAw : #A = w := (mem_powersetCard.mp (h𝒢 hA𝒢)).2
  have hbNotErase : b ∉ A.erase a := fun hb ↦ hbA (mem_of_mem_erase hb)
  have hA'card : #A' = w := by
    have h1 : 1 ≤ #A := card_pos.mpr ⟨a, haA⟩
    rw [hA'eq, card_insert_of_notMem hbNotErase, card_erase_of_mem haA]; omega
  have h𝒢'sub : 𝒢' ⊆ univ.powersetCard w := fun S hS ↦ by
    rw [h𝒢'eq] at hS
    rcases mem_insert.mp hS with rfl | hS'
    · exact mem_powersetCard.mpr ⟨subset_univ _, hA'card⟩
    · exact h𝒢 (mem_of_mem_erase hS')
  have hA'notErase : A' ∉ 𝒢.erase A := fun h ↦ hA'𝒢 (mem_of_mem_erase h)
  have h𝒢'card : #𝒢' = #𝒢 := by
    have h1 : 1 ≤ #𝒢 := card_pos.mpr ⟨A, hA𝒢⟩
    rw [h𝒢'eq, card_insert_of_notMem hA'notErase, card_erase_of_mem hA𝒢]; omega
  have hload_rel : ∀ r : Fin R,
      familyRoundLoad 𝒢' r + (if r ∈ A then 1 else 0) =
        familyRoundLoad 𝒢 r + (if r ∈ A' then 1 else 0) := fun r ↦ by
    have h1 : familyRoundLoad 𝒢 r =
        (if r ∈ A then 1 else 0) + ∑ S ∈ 𝒢.erase A, if r ∈ S then 1 else 0 := by
      rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter]
      exact (Finset.add_sum_erase 𝒢 (fun S ↦ if r ∈ S then 1 else 0) hA𝒢).symm
    have h2 : familyRoundLoad 𝒢' r =
        (if r ∈ A' then 1 else 0) + ∑ S ∈ 𝒢.erase A, if r ∈ S then 1 else 0 := by
      rw [familyRoundLoad_apply, card_eq_sum_ones, sum_filter, h𝒢'eq]
      exact Finset.sum_insert hA'notErase
    omega
  have haA' : a ∉ A' := by simp [A', hab]
  have hbA' : b ∈ A' := by simp [A']
  have hKa' : familyRoundLoad 𝒢' a = familyRoundLoad 𝒢 a - 1 := by
    have := hload_rel a; split_ifs at this; omega
  have hKb' : familyRoundLoad 𝒢' b = familyRoundLoad 𝒢 b + 1 := by
    have := hload_rel b; split_ifs at this; omega
  have hother : ∀ r : Fin R, r ≠ a → r ≠ b → familyRoundLoad 𝒢' r = familyRoundLoad 𝒢 r := by
    intro r hra hrb
    have hrA' : r ∈ A' ↔ r ∈ A := by simp [A', hra, hrb]
    have := hload_rel r; split_ifs at this <;> simp_all
  have hpot_split : ∀ ℋ : Finset (Finset (Fin R)),
      loadPotential ℋ = familyRoundLoad ℋ a ^ 2 + familyRoundLoad ℋ b ^ 2 +
        ∑ r ∈ (univ.erase a).erase b, familyRoundLoad ℋ r ^ 2 := fun ℋ ↦ by
    rw [loadPotential_apply,
      ← Finset.add_sum_erase univ (fun r ↦ familyRoundLoad ℋ r ^ 2) (mem_univ a),
      ← Finset.add_sum_erase (univ.erase a) (fun r ↦ familyRoundLoad ℋ r ^ 2)
        (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
    ring
  have hsum_rest :
      ∑ r ∈ (univ.erase a).erase b, familyRoundLoad 𝒢' r ^ 2 =
        ∑ r ∈ (univ.erase a).erase b, familyRoundLoad 𝒢 r ^ 2 :=
    sum_congr rfl fun r hr ↦ by
      rw [hother r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1]
  have hpot :
      loadPotential 𝒢' + 2 * (familyRoundLoad 𝒢 a - familyRoundLoad 𝒢 b - 1) =
        loadPotential 𝒢 := by
    rw [hpot_split 𝒢', hpot_split 𝒢, hsum_rest, hKa', hKb']
    zify [show 1 ≤ familyRoundLoad 𝒢 a by omega,
      show familyRoundLoad 𝒢 b ≤ familyRoundLoad 𝒢 a by omega,
      show 1 ≤ familyRoundLoad 𝒢 a - familyRoundLoad 𝒢 b by omega]
    ring
  have hlt : loadPotential 𝒢' < loadPotential 𝒢 := by
    have hpos : 0 < 2 * (familyRoundLoad 𝒢 a - familyRoundLoad 𝒢 b - 1) := by omega
    omega
  exact ⟨A, hA𝒢, haA, hbA, hA'𝒢, h𝒢'sub, h𝒢'card, hKa', hKb', hother, hpot, hlt⟩

/-- Existence of an almost-regular constant-weight family (`\label{eq:almost_regular_load}`):
whenever `M ≤ R.choose w`, there exists `𝒢 ⊆ univ.powersetCard w` of size `M` such that
`K_a(𝒢) ≤ K_b(𝒢) + 1` for all `a, b : Fin R`. -/
theorem exists_almost_regular_family {R w M : ℕ} (hMR : M ≤ R.choose w) :
    ∃ 𝒢 ⊆ univ.powersetCard w, #𝒢 = M ∧
      ∀ a b : Fin R, familyRoundLoad 𝒢 a ≤ familyRoundLoad 𝒢 b + 1 := by
  let 𝒮 : Finset (Finset (Finset (Fin R))) := (univ.powersetCard w).powersetCard M
  have hcardU : #(univ.powersetCard w : Finset (Finset (Fin R))) = R.choose w := by simp
  have hne : 𝒮.Nonempty := by
    rcases Finset.exists_subset_card_eq (hMR.trans_eq hcardU.symm) with ⟨𝒢₀, hsub, hcard⟩
    exact ⟨𝒢₀, mem_powersetCard.mpr ⟨hsub, hcard⟩⟩
  rcases Finset.exists_mem_eq_inf' hne loadPotential with ⟨𝒢, h𝒢𝒮, hmin⟩
  rcases mem_powersetCard.mp h𝒢𝒮 with ⟨h𝒢sub, h𝒢card⟩
  refine ⟨𝒢, h𝒢sub, h𝒢card, fun a b ↦ ?_⟩
  by_contra hbad
  have hload : familyRoundLoad 𝒢 b + 2 ≤ familyRoundLoad 𝒢 a := by omega
  rcases exchange_step_decreases_loadPotential h𝒢sub hload with
    ⟨A, _, _, _, _, h𝒢'sub, h𝒢'card, _, _, _, _, hlt⟩
  have h𝒢'𝒮 : (𝒢.erase A ∪ {A.erase a ∪ {b}}) ∈ 𝒮 :=
    mem_powersetCard.mpr ⟨h𝒢'sub, h𝒢'card.trans h𝒢card⟩
  have hle : loadPotential 𝒢 ≤ loadPotential (𝒢.erase A ∪ {A.erase a ∪ {b}}) := by
    rw [← hmin]; exact Finset.inf'_le loadPotential h𝒢'𝒮
  omega

/-- Peak-to-minimum gap `\label{eq:almost_regular_load}`: `max_r f(r) - min_r f(r) ≤ 1`. -/
theorem sup'_sub_inf'_le_one {R : ℕ} (hR : 1 ≤ R) {f : Fin R → ℕ}
    (hbal : ∀ a b : Fin R, f a ≤ f b + 1) :
    univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ f - univ.inf' ⟨⟨0, hR⟩, mem_univ _⟩ f ≤ 1 := by
  let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hne f with ⟨a, _, ha⟩
  rcases Finset.exists_mem_eq_inf' hne f with ⟨b, _, hb⟩
  have h := hbal a b
  rw [← ha, ← hb] at h
  omega

/-- Division-based round-load distribution (`\label{eq:load_division}`): for `1 ≤ R`, any
almost-regular weight-`w` family of size `M` has `s = (M * w) % R` rounds of load `u + 1` and
`R - s` rounds of load `u = (M * w) / R`. -/
theorem almost_regular_load_distribution {R w M : ℕ} (hR : 1 ≤ R)
    {𝒢 : Finset (Finset (Fin R))} (h𝒢 : 𝒢 ⊆ univ.powersetCard w) (hcard : #𝒢 = M)
    (hbal : ∀ a b : Fin R, familyRoundLoad 𝒢 a ≤ familyRoundLoad 𝒢 b + 1) :
    let u := (M * w) / R
    let s := (M * w) % R
    s < R ∧
      M * w = u * R + s ∧
      #{r : Fin R | familyRoundLoad 𝒢 r = u + 1} = s ∧
      #{r : Fin R | familyRoundLoad 𝒢 r = u} = R - s ∧
      ∀ r : Fin R, familyRoundLoad 𝒢 r = u ∨ familyRoundLoad 𝒢 r = u + 1 := by
  have hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  rcases Finset.exists_mem_eq_inf' hne (familyRoundLoad 𝒢) with ⟨r₀, _, hr₀⟩
  set m : ℕ := familyRoundLoad 𝒢 r₀
  have hm_le : ∀ r : Fin R, m ≤ familyRoundLoad 𝒢 r := fun r ↦
    calc m = univ.inf' hne (familyRoundLoad 𝒢) := hr₀.symm
      _ ≤ familyRoundLoad 𝒢 r := Finset.inf'_le (familyRoundLoad 𝒢) (mem_univ r)
  have hle_m1 : ∀ r : Fin R, familyRoundLoad 𝒢 r ≤ m + 1 := fun r ↦ hbal r r₀
  let S₁ : Finset (Fin R) := univ.filter fun r ↦ familyRoundLoad 𝒢 r = m + 1
  let S₀ : Finset (Fin R) := univ.filter fun r ↦ familyRoundLoad 𝒢 r = m
  have hdisj : Disjoint S₁ S₀ := by
    rw [disjoint_left]; intro r h1 h0
    simp only [S₁, S₀, mem_filter] at h1 h0; omega
  have hunion : S₁ ∪ S₀ = univ := by
    ext r
    simp only [S₁, S₀, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have h1 := hm_le r; have h2 := hle_m1 r; omega
  have hcard_sum : #S₁ + #S₀ = R := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hr₀_not_S₁ : r₀ ∉ S₁ := by simp only [S₁, mem_filter, mem_univ, true_and]; omega
  have hS₁_lt : #S₁ < R := by
    simpa using card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S₁, fun h ↦ hr₀_not_S₁ (h ▸ mem_univ r₀)⟩)
  have hsum_split : ∑ r : Fin R, familyRoundLoad 𝒢 r = #S₁ * (m + 1) + #S₀ * m := by
    rw [← hunion, sum_union hdisj,
      sum_congr rfl fun r hr ↦ (mem_filter.mp hr).2, sum_const, smul_eq_mul,
      sum_congr rfl fun r hr ↦ (mem_filter.mp hr).2, sum_const, smul_eq_mul]
  have hMw_eq : M * w = R * m + #S₁ := by
    calc M * w = ∑ r : Fin R, familyRoundLoad 𝒢 r := by rw [sum_familyRoundLoad_eq h𝒢, hcard]
      _ = #S₁ * (m + 1) + #S₀ * m := hsum_split
      _ = (#S₁ + #S₀) * m + #S₁ := by ring
      _ = R * m + #S₁ := by rw [hcard_sum]
  have hu : (M * w) / R = m := by
    rw [hMw_eq, Nat.mul_add_div hR, Nat.div_eq_of_lt hS₁_lt, add_zero]
  have hs : (M * w) % R = #S₁ := by
    rw [hMw_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hS₁_lt]
  refine ⟨Nat.mod_lt _ hR, ?_, by simpa [S₁, hu] using hs.symm, ?_, ?_⟩
  · have hdm := Nat.div_add_mod (M * w) R; linarith [mul_comm R ((M * w) / R)]
  · have h0 : #S₀ = R - #S₁ := by omega
    simpa [S₀, hu, hs] using h0
  · intro r; have h1 := hm_le r; have h2 := hle_m1 r; rw [hu]; omega

/-- Lower bound of `\label{eq:optimal_peak_load}`: every `M`-element weight-`w` family has peak
round load at least `⌈M * w / R⌉`. -/
theorem ceil_div_le_max_familyRoundLoad {R w M : ℕ} (hR : 1 ≤ R)
    {𝒢 : Finset (Finset (Fin R))} (h𝒢 : 𝒢 ⊆ univ.powersetCard w) (hcard : #𝒢 = M) :
    (M * w + R - 1) / R ≤ univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ (familyRoundLoad 𝒢) := by
  let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  let Kmax : ℕ := univ.sup' hne (familyRoundLoad 𝒢)
  have hmul : M * w ≤ Kmax * R := by
    calc M * w = ∑ r : Fin R, familyRoundLoad 𝒢 r := by rw [sum_familyRoundLoad_eq h𝒢, hcard]
      _ ≤ ∑ _ : Fin R, Kmax :=
        sum_le_sum fun r _ ↦ Finset.le_sup' (familyRoundLoad 𝒢) (mem_univ r)
      _ = Kmax * R := by simp [mul_comm]
  exact (add_sub_one_div_le_iff hR).2 hmul

/-- Equality in `\label{eq:optimal_peak_load}`: an almost-regular family attains the exact peak
load `⌈M * w / R⌉ = (M * w + R - 1) / R`. -/
theorem max_familyRoundLoad_eq_ceil_div_of_almost_regular {R w M : ℕ} (hR : 1 ≤ R)
    {𝒢 : Finset (Finset (Fin R))} (h𝒢 : 𝒢 ⊆ univ.powersetCard w) (hcard : #𝒢 = M)
    (hbal : ∀ a b : Fin R, familyRoundLoad 𝒢 a ≤ familyRoundLoad 𝒢 b + 1) :
    univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ (familyRoundLoad 𝒢) = (M * w + R - 1) / R := by
  let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  apply le_antisymm _ (ceil_div_le_max_familyRoundLoad hR h𝒢 hcard)
  rcases almost_regular_load_distribution hR h𝒢 hcard hbal with ⟨_, hdiv, _, _, hcases⟩
  set u : ℕ := (M * w) / R
  set s : ℕ := (M * w) % R
  by_cases hs0 : s = 0
  · have hle : ∀ r : Fin R, familyRoundLoad 𝒢 r ≤ u := fun r ↦ by
      rcases hcases r with h | h
      · exact le_of_eq h
      · have hpos : 0 < #{r' : Fin R | familyRoundLoad 𝒢 r' = u + 1} :=
          card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, h⟩⟩
        omega
    have hsup := Finset.sup'_le hne (familyRoundLoad 𝒢) fun r _ ↦ hle r
    have hMw : M * w = R * u := by
      have hdm := Nat.div_add_mod (M * w) R
      rw [show M * w % R = 0 from hs0, add_zero] at hdm; exact hdm.symm
    have hadd : R * u + R - 1 = R * u + (R - 1) := by omega
    rw [hMw, hadd, Nat.mul_add_div hR, Nat.div_eq_of_lt (by omega : R - 1 < R), add_zero]
    exact hsup
  · have hsup : univ.sup' hne (familyRoundLoad 𝒢) ≤ u + 1 :=
      Finset.sup'_le hne (familyRoundLoad 𝒢) fun r _ ↦ by rcases hcases r with h | h <;> omega
    have hMw : M * w + R - 1 = R * (u + 1) + (s - 1) := by
      have hdiv' : M * w = u * R + s := hdiv
      zify [hR, Nat.one_le_iff_ne_zero.mpr hs0, show 1 ≤ M * w + R by omega] at hdiv' ⊢
      linarith
    rw [hMw, Nat.mul_add_div hR, Nat.div_eq_of_lt (by omega : s - 1 < R), add_zero]
    exact hsup

/-- Lemma 2 (`\label{lem:almost_regular_cw}`): for `1 ≤ R` and `1 ≤ M ≤ R.choose w`, there
exists an `M`-element weight-`w` family satisfying `\label{eq:almost_regular_load}`, total load
`M * w`, `\label{eq:load_division}`, and minimax optimal peak load `\label{eq:optimal_peak_load}`.
-/
theorem almost_regular_constant_weight_family {R w M : ℕ} (hR : 1 ≤ R)
    (_hM : 1 ≤ M) (hMR : M ≤ R.choose w) :
    ∃ 𝒢 ⊆ univ.powersetCard w,
      #𝒢 = M ∧
      (∀ a b : Fin R, familyRoundLoad 𝒢 a ≤ familyRoundLoad 𝒢 b + 1) ∧
      ∑ r : Fin R, familyRoundLoad 𝒢 r = M * w ∧
      (let u := (M * w) / R
       let s := (M * w) % R
       s < R ∧ M * w = u * R + s ∧
         #{r : Fin R | familyRoundLoad 𝒢 r = u + 1} = s ∧
         #{r : Fin R | familyRoundLoad 𝒢 r = u} = R - s ∧
         ∀ r : Fin R, familyRoundLoad 𝒢 r = u ∨ familyRoundLoad 𝒢 r = u + 1) ∧
      univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ (familyRoundLoad 𝒢) = (M * w + R - 1) / R ∧
      univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ (familyRoundLoad 𝒢) = ⌈(M * w : ℝ) / (R : ℝ)⌉₊ := by
  rcases exists_almost_regular_family hMR with ⟨𝒢, h𝒢, hcard, hbal⟩
  refine ⟨𝒢, h𝒢, hcard, hbal, by rw [sum_familyRoundLoad_eq h𝒢, hcard],
    almost_regular_load_distribution hR h𝒢 hcard hbal,
    max_familyRoundLoad_eq_ceil_div_of_almost_regular hR h𝒢 hcard hbal, ?_⟩
  rw [← Nat.cast_mul, Nat.ceil_div_eq_add_sub_one_div]
  exact max_familyRoundLoad_eq_ceil_div_of_almost_regular hR h𝒢 hcard hbal

/-- Codeword-matrix formulation of Lemma 2 (`\label{lem:almost_regular_cw}`): for `1 ≤ R` and
`1 ≤ M ≤ R.choose w`, there exists a bidirectionally feasible weight-`w` schedule `X` of `M`
distinct codewords satisfying `\label{eq:almost_regular_load}`, `\label{eq:load_division}`, and
`\label{eq:optimal_peak_load}`. -/
theorem exists_almost_regular_cw_schedule {R w M : ℕ} (hR : 1 ≤ R)
    (hM : 1 ≤ M) (hMR : M ≤ R.choose w) :
    ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      Function.Injective (nodeCodeword X) ∧
      IsConstantWeight w X ∧
      IsBidirectionallyFeasible X ∧
      (∀ a b : Fin R, roundLoad X a ≤ roundLoad X b + 1) ∧
      ∑ r : Fin R, roundLoad X r = M * w ∧
      (let u := (M * w) / R
       let s := (M * w) % R
       s < R ∧ M * w = u * R + s ∧
         #{r : Fin R | roundLoad X r = u + 1} = s ∧
         #{r : Fin R | roundLoad X r = u} = R - s ∧
         ∀ r : Fin R, roundLoad X r = u ∨ roundLoad X r = u + 1) ∧
      univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ (roundLoad X) = (M * w + R - 1) / R ∧
      univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ (roundLoad X) = ⌈(M * w : ℝ) / (R : ℝ)⌉₊ := by
  rcases almost_regular_constant_weight_family hR hM hMR with
    ⟨𝒢, h𝒢, hcard, hbal, hsum, hdiv, hpeak, hpeak_ceil⟩
  have hcard_coe : Fintype.card 𝒢 = M := by simpa using hcard
  let e : Fin M ≃ 𝒢 := (Fintype.equivFinOfCardEq hcard_coe).symm
  let A : Fin M → Finset (Fin R) := fun j ↦ (e j).1
  have hA_inj : Function.Injective A := Subtype.val_injective.comp e.injective
  have hA_card : ∀ j : Fin M, #(A j) = w := fun j ↦ (mem_powersetCard.mp (h𝒢 (e j).2)).2
  have himg : univ.image A = 𝒢 := by
    ext S; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hS ↦ ⟨e.symm ⟨S, hS⟩, by simp [A]⟩⟩
  let X : Matrix (Fin R) (Fin M) (Fin 2) := scheduleOfSupports A
  have hload_eq : roundLoad X = familyRoundLoad 𝒢 := by
    ext r; rw [roundLoad_scheduleOfSupports_eq_familyRoundLoad hA_inj r, himg]
  have hbi : IsBidirectionallyFeasible X :=
    isBidirectionallyFeasible_scheduleOfSupports_of_const_card hA_inj hA_card
  have hcw : IsConstantWeight w X :=
    isConstantWeight_iff.mpr fun j ↦ (codewordSupport_nodeCodeword_scheduleOfSupports A j).symm ▸
      hA_card j
  refine ⟨X, injective_nodeCodeword_of_isBidirectionallyFeasible hbi, hcw, hbi, ?_⟩
  rw [hload_eq]; exact ⟨hbal, hsum, hdiv, hpeak, hpeak_ceil⟩

/-- Minimax lower bound for constant-weight schedules (`\label{eq:optimal_peak_load}`): every
length-`R` weight-`w` schedule serving `M` non-reference nodes has peak round load at least
`⌈M * w / R⌉`. -/
theorem ceil_div_le_max_roundLoad_of_cw {R w M : ℕ} (hR : 1 ≤ R)
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hcw : IsConstantWeight w X) :
    (M * w + R - 1) / R ≤ univ.sup' ⟨⟨0, hR⟩, mem_univ _⟩ (roundLoad X) := by
  let hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0, hR⟩, mem_univ _⟩
  let Kmax : ℕ := univ.sup' hne (roundLoad X)
  have hmul : M * w ≤ Kmax * R := by
    calc M * w = ∑ _ : Fin M, w := by simp
      _ = ∑ j : Fin M, #(codewordSupport (nodeCodeword X j)) :=
        sum_congr rfl fun j _ ↦ (isConstantWeight_iff.mp hcw j).symm
      _ = ∑ r : Fin R, roundLoad X r := sum_card_codewordSupport_eq_sum_roundLoad X
      _ ≤ ∑ _ : Fin R, Kmax := sum_le_sum fun r _ ↦ Finset.le_sup' (roundLoad X) (mem_univ r)
      _ = Kmax * R := by simp [mul_comm]
  exact (add_sub_one_div_le_iff hR).2 hmul

/-! ### Theorem 2, Minimum Constant-Weight Round Count, and Corollary 2 -/

/-- Equivalence between `IsConstrainedFeasible 1 KMax X` and bidirectional feasibility plus the
per-round concurrency limit. -/
theorem isConstrainedFeasible_one_iff {R M KMax : ℕ} (X : Matrix (Fin R) (Fin M) (Fin 2)) :
    IsConstrainedFeasible 1 KMax X ↔
      IsBidirectionallyFeasible X ∧ ∀ r : Fin R, roundLoad X r ≤ KMax := by
  rw [isConstrainedFeasible_iff, isBidirectionallyFeasible_iff]

/-- Theorem 2 (`\label{thm:exact_cw_feasibility}`): for `q = 1`, a bidirectionally feasible
length-`R` weight-`w` schedule serving `M` non-reference nodes with `K_r ≤ KMax` exists iff
`M ≤ R.choose w` and `M * w ≤ R * KMax`. -/
theorem exact_cw_feasibility (R w M KMax : ℕ) :
    (∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      IsBidirectionallyFeasible X ∧ IsConstantWeight w X ∧ ∀ r : Fin R, roundLoad X r ≤ KMax) ↔
      M ≤ R.choose w ∧ M * w ≤ R * KMax := by
  constructor
  · rintro ⟨X, hbi, hcw, hload⟩
    have hinj : Function.Injective fun j : Fin M ↦ codewordSupport (nodeCodeword X j) :=
      injective_codewordSupport_of_isBidirectionallyFeasible hbi
    have hcw' : ∀ j : Fin M, #(codewordSupport (nodeCodeword X j)) = w :=
      isConstantWeight_iff.mp hcw
    have hM_choose : M ≤ R.choose w := by
      have himg_sub :
          (univ.image fun j : Fin M ↦ codewordSupport (nodeCodeword X j)) ⊆
            (univ : Finset (Fin R)).powersetCard w := fun A hA ↦ by
        rcases mem_image.mp hA with ⟨j, _, rfl⟩
        exact mem_powersetCard.mpr ⟨subset_univ _, hcw' j⟩
      calc M = #(univ : Finset (Fin M)) := by simp
        _ = #(univ.image fun j : Fin M ↦ codewordSupport (nodeCodeword X j)) :=
          (card_image_of_injective univ hinj).symm
        _ ≤ #((univ : Finset (Fin R)).powersetCard w) := card_le_card himg_sub
        _ = R.choose w := by simp
    have hMw : M * w ≤ R * KMax := by
      calc M * w = ∑ _ : Fin M, w := by simp
        _ = ∑ j : Fin M, #(codewordSupport (nodeCodeword X j)) :=
          sum_congr rfl fun j _ ↦ (hcw' j).symm
        _ = ∑ r : Fin R, roundLoad X r := sum_card_codewordSupport_eq_sum_roundLoad X
        _ ≤ ∑ _ : Fin R, KMax := sum_le_sum fun r _ ↦ hload r
        _ = R * KMax := by simp
    exact ⟨hM_choose, hMw⟩
  · rintro ⟨hMR, hMw⟩
    by_cases hM0 : M = 0
    · subst hM0
      refine ⟨scheduleOfSupports Fin.elim0, ?_, ?_, fun r ↦ by simp [roundLoad_apply]⟩
      · rw [isBidirectionallyFeasible_iff]; exact fun j₁ ↦ Fin.elim0 j₁
      · rw [isConstantWeight_iff]; exact fun j ↦ Fin.elim0 j
    · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      by_cases hR0 : R = 0
      · subst hR0
        have hw0 : w = 0 := by
          by_contra hwne
          have h0 : Nat.choose 0 w = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hwne)
          omega
        subst hw0
        have hM1_eq : M = 1 := by
          have : M ≤ 1 := by simpa using hMR
          omega
        subst hM1_eq
        refine ⟨scheduleOfSupports (fun _ ↦ ∅), ?_, ?_, fun r ↦ Fin.elim0 r⟩
        · rw [isBidirectionallyFeasible_iff]; intro j₁ j₂ hne; omega
        · rw [isConstantWeight_iff]; intro j; simp
      · have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR0
        rcases exists_almost_regular_cw_schedule hR1 hM1 hMR with
          ⟨X, _, hcw, hbi, _, _, _, hpeak, _⟩
        refine ⟨X, hbi, hcw, fun r ↦ ?_⟩
        have hle_peak := Finset.le_sup' (roundLoad X) (mem_univ r)
        have hpeak_le : (M * w + R - 1) / R ≤ KMax :=
          (add_sub_one_div_le_iff hR1).2 (by simpa [mul_comm] using hMw)
        omega

/-- Equivalent `IsConstrainedFeasible 1 KMax` statement of Theorem 2
(`\label{thm:exact_cw_feasibility}`). -/
theorem exact_cw_constrained_feasibility (R w M KMax : ℕ) :
    (∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      IsConstrainedFeasible 1 KMax X ∧ IsConstantWeight w X) ↔
      M ≤ R.choose w ∧ M * w ≤ R * KMax := by
  rw [← exact_cw_feasibility R w M KMax]
  exact ⟨fun ⟨X, hcon, hcw⟩ ↦
      ⟨X, (isConstrainedFeasible_one_iff X).1 hcon |>.1, hcw,
        (isConstrainedFeasible_one_iff X).1 hcon |>.2⟩,
    fun ⟨X, hbi, hcw, hload⟩ ↦ ⟨X, (isConstrainedFeasible_one_iff X).2 ⟨hbi, hload⟩, hcw⟩⟩

/-- Equivalence `\label{eq:exact_cw_round}` identifying `constantWeightMinRounds M KMax` with the
smallest `R ≥ 1` admitting a constant-weight schedule with `1 ≤ w ≤ R`. -/
theorem constantWeightMinRounds_eq_sInf_feasible (M KMax : ℕ) :
    constantWeightMinRounds M KMax =
      sInf {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
        IsBidirectionallyFeasible X ∧ IsConstantWeight w X ∧
          ∀ r : Fin R, roundLoad X r ≤ KMax} := by
  rw [constantWeightMinRounds_def]; dsimp only
  have hset :
      {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax} =
        {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
          IsBidirectionallyFeasible X ∧ IsConstantWeight w X ∧
            ∀ r : Fin R, roundLoad X r ≤ KMax} := by
    ext R; simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ exists_congr fun w ↦
      and_congr_right fun _ ↦ (exact_cw_feasibility R w M KMax).symm
  rw [hset]

/-- For `1 ≤ KMax`, `constantWeightMinRounds M KMax` is attained by an explicit feasible
constant-weight schedule with weight `w ∈ Icc 1 (constantWeightMinRounds M KMax)`. -/
theorem constantWeightMinRounds_mem {M KMax : ℕ} (hK : 1 ≤ KMax) :
    1 ≤ constantWeightMinRounds M KMax ∧
      ∃ w ∈ Icc 1 (constantWeightMinRounds M KMax),
        ∃ X : Matrix (Fin (constantWeightMinRounds M KMax)) (Fin M) (Fin 2),
          IsBidirectionallyFeasible X ∧ IsConstantWeight w X ∧
            ∀ r : Fin (constantWeightMinRounds M KMax), roundLoad X r ≤ KMax := by
  let S : Set ℕ :=
    {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, ∃ X : Matrix (Fin R) (Fin M) (Fin 2),
      IsBidirectionallyFeasible X ∧ IsConstantWeight w X ∧ ∀ r : Fin R, roundLoad X r ≤ KMax}
  have hne : S.Nonempty := by
    by_cases hM0 : M = 0
    · exact ⟨1, le_rfl, 1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
        (exact_cw_feasibility 1 1 M KMax).2 ⟨by simp [hM0], by simp [hM0]⟩⟩
    · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      exact ⟨M, hM1, 1, mem_Icc.mpr ⟨le_rfl, hM1⟩,
        (exact_cw_feasibility M 1 M KMax).2 ⟨by simp, Nat.mul_le_mul_left M hK⟩⟩
  have hmem := Nat.sInf_mem hne; dsimp only [S] at hmem
  rw [← constantWeightMinRounds_eq_sInf_feasible M KMax] at hmem; exact hmem

/-- Any feasible constant-weight schedule with `1 ≤ R` and `w ∈ Icc 1 R` bounds
`constantWeightMinRounds M KMax` from above. -/
theorem constantWeightMinRounds_le_of_feasible {R w M KMax : ℕ} (hR : 1 ≤ R) (hw : w ∈ Icc 1 R)
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hbi : IsBidirectionallyFeasible X)
    (hcw : IsConstantWeight w X) (hload : ∀ r : Fin R, roundLoad X r ≤ KMax) :
    constantWeightMinRounds M KMax ≤ R := by
  rw [constantWeightMinRounds_eq_sInf_feasible]
  exact Nat.sInf_le ⟨hR, w, hw, X, hbi, hcw, hload⟩

/-- Specification `\label{eq:exact_cw_round}`: for `1 ≤ KMax`, `constantWeightMinRounds M KMax`
is the minimum `R ≥ 1` admitting a feasible constant-weight schedule with `w ∈ Icc 1 R`. -/
theorem constantWeightMinRounds_spec {M KMax : ℕ} (hK : 1 ≤ KMax) :
    (1 ≤ constantWeightMinRounds M KMax ∧
      ∃ w ∈ Icc 1 (constantWeightMinRounds M KMax),
        ∃ X : Matrix (Fin (constantWeightMinRounds M KMax)) (Fin M) (Fin 2),
          IsBidirectionallyFeasible X ∧ IsConstantWeight w X ∧
            ∀ r : Fin (constantWeightMinRounds M KMax), roundLoad X r ≤ KMax) ∧
    ∀ R w : ℕ, 1 ≤ R → w ∈ Icc 1 R →
      (∃ X : Matrix (Fin R) (Fin M) (Fin 2),
        IsBidirectionallyFeasible X ∧ IsConstantWeight w X ∧
          ∀ r : Fin R, roundLoad X r ≤ KMax) →
      constantWeightMinRounds M KMax ≤ R :=
  ⟨constantWeightMinRounds_mem hK, fun _ _ hR hw ⟨_, hbi, hcw, hload⟩ ↦
    constantWeightMinRounds_le_of_feasible hR hw hbi hcw hload⟩

/-- For `1 ≤ M` and `1 ≤ KMax`, `constantWeightMinRounds M KMax ≤ M`. -/
theorem constantWeightMinRounds_le_self {M KMax : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ KMax) :
    constantWeightMinRounds M KMax ≤ M := by
  rw [constantWeightMinRounds_def]
  exact Nat.sInf_le ⟨hM, 1, mem_Icc.mpr ⟨le_rfl, hM⟩, by simp, Nat.mul_le_mul_left M hK⟩

/-- Universal ceiling lower bound `(M + KMax - 1) / KMax ≤ constantWeightMinRounds M KMax` for
`1 ≤ M` and `1 ≤ KMax`. -/
theorem ceil_div_le_constantWeightMinRounds {M KMax : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ KMax) :
    (M + KMax - 1) / KMax ≤ constantWeightMinRounds M KMax := by
  have hmem : constantWeightMinRounds M KMax ∈
      {R : ℕ | 1 ≤ R ∧ ∃ w ∈ Icc 1 R, M ≤ R.choose w ∧ M * w ≤ R * KMax} := by
    rw [constantWeightMinRounds_def]
    exact Nat.sInf_mem ⟨M, hM, 1, mem_Icc.mpr ⟨le_rfl, hM⟩, by simp, Nat.mul_le_mul_left M hK⟩
  rcases hmem with ⟨_, w, hw, _, hMw⟩
  have hle : M ≤ constantWeightMinRounds M KMax * KMax :=
    ((mul_one M).symm.trans_le (Nat.mul_le_mul_left M (mem_Icc.mp hw).1)).trans hMw
  exact (add_sub_one_div_le_iff hK).2 hle

/-- Corollary 2 (`\label{cor:complete_cw_layer}`), combinatorial form: in the complete
length-`R` weight-`w` family (`1 ≤ w`), every round belongs to `(R - 1).choose (w - 1)` subsets.
-/
theorem familyRoundLoad_powersetCard {R w : ℕ} (hw : 1 ≤ w) (r : Fin R) :
    familyRoundLoad (univ.powersetCard w) r = (R - 1).choose (w - 1) := by
  rw [familyRoundLoad_apply]
  have hbij :
      #{A ∈ (univ : Finset (Fin R)).powersetCard w | r ∈ A} =
        #((univ.erase r).powersetCard (w - 1)) := by
    refine Finset.card_bij (fun A _ ↦ A.erase r) ?_ ?_ ?_
    · intro A hA
      rcases mem_filter.mp hA with ⟨hAp, hrA⟩
      rw [mem_powersetCard] at hAp ⊢
      exact ⟨fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩,
        by rw [card_erase_of_mem hrA, hAp.2]⟩
    · intro A₁ h₁ A₂ h₂ hEq
      rw [← Finset.insert_erase (mem_filter.mp h₁).2, ← Finset.insert_erase (mem_filter.mp h₂).2,
        hEq]
    · intro B hB
      rw [mem_powersetCard] at hB
      have hrB : r ∉ B := fun hr ↦ (mem_erase.mp (hB.1 hr)).1 rfl
      refine ⟨insert r B, ?_, Finset.erase_insert hrB⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, mem_insert_self r B⟩
      rw [card_insert_of_notMem hrB, hB.2]; omega
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]

/-- Exact integer identity `R * K_r = w * R.choose w` for the complete length-`R` weight-`w`
family. -/
theorem mul_familyRoundLoad_powersetCard {R w : ℕ} (r : Fin R) :
    R * familyRoundLoad (univ.powersetCard w) r = w * R.choose w := by
  by_cases hw0 : w = 0
  · subst hw0; simp [familyRoundLoad_apply, powersetCard_zero]
  · have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw0
    have hR1 : 1 ≤ R := Fin.pos r
    rw [familyRoundLoad_powersetCard hw1 r]
    have h := Nat.add_one_mul_choose_eq (R - 1) (w - 1)
    rw [show R - 1 + 1 = R by omega, show w - 1 + 1 = w by omega, mul_comm (R.choose w) w] at h
    exact h

/-- Real-valued formula `K_r = (w / R) * R.choose w` (`\label{cor:complete_cw_layer}`) for the
complete length-`R` weight-`w` family. -/
theorem familyRoundLoad_powersetCard_real {R w : ℕ} (r : Fin R) :
    (familyRoundLoad (univ.powersetCard w) r : ℝ) =
      (w : ℝ) / (R : ℝ) * (R.choose w : ℝ) := by
  have hRpos : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos r))
  have hnat : (R : ℝ) * (familyRoundLoad (univ.powersetCard w) r : ℝ) =
      (w : ℝ) * (R.choose w : ℝ) := by exact_mod_cast mul_familyRoundLoad_powersetCard r
  rw [div_mul_eq_mul_div, eq_div_iff hRpos, mul_comm _ (R : ℝ)]
  exact hnat

private lemma scheduleFamily_eq_powersetCard_of_injective {R w M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hinj : Function.Injective (nodeCodeword X))
    (hcw : IsConstantWeight w X) (hM : M = R.choose w) :
    scheduleFamily X = (univ : Finset (Fin R)).powersetCard w := by
  have hcw' : ∀ j : Fin M, #(codewordSupport (nodeCodeword X j)) = w :=
    isConstantWeight_iff.mp hcw
  have hsupp : Function.Injective fun j : Fin M ↦ codewordSupport (nodeCodeword X j) :=
    codewordSupport_injective.comp hinj
  apply Finset.eq_of_subset_of_card_le
  · intro A hA
    rcases mem_scheduleFamily.mp hA with ⟨j, rfl⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, hcw' j⟩
  · rw [scheduleFamily_def, card_image_of_injective univ hsupp, card_univ, Fintype.card_fin,
      card_powersetCard, card_univ, Fintype.card_fin, hM]

/-- Corollary 2 (`\label{cor:complete_cw_layer}`): when `M = R.choose w` distinct weight-`w`
codewords are assigned, every round has `K_r = (w / R) * R.choose w` transmitters. -/
theorem complete_cw_layer_roundLoad {R w M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    (hinj : Function.Injective (nodeCodeword X)) (hcw : IsConstantWeight w X)
    (hM : M = R.choose w) (r : Fin R) :
    R * roundLoad X r = w * R.choose w ∧
      (roundLoad X r : ℝ) = (w : ℝ) / (R : ℝ) * (R.choose w : ℝ) := by
  rw [roundLoad_eq_familyRoundLoad_of_injective hinj r,
    scheduleFamily_eq_powersetCard_of_injective hinj hcw hM]
  exact ⟨mul_familyRoundLoad_powersetCard r, familyRoundLoad_powersetCard_real r⟩

/-- Binomial-coefficient form `K_r = (R - 1).choose (w - 1)` of Corollary 2
(`\label{cor:complete_cw_layer}`) for `1 ≤ w`. -/
theorem complete_cw_layer_roundLoad_eq_choose {R w M : ℕ} {X : Matrix (Fin R) (Fin M) (Fin 2)}
    (hw : 1 ≤ w) (hinj : Function.Injective (nodeCodeword X)) (hcw : IsConstantWeight w X)
    (hM : M = R.choose w) (r : Fin R) :
    roundLoad X r = (R - 1).choose (w - 1) := by
  rw [roundLoad_eq_familyRoundLoad_of_injective hinj r,
    scheduleFamily_eq_powersetCard_of_injective hinj hcw hM, familyRoundLoad_powersetCard hw r]

/-- Corollary 2 (`\label{cor:complete_cw_layer}`) assuming bidirectional feasibility (`q = 1`)
instead of explicit codeword injectivity. -/
theorem complete_cw_layer_roundLoad_of_feasible {R w M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hbi : IsBidirectionallyFeasible X)
    (hcw : IsConstantWeight w X) (hM : M = R.choose w) (r : Fin R) :
    R * roundLoad X r = w * R.choose w ∧
      (roundLoad X r : ℝ) = (w : ℝ) / (R : ℝ) * (R.choose w : ℝ) :=
  complete_cw_layer_roundLoad (injective_nodeCodeword_of_isBidirectionallyFeasible hbi) hcw hM r

/-- Binomial-coefficient form of Corollary 2 assuming bidirectional feasibility (`q = 1`) and
`1 ≤ w`. -/
theorem complete_cw_layer_roundLoad_eq_choose_of_feasible {R w M : ℕ}
    {X : Matrix (Fin R) (Fin M) (Fin 2)} (hw : 1 ≤ w) (hbi : IsBidirectionallyFeasible X)
    (hcw : IsConstantWeight w X) (hM : M = R.choose w) (r : Fin R) :
    roundLoad X r = (R - 1).choose (w - 1) :=
  complete_cw_layer_roundLoad_eq_choose hw
    (injective_nodeCodeword_of_isBidirectionallyFeasible hbi) hcw hM r

end Papers.arxiv_2609_33753
