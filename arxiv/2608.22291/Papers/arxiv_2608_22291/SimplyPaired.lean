module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2608_22291.Defs
public import Papers.arxiv_2608_22291.JointPairing

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

/-!
# Simply Paired Partitions of Negative Pairing Rank

This module formalizes Section "Simply paired partitions of negative pairing rank" of
`main.tex` (`arXiv:2608.22291`): simply paired partitions, the
`(A, U)` bijection, the odd-divisor theorem for `E_{\mathrm{sp}}(n) - O_{\mathrm{sp}}(n)`, a
formal power-series `q`-binomial theorem in `R⟦X⟧`, and the odd-overpartition theorem
`M(n) = (1 / 2) * \overline{p}_{\mathrm{odd}}(n)`.

## Main declarations

- `IsSimplyPaired`, `pairedDistinctCount`, `isSimplyPaired_iff_count_eq`, `simplyPairedEquiv`:
  simply paired partitions (multiplicities at most `3`), distinct paired-part count `b(λ)`, and
  their explicit bijection with pairs `(A, U)` of finite sets of positive integers.
- `posFinsetEquivDistincts`, `coeff_distinctAltSumSeries_eq_card_posFinset`: correspondence
  between finite positive-integer subsets with fixed alternating sum and distinct partitions.
- `evenNegRankSimplyPairedCount`, `oddNegRankSimplyPairedCount`, `negRankSimplyPairedCount`,
  `oddDivisorsCount`, `negRankSimplyPairedSignedGF`, `negRankSimplyPairedGF`,
  `odd_divisor_theorem`: odd-divisor theorem
  `E_{\mathrm{sp}}(n) - O_{\mathrm{sp}}(n) = d_{\mathrm{odd}}(n)`.
- `qPochhammer_neg_one_eq_two_mul`, `X_pow_dvd_qPochhammer_mul_qBinomial_partialSum_sub`,
  `qBinomial_powerSeries_identity`: formal `q`-binomial theorem in `R⟦X⟧`.
- `negRankSimplyPairedGF_eq_tsum_sum`,
  `one_add_two_mul_negRankSimplyPairedGF_eq_oddOverpartitionSeries`,
  `two_mul_negRankSimplyPairedCount`, `odd_overpartition_theorem`,
  `odd_overpartition_theorem_field`: odd-overpartition theorem.

## Source correspondence

Formalizes Section "Simply paired partitions of negative pairing rank"
(`eq:distinct-alt-sum`, `thm:odd-divisor`, `eq:M-series`, `thm:odd-overpartition`) of
`main.tex`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2608_22291

/-! ### Simply Paired Partitions and the `(A, U)` Bijection -/

/-- A partition `p : Nat.Partition n` is simply paired if every part occurs at most thrice. -/
@[expose] def IsSimplyPaired {n : ℕ} (p : Nat.Partition n) : Prop := ∀ a, p.parts.count a ≤ 3

/-- Definitional unfolding of `IsSimplyPaired`. -/
theorem isSimplyPaired_def {n : ℕ} (p : Nat.Partition n) :
    IsSimplyPaired p ↔ ∀ a, p.parts.count a ≤ 3 := Iff.rfl

/-- Characterization of `IsSimplyPaired`. -/
@[simp, grind =] theorem isSimplyPaired_iff {n : ℕ} {p : Nat.Partition n} :
    IsSimplyPaired p ↔ ∀ a, p.parts.count a ≤ 3 := Iff.rfl

/-- Constructive decidability of `IsSimplyPaired`. -/
instance instDecidableIsSimplyPaired {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSimplyPaired p) :=
  decidable_of_iff (∀ a ∈ p.parts.toFinset, p.parts.count a ≤ 3) <| by
    rw [isSimplyPaired_iff]
    refine ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
    by_cases ha : a ∈ p.parts.toFinset
    · exact h a ha
    · rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)]; decide

/-- The unique partition of `0` is simply paired. -/
theorem isSimplyPaired_zero (p : Nat.Partition 0) : IsSimplyPaired p := fun _ ↦ by simp

/-- Every distinct-part partition is simply paired. -/
theorem isSimplyPaired_of_mem_distincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) : IsSimplyPaired p := fun a ↦
  (Multiset.nodup_iff_count_le_one.mp (Finset.mem_filter.mp hp).2 a).trans (by decide)

/-- A partition is simply paired iff its multiset of paired parts is nodup. -/
theorem isSimplyPaired_iff_nodup_pairedParts {n : ℕ} {p : Nat.Partition n} :
    IsSimplyPaired p ↔ (pairedParts p).Nodup := by
  rw [isSimplyPaired_iff, Multiset.nodup_iff_count_le_one]
  refine forall_congr' fun a ↦ ?_
  rw [count_pairedParts]; omega

/-- Multiplicity decomposition characterizing simply paired partitions via paired/unpaired
indicators. -/
theorem isSimplyPaired_iff_count_eq {n : ℕ} (p : Nat.Partition n) :
    IsSimplyPaired p ↔
      ∀ a, p.parts.count a =
        2 * (if a ∈ (pairedParts p).toFinset then 1 else 0) +
          (if a ∈ unpairedFinset p then 1 else 0) := by
  constructor
  · intro hp a
    have hnodup := isSimplyPaired_iff_nodup_pairedParts.mp hp
    have hcnt : (pairedParts p).count a = if a ∈ (pairedParts p).toFinset then 1 else 0 := by
      split_ifs with ha
      · exact Multiset.count_eq_one_of_mem hnodup (Multiset.mem_toFinset.mp ha)
      · exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
    rw [parts_eq_two_pairedParts_add_unpaired p a, hcnt]
  · intro h a; have ha := h a; split_ifs at ha <;> omega

/-- The number `b(λ)` of distinct parts participating in a pair of `p : Nat.Partition n`. -/
@[expose] def pairedDistinctCount {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (pairedParts p).toFinset.card

/-- Definitional unfolding of `pairedDistinctCount`. -/
theorem pairedDistinctCount_def {n : ℕ} (p : Nat.Partition n) :
    pairedDistinctCount p = (pairedParts p).toFinset.card := rfl

/-- The unique partition of `0` has `pairedDistinctCount p = 0`. -/
@[simp] theorem pairedDistinctCount_zero (p : Nat.Partition 0) : pairedDistinctCount p = 0 := by
  rw [pairedDistinctCount_def, pairedParts_zero]; rfl

/-- `(pairedParts p).toFinset` is the finset of parts occurring at least twice in `p`. -/
theorem toFinset_pairedParts {n : ℕ} (p : Nat.Partition n) :
    (pairedParts p).toFinset = p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a := by
  ext a; rw [Multiset.mem_toFinset, mem_pairedParts_iff, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨fun h ↦ ⟨Multiset.count_pos.mp (by omega), h⟩, And.right⟩

/-- `pairingR p` equals `(pairedParts p).toFinset.max.getD 0`. -/
theorem pairingR_eq_max_pairedParts {n : ℕ} (p : Nat.Partition n) :
    pairingR p = (pairedParts p).toFinset.max.getD 0 := by rw [pairingR_def, toFinset_pairedParts]

/-- Explicit bijection between simply paired partitions of `n` and pairs `(A, U)` of finite
sets of positive integers satisfying `2 * ∑ a ∈ A, a + ∑ u ∈ U, u = n`. -/
@[expose] def simplyPairedEquiv (n : ℕ) :
    {p : Nat.Partition n // IsSimplyPaired p} ≃
      {x : Finset ℕ × Finset ℕ //
        (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n} where
  toFun p :=
    ⟨((pairedParts p.1).toFinset, unpairedFinset p.1),
      fun _ ha ↦ pos_of_mem_pairedParts (Multiset.mem_toFinset.mp ha),
      fun _ hu ↦ pos_of_mem_unpairedFinset hu, by
        have hnodup := isSimplyPaired_iff_nodup_pairedParts.mp p.2
        have hsum : ∑ a ∈ (pairedParts p.1).toFinset, a = (pairedParts p.1).sum := by
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
            Multiset.dedup_eq_self.mpr hnodup]
        rw [hsum, two_mul_pairedParts_sum_add_unpaired_sum p.1]⟩
  invFun x :=
    let q : Nat.Partition n :=
      { parts := 2 • x.1.1.val + x.1.2.val
        parts_pos := fun ha ↦ by
          rcases Multiset.mem_add.mp ha with haA | haU
          · rw [two_nsmul] at haA
            rcases Multiset.mem_add.mp haA with h | h <;> exact x.2.1 _ h
          · exact x.2.2.1 _ haU
        parts_sum := by
          rw [Multiset.sum_add, Multiset.sum_nsmul, smul_eq_mul, ← Multiset.map_id' x.1.1.val,
            ← Finset.sum_eq_multiset_sum, ← Multiset.map_id' x.1.2.val,
            ← Finset.sum_eq_multiset_sum]
          exact x.2.2.2 }
    ⟨q, fun a ↦ by
      have hcnt : q.parts.count a = 2 * x.1.1.val.count a + x.1.2.val.count a := by
        change (2 • x.1.1.val + x.1.2.val).count a = _
        rw [Multiset.count_add, Multiset.count_nsmul]
      have hA := Multiset.nodup_iff_count_le_one.mp x.1.1.nodup a
      have hU := Multiset.nodup_iff_count_le_one.mp x.1.2.nodup a
      omega⟩
  left_inv p := by
    refine Subtype.ext (Nat.Partition.ext ?_)
    have hnodup := isSimplyPaired_iff_nodup_pairedParts.mp p.2
    change 2 • (pairedParts p.1).toFinset.val + (unpairedFinset p.1).val = p.1.parts
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    exact (parts_eq_two_nsmul_pairedParts_add_unpaired p.1).symm
  right_inv x := by
    refine Subtype.ext (Prod.ext (Finset.ext fun a ↦ ?_) (Finset.ext fun a ↦ ?_))
    · rw [Multiset.mem_toFinset, mem_pairedParts_iff]
      change 2 ≤ (2 • x.1.1.val + x.1.2.val).count a ↔ a ∈ x.1.1
      rw [Multiset.count_add, Multiset.count_nsmul, ← Finset.mem_val,
        ← Multiset.one_le_count_iff_mem]
      have hA := Multiset.nodup_iff_count_le_one.mp x.1.1.nodup a
      have hU := Multiset.nodup_iff_count_le_one.mp x.1.2.nodup a
      omega
    · rw [mem_unpairedFinset_iff]
      change Odd ((2 • x.1.1.val + x.1.2.val).count a) ↔ a ∈ x.1.2
      rw [Multiset.count_add, Multiset.count_nsmul, Nat.odd_iff, ← Finset.mem_val,
        ← Multiset.one_le_count_iff_mem]
      have hU := Multiset.nodup_iff_count_le_one.mp x.1.2.nodup a
      omega

/-- First set coordinate `A` of `simplyPairedEquiv n p`. -/
@[simp, grind =] theorem simplyPairedEquiv_apply_fst_fst (n : ℕ)
    (p : {p : Nat.Partition n // IsSimplyPaired p}) :
    (simplyPairedEquiv n p).1.1 = (pairedParts p.1).toFinset := rfl

/-- Second set coordinate `U` of `simplyPairedEquiv n p`. -/
@[simp, grind =] theorem simplyPairedEquiv_apply_fst_snd (n : ℕ)
    (p : {p : Nat.Partition n // IsSimplyPaired p}) :
    (simplyPairedEquiv n p).1.2 = unpairedFinset p.1 := rfl

/-- Parts multiset of `(simplyPairedEquiv n).symm x`. -/
@[simp, grind =] theorem simplyPairedEquiv_symm_apply_parts (n : ℕ)
    (x : {x : Finset ℕ × Finset ℕ //
      (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n}) :
    ((simplyPairedEquiv n).symm x).1.parts = 2 • x.1.1.val + x.1.2.val := rfl

/-- `(pairedParts ((simplyPairedEquiv n).symm x).1).toFinset` recovers `x.1.1`. -/
@[simp] theorem pairedParts_toFinset_simplyPairedEquiv_symm (n : ℕ)
    (x : {x : Finset ℕ × Finset ℕ //
      (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n}) :
    (pairedParts ((simplyPairedEquiv n).symm x).1).toFinset = x.1.1 :=
  congrArg (fun y ↦ y.1.1) ((simplyPairedEquiv n).apply_symm_apply x)

/-- `unpairedFinset ((simplyPairedEquiv n).symm x).1` recovers `x.1.2`. -/
@[simp] theorem unpairedFinset_simplyPairedEquiv_symm (n : ℕ)
    (x : {x : Finset ℕ × Finset ℕ //
      (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n}) :
    unpairedFinset ((simplyPairedEquiv n).symm x).1 = x.1.2 :=
  congrArg (fun y ↦ y.1.2) ((simplyPairedEquiv n).apply_symm_apply x)

/-- `pairingR` under `(simplyPairedEquiv n).symm`. -/
@[simp] theorem pairingR_simplyPairedEquiv_symm (n : ℕ)
    (x : {x : Finset ℕ × Finset ℕ //
      (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n}) :
    pairingR ((simplyPairedEquiv n).symm x).1 = x.1.1.max.getD 0 := by
  rw [pairingR_eq_max_pairedParts, pairedParts_toFinset_simplyPairedEquiv_symm]

/-- `pairingR` expressed via `simplyPairedEquiv`. -/
theorem pairingR_eq_simplyPairedEquiv_max (n : ℕ)
    (p : {p : Nat.Partition n // IsSimplyPaired p}) :
    pairingR p.1 = (simplyPairedEquiv n p).1.1.max.getD 0 := by
  rw [simplyPairedEquiv_apply_fst_fst, pairingR_eq_max_pairedParts]

/-- `pairedDistinctCount` under `(simplyPairedEquiv n).symm`. -/
@[simp] theorem pairedDistinctCount_simplyPairedEquiv_symm (n : ℕ)
    (x : {x : Finset ℕ × Finset ℕ //
      (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n}) :
    pairedDistinctCount ((simplyPairedEquiv n).symm x).1 = x.1.1.card := by
  rw [pairedDistinctCount_def, pairedParts_toFinset_simplyPairedEquiv_symm]

/-- `pairedDistinctCount` expressed via `simplyPairedEquiv`. -/
theorem pairedDistinctCount_eq_simplyPairedEquiv_card (n : ℕ)
    (p : {p : Nat.Partition n // IsSimplyPaired p}) :
    pairedDistinctCount p.1 = (simplyPairedEquiv n p).1.1.card := by
  rw [simplyPairedEquiv_apply_fst_fst, pairedDistinctCount_def]

/-- `pairingS` under `(simplyPairedEquiv n).symm`. -/
@[simp] theorem pairingS_simplyPairedEquiv_symm (n : ℕ)
    (x : {x : Finset ℕ × Finset ℕ //
      (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n}) :
    pairingS ((simplyPairedEquiv n).symm x).1 = altSumList (x.1.2.sort (· ≥ ·)) := by
  rw [pairingS_def, unpairedPartsList_def, unpairedFinset_simplyPairedEquiv_symm]

/-- `pairingS` expressed via `simplyPairedEquiv`. -/
theorem pairingS_eq_simplyPairedEquiv_altSum (n : ℕ)
    (p : {p : Nat.Partition n // IsSimplyPaired p}) :
    pairingS p.1 = altSumList ((simplyPairedEquiv n p).1.2.sort (· ≥ ·)) := by
  rw [simplyPairedEquiv_apply_fst_snd, pairingS_def, unpairedPartsList_def]

/-- Characterization of `pairingRank p < 0` via `pairedParts` and `pairingS`. -/
theorem pairingRank_lt_zero_iff {n : ℕ} (p : Nat.Partition n) :
    pairingRank p < 0 ↔ (pairedParts p).toFinset.max.getD 0 < pairingS p := by
  rw [pairingRank_def, pairingR_eq_max_pairedParts, sub_lt_zero, Int.ofNat_lt]

/-- Characterization of `pairingRank < 0` under `(simplyPairedEquiv n).symm`. -/
theorem pairingRank_lt_zero_simplyPairedEquiv_symm_iff (n : ℕ)
    (x : {x : Finset ℕ × Finset ℕ //
      (∀ a ∈ x.1, 0 < a) ∧ (∀ u ∈ x.2, 0 < u) ∧ 2 * (∑ a ∈ x.1, a) + ∑ u ∈ x.2, u = n}) :
    pairingRank ((simplyPairedEquiv n).symm x).1 < 0 ↔
      x.1.1.max.getD 0 < altSumList (x.1.2.sort (· ≥ ·)) := by
  rw [pairingRank_lt_zero_iff, pairedParts_toFinset_simplyPairedEquiv_symm,
    pairingS_simplyPairedEquiv_symm]

/-- For a finset `A` of positive integers and `1 ≤ t`, `A.max.getD 0 < t` iff
`A ⊆ Finset.Ico 1 t`. -/
theorem max_getD_lt_iff_subset_Ico {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) {t : ℕ} (ht : 1 ≤ t) :
    A.max.getD 0 < t ↔ A ⊆ Finset.Ico 1 t := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.max_empty]; change 0 < t ↔ ∅ ⊆ Finset.Ico 1 t; simp; omega
  · rw [← Finset.coe_max' hne]; change A.max' hne < t ↔ A ⊆ Finset.Ico 1 t
    exact ⟨fun hlt a ha ↦ Finset.mem_Ico.mpr ⟨hA a ha, (Finset.le_max' A a ha).trans_lt hlt⟩,
      fun hsub ↦ (Finset.mem_Ico.mp (hsub (Finset.max'_mem A hne))).2⟩

/-- `pairingRank p < 0` holds iff `1 ≤ pairingS p` and
`(pairedParts p).toFinset ⊆ Finset.Ico 1 (pairingS p)`. -/
theorem pairingRank_lt_zero_iff_subset_Ico {n : ℕ} (p : Nat.Partition n) :
    pairingRank p < 0 ↔
      1 ≤ pairingS p ∧ (pairedParts p).toFinset ⊆ Finset.Ico 1 (pairingS p) := by
  rw [pairingRank_lt_zero_iff]
  have hpos : ∀ a ∈ (pairedParts p).toFinset, 0 < a := fun a ha ↦
    pos_of_mem_pairedParts (Multiset.mem_toFinset.mp ha)
  exact ⟨fun hlt ↦ let ht := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
      ⟨ht, (max_getD_lt_iff_subset_Ico hpos ht).mp hlt⟩,
    fun ⟨ht, hsub⟩ ↦ (max_getD_lt_iff_subset_Ico hpos ht).mpr hsub⟩

/-! ### Positive Finsets, Distinct Partitions, and Alternating Sum -/

/-- Equivalence between finite sets `U` of positive integers summing to `m` and distinct-part
partitions of `m`. -/
@[expose] def posFinsetEquivDistincts (m : ℕ) :
    {U : Finset ℕ // (∀ u ∈ U, 0 < u) ∧ ∑ u ∈ U, u = m} ≃
      {δ : Nat.Partition m // δ ∈ Nat.Partition.distincts m} where
  toFun U :=
    ⟨{ parts := U.1.val
       parts_pos := fun ha ↦ U.2.1 _ (Finset.mem_def.mpr ha)
       parts_sum := by
         rw [← Multiset.map_id' U.1.val, ← Finset.sum_eq_multiset_sum]; exact U.2.2 },
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.1.nodup⟩⟩
  invFun δ :=
    ⟨δ.1.parts.toFinset, fun _ hu ↦ δ.1.parts_pos (Multiset.mem_toFinset.mp hu), by
      have hnodup : δ.1.parts.Nodup := (Finset.mem_filter.mp δ.2).2
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup, δ.1.parts_sum]⟩
  left_inv U := Subtype.ext (by ext a; simp)
  right_inv δ := Subtype.ext (Nat.Partition.ext (by
    have hnodup : δ.1.parts.Nodup := (Finset.mem_filter.mp δ.2).2
    change δ.1.parts.toFinset.val = δ.1.parts
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]))

/-- Under `posFinsetEquivDistincts`, `δ.parts` equals `U.1.val`. -/
@[simp] theorem posFinsetEquivDistincts_apply_parts (m : ℕ)
    (U : {U : Finset ℕ // (∀ u ∈ U, 0 < u) ∧ ∑ u ∈ U, u = m}) :
    (posFinsetEquivDistincts m U).1.parts = U.1.val := rfl

/-- Under `(posFinsetEquivDistincts m).symm`, the finset equals `δ.1.parts.toFinset`. -/
@[simp] theorem posFinsetEquivDistincts_symm_apply (m : ℕ)
    (δ : {δ : Nat.Partition m // δ ∈ Nat.Partition.distincts m}) :
    ((posFinsetEquivDistincts m).symm δ).1 = δ.1.parts.toFinset := rfl

/-- `pairingS` of `posFinsetEquivDistincts m U` equals `altSumList (U.1.sort (· ≥ ·))`. -/
@[simp] theorem pairingS_posFinsetEquivDistincts (m : ℕ)
    (U : {U : Finset ℕ // (∀ u ∈ U, 0 < u) ∧ ∑ u ∈ U, u = m}) :
    pairingS (posFinsetEquivDistincts m U).1 = altSumList (U.1.sort (· ≥ ·)) := by
  have hunp : unpairedFinset (posFinsetEquivDistincts m U).1 = U.1 := by
    rw [unpairedFinset_distincts (posFinsetEquivDistincts m U).2]; ext a; simp
  rw [pairingS_def, unpairedPartsList_def, hunp]

/-- Coefficient of `distinctAltSumSeries R t` at `m` counts positive-integer subsets summing to
`m` with alternating sum `t`. -/
theorem coeff_distinctAltSumSeries_eq_card_posFinset (R : Type*) [CommRing R] (t m : ℕ) :
    (distinctAltSumSeries R t).coeff m =
      (#((Finset.Icc 1 m).powerset.filter
        fun U ↦ ∑ u ∈ U, u = m ∧ altSumList (U.sort (· ≥ ·)) = t) : R) := by
  rw [coeff_distinctAltSumSeries]; congr 1
  have e : {δ : Nat.Partition m // δ ∈ Nat.Partition.distincts m ∧ pairingS δ = t} ≃
      {U : Finset ℕ // U ∈ (Finset.Icc 1 m).powerset.filter
        fun U ↦ ∑ u ∈ U, u = m ∧ altSumList (U.sort (· ≥ ·)) = t} :=
    { toFun := fun δ ↦
        let U := (posFinsetEquivDistincts m).symm ⟨δ.1, δ.2.1⟩
        ⟨U.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun u hu ↦ Finset.mem_Icc.mpr
            ⟨U.2.1 u hu,
              U.2.2 ▸ Finset.single_le_sum (f := fun x ↦ x) (fun _ _ ↦ Nat.zero_le _) hu⟩,
          U.2.2, by
            have heq := pairingS_posFinsetEquivDistincts m U
            rw [Subtype.ext_iff.mp ((posFinsetEquivDistincts m).apply_symm_apply ⟨δ.1, δ.2.1⟩)]
              at heq
            exact heq.symm.trans δ.2.2⟩⟩
      invFun := fun U ↦
        let hU := Finset.mem_filter.mp U.2
        let U' : {U : Finset ℕ // (∀ u ∈ U, 0 < u) ∧ ∑ u ∈ U, u = m} :=
          ⟨U.1, fun u hu ↦ (Finset.mem_Icc.mp (Finset.mem_powerset.mp hU.1 hu)).1, hU.2.1⟩
        let δ := posFinsetEquivDistincts m U'
        ⟨δ.1, δ.2, (pairingS_posFinsetEquivDistincts m U').trans hU.2.2⟩
      left_inv := fun δ ↦ Subtype.ext <| by
        dsimp only
        exact congrArg (fun d ↦ d.1)
          ((posFinsetEquivDistincts m).apply_symm_apply ⟨δ.1, δ.2.1⟩)
      right_inv := fun U ↦ Subtype.ext <| by
        dsimp only
        change ((posFinsetEquivDistincts m).symm (posFinsetEquivDistincts m _)).1 = U.1
        rw [(posFinsetEquivDistincts m).symm_apply_apply] }
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Fintype.card_congr e

/-! ### Counting Functions, Generating Series, and the Odd-Divisor Theorem -/

/-- The number `E_{\mathrm{sp}}(n)` of simply paired partitions of `n` with negative pairing
rank and even `pairedDistinctCount`. -/
@[expose] def evenNegRankSimplyPairedCount (n : ℕ) : ℕ :=
  #{p : Nat.Partition n | IsSimplyPaired p ∧ pairingRank p < 0 ∧ Even (pairedDistinctCount p)}

/-- Definitional unfolding of `evenNegRankSimplyPairedCount`. -/
theorem evenNegRankSimplyPairedCount_def (n : ℕ) :
    evenNegRankSimplyPairedCount n =
      #{p : Nat.Partition n |
        IsSimplyPaired p ∧ pairingRank p < 0 ∧ Even (pairedDistinctCount p)} := rfl

/-- `evenNegRankSimplyPairedCount 0 = 0`. -/
@[simp] theorem evenNegRankSimplyPairedCount_zero : evenNegRankSimplyPairedCount 0 = 0 := by
  rw [evenNegRankSimplyPairedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨_, h, _⟩; rw [pairingRank_zero] at h; omega

/-- The number `O_{\mathrm{sp}}(n)` of simply paired partitions of `n` with negative pairing
rank and odd `pairedDistinctCount`. -/
@[expose] def oddNegRankSimplyPairedCount (n : ℕ) : ℕ :=
  #{p : Nat.Partition n | IsSimplyPaired p ∧ pairingRank p < 0 ∧ Odd (pairedDistinctCount p)}

/-- Definitional unfolding of `oddNegRankSimplyPairedCount`. -/
theorem oddNegRankSimplyPairedCount_def (n : ℕ) :
    oddNegRankSimplyPairedCount n =
      #{p : Nat.Partition n |
        IsSimplyPaired p ∧ pairingRank p < 0 ∧ Odd (pairedDistinctCount p)} := rfl

/-- `oddNegRankSimplyPairedCount 0 = 0`. -/
@[simp] theorem oddNegRankSimplyPairedCount_zero : oddNegRankSimplyPairedCount 0 = 0 := by
  rw [oddNegRankSimplyPairedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨_, h, _⟩; rw [pairingRank_zero] at h; omega

/-- The number `M(n)` of simply paired partitions of `n` having negative pairing rank. -/
@[expose] def negRankSimplyPairedCount (n : ℕ) : ℕ :=
  #{p : Nat.Partition n | IsSimplyPaired p ∧ pairingRank p < 0}

/-- Definitional unfolding of `negRankSimplyPairedCount`. -/
theorem negRankSimplyPairedCount_def (n : ℕ) :
    negRankSimplyPairedCount n = #{p : Nat.Partition n | IsSimplyPaired p ∧ pairingRank p < 0} :=
  rfl

/-- `negRankSimplyPairedCount 0 = 0`. -/
@[simp] theorem negRankSimplyPairedCount_zero : negRankSimplyPairedCount 0 = 0 := by
  rw [negRankSimplyPairedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨_, h⟩; rw [pairingRank_zero] at h; omega

/-- Partition of `M(n)` into even and odd `pairedDistinctCount` counts:
`E_{\mathrm{sp}}(n) + O_{\mathrm{sp}}(n) = M(n)`. -/
theorem even_add_odd_negRankSimplyPairedCount (n : ℕ) :
    evenNegRankSimplyPairedCount n + oddNegRankSimplyPairedCount n =
      negRankSimplyPairedCount n := by
  rw [evenNegRankSimplyPairedCount_def, oddNegRankSimplyPairedCount_def,
    negRankSimplyPairedCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ (Nat.even_or_odd (pairedDistinctCount p)).elim
        (fun h ↦ Or.inl ⟨h1, h2, h⟩) (fun h ↦ Or.inr ⟨h1, h2, h⟩)⟩
  · exact Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2.2.2)
        (Finset.mem_filter.mp h1).2.2.2

/-- The number `d_{\mathrm{odd}}(n)` of odd positive divisors of `n`. -/
@[expose] def oddDivisorsCount (n : ℕ) : ℕ := #{d ∈ n.divisors | Odd d}

/-- Definitional unfolding of `oddDivisorsCount`. -/
theorem oddDivisorsCount_def (n : ℕ) : oddDivisorsCount n = #{d ∈ n.divisors | Odd d} := rfl

/-- `oddDivisorsCount 0 = 0`. -/
@[simp] theorem oddDivisorsCount_zero : oddDivisorsCount 0 = 0 := by rw [oddDivisorsCount_def]; simp

/-- Signed generating series `∑_{n ≥ 1} (E_{\mathrm{sp}}(n) - O_{\mathrm{sp}}(n)) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def negRankSimplyPairedSignedGF (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (evenNegRankSimplyPairedCount n : R) - (oddNegRankSimplyPairedCount n : R)

/-- Definitional unfolding of `negRankSimplyPairedSignedGF`. -/
theorem negRankSimplyPairedSignedGF_def (R : Type*) [CommRing R] :
    negRankSimplyPairedSignedGF R = PowerSeries.mk fun n ↦
      (evenNegRankSimplyPairedCount n : R) - (oddNegRankSimplyPairedCount n : R) := rfl

/-- Coefficient extraction for `negRankSimplyPairedSignedGF`. -/
@[simp, grind =] theorem coeff_negRankSimplyPairedSignedGF (R : Type*) [CommRing R] (n : ℕ) :
    (negRankSimplyPairedSignedGF R).coeff n =
      (evenNegRankSimplyPairedCount n : R) - (oddNegRankSimplyPairedCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `negRankSimplyPairedSignedGF R` is `0`. -/
@[simp] theorem constantCoeff_negRankSimplyPairedSignedGF (R : Type*) [CommRing R] :
    (negRankSimplyPairedSignedGF R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negRankSimplyPairedSignedGF]; simp

/-- Ring homomorphisms commute with `negRankSimplyPairedSignedGF`. -/
@[simp] theorem map_negRankSimplyPairedSignedGF {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    PowerSeries.map φ (negRankSimplyPairedSignedGF R) = negRankSimplyPairedSignedGF S := by
  ext n; simp

/-- Generating series `M(q) = ∑_{n ≥ 1} M(n) X^n ∈ R⟦X⟧`. -/
@[expose] noncomputable def negRankSimplyPairedGF (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if 1 ≤ n then (negRankSimplyPairedCount n : R) else 0

/-- Definitional unfolding of `negRankSimplyPairedGF`. -/
theorem negRankSimplyPairedGF_def (R : Type*) [CommRing R] :
    negRankSimplyPairedGF R =
      PowerSeries.mk fun n ↦ if 1 ≤ n then (negRankSimplyPairedCount n : R) else 0 := rfl

/-- Coefficient extraction for `negRankSimplyPairedGF` (valid for all `n : ℕ`). -/
@[simp, grind =] theorem coeff_negRankSimplyPairedGF (R : Type*) [CommRing R] (n : ℕ) :
    (negRankSimplyPairedGF R).coeff n = (negRankSimplyPairedCount n : R) := by
  rw [negRankSimplyPairedGF_def, PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · obtain rfl : n = 0 := by omega
    simp

/-- Constant coefficient of `negRankSimplyPairedGF R` is `0`. -/
@[simp] theorem constantCoeff_negRankSimplyPairedGF (R : Type*) [CommRing R] :
    (negRankSimplyPairedGF R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_negRankSimplyPairedGF]; simp

/-- Ring homomorphisms commute with `negRankSimplyPairedGF`. -/
@[simp] theorem map_negRankSimplyPairedGF {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (negRankSimplyPairedGF R) = negRankSimplyPairedGF S := by ext n; simp

private theorem sum_powerset_Ico_eq_qPochhammer {R : Type*} [CommRing R] (c : R) (k : ℕ) :
    ∑ A ∈ (Finset.Ico 1 (k + 1)).powerset,
        PowerSeries.C (c ^ A.card) * (PowerSeries.X : R⟦X⟧) ^ (2 * ∑ a ∈ A, a) =
      TauCeti.qPochhammer (PowerSeries.C (-c) * PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
    have hins : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp; omega
    have hdisj : Disjoint (Finset.Ico 1 (k + 1)).powerset
        ((Finset.Ico 1 (k + 1)).powerset.image (insert (k + 1))) :=
      Finset.disjoint_left.mpr fun B hB1 hB2 ↦ by
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
        exact hnot (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self _ C))
    rw [hins, Finset.powerset_insert, Finset.sum_union hdisj, ih,
      Finset.sum_image fun A₁ h₁ A₂ h₂ heq ↦ by
        have h1' : k + 1 ∉ A₁ := fun hm ↦ hnot (Finset.mem_powerset.mp h₁ hm)
        have h2' : k + 1 ∉ A₂ := fun hm ↦ hnot (Finset.mem_powerset.mp h₂ hm)
        simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using
          congrArg (Finset.erase · (k + 1)) heq]
    have himg :
        ∑ A ∈ (Finset.Ico 1 (k + 1)).powerset,
            PowerSeries.C (c ^ (insert (k + 1) A).card) *
              (PowerSeries.X : R⟦X⟧) ^ (2 * ∑ a ∈ insert (k + 1) A, a) =
          TauCeti.qPochhammer (PowerSeries.C (-c) * PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k *
            (PowerSeries.C c * (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) := by
      rw [← ih, Finset.sum_mul]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAnot : k + 1 ∉ A := fun hm ↦ hnot (Finset.mem_powerset.mp hA hm)
      rw [Finset.card_insert_of_notMem hAnot, Finset.sum_insert hAnot, pow_succ, map_mul,
        mul_add, pow_add]; ring
    rw [himg, TauCeti.qPochhammer_succ]
    have hfac : 1 - (PowerSeries.C (-c) * (PowerSeries.X : R⟦X⟧) ^ 2) * (PowerSeries.X ^ 2) ^ k =
        1 + PowerSeries.C c * (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1)) := by
      rw [map_neg, ← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]; ring
    rw [hfac]; ring

/-- Universal weighted count of simply paired partitions of `n` having negative pairing rank,
weighted by `c ^ pairedDistinctCount p`. -/
theorem sum_pow_pairedDistinctCount_eq_coeff_sum {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    (∑ p ∈ Finset.univ.filter fun p : Nat.Partition n ↦ IsSimplyPaired p ∧ pairingRank p < 0,
        c ^ pairedDistinctCount p) =
      ∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer (PowerSeries.C (-c) * PowerSeries.X ^ 2)
            (PowerSeries.X ^ 2) k *
          distinctAltSumSeries R (k + 1)).coeff n := by
  classical
  let T : Finset (ℕ × (ℕ × ℕ) × Finset ℕ × Finset ℕ) :=
    (Finset.range n ×ˢ
      (Finset.antidiagonal n ×ˢ
        ((Finset.Icc 1 n).powerset ×ˢ (Finset.Icc 1 n).powerset))).filter
      fun z ↦ z.2.2.1 ⊆ Finset.Ico 1 (z.1 + 1) ∧ 2 * ∑ a ∈ z.2.2.1, a = z.2.1.1 ∧
        ∑ u ∈ z.2.2.2, u = z.2.1.2 ∧ altSumList (z.2.2.2.sort (· ≥ ·)) = z.1 + 1
  have hlhs :
      (∑ p ∈ Finset.univ.filter fun p : Nat.Partition n ↦ IsSimplyPaired p ∧ pairingRank p < 0,
          c ^ pairedDistinctCount p) = ∑ z ∈ T, c ^ z.2.2.1.card := by
    refine Finset.sum_bij
      (fun p _ ↦ (pairingS p - 1,
        (2 * ∑ a ∈ (pairedParts p).toFinset, a, ∑ u ∈ unpairedFinset p, u),
        (pairedParts p).toFinset, unpairedFinset p)) ?_ ?_ ?_ (fun p _ ↦ rfl)
    · intro p hp
      obtain ⟨_, hsp, hrank⟩ := Finset.mem_filter.mp hp
      obtain ⟨ht, hsub⟩ := (pairingRank_lt_zero_iff_subset_Ico p).mp hrank
      have hSne := pairingS_le p
      have htot : 2 * (∑ a ∈ (pairedParts p).toFinset, a) + ∑ u ∈ unpairedFinset p, u = n :=
        (simplyPairedEquiv n ⟨p, hsp⟩).2.2.2
      have hk : pairingS p - 1 + 1 = pairingS p := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr htot,
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ Finset.mem_Icc.mpr
              ⟨pos_of_mem_pairedParts (Multiset.mem_toFinset.mp ha),
                (Finset.mem_Ico.mp (hsub ha)).2.le.trans (by omega)⟩,
            Finset.mem_powerset.mpr fun u (hu : u ∈ unpairedFinset p) ↦ Finset.mem_Icc.mpr
              ⟨pos_of_mem_unpairedFinset hu,
                (Finset.single_le_sum (s := unpairedFinset p) (f := fun x ↦ x)
                  (fun _ _ ↦ Nat.zero_le _) hu).trans (by omega)⟩⟩⟩⟩,
        hk.symm ▸ hsub, rfl, rfl, by dsimp only; rw [← unpairedPartsList_def, ← pairingS_def, hk]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hsp₁ := (Finset.mem_filter.mp hp₁).2.1
      have hsp₂ := (Finset.mem_filter.mp hp₂).2.1
      have hA : (pairedParts p₁).toFinset = (pairedParts p₂).toFinset :=
        congrArg (fun z ↦ z.2.2.1) heq
      have hU : unpairedFinset p₁ = unpairedFinset p₂ := congrArg (fun z ↦ z.2.2.2) heq
      have heqv : simplyPairedEquiv n ⟨p₁, hsp₁⟩ = simplyPairedEquiv n ⟨p₂, hsp₂⟩ :=
        Subtype.ext (Prod.ext hA hU)
      exact congrArg Subtype.val ((simplyPairedEquiv n).injective heqv)
    · intro z hz
      obtain ⟨hprod, hAsub, hAsum, hUsum, halt⟩ := Finset.mem_filter.mp hz
      obtain ⟨hk, hprod2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hx, hprod3⟩ := Finset.mem_product.mp hprod2
      obtain ⟨hApow, hUpow⟩ := Finset.mem_product.mp hprod3
      let au : {y : Finset ℕ × Finset ℕ //
          (∀ a ∈ y.1, 0 < a) ∧ (∀ u ∈ y.2, 0 < u) ∧ 2 * (∑ a ∈ y.1, a) + ∑ u ∈ y.2, u = n} :=
        ⟨(z.2.2.1, z.2.2.2),
          fun a ha ↦ (Finset.mem_Ico.mp (hAsub ha)).1,
          fun u hu ↦ (Finset.mem_Icc.mp (Finset.mem_powerset.mp hUpow hu)).1,
          by rw [hAsum, hUsum, Finset.mem_antidiagonal.mp hx]⟩
      let q := (simplyPairedEquiv n).symm au
      have hqA : (pairedParts q.1).toFinset = z.2.2.1 :=
        pairedParts_toFinset_simplyPairedEquiv_symm n au
      have hqU : unpairedFinset q.1 = z.2.2.2 := unpairedFinset_simplyPairedEquiv_symm n au
      have hqS : pairingS q.1 = z.1 + 1 := (pairingS_simplyPairedEquiv_symm n au).trans halt
      have hqrank : pairingRank q.1 < 0 :=
        (pairingRank_lt_zero_iff_subset_Ico q.1).mpr ⟨by omega, by rwa [hqA, hqS]⟩
      refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, hqrank⟩, ?_⟩
      rcases z with ⟨k, ⟨x1, x2⟩, A, U⟩
      exact Prod.ext (by dsimp only at hqS ⊢; omega)
        (Prod.ext (Prod.ext (by dsimp only at hqA hAsum ⊢; rw [hqA, hAsum])
            (by dsimp only at hqU hUsum ⊢; rw [hqU, hUsum]))
          (Prod.ext hqA hqU))
  rw [hlhs]
  have hrhs_term : ∀ k ∈ Finset.range n,
      (TauCeti.qPochhammer (PowerSeries.C (-c) * PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k *
          distinctAltSumSeries R (k + 1)).coeff n =
        ∑ x ∈ Finset.antidiagonal n,
          ∑ AU ∈ ((Finset.Icc 1 n).powerset ×ˢ (Finset.Icc 1 n).powerset).filter
              (fun AU ↦ AU.1 ⊆ Finset.Ico 1 (k + 1) ∧ 2 * ∑ a ∈ AU.1, a = x.1 ∧
                ∑ u ∈ AU.2, u = x.2 ∧ altSumList (AU.2.sort (· ≥ ·)) = k + 1),
            c ^ AU.1.card := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [← sum_powerset_Ico_eq_qPochhammer c k, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxn : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    let SA := ((Finset.Icc 1 n).powerset).filter
      fun A ↦ A ⊆ Finset.Ico 1 (k + 1) ∧ 2 * ∑ a ∈ A, a = x.1
    let SU := ((Finset.Icc 1 n).powerset).filter
      fun U ↦ ∑ u ∈ U, u = x.2 ∧ altSumList (U.sort (· ≥ ·)) = k + 1
    have hSA_eq : SA = (Finset.Ico 1 (k + 1)).powerset.filter fun A ↦ 2 * ∑ a ∈ A, a = x.1 := by
      ext A; simp only [SA, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨_, hsub, hs⟩ ↦ ⟨hsub, hs⟩, fun ⟨hsub, hs⟩ ↦
        ⟨fun a ha ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp (hsub ha)).1,
          (Finset.mem_Ico.mp (hsub ha)).2.le.trans (by omega)⟩, hsub, hs⟩⟩
    have hSU_eq : SU = (Finset.Icc 1 x.2).powerset.filter
        fun U ↦ ∑ u ∈ U, u = x.2 ∧ altSumList (U.sort (· ≥ ·)) = k + 1 := by
      ext U; simp only [SU, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun ⟨hsub, hs, halt⟩ ↦ ⟨fun u hu ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (hsub hu)).1,
            hs ▸ Finset.single_le_sum (f := fun y ↦ y) (fun _ _ ↦ Nat.zero_le _) hu⟩, hs, halt⟩,
        fun ⟨hsub, hs, halt⟩ ↦ ⟨fun u hu ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (hsub hu)).1,
            (Finset.mem_Icc.mp (hsub hu)).2.trans (by omega)⟩, hs, halt⟩⟩
    have hAcoeff :
        (∑ A ∈ (Finset.Ico 1 (k + 1)).powerset,
            PowerSeries.C (c ^ A.card) * (PowerSeries.X : R⟦X⟧) ^ (2 * ∑ a ∈ A, a)).coeff x.1 =
          ∑ A ∈ SA, c ^ A.card := by
      rw [hSA_eq, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [PowerSeries.coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    have hUcoeff : (distinctAltSumSeries R (k + 1)).coeff x.2 = ∑ _ ∈ SU, (1 : R) := by
      rw [coeff_distinctAltSumSeries_eq_card_posFinset, ← hSU_eq, Finset.card_eq_sum_ones,
        Nat.cast_sum]
      simp only [Nat.cast_one]
    have hprod_flt :
        SA ×ˢ SU = ((Finset.Icc 1 n).powerset ×ˢ (Finset.Icc 1 n).powerset).filter
          (fun AU ↦ AU.1 ⊆ Finset.Ico 1 (k + 1) ∧ 2 * ∑ a ∈ AU.1, a = x.1 ∧
            ∑ u ∈ AU.2, u = x.2 ∧ altSumList (AU.2.sort (· ≥ ·)) = k + 1) := by
      ext ⟨A, U⟩; simp only [SA, SU, Finset.mem_product, Finset.mem_filter]; tauto
    rw [hAcoeff, hUcoeff, ← hprod_flt, Finset.sum_product, Finset.sum_mul]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [Finset.mul_sum]; simp only [mul_one]
  rw [Finset.sum_congr rfl hrhs_term]
  dsimp only [T]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_filter]

private theorem even_sub_odd_negRank_eq_sum_neg_one_pow (R : Type*) [CommRing R] (n : ℕ) :
    (evenNegRankSimplyPairedCount n : R) - (oddNegRankSimplyPairedCount n : R) =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦
          IsSimplyPaired p ∧ pairingRank p < 0), (-1 : R) ^ pairedDistinctCount p := by
  have hdisj :
      Disjoint
        (Finset.univ.filter fun p : Nat.Partition n ↦
          IsSimplyPaired p ∧ pairingRank p < 0 ∧ Even (pairedDistinctCount p))
        (Finset.univ.filter fun p : Nat.Partition n ↦
          IsSimplyPaired p ∧ pairingRank p < 0 ∧ Odd (pairedDistinctCount p)) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2.2.2)
        (Finset.mem_filter.mp h1).2.2.2
  have hunion :
      (Finset.univ.filter fun p : Nat.Partition n ↦ IsSimplyPaired p ∧ pairingRank p < 0) =
        (Finset.univ.filter fun p : Nat.Partition n ↦
          IsSimplyPaired p ∧ pairingRank p < 0 ∧ Even (pairedDistinctCount p)) ∪
        (Finset.univ.filter fun p : Nat.Partition n ↦
          IsSimplyPaired p ∧ pairingRank p < 0 ∧ Odd (pairedDistinctCount p)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.even_or_odd (pairedDistinctCount p)).elim
        (fun h ↦ Or.inl ⟨h1, h2, h⟩) (fun h ↦ Or.inr ⟨h1, h2, h⟩),
      fun h ↦ h.elim (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)⟩
  rw [hunion, Finset.sum_union hdisj, evenNegRankSimplyPairedCount_def,
    oddNegRankSimplyPairedCount_def, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Nat.cast_one]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun p hp ↦ ((Finset.mem_filter.mp hp).2.2.2.neg_one_pow).symm)
    (Finset.sum_congr rfl fun p hp ↦ ((Finset.mem_filter.mp hp).2.2.2.neg_one_pow).symm)

/-- Algebraic cancellation identity for `distinctAltSumSeries`:
`(1 - X ^ (2 * (k + 1))) * ((X ^ 2; X ^ 2)_k * distinctAltSumSeries R (k + 1)) = X ^ (k + 1)`. -/
theorem qPochhammer_two_mul_distinctAltSumSeries_succ (R : Type*) [CommRing R] (k : ℕ) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) *
        (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
          distinctAltSumSeries R (k + 1)) =
      PowerSeries.X ^ (k + 1) := by
  have hsucc : TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
      (1 - PowerSeries.X ^ (2 * (k + 1))) =
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (k + 1) := by
    rw [TauCeti.qPochhammer_succ, show (PowerSeries.X ^ 2 : R⟦X⟧) * (PowerSeries.X ^ 2) ^ k =
      PowerSeries.X ^ (2 * (k + 1)) by rw [← pow_mul, ← pow_add]; congr 1; omega]
  rw [show (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) *
      (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
        distinctAltSumSeries R (k + 1)) =
      distinctAltSumSeries R (k + 1) *
        (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
          (1 - PowerSeries.X ^ (2 * (k + 1)))) by ring,
    hsucc, distinctAltSumSeries_mul_qPochhammer]

/-- Explicit `Ring.inverse` formula for `(X ^ 2; X ^ 2)_k * distinctAltSumSeries R (k + 1)`. -/
theorem qPochhammer_two_mul_distinctAltSumSeries_eq_ringInverse (R : Type*) [CommRing R] (k : ℕ) :
    TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
        distinctAltSumSeries R (k + 1) =
      PowerSeries.X ^ (k + 1) * Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) := by
  have hu : IsUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have h := congrArg (Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) * ·)
    (qPochhammer_two_mul_distinctAltSumSeries_succ R k)
  rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul,
    mul_comm (Ring.inverse _)] at h
  exact h

private theorem one_sub_mul_sum_range_pow {A : Type*} [CommRing A] (u : A) (m : ℕ) :
    (1 - u) * ∑ j ∈ Finset.range m, u ^ j = 1 - u ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private theorem X_pow_dvd_qPochhammer_distinctAltSum_sub_geom {R : Type*} [CommRing R]
    (k n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
          distinctAltSumSeries R (k + 1) -
        ∑ j ∈ Finset.range (n + 1), PowerSeries.X ^ ((2 * j + 1) * (k + 1)) := by
  obtain ⟨u, hu⟩ : IsUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hgeom :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) *
          (∑ j ∈ Finset.range (n + 1), PowerSeries.X ^ ((2 * j + 1) * (k + 1))) =
        PowerSeries.X ^ (k + 1) -
          PowerSeries.X ^ (k + 1) * ((PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) ^ (n + 1) := by
    have hsum :
        (∑ j ∈ Finset.range (n + 1), (PowerSeries.X : R⟦X⟧) ^ ((2 * j + 1) * (k + 1))) =
          PowerSeries.X ^ (k + 1) *
            ∑ j ∈ Finset.range (n + 1), ((PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_mul, ← pow_add, show (k + 1) + 2 * (k + 1) * j = (2 * j + 1) * (k + 1) by ring]
    rw [hsum, mul_left_comm, one_sub_mul_sum_range_pow, mul_sub, mul_one]
  have hmul :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) *
          (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
              distinctAltSumSeries R (k + 1) -
            ∑ j ∈ Finset.range (n + 1), PowerSeries.X ^ ((2 * j + 1) * (k + 1))) =
        PowerSeries.X ^ (k + 1) * ((PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) ^ (n + 1) := by
    rw [mul_sub, qPochhammer_two_mul_distinctAltSumSeries_succ, hgeom]; ring
  have hdvd : PowerSeries.X ^ (n + 1) ∣
      PowerSeries.X ^ (k + 1) * ((PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) ^ (n + 1) := by
    rw [← pow_mul]; exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by nlinarith)) _
  have hinv := dvd_mul_of_dvd_left hdvd (u⁻¹ : (R⟦X⟧)ˣ).val
  rw [← hmul, ← hu, mul_comm (u : R⟦X⟧), mul_assoc, Units.mul_inv, mul_one] at hinv
  exact hinv

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : PowerSeries.X ^ (n + 1) ∣ f - g) : f.coeff n = g.coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hc; exact hc

section OddDivisorTopology

open scoped PowerSeries.WithPiTopology

private theorem hasSum_of_coeff_zero_lt {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hf : ∀ n k : ℕ, n < k → (f k).coeff n = 0) :
    HasSum f (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), (f k).coeff n) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n; rw [PowerSeries.coeff_mk]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    hf n k (Nat.lt_of_succ_le (Nat.not_lt.mp (Finset.mem_range.not.mp hk)))

/-- In `PowerSeries.WithPiTopology`, `(X^2; X^2)_k * distinctAltSumSeries R (k + 1)` equals the
geometric series `∑' j, X ^ ((2 * j + 1) * (k + 1))`. -/
theorem qPochhammer_two_mul_distinctAltSumSeries_eq_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (k : ℕ) :
    TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
        distinctAltSumSeries R (k + 1) =
      ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((2 * j + 1) * (k + 1)) := by
  have hzero : ∀ m j : ℕ, m < j →
      ((PowerSeries.X : R⟦X⟧) ^ ((2 * j + 1) * (k + 1))).coeff m = 0 := fun m j hmj ↦ by
    rw [PowerSeries.coeff_X_pow]
    split_ifs with heq
    · have : m < (2 * j + 1) * (k + 1) := by nlinarith
      omega
    · rfl
  have hts := (hasSum_of_coeff_zero_lt (R := R) hzero).tsum_eq
  ext n
  rw [coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_qPochhammer_distinctAltSum_sub_geom k n),
    hts, PowerSeries.coeff_mk, map_sum]

/-- Signed generating series identity in `PowerSeries.WithPiTopology`:
`∑_{n ≥ 1} (E_{\mathrm{sp}}(n) - O_{\mathrm{sp}}(n)) X^n =
∑' k, X ^ (k + 1) / (1 - X ^ (2 * (k + 1)))`. -/
theorem negRankSimplyPairedSignedGF_eq_tsum_ringInverse (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    negRankSimplyPairedSignedGF R =
      ∑' k : ℕ, PowerSeries.X ^ (k + 1) *
        Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1))) := by
  have hf : ∀ n k : ℕ, n ≤ k →
      (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
        distinctAltSumSeries R (k + 1)).coeff n = 0 := by
    intro n k hnk
    rw [distinctAltSumSeries_eq, mul_left_comm, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega
  have hhas := hasSum_of_coeff_zero_lt fun n k hnk ↦ hf n k hnk.le
  have hmk : negRankSimplyPairedSignedGF R =
      PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
        (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
          distinctAltSumSeries R (k + 1)).coeff n := by
    ext n
    rw [coeff_negRankSimplyPairedSignedGF, PowerSeries.coeff_mk, Finset.sum_range_succ,
      hf n n le_rfl, add_zero, even_sub_odd_negRank_eq_sum_neg_one_pow,
      sum_pow_pairedDistinctCount_eq_coeff_sum (-1 : R) n]
    simp only [neg_neg, map_one, one_mul]
  rw [hmk, hhas.tsum_eq.symm]
  exact tsum_congr fun k ↦ qPochhammer_two_mul_distinctAltSumSeries_eq_ringInverse R k

/-- Double-sum generating series identity for `E_{\mathrm{sp}}(n) - O_{\mathrm{sp}}(n)` in
`PowerSeries.WithPiTopology`. -/
theorem negRankSimplyPairedSignedGF_eq_tsum_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    negRankSimplyPairedSignedGF R =
      ∑' k : ℕ, ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((2 * j + 1) * (k + 1)) := by
  rw [negRankSimplyPairedSignedGF_eq_tsum_ringInverse]
  exact tsum_congr fun k ↦ by
    rw [← qPochhammer_two_mul_distinctAltSumSeries_eq_ringInverse R k,
      qPochhammer_two_mul_distinctAltSumSeries_eq_tsum R k]

end OddDivisorTopology

/-- **Odd-divisor theorem**: for every `n : ℕ`, `E_{\mathrm{sp}}(n) - O_{\mathrm{sp}}(n)` equals
the number `d_{\mathrm{odd}}(n)` of odd positive divisors of `n`. -/
theorem odd_divisor_theorem (n : ℕ) :
    (evenNegRankSimplyPairedCount n : ℤ) - (oddNegRankSimplyPairedCount n : ℤ) =
      (oddDivisorsCount n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [even_sub_odd_negRank_eq_sum_neg_one_pow ℤ n,
    sum_pow_pairedDistinctCount_eq_coeff_sum (-1 : ℤ) n]
  simp only [neg_neg, map_one, one_mul]
  have hstep : ∀ k ∈ Finset.range n,
      (TauCeti.qPochhammer (PowerSeries.X ^ 2 : ℤ⟦X⟧) (PowerSeries.X ^ 2) k *
        distinctAltSumSeries ℤ (k + 1)).coeff n =
        ∑ j ∈ Finset.range (n + 1), if (2 * j + 1) * (k + 1) = n then (1 : ℤ) else 0 := by
    intro k _
    rw [coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_qPochhammer_distinctAltSum_sub_geom k n), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_X_pow]; split_ifs <;> omega
  rw [Finset.sum_congr rfl hstep, oddDivisorsCount_def, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  suffices hnat :
      (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
        if (2 * j + 1) * (k + 1) = n then 1 else 0) =
        ∑ _d ∈ n.divisors.filter Odd, 1 by exact_mod_cast hnat
  have hleft :
      (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n + 1),
        if (2 * j + 1) * (k + 1) = n then 1 else 0) =
        ∑ x ∈ (Finset.range n ×ˢ Finset.range (n + 1)).filter
          (fun x ↦ (2 * x.2 + 1) * (x.1 + 1) = n), 1 := by
    rw [← Finset.sum_product']; simp
  rw [hleft]
  refine Finset.sum_nbij' (fun x ↦ 2 * x.2 + 1) (fun d ↦ (n / d - 1, (d - 1) / 2))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
    exact ⟨Nat.mem_divisors.mpr ⟨⟨x.1 + 1, hx.2.symm⟩, hn.ne'⟩, ⟨x.2, by omega⟩⟩
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_product, Finset.mem_range] at hd ⊢
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hd.1)
    have hdle : d ≤ n := Nat.divisor_le (Nat.mem_divisors.mpr hd.1)
    have hqpos : 0 < n / d := Nat.div_pos hdle hdpos
    have hqle : n / d ≤ n := Nat.div_le_self n d
    obtain ⟨m, rfl⟩ := hd.2
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hmul := Nat.mul_div_cancel' hd.1.1
    rw [show 2 * ((2 * m + 1 - 1) / 2) + 1 = 2 * m + 1 by omega,
      show n / (2 * m + 1) - 1 + 1 = n / (2 * m + 1) by omega]
    exact hmul
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    have hdiv : n / (2 * x.2 + 1) = x.1 + 1 := by
      rw [← hx.2, Nat.mul_div_cancel_left _ (by omega)]
    ext <;> dsimp <;> omega
  · intro d hd
    simp only [Finset.mem_filter] at hd; obtain ⟨m, rfl⟩ := hd.2; omega

/-! ### Formal `q`-Binomial Theorem in `R⟦X⟧` -/

/-- For `1 ≤ t`, `(-1; q)_t = 2 * (-q; q)_{t - 1}` in any commutative ring. -/
theorem qPochhammer_neg_one_eq_two_mul {A : Type*} [CommRing A] (q : A) {t : ℕ} (ht : 1 ≤ t) :
    TauCeti.qPochhammer (-1 : A) q t = 2 * TauCeti.qPochhammer (-q) q (t - 1) := by
  cases t with
  | zero => exact absurd ht (by decide)
  | succ m => rw [Nat.add_sub_cancel, TauCeti.qPochhammer_succ_left, neg_one_mul]; ring

private theorem invQPochSeries_two_mul_one_sub {R : Type*} [CommRing R] (m : ℕ) :
    (1 - ((PowerSeries.X : R⟦X⟧) ^ 2) ^ (m + 1)) *
        PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 (by decide) m := by
  have hm1 := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide)
    (Int.natCast_nonneg (m + 1))
  have hm := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide) (Int.natCast_nonneg m)
  simp only [Int.toNat_natCast] at hm1 hm
  have hsucc :
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (m + 1) =
        TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) m *
          (1 - ((PowerSeries.X : R⟦X⟧) ^ 2) ^ (m + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  calc (1 - ((PowerSeries.X : R⟦X⟧) ^ 2) ^ (m + 1)) *
        PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ)
      = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) m *
            PowerSeries.invQPochSeries R 2 (by decide) m) *
          (1 - ((PowerSeries.X : R⟦X⟧) ^ 2) ^ (m + 1)) *
          PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) := by rw [hm, one_mul]
    _ = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (m + 1) *
            PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ)) *
          PowerSeries.invQPochSeries R 2 (by decide) m := by rw [hsucc]; ring
    _ = PowerSeries.invQPochSeries R 2 (by decide) m := by rw [hm1, one_mul]

/-- Finite-modulus formal `q`-binomial theorem in `R⟦X⟧` over an arbitrary commutative ring `R`:
when `PowerSeries.X ∣ z`,
`(z; X^2)_{M+1} * ∑_{t ≤ M} ((a; X^2)_t / (X^2; X^2)_t) z^t ≡ (az; X^2)_{M+1} (mod X^{M+1})`. -/
theorem X_pow_dvd_qPochhammer_mul_qBinomial_partialSum_sub {R : Type*} [CommRing R]
    (a : R⟦X⟧) {z : R⟦X⟧} (hz : PowerSeries.X ∣ z) (M : ℕ) :
    PowerSeries.X ^ (M + 1) ∣
      TauCeti.qPochhammer z (PowerSeries.X ^ 2) (M + 1) *
          (∑ t ∈ Finset.range (M + 1),
            TauCeti.qPochhammer a (PowerSeries.X ^ 2) t *
              PowerSeries.invQPochSeries R 2 (by decide) t * z ^ t) -
        TauCeti.qPochhammer (a * z) (PowerSeries.X ^ 2) (M + 1) := by
  let q : R⟦X⟧ := PowerSeries.X ^ 2
  let F : R⟦X⟧ → R⟦X⟧ := fun w ↦
    ∑ t ∈ Finset.range (M + 1),
      TauCeti.qPochhammer a q t * PowerSeries.invQPochSeries R 2 (by decide) t * w ^ t
  have hstep : ∀ w : R⟦X⟧,
      (1 - w) * F w - (1 - a * w) * F (q * w) =
        -(TauCeti.qPochhammer a q (M + 1) *
          PowerSeries.invQPochSeries R 2 (by decide) M * w ^ (M + 1)) := by
    intro w
    have hdiff : F w - F (q * w) =
        ∑ m ∈ Finset.range M,
          TauCeti.qPochhammer a q m * (1 - a * q ^ m) *
            PowerSeries.invQPochSeries R 2 (by decide) m * w ^ (m + 1) := by
      dsimp only [F]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_zero,
        TauCeti.qPochhammer_zero, Nat.cast_zero, PowerSeries.invQPochSeries_zero,
        mul_one, mul_one, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, ← mul_sub, show (w ^ (m + 1) - q ^ (m + 1) * w ^ (m + 1)) =
        (1 - q ^ (m + 1)) * w ^ (m + 1) by ring,
        show TauCeti.qPochhammer a q (m + 1) *
            PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) *
            ((1 - q ^ (m + 1)) * w ^ (m + 1)) =
          TauCeti.qPochhammer a q (m + 1) *
            ((1 - q ^ (m + 1)) * PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ)) *
            w ^ (m + 1) by ring,
        invQPochSeries_two_mul_one_sub m, TauCeti.qPochhammer_succ]
    have hrhs : w * F w - a * w * F (q * w) =
        (∑ m ∈ Finset.range M,
          TauCeti.qPochhammer a q m * (1 - a * q ^ m) *
            PowerSeries.invQPochSeries R 2 (by decide) m * w ^ (m + 1)) +
        TauCeti.qPochhammer a q (M + 1) * PowerSeries.invQPochSeries R 2 (by decide) M *
          w ^ (M + 1) := by
      dsimp only [F]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
        add_sub_add_comm, ← Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, pow_succ']; ring
      · rw [mul_pow, pow_succ', TauCeti.qPochhammer_succ]; ring
    rw [show (1 - w) * F w - (1 - a * w) * F (q * w) =
        (F w - F (q * w)) - (w * F w - a * w * F (q * w)) by ring, hdiff, hrhs]; ring
  have hind : ∀ k : ℕ, PowerSeries.X ^ (M + 1) ∣
      TauCeti.qPochhammer z q k * F z - TauCeti.qPochhammer (a * z) q k * F (z * q ^ k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hzk : PowerSeries.X ∣ z * q ^ k := dvd_mul_of_dvd_left hz _
      have hstep_dvd : PowerSeries.X ^ (M + 1) ∣
          (1 - z * q ^ k) * F (z * q ^ k) - (1 - (a * z) * q ^ k) * F (z * q ^ (k + 1)) := by
        rw [show (1 - (a * z) * q ^ k) = 1 - a * (z * q ^ k) by ring,
          show z * q ^ (k + 1) = q * (z * q ^ k) by rw [pow_succ']; ring,
          hstep (z * q ^ k), dvd_neg]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hzk (M + 1)) _
      have hadd := dvd_add (dvd_mul_of_dvd_right ih (1 - z * q ^ k))
        (dvd_mul_of_dvd_right hstep_dvd (TauCeti.qPochhammer (a * z) q k))
      rwa [show (1 - z * q ^ k) * (TauCeti.qPochhammer z q k * F z -
            TauCeti.qPochhammer (a * z) q k * F (z * q ^ k)) +
          TauCeti.qPochhammer (a * z) q k *
            ((1 - z * q ^ k) * F (z * q ^ k) -
              (1 - (a * z) * q ^ k) * F (z * q ^ (k + 1))) =
          TauCeti.qPochhammer z q (k + 1) * F z -
            TauCeti.qPochhammer (a * z) q (k + 1) * F (z * q ^ (k + 1)) by
        rw [TauCeti.qPochhammer_succ z q k, TauCeti.qPochhammer_succ (a * z) q k]; ring] at hadd
  have htail : PowerSeries.X ^ (M + 1) ∣ F (z * q ^ (M + 1)) - 1 := by
    have hsplit : F (z * q ^ (M + 1)) - 1 =
        ∑ m ∈ Finset.range M,
          TauCeti.qPochhammer a q (m + 1) *
            PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) *
            (z * q ^ (M + 1)) ^ (m + 1) := by
      dsimp only [F]
      rw [Finset.sum_range_succ', pow_zero, TauCeti.qPochhammer_zero, Nat.cast_zero,
        PowerSeries.invQPochSeries_zero, mul_one, mul_one, add_sub_cancel_right]
    rw [hsplit]
    refine Finset.dvd_sum fun m _ ↦ dvd_mul_of_dvd_right ?_ _
    have hdvd_zq : PowerSeries.X ^ (M + 1) ∣ z * q ^ (M + 1) :=
      dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow PowerSeries.X (by omega : M + 1 ≤ 2 * (M + 1)))
        (by dsimp only [q]; rw [← pow_mul])) z
    exact dvd_trans hdvd_zq (dvd_pow_self _ (Nat.succ_ne_zero m))
  have htot := dvd_add (hind (M + 1))
    (dvd_mul_of_dvd_right htail (TauCeti.qPochhammer (a * z) q (M + 1)))
  rwa [show TauCeti.qPochhammer z q (M + 1) * F z -
      TauCeti.qPochhammer (a * z) q (M + 1) * F (z * q ^ (M + 1)) +
      TauCeti.qPochhammer (a * z) q (M + 1) * (F (z * q ^ (M + 1)) - 1) =
    TauCeti.qPochhammer z q (M + 1) * F z - TauCeti.qPochhammer (a * z) q (M + 1) by ring] at htot

section QBinomialTopology

open scoped PowerSeries.WithPiTopology

private theorem X_pow_dvd_tprod_one_sub_mul_pow_sub_qPochhammer {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (a : R⟦X⟧) (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣
      (∏' j : ℕ, (1 - a * (PowerSeries.X ^ 2) ^ j)) -
        TauCeti.qPochhammer a (PowerSeries.X ^ 2) (n + 1) := by
  have hprod := PowerSeries.hasProd_one_sub_mul_pow a (q := (PowerSeries.X ^ 2 : R⟦X⟧)) (by simp)
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, hprod.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero, TauCeti.qPochhammer_def]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k + 1 ≤ n + 1)) fun j hj ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj; rw [sub_sub_cancel_left]
  refine dvd_neg.mpr (dvd_mul_of_dvd_right ?_ a)
  rw [← pow_mul]; exact pow_dvd_pow PowerSeries.X (by omega)

/-- **Formal `q`-binomial theorem** in `R⟦X⟧` under `PowerSeries.WithPiTopology` over any
Hausdorff commutative topological ring `R`: for any `a z : R⟦X⟧` with `PowerSeries.X ∣ z`,
`(z; X^2)_∞ * ∑' t, ((a; X^2)_t / (X^2; X^2)_t) z^t = (az; X^2)_∞`. -/
theorem qBinomial_powerSeries_identity {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (a : R⟦X⟧) {z : R⟦X⟧} (hz : PowerSeries.X ∣ z) :
    (∏' j : ℕ, (1 - z * (PowerSeries.X ^ 2) ^ j)) *
        (∑' t : ℕ,
          TauCeti.qPochhammer a (PowerSeries.X ^ 2) t *
            PowerSeries.invQPochSeries R 2 (by decide) t * z ^ t) =
      ∏' j : ℕ, (1 - a * z * (PowerSeries.X ^ 2) ^ j) := by
  let g : ℕ → R⟦X⟧ := fun t ↦
    TauCeti.qPochhammer a (PowerSeries.X ^ 2) t *
      PowerSeries.invQPochSeries R 2 (by decide) t * z ^ t
  have hg_zero : ∀ m t : ℕ, m < t → (g t).coeff m = 0 := fun m t hmt ↦
    PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ t)).trans
        (pow_dvd_pow_of_dvd hz t)) _) m (Nat.lt_succ_self m)
  have hS_eq : (∑' t : ℕ, g t) =
      PowerSeries.mk fun n ↦ ∑ t ∈ Finset.range (n + 1), (g t).coeff n :=
    (hasSum_of_coeff_zero_lt hg_zero).tsum_eq
  ext n
  let Pz : R⟦X⟧ := ∏' j : ℕ, (1 - z * (PowerSeries.X ^ 2) ^ j)
  let Paz : R⟦X⟧ := ∏' j : ℕ, (1 - a * z * (PowerSeries.X ^ 2) ^ j)
  let Qz : R⟦X⟧ := TauCeti.qPochhammer z (PowerSeries.X ^ 2) (n + 1)
  let Qaz : R⟦X⟧ := TauCeti.qPochhammer (a * z) (PowerSeries.X ^ 2) (n + 1)
  let S : R⟦X⟧ := ∑' t : ℕ, g t
  let Fn : R⟦X⟧ := ∑ t ∈ Finset.range (n + 1), g t
  have hPz := X_pow_dvd_tprod_one_sub_mul_pow_sub_qPochhammer z n
  have hPaz := X_pow_dvd_tprod_one_sub_mul_pow_sub_qPochhammer (a * z) n
  have hQ := X_pow_dvd_qPochhammer_mul_qBinomial_partialSum_sub a hz n
  have hS : PowerSeries.X ^ (n + 1) ∣ S - Fn := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, show S = PowerSeries.mk fun n ↦ ∑ t ∈ Finset.range (n + 1), (g t).coeff n
        from hS_eq, PowerSeries.coeff_mk, map_sum, sub_eq_zero]
    exact Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + 1)) fun t ht1 ht2 ↦ by
      rw [Finset.mem_range] at ht1 ht2
      exact hg_zero k t (Nat.not_lt.mp fun hle ↦ ht2 (by omega))
  have htot : PowerSeries.X ^ (n + 1) ∣ Pz * S - Paz := by
    rw [show Pz * S - Paz =
      (Pz - Qz) * S + Qz * (S - Fn) + (Qz * Fn - Qaz) + (Qaz - Paz) by ring]
    exact dvd_add
      (dvd_add (dvd_add (dvd_mul_of_dvd_left hPz S) (dvd_mul_of_dvd_right hS Qz)) hQ)
      (dvd_neg.mp (by rwa [neg_sub]))
  exact coeff_eq_of_X_pow_dvd_sub htot

end QBinomialTopology

/-! ### `M(q)` Series and the Odd-Overpartition Theorem -/

section OddOverpartitionTopology

open scoped PowerSeries.WithPiTopology

/-- Generating series identity for `M(q) = ∑_{n ≥ 1} M(n) X^n` in `PowerSeries.WithPiTopology`:
`M(q) = ∑' k, X ^ (k + 1) * (-X^2; X^2)_k / (X^2; X^2)_{k+1}`. -/
theorem negRankSimplyPairedGF_eq_tsum_sum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    negRankSimplyPairedGF R =
      ∑' k : ℕ,
        PowerSeries.X ^ (k + 1) *
          TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
          PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) := by
  have hterm : ∀ k : ℕ,
      TauCeti.qPochhammer (PowerSeries.C (-1 : R) * PowerSeries.X ^ 2) (PowerSeries.X ^ 2) k *
          distinctAltSumSeries R (k + 1) =
        PowerSeries.X ^ (k + 1) *
          TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
          PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) := fun k ↦ by
    rw [distinctAltSumSeries_eq, map_neg, map_one, neg_one_mul]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  have hf : ∀ n k : ℕ, n ≤ k →
      (PowerSeries.X ^ (k + 1) *
        TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
        PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ)).coeff n = 0 := by
    intro n k hnk; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega
  have hhas := hasSum_of_coeff_zero_lt fun n k hnk ↦ hf n k hnk.le
  have hmk : negRankSimplyPairedGF R =
      PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.X ^ (k + 1) *
          TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
          PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ)).coeff n := by
    ext n
    rw [coeff_negRankSimplyPairedGF, PowerSeries.coeff_mk, Finset.sum_range_succ,
      hf n n le_rfl, add_zero]
    have hsum := sum_pow_pairedDistinctCount_eq_coeff_sum (1 : R) n
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← negRankSimplyPairedCount_def] at hsum
    rw [hsum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← hterm k]
  rw [hmk, hhas.tsum_eq.symm]

end OddOverpartitionTopology

/-- Generating series identity over an arbitrary commutative ring `R`:
`1 + 2 * M(q) = \sum_{n ≥ 0} \overline{p}_{\mathrm{odd}}(n) X^n`. -/
theorem one_add_two_mul_negRankSimplyPairedGF_eq_oddOverpartitionSeries (R : Type*)
    [CommRing R] :
    1 + 2 * negRankSimplyPairedGF R = Nat.Partition.oddOverpartitionSeries R := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  have hqbin := qBinomial_powerSeries_identity (-1 : R⟦X⟧) (z := (PowerSeries.X : R⟦X⟧)) dvd_rfl
  let g : ℕ → R⟦X⟧ := fun t ↦
    TauCeti.qPochhammer (-1 : R⟦X⟧) (PowerSeries.X ^ 2) t *
      PowerSeries.invQPochSeries R 2 (by decide) t * (PowerSeries.X : R⟦X⟧) ^ t
  let h : ℕ → R⟦X⟧ := fun k ↦
    PowerSeries.X ^ (k + 1) *
      TauCeti.qPochhammer (-(PowerSeries.X ^ 2 : R⟦X⟧)) (PowerSeries.X ^ 2) k *
      PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ)
  have hg_zero : ∀ m t : ℕ, m < t → (g t).coeff m = 0 := fun m t hmt ↦
    PowerSeries.X_pow_dvd_iff.mp
      (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ t)) _)
      m (Nat.lt_succ_self m)
  have hh_zero : ∀ m k : ℕ, m < k → (h k).coeff m = 0 := fun m k hmk ↦ by
    dsimp only [h]; rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega
  have h2_zero : ∀ m k : ℕ, m < k → (2 * h k).coeff m = 0 := fun m k hmk ↦ by
    rw [show (2 : R⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, hh_zero m k hmk, mul_zero]
  have hg_sum : Summable g := (hasSum_of_coeff_zero_lt hg_zero).summable
  have hts_two : (∑' k : ℕ, 2 * h k) = 2 * ∑' k : ℕ, h k := by
    rw [(hasSum_of_coeff_zero_lt h2_zero).tsum_eq, (hasSum_of_coeff_zero_lt hh_zero).tsum_eq]
    ext m
    rw [show (2 : R⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_C_mul]
  have hsplit : (∑' t : ℕ, g t) = 1 + 2 * negRankSimplyPairedGF R := by
    rw [hg_sum.tsum_eq_zero_add]
    have hg0 : g 0 = 1 := by
      dsimp only [g]
      rw [TauCeti.qPochhammer_zero, Nat.cast_zero, PowerSeries.invQPochSeries_zero,
        pow_zero, mul_one, mul_one]
    have hg_succ : (∑' k : ℕ, g (k + 1)) = 2 * ∑' k : ℕ, h k := by
      have hterm : (fun k ↦ g (k + 1)) = fun k ↦ 2 * h k := by
        ext k; dsimp only [g, h]
        rw [qPochhammer_neg_one_eq_two_mul _ (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]; ring
      rw [hterm, hts_two]
    rw [hg0, hg_succ, negRankSimplyPairedGF_eq_tsum_sum]
  have hL : (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) * (PowerSeries.X ^ 2) ^ j)) =
      ∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * j + 1)) :=
    tprod_congr fun j ↦ by rw [← pow_mul, ← pow_succ']
  have hR : (∏' j : ℕ, (1 - (-1 : R⟦X⟧) * PowerSeries.X * (PowerSeries.X ^ 2) ^ j)) =
      Nat.Partition.oddDistinctsSeries R := by
    rw [Nat.Partition.oddDistinctsSeries_eq_tprod]
    exact tprod_congr fun j ↦ by
      rw [← pow_mul, neg_one_mul, neg_mul, mul_comm PowerSeries.X, ← pow_succ, sub_neg_eq_add]
  rw [hsplit, hL, hR] at hqbin
  have hmul := congrArg (Nat.Partition.oddsSeries R * ·) hqbin
  rw [← mul_assoc, Nat.Partition.oddsSeries_mul_tprod_one_sub_odd, one_mul,
    mul_comm (Nat.Partition.oddsSeries R),
    ← Nat.Partition.oddOverpartitionSeries_eq_oddDistinctsSeries_mul_oddsSeries] at hmul
  exact hmul

/-- Twice the count `M(n)` equals the odd overpartition count `\overline{p}_{\mathrm{odd}}(n)`
for every `n ≥ 1`. -/
theorem two_mul_negRankSimplyPairedCount (n : ℕ) (hn : 1 ≤ n) :
    2 * negRankSimplyPairedCount n = Nat.Partition.oddOverpartitionCount n := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    (one_add_two_mul_negRankSimplyPairedGF_eq_oddOverpartitionSeries ℤ)
  rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul, coeff_negRankSimplyPairedGF,
    Nat.Partition.coeff_oddOverpartitionSeries] at hcoeff
  exact Int.natCast_inj.mp (by exact_mod_cast hcoeff)

/-- **Odd-overpartition theorem** over an arbitrary characteristic-zero field `K`: for every
`n ≥ 1`, `M(n) = (1 / 2) * \overline{p}_{\mathrm{odd}}(n)` in `K`. -/
theorem odd_overpartition_theorem_field (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (hn : 1 ≤ n) :
    (negRankSimplyPairedCount n : K) =
      (1 / 2 : K) * (Nat.Partition.oddOverpartitionCount n : K) := by
  have h : (2 : K) * (negRankSimplyPairedCount n : K) =
      (Nat.Partition.oddOverpartitionCount n : K) := by
    exact_mod_cast two_mul_negRankSimplyPairedCount n hn
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  calc (negRankSimplyPairedCount n : K)
      = (1 / 2 : K) * ((2 : K) * (negRankSimplyPairedCount n : K)) := by
          rw [← mul_assoc, one_div, inv_mul_cancel₀ h2, one_mul]
    _ = (1 / 2 : K) * (Nat.Partition.oddOverpartitionCount n : K) := by rw [h]

/-- **Odd-overpartition theorem**: for every `n ≥ 1`,
`M(n) = (1 / 2) * \overline{p}_{\mathrm{odd}}(n)` in `ℚ`. -/
theorem odd_overpartition_theorem (n : ℕ) (hn : 1 ≤ n) :
    (negRankSimplyPairedCount n : ℚ) =
      (1 / 2 : ℚ) * (Nat.Partition.oddOverpartitionCount n : ℚ) :=
  odd_overpartition_theorem_field ℚ n hn

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity and boundary witnesses for `IsSimplyPaired`, `pairedDistinctCount`,
`odd_divisor_theorem`, and `odd_overpartition_theorem` on small partitions. -/
theorem simply_paired_witnesses :
    IsSimplyPaired partition431 ∧ IsSimplyPaired partition111 ∧
      ¬ IsSimplyPaired (⟨{1, 1, 1, 1}, by simp, by simp⟩ : Nat.Partition 4) ∧
      pairedDistinctCount partition431 = 0 ∧ pairedDistinctCount partition111 = 1 ∧
      evenNegRankSimplyPairedCount 1 = 1 ∧ oddNegRankSimplyPairedCount 1 = 0 ∧
      oddDivisorsCount 1 = 1 ∧ negRankSimplyPairedCount 1 = 1 ∧
      Nat.Partition.oddOverpartitionCount 1 = 2 := by
  have h431 : IsSimplyPaired partition431 := fun a ↦ by
    rw [partition431_parts]; simp only [Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]; split_ifs <;> omega
  have h111 : IsSimplyPaired partition111 := fun a ↦ by
    rw [partition111_parts]; simp only [Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]; split_ifs <;> omega
  have h1111 : ¬ IsSimplyPaired (⟨{1, 1, 1, 1}, by simp, by simp⟩ : Nat.Partition 4) := by
    intro h; have h1 := h 1; simp [Multiset.insert_eq_cons] at h1
  have hb431 : pairedDistinctCount partition431 = 0 := by
    have hp : pairedParts partition431 = 0 := by
      ext a; rw [count_pairedParts, Multiset.count_zero, partition431_parts]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    rw [pairedDistinctCount_def, hp]; simp
  have hb111 : pairedDistinctCount partition111 = 1 := by
    have hp : pairedParts partition111 = {1} := by
      ext a; rw [count_pairedParts, partition111_parts]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> simp_all
    rw [pairedDistinctCount_def, hp]; simp
  have hp1 : ∀ p : Nat.Partition 1, p = Nat.Partition.indiscrete 1 := fun p ↦ Subsingleton.elim p _
  have hsp1 : IsSimplyPaired (Nat.Partition.indiscrete 1) := fun a ↦ by
    rw [Nat.Partition.indiscrete_parts (by decide), Multiset.count_singleton]; split_ifs <;> decide
  have hpp1 : pairedParts (Nat.Partition.indiscrete 1) = 0 := by
    ext a; rw [count_pairedParts, Multiset.count_zero, Nat.Partition.indiscrete_parts (by decide),
      Multiset.count_singleton]; split_ifs <;> decide
  have hrank1 : pairingRank (Nat.Partition.indiscrete 1) < 0 := by
    have hunp : unpairedFinset (Nat.Partition.indiscrete 1) = {1} := by
      ext a; rw [mem_unpairedFinset_iff, Nat.Partition.indiscrete_parts (by decide),
        Multiset.count_singleton]; split_ifs with h <;> simp [h]
    have hS : pairingS (Nat.Partition.indiscrete 1) = 1 := by
      rw [pairingS_def, unpairedPartsList_def, hunp, Finset.sort_singleton]; decide
    rw [pairingRank_lt_zero_iff_subset_Ico, hS, hpp1]; simp
  have hb1 : pairedDistinctCount (Nat.Partition.indiscrete 1) = 0 := by
    rw [pairedDistinctCount_def, hpp1]; simp
  have he1 : evenNegRankSimplyPairedCount 1 = 1 := by
    rw [evenNegRankSimplyPairedCount_def]
    have hflt : (Finset.univ.filter fun p : Nat.Partition 1 ↦
        IsSimplyPaired p ∧ pairingRank p < 0 ∧ Even (pairedDistinctCount p)) =
        {Nat.Partition.indiscrete 1} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ hp1 p, fun h ↦ h ▸ ⟨hsp1, hrank1, by rw [hb1]; exact Even.zero⟩⟩
    rw [hflt, Finset.card_singleton]
  have ho1 : oddNegRankSimplyPairedCount 1 = 0 := by
    rw [oddNegRankSimplyPairedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨_, _, hodd⟩; rw [hp1 p, hb1] at hodd; exact Nat.not_odd_zero hodd
  have hd1 : oddDivisorsCount 1 = 1 := by rw [oddDivisorsCount_def, Nat.divisors_one]; decide
  have hm1 : negRankSimplyPairedCount 1 = 1 := by
    rw [← even_add_odd_negRankSimplyPairedCount 1, he1, ho1]
  exact ⟨h431, h111, h1111, hb431, hb111, he1, ho1, hd1, hm1,
    Nat.Partition.oddOverpartitionCount_one⟩

end Papers.arxiv_2608_22291
