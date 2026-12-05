module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_37.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle Lower Bounds for XOR-Missing-String (Claim 18, Lemma 17, Lemma 9)

This module proves the core combinatorial engine of the paper (Section 3.1.1):

- **Claim 18** (`claim18_sorted_occurrence_bound`, `claim18_sorted_occurrence_bound_real`):
  when `n`-bit strings are sorted in non-increasing order of occurrence count `cx_s` in a family
  `𝒳 ⊆ ({0, 1}^n)^m`, the `i`-th string occurs in at least `(|𝒳| - (i - 1)^m) / (2^n - i + 1)`
  inputs.
- **Lemma 17 / Lemma 9** (`xorMissingString_rectangle_bound_aux`, `lemma17_rectangle_bound`):
  for every rectangle `R = 𝒜 × ℬ` of density at least `2^{-m + 2}` (in `({0, 1}^{nm} × U) ×
  ({0, 1}^{nm} × V)` for arbitrary finite auxiliary spaces `U, V`, specializing to `U = V = Unit`
  for `|R| ≥ 2^{2nm - m + 2}`) and every candidate answer `s ∈ {0, 1}^n`, there exists a
  subrectangle `R' = 𝒜' × ℬ' ⊆ R` of size at least `2^{-2n - 2} |R|` on which `s` is never a
  solution to `XOR-Missing-String(n, m)`.
- **Iterated list-solver rectangle lemma** (`xorMissingString_rectangle_bound_list_aux`):
  iterating Lemma 17 along a list `S` of `L` strings produces a subrectangle of size at least
  `2^{-L(2n + 2)} |R|` on which no string in `S` is a solution.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Finset

/-! ### Auxiliary Counting Helpers and Claim 18 -/

/-- Number of elements `(X, u) ∈ 𝒳` whose list `X` contains the string `s`. -/
noncomputable def occurrenceCount {n m : ℕ} {U : Type*}
    (𝒳 : Finset (XorList n m × U)) (s : BitString n) : ℕ := by
  classical
  exact (𝒳.filter fun p => ∃ j : Fin m, p.1 j = s).card

/-- Auxiliary-space version of Claim 18 in natural-number form: if `e : Fin (2 ^ n) ≃ BitString n`
sorts `BitString n` in non-increasing order of `occurrenceCount 𝒳`, then for every `i : Fin (2^n)`,
`𝒳.card ≤ i.val ^ m * Fintype.card U + (2 ^ n - i.val) * occurrenceCount 𝒳 (e i)`. -/
theorem claim18_sorted_occurrence_bound_aux {n m : ℕ} {U : Type*} [Fintype U]
    (𝒳 : Finset (XorList n m × U)) (e : Fin (2 ^ n) ≃ BitString n)
    (he : Antitone fun idx => occurrenceCount 𝒳 (e idx)) (i : Fin (2 ^ n)) :
    𝒳.card ≤ i.val ^ m * Fintype.card U + (2 ^ n - i.val) * occurrenceCount 𝒳 (e i) := by
  classical
  let pref : Finset (BitString n) := (Finset.univ.filter fun j : Fin (2 ^ n) => j < i).image e
  let suff : Finset (Fin (2 ^ n)) := Finset.univ.filter fun j : Fin (2 ^ n) => i ≤ j
  let 𝒳_in : Finset (XorList n m × U) := 𝒳.filter fun p => ∀ k : Fin m, p.1 k ∈ pref
  let 𝒳_out : Finset (XorList n m × U) := 𝒳.filter fun p => ¬∀ k : Fin m, p.1 k ∈ pref
  have hsplit : 𝒳.card = 𝒳_in.card + 𝒳_out.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- Step 1: Bound `𝒳_in.card ≤ i.val ^ m * card U`.
  have hpref_card : pref.card = i.val := by
    rw [Finset.card_image_of_injective _ e.injective]
    have hset : (Finset.univ.filter fun j : Fin (2 ^ n) => j < i) =
        (Finset.range i.val).attach.image fun x =>
          ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.isLt⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj
        exact ⟨j.val, hj, rfl⟩
      · rintro ⟨a, ha, hja⟩
        exact hja ▸ ha
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have h_in_le : 𝒳_in.card ≤ i.val ^ m * Fintype.card U := by
    let allIn : Finset (XorList n m × U) :=
      Fintype.piFinset (fun _ : Fin m => pref) ×ˢ Finset.univ
    have hsub : 𝒳_in ⊆ allIn := by
      intro p hp
      rw [Finset.mem_product]
      refine ⟨Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩
    calc 𝒳_in.card ≤ allIn.card := Finset.card_le_card hsub
      _ = (Fintype.piFinset (fun _ : Fin m => pref)).card * (Finset.univ : Finset U).card :=
        Finset.card_product _ _
      _ = (∏ _k : Fin m, pref.card) * Fintype.card U := by
        rw [Fintype.card_piFinset, Finset.card_univ]
      _ = i.val ^ m * Fintype.card U := by
        rw [hpref_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Step 2: Bound `𝒳_out.card ≤ ∑ j ∈ suff, occurrenceCount 𝒳 (e j)`.
  have h_out_sub : 𝒳_out ⊆ suff.biUnion fun j => 𝒳.filter fun p => ∃ k : Fin m, p.1 k = e j := by
    intro p hp
    obtain ⟨hp𝒳, hnot⟩ := Finset.mem_filter.mp hp
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨e.symm (p.1 k), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      have hlt' : e.symm (p.1 k) < i := not_le.mp hlt
      apply hk
      exact Finset.mem_image.mpr ⟨e.symm (p.1 k),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, e.apply_symm_apply _⟩
    · rw [Finset.mem_filter]
      exact ⟨hp𝒳, k, (e.apply_symm_apply _).symm⟩
  have h_out_le_sum : 𝒳_out.card ≤ ∑ j ∈ suff, occurrenceCount 𝒳 (e j) := by
    calc 𝒳_out.card
        ≤ (suff.biUnion fun j => 𝒳.filter fun p => ∃ k : Fin m, p.1 k = e j).card :=
          Finset.card_le_card h_out_sub
      _ ≤ ∑ j ∈ suff, (𝒳.filter fun p => ∃ k : Fin m, p.1 k = e j).card :=
          Finset.card_biUnion_le
      _ = ∑ j ∈ suff, occurrenceCount 𝒳 (e j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold occurrenceCount
          congr 1
  -- Step 3: Bound the suffix sum by `(2 ^ n - i.val) * occurrenceCount 𝒳 (e i)`.
  have hsuff_card : suff.card = 2 ^ n - i.val := by
    have hcomp : (Finset.univ.filter fun j : Fin (2 ^ n) => j < i).card + suff.card = 2 ^ n := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 ^ n) => j < i) suff := by
        rw [Finset.disjoint_filter]
        intro j _ hlt hge
        exact not_le_of_gt hlt hge
      have hunion : (Finset.univ.filter fun j : Fin (2 ^ n) => j < i) ∪ suff = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, suff]
        simp [lt_or_ge]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter fun j : Fin (2 ^ n) => j < i).card = i.val := by
      rw [← hpref_card, Finset.card_image_of_injective _ e.injective]
    omega
  have hsum_le : ∑ j ∈ suff, occurrenceCount 𝒳 (e j) ≤
    (2 ^ n - i.val) * occurrenceCount 𝒳 (e i) := by
    calc ∑ j ∈ suff, occurrenceCount 𝒳 (e j)
        ≤ ∑ _j ∈ suff, occurrenceCount 𝒳 (e i) :=
          Finset.sum_le_sum fun j hj => he (Finset.mem_filter.mp hj).2
      _ = suff.card * occurrenceCount 𝒳 (e i) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 ^ n - i.val) * occurrenceCount 𝒳 (e i) := by rw [hsuff_card]
  omega

/-- **Claim 18** (Section 3.1.1): when `n`-bit strings are sorted in non-increasing order
`e 0, e 1, ..., e (2^n - 1)` of occurrence counts `cx_s` in `𝒳 ⊆ ({0, 1}^n)^m`, for every
`1 ≤ i ≤ 2^n` (indexed as `idx = ⟨i - 1, _⟩ : Fin (2^n)`),
`cx_{e idx} ≥ (|𝒳| - idx^m) / (2^n - idx)`. -/
theorem claim18_sorted_occurrence_bound {n m : ℕ}
    (𝒳 : Finset (XorList n m)) (e : Fin (2 ^ n) ≃ BitString n)
    (he : Antitone fun idx => (𝒳.filter fun X => ∃ k : Fin m, X k = e idx).card)
    (idx : Fin (2 ^ n)) :
    ((𝒳.card : ℝ) - (idx.val : ℝ) ^ m) / ((2 ^ n - idx.val : ℕ) : ℝ) ≤
      ((𝒳.filter fun X => ∃ k : Fin m, X k = e idx).card : ℝ) := by
  classical
  let 𝒳' : Finset (XorList n m × Unit) := 𝒳.map ⟨fun X => (X, ()), fun _ _ h => (Prod.mk.inj h).1⟩
  have hcard' : 𝒳'.card = 𝒳.card := Finset.card_map _
  have hocc : ∀ s : BitString n,
      occurrenceCount 𝒳' s = (𝒳.filter fun X => ∃ k : Fin m, X k = s).card := by
    intro s
    unfold occurrenceCount
    have hmap : 𝒳'.filter (fun p => ∃ k : Fin m, p.1 k = s) =
        (𝒳.filter fun X => ∃ k : Fin m, X k = s).map
          ⟨fun X => (X, ()), fun _ _ h => (Prod.mk.inj h).1⟩ := by
      ext ⟨X, u⟩
      simp only [𝒳', Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨a, ha, haeq⟩, hk⟩
        have hX : a = X := congrArg Prod.fst haeq
        subst hX
        exact ⟨a, ⟨ha, hk⟩, haeq⟩
      · rintro ⟨a, ⟨ha, hk⟩, haeq⟩
        have hX : a = X := congrArg Prod.fst haeq
        subst hX
        exact ⟨⟨a, ha, haeq⟩, hk⟩
    rw [hmap, Finset.card_map]
  have he' : Antitone fun j => occurrenceCount 𝒳' (e j) := by
    intro a b hab
    dsimp only
    rw [hocc, hocc]
    exact he hab
  have hnat := claim18_sorted_occurrence_bound_aux 𝒳' e he' idx
  rw [hcard', hocc, Fintype.card_unit, mul_one] at hnat
  have hpos : (0 : ℝ) < ((2 ^ n - idx.val : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt idx.isLt
  rw [div_le_iff₀ hpos]
  have hreal : (𝒳.card : ℝ) ≤
      (idx.val : ℝ) ^ m + ((2 ^ n - idx.val : ℕ) : ℝ) *
        ((𝒳.filter fun X => ∃ k : Fin m, X k = e idx).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ### Lemma 17 / Lemma 9: Rectangle Lower Bound for XOR-Missing-String -/

/-- Build an ordering equivalence `Fin (2 ^ n) ≃ BitString n` sorting `BitString n` in
non-increasing order of `f`. -/
private noncomputable def sortBitStringsDesc (n : ℕ) (f : BitString n → ℕ) :
    Fin (2 ^ n) ≃ BitString n :=
  let g : Fin (2 ^ n) → OrderDual ℕ := fun i => OrderDual.toDual (f ((BitString.equivFin n).symm i))
  (Tuple.sort g).trans (BitString.equivFin n).symm

private theorem sortBitStringsDesc_antitone (n : ℕ) (f : BitString n → ℕ) :
    Antitone fun i => f (sortBitStringsDesc n f i) := by
  intro a b hab
  exact Tuple.monotone_sort
    (fun i : Fin (2 ^ n) => OrderDual.toDual (f ((BitString.equivFin n).symm i))) hab

/-- AM-GM quadratic bound `4 * (a * (2 ^ n - a)) ≤ (2 ^ n) ^ 2`. -/
private theorem four_mul_mul_sub_le_sq (N a : ℕ) (ha : a ≤ N) :
    4 * (a * (N - a)) ≤ N ^ 2 := by
  zify [ha]
  nlinarith [sq_nonneg ((N : ℤ) - 2 * a)]

/-- Specialized `s = 0^n` case of the generalized rectangle lemma with arbitrary finite auxiliary
spaces `U, V`. -/
private theorem xorMissingString_rectangle_bound_zero_aux {n m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (𝒜 : Finset (XorList n m × U)) (ℬ : Finset (XorList n m × V))
    (hsize : 2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V ≤ 𝒜.card * ℬ.card) :
    ∃ (𝒜' : Finset (XorList n m × U)) (ℬ' : Finset (XorList n m × V)),
      𝒜' ⊆ 𝒜 ∧ ℬ' ⊆ ℬ ∧
      𝒜.card * ℬ.card ≤ 2 ^ (2 * n + 2) * (𝒜'.card * ℬ'.card) ∧
      ∀ p ∈ 𝒜', ∀ q ∈ ℬ', ¬(xorMissingString n m).rel p.1 q.1 (fun _ => false) := by
  classical
  -- Handle empty `𝒜` or `ℬ` trivially.
  by_cases hA0 : 𝒜.card = 0
  · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, ?_, by simp⟩
    simp [hA0]
  by_cases hB0 : ℬ.card = 0
  · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, ?_, by simp⟩
    simp [hB0]
  have hA_pos : 0 < 𝒜.card := Nat.pos_of_ne_zero hA0
  have hB_pos : 0 < ℬ.card := Nat.pos_of_ne_zero hB0
  have hU_pos : 0 < Fintype.card U := by
    obtain ⟨⟨_, u⟩, _⟩ := Finset.card_pos.mp hA_pos
    exact Fintype.card_pos_iff.mpr ⟨u⟩
  have hV_pos : 0 < Fintype.card V := by
    obtain ⟨⟨_, v⟩, _⟩ := Finset.card_pos.mp hB_pos
    exact Fintype.card_pos_iff.mpr ⟨v⟩
  have hA_le_all : 𝒜.card ≤ 2 ^ (n * m) * Fintype.card U := by
    calc 𝒜.card ≤ Fintype.card (XorList n m × U) := Finset.card_le_univ _
      _ = Fintype.card (XorList n m) * Fintype.card U := Fintype.card_prod _ _
      _ = 2 ^ (n * m) * Fintype.card U := by rw [XorList.card]
  -- Sort strings in non-increasing order of occurrence counts in `𝒜` and `ℬ`.
  let eX := sortBitStringsDesc n (occurrenceCount 𝒜)
  let eY := sortBitStringsDesc n (occurrenceCount ℬ)
  have heX : Antitone fun i => occurrenceCount 𝒜 (eX i) :=
    sortBitStringsDesc_antitone n (occurrenceCount 𝒜)
  have heY : Antitone fun i => occurrenceCount ℬ (eY i) :=
    sortBitStringsDesc_antitone n (occurrenceCount ℬ)
  -- Choose `tStar < 2 ^ n` maximal such that `2 * tStar ^ m * card U ≤ 𝒜.card` (here `i* = tStar +
  -- 1`).
  let S : Finset ℕ := (Finset.range (2 ^ n)).filter fun t => 2 * t ^ m * Fintype.card U ≤ 𝒜.card
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.two_pow_pos n, ?_⟩
    rw [zero_pow (by omega)]
    simp
  let tStar : ℕ := S.max' ⟨0, h0S⟩
  have htStar_mem : tStar ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have htStar_lt : tStar < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp htStar_mem).1
  have htStar_le_A : 2 * tStar ^ m * Fintype.card U ≤ 𝒜.card :=
    (Finset.mem_filter.mp htStar_mem).2
  have hA_lt_succ : 𝒜.card < 2 * (tStar + 1) ^ m * Fintype.card U := by
    by_cases hlt : tStar + 1 < 2 ^ n
    · by_contra hle
      have hmem : tStar + 1 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, not_lt.mp hle⟩
      have hle_max := Finset.le_max' S (tStar + 1) hmem
      omega
    · have heq : tStar + 1 = 2 ^ n := by omega
      rw [heq, ← Nat.pow_mul]
      have hpos : 0 < 2 ^ (n * m) * Fintype.card U :=
        Nat.mul_pos (Nat.two_pow_pos _) hU_pos
      linarith
  -- Deduce `2 * (2 ^ n - (tStar + 1)) ^ m * card V ≤ ℬ.card`.
  have htStar_le_B : 2 * (2 ^ n - (tStar + 1)) ^ m * Fintype.card V ≤ ℬ.card := by
    by_contra hgt
    have hB_lt : ℬ.card < 2 * (2 ^ n - (tStar + 1)) ^ m * Fintype.card V := not_le.mp hgt
    have hmul : 𝒜.card * ℬ.card <
        4 * ((tStar + 1) * (2 ^ n - (tStar + 1))) ^ m * Fintype.card U * Fintype.card V := by
      calc 𝒜.card * ℬ.card
          < (2 * (tStar + 1) ^ m * Fintype.card U) *
              (2 * (2 ^ n - (tStar + 1)) ^ m * Fintype.card V) :=
            Nat.mul_lt_mul_of_lt_of_lt hA_lt_succ hB_lt
        _ = 4 * ((tStar + 1) ^ m * (2 ^ n - (tStar + 1)) ^ m) *
              Fintype.card U * Fintype.card V := by ring
        _ = 4 * ((tStar + 1) * (2 ^ n - (tStar + 1))) ^ m *
              Fintype.card U * Fintype.card V := by rw [← Nat.mul_pow]
    have hpow_eq : 2 ^ (2 * n * m - m + 2) = 4 * (2 ^ (2 * n - 1)) ^ m := by
      have hsub : 2 * n * m - m = (2 * n - 1) * m := by
        rw [Nat.sub_mul, one_mul]
      rw [hsub, Nat.pow_add, Nat.pow_mul, mul_comm _ (2 ^ 2)]
    rw [hpow_eq] at hsize
    have hlt_pow : (2 ^ (2 * n - 1)) ^ m < ((tStar + 1) * (2 ^ n - (tStar + 1))) ^ m := by
      have h4UV : 0 < 4 * Fintype.card U * Fintype.card V := by positivity
      have hlt_all := lt_of_le_of_lt hsize hmul
      nlinarith
    have hlt_base : 2 ^ (2 * n - 1) < (tStar + 1) * (2 ^ n - (tStar + 1)) := by
      by_contra hle_base
      have := Nat.pow_le_pow_left (not_lt.mp hle_base) m
      omega
    have hquad := four_mul_mul_sub_le_sq (2 ^ n) (tStar + 1) (by omega)
    have hsq : (2 ^ n) ^ 2 = 2 * 2 ^ (2 * n - 1) := by
      rw [← Nat.pow_mul, mul_comm n 2]
      have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [h2n, Nat.pow_succ, mul_comm]
    have h4 : 4 * ((tStar + 1) * (2 ^ n - (tStar + 1))) ≤ 2 * 2 ^ (2 * n - 1) :=
      hsq ▸ hquad
    have hpos2 : 0 < 2 ^ (2 * n - 1) := Nat.two_pow_pos _
    omega
  -- Pigeonhole principle: `{eX 0, ..., eX tStar}` and `{eY 0, ..., eY (2^n - 1 - tStar)}` overlap.
  let idxX : Fin (2 ^ n) := ⟨tStar, htStar_lt⟩
  let idxY : Fin (2 ^ n) := ⟨2 ^ n - 1 - tStar, by omega⟩
  let prefX : Finset (BitString n) := (Finset.univ.filter fun j : Fin (2 ^ n) => j ≤ idxX).image eX
  let prefY : Finset (BitString n) := (Finset.univ.filter fun j : Fin (2 ^ n) => j ≤ idxY).image eY
  have hcard_le (k : Fin (2 ^ n)) (e : Fin (2 ^ n) ≃ BitString n) :
      ((Finset.univ.filter fun j : Fin (2 ^ n) => j ≤ k).image e).card = k.val + 1 := by
    rw [Finset.card_image_of_injective _ e.injective]
    have hset : (Finset.univ.filter fun j : Fin (2 ^ n) => j ≤ k) =
        (Finset.range (k.val + 1)).attach.image fun x =>
          ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.succ_le_of_lt k.isLt)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.le_def]
      constructor
      · intro hj
        exact ⟨j.val, Nat.lt_succ_of_le hj, rfl⟩
      · rintro ⟨a, ha, hja⟩
        have hja' : a = j.val := congrArg Fin.val hja
        omega
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hprefX_card : prefX.card = tStar + 1 := hcard_le idxX eX
  have hprefY_card : prefY.card = 2 ^ n - tStar := by
    change ((Finset.univ.filter fun j : Fin (2 ^ n) => j ≤ idxY).image eY).card = 2 ^ n - tStar
    rw [hcard_le idxY eY]
    dsimp only [idxY]
    omega
  have hinter_nonempty : (prefX ∩ prefY).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint prefX prefY := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hle : (prefX ∪ prefY).card ≤ Fintype.card (BitString n) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hprefX_card, hprefY_card, BitString.card] at hle
    omega
  obtain ⟨u, hu⟩ := hinter_nonempty
  obtain ⟨huX, huY⟩ := Finset.mem_inter.mp hu
  obtain ⟨jX, hjX, heXjX⟩ := Finset.mem_image.mp huX
  obtain ⟨jY, hjY, heYjY⟩ := Finset.mem_image.mp huY
  have hjX_le : jX ≤ idxX := (Finset.mem_filter.mp hjX).2
  have hjY_le : jY ≤ idxY := (Finset.mem_filter.mp hjY).2
  have hoccA_ge : occurrenceCount 𝒜 (eX idxX) ≤ occurrenceCount 𝒜 u := by
    rw [← heXjX]
    exact heX hjX_le
  have hoccB_ge : occurrenceCount ℬ (eY idxY) ≤ occurrenceCount ℬ u := by
    rw [← heYjY]
    exact heY hjY_le
  -- Apply Claim 18 to `𝒜` at `idxX` and `ℬ` at `idxY`.
  have hcA := claim18_sorted_occurrence_bound_aux 𝒜 eX heX idxX
  have hcB := claim18_sorted_occurrence_bound_aux ℬ eY heY idxY
  have h2A : 𝒜.card ≤ 2 ^ (n + 1) * occurrenceCount 𝒜 u := by
    have h1 : 𝒜.card ≤ 2 * (2 ^ n - tStar) * occurrenceCount 𝒜 (eX idxX) := by
      have hcA' : 𝒜.card ≤ tStar ^ m * Fintype.card U +
          (2 ^ n - tStar) * occurrenceCount 𝒜 (eX idxX) := hcA
      have hmulA : 2 * (tStar ^ m * Fintype.card U) ≤ 𝒜.card := by
        simpa [mul_assoc] using htStar_le_A
      have hmul2 : 2 * (2 ^ n - tStar) * occurrenceCount 𝒜 (eX idxX) =
          2 * ((2 ^ n - tStar) * occurrenceCount 𝒜 (eX idxX)) := by ring
      omega
    calc 𝒜.card ≤ 2 * (2 ^ n - tStar) * occurrenceCount 𝒜 (eX idxX) := h1
      _ ≤ 2 * 2 ^ n * occurrenceCount 𝒜 u := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) hoccA_ge
      _ = 2 ^ (n + 1) * occurrenceCount 𝒜 u := by rw [Nat.pow_succ, mul_comm (2 ^ n) 2]
  have h2B : ℬ.card ≤ 2 ^ (n + 1) * occurrenceCount ℬ u := by
    have hsub1 : idxY.val = 2 ^ n - (tStar + 1) := by
      dsimp only [idxY]
      omega
    have hsub2 : 2 ^ n - idxY.val = tStar + 1 := by
      rw [hsub1]
      omega
    rw [hsub2, hsub1] at hcB
    have h1 : ℬ.card ≤ 2 * (tStar + 1) * occurrenceCount ℬ (eY idxY) := by
      have hmulB : 2 * ((2 ^ n - (tStar + 1)) ^ m * Fintype.card V) ≤ ℬ.card := by
        simpa [mul_assoc] using htStar_le_B
      have hmul2 : 2 * (tStar + 1) * occurrenceCount ℬ (eY idxY) =
          2 * ((tStar + 1) * occurrenceCount ℬ (eY idxY)) := by ring
      omega
    calc ℬ.card ≤ 2 * (tStar + 1) * occurrenceCount ℬ (eY idxY) := h1
      _ ≤ 2 * 2 ^ n * occurrenceCount ℬ u := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hoccB_ge
      _ = 2 ^ (n + 1) * occurrenceCount ℬ u := by rw [Nat.pow_succ, mul_comm (2 ^ n) 2]
  -- Define `𝒜' = 𝒜_u` and `ℬ' = ℬ_u`.
  let 𝒜' : Finset (XorList n m × U) := 𝒜.filter fun p => ∃ k : Fin m, p.1 k = u
  let ℬ' : Finset (XorList n m × V) := ℬ.filter fun q => ∃ k : Fin m, q.1 k = u
  refine ⟨𝒜', ℬ', Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_⟩
  · have hA'_eq : 𝒜'.card = occurrenceCount 𝒜 u := by
      unfold occurrenceCount 𝒜'
      congr 1
    have hB'_eq : ℬ'.card = occurrenceCount ℬ u := by
      unfold occurrenceCount ℬ'
      congr 1
    rw [hA'_eq, hB'_eq]
    calc 𝒜.card * ℬ.card
        ≤ (2 ^ (n + 1) * occurrenceCount 𝒜 u) * (2 ^ (n + 1) * occurrenceCount ℬ u) :=
          Nat.mul_le_mul h2A h2B
      _ = (2 ^ (n + 1) * 2 ^ (n + 1)) * (occurrenceCount 𝒜 u * occurrenceCount ℬ u) := by ring
      _ = 2 ^ (2 * n + 2) * (occurrenceCount 𝒜 u * occurrenceCount ℬ u) := by
          rw [← Nat.pow_add]
          congr 2
          omega
  · intro p hp q hq hrel
    rw [xorMissingString_rel_iff] at hrel
    obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hq
    have hne := hrel i j
    rw [hi, hj, xorBitString_self] at hne
    exact hne rfl

/-- Generalized **Lemma 17** with arbitrary finite auxiliary spaces `U, V`: for any rectangle
`𝒜 × ℬ ⊆ (XorList n m × U) × (XorList n m × V)` with
`|𝒜| * |ℬ| ≥ 2^{2nm - m + 2} * |U| * |V|` and any string `s ∈ {0, 1}^n`, there exists a
subrectangle `𝒜' × ℬ' ⊆ 𝒜 × ℬ` with `|𝒜'| * |ℬ'| ≥ 2^{-(2n + 2)} |𝒜| * |ℬ|` on which `s` is never
a valid solution to `XOR-Missing-String(n, m)`. -/
theorem xorMissingString_rectangle_bound_aux {n m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (𝒜 : Finset (XorList n m × U)) (ℬ : Finset (XorList n m × V))
    (hsize : 2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V ≤ 𝒜.card * ℬ.card)
    (s : BitString n) :
    ∃ (𝒜' : Finset (XorList n m × U)) (ℬ' : Finset (XorList n m × V)),
      𝒜' ⊆ 𝒜 ∧ ℬ' ⊆ ℬ ∧
      𝒜.card * ℬ.card ≤ 2 ^ (2 * n + 2) * (𝒜'.card * ℬ'.card) ∧
      ∀ p ∈ 𝒜', ∀ q ∈ ℬ', ¬(xorMissingString n m).rel p.1 q.1 s := by
  classical
  -- Shift every Alice list `X` by `s` via the involution `shift`.
  let shift : XorList n m × U ≃ XorList n m × U :=
    { toFun := fun p => (fun k => xorBitString (p.1 k) s, p.2)
      invFun := fun p => (fun k => xorBitString (p.1 k) s, p.2)
      left_inv := fun ⟨X, u⟩ => by
        ext k i
        · simp
        · rfl
      right_inv := fun ⟨X, u⟩ => by
        ext k i
        · simp
        · rfl }
  let 𝒜s : Finset (XorList n m × U) := 𝒜.map shift.toEmbedding
  have h𝒜s_card : 𝒜s.card = 𝒜.card := Finset.card_map _
  obtain ⟨𝒜s', ℬ', h𝒜s'_sub, hℬ'_sub, hcard', hbad'⟩ :=
    xorMissingString_rectangle_bound_zero_aux hn hm 𝒜s ℬ (h𝒜s_card.symm ▸ hsize)
  let 𝒜' : Finset (XorList n m × U) := 𝒜s'.map shift.symm.toEmbedding
  refine ⟨𝒜', ℬ', ?_, hℬ'_sub, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    have hq' := h𝒜s'_sub hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq'
    have hinv : shift.symm (shift r) = r := shift.symm_apply_apply r
    simpa [hinv] using hr
  · have h𝒜'_card : 𝒜'.card = 𝒜s'.card := Finset.card_map _
    rw [h𝒜'_card, ← h𝒜s_card]
    exact hcard'
  · intro p hp q hq hrel
    rw [xorMissingString_rel_iff] at hrel
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    apply hbad' p' hp' q hq
    rw [xorMissingString_rel_iff]
    intro i j heq
    have hne := hrel i j
    apply hne
    have h1 : xorBitString (xorBitString ((shift.symm p').1 i) s) (q.1 j) = (fun _ => false) := by
      have : xorBitString ((shift.symm p').1 i) s = p'.1 i := by
        funext idx
        simp [shift]
      rw [this]
      exact heq.symm
    exact ((xorBitString_eq_iff _ _ _).mpr h1).symm

/-- **Lemma 17** (and informal **Lemma 9**, Section 3.1.1): let `n ≥ 1`, `1 ≤ m < 2^{n/2}`,
let `R = 𝒜 × ℬ ⊆ XorList n m × XorList n m` have size `|𝒜| * |ℬ| ≥ 2^{2nm - m + 2}`, and let
`s : BitString n`. Then there exists a subrectangle `𝒜' × ℬ' ⊆ 𝒜 × ℬ` of size at least
`2^{-2n - 2} * |𝒜| * |ℬ|` such that `s` is not a solution to `XOR-Missing-String(n, m)` on any
`(X, Y) ∈ 𝒜' × ℬ'`. -/
theorem lemma17_rectangle_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (𝒜 ℬ : Finset (XorList n m))
    (hsize : 2 ^ (2 * n * m - m + 2) ≤ 𝒜.card * ℬ.card) (s : BitString n) :
    ∃ (𝒜' ℬ' : Finset (XorList n m)),
      𝒜' ⊆ 𝒜 ∧ ℬ' ⊆ ℬ ∧
      (2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) * ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤
        ((𝒜'.card * ℬ'.card : ℕ) : ℝ) ∧
      ∀ X ∈ 𝒜', ∀ Y ∈ ℬ', ¬(xorMissingString n m).rel X Y s := by
  let emb : XorList n m ↪ XorList n m × Unit := ⟨fun X => (X, ()), fun _ _ h => (Prod.mk.inj h).1⟩
  let 𝒜u : Finset (XorList n m × Unit) := 𝒜.map emb
  let ℬu : Finset (XorList n m × Unit) := ℬ.map emb
  have h𝒜u : 𝒜u.card = 𝒜.card := Finset.card_map _
  have hℬu : ℬu.card = ℬ.card := Finset.card_map _
  have hsize' : 2 ^ (2 * n * m - m + 2) * Fintype.card Unit * Fintype.card Unit ≤
      𝒜u.card * ℬu.card := by
    simpa [h𝒜u, hℬu] using hsize
  obtain ⟨𝒜u', ℬu', hAsub, hBsub, hcard, hbad⟩ :=
    xorMissingString_rectangle_bound_aux hn hm 𝒜u ℬu hsize' s
  let proj : XorList n m × Unit ↪ XorList n m :=
    ⟨Prod.fst, fun ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h => Prod.ext h (Subsingleton.elim u₁ u₂)⟩
  let 𝒜' : Finset (XorList n m) := 𝒜u'.map proj
  let ℬ' : Finset (XorList n m) := ℬu'.map proj
  refine ⟨𝒜', ℬ', ?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨⟨X', u⟩, hmem, rfl⟩ := Finset.mem_map.mp hX
    obtain ⟨X'', hX'', heq⟩ := Finset.mem_map.mp (hAsub hmem)
    simpa [emb, Prod.mk.injEq] using (Prod.mk.inj heq).1 ▸ hX''
  · intro Y hY
    obtain ⟨⟨Y', v⟩, hmem, rfl⟩ := Finset.mem_map.mp hY
    obtain ⟨Y'', hY'', heq⟩ := Finset.mem_map.mp (hBsub hmem)
    simpa [emb, Prod.mk.injEq] using (Prod.mk.inj heq).1 ▸ hY''
  · have hA' : 𝒜'.card = 𝒜u'.card := Finset.card_map _
    have hB' : ℬ'.card = ℬu'.card := Finset.card_map _
    rw [hA', hB']
    rw [h𝒜u, hℬu] at hcard
    have hcast : ((𝒜.card * ℬ.card : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (2 * n + 2) * ((𝒜u'.card * ℬu'.card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hpow_neg : (2 : ℝ) ^ (-(2 * (n : ℤ) + 2)) = ((2 : ℝ) ^ (2 * n + 2))⁻¹ := by
      have hcastZ : (-(2 * (n : ℤ) + 2)) = -((2 * n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hcastZ, zpow_neg, zpow_natCast]
    rw [hpow_neg, inv_mul_le_iff₀ (by positivity)]
    exact hcast
  · intro X hX Y hY
    obtain ⟨⟨X', u⟩, hX', rfl⟩ := Finset.mem_map.mp hX
    obtain ⟨⟨Y', v⟩, hY', rfl⟩ := Finset.mem_map.mp hY
    exact hbad (X', u) hX' (Y', v) hY'

/-- Iterated list-solver version of Lemma 17 with auxiliary spaces `U, V`: given any list `S` of
candidate strings and a rectangle `𝒜 × ℬ` of size at least
`2^{2nm - m + 2 + (|S| - 1) * (2n + 2)} * |U| * |V|`, there exists a subrectangle `𝒜' × ℬ' ⊆ 𝒜 × ℬ`
with `|𝒜'| * |ℬ'| ≥ 2^{-|S| * (2n + 2)} * |𝒜| * |ℬ|` on which NO string `s ∈ S` is a solution to
`XOR-Missing-String(n, m)`. -/
theorem xorMissingString_rectangle_bound_list_aux {n m : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : List (BitString n))
    (𝒜 : Finset (XorList n m × U)) (ℬ : Finset (XorList n m × V))
    (hsize : 2 ^ (2 * n * m - m + 2 + (S.length - 1) * (2 * n + 2)) *
        Fintype.card U * Fintype.card V ≤ 𝒜.card * ℬ.card) :
    ∃ (𝒜' : Finset (XorList n m × U)) (ℬ' : Finset (XorList n m × V)),
      𝒜' ⊆ 𝒜 ∧ ℬ' ⊆ ℬ ∧
      𝒜.card * ℬ.card ≤ 2 ^ (S.length * (2 * n + 2)) * (𝒜'.card * ℬ'.card) ∧
      ∀ p ∈ 𝒜', ∀ q ∈ ℬ', ∀ s ∈ S, ¬(xorMissingString n m).rel p.1 q.1 s := by
  induction S generalizing 𝒜 ℬ with
  | nil =>
    exact ⟨𝒜, ℬ, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp⟩
  | cons s rest ih =>
    have hstep_size : 2 ^ (2 * n * m - m + 2) * Fintype.card U * Fintype.card V ≤
        𝒜.card * ℬ.card := by
      refine le_trans ?_ hsize
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    obtain ⟨𝒜₁, ℬ₁, hA₁, hB₁, hcard₁, hbad₁⟩ :=
      xorMissingString_rectangle_bound_aux hn hm 𝒜 ℬ hstep_size s
    cases rest with
    | nil =>
      refine ⟨𝒜₁, ℬ₁, hA₁, hB₁, by simpa using hcard₁, ?_⟩
      intro p hp q hq t ht
      rw [List.mem_singleton.mp ht]
      exact hbad₁ p hp q hq
    | cons s₂ rest₂ =>
      have hrest_size :
          2 ^ (2 * n * m - m + 2 + ((s₂ :: rest₂).length - 1) * (2 * n + 2)) *
            Fintype.card U * Fintype.card V ≤ 𝒜₁.card * ℬ₁.card := by
        have hmul :
            2 ^ (2 * n + 2) *
              (2 ^ (2 * n * m - m + 2 + ((s₂ :: rest₂).length - 1) * (2 * n + 2)) *
                Fintype.card U * Fintype.card V) ≤
            2 ^ (2 * n + 2) * (𝒜₁.card * ℬ₁.card) := by
          refine le_trans ?_ hcard₁
          refine le_trans ?_ hsize
          have hexp :
              2 ^ (2 * n + 2) *
                2 ^ (2 * n * m - m + 2 + ((s₂ :: rest₂).length - 1) * (2 * n + 2)) =
                2 ^ (2 * n * m - m + 2 + ((s :: s₂ :: rest₂).length - 1) * (2 * n + 2)) := by
            rw [← Nat.pow_add]
            congr 1
            simp only [List.length_cons, Nat.add_sub_cancel]
            ring
          exact le_of_eq (by
            calc 2 ^ (2 * n + 2) *
                (2 ^ (2 * n * m - m + 2 + ((s₂ :: rest₂).length - 1) * (2 * n + 2)) *
                  Fintype.card U * Fintype.card V)
                = (2 ^ (2 * n + 2) *
                    2 ^ (2 * n * m - m + 2 + ((s₂ :: rest₂).length - 1) * (2 * n + 2))) *
                    Fintype.card U * Fintype.card V := by ring
              _ = _ := by rw [hexp])
        exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)
      obtain ⟨𝒜₂, ℬ₂, hA₂, hB₂, hcard₂, hbad₂⟩ := ih 𝒜₁ ℬ₁ hrest_size
      refine ⟨𝒜₂, ℬ₂, hA₂.trans hA₁, hB₂.trans hB₁, ?_, ?_⟩
      · calc 𝒜.card * ℬ.card
            ≤ 2 ^ (2 * n + 2) * (𝒜₁.card * ℬ₁.card) := hcard₁
          _ ≤ 2 ^ (2 * n + 2) *
                (2 ^ ((s₂ :: rest₂).length * (2 * n + 2)) * (𝒜₂.card * ℬ₂.card)) :=
            Nat.mul_le_mul_left _ hcard₂
          _ = (2 ^ (2 * n + 2) * 2 ^ ((s₂ :: rest₂).length * (2 * n + 2))) *
                (𝒜₂.card * ℬ₂.card) := by ring
          _ = 2 ^ ((s :: s₂ :: rest₂).length * (2 * n + 2)) * (𝒜₂.card * ℬ₂.card) := by
            rw [← Nat.pow_add]
            congr 2
            simp only [List.length_cons]
            ring
      · intro p hp q hq t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hbad₁ p (hA₂ hp) q (hB₂ hq)
        · exact hbad₂ p hp q hq t ht'

end Papers.lipics_itcs_2026_37
