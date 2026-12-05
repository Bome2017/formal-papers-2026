module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.PseudoweightSingleLevel
import Papers.arxiv_2607_22350.EdgeCounts

/-!
# Pseudoweight Edge Counts and Recurrence (Result 5.2)

This module formalizes Result 5.2 (`\label{result:P_numbers}`, Lemma 3.10 of [Mitchell25a]) of
Chris J Mitchell and Peter R Wild, *Weight-constrained universal sequences* (arXiv:2607.22350v4):

- `pseudoWeightCount`: number of $k$-ary $n$-tuples with pseudoweight $r$.
- `pseudoWeightSubgraph_arcCount_eq_pseudoWeightCount`: arc count of $P_k^{r,r}(n-1)$.
- `result_P_numbers_i`–`result_P_numbers_v`, `result_P_numbers`: base values, total counts for
  even and odd $k$, and the recurrence relation for $r_{k,n,s}$.
- `witness_edgeCounts`: concrete non-vacuity witness for $H_3^{1,2}(2)$ ($18$ arcs) and
  $P_4^{4,4}(2)$ ($6$ arcs).

## Source correspondence

Corresponds to Result 5.2 (`\label{result:P_numbers}`, Lemma 3.10 of [Mitchell25a]) of
`arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function

section PseudoweightCountHelpers

private def equivSnoc (k n : ℕ) : KTuple k (n + 1) ≃ KTuple k n × ZMod k where
  toFun a := (tupleOfFn fun i : Fin n ↦ coord a i.castSucc, coord a (Fin.last n))
  invFun p := tupleOfFn (Fin.snoc (coord p.1) p.2)
  left_inv a := by
    ext i
    simp only [coord_tupleOfFn]
    refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := by
    rcases p with ⟨a, x⟩
    ext i <;> simp

private lemma card_ktuple (k n : ℕ) [NeZero k] : Fintype.card (KTuple k n) = k ^ n := by
  rw [Fintype.card_congr (DeBruijnVertex.equivTuple (ZMod k) n)]
  simp [ZMod.card]

private lemma card_filter_ktuple_succ {k n : ℕ} [NeZero k] (P : KTuple k (n + 1) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : KTuple k n × ZMod k ↦ P ((equivSnoc k n).symm p)).card :=
  Finset.card_bij (fun a _ ↦ equivSnoc k n a)
    (fun a ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ (equivSnoc k n).injective h)
    (fun p hp ↦ ⟨(equivSnoc k n).symm p, by simpa using hp, Equiv.apply_symm_apply _ _⟩)

private lemma card_filter_prod_snd {α β : Type*} [Fintype α] [Fintype β]
    (Q : α → β → Prop) [DecidableRel Q] :
    (Finset.univ.filter fun p : α × β ↦ Q p.1 p.2).card =
      ∑ x : β, (Finset.univ.filter fun a : α ↦ Q a x).card := by
  classical
  have h : (Finset.univ.filter fun p : α × β ↦ Q p.1 p.2) =
      (Finset.univ : Finset β).biUnion fun x ↦ (Finset.univ.filter fun a : α ↦ Q a x) ×ˢ {x} := by
    ext ⟨a, x⟩; simp
  rw [h, Finset.card_biUnion]
  · simp
  · intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_product, Finset.mem_singleton]
    rintro ⟨a, z⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact hxy rfl

private lemma pseudoWeight_equivSnoc_symm {k n : ℕ} (p : KTuple k n × ZMod k) :
    pseudoWeight ((equivSnoc k n).symm p) = pseudoWeight p.1 + pseudoSymbolWeight k p.2 := by
  rcases p with ⟨a, x⟩
  simp only [pseudoWeight_def, Fin.sum_univ_castSucc, equivSnoc, Equiv.coe_fn_symm_mk,
    coord_tupleOfFn, Fin.snoc_castSucc, Fin.snoc_last]

end PseudoweightCountHelpers

section PseudoweightEdgeCount

/-- The number of $k$-ary $n$-tuples whose pseudoweight equals `r`. -/
def pseudoWeightCount (k n : ℕ) [NeZero k] (r : ℚ) : ℕ :=
  (Finset.univ.filter fun a : KTuple k n ↦ pseudoWeight a = r).card

/-- Definitional unfolding of `pseudoWeightCount`. -/
lemma pseudoWeightCount_def (k n : ℕ) [NeZero k] (r : ℚ) :
    pseudoWeightCount k n r =
      (Finset.univ.filter fun a : KTuple k n ↦ pseudoWeight a = r).card := by
  unfold pseudoWeightCount
  rfl

/-- The number of arcs in $P_k^{r,r}(n-1)$ equals `pseudoWeightCount k n r`. -/
theorem pseudoWeightSubgraph_arcCount_eq_pseudoWeightCount {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (r : ℚ) :
    (pseudoWeightSubgraph (k := k) (n := n) hn r r).coe.arcCount = pseudoWeightCount k n r := by
  change (weightSubgraph (k := k) hn pseudoWeight r r).coe.arcCount = _
  rw [weightSubgraph_arcCount_eq_card_filter, pseudoWeightCount_def]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨le_of_eq h.symm, le_of_eq h⟩⟩

private lemma pseudoWeightCount_one_eq_card_zmod (k : ℕ) [NeZero k] (r : ℚ) :
    pseudoWeightCount k 1 r =
      (Finset.univ.filter fun x : ZMod k ↦ pseudoSymbolWeight k x = r).card := by
  rw [pseudoWeightCount_def]
  refine Finset.card_bij (fun a _ ↦ coord a ⟨0, Nat.zero_lt_one⟩)
    (fun a ha ↦ by simpa [pseudoWeight_def] using ha)
    (fun _ _ _ _ h ↦ by ext i; fin_cases i; exact h)
    (fun x hx ↦ ⟨tupleOfFn fun _ : Fin 1 ↦ x, by simpa [pseudoWeight_def] using hx, by simp⟩)

/-- Base counts for single-symbol tuples (`n = 1`) when `k > 2` is even. -/
theorem result_P_numbers_i {k : ℕ} [NeZero k] (hk : 2 < k) (heven : Even k) :
    (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (i : ℚ) ≠ (k : ℚ) / 2 → pseudoWeightCount k 1 i = 1) ∧
      pseudoWeightCount k 1 ((k : ℚ) / 2) = 2 := by
  constructor
  · intro i hi1 hik hne
    rw [pseudoWeightCount_one_eq_card_zmod]
    have hval_i : ((i : ZMod k)).val = i := ZMod.val_natCast_of_lt (by omega)
    have hi_nz : (i : ZMod k) ≠ 0 := fun hz ↦ by
      have := congrArg ZMod.val hz; rw [hval_i, ZMod.val_zero] at this; omega
    have hset :
        (Finset.univ.filter fun x : ZMod k ↦ pseudoSymbolWeight k x = (i : ℚ)) =
          {(i : ZMod k)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · rw [hx0, pseudoSymbolWeight_zero] at hx; exact absurd hx.symm hne
        · rw [pseudoSymbolWeight_of_ne_zero hx0] at hx
          exact ZMod.val_injective k ((Nat.cast_injective hx).trans hval_i.symm)
      · rintro rfl; rw [pseudoSymbolWeight_of_ne_zero hi_nz, hval_i]
    rw [hset, Finset.card_singleton]
  · rw [pseudoWeightCount_one_eq_card_zmod]
    rcases heven with ⟨m, rfl⟩
    have hval_m : ((m : ZMod (m + m))).val = m := ZMod.val_natCast_of_lt (by omega)
    have hm_nz : (m : ZMod (m + m)) ≠ 0 := fun hz ↦ by
      have := congrArg ZMod.val hz; rw [hval_m, ZMod.val_zero] at this; omega
    have hset :
        (Finset.univ.filter fun x : ZMod (m + m) ↦
          pseudoSymbolWeight (m + m) x = ((m + m : ℕ) : ℚ) / 2) =
          {0, (m : ZMod (m + m))} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← pseudoSymbolWeight_zero (m + m),
        pseudoSymbolWeight_eq_iff_of_even (by omega) ⟨m, rfl⟩]
      constructor
      · rintro (rfl | ⟨rfl | hxv, _⟩)
        · exact .inl rfl
        · exact .inl rfl
        · exact .inr (ZMod.val_injective _ (by omega))
      · rintro (rfl | rfl)
        · exact .inl rfl
        · exact .inr ⟨.inr (by omega), .inl rfl⟩
    rw [hset, Finset.card_pair hm_nz.symm]

/-- Base counts for single-symbol tuples (`n = 1`) when `k > 2` is odd. -/
theorem result_P_numbers_ii {k : ℕ} [NeZero k] (hk : 2 < k) (hodd : Odd k) :
    (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → pseudoWeightCount k 1 i = 1) ∧
      pseudoWeightCount k 1 ((k : ℚ) / 2) = 1 := by
  have hinj := pseudoSymbolWeight_inj_of_odd hk hodd
  constructor
  · intro i hi1 hik
    rw [pseudoWeightCount_one_eq_card_zmod]
    have hval_i : ((i : ZMod k)).val = i := ZMod.val_natCast_of_lt (by omega)
    have hi_nz : (i : ZMod k) ≠ 0 := fun hz ↦ by
      have := congrArg ZMod.val hz; rw [hval_i, ZMod.val_zero] at this; omega
    have hset :
        (Finset.univ.filter fun x : ZMod k ↦ pseudoSymbolWeight k x = (i : ℚ)) =
          {(i : ZMod k)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← show pseudoSymbolWeight k (i : ZMod k) = (i : ℚ) by
        rw [pseudoSymbolWeight_of_ne_zero hi_nz, hval_i]]
      exact hinj.eq_iff
    rw [hset, Finset.card_singleton]
  · rw [pseudoWeightCount_one_eq_card_zmod]
    have hset :
        (Finset.univ.filter fun x : ZMod k ↦ pseudoSymbolWeight k x = (k : ℚ) / 2) =
          {(0 : ZMod k)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← pseudoSymbolWeight_zero k]
      exact hinj.eq_iff
    rw [hset, Finset.card_singleton]

private lemma even_twoPseudoWeight_of_even {k n : ℕ} (heven : Even k) (a : KTuple k n) :
    Even (twoPseudoWeight a) := by
  rw [twoPseudoWeight_def]
  refine Finset.even_sum _ fun i _ ↦ ?_
  rw [twoPseudoSymbolWeight_def]
  split_ifs
  · exact heven
  · exact even_two_mul _

/-- Total-count identity for pseudoweight when `k > 2` is even. -/
theorem result_P_numbers_iii {k n : ℕ} [NeZero k] (hk : 2 < k) (heven : Even k) :
    ∑ i ∈ Finset.Icc n (n * (k - 1)), pseudoWeightCount k n i = k ^ n := by
  have hpart :
      (Finset.univ : Finset (KTuple k n)) =
        (Finset.Icc n (n * (k - 1))).biUnion fun i ↦
          Finset.univ.filter fun a : KTuple k n ↦ pseudoWeight a = (i : ℚ) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
      true_iff]
    obtain ⟨m, hm⟩ := even_twoPseudoWeight_of_even heven a
    have hpw : pseudoWeight a = (m : ℚ) := by
      have h2 := two_mul_pseudoWeight a
      rw [hm] at h2; push_cast at h2; linarith
    have hlo : (n : ℚ) ≤ (m : ℚ) := hpw ▸ nat_le_pseudoWeight (by omega) a
    have hhi : (m : ℚ) ≤ ((n * (k - 1) : ℕ) : ℚ) := by
      have h := pseudoWeight_le_mul_sub_one (by omega) a
      rw [hpw] at h
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    exact ⟨m, ⟨Nat.cast_le.mp hlo, Nat.cast_le.mp hhi⟩, hpw⟩
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, card_ktuple, Finset.card_biUnion] at hcard
  · simpa only [pseudoWeightCount_def] using hcard.symm
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a hai haj
    exact hij (Nat.cast_injective (hai.symm.trans haj))

/-- Total-count identity for pseudoweight when `k > 2` is odd. -/
theorem result_P_numbers_iv {k n : ℕ} [NeZero k] (hk : 2 < k) :
    ∑ j ∈ Finset.range (2 * n * (k - 2) + 1),
      pseudoWeightCount k n ((n : ℚ) + (j : ℚ) / 2) = k ^ n := by
  have hpart :
      (Finset.univ : Finset (KTuple k n)) =
        (Finset.range (2 * n * (k - 2) + 1)).biUnion fun j ↦
          Finset.univ.filter fun a : KTuple k n ↦
            pseudoWeight a = (n : ℚ) + (j : ℚ) / 2 := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and,
      true_iff]
    have h2 := two_mul_pseudoWeight a
    have hlo : (n : ℚ) ≤ pseudoWeight a := nat_le_pseudoWeight (by omega) a
    have hhi : pseudoWeight a ≤ (n : ℚ) * ((k : ℚ) - 1) :=
      pseudoWeight_le_mul_sub_one (by omega) a
    have h2lo : 2 * n ≤ twoPseudoWeight a := (Nat.cast_le (α := ℚ)).mp (by push_cast; linarith)
    have h2hi : twoPseudoWeight a ≤ 2 * n * (k - 1) := by
      refine (Nat.cast_le (α := ℚ)).mp ?_
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    refine ⟨twoPseudoWeight a - 2 * n, ?_, ?_⟩
    · have hmul : 2 * n * (k - 1) = 2 * n * (k - 2) + 2 * n := by
        rw [show k - 1 = (k - 2) + 1 by omega, mul_add, mul_one]
      omega
    · have hsub : ((twoPseudoWeight a - 2 * n : ℕ) : ℚ) =
          (twoPseudoWeight a : ℚ) - 2 * (n : ℚ) := by
        rw [Nat.cast_sub h2lo, Nat.cast_mul, Nat.cast_ofNat]
      rw [hsub]; linarith
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_univ, card_ktuple, Finset.card_biUnion] at hcard
  · simpa only [pseudoWeightCount_def] using hcard.symm
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a hai haj
    exact hij (Nat.cast_injective (by linarith : (i : ℚ) = (j : ℚ)))

/-- Recurrence relation for the pseudoweight edge count `pseudoWeightCount k n s` when `n ≥ 2`. -/
theorem result_P_numbers_v {k n : ℕ} [NeZero k] (hk : 2 < k) (hn : 2 ≤ n) (s : ℚ) :
    pseudoWeightCount k n s =
      (∑ i ∈ Finset.Icc 1 (k - 1), pseudoWeightCount k (n - 1) (s - i)) +
        pseudoWeightCount k (n - 1) (s - (k : ℚ) / 2) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pseudoWeightCount_def, card_filter_ktuple_succ]
  simp_rw [pseudoWeight_equivSnoc_symm]
  rw [card_filter_prod_snd
    (fun (a : KTuple k m) (x : ZMod k) ↦ pseudoWeight a + pseudoSymbolWeight k x = s)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod k)), add_comm]
  have hrew (x : ZMod k) :
      (Finset.univ.filter fun a : KTuple k m ↦ pseudoWeight a + pseudoSymbolWeight k x = s).card =
        pseudoWeightCount k m (s - pseudoSymbolWeight k x) := by
    rw [pseudoWeightCount_def]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hrew]
  congr 1
  · refine Finset.sum_bij (fun (x : ZMod k) _ ↦ x.val) ?_ (fun _ _ _ _ h ↦ ZMod.val_injective k h)
      ?_ ?_
    · intro x hx
      have hnz : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hpos : 1 ≤ x.val :=
        Nat.one_le_iff_ne_zero.mpr fun hv ↦ hnz ((ZMod.val_eq_zero x).mp hv)
      have hlt := ZMod.val_lt x
      exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      have hval : ((i : ZMod k)).val = i := ZMod.val_natCast_of_lt (by omega)
      have hnz : (i : ZMod k) ≠ 0 := fun hz ↦ by
        have := congrArg ZMod.val hz; rw [hval, ZMod.val_zero] at this; omega
      exact ⟨(i : ZMod k), Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩, hval⟩
    · intro x hx
      rw [pseudoSymbolWeight_of_ne_zero (Finset.mem_erase.mp hx).1]
  · rw [pseudoSymbolWeight_zero]

/-- Combined Result 5.2: base values, total-count identities, and
recurrence relation for the pseudoweight edge counts `pseudoWeightCount k n s`. -/
theorem result_P_numbers {k n : ℕ} [NeZero k] (hk : 2 < k) :
    (Even k →
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (i : ℚ) ≠ (k : ℚ) / 2 → pseudoWeightCount k 1 i = 1) ∧
        pseudoWeightCount k 1 ((k : ℚ) / 2) = 2) ∧
    (Odd k →
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → pseudoWeightCount k 1 i = 1) ∧
        pseudoWeightCount k 1 ((k : ℚ) / 2) = 1) ∧
    (Even k → ∑ i ∈ Finset.Icc n (n * (k - 1)), pseudoWeightCount k n i = k ^ n) ∧
    (Odd k →
      ∑ j ∈ Finset.range (2 * n * (k - 2) + 1),
        pseudoWeightCount k n ((n : ℚ) + (j : ℚ) / 2) = k ^ n) ∧
    (2 ≤ n → ∀ s : ℚ, pseudoWeightCount k n s =
      (∑ i ∈ Finset.Icc 1 (k - 1), pseudoWeightCount k (n - 1) (s - i)) +
        pseudoWeightCount k (n - 1) (s - (k : ℚ) / 2)) :=
  ⟨result_P_numbers_i hk, result_P_numbers_ii hk, fun h ↦ result_P_numbers_iii hk h,
    fun _ ↦ result_P_numbers_iv hk, fun h ↦ result_P_numbers_v hk h⟩

end PseudoweightEdgeCount

section Witnesses

private lemma pseudoWeightCount_eq_zero_of_lt {k n : ℕ} [NeZero k] (hk : 2 ≤ k) {r : ℚ}
    (hr : r < (n : ℚ)) : pseudoWeightCount k n r = 0 := by
  rw [pseudoWeightCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ h
  have hle := nat_le_pseudoWeight hk a
  linarith

private lemma pseudoWeightCount_four_step {n : ℕ} (hn : 2 ≤ n) (s : ℚ) :
    pseudoWeightCount 4 n s =
      pseudoWeightCount 4 (n - 1) (s - 1) + 2 * pseudoWeightCount 4 (n - 1) (s - 2) +
        pseudoWeightCount 4 (n - 1) (s - 3) := by
  rw [result_P_numbers_v (k := 4) (by omega) hn s]
  have hIcc : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have hdiv : ((4 : ℕ) : ℚ) / 2 = 2 := by norm_num
  rw [hdiv]
  norm_num
  ring

/-- Concrete non-vacuity witness checking the Hamming and pseudoweight edge-count formulas at
small parameters ($H_3^{1,2}(2)$ has 18 arcs and $P_4^{4,4}(2)$ has 6 arcs). -/
theorem witness_edgeCounts :
    (hammingSubgraph (k := 3) (n := 3) (by omega) 1 2).coe.arcCount = 18 ∧
    (pseudoWeightSubgraph (k := 4) (n := 3) (by omega) 4 4).coe.arcCount = 6 := by
  refine ⟨witness_hammingCounts, ?_⟩
  rw [pseudoWeightSubgraph_arcCount_eq_pseudoWeightCount]
  have h1 := result_P_numbers_i (k := 4) (by omega) ⟨2, rfl⟩
  have h1_1 : pseudoWeightCount 4 1 1 = 1 := h1.1 1 (by omega) (by omega) (by norm_num)
  have h1_2 : pseudoWeightCount 4 1 2 = 2 := by
    rw [show (2 : ℚ) = ((4 : ℕ) : ℚ) / 2 by norm_num]; exact h1.2
  have h1_0 : pseudoWeightCount 4 1 0 = 0 :=
    pseudoWeightCount_eq_zero_of_lt (by omega) (by norm_num)
  have h1_neg : pseudoWeightCount 4 1 (-1) = 0 :=
    pseudoWeightCount_eq_zero_of_lt (by omega) (by norm_num)
  have h2_1 : pseudoWeightCount 4 2 1 = 0 :=
    pseudoWeightCount_eq_zero_of_lt (by omega) (by norm_num)
  have h2_2 : pseudoWeightCount 4 2 2 = 1 := by
    rw [pseudoWeightCount_four_step (by omega) 2]
    norm_num [h1_1, h1_0, h1_neg]
  have h2_3 : pseudoWeightCount 4 2 3 = 4 := by
    rw [pseudoWeightCount_four_step (by omega) 3]
    norm_num [h1_2, h1_1, h1_0]
  rw [pseudoWeightCount_four_step (by omega) 4]
  norm_num [h2_3, h2_2, h2_1]

end Witnesses

end Papers.arxiv_2607_22350
