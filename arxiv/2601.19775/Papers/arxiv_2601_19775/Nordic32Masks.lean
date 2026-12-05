module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Basic
public import Mathlib.Tactic.FinCases

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nordic32 Bitmask Primitives, Core Dominance Reduction, and Fort Table Validation

Provides the 60-bit mask representation, 6-bit population count, base-`4096` packed vector
arithmetics, the 36-vertex core closed-neighborhood dominance reduction for `nordic32Graph`, and
the `FortMap` binary-tree validator for fort and fort-closure verification.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_19775

open SimpleGraph

/-! ### 1. 60-Bit Masks and Population Count -/

section BitMasks

/-- Bit `i` of natural number `m` as a boolean. -/
@[expose] def bitAt (m i : ℕ) : Bool :=
  (m / 2 ^ i) % 2 == 1

/-- The subset of `Fin 60` encoded by bitmask `m`. -/
@[expose] def maskToSet (m : ℕ) : Set (Fin 60) :=
  {x : Fin 60 | bitAt m x.val = true}

/-- The finite subset of `Fin 60` encoded by bitmask `m`. -/
@[expose] def maskToFinset (m : ℕ) : Finset (Fin 60) :=
  Finset.univ.filter fun x : Fin 60 ↦ bitAt m x.val = true

/-- Membership characterization for `maskToSet`. -/
theorem mem_maskToSet (m : ℕ) (x : Fin 60) :
    x ∈ maskToSet m ↔ bitAt m x.val = true :=
  Iff.rfl

private lemma coe_maskToFinset (m : ℕ) :
    (maskToFinset m : Set (Fin 60)) = maskToSet m := by
  ext x; simp [maskToFinset, maskToSet]

/-- Equivalence between `bitAt` and `Nat.testBit`. -/
theorem bitAt_eq_testBit (m i : ℕ) : bitAt m i = m.testBit i := by
  rw [bitAt, Nat.testBit_eq_decide_div_mod_eq]; rfl

/-- Any set bit of a mask below `2 ^ 60` has index strictly below `60`. -/
theorem bitAt_lt_sixty {m i : ℕ} (hm : m < 2 ^ 60) (h : bitAt m i = true) : i < 60 := by
  by_contra hge
  have hpow : 2 ^ 60 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
  have h0 : m / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hm hpow)
  simp [bitAt, h0] at h

/-- Bitwise OR of `bitAt`. -/
theorem bitAt_lor (a b i : ℕ) : bitAt (Nat.lor a b) i = (bitAt a i || bitAt b i) := by
  simp only [bitAt_eq_testBit]
  exact Nat.testBit_or a b i

/-- Bitwise AND of `bitAt`. -/
theorem bitAt_land (a b i : ℕ) : bitAt (Nat.land a b) i = (bitAt a i && bitAt b i) := by
  simp only [bitAt_eq_testBit]
  exact Nat.testBit_and a b i

/-- Power-of-two bit mask predicate. -/
theorem bitAt_two_pow (v i : ℕ) : bitAt (2 ^ v) i = decide (v = i) := by
  rw [bitAt_eq_testBit, Nat.testBit_two_pow]

/-- Bitwise XOR of `bitAt`. -/
theorem bitAt_xor (a b i : ℕ) : bitAt (Nat.xor a b) i = (bitAt a i != bitAt b i) := by
  simp only [bitAt_eq_testBit]
  exact Nat.testBit_xor a b i

/-- Union characterization of `maskToSet (Nat.lor a b)`. -/
theorem maskToSet_lor (a b : ℕ) :
    maskToSet (Nat.lor a b) = maskToSet a ∪ maskToSet b := by
  ext x
  simp only [mem_maskToSet, Set.mem_union]
  rw [bitAt_lor, Bool.or_eq_true]

/-- Intersection characterization of `maskToSet (Nat.land a b)`. -/
theorem maskToSet_land (a b : ℕ) :
    maskToSet (Nat.land a b) = maskToSet a ∩ maskToSet b := by
  ext x
  simp only [mem_maskToSet, Set.mem_inter_iff]
  rw [bitAt_land, Bool.and_eq_true]

/-- The zero mask encodes the empty set. -/
theorem maskToSet_zero : maskToSet 0 = ∅ := by
  ext x; simp [mem_maskToSet, bitAt]

private lemma maskToSet_nonempty_of_ne_zero {m : ℕ} (hm0 : m ≠ 0) (hm60 : m < 2 ^ 60) :
    (maskToSet m).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  apply hm0
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.zero_testBit, ← bitAt_eq_testBit]
  by_cases hi : i < 60
  · have hmem : (⟨i, hi⟩ : Fin 60) ∉ maskToSet m :=
      Set.eq_empty_iff_forall_notMem.mp hemp ⟨i, hi⟩
    exact Bool.eq_false_iff.mpr (by simpa [mem_maskToSet] using hmem)
  · have hpow : 2 ^ 60 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp [bitAt, Nat.div_eq_of_lt (lt_of_lt_of_le hm60 hpow)]

/-- Bitwise disjoint masks encode disjoint sets in `Fin 60`. -/
theorem disjoint_maskToSet_of_land_eq_zero {a b : ℕ} (h : Nat.land a b = 0) :
    Disjoint (maskToSet a) (maskToSet b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hx' : x ∈ maskToSet (Nat.land a b) := by rw [maskToSet_land]; exact ⟨hxa, hxb⟩
  rw [h, maskToSet_zero] at hx'
  exact hx'

/-- Setting bit `v` inserts `v` into `maskToSet`. -/
theorem maskToSet_lor_pow2 (a : ℕ) (v : Fin 60) :
    maskToSet (Nat.lor a (2 ^ v.val)) = insert v (maskToSet a) := by
  ext x
  simp only [mem_maskToSet, bitAt_lor, Bool.or_eq_true, bitAt_two_pow, decide_eq_true_eq,
    Set.mem_insert_iff, Fin.ext_iff]
  tauto

/-- Clearing set bit `v` removes `v` from `maskToSet`. -/
theorem maskToSet_xor_pow2 {a : ℕ} {v : Fin 60} (hv : bitAt a v.val = true) :
    maskToSet (Nat.xor a (2 ^ v.val)) = maskToSet a \ {v} := by
  ext x
  simp only [mem_maskToSet, bitAt_xor, bitAt_two_pow, Set.mem_sdiff, Set.mem_singleton_iff]
  by_cases hxv : v.val = x.val
  · have hxv' : x = v := Fin.ext hxv.symm
    subst hxv'
    simp [hv]
  · have hxv' : x ≠ v := fun h ↦ hxv (congrArg Fin.val h).symm
    have hbeq : decide (v.val = x.val) = false := decide_eq_false hxv
    simp [hbeq, hxv']

/-- Population count of the lowest `6` bits of `x`. -/
@[expose] def pop6 (x : ℕ) : ℕ :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) +
  ((x / 8) % 2) + ((x / 16) % 2) + ((x / 32) % 2)

/-- Population count of the lowest `60` bits of `x`. -/
@[expose] def pop60 (x : ℕ) : ℕ :=
  pop6 (x % 64) + pop6 ((x / 64) % 64) + pop6 ((x / 4096) % 64) +
  pop6 ((x / 262144) % 64) + pop6 ((x / 16777216) % 64) + pop6 ((x / 1073741824) % 64) +
  pop6 ((x / 68719476736) % 64) + pop6 ((x / 4398046511104) % 64) +
  pop6 ((x / 281474976710656) % 64) + pop6 ((x / 18014398509481984) % 64)

private lemma mod_two_eq_ite (n : ℕ) : n % 2 = if (n % 2 == 1) then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma div_mod64_div (x k j : ℕ) (hj : j < 6) :
    ((x / 64 ^ k) % 64 / 2 ^ j) % 2 = (x / 2 ^ (6 * k + j)) % 2 := by
  have h1 : ((x / 64 ^ k) % 64 / 2 ^ j) % 2 = ((x / 64 ^ k) / 2 ^ j) % 2 := by
    interval_cases j <;> omega
  rw [h1, Nat.div_div_eq_div_mul, show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_mul,
    ← Nat.pow_add]

private lemma pop6_eq_sum (x k : ℕ) :
    pop6 ((x / 64 ^ k) % 64) =
      ∑ j ∈ Finset.range 6, if bitAt x (6 * k + j) then 1 else 0 := by
  have hstep : ∀ j < 6, ((x / 64 ^ k) % 64 / 2 ^ j) % 2 =
      if bitAt x (6 * k + j) then 1 else 0 := fun j hj ↦ by
    rw [div_mod64_div x k j hj, bitAt]
    exact mod_two_eq_ite (x / 2 ^ (6 * k + j))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [← hstep 0 (by omega), ← hstep 1 (by omega), ← hstep 2 (by omega),
    ← hstep 3 (by omega), ← hstep 4 (by omega), ← hstep 5 (by omega)]
  simp only [pop6, Nat.pow_zero, Nat.div_one, Nat.pow_one]
  norm_num

private lemma pop60_eq_sum (x : ℕ) :
    pop60 x = ∑ i ∈ Finset.range 60, if bitAt x i then 1 else 0 := by
  let f : ℕ → ℕ := fun i ↦ if bitAt x i then 1 else 0
  have hb : ∀ k : ℕ, pop6 ((x / 64 ^ k) % 64) =
      ∑ j ∈ Finset.range 6, f (6 * k + j) := pop6_eq_sum x
  have h0 : pop6 (x % 64) = ∑ j ∈ Finset.range 6, f j := by simpa using hb 0
  have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  have h5 := hb 5; have h6 := hb 6; have h7 := hb 7; have h8 := hb 8; have h9 := hb 9
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [pop60, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hsum : ∀ n : ℕ, (∑ i ∈ Finset.range n, f i) + ∑ j ∈ Finset.range 6, f (n + j) =
      ∑ i ∈ Finset.range (n + 6), f i :=
    fun n ↦ (Finset.sum_range_add f n 6).symm
  change (∑ j ∈ Finset.range 6, f j) + (∑ j ∈ Finset.range 6, f (6 + j)) +
      (∑ j ∈ Finset.range 6, f (12 + j)) + (∑ j ∈ Finset.range 6, f (18 + j)) +
      (∑ j ∈ Finset.range 6, f (24 + j)) + (∑ j ∈ Finset.range 6, f (30 + j)) +
      (∑ j ∈ Finset.range 6, f (36 + j)) + (∑ j ∈ Finset.range 6, f (42 + j)) +
      (∑ j ∈ Finset.range 6, f (48 + j)) + (∑ j ∈ Finset.range 6, f (54 + j)) =
    ∑ i ∈ Finset.range 60, f i
  rw [hsum 6, hsum 12, hsum 18, hsum 24, hsum 30, hsum 36, hsum 42, hsum 48, hsum 54]

/-- Exact equivalence between `pop60` and the set cardinality of `maskToSet`. -/
theorem ncard_maskToSet_eq_pop60 (m : ℕ) : (maskToSet m).ncard = pop60 m := by
  rw [← coe_maskToFinset m, Set.ncard_coe_finset, maskToFinset, Finset.card_filter,
    pop60_eq_sum, ← Fin.sum_univ_eq_sum_range]

end BitMasks

/-! ### 2. Fort Closure Unobserved Lemma and Core Dominance Reduction -/

section CoreReduction

/-- If a sensor set `S` is disjoint from the fort closure `G.fortClosure F` of a fort `F`, then
every vertex of `F` lies outside `G.powerDomClosure S`. -/
theorem powerDomClosure_subset_compl_of_disjoint_fortClosure {V : Type*}
    {G : SimpleGraph V} {F S : Set V} (hF : G.IsFort F)
    (hdisj : Disjoint S (G.fortClosure F)) :
    G.powerDomClosure S ⊆ Fᶜ := by
  have hsub : G.setClosedNeighborSet S ⊆ Fᶜ := by
    intro u hu huF
    rcases (G.mem_setClosedNeighborSet S u).mp hu with huS | ⟨v, hvS, hvu⟩
    · exact Set.disjoint_left.mp hdisj huS (G.subset_fortClosure F huF)
    · exact Set.disjoint_left.mp hdisj hvS ((G.mem_fortClosure F v).mpr (Or.inr ⟨u, huF, hvu⟩))
  have hstep : G.zeroForcingStep Fᶜ = Fᶜ := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_zeroForcingStep Fᶜ)
    rcases (G.mem_zeroForcingStep Fᶜ v).mp hv with hvF | ⟨u, hu⟩
    · exact hvF
    · by_contra hvmem
      obtain ⟨z, hzF, hzv, huz⟩ :=
        hF.exists_ne_adj hu.1 (Set.notMem_compl_iff.mp hvmem) hu.2.2.1
      exact hzv (hu.2.2.2 z huz (fun hz ↦ hz hzF))
  exact G.powerDomClosure_subset_of_zeroForcingStep_eq hsub hstep

/-- Adjacency bitmask of vertex `x` in `nordic32Graph`. -/
@[expose] def adjMask : ℕ → ℕ
  | 0 => 8388608 | 1 => 16777216
  | 2 => 17179869184 | 3 => 34359738368
  | 4 => 562949953421312 | 5 => 33554432
  | 6 => 2251799813685248 | 7 => 134217728
  | 8 => 68719476736 | 9 => 576460752303423488
  | 10 => 137438953472 | 11 => 2199023255552
  | 12 => 36028797018963968 | 13 => 536870912
  | 14 => 1073741824 | 15 => 1073741824
  | 16 => 288230376151711744 | 17 => 288230376151711744
  | 18 => 4294967296 | 19 => 8589934592
  | 20 => 8589934592 | 21 => 18014398509481984
  | 22 => 268435456 | 23 => 576460769483292673
  | 24 => 281492156579842 | 25 => 13510798882111520
  | 26 => 2199157473280 | 27 => 67108992
  | 28 => 18014398513676288 | 29 => 72146654479785984
  | 30 => 216172782113832960 | 31 => 36028801313931264
  | 32 => 140748226035712 | 33 => 4296540160
  | 34 => 25165828 | 35 => 562949953421320
  | 36 => 594757038106476800 | 37 => 1717986919424
  | 38 => 577025969999577088 | 39 => 55113020342272
  | 40 => 137975824384 | 41 => 14018840365056
  | 42 => 36030996042219520 | 43 => 36030996042219520
  | 44 => 550292684800 | 45 => 70918499991552
  | 46 => 112765913081577472 | 47 => 297307948445597696
  | 48 => 68736253952 | 49 => 309237645328
  | 50 => 11258999068426240 | 51 => 5629499534213184
  | 52 => 2322168591417344 | 53 => 1266637428752384
  | 54 => 576460821293432832 | 55 => 83565031198720
  | 56 => 144185558430646272 | 57 => 72057595111669760
  | 58 => 140737488551936 | 59 => 18014742115254784
  | _ => 0

private def adjOfEdges : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (a, b) :: es, u =>
    let rest := adjOfEdges es u
    if u == a then Nat.lor rest (2 ^ b)
    else if u == b then Nat.lor rest (2 ^ a)
    else rest

private lemma bitAt_adjOfEdges (es : List (ℕ × ℕ)) (u v : ℕ) :
    bitAt (adjOfEdges es u) v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  induction es with
  | nil => simp [adjOfEdges, bitAt]
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    simp only [adjOfEdges, List.mem_cons]
    by_cases hua : u = a
    · subst hua
      simp only [beq_self_eq_true, ↓reduceIte, bitAt_lor, Bool.or_eq_true, bitAt_two_pow,
        decide_eq_true_eq, ih]
      constructor
      · rintro (h | rfl)
        · exact h.elim (fun h1 ↦ Or.inl (Or.inr h1)) (fun h2 ↦ Or.inr (Or.inr h2))
        · exact Or.inl (Or.inl rfl)
      · rintro ((h | h) | (h | h))
        · rcases Prod.mk.inj h with ⟨_, rfl⟩; exact Or.inr rfl
        · exact Or.inl (Or.inl h)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact Or.inr rfl
        · exact Or.inl (Or.inr h)
    · have hbu : (u == a) = false := beq_false_of_ne hua
      by_cases hub : u = b
      · subst hub
        simp only [hbu, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bitAt_lor,
          Bool.or_eq_true, bitAt_two_pow, decide_eq_true_eq, ih]
        constructor
        · rintro (h | rfl)
          · exact h.elim (fun h1 ↦ Or.inl (Or.inr h1)) (fun h2 ↦ Or.inr (Or.inr h2))
          · exact Or.inr (Or.inl rfl)
        · rintro ((h | h) | (h | h))
          · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact absurd rfl hua
          · exact Or.inl (Or.inl h)
          · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact Or.inr rfl
          · exact Or.inl (Or.inr h)
      · have hbu2 : (u == b) = false := beq_false_of_ne hub
        simp only [hbu, hbu2, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · exact fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inr h1)) (fun h2 ↦ Or.inr (Or.inr h2))
        · rintro ((h | h) | (h | h))
          · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact absurd rfl hua
          · exact Or.inl h
          · rcases Prod.mk.inj h with ⟨_, rfl⟩; exact absurd rfl hub
          · exact Or.inr h

private lemma adjMask_eq_adjOfEdges_bool :
    (List.range 60).all (fun u ↦ adjMask u == adjOfEdges nordic32Edges u) = true := by
  decide

private lemma adjMask_spec (u v : Fin 60) :
    bitAt (adjMask u.val) v.val = true ↔ nordic32Graph.Adj u v := by
  have hu : adjMask u.val = adjOfEdges nordic32Edges u.val :=
    beq_iff_eq.mp (List.all_eq_true.mp adjMask_eq_adjOfEdges_bool u.val (List.mem_range.mpr u.isLt))
  rw [hu, bitAt_adjOfEdges, nordic32Graph_adj_iff]

private lemma bitAt_of_land_eq {a b v : ℕ} (h : Nat.land a b = a) (hv : bitAt a v = true) :
    bitAt b v = true := by
  have h1 : bitAt (Nat.land a b) v = true := by rwa [h]
  rw [bitAt_land, Bool.and_eq_true] at h1
  exact h1.2

/-- Bitmask of the 36 core vertices of `nordic32Graph` (`23..56, 58, 59`). -/
@[expose] def nordic32CoreMask : ℕ :=
  1008806316522602496

private def nordic32RepTable : List (Fin 60) :=
  [23, 24, 34, 35, 49, 25, 51, 27, 36, 59, 37, 41, 55, 29, 30, 30, 58, 58, 32, 33,
   33, 54, 28, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
   40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 30, 58, 59]

/-- Closed-neighborhood dominance map sending all 60 vertices into the 36-vertex core. -/
def nordic32Rep (u : Fin 60) : Fin 60 :=
  nordic32RepTable.getD u.val u

private lemma nordic32Rep_spec_bool :
    (List.finRange 60).all (fun u ↦
      let r := (nordic32Rep u).val
      let mu := Nat.lor (adjMask u.val) (2 ^ u.val)
      let mr := Nat.lor (adjMask r) (2 ^ r)
      bitAt nordic32CoreMask r && (Nat.land mu mr == mu)) = true := by
  decide

private lemma nordic32Rep_mem_core (u : Fin 60) :
    nordic32Rep u ∈ maskToSet nordic32CoreMask := by
  have h := List.all_eq_true.mp nordic32Rep_spec_bool u (List.mem_finRange u)
  rw [Bool.and_eq_true] at h
  exact h.1

private lemma nordic32Rep_closedNbr (u w : Fin 60)
    (h : w = u ∨ nordic32Graph.Adj u w) :
    w = nordic32Rep u ∨ nordic32Graph.Adj (nordic32Rep u) w := by
  have hu := List.all_eq_true.mp nordic32Rep_spec_bool u (List.mem_finRange u)
  rw [Bool.and_eq_true, beq_iff_eq] at hu
  have hw_u : bitAt (Nat.lor (adjMask u.val) (2 ^ u.val)) w.val = true := by
    rw [bitAt_lor, Bool.or_eq_true, bitAt_two_pow, decide_eq_true_eq, adjMask_spec]
    rcases h with rfl | hadj
    · exact Or.inr rfl
    · exact Or.inl hadj
  have hw_r := bitAt_of_land_eq hu.2 hw_u
  rw [bitAt_lor, Bool.or_eq_true, bitAt_two_pow, decide_eq_true_eq, adjMask_spec] at hw_r
  rcases hw_r with hadj | heq
  · exact Or.inr hadj
  · exact Or.inl (Fin.ext heq.symm)

/-- To upper-bound `nordic32Graph.powerDomMaxObs k ≤ 60 - need`, it suffices to show every
core subset `S` of size at most `k` leaves at least `need` vertices unobserved. -/
theorem nordic32_maxObs_le_of_core {k need : ℕ} (hneed : need ≤ 60)
    (hcore : ∀ S : Finset (Fin 60),
      (S : Set (Fin 60)) ⊆ maskToSet nordic32CoreMask → S.card ≤ k →
      need ≤ (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard) :
    nordic32Graph.powerDomMaxObs k ≤ 60 - need := by
  rw [SimpleGraph.powerDomMaxObs_def]
  by_cases hk : k ≤ 60
  · refine csSup_le ?_ ?_
    · obtain ⟨S, _, hSk⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 60)))
          (by simpa using hk)
      exact ⟨_, S, hSk, rfl⟩
    · rintro m ⟨S, hSk, rfl⟩
      let S' : Finset (Fin 60) := S.image nordic32Rep
      have hS'sub : (S' : Set (Fin 60)) ⊆ maskToSet nordic32CoreMask := by
        intro y hy
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S'] at hy
        rcases hy with ⟨u, _, rfl⟩
        exact nordic32Rep_mem_core u
      have hS'card : S'.card ≤ k := (Finset.card_image_le).trans hSk.le
      have hobs_sub : nordic32Graph.powerDomClosure (S : Set (Fin 60)) ⊆
          nordic32Graph.powerDomClosure (S' : Set (Fin 60)) := by
        rw [powerDomClosure_def, powerDomClosure_def]
        refine nordic32Graph.zeroForcingClosure_mono fun w hw ↦ ?_
        rcases (nordic32Graph.mem_setClosedNeighborSet _ _).mp hw with hwS | ⟨u, huS, huw⟩
        · rcases nordic32Rep_closedNbr w w (Or.inl rfl) with h1 | h2
          · exact (nordic32Graph.mem_setClosedNeighborSet _ _).mpr
              (Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hwS, h1.symm⟩)))
          · exact (nordic32Graph.mem_setClosedNeighborSet _ _).mpr
              (Or.inr ⟨nordic32Rep w, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwS), h2⟩)
        · rcases nordic32Rep_closedNbr u w (Or.inr huw) with h1 | h2
          · exact (nordic32Graph.mem_setClosedNeighborSet _ _).mpr
              (Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, huS, h1.symm⟩)))
          · exact (nordic32Graph.mem_setClosedNeighborSet _ _).mpr
              (Or.inr ⟨nordic32Rep u, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huS), h2⟩)
      have hcompl_le : (nordic32Graph.powerDomClosure (S' : Set (Fin 60)))ᶜ.ncard ≤
          (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard :=
        Set.ncard_le_ncard (Set.compl_subset_compl.mpr hobs_sub) (Set.toFinite _)
      have hsum : (nordic32Graph.powerDomClosure (S : Set (Fin 60))).ncard +
          (nordic32Graph.powerDomClosure (S : Set (Fin 60)))ᶜ.ncard = 60 := by
        rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
          Set.union_compl_self, Set.ncard_univ, Nat.card_fin]
      have hcompl := hcore S' hS'sub hS'card
      omega
  · have hemp : {m : ℕ | ∃ S : Finset (Fin 60), S.card = k ∧
        (nordic32Graph.powerDomClosure (S : Set (Fin 60))).ncard = m} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hSk _
      have hle : S.card ≤ 60 := by simpa using S.card_le_univ
      omega
    rw [hemp, csSup_empty]
    exact Nat.zero_le _

end CoreReduction

/-! ### 3. Base-4096 Packed Vectors and Fort Table Validation -/

section FortTable

/-- Powers of `4096` for `0 ≤ i < 10`. -/
@[expose] def pow4096 : ℕ → ℕ
  | 0 => 1 | 1 => 4096 | 2 => 16777216 | 3 => 68719476736
  | 4 => 281474976710656 | 5 => 1152921504606846976
  | 6 => 4722366482869645213696
  | 7 => 19342813113834066795298816
  | 8 => 79228162514264337593543950336
  | 9 => 324518553658426726783156020576256
  | _ => 0

/-- Equivalence between `pow4096` and `4096 ^ i` for `i < 10`. -/
theorem pow4096_eq {i : ℕ} (hi : i < 10) : pow4096 i = 4096 ^ i := by
  have h : (List.finRange 10).all (fun j ↦ decide (pow4096 j.val = 4096 ^ j.val)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h ⟨i, hi⟩ (List.mem_finRange _))

/-- Checks whether `p < 4096^10` is the base-`4096` packing of the lowest 10 bits of
`fcShift`. -/
@[expose] def pack10Ok (fcShift p : ℕ) : Bool :=
  p < 1329227995784915872903807060280344576 &&
  ((p % 4096) == (if fcShift % 2 == 1 then 1 else 0)) &&
  (((p / 4096) % 4096) == (if (fcShift / 2) % 2 == 1 then 1 else 0)) &&
  (((p / 16777216) % 4096) == (if (fcShift / 4) % 2 == 1 then 1 else 0)) &&
  (((p / 68719476736) % 4096) == (if (fcShift / 8) % 2 == 1 then 1 else 0)) &&
  (((p / 281474976710656) % 4096) == (if (fcShift / 16) % 2 == 1 then 1 else 0)) &&
  (((p / 1152921504606846976) % 4096) == (if (fcShift / 32) % 2 == 1 then 1 else 0)) &&
  (((p / 4722366482869645213696) % 4096) == (if (fcShift / 64) % 2 == 1 then 1 else 0)) &&
  (((p / 19342813113834066795298816) % 4096) == (if (fcShift / 128) % 2 == 1 then 1 else 0)) &&
  (((p / 79228162514264337593543950336) % 4096) ==
    (if (fcShift / 256) % 2 == 1 then 1 else 0)) &&
  (((p / 324518553658426726783156020576256) % 4096) ==
    (if (fcShift / 512) % 2 == 1 then 1 else 0))

/-- Local fort and fort-closure verification check at vertex `x`. -/
@[expose] def isFortAt (f fc x : ℕ) : Bool :=
  let am := adjMask x
  let inter := Nat.land f am
  if bitAt f x then bitAt fc x
  else (bitAt fc x == (inter != 0)) && (inter == 0 || pop60 inter != 1)

/-- Conjunction of `p` over `i, i+1`. -/
@[expose] def all2 (p : ℕ → Bool) (i : ℕ) : Bool :=
  p i && p (i + 1)

/-- Conjunction of `p` over `i..i+3`. -/
@[expose] def all4 (p : ℕ → Bool) (i : ℕ) : Bool :=
  all2 p i && all2 p (i + 2)

/-- Conjunction of `p` over `i..i+15`. -/
@[expose] def all16 (p : ℕ → Bool) (i : ℕ) : Bool :=
  all4 p i && all4 p (i + 4) && all4 p (i + 8) && all4 p (i + 12)

/-- Unrolled conjunction of `p` over `0..59`. -/
@[expose] def all60Fast (p : ℕ → Bool) : Bool :=
  all16 p 0 && all16 p 16 && all16 p 32 && all4 p 48 && all4 p 52 && all4 p 56

private lemma all60Fast_spec {p : ℕ → Bool} (h : all60Fast p = true) :
    ∀ x : ℕ, x < 60 → p x = true := by
  have ha2 : ∀ i, all2 p i = true → p i = true ∧ p (i + 1) = true := fun i h2 ↦ by
    simpa [all2, Bool.and_eq_true] using h2
  have ha4 : ∀ i, all4 p i = true → ∀ j < 4, p (i + j) = true := fun i h4 j hj ↦ by
    rw [all4, Bool.and_eq_true] at h4
    rcases (ha2 i h4.1) with ⟨h0, h1⟩
    rcases (ha2 (i + 2) h4.2) with ⟨h2, h3⟩
    interval_cases j <;> simpa [Nat.add_assoc]
  have ha16 : ∀ i, all16 p i = true → ∀ j < 16, p (i + j) = true := fun i h16 j hj ↦ by
    simp only [all16, Bool.and_eq_true] at h16
    rcases h16 with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have := ha4 i h0; have := ha4 (i + 4) h1
    have := ha4 (i + 8) h2; have := ha4 (i + 12) h3
    by_cases hj4 : j < 4
    · exact ha4 i h0 j hj4
    · by_cases hj8 : j < 8
      · rw [show i + j = i + 4 + (j - 4) by omega]
        exact ha4 (i + 4) h1 (j - 4) (by omega)
      · by_cases hj12 : j < 12
        · rw [show i + j = i + 8 + (j - 8) by omega]
          exact ha4 (i + 8) h2 (j - 8) (by omega)
        · rw [show i + j = i + 12 + (j - 12) by omega]
          exact ha4 (i + 12) h3 (j - 12) (by omega)
  simp only [all60Fast, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩
  intro x hx
  by_cases h16 : x < 16
  · simpa using ha16 0 b0 x h16
  · by_cases h32 : x < 32
    · simpa [show 16 + (x - 16) = x by omega] using ha16 16 b1 (x - 16) (by omega)
    · by_cases h48 : x < 48
      · simpa [show 32 + (x - 32) = x by omega] using ha16 32 b2 (x - 32) (by omega)
      · by_cases h52 : x < 52
        · simpa [show 48 + (x - 48) = x by omega] using ha4 48 b3 (x - 48) (by omega)
        · by_cases h56 : x < 56
          · simpa [show 52 + (x - 52) = x by omega] using ha4 52 b4 (x - 52) (by omega)
          · simpa [show 56 + (x - 56) = x by omega] using ha4 56 b5 (x - 56) (by omega)

/-- Binary tree lookup table mapping fort indices to `(fMask, fcMask, p2, p3, p4, p5)`. -/
inductive FortMap where
  | leaf (f fc p2 p3 p4 p5 : ℕ)
  | node (ls : ℕ) (l r : FortMap)

/-- Look up the entry for fort index `i` in `FortMap`. -/
@[expose] def FortMap.get : FortMap → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | .leaf f fc p2 p3 p4 p5, _ => (f, fc, p2, p3, p4, p5)
  | .node ls l r, i => if i < ls then l.get i else r.get (i - ls)

/-- Validates a single fort table entry `(f, fc, p2, p3, p4, p5)`. -/
@[expose] def isFortEntry (f fc p2 p3 p4 p5 : ℕ) : Bool :=
  f != 0 && f < 1152921504606846976 && fc < 1152921504606846976 &&
  all60Fast (isFortAt f fc) &&
  pack10Ok (fc / 1048576) p2 &&
  pack10Ok (fc / 1073741824) p3 &&
  pack10Ok (fc / 1099511627776) p4 &&
  pack10Ok (fc / 1125899906842624) p5

/-- Recursive validation predicate on `FortMap`. -/
@[expose] def fmValid : FortMap → Bool
  | .leaf f fc p2 p3 p4 p5 => isFortEntry f fc p2 p3 p4 p5
  | .node _ l r => fmValid l && fmValid r

/-- Combining two valid `FortMap` subtrees produces a valid `FortMap`. -/
theorem fmValid_node {ls : ℕ} {l r : FortMap} (hl : fmValid l = true) (hr : fmValid r = true) :
    fmValid (.node ls l r) = true := by
  simp [fmValid, hl, hr]

/-- Every lookup in a valid `FortMap` satisfies `isFortEntry`. -/
theorem fmValid_get {fm : FortMap} (hfm : fmValid fm = true) (i : ℕ) :
    let (f, fc, p2, p3, p4, p5) := fm.get i
    isFortEntry f fc p2 p3 p4 p5 = true := by
  induction fm generalizing i with
  | leaf f fc p2 p3 p4 p5 => exact hfm
  | node ls l r ihl ihr =>
    rw [fmValid, Bool.and_eq_true] at hfm
    rw [FortMap.get]
    split_ifs
    · exact ihl hfm.1 i
    · exact ihr hfm.2 (i - ls)

private lemma eq_sum_digits_base4096_aux :
    ∀ k n : ℕ, n < 4096 ^ k →
      n = ∑ j ∈ Finset.range k, ((n / 4096 ^ j) % 4096) * 4096 ^ j
  | 0, n, hn => by simp [Nat.lt_one_iff.mp hn]
  | k + 1, n, hn => by
    have hq : n / 4096 < 4096 ^ k :=
      Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ'])
    have ih := eq_sum_digits_base4096_aux k (n / 4096) hq
    rw [Finset.sum_range_succ']
    have hmul : (∑ x ∈ Finset.range k, (((n / 4096) / 4096 ^ x) % 4096) * 4096 ^ x) * 4096 =
        ∑ x ∈ Finset.range k, ((n / 4096 ^ (x + 1)) % 4096) * 4096 ^ (x + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, mul_assoc,
        show 4096 * 4096 ^ x = 4096 ^ (x + 1) by ring,
        show 4096 ^ x * 4096 = 4096 ^ (x + 1) by ring]
    have h0 := Nat.div_add_mod n 4096
    calc n = (n / 4096) * 4096 + n % 4096 := by linarith
      _ = (∑ x ∈ Finset.range k, ((n / 4096 ^ (x + 1)) % 4096) * 4096 ^ (x + 1)) +
          ((n / 4096 ^ 0) % 4096) * 4096 ^ 0 := by rw [ih, hmul]; simp

private lemma sum_base4096_prefix (c : ℕ → ℕ) (hc : ∀ i, c i < 4096) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, c i * 4096 ^ i < 4096 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, Nat.pow_succ']
    have ih := sum_base4096_prefix c hc k
    have hck : c k ≤ 4095 := Nat.lt_succ_iff.mp (hc k)
    nlinarith [Nat.one_le_pow k 4096 (by decide)]

/-- Extracts the `j`-th base-`4096` digit from a 10-digit base-`4096` sum. -/
theorem sum_base4096_digit (c : ℕ → ℕ) (hc : ∀ i < 10, c i < 4096) (j : ℕ) (hj : j < 10) :
    ((∑ i ∈ Finset.range 10, c i * 4096 ^ i) / 4096 ^ j) % 4096 = c j := by
  let c' : ℕ → ℕ := fun i ↦ if i < 10 then c i else 0
  have hc' : ∀ i, c' i < 4096 := fun i ↦ by by_cases hi : i < 10 <;> simp [c', hi, hc]
  have heq : ∑ i ∈ Finset.range 10, c i * 4096 ^ i =
      ∑ i ∈ Finset.range 10, c' i * 4096 ^ i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [c', Finset.mem_range.mp hi]
  rw [heq]
  have hsplit : ∑ i ∈ Finset.range 10, c' i * 4096 ^ i =
      (∑ i ∈ Finset.range j, c' i * 4096 ^ i) +
      c' j * 4096 ^ j +
      ∑ i ∈ Finset.range (10 - (j + 1)), c' (j + 1 + i) * 4096 ^ (j + 1 + i) := by
    rw [show (10 : ℕ) = (j + 1) + (10 - (j + 1)) by omega, Finset.sum_range_add,
      Finset.sum_range_succ, Nat.add_sub_cancel_left]
  have hlow : ∑ i ∈ Finset.range j, c' i * 4096 ^ i < 4096 ^ j :=
    sum_base4096_prefix c' hc' j
  have htail : ∑ i ∈ Finset.range (10 - (j + 1)), c' (j + 1 + i) * 4096 ^ (j + 1 + i) =
      (∑ i ∈ Finset.range (10 - (j + 1)), c' (j + 1 + i) * 4096 ^ i) * (4096 * 4096 ^ j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show j + 1 + i = j + (1 + i) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    ring
  set L := ∑ i ∈ Finset.range j, c' i * 4096 ^ i
  set Q := ∑ i ∈ Finset.range (10 - (j + 1)), c' (j + 1 + i) * 4096 ^ i
  rw [hsplit, htail]
  have hdiv : (L + c' j * 4096 ^ j + Q * (4096 * 4096 ^ j)) / 4096 ^ j =
      c' j + Q * 4096 := by
    have heq2 : L + c' j * 4096 ^ j + Q * (4096 * 4096 ^ j) =
        L + 4096 ^ j * (c' j + Q * 4096) := by ring
    rw [heq2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc' j)]
  simp [c', hj]

private lemma pack10Ok_eq_sum {fc lo p : ℕ} (h : pack10Ok (fc / 2 ^ lo) p = true) :
    p = ∑ j ∈ Finset.range 10, (if bitAt fc (lo + j) then 1 else 0) * 4096 ^ j := by
  simp only [pack10Ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  have hp' : p < 4096 ^ 10 := by
    simpa [show (4096 ^ 10 : ℕ) = 1329227995784915872903807060280344576 by decide] using hp
  have hmain := eq_sum_digits_base4096_aux 10 p hp'
  rw [hmain]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj10 := Finset.mem_range.mp hj
  have hbit : (if (fc / 2 ^ lo / 2 ^ j) % 2 = 1 then 1 else 0) =
      if bitAt fc (lo + j) = true then 1 else 0 := by
    rw [bitAt, Nat.div_div_eq_div_mul, ← Nat.pow_add]; simp
  rw [← hbit]
  interval_cases j <;> norm_num <;>
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> split_ifs <;> simp

/-- Soundness of `isFortEntry`: validates fort property, fort closure, and packed bands. -/
theorem isFortEntry_sound {f fc p2 p3 p4 p5 : ℕ}
    (h : isFortEntry f fc p2 p3 p4 p5 = true) :
    f < 2 ^ 60 ∧ fc < 2 ^ 60 ∧
    nordic32Graph.IsFort (maskToSet f) ∧
    nordic32Graph.fortClosure (maskToSet f) = maskToSet fc ∧
    p2 = ∑ j ∈ Finset.range 10, (if bitAt fc (20 + j) then 1 else 0) * 4096 ^ j ∧
    p3 = ∑ j ∈ Finset.range 10, (if bitAt fc (30 + j) then 1 else 0) * 4096 ^ j ∧
    p4 = ∑ j ∈ Finset.range 10, (if bitAt fc (40 + j) then 1 else 0) * 4096 ^ j ∧
    p5 = ∑ j ∈ Finset.range 10, (if bitAt fc (50 + j) then 1 else 0) * 4096 ^ j := by
  simp only [isFortEntry, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hf0, hflt⟩, hfclt⟩, hall⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩
  have hflt' : f < 2 ^ 60 := by
    simpa [show (2 ^ 60 : ℕ) = 1152921504606846976 by decide] using hflt
  have hfclt' : fc < 2 ^ 60 := by
    simpa [show (2 ^ 60 : ℕ) = 1152921504606846976 by decide] using hfclt
  have hat : ∀ x < 60, isFortAt f fc x = true := all60Fast_spec hall
  have hne : (maskToSet f).Nonempty := maskToSet_nonempty_of_ne_zero hf0 hflt'
  have hfort : nordic32Graph.IsFort (maskToSet f) := by
    refine (nordic32Graph.isFort_iff _).mpr ⟨hne, fun x hx y hy hxy ↦ ?_⟩
    have hxat := hat x.val x.isLt
    have hxf : bitAt f x.val = false := Bool.eq_false_iff.mpr hx
    simp only [isFortAt, hxf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at hxat
    let inter := Nat.land f (adjMask x.val)
    have hy_in : y ∈ maskToSet inter := by
      rw [maskToSet_land, Set.mem_inter_iff]
      exact ⟨hy, (adjMask_spec x y).mpr hxy⟩
    have hne0 : inter ≠ 0 := by
      intro h0; rw [h0, maskToSet_zero] at hy_in; exact hy_in
    have hne1 : pop60 inter ≠ 1 := hxat.2.resolve_left hne0
    rw [← ncard_maskToSet_eq_pop60] at hne1
    have hcard_pos : 0 < (maskToSet inter).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hy_in⟩
    have h1lt : 1 < (maskToSet inter).ncard := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h1lt
    rw [maskToSet_land, Set.mem_inter_iff] at ha hb
    by_cases hay : a = y
    · exact ⟨b, hb.1, hay ▸ hab.symm, (adjMask_spec x b).mp hb.2⟩
    · exact ⟨a, ha.1, hay, (adjMask_spec x a).mp ha.2⟩
  have hfc : nordic32Graph.fortClosure (maskToSet f) = maskToSet fc := by
    ext x
    rw [nordic32Graph.mem_fortClosure, mem_maskToSet, mem_maskToSet]
    have hxat := hat x.val x.isLt
    by_cases hxf : bitAt f x.val = true
    · simp only [isFortAt, hxf, ↓reduceIte] at hxat
      simp [hxf, hxat]
    · have hxf0 : bitAt f x.val = false := Bool.eq_false_iff.mpr hxf
      simp only [isFortAt, hxf0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
        at hxat
      constructor
      · rintro (hx | ⟨y, hyf, hxy⟩)
        · exact absurd hx hxf
        · rw [hxat.1, bne_iff_ne, ne_eq]
          intro h0
          have hyin : y ∈ maskToSet (Nat.land f (adjMask x.val)) := by
            rw [maskToSet_land]; exact ⟨hyf, (adjMask_spec x y).mpr hxy⟩
          rw [h0, maskToSet_zero] at hyin; exact hyin
      · intro hfcx
        have htmp : (Nat.land f (adjMask x.val) != 0) = true := by
          rw [← hxat.1]
          exact hfcx
        have hne0 : Nat.land f (adjMask x.val) ≠ 0 := by
          simpa [bne_iff_ne, ne_eq] using htmp
        obtain ⟨y, hy⟩ := maskToSet_nonempty_of_ne_zero hne0
          (lt_of_le_of_lt Nat.and_le_left hflt')
        rw [maskToSet_land, Set.mem_inter_iff] at hy
        exact Or.inr ⟨y, hy.1, (adjMask_spec x y).mp hy.2⟩
  rw [show (1048576 : ℕ) = 2 ^ 20 by norm_num] at hp2
  rw [show (1073741824 : ℕ) = 2 ^ 30 by norm_num] at hp3
  rw [show (1099511627776 : ℕ) = 2 ^ 40 by norm_num] at hp4
  rw [show (1125899906842624 : ℕ) = 2 ^ 50 by norm_num] at hp5
  exact ⟨hflt', hfclt', hfort, hfc,
    pack10Ok_eq_sum hp2, pack10Ok_eq_sum hp3, pack10Ok_eq_sum hp4, pack10Ok_eq_sum hp5⟩

end FortTable

end Papers.arxiv_2601_19775
