module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, "Verification of Stochastic
   Dominance Envy-Freeness in Time Proportional to Input Size", arXiv:2606.16816,
   https://arxiv.org/abs/2606.16816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16816.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Structural Lemmas, Observation 1, and Worked Examples

This module formalizes Lemma 1 (`lem:1`, `main.tex:217-241`), Lemma 2 (`lem:2`, `main.tex:248-257`),
Observation 1 (`lem:3`, `main.tex:274-278`), and Examples 1–3 (`main.tex:196-210`,
`main.tex:416-454`, `main.tex:456-486`) of `arXiv:2606.16816`.

## Main results

* `lemma1_literal_counterexample`: counterexample to the literal arbitrary-`g` phrasing of Lemma 1
  (`main.tex:217-225`) under strict total orders and complete nonempty allocations.
* `lemma1_first_violation` and `lemma1_exists_mem_other`: sharp repair of Lemma 1 for the earliest
  violating good under strict total orders.
* `lemma2_literal_counterexample`: counterexample to the typographical double negation in Lemma 2
  (`main.tex:251`).
* `lemma2_most_preferred_removal` and `sdDominates_erase_most_preferred_iff`: sharp repair of
  Lemma 2, valid for general weak total-ordering preferences.
* `observation1_max_counter` and `observation1_prefix_violation_iff_max`: Observation 1 (`lem:3`).
* `example1_agent0_dominates`, `example1_not_sdef`, `example2_is_sdef1`, `example3_not_sdef1`:
  formal verification of Examples 1, 2, and 3 from `main.tex`.
-/

public section

namespace Papers.arxiv_2606_16816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma 1 (`lem:1`, `main.tex:217-241`) -/

/-- Counterexample to the literal arbitrary-`g` phrasing of Lemma 1 (`main.tex:217-225`): with
strict total-ordering preferences `0 ≻ 1 ≻ 2`, complete allocation `A_0 = {2}`, `A_1 = {0, 1}`
(both bundles nonempty), the prefix-dominance condition for agent `0` vs. agent `1` is violated at
`g = 2` (`1 < 2`), yet `2 ∈ A_0` and `2 ∉ A_1`. -/
theorem lemma1_literal_counterexample :
    ∃ (p : Fin 2 → WeakPreference 3) (A : BundleAllocation 2 3) (i j : Fin 2) (g : Fin 3),
      (∀ a, (p a).IsStrict) ∧ A.IsComplete ∧ (∀ a, (A.bundle a).Nonempty) ∧
      ((p i).upperContour g ∩ A.bundle i).card < ((p i).upperContour g ∩ A.bundle j).card ∧
      g ∈ A.bundle i ∧ g ∉ A.bundle j := by
  let p : Fin 2 → WeakPreference 3 := fun _ ↦ WeakPreference.ofPerm (Equiv.refl (Fin 3))
  let assign : Fin 3 → Fin 2 := fun g ↦ if g = 2 then 0 else 1
  let A : BundleAllocation 2 3 := BundleAllocation.ofAssignment assign
  refine ⟨p, A, 0, 1, 2, fun _ ↦ WeakPreference.isStrict_ofPerm _,
    BundleAllocation.isComplete_ofAssignment _, ?_, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · exact ⟨2, by simp [A, assign]⟩
    · exact ⟨0, by simp [A, assign]⟩
  · have hU : (p 0).upperContour 2 = Finset.univ := by
      ext x
      simp only [WeakPreference.mem_upperContour, p, WeakPreference.ofPerm_rel, Equiv.refl_symm,
        Equiv.refl_apply, Finset.mem_univ, iff_true]
      exact Fin.le_last x
    have h0 : A.bundle 0 = {2} := by
      ext x; fin_cases x <;> simp [A, assign]
    have h1 : A.bundle 1 = {0, 1} := by
      ext x; fin_cases x <;> simp [A, assign]
    rw [hU, Finset.univ_inter, Finset.univ_inter, h0, h1]
    decide
  · simp [A, assign]
  · simp [A, assign]

/-- Helper expressing the strict-order upper contour at `π (k + 1)` as inserting `π (k + 1)` into
the upper contour at `π k`. -/
private theorem upperContour_ofPerm_succ {m : ℕ} (π : Equiv.Perm (Fin m)) {k : ℕ}
    (hk : k + 1 < m) :
    (WeakPreference.ofPerm π).upperContour (π ⟨k + 1, hk⟩) =
      insert (π ⟨k + 1, hk⟩) ((WeakPreference.ofPerm π).upperContour (π ⟨k, by omega⟩)) := by
  ext g
  simp only [WeakPreference.mem_upperContour, WeakPreference.ofPerm_rel, Equiv.symm_apply_apply,
    Finset.mem_insert, Fin.le_iff_val_le_val]
  constructor
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with hEq | hlt
    · left
      exact π.symm.injective (Fin.ext (by simpa using hEq))
    · right
      omega
  · rintro (rfl | hle)
    · simp
    · omega

private theorem notMem_upperContour_ofPerm_prev {m : ℕ} (π : Equiv.Perm (Fin m)) {k : ℕ}
    (hk : k + 1 < m) :
    π ⟨k + 1, hk⟩ ∉ (WeakPreference.ofPerm π).upperContour (π ⟨k, by omega⟩) := by
  simp only [WeakPreference.mem_upperContour, WeakPreference.ofPerm_rel, Equiv.symm_apply_apply,
    Fin.le_iff_val_le_val]
  omega

/-- **Lemma 1 (sharp repair, earliest violation)** (`lem:1`, `main.tex:217-241`): under a strict
total-ordering preference `π`, if `k` is the first position where agent `i`'s prefix count is
strictly smaller than agent `j`'s prefix count, then the good `π k` must belong to `A.bundle j`
(and hence not to `A.bundle i`). -/
theorem lemma1_first_violation {n m : ℕ} (π : Equiv.Perm (Fin m)) (A : BundleAllocation n m)
    {i j : Fin n} {k : Fin m}
    (hviol : ((WeakPreference.ofPerm π).upperContour (π k) ∩ A.bundle i).card <
      ((WeakPreference.ofPerm π).upperContour (π k) ∩ A.bundle j).card)
    (hfirst : ∀ k' : Fin m, k' < k →
      ((WeakPreference.ofPerm π).upperContour (π k') ∩ A.bundle j).card ≤
        ((WeakPreference.ofPerm π).upperContour (π k') ∩ A.bundle i).card) :
    π k ∈ A.bundle j ∧ π k ∉ A.bundle i := by
  have hij : i ≠ j := by
    intro hEq
    subst hEq
    exact lt_irrefl _ hviol
  have hmem_j : π k ∈ A.bundle j := by
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      have hU0 : (WeakPreference.ofPerm π).upperContour (π ⟨0, hk⟩) = {π ⟨0, hk⟩} := by
        ext g
        simp only [WeakPreference.mem_upperContour, WeakPreference.ofPerm_rel,
          Equiv.symm_apply_apply, Finset.mem_singleton, Fin.le_iff_val_le_val]
        constructor
        · intro hle
          have hz : (π.symm g).val = 0 := Nat.eq_zero_of_le_zero hle
          have hfin : π.symm g = ⟨0, hk⟩ := Fin.ext hz
          simpa using congrArg π hfin
        · rintro rfl
          simp
      rw [hU0] at hviol
      by_contra hnot
      have hempty : ({π ⟨0, hk⟩} ∩ A.bundle j) = ∅ := by
        ext g
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact hnot
      rw [hempty, Finset.card_empty] at hviol
      omega
    | succ k =>
      have hprev := hfirst ⟨k, by omega⟩ (Fin.lt_def.2 (by dsimp only; omega))
      rw [upperContour_ofPerm_succ π hk] at hviol
      have hnotmem := notMem_upperContour_ofPerm_prev π hk
      have hcard_i :
          ((WeakPreference.ofPerm π).upperContour (π ⟨k, by omega⟩) ∩ A.bundle i).card ≤
            (insert (π ⟨k + 1, hk⟩)
              ((WeakPreference.ofPerm π).upperContour (π ⟨k, by omega⟩)) ∩ A.bundle i).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert _ _))
      by_contra hnot
      have hinter_j :
          insert (π ⟨k + 1, hk⟩)
              ((WeakPreference.ofPerm π).upperContour (π ⟨k, by omega⟩)) ∩ A.bundle j =
            (WeakPreference.ofPerm π).upperContour (π ⟨k, by omega⟩) ∩ A.bundle j := by
        ext g
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hgU, hgJ⟩
          · exact (hnot hgJ).elim
          · exact ⟨hgU, hgJ⟩
        · rintro ⟨hgU, hgJ⟩
          exact ⟨Or.inr hgU, hgJ⟩
      rw [hinter_j] at hviol
      omega
  exact ⟨hmem_j, Finset.disjoint_right.1 (A.pairwiseDisjoint hij) hmem_j⟩

/-- **Lemma 1 (existential form)** (`lem:1`, `main.tex:217-241`): under any strict total-ordering
preference `p`, if `A_i` does not stochastically dominate `A_j`, then there exists a good
`g ∈ A_j` (and `g ∉ A_i`) at which the prefix-dominance condition is violated. -/
theorem lemma1_exists_mem_other {n m : ℕ} {p : WeakPreference m} (hp : p.IsStrict)
    (A : BundleAllocation n m) {i j : Fin n}
    (hnot : ¬ SDDominates p (A.bundle i) (A.bundle j)) :
    ∃ g ∈ A.bundle j, g ∉ A.bundle i ∧
      (p.upperContour g ∩ A.bundle i).card < (p.upperContour g ∩ A.bundle j).card := by
  obtain ⟨o, rfl⟩ := p.exists_ordered
  have hbrk : ∀ k : Fin m, 0 < k.val → o.isStrictBreak k = true :=
    (o.isStrict_toWeakPreference_iff).1 hp
  have hEq : o.toWeakPreference = WeakPreference.ofPerm o.order := by
    have htier : ∀ k : Fin m, o.tier k = k.val := fun ⟨k, hk⟩ ↦ by
      induction k with
      | zero => exact o.tier_zero hk
      | succ k ih =>
        rw [o.tier_succ hk, ih (by omega), ite_eq_left (hbrk ⟨k + 1, hk⟩ (Nat.succ_pos k))]
    ext g₁ g₂
    simp only [OrderedWeakPreference.toWeakPreference_rel, htier, WeakPreference.ofPerm_rel,
      Fin.le_iff_val_le_val]
  rw [hEq] at hnot ⊢
  classical
  let S : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦
      ((WeakPreference.ofPerm o.order).upperContour (o.order k) ∩ A.bundle i).card <
        ((WeakPreference.ofPerm o.order).upperContour (o.order k) ∩ A.bundle j).card
  have hne : S.Nonempty := by
    simp only [sdDominates_iff, not_forall, not_le] at hnot
    obtain ⟨g, hg⟩ := hnot
    refine ⟨o.order.symm g, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hg
  let k := S.min' hne
  have hk_viol :
      ((WeakPreference.ofPerm o.order).upperContour (o.order k) ∩ A.bundle i).card <
        ((WeakPreference.ofPerm o.order).upperContour (o.order k) ∩ A.bundle j).card :=
    (Finset.mem_filter.1 (S.min'_mem hne)).2
  have hk_first : ∀ k' : Fin m, k' < k →
      ((WeakPreference.ofPerm o.order).upperContour (o.order k') ∩ A.bundle j).card ≤
        ((WeakPreference.ofPerm o.order).upperContour (o.order k') ∩ A.bundle i).card := by
    intro k' hk'
    by_contra hlt
    have hmem : k' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hlt⟩
    exact (Finset.min'_le S k' hmem).not_gt hk'
  obtain ⟨hmem_j, hnotmem_i⟩ := lemma1_first_violation o.order A hk_viol hk_first
  exact ⟨o.order k, hmem_j, hnotmem_i, hk_viol⟩

/-! ### Lemma 2 (`lem:2`, `main.tex:248-257`) -/

/-- Counterexample to the typographical double negation in Lemma 2 (`main.tex:251`), where the
source writes `∄ g' ∈ A_j, A_i ⋡^{SD} A_j \ {g'}` instead of `∄ g' ∈ A_j, A_i ≽^{SD} A_j \ {g'}`:
taking `g' = g` immediately witnesses the negated conclusion whenever the hypothesis holds. -/
theorem lemma2_literal_counterexample :
    ∃ (p : Fin 2 → WeakPreference 3) (A : BundleAllocation 2 3) (i j : Fin 2) (g : Fin 3),
      (∀ a, (p a).IsStrict) ∧ A.IsComplete ∧ (∀ a, (A.bundle a).Nonempty) ∧
      g ∈ A.bundle j ∧ (¬ ∃ g' ∈ A.bundle j, (p i).strict g' g) ∧
      ¬ SDDominates (p i) (A.bundle i) (A.bundle j \ {g}) ∧
      ∃ g' ∈ A.bundle j, ¬ SDDominates (p i) (A.bundle i) (A.bundle j \ {g'}) := by
  let p : Fin 2 → WeakPreference 3 := fun _ ↦ WeakPreference.ofPerm (Equiv.refl (Fin 3))
  let assign : Fin 3 → Fin 2 := fun g ↦ if g = 2 then 0 else 1
  let A : BundleAllocation 2 3 := BundleAllocation.ofAssignment assign
  have hg_mem : (0 : Fin 3) ∈ A.bundle 1 := by simp [A, assign]
  have hnotSD : ¬ SDDominates (p 0) (A.bundle 0) (A.bundle 1 \ {0}) := by
    intro hSD
    have h1 := hSD.card_le 1
    have hU : (p 0).upperContour 1 = {0, 1} := by
      ext x; fin_cases x <;>
        simp [WeakPreference.mem_upperContour, p, WeakPreference.ofPerm_rel]
    have hA0 : A.bundle 0 = {2} := by ext x; fin_cases x <;> simp [A, assign]
    have hA1 : A.bundle 1 \ {0} = {1} := by ext x; fin_cases x <;> simp [A, assign]
    rw [hU, hA0, hA1] at h1
    revert h1
    decide
  refine ⟨p, A, 0, 1, 0, fun _ ↦ WeakPreference.isStrict_ofPerm _,
    BundleAllocation.isComplete_ofAssignment _, ?_, hg_mem, ?_, hnotSD, ⟨0, hg_mem, hnotSD⟩⟩
  · intro a
    fin_cases a
    · exact ⟨2, by simp [A, assign]⟩
    · exact ⟨0, by simp [A, assign]⟩
  · rintro ⟨g', _, hstrict⟩
    simp only [p, WeakPreference.ofPerm_strict, Equiv.refl_symm, Equiv.refl_apply] at hstrict
    exact Fin.not_lt_zero g' hstrict

/-- Removing a most preferred good `g ∈ B` produces a bundle stochastically dominated by removing
any other good `g' ∈ B`, for any weak total-ordering preference `p`. -/
theorem sdDominates_sdiff_of_most_preferred {m : ℕ} (p : WeakPreference m) (B : Finset (Fin m))
    {g g' : Fin m} (hg : g ∈ B) (hg' : g' ∈ B)
    (hmost : ¬ ∃ x ∈ B, p.strict x g) :
    SDDominates p (B \ {g'}) (B \ {g}) := by
  classical
  have hge : p.rel g g' := (p.not_strict_iff_rel).1 fun h ↦ hmost ⟨g', hg', h⟩
  rw [sdDominates_iff]
  intro x
  have hcard_sub : ∀ {y : Fin m}, y ∈ B →
      (p.upperContour x ∩ (B \ {y})).card =
        if p.rel y x then (p.upperContour x ∩ B).card - 1 else (p.upperContour x ∩ B).card := by
    intro y hy
    have hsdiff : p.upperContour x ∩ (B \ {y}) = (p.upperContour x ∩ B).erase y := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [hsdiff]
    by_cases hyx : p.rel y x
    · rw [ite_eq_left hyx]
      exact Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨p.mem_upperContour.2 hyx, hy⟩)
    · rw [ite_eq_right hyx,
        Finset.erase_eq_of_notMem fun h ↦ hyx (p.mem_upperContour.1 (Finset.mem_inter.1 h).1)]
  rw [hcard_sub hg, hcard_sub hg']
  by_cases hgx : p.rel g x
  · rw [ite_eq_left hgx]
    split_ifs <;> omega
  · have hg'x : ¬ p.rel g' x := fun h ↦ hgx (p.trans hge h)
    rw [ite_eq_right hgx, ite_eq_right hg'x]

/-- **Lemma 2 (sharp repair)** (`lem:2`, `main.tex:248-257`): for any weak (in particular strict)
total-ordering preference `p`, if `g ∈ A_j` is most preferred by agent `i` in `A_j` and
`A_i ⋡_i^{SD} A_j \ {g}`, then there is no good `g' ∈ A_j` such that `A_i ≽_i^{SD} A_j \ {g'}`.
-/
theorem lemma2_most_preferred_removal {n m : ℕ} (p : WeakPreference m) (A : BundleAllocation n m)
    {i j : Fin n} {g : Fin m} (hg : g ∈ A.bundle j)
    (hmost : ¬ ∃ g' ∈ A.bundle j, p.strict g' g)
    (hnot : ¬ SDDominates p (A.bundle i) (A.bundle j \ {g})) :
    ¬ ∃ g' ∈ A.bundle j, SDDominates p (A.bundle i) (A.bundle j \ {g'}) := by
  rintro ⟨g', hg', hdom⟩
  exact hnot (hdom.trans (sdDominates_sdiff_of_most_preferred p (A.bundle j) hg hg' hmost))

/-- Equivalence form of Lemma 2: when `g ∈ B` is most preferred in `B` under `p`, eliminating envy
up to one good from `B` is equivalent to stochastically dominating `B \ {g}`. -/
theorem sdDominates_erase_most_preferred_iff {m : ℕ} (p : WeakPreference m) (X B : Finset (Fin m))
    {g : Fin m} (hg : g ∈ B) (hmost : ¬ ∃ g' ∈ B, p.strict g' g) :
    (∃ g' ∈ B, SDDominates p X (B \ {g'})) ↔ SDDominates p X (B \ {g}) :=
  ⟨fun ⟨_, hg', hdom⟩ ↦ hdom.trans (sdDominates_sdiff_of_most_preferred p B hg hg' hmost),
    fun h ↦ ⟨g, hg, h⟩⟩

/-! ### Observation 1 (`lem:3`, `main.tex:274-278`) -/

/-- **Observation 1** (`lem:3`, `main.tex:274-278`): if agent `j ≠ i` achieves the maximum counter
value among all agents other than `i`, then some agent `r ≠ i` exceeds `count i` iff `count j`
exceeds `count i`. -/
theorem observation1_max_counter {n : ℕ} (count : Fin n → ℕ) {i j : Fin n} (hji : j ≠ i)
    (hmax : ∀ r : Fin n, r ≠ i → count r ≤ count j) :
    (∃ r : Fin n, r ≠ i ∧ count i < count r) ↔ count i < count j :=
  ⟨fun ⟨r, hri, hlt⟩ ↦ lt_of_lt_of_le hlt (hmax r hri), fun hlt ↦ ⟨j, hji, hlt⟩⟩

/-- **Observation 1 (bundle-prefix form)** (`lem:3`, `main.tex:274-278`): for any prefix set `U` of
goods and any effective bundles `B : Fin n → Finset (Fin m)` (taking `B r = A_r` for SD-EF or
`B r = A_r \ {g*_r}` for SD-EF1), if agent `j ≠ i` maximizes `|U ∩ B r|` over `r ≠ i`, then the
prefix-dominance condition is violated at `U` iff `|U ∩ B i| < |U ∩ B j|`. -/
theorem observation1_prefix_violation_iff_max {n m : ℕ} (U : Finset (Fin m))
    (B : Fin n → Finset (Fin m)) {i j : Fin n}
    (hmax : ∀ r : Fin n, r ≠ i → (U ∩ B r).card ≤ (U ∩ B j).card) :
    (∃ r : Fin n, (U ∩ B i).card < (U ∩ B r).card) ↔ (U ∩ B i).card < (U ∩ B j).card := by
  constructor
  · rintro ⟨r, hlt⟩
    have hri : r ≠ i := fun hEq ↦ lt_irrefl _ (hEq ▸ hlt)
    exact lt_of_lt_of_le hlt (hmax r hri)
  · intro hlt
    exact ⟨j, hlt⟩

/-! ### Worked Examples 1, 2, and 3 (`main.tex:196-210`, `416-486`) -/

/-- Allocation from Example 1 (`main.tex:196-210`): 2 agents and `m` goods where agent `0`
receives 1-indexed odd goods (`0, 2, 4, ...`) and agent `1` receives 1-indexed even goods
(`1, 3, 5, ...`). -/
def example1Alloc (m : ℕ) : BundleAllocation 2 m :=
  BundleAllocation.ofAssignment fun g : Fin m ↦ if g.val % 2 = 0 then 0 else 1

/-- In Example 1 (`main.tex:196-210`), agent `0` (1-indexed agent 1) stochastically dominates
agent `1` (1-indexed agent 2) under the common strict preference `g_0 ≻ g_1 ≻ ... ≻ g_{m-1}`. -/
theorem example1_agent0_dominates (m : ℕ) :
    SDDominates (WeakPreference.ofPerm (Equiv.refl (Fin m)))
      ((example1Alloc m).bundle 0) ((example1Alloc m).bundle 1) := by
  rw [sdDominates_iff]
  intro g
  let S₀ := (WeakPreference.ofPerm (Equiv.refl (Fin m))).upperContour g ∩ (example1Alloc m).bundle 0
  let S₁ := (WeakPreference.ofPerm (Equiv.refl (Fin m))).upperContour g ∩ (example1Alloc m).bundle 1
  change S₁.card ≤ S₀.card
  refine Finset.card_le_card_of_injOn (fun x : Fin m ↦ ⟨x.val - 1, by omega⟩) ?_ ?_
  · intro x hx
    simp only [S₁, S₀, Finset.mem_inter, WeakPreference.mem_upperContour,
      WeakPreference.ofPerm_rel, Equiv.refl_symm, Equiv.refl_apply, example1Alloc,
      BundleAllocation.mem_ofAssignment, Finset.mem_coe, Fin.le_iff_val_le_val] at hx ⊢
    have hodd : x.val % 2 = 1 := by
      have hne : x.val % 2 ≠ 0 := by
        intro h0
        rw [ite_eq_left h0] at hx
        exact (by decide : (0 : Fin 2) ≠ 1) hx.2
      omega
    have hpos : 0 < x.val := by omega
    have heven : (x.val - 1) % 2 = 0 := by omega
    refine ⟨by omega, ?_⟩
    rw [ite_eq_left heven]
  · intro x hx y hy hEq
    simp only [S₁, Finset.mem_inter, example1Alloc, BundleAllocation.mem_ofAssignment,
      Finset.mem_coe] at hx hy
    have hx_odd : x.val % 2 = 1 := by
      have hne : x.val % 2 ≠ 0 := by
        intro h0; rw [ite_eq_left h0] at hx; exact (by decide : (0 : Fin 2) ≠ 1) hx.2
      omega
    have hy_odd : y.val % 2 = 1 := by
      have hne : y.val % 2 ≠ 0 := by
        intro h0; rw [ite_eq_left h0] at hy; exact (by decide : (0 : Fin 2) ≠ 1) hy.2
      omega
    have hval : x.val - 1 = y.val - 1 := congrArg Fin.val hEq
    exact Fin.ext (by omega)

/-- **Example 1** (`main.tex:196-210`): for any `m ≥ 1`, the odd/even allocation for 2 agents with
identical strict preferences is not SD-EF (agent `1` fails the prefix-dominance test at `g_0`). -/
theorem example1_not_sdef {m : ℕ} (hm : 0 < m) :
    ¬ IsSDEF (fun _ : Fin 2 ↦ WeakPreference.ofPerm (Equiv.refl (Fin m))) (example1Alloc m) := by
  intro hEF
  have h := ((isSDEF_iff _ _).1 hEF 1 0).card_le ⟨0, hm⟩
  have h0_mem : (⟨0, hm⟩ : Fin m) ∈
      (WeakPreference.ofPerm (Equiv.refl (Fin m))).upperContour ⟨0, hm⟩ ∩
        (example1Alloc m).bundle 0 := by
    simp [WeakPreference.mem_upperContour, example1Alloc]
  have h1_empty :
      (WeakPreference.ofPerm (Equiv.refl (Fin m))).upperContour ⟨0, hm⟩ ∩
        (example1Alloc m).bundle 1 = ∅ := by
    ext x
    simp only [Finset.mem_inter, WeakPreference.mem_upperContour, WeakPreference.ofPerm_rel,
      Equiv.refl_symm, Equiv.refl_apply, example1Alloc, BundleAllocation.mem_ofAssignment,
      Finset.notMem_empty, iff_false, not_and, Fin.le_iff_val_le_val]
    intro hle
    have hx0 : x.val = 0 := Nat.eq_zero_of_le_zero hle
    simp [hx0]
  rw [h1_empty, Finset.card_empty] at h
  have hpos : 0 < ((WeakPreference.ofPerm (Equiv.refl (Fin m))).upperContour ⟨0, hm⟩ ∩
      (example1Alloc m).bundle 0).card := Finset.card_pos.2 ⟨⟨0, hm⟩, h0_mem⟩
  omega

/-- Allocation from Example 2 (`main.tex:416-454`): 3 agents, 7 goods, `A_0 = {0, 3, 6}`,
`A_1 = {1, 4}`, `A_2 = {2, 5}` (corresponding to 1-indexed `{1,4,7}`, `{2,5}`, `{3,6}`). -/
def example2Alloc : BundleAllocation 3 7 :=
  BundleAllocation.ofAssignment fun g : Fin 7 ↦ ⟨g.val % 3, Nat.mod_lt _ (by decide)⟩

theorem example2Alloc_isComplete : example2Alloc.IsComplete :=
  BundleAllocation.isComplete_ofAssignment _

/-- Helper for SD comparisons where a bundle `{a}` dominates `{b}` whenever `a ≽ b`. -/
private theorem sdDominates_of_pair_rel {m : ℕ} (p : WeakPreference m) {X Y : Finset (Fin m)}
    (f : Fin m → Fin m) (hmem : ∀ y ∈ Y, f y ∈ X) (hinj : Set.InjOn f Y)
    (hrel : ∀ y ∈ Y, p.rel (f y) y) : SDDominates p X Y := by
  rw [sdDominates_iff]
  intro g
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_inter, WeakPreference.mem_upperContour] at hy ⊢
    exact ⟨p.trans (hrel y hy.2) hy.1, hmem y hy.2⟩
  · intro y₁ hy₁ y₂ hy₂ hEq
    exact hinj (Finset.mem_inter.1 hy₁).2 (Finset.mem_inter.1 hy₂).2 hEq

/-- **Example 2** (`main.tex:416-454`): for any common weak total-ordering preference with
`g_0 ≽ g_1 ≽ ... ≽ g_6`, the allocation `A_0 = {0,3,6}`, `A_1 = {1,4}`, `A_2 = {2,5}` is SD-EF1.
-/
theorem example2_is_sdef1 (p : WeakPreference 7) (hord : ∀ a b : Fin 7, a ≤ b → p.rel a b) :
    IsSDEF1 (fun _ : Fin 3 ↦ p) example2Alloc := by
  have hA0 : example2Alloc.bundle ⟨0, by decide⟩ = {0, 3, 6} := by
    ext g; fin_cases g <;> simp [example2Alloc]
  have hA1 : example2Alloc.bundle ⟨1, by decide⟩ = {1, 4} := by
    ext g; fin_cases g <;> simp [example2Alloc]
  have hA2 : example2Alloc.bundle ⟨2, by decide⟩ = {2, 5} := by
    ext g; fin_cases g <;> simp [example2Alloc]
  rw [isSDEF1_iff]
  intro i j
  right
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact ⟨0, by rw [hA0]; simp, (SDDominates.refl _).mono_right Finset.sdiff_subset⟩
  · refine ⟨1, by rw [hA1]; simp, ?_⟩
    rw [hA0, hA1]
    have hs : ({1, 4} : Finset (Fin 7)) \ {1} = {4} := by decide
    rw [hs]
    refine sdDominates_of_pair_rel p (fun _ ↦ 0) ?_ ?_ ?_
    · intro y hy; simp at hy ⊢
    · intro y₁ hy₁ y₂ hy₂ _; simp at hy₁ hy₂; exact hy₁.trans hy₂.symm
    · intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; exact hord 0 4 (by decide)
  · refine ⟨2, by rw [hA2]; simp, ?_⟩
    rw [hA0, hA2]
    have hs : ({2, 5} : Finset (Fin 7)) \ {2} = {5} := by decide
    rw [hs]
    refine sdDominates_of_pair_rel p (fun _ ↦ 0) ?_ ?_ ?_
    · intro y hy; simp at hy ⊢
    · intro y₁ hy₁ y₂ hy₂ _; simp at hy₁ hy₂; exact hy₁.trans hy₂.symm
    · intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; exact hord 0 5 (by decide)
  · refine ⟨0, by rw [hA0]; simp, ?_⟩
    rw [hA1, hA0]
    have hs : ({0, 3, 6} : Finset (Fin 7)) \ {0} = {3, 6} := by decide
    rw [hs]
    refine sdDominates_of_pair_rel p (fun y ↦ if y = 3 then 1 else 4) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl <;> simp
    · intro y₁ hy₁ y₂ hy₂ hEq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
      rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;> simp_all
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · simpa using hord 1 3 (by decide)
      · simpa using hord 4 6 (by decide)
  · exact ⟨1, by rw [hA1]; simp, (SDDominates.refl _).mono_right Finset.sdiff_subset⟩
  · refine ⟨2, by rw [hA2]; simp, ?_⟩
    rw [hA1, hA2]
    have hs : ({2, 5} : Finset (Fin 7)) \ {2} = {5} := by decide
    rw [hs]
    refine sdDominates_of_pair_rel p (fun _ ↦ 1) ?_ ?_ ?_
    · intro y hy; simp at hy ⊢
    · intro y₁ hy₁ y₂ hy₂ _; simp at hy₁ hy₂; exact hy₁.trans hy₂.symm
    · intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; exact hord 1 5 (by decide)
  · refine ⟨0, by rw [hA0]; simp, ?_⟩
    rw [hA2, hA0]
    have hs : ({0, 3, 6} : Finset (Fin 7)) \ {0} = {3, 6} := by decide
    rw [hs]
    refine sdDominates_of_pair_rel p (fun y ↦ if y = 3 then 2 else 5) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl <;> simp
    · intro y₁ hy₁ y₂ hy₂ hEq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
      rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;> simp_all
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · simpa using hord 2 3 (by decide)
      · simpa using hord 5 6 (by decide)
  · refine ⟨1, by rw [hA1]; simp, ?_⟩
    rw [hA2, hA1]
    have hs : ({1, 4} : Finset (Fin 7)) \ {1} = {4} := by decide
    rw [hs]
    refine sdDominates_of_pair_rel p (fun _ ↦ 2) ?_ ?_ ?_
    · intro y hy; simp at hy ⊢
    · intro y₁ hy₁ y₂ hy₂ _; simp at hy₁ hy₂; exact hy₁.trans hy₂.symm
    · intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; exact hord 2 4 (by decide)
  · exact ⟨2, by rw [hA2]; simp, (SDDominates.refl _).mono_right Finset.sdiff_subset⟩

/-- Allocation from Example 3 (`main.tex:456-486`): 3 agents, 7 goods, `A_0 = {0, 1, 6}`,
`A_1 = {2, 4}`, `A_2 = {3, 5}` (1-indexed `{1,2,7}`, `{3,5}`, `{4,6}`). -/
def example3Alloc : BundleAllocation 3 7 :=
  BundleAllocation.ofAssignment fun g : Fin 7 ↦
    match g.val with
    | 0 | 1 | 6 => 0
    | 2 | 4 => 1
    | _ => 2

theorem example3Alloc_isComplete : example3Alloc.IsComplete :=
  BundleAllocation.isComplete_ofAssignment _

/-- **Example 3** (`main.tex:456-486`): under strict preferences `g_0 ≻ g_1 ≻ ... ≻ g_6`,
`example3Alloc` is not SD-EF1 (agent `1` envies agent `0` at `g_1` even after removing `g_0`). -/
theorem example3_not_sdef1 :
    ¬ IsSDEF1 (fun _ : Fin 3 ↦ WeakPreference.ofPerm (Equiv.refl (Fin 7))) example3Alloc := by
  intro hEF1
  have hA0 : example3Alloc.bundle 0 = {0, 1, 6} := by
    ext g; fin_cases g <;> simp [example3Alloc]
  have hA1 : example3Alloc.bundle 1 = {2, 4} := by
    ext g; fin_cases g <;> simp [example3Alloc]
  rcases (isSDEF1_iff _ _).1 hEF1 1 0 with hemp | ⟨g, hg, hdom⟩
  · rw [hA0] at hemp
    exact Finset.insert_ne_empty _ _ hemp
  · have hmost : ¬ ∃ g' ∈ example3Alloc.bundle 0,
        (WeakPreference.ofPerm (Equiv.refl (Fin 7))).strict g' 0 := by
      rintro ⟨g', _, hstrict⟩
      simp only [WeakPreference.ofPerm_strict, Equiv.refl_symm, Equiv.refl_apply] at hstrict
      exact Fin.not_lt_zero g' hstrict
    have hdom0 : SDDominates (WeakPreference.ofPerm (Equiv.refl (Fin 7)))
        (example3Alloc.bundle 1) (example3Alloc.bundle 0 \ {0}) :=
      (sdDominates_erase_most_preferred_iff _ _ _ (by rw [hA0]; simp) hmost).1 ⟨g, hg, hdom⟩
    have h1 := hdom0.card_le 1
    have hU : (WeakPreference.ofPerm (Equiv.refl (Fin 7))).upperContour 1 = {0, 1} := by
      ext x; fin_cases x <;>
        simp [WeakPreference.mem_upperContour, WeakPreference.ofPerm_rel]
    have hdiff : ({0, 1, 6} : Finset (Fin 7)) \ {0} = {1, 6} := by decide
    rw [hU, hA1, hA0, hdiff] at h1
    revert h1
    decide

end Papers.arxiv_2606_16816

end
