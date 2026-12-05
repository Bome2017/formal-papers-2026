module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Lóránt Nagy, Balázs Patkós,
   "Chain Covers in the Boolean Lattice", arXiv:2606.29385, https://arxiv.org/abs/2606.29385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Data.Finset.Inversions
public import Papers.arxiv_2606_29385.Defs
public import Papers.arxiv_2606_29385.LayeredBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Linarith

/-!
# Section 3.1 and Proposition 1.6: Modular Inversion Construction and $N(n, n - 2) = n! / 2$

This module formalizes Section 3.1, the near-maximal layered bound (`chain_covers.tex:174-178`),
and Proposition 1.6 (`\label{cor:nminus2}`, `chain_covers.tex:223-229, 524-526`) of Nagy and
Patkós, *"Chain Covers in the Boolean Lattice"* (`arXiv:2606.29385`):

1. **Modular inversion classes (`chain_covers.tex:484-495`)**:
   - `inversionModClass n t s`: the family
     $\mathcal{F}_s = \{\pi \in S_n : \mathrm{inv}(\pi) \equiv s \pmod t\}$, using the canonical
     inversion count `#(Finset.univ.inversions π)` from `TauCeti.Data.Finset.Inversions`.
   - `exists_card_inversionModClass_le`: by averaging over $s \in \{0, \ldots, t - 1\}$, there
     exists $s < t$ with $t \cdot |\mathcal{F}_s| \le n!$ (and $|\mathcal{F}_s| \le n! / t$).
2. **Inversion range of maximal extensions of a chain (`chain_covers.tex:499-522`)**:
   - `card_inversions_mul_swap_adjacent_of_lt` / `card_inversions_mul_swap_adjacent_of_gt`:
     multiplying on the right by an adjacent transposition changes `#(univ.inversions π)` by
     $\pm 1$.
   - `exists_perm_covering_card_inversions_eq`: for any chain `D ∈ chainsOfGapVector n a`, the
     inversion counts of maximal extensions of `D` realize every integer in a consecutive interval
     of length $L = \sum_i \binom{a_i}{2}$.
   - `sum_choose_two_ge_sub` and `isPermChainCover_inversionModClass`: for $1 \le t \le n$,
     $L \ge t - 1$, so every residue class `inversionModClass n t s` covers
     `strictChains n (n - t)`.
3. **Theorem 3.1 (`\label{thm:mod-upper-proof}`, `chain_covers.tex:476-481`)**:
   - `mul_chainCoverNumber_sub_le_factorial`, `chainCoverNumber_sub_le_factorial_div`, and
     `chainCoverNumber_sub_le_factorial_div_real`: for every $t \ge 1$ and $n > t$,
     $N(n, n - t) \le n! / t$.
4. **Near-maximal layered bound and Proposition 1.6**:
   - `factorial_div_two_pow_le_layeredMax` and `layeredMax_sub_eq_factorial_div_two_pow`:
     for $t \ge 1$ and $n \ge 2t - 1$, $M(n, n - t) = n! / 2^{t - 1}$.
   - `chainCoverNumber_sub_two` and `chainCoverNumber_sub_two_real`: for every $n \ge 3$,
     $N(n, n - 2) = n! / 2$.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2606_29385

/-! ### 3.1.1 Modular inversion classes and averaging -/

/-- The modular inversion class
$\mathcal{F}_s = \{\pi \in S_n : \mathrm{inv}(\pi) \equiv s \pmod t\}$
(`chain_covers.tex:484-489`). -/
def inversionModClass (n t s : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π : Equiv.Perm (Fin n) ↦ #(univ.inversions π) % t = s % t

lemma inversionModClass_def (n t s : ℕ) :
    inversionModClass n t s =
      univ.filter fun π : Equiv.Perm (Fin n) ↦ #(univ.inversions π) % t = s % t := by
  rfl

@[simp]
theorem mem_inversionModClass_iff {n t s : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ inversionModClass n t s ↔ #(univ.inversions π) % t = s % t := by
  simp [inversionModClass]

/-- The modular inversion classes $\mathcal{F}_0, \ldots, \mathcal{F}_{t-1}$ partition $S_n$,
so their cardinalities sum to $n!$. -/
theorem sum_card_inversionModClass {n t : ℕ} (ht : 1 ≤ t) :
    (∑ s ∈ range t, #(inversionModClass n t s)) = n.factorial := by
  have hpart : (range t).biUnion (inversionModClass n t) =
      (univ : Finset (Equiv.Perm (Fin n))) := by
    ext π
    simp only [mem_biUnion, mem_range, mem_inversionModClass_iff, mem_univ, iff_true]
    refine ⟨#(univ.inversions π) % t, Nat.mod_lt _ (by omega), ?_⟩
    rw [Nat.mod_mod]
  have hdisj : Set.PairwiseDisjoint (range t : Set ℕ) (inversionModClass n t) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [mem_coe, mem_range] at hs₁ hs₂
    refine disjoint_left.mpr fun π hπ₁ hπ₂ ↦ ?_
    rw [mem_inversionModClass_iff, Nat.mod_eq_of_lt hs₁] at hπ₁
    rw [mem_inversionModClass_iff, Nat.mod_eq_of_lt hs₂] at hπ₂
    exact hne (hπ₁.symm.trans hπ₂)
  rw [← card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Averaging bound (`chain_covers.tex:490`): for every $t \ge 1$, there exists $s < t$ with
$t \cdot |\mathcal{F}_s| \le n!$ (and hence $|\mathcal{F}_s| \le n! / t$). -/
theorem exists_card_inversionModClass_le {n t : ℕ} (ht : 1 ≤ t) :
    ∃ s < t, t * #(inversionModClass n t s) ≤ n.factorial := by
  have hne : (range t).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  rcases exists_min_image (range t) (fun s ↦ #(inversionModClass n t s)) hne with
    ⟨s, hs, hmin⟩
  refine ⟨s, mem_range.mp hs, ?_⟩
  calc
    t * #(inversionModClass n t s)
        = ∑ _j ∈ range t, #(inversionModClass n t s) := by
          rw [sum_const, card_range, smul_eq_mul]
    _ ≤ ∑ j ∈ range t, #(inversionModClass n t j) := sum_le_sum hmin
    _ = n.factorial := sum_card_inversionModClass ht

theorem exists_card_inversionModClass_le_div {n t : ℕ} (ht : 1 ≤ t) :
    ∃ s < t, #(inversionModClass n t s) ≤ n.factorial / t := by
  rcases exists_card_inversionModClass_le (n := n) ht with ⟨s, hst, hmul⟩
  refine ⟨s, hst, ?_⟩
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  exact hmul

/-! ### 3.1.2 Adjacent transpositions and inversion range of chain extensions -/

private lemma swap_lt_swap_of_adjacent {n : ℕ} {k k' i j : Fin n} (hk : k.1 + 1 = k'.1)
    (hij : i < j) (hne : (i, j) ≠ (k, k')) :
    Equiv.swap k k' i < Equiv.swap k k' j := by
  have hij' : i.1 < j.1 := hij
  by_cases hi1 : i = k
  · subst hi1
    have hj1 : j ≠ i := ne_of_gt hij
    have hj2 : j ≠ k' := fun h ↦ hne (Prod.ext rfl h)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    change k'.1 < j.1
    have hjne : j.1 ≠ k'.1 := fun h ↦ hj2 (Fin.ext h)
    omega
  · by_cases hi2 : i = k'
    · subst hi2
      have hj1 : j ≠ k := fun h ↦ by subst h; omega
      have hj2 : j ≠ i := ne_of_gt hij
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      change k.1 < j.1
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      by_cases hj1 : j = k
      · subst hj1
        rw [Equiv.swap_apply_left]
        change i.1 < k'.1
        omega
      · by_cases hj2 : j = k'
        · subst hj2
          rw [Equiv.swap_apply_right]
          change i.1 < k.1
          have hine : i.1 ≠ k.1 := fun h ↦ hi1 (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          exact hij

/-- Right-multiplying a permutation by an adjacent transposition $(k, k + 1)$ increases its
inversion count by $1$ when $\pi(k) < \pi(k + 1)$. -/
theorem card_inversions_mul_swap_adjacent_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {k k' : Fin n}
    (hk : k.1 + 1 = k'.1) (hlt : π k < π k') :
    #(univ.inversions (π * Equiv.swap k k')) = #(univ.inversions π) + 1 := by
  let s : Equiv.Perm (Fin n) := Equiv.swap k k'
  let π' : Equiv.Perm (Fin n) := π * s
  rw [Finset.inversions_univ, Finset.inversions_univ]
  set I := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1
  set I' := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π' p.2 < π' p.1
  have hmem : (k, k') ∈ I' := by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · change k.1 < k'.1
      omega
    · simpa [π', s, Equiv.Perm.mul_apply] using hlt
  rw [← card_erase_add_one hmem]
  congr 1
  refine Eq.symm (card_bij (fun p _ ↦ (s p.1, s p.2)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_))
  · rw [mem_filter] at hp
    have hne : p ≠ (k, k') := by
      rintro rfl
      exact lt_asymm hlt hp.2.2
    have hne' : (s p.1, s p.2) ≠ (k, k') := by
      intro h
      have h1 : p.1 = k' := by
        have := congrArg (fun x ↦ s x) (Prod.ext_iff.mp h).1
        simpa [s] using this
      have h2 : p.2 = k := by
        have := congrArg (fun x ↦ s x) (Prod.ext_iff.mp h).2
        simpa [s] using this
      have hltp : p.1.1 < p.2.1 := hp.2.1
      rw [h1, h2] at hltp
      omega
    rw [mem_erase, mem_filter]
    refine ⟨hne', mem_univ _, swap_lt_swap_of_adjacent hk hp.2.1 hne, ?_⟩
    simpa [π', s, Equiv.Perm.mul_apply] using hp.2.2
  · exact Prod.ext (s.injective (Prod.ext_iff.mp heq).1) (s.injective (Prod.ext_iff.mp heq).2)
  · rw [mem_erase, mem_filter] at hq
    refine ⟨(s q.1, s q.2), mem_filter.mpr ⟨mem_univ _,
      swap_lt_swap_of_adjacent hk hq.2.2.1 hq.1, ?_⟩, ?_⟩
    · simpa [π', s, Equiv.Perm.mul_apply] using hq.2.2.2
    · exact Prod.ext (Equiv.swap_apply_self _ _ _) (Equiv.swap_apply_self _ _ _)

/-- Right-multiplying a permutation by an adjacent transposition $(k, k + 1)$ decreases its
inversion count by $1$ when $\pi(k + 1) < \pi(k)$. -/
theorem card_inversions_mul_swap_adjacent_of_gt {n : ℕ} (π : Equiv.Perm (Fin n)) {k k' : Fin n}
    (hk : k.1 + 1 = k'.1) (hgt : π k' < π k) :
    #(univ.inversions (π * Equiv.swap k k')) + 1 = #(univ.inversions π) := by
  have hlt : (π * Equiv.swap k k') k < (π * Equiv.swap k k') k' := by
    simpa [Equiv.Perm.mul_apply] using hgt
  have h := card_inversions_mul_swap_adjacent_of_lt (π * Equiv.swap k k') hk hlt
  have hcancel : π * Equiv.swap k k' * Equiv.swap k k' = π := by
    ext x
    simp
  rw [hcancel] at h
  exact h.symm

private lemma comp_mul_swap_eq_of_eq {n : ℕ} (g : Fin n → ℕ) (π : Equiv.Perm (Fin n))
    {k k' : Fin n} (heq : g (π k) = g (π k')) :
    g ∘ (π * Equiv.swap k k') = g ∘ π := by
  funext i
  simp only [Function.comp_apply, Equiv.Perm.mul_apply]
  by_cases hi1 : i = k
  · subst hi1
    simp [heq]
  · by_cases hi2 : i = k'
    · subst hi2
      simp [heq]
    · simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]

private lemma exists_adjacent_lt_of_exists_lt {n : ℕ} {f : Fin n → ℕ} (hf : Monotone f)
    {h : Fin n → Fin n} (hinj : Function.Injective h)
    (hex : ∃ i j : Fin n, i < j ∧ f i = f j ∧ h i < h j) :
    ∃ k k' : Fin n, k.1 + 1 = k'.1 ∧ f k = f k' ∧ h k < h k' := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ k k' : Fin n, k.1 + 1 = k'.1 → f k = f k' → h k' < h k := by
    intro k k' hk hfk
    have hle := hnone k k' hk hfk
    have hne : h k' ≠ h k := hinj.ne (fun heq ↦ by rw [heq] at hk; omega)
    exact lt_of_le_of_ne hle hne
  have hrev : ∀ d : ℕ, ∀ i j : Fin n, j.1 = i.1 + d → 0 < d → f i = f j → h j < h i := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ m ih =>
      intro i j hjd _ hfij
      by_cases hm : m = 0
      · subst hm
        exact hstep i j (by omega) hfij
      · let mid : Fin n := ⟨i.1 + m, by have := j.isLt; omega⟩
        have hmid_le : i ≤ mid := by change i.1 ≤ i.1 + m; omega
        have hmid_le' : mid ≤ j := by change i.1 + m ≤ j.1; omega
        have hfmid : f mid = f i := by
          have h1 := hf hmid_le
          have h2 := hf hmid_le'
          omega
        have h1 : h mid < h i := ih i mid rfl (by omega) hfmid.symm
        have h2 : h j < h mid := hstep mid j (by change i.1 + m + 1 = j.1; omega) (hfmid.trans hfij)
        exact lt_trans h2 h1
  rcases hex with ⟨i, j, hij, hfij, hlt⟩
  have hji : h j < h i := hrev (j.1 - i.1) i j (by have : i.1 < j.1 := hij; omega)
    (by have : i.1 < j.1 := hij; omega) hfij
  exact lt_asymm hlt hji

private lemma exists_adjacent_gt_of_exists_gt {n : ℕ} {f : Fin n → ℕ} (hf : Monotone f)
    {h : Fin n → Fin n} (hinj : Function.Injective h)
    (hex : ∃ i j : Fin n, i < j ∧ f i = f j ∧ h j < h i) :
    ∃ k k' : Fin n, k.1 + 1 = k'.1 ∧ f k = f k' ∧ h k' < h k := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ k k' : Fin n, k.1 + 1 = k'.1 → f k = f k' → h k < h k' := by
    intro k k' hk hfk
    have hle := hnone k k' hk hfk
    have hne : h k ≠ h k' := hinj.ne (fun heq ↦ by rw [heq] at hk; omega)
    exact lt_of_le_of_ne hle hne
  have hinc : ∀ d : ℕ, ∀ i j : Fin n, j.1 = i.1 + d → 0 < d → f i = f j → h i < h j := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ m ih =>
      intro i j hjd _ hfij
      by_cases hm : m = 0
      · subst hm
        exact hstep i j (by omega) hfij
      · let mid : Fin n := ⟨i.1 + m, by have := j.isLt; omega⟩
        have hmid_le : i ≤ mid := by change i.1 ≤ i.1 + m; omega
        have hmid_le' : mid ≤ j := by change i.1 + m ≤ j.1; omega
        have hfmid : f mid = f i := by
          have h1 := hf hmid_le
          have h2 := hf hmid_le'
          omega
        have h1 : h i < h mid := ih i mid rfl (by omega) hfmid.symm
        have h2 : h mid < h j := hstep mid j (by change i.1 + m + 1 = j.1; omega) (hfmid.trans hfij)
        exact lt_trans h1 h2
  rcases hex with ⟨i, j, hij, hfij, hgt⟩
  have hij' : h i < h j := hinc (j.1 - i.1) i j (by have : i.1 < j.1 := hij; omega)
    (by have : i.1 < j.1 := hij; omega) hfij
  exact lt_asymm hgt hij'

private def crossInvCount {n : ℕ} (g : Fin n → ℕ) : ℕ :=
  #(univ.filter fun q : Fin n × Fin n ↦ g q.1 < g q.2 ∧ q.2 < q.1)

private def internalInvCount {n : ℕ} (g : Fin n → ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  #(univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ g (π p.1) = g (π p.2) ∧ π p.2 < π p.1)

private def totalInternalPairs {n : ℕ} (g : Fin n → ℕ) : ℕ :=
  #(univ.filter fun q : Fin n × Fin n ↦ g q.1 = g q.2 ∧ q.1 < q.2)

private lemma card_inversions_eq_cross_add_internal {n : ℕ} {g : Fin n → ℕ}
    {π : Equiv.Perm (Fin n)} (hmono : Monotone (g ∘ π)) :
    #(univ.inversions π) = crossInvCount g + internalInvCount g π := by
  rw [Finset.inversions_univ, crossInvCount, internalInvCount]
  set I := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1
  have hpart := card_filter_add_card_filter_not (s := I) (fun p ↦ g (π p.1) = g (π p.2))
  have h1 : (I.filter fun p ↦ g (π p.1) = g (π p.2)) =
      univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ g (π p.1) = g (π p.2) ∧ π p.2 < π p.1 := by
    ext p
    simp only [I, mem_filter, mem_univ, true_and]
    tauto
  have h2 : (I.filter fun p ↦ ¬ g (π p.1) = g (π p.2)) =
      univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ g (π p.1) < g (π p.2) ∧ π p.2 < π p.1 := by
    ext p
    simp only [I, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hlt, hinv⟩, hne⟩
      have hle : g (π p.1) ≤ g (π p.2) := hmono (le_of_lt hlt)
      exact ⟨hlt, lt_of_le_of_ne hle hne, hinv⟩
    · rintro ⟨hlt, hglt, hinv⟩
      exact ⟨⟨hlt, hinv⟩, ne_of_lt hglt⟩
  have hcross : #(univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ g (π p.1) < g (π p.2) ∧ π p.2 < π p.1) =
      #(univ.filter fun q : Fin n × Fin n ↦ g q.1 < g q.2 ∧ q.2 < q.1) := by
    refine card_bij (fun p _ ↦ (π p.1, π p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (π.injective (Prod.ext_iff.mp h).1)
        (π.injective (Prod.ext_iff.mp h).2))
      (fun q hq ↦ ?_)
    · rw [mem_filter] at hp ⊢
      exact ⟨mem_univ _, hp.2.2.1, hp.2.2.2⟩
    · rw [mem_filter] at hq
      refine ⟨(π.symm q.1, π.symm q.2), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, by simp⟩
      · by_contra hle
        have hge : π.symm q.2 ≤ π.symm q.1 := not_lt.mp hle
        have hg := hmono hge
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hg
        exact not_lt_of_ge hg hq.2.1
      · simpa using hq.2.1
      · simpa using hq.2.2
  rw [h1, h2, hcross] at hpart
  omega

private lemma card_sameGap_eq_totalInternalPairs {n : ℕ} (g : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    #(univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ g (π p.1) = g (π p.2)) =
      totalInternalPairs g := by
  rw [totalInternalPairs]
  refine card_bij (fun p _ ↦ if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
  · rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, ?_⟩
    by_cases hlt : π p.1 < π p.2
    · simp [hlt, hp.2.2]
    · have hgt : π p.2 < π p.1 :=
        lt_of_le_of_ne (not_lt.mp hlt) (π.injective.ne (ne_of_lt hp.2.1).symm)
      simp [hlt, hp.2.2.symm, hgt]
  · rw [mem_filter] at hp₁ hp₂
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (π.injective (Prod.ext_iff.mp heq).1) (π.injective (Prod.ext_iff.mp heq).2)
    · have ha : p₁.1 = p₂.2 := π.injective (Prod.ext_iff.mp heq).1
      have hb : p₁.2 = p₂.1 := π.injective (Prod.ext_iff.mp heq).2
      exact False.elim (lt_asymm hp₁.2.1 (by rw [ha, hb]; exact hp₂.2.1))
    · have ha : p₁.2 = p₂.1 := π.injective (Prod.ext_iff.mp heq).1
      have hb : p₁.1 = p₂.2 := π.injective (Prod.ext_iff.mp heq).2
      exact False.elim (lt_asymm hp₁.2.1 (by rw [hb, ha]; exact hp₂.2.1))
    · exact Prod.ext (π.injective (Prod.ext_iff.mp heq).2) (π.injective (Prod.ext_iff.mp heq).1)
  · rw [mem_filter] at hq
    have hne : π.symm q.1 ≠ π.symm q.2 := π.symm.injective.ne (ne_of_lt hq.2.2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(π.symm q.1, π.symm q.2), mem_filter.mpr ⟨mem_univ _, hlt, by simpa using hq.2.1⟩, ?_⟩
      simp [hq.2.2]
    · refine ⟨(π.symm q.2, π.symm q.1),
        mem_filter.mpr ⟨mem_univ _, hgt, by simpa using hq.2.1.symm⟩, ?_⟩
      simp [not_lt_of_gt hq.2.2]

private lemma exists_lt_of_internalInvCount_lt {n : ℕ} {g : Fin n → ℕ} {π : Equiv.Perm (Fin n)}
    (hlt : internalInvCount g π < totalInternalPairs g) :
    ∃ i j : Fin n, i < j ∧ g (π i) = g (π j) ∧ π i < π j := by
  rw [← card_sameGap_eq_totalInternalPairs g π, internalInvCount] at hlt
  set S := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ g (π p.1) = g (π p.2)
  set T := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ g (π p.1) = g (π p.2) ∧ π p.2 < π p.1
  have hsub : T ⊆ S := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨mem_univ _, hp.2.1, hp.2.2.1⟩
  have hne : (S \ T).Nonempty := by
    rw [← card_pos, card_sdiff, inter_eq_left.mpr hsub]
    omega
  rcases hne with ⟨⟨i, j⟩, hij⟩
  rw [mem_sdiff, mem_filter, mem_filter] at hij
  have hnot : ¬ π j < π i := fun h ↦ hij.2 ⟨mem_univ _, hij.1.2.1, hij.1.2.2, h⟩
  have hlt' : π i < π j :=
    lt_of_le_of_ne (not_lt.mp hnot) (π.injective.ne (ne_of_lt hij.1.2.1))
  exact ⟨i, j, hij.1.2.1, hij.1.2.2, hlt'⟩

private lemma exists_perm_monotone_card_inversions_eq {n : ℕ} (g : Fin n → ℕ) (m : ℕ)
    (hm : m ≤ totalInternalPairs g) :
    ∃ π : Equiv.Perm (Fin n), Monotone (g ∘ π) ∧ #(univ.inversions π) = crossInvCount g + m := by
  induction m with
  | zero =>
    set E := univ.filter fun π : Equiv.Perm (Fin n) ↦ Monotone (g ∘ π)
    have hEne : E.Nonempty := ⟨Tuple.sort g, mem_filter.mpr ⟨mem_univ _, Tuple.monotone_sort g⟩⟩
    rcases exists_min_image E (fun π ↦ #(univ.inversions π)) hEne with ⟨π₀, hπ₀, hmin⟩
    have hmono₀ : Monotone (g ∘ π₀) := (mem_filter.mp hπ₀).2
    have hzero : internalInvCount g π₀ = 0 := by
      by_contra hne0
      have hpos : 0 < internalInvCount g π₀ := Nat.pos_of_ne_zero hne0
      rcases card_pos.mp hpos with ⟨⟨i, j⟩, hij⟩
      rw [mem_filter] at hij
      rcases exists_adjacent_gt_of_exists_gt hmono₀ π₀.injective
        ⟨i, j, hij.2.1, hij.2.2.1, hij.2.2.2⟩ with ⟨k, k', hk, hgk, hgt⟩
      let π₁ := π₀ * Equiv.swap k k'
      have hπ₁E : π₁ ∈ E := by
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [comp_mul_swap_eq_of_eq g π₀ hgk]
        exact hmono₀
      have hle : #(univ.inversions π₀) ≤ #(univ.inversions (π₀ * Equiv.swap k k')) :=
        hmin π₁ hπ₁E
      have hdec := card_inversions_mul_swap_adjacent_of_gt π₀ hk hgt
      omega
    exact ⟨π₀, hmono₀, by rw [card_inversions_eq_cross_add_internal hmono₀, hzero]⟩
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨π, hmono, hinv⟩
    have hint : internalInvCount g π = m := by
      have hdecomp := card_inversions_eq_cross_add_internal hmono
      omega
    have hlt : internalInvCount g π < totalInternalPairs g := by omega
    rcases exists_lt_of_internalInvCount_lt hlt with ⟨i, j, hij, hgij, hπij⟩
    rcases exists_adjacent_lt_of_exists_lt hmono π.injective
      ⟨i, j, hij, hgij, hπij⟩ with ⟨k, k', hk, hgk, hlt'⟩
    refine ⟨π * Equiv.swap k k', ?_, ?_⟩
    · rw [comp_mul_swap_eq_of_eq g π hgk]
      exact hmono
    · rw [card_inversions_mul_swap_adjacent_of_lt π hk hlt', hinv]
      omega

/-! ### 3.1.3 Gap fibers, internal inversion count $L$, and modular chain covering -/

private def gapPrefix {r : ℕ} (a : Fin (r + 1) → ℕ) (m : ℕ) : ℕ :=
  ∑ l ∈ univ.filter (fun l : Fin (r + 1) ↦ l.1 < m), a l

private lemma gapPrefix_zero {r : ℕ} (a : Fin (r + 1) → ℕ) : gapPrefix a 0 = 0 := by
  simp [gapPrefix]

private lemma gapPrefix_succ {r : ℕ} (a : Fin (r + 1) → ℕ) (i : Fin (r + 1)) :
    gapPrefix a (i.1 + 1) = gapPrefix a i.1 + a i := by
  rw [gapPrefix, gapPrefix]
  have hins : (univ.filter fun l : Fin (r + 1) ↦ l.1 < i.1 + 1) =
      insert i (univ.filter fun l : Fin (r + 1) ↦ l.1 < i.1) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnotMem : i ∉ univ.filter (fun l : Fin (r + 1) ↦ l.1 < i.1) := by simp
  rw [hins, sum_insert hnotMem, add_comm]

private lemma gapPrefix_eq_gapRank {r : ℕ} (a : Fin (r + 1) → ℕ) (j : Fin r) :
    gapPrefix a (j.1 + 1) = gapRank a j := by
  rw [gapPrefix, gapRank_def]
  rfl

private lemma gapPrefix_mono {r : ℕ} (a : Fin (r + 1) → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    gapPrefix a m₁ ≤ gapPrefix a m₂ := by
  refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  rw [mem_filter] at hl ⊢
  exact ⟨mem_univ _, lt_of_lt_of_le hl.2 h⟩

private lemma gapPrefix_top {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) : gapPrefix a (r + 1) = n := by
  rw [gapPrefix]
  have huniv : (univ.filter fun l : Fin (r + 1) ↦ l.1 < r + 1) = univ := by
    ext l
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact l.isLt
  rw [huniv, ha.sum_eq]

private lemma card_gapIndexOfChain_fiber {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) {D : Finset (Finset (Fin n))}
    (hD : D ∈ chainsOfGapVector n a) (i : Fin (r + 1)) :
    #(univ.filter fun x : Fin n ↦ gapIndexOfChain D x = i.1) = a i := by
  have hDchain : IsBooleanChain n D := (mem_chainsOfGapVector_iff.mp hD).1
  set π₀ := extendChainToPerm D
  have hDeq : chainOfPermGapVector a π₀ = D :=
    (ha.chainCovers_maximalChainOfPerm_iff_eq_chainOfPermGapVector hD π₀).mp
      hDchain.chainCovers_maximalChainOfPerm_extendChainToPerm
  have hinj : Function.Injective (fun j : Fin r ↦ initialSegmentOfPerm π₀ (gapRank a j)) := by
    intro j₁ j₂ h
    have hcard := congrArg Finset.card h
    rw [card_initialSegmentOfPerm π₀ (ha.gapRank_le j₁),
      card_initialSegmentOfPerm π₀ (ha.gapRank_le j₂)] at hcard
    exact ha.strictMono_gapRank.injective hcard
  have hgap_val : ∀ k : Fin n,
      gapIndexOfChain D (π₀ k) = #(univ.filter fun j : Fin r ↦ gapRank a j ≤ k.1) := by
    intro k
    rw [gapIndexOfChain_def, ← hDeq, chainOfPermGapVector_def, filter_image,
      card_image_of_injective _ hinj]
    congr 1
    ext j
    simp [mem_initialSegmentOfPerm_iff]
  have hiff : ∀ (k : Fin n) (i' : Fin (r + 1)),
      gapPrefix a i'.1 ≤ k.1 ∧ k.1 < gapPrefix a (i'.1 + 1) →
      gapIndexOfChain D (π₀ k) = i'.1 := by
    intro k i' ⟨hlo, hhi⟩
    rw [hgap_val k]
    have hfilt : (univ.filter fun j : Fin r ↦ gapRank a j ≤ k.1) =
        univ.filter fun j : Fin r ↦ j.1 < i'.1 := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hle
        by_contra hge
        have h1 : i'.1 + 1 ≤ j.1 + 1 := by omega
        have h2 : gapPrefix a (i'.1 + 1) ≤ gapRank a j := by
          rw [← gapPrefix_eq_gapRank]
          exact gapPrefix_mono a h1
        omega
      · intro hlt
        have h1 : j.1 + 1 ≤ i'.1 := by omega
        have h2 : gapRank a j ≤ gapPrefix a i'.1 := by
          rw [← gapPrefix_eq_gapRank]
          exact gapPrefix_mono a h1
        omega
    rw [hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ i'.isLt)]
  have hiff_full : ∀ k : Fin n,
      gapIndexOfChain D (π₀ k) = i.1 ↔
        gapPrefix a i.1 ≤ k.1 ∧ k.1 < gapPrefix a (i.1 + 1) := by
    intro k
    refine ⟨fun hgap ↦ ?_, hiff k i⟩
    have hex : ∃ m : Fin (r + 1), gapPrefix a m.1 ≤ k.1 ∧ k.1 < gapPrefix a (m.1 + 1) := by
      set S := (range (r + 2)).filter fun m ↦ k.1 < gapPrefix a m
      have hSne : S.Nonempty := by
        refine ⟨r + 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
        rw [gapPrefix_top ha]
        exact k.isLt
      let m := S.min' hSne
      have hm : m ∈ S := min'_mem S hSne
      rw [mem_filter, mem_range] at hm
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, gapPrefix_zero] at hm
        omega
      refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
      · dsimp only
        by_contra hlt
        have hmem : m - 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
        have hle := min'_le S (m - 1) hmem
        omega
      · have heq : m - 1 + 1 = m := by omega
        simpa [heq] using hm.2
    rcases hex with ⟨m, hm⟩
    have hgm := hiff k m hm
    have hmeq : m = i := Fin.ext (hgm.symm.trans hgap)
    rwa [← hmeq]
  have hcard_perm : #(univ.filter fun x : Fin n ↦ gapIndexOfChain D x = i.1) =
      #(univ.filter fun k : Fin n ↦ gapIndexOfChain D (π₀ k) = i.1) := by
    refine Eq.symm (card_bij (fun k _ ↦ π₀ k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ π₀.injective h) (fun x hx ↦ ?_))
    · rw [mem_filter] at hk ⊢
      exact ⟨mem_univ _, hk.2⟩
    · rw [mem_filter] at hx
      exact ⟨π₀.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using hx.2⟩, by simp⟩
  rw [hcard_perm]
  have hhi_le : gapPrefix a (i.1 + 1) ≤ n := by
    rw [← gapPrefix_top ha]
    exact gapPrefix_mono a i.isLt
  have hcard_ico : #(univ.filter fun k : Fin n ↦ gapIndexOfChain D (π₀ k) = i.1) =
      #(Ico (gapPrefix a i.1) (gapPrefix a (i.1 + 1))) := by
    refine card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
    · rw [mem_filter] at hk
      exact mem_Ico.mpr ((hiff_full k).mp hk.2)
    · rw [mem_Ico] at hm
      exact ⟨⟨m, lt_of_lt_of_le hm.2 hhi_le⟩,
        mem_filter.mpr ⟨mem_univ _, (hiff_full _).mpr hm⟩, rfl⟩
  rw [hcard_ico, Nat.card_Ico, gapPrefix_succ, Nat.add_sub_cancel_left]

private lemma card_ordered_pairs_of_finset {n : ℕ} (S : Finset (Fin n)) :
    #((S ×ˢ S).filter fun q : Fin n × Fin n ↦ q.1 < q.2) = (#S).choose 2 := by
  set L := (S ×ˢ S).filter fun q : Fin n × Fin n ↦ q.1 < q.2
  set R := (S ×ˢ S).filter fun q : Fin n × Fin n ↦ q.2 < q.1
  have hLR : #L = #R := by
    refine card_bij (fun q _ ↦ (q.2, q.1)) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun q hq ↦ ?_)
    · rw [mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · rw [mem_filter, mem_product] at hq
      exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hdisj : Disjoint L R := by
    refine disjoint_left.mpr fun q h1 h2 ↦ ?_
    rw [mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion : L ∪ R = S.offDiag := by
    ext ⟨x, y⟩
    simp only [L, R, mem_union, mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨⟨hx, hy⟩, hgt⟩)
      · exact ⟨hx, hy, ne_of_lt hlt⟩
      · exact ⟨hx, hy, ne_of_gt hgt⟩
    · rintro ⟨hx, hy, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hx, hy⟩, hlt⟩
      · exact Or.inr ⟨⟨hx, hy⟩, hgt⟩
  have hoff : #L + #R = #S * (#S - 1) := by
    rw [← card_union_of_disjoint hdisj, hunion, offDiag_card, Nat.mul_sub_one]
  have hchoose : 2 * (#S).choose 2 = #S * (#S - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self #S).two_dvd
  omega

private lemma totalInternalPairs_gapIndexOfChain_eq {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) {D : Finset (Finset (Fin n))}
    (hD : D ∈ chainsOfGapVector n a) :
    totalInternalPairs (gapIndexOfChain D) = ∑ i : Fin (r + 1), (a i).choose 2 := by
  have hcardD : #D = r := (mem_chainsOfGapVector_iff.mp hD).2.1
  let fiber : Fin (r + 1) → Finset (Fin n) := fun i ↦
    univ.filter fun x : Fin n ↦ gapIndexOfChain D x = i.1
  have hpart : (univ.filter fun q : Fin n × Fin n ↦
        gapIndexOfChain D q.1 = gapIndexOfChain D q.2 ∧ q.1 < q.2) =
      univ.biUnion fun i : Fin (r + 1) ↦ (fiber i ×ˢ fiber i).filter fun q ↦ q.1 < q.2 := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product, fiber]
    constructor
    · rintro ⟨hxy, hlt⟩
      have hle : gapIndexOfChain D x < r + 1 :=
        lt_of_le_of_lt (gapIndexOfChain_le_card D x) (by omega)
      exact ⟨⟨gapIndexOfChain D x, hle⟩, ⟨rfl, hxy.symm⟩, hlt⟩
    · rintro ⟨i, ⟨hx, hy⟩, hlt⟩
      exact ⟨hx.trans hy.symm, hlt⟩
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (Fin (r + 1))) : Set (Fin (r + 1)))
      (fun i ↦ (fiber i ×ˢ fiber i).filter fun q ↦ q.1 < q.2) := by
    intro i₁ _ i₂ _ hne
    refine disjoint_left.mpr fun q h1 h2 ↦ ?_
    rw [mem_filter, mem_product] at h1 h2
    have h1x := (mem_filter.mp h1.1.1).2
    have h2x := (mem_filter.mp h2.1.1).2
    exact hne (Fin.ext (h1x.symm.trans h2x))
  rw [totalInternalPairs, hpart, card_biUnion hdisj]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_ordered_pairs_of_finset, card_gapIndexOfChain_fiber ha hD i]

/-- For every strict $r$-chain `D ∈ chainsOfGapVector n a`, the inversion counts of maximal
extensions of `D` cover an integer interval of length $L = \sum_i \binom{a_i}{2}$
(`chain_covers.tex:507-512`). -/
theorem exists_perm_covering_card_inversions_eq {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) {D : Finset (Finset (Fin n))}
    (hD : D ∈ chainsOfGapVector n a) :
    ∃ c : ℕ, ∀ m ≤ ∑ i : Fin (r + 1), (a i).choose 2,
      ∃ π : Equiv.Perm (Fin n),
        ChainCovers (maximalChainOfPerm π) D ∧ #(univ.inversions π) = c + m := by
  have hDchain : IsBooleanChain n D := (mem_chainsOfGapVector_iff.mp hD).1
  refine ⟨crossInvCount (gapIndexOfChain D), fun m hm ↦ ?_⟩
  rw [← totalInternalPairs_gapIndexOfChain_eq ha hD] at hm
  rcases exists_perm_monotone_card_inversions_eq (gapIndexOfChain D) m hm with ⟨π, hmono, hinv⟩
  exact ⟨π, (hDchain.chainCovers_maximalChainOfPerm_iff_monotone π).mpr hmono, hinv⟩

private lemma sub_one_le_choose_two (k : ℕ) : k - 1 ≤ k.choose 2 := by
  rcases k with _ | _ | m
  · simp
  · simp
  · rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by omega)]
    nlinarith

/-- Gap-size inequality (`chain_covers.tex:513-520`): for any gap vector
`a : Fin (n - t + 1) → ℕ` summing to $n$ with $1 \le t \le n$,
$$t - 1 \le \sum_{i} (a_i - 1) \le \sum_{i} \binom{a_i}{2}.$$ -/
theorem sum_choose_two_ge_sub {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {a : Fin (n - t + 1) → ℕ} (hsum : ∑ i : Fin (n - t + 1), a i = n) :
    t - 1 ≤ ∑ i : Fin (n - t + 1), (a i).choose 2 := by
  set pos := univ.filter fun i : Fin (n - t + 1) ↦ 0 < a i
  have hsplit : ∑ i ∈ pos, (a i - 1) + #pos = n := by
    have h1 : ∑ i ∈ pos, (a i - 1) + #pos = ∑ i ∈ pos, a i := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have hpos : 0 < a i := (mem_filter.mp hi).2
      omega
    have h2 : ∑ i ∈ pos, a i = ∑ i : Fin (n - t + 1), a i := by
      refine sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
      rw [mem_filter] at hi
      push Not at hi
      exact Nat.eq_zero_of_le_zero (hi (mem_univ i))
    rw [h1, h2, hsum]
  have hpos_le : #pos ≤ n - t + 1 := by
    calc
      #pos ≤ #(univ : Finset (Fin (n - t + 1))) := card_filter_le _ _
      _ = n - t + 1 := by simp
  have hle_sum : ∑ i ∈ pos, (a i - 1) ≤ ∑ i : Fin (n - t + 1), (a i).choose 2 := by
    calc
      ∑ i ∈ pos, (a i - 1)
          ≤ ∑ i ∈ pos, (a i).choose 2 := sum_le_sum fun i _ ↦ sub_one_le_choose_two (a i)
      _ ≤ ∑ i : Fin (n - t + 1), (a i).choose 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  omega

/-- Every modular inversion class $\mathcal{F}_s$ ($1 \le t \le n$) forms a permutation chain cover
of all strict $(n - t)$-term chains (`chain_covers.tex:499-522`). -/
theorem isPermChainCover_inversionModClass {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (s : ℕ) :
    IsPermChainCover n (n - t) (inversionModClass n t s) := by
  rw [isPermChainCover_iff]
  intro D hD
  rw [strictChains_eq_biUnion_chainsOfGapVector, mem_biUnion] at hD
  rcases hD with ⟨a, ha_mem, hDa⟩
  have ha : IsAdmissibleGapVector n (n - t) a := mem_admissibleGapVectors_iff.mp ha_mem
  rcases exists_perm_covering_card_inversions_eq ha hDa with ⟨c, hc⟩
  have hL : t - 1 ≤ ∑ i : Fin (n - t + 1), (a i).choose 2 :=
    sum_choose_two_ge_sub ht htn ha.sum_eq
  let m : ℕ := (t + s % t - c % t) % t
  have hm_lt : m < t := Nat.mod_lt _ (by omega)
  have hm_le : m ≤ ∑ i : Fin (n - t + 1), (a i).choose 2 := by omega
  rcases hc m hm_le with ⟨π, hcov, hinv⟩
  refine ⟨π, mem_inversionModClass_iff.mpr ?_, hcov⟩
  rw [hinv]
  have hc_lt : c % t < t := Nat.mod_lt c (by omega)
  have hs_lt : s % t < t := Nat.mod_lt s (by omega)
  calc
    (c + m) % t = (c % t + m) % t := by rw [Nat.mod_add_mod]
    _ = (c % t + (t + s % t - c % t)) % t := by dsimp only [m]; rw [Nat.add_mod_mod]
    _ = (t + s % t) % t := by congr 1; omega
    _ = s % t := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs_lt]

/-! ### 3.1.4 Theorem 3.1: Modular inversion upper bound -/

/-- **Theorem 3.1** (`\label{thm:mod-upper-proof}`, `chain_covers.tex:476-481`, multiplicative
form): For every $t \ge 1$ and every $n > t$, $t \cdot N(n, n - t) \le n!$. -/
theorem mul_chainCoverNumber_sub_le_factorial {n t : ℕ} (ht : 1 ≤ t) (hnt : t < n) :
    t * chainCoverNumber n (n - t) ≤ n.factorial := by
  rcases exists_card_inversionModClass_le (n := n) ht with ⟨s, _, hcard⟩
  have hcov : IsPermChainCover n (n - t) (inversionModClass n t s) :=
    isPermChainCover_inversionModClass ht (le_of_lt hnt) s
  have hle : chainCoverNumber n (n - t) ≤ #(inversionModClass n t s) :=
    chainCoverNumber_le_of_isPermChainCover hcov
  exact (Nat.mul_le_mul_left t hle).trans hcard

/-- **Theorem 3.1** (`\label{thm:mod-upper-proof}`, `chain_covers.tex:476-481`, natural-number
division form): For every $t \ge 1$ and every $n > t$, $N(n, n - t) \le n! / t$. -/
theorem chainCoverNumber_sub_le_factorial_div {n t : ℕ} (ht : 1 ≤ t) (hnt : t < n) :
    chainCoverNumber n (n - t) ≤ n.factorial / t := by
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  exact mul_chainCoverNumber_sub_le_factorial ht hnt

/-- **Theorem 3.1** (`\label{thm:mod-upper-proof}`, `chain_covers.tex:476-481`, real-valued form):
For every $t \ge 1$ and every $n > t$, $N(n, n - t) \le \frac{n!}{t}$ in $\mathbb{R}$. -/
theorem chainCoverNumber_sub_le_factorial_div_real {n t : ℕ} (ht : 1 ≤ t) (hnt : t < n) :
    (chainCoverNumber n (n - t) : ℝ) ≤ (n.factorial : ℝ) / (t : ℝ) := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  rw [le_div_iff₀ htpos, mul_comm]
  exact_mod_cast mul_chainCoverNumber_sub_le_factorial ht hnt

/-! ### 3.1.5 Near-maximal layered bound and Proposition 1.6 -/

private lemma two_pow_sub_one_le_factorial (k : ℕ) : 2 ^ (k - 1) ≤ k.factorial := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · rw [Nat.add_sub_cancel, Nat.factorial_succ]
      have h1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ, mul_comm]
      rw [h1]
      exact Nat.mul_le_mul (by omega) ih

/-- Lower bound on the near-maximal layered maximum (`chain_covers.tex:174-178`): for $t \ge 1$
and $n \ge 2t - 1$, $2^{t - 1} \mid n!$ and $n! / 2^{t - 1} \le M(n, n - t)$, achieved by the
balanced gap vector with $t - 1$ gaps of size $2$ and $n - 2t + 2$ gaps of size $1$. -/
theorem factorial_div_two_pow_le_layeredMax {n t : ℕ} (ht : 1 ≤ t) (hn : 2 * t - 1 ≤ n) :
    2 ^ (t - 1) ∣ n.factorial ∧ n.factorial / 2 ^ (t - 1) ≤ layeredMax n (n - t) := by
  let a : Fin (n - t + 1) → ℕ := fun i ↦ if i.1 < t - 1 then 2 else 1
  have hcard_lt : #(univ.filter fun i : Fin (n - t + 1) ↦ i.1 < t - 1) = t - 1 := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
  have hsum : ∑ i : Fin (n - t + 1), a i = n := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (n - t + 1))))
      (p := fun i : Fin (n - t + 1) ↦ i.1 < t - 1) (f := a)
    have h1 : (∑ i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ i.1 < t - 1), a i) =
        2 * (t - 1) := by
      have hcongr : (∑ i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ i.1 < t - 1), a i) =
          ∑ _i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ i.1 < t - 1), 2 :=
        sum_congr rfl fun i hi ↦ by simp [a, (mem_filter.mp hi).2]
      rw [hcongr, sum_const, hcard_lt, smul_eq_mul, mul_comm]
    have hcard_ge : #(univ.filter fun i : Fin (n - t + 1) ↦ ¬ i.1 < t - 1) = n + 2 - 2 * t := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n - t + 1))))
        (fun i : Fin (n - t + 1) ↦ i.1 < t - 1)
      rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have h2 : (∑ i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ ¬ i.1 < t - 1), a i) =
        n + 2 - 2 * t := by
      have hcongr : (∑ i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ ¬ i.1 < t - 1), a i) =
          ∑ _i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ ¬ i.1 < t - 1), 1 :=
        sum_congr rfl fun i hi ↦ by simp [a, (mem_filter.mp hi).2]
      rw [hcongr, sum_const, hcard_ge, smul_eq_mul, mul_one]
    rw [← hsplit, h1, h2]
    omega
  have ha : IsAdmissibleGapVector n (n - t) a := by
    rw [isAdmissibleGapVector_iff]
    refine ⟨hsum, fun i _ _ ↦ ?_⟩
    dsimp [a]
    split_ifs <;> omega
  have hprod : (∏ i : Fin (n - t + 1), (a i).factorial) = 2 ^ (t - 1) := by
    have hsplit := prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin (n - t + 1))))
      (p := fun i : Fin (n - t + 1) ↦ i.1 < t - 1) (f := fun i ↦ (a i).factorial)
    have h1 : (∏ i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ i.1 < t - 1), (a i).factorial) =
        2 ^ (t - 1) := by
      have hcongr : (∏ i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ i.1 < t - 1),
            (a i).factorial) =
          ∏ _i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ i.1 < t - 1), 2 :=
        prod_congr rfl fun i hi ↦ by simp [a, (mem_filter.mp hi).2]
      rw [hcongr, prod_const, hcard_lt]
    have h2 : (∏ i ∈ univ.filter (fun i : Fin (n - t + 1) ↦ ¬ i.1 < t - 1), (a i).factorial) =
        1 := by
      refine prod_eq_one fun i hi ↦ ?_
      simp [a, (mem_filter.mp hi).2]
    rw [← hsplit, h1, h2, mul_one]
  have hspec : 2 ^ (t - 1) * Nat.multinomial univ a = n.factorial := by
    have h := Nat.multinomial_spec (univ : Finset (Fin (n - t + 1))) a
    rw [hprod, hsum] at h
    exact h
  have hdvd : 2 ^ (t - 1) ∣ n.factorial := ⟨Nat.multinomial univ a, hspec.symm⟩
  have hmult : Nat.multinomial univ a = n.factorial / 2 ^ (t - 1) := by
    rw [← hspec, Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
  exact ⟨hdvd, hmult ▸ multinomial_le_layeredMax ha⟩

/-- Exact formula for the near-maximal layered maximum (`chain_covers.tex:174-178`): for every
$t \ge 1$ and $n \ge 2t - 1$, $M(n, n - t) = n! / 2^{t - 1}$. -/
theorem layeredMax_sub_eq_factorial_div_two_pow {n t : ℕ} (ht : 1 ≤ t) (hn : 2 * t - 1 ≤ n) :
    layeredMax n (n - t) = n.factorial / 2 ^ (t - 1) := by
  apply le_antisymm
  · rw [layeredMax_def]
    refine Finset.sup_le fun a ha_mem ↦ ?_
    have ha : IsAdmissibleGapVector n (n - t) a := mem_admissibleGapVectors_iff.mp ha_mem
    have hsum_sub : t - 1 ≤ ∑ i : Fin (n - t + 1), (a i - 1) := by
      have h1 : n ≤ (∑ i : Fin (n - t + 1), (a i - 1)) + (n - t + 1) := by
        calc
          n = ∑ i : Fin (n - t + 1), a i := ha.sum_eq.symm
          _ ≤ ∑ i : Fin (n - t + 1), (a i - 1 + 1) := sum_le_sum fun i _ ↦ by omega
          _ = (∑ i : Fin (n - t + 1), (a i - 1)) + (n - t + 1) := by
                rw [sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                  mul_one]
      omega
    have hpow_le : 2 ^ (t - 1) ≤ ∏ i : Fin (n - t + 1), (a i).factorial := by
      calc
        2 ^ (t - 1) ≤ 2 ^ (∑ i : Fin (n - t + 1), (a i - 1)) :=
              Nat.pow_le_pow_right (by omega) hsum_sub
        _ = ∏ i : Fin (n - t + 1), 2 ^ (a i - 1) := by rw [prod_pow_eq_pow_sum]
        _ ≤ ∏ i : Fin (n - t + 1), (a i).factorial :=
              prod_le_prod fun i _ ↦ two_pow_sub_one_le_factorial (a i)
    have hmul : 2 ^ (t - 1) * Nat.multinomial univ a ≤ n.factorial := by
      calc
        2 ^ (t - 1) * Nat.multinomial univ a
            ≤ (∏ i : Fin (n - t + 1), (a i).factorial) * Nat.multinomial univ a :=
              Nat.mul_le_mul_right _ hpow_le
        _ = n.factorial := by rw [Nat.multinomial_spec, ha.sum_eq]
    rw [Nat.le_div_iff_mul_le (pow_pos (by omega) _), mul_comm]
    exact hmul
  · exact (factorial_div_two_pow_le_layeredMax ht hn).2

/-- Real-valued form of the near-maximal layered maximum (`chain_covers.tex:174-178`): for every
$t \ge 1$ and $n \ge 2t - 1$, $M(n, n - t) = \frac{n!}{2^{t - 1}}$ in $\mathbb{R}$. -/
theorem layeredMax_sub_eq_factorial_div_two_pow_real {n t : ℕ} (ht : 1 ≤ t)
    (hn : 2 * t - 1 ≤ n) :
    (layeredMax n (n - t) : ℝ) = (n.factorial : ℝ) / (2 : ℝ) ^ (t - 1) := by
  have hdvd : 2 ^ (t - 1) ∣ n.factorial := (factorial_div_two_pow_le_layeredMax ht hn).1
  rw [layeredMax_sub_eq_factorial_div_two_pow ht hn]
  have hcast : ((n.factorial / 2 ^ (t - 1) : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((2 ^ (t - 1) : ℕ) : ℝ) :=
    Nat.cast_div hdvd (by positivity)
  simpa using hcast

/-- **Proposition 1.6** (`\label{cor:nminus2}`, `chain_covers.tex:224-229, 524-526`): For every
$n \ge 3$, $N(n, n - 2) = n! / 2$. -/
theorem chainCoverNumber_sub_two {n : ℕ} (hn : 3 ≤ n) :
    chainCoverNumber n (n - 2) = n.factorial / 2 := by
  apply le_antisymm
  · exact chainCoverNumber_sub_le_factorial_div (by omega) (by omega)
  · have hlow := layeredMax_le_chainCoverNumber n (n - 2)
    have hM := layeredMax_sub_eq_factorial_div_two_pow (n := n) (t := 2) (by omega) (by omega)
    simpa using hM ▸ hlow

/-- **Proposition 1.6** (`\label{cor:nminus2}`, `chain_covers.tex:224-229, 524-526`, real-valued
form): For every $n \ge 3$, $N(n, n - 2) = \frac{n!}{2}$ in $\mathbb{R}$. -/
theorem chainCoverNumber_sub_two_real {n : ℕ} (hn : 3 ≤ n) :
    (chainCoverNumber n (n - 2) : ℝ) = (n.factorial : ℝ) / 2 := by
  rw [chainCoverNumber_sub_two hn]
  have hdvd : 2 ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hcast : ((n.factorial / 2 : ℕ) : ℝ) = (n.factorial : ℝ) / (2 : ℕ) :=
    Nat.cast_div hdvd (by positivity)
  simpa using hcast

end Papers.arxiv_2606_29385

end
