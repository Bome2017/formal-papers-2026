module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Schulz, Jakob Ternes, Henning
   Woydt, "Advances in Exact and Approximate Group Closeness Centrality Maximization",
   arXiv:2603.25642, https://arxiv.org/abs/2603.25642. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25642.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominating-Vertex Restricted Swap Local Search (1/5-Approximation)

This module formalizes the first part of Section 5 (`sec:approximation-results`,
`main.tex:673-685`) of Christian Schulz, Jakob Ternes, and Henning Woydt, *Advances in Exact and
Approximate Group Closeness Centrality Maximization* (`arXiv:2603.25642`): restricting the
swap-based local search algorithm `GS-LS-C` of Angriman et al. (2021) — built on Arya et al.
(2001)'s 5-approximation for metric $k$-median — to swaps with vertices outside a dominated set
`D` preserves the 5-approximation guarantee for group farness and the 1/5-approximation guarantee
for group closeness centrality.

## Main definitions

* `IsSwapLocalOpt`: local optimality with respect to single-vertex swaps into `V \ D`.
* `restrictedLocalSearch`: terminating swap-based local search restricted to `V \ D`.

## Main results

* `restricted_local_opt_farness_le_five_mul`: any size-`k` subset `S` locally optimal under
  single swaps into `V \ D` satisfies $f(S) \le 5 f(S^*)$ for every size-`k` subset $S^*$.
* `restricted_local_opt_closeness_ge_one_fifth` and
  `restricted_local_opt_closenessConst_ge_one_fifth`: the corresponding $1/5$-approximation
  guarantees for normalized and constant-numerator group closeness centrality.
* `restrictedLocalSearch_farness_le_five_mul` and
  `restrictedLocalSearch_closeness_ge_one_fifth`: termination and approximation guarantees for
  `restrictedLocalSearch` from any initial size-`k` subset.

All results — including Arya et al. (2001)'s metric $k$-median local-search analysis — are proved
from scratch under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_25642

open SimpleGraph

/-! ### Finite 2-to-1 Assignment Helper -/

private theorem exists_map_fiber_le_two {α β : Type*} [DecidableEq β]
    [Nonempty β] (A : Finset α) (B : Finset β) (h : A.card ≤ 2 * B.card) :
    ∃ g : α → β, (∀ a ∈ A, g a ∈ B) ∧ ∀ b ∈ B, (A.filter fun a ↦ g a = b).card ≤ 2 := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty =>
    have hA : A = ∅ := Finset.card_eq_zero.mp (by simpa using h)
    subst hA
    exact ⟨fun _ ↦ Classical.arbitrary β, fun _ ha ↦ absurd ha (Finset.notMem_empty _),
      fun _ hb ↦ absurd hb (Finset.notMem_empty _)⟩
  | @insert b B' hb ih =>
    by_cases hle2 : A.card ≤ 2
    · refine ⟨fun _ ↦ b, fun _ _ ↦ Finset.mem_insert_self b B', fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with hyb | hyB'
      · subst hyb
        exact (Finset.card_filter_le _ _).trans hle2
      · have hne : b ≠ y := fun heq ↦ hb (heq ▸ hyB')
        simp [hne]
    · have hgt2 : 2 < A.card := Nat.lt_of_not_ge hle2
      obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hcard1 : 1 < (A.erase a₁).card := by
        rw [Finset.card_erase_of_mem ha₁]
        omega
      obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a₁).card)
      let A' := (A.erase a₁).erase a₂
      have hA'card : A'.card = A.card - 2 := by
        rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem ha₁]
        omega
      have hA'le : A'.card ≤ 2 * B'.card := by
        rw [Finset.card_insert_of_notMem hb] at h
        omega
      obtain ⟨g', hg'mem, hg'fib⟩ := ih A' hA'le
      let g : α → β := fun a ↦ if a = a₁ ∨ a = a₂ then b else g' a
      refine ⟨g, ?_, ?_⟩
      · intro a ha
        by_cases h12 : a = a₁ ∨ a = a₂
        · simp only [g, h12, ↓reduceIte]
          exact Finset.mem_insert_self b B'
        · simp only [g, h12, ↓reduceIte]
          push Not at h12
          have ha' : a ∈ A' := Finset.mem_erase.mpr ⟨h12.2, Finset.mem_erase.mpr ⟨h12.1, ha⟩⟩
          exact Finset.mem_insert_of_mem (hg'mem a ha')
      · intro y hy
        rcases Finset.mem_insert.mp hy with hyb | hyB'
        · rw [hyb]
          have hsub : A.filter (fun a ↦ g a = b) ⊆ {a₁, a₂} := by
            intro a ha
            have haA : a ∈ A := (Finset.mem_filter.mp ha).1
            have hgab : g a = b := (Finset.mem_filter.mp ha).2
            by_cases h12 : a = a₁ ∨ a = a₂
            · rcases h12 with rfl | rfl <;> simp
            · exfalso
              simp only [g, h12, ↓reduceIte] at hgab
              push Not at h12
              have ha' : a ∈ A' := Finset.mem_erase.mpr ⟨h12.2, Finset.mem_erase.mpr ⟨h12.1, haA⟩⟩
              exact hb (hgab ▸ hg'mem a ha')
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · have hne : b ≠ y := fun heq ↦ hb (heq ▸ hyB')
          have hsub : A.filter (fun a ↦ g a = y) ⊆ A'.filter (fun a ↦ g' a = y) := by
            intro a ha
            have haA : a ∈ A := (Finset.mem_filter.mp ha).1
            have hgay : g a = y := (Finset.mem_filter.mp ha).2
            by_cases h12 : a = a₁ ∨ a = a₂
            · simp only [g, h12, ↓reduceIte] at hgay
              exact absurd hgay hne
            · simp only [g, h12, ↓reduceIte] at hgay
              push Not at h12
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨h12.2, Finset.mem_erase.mpr ⟨h12.1, haA⟩⟩, hgay⟩
          exact (Finset.card_le_card hsub).trans (hg'fib y hyB')

/-! ### Restricted Swap Local Optimality and 5-Approximation -/

section RestrictedLocalSearch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `S` is **locally optimal for single swaps into `V \ D`** (`main.tex:678, 684`) if
no swap replacing some `s ∈ S` with some `o ∈ (V \ D) \ S` strictly decreases group farness. -/
def IsSwapLocalOpt (G : SimpleGraph V) (D S : Finset V) : Prop :=
  ∀ s ∈ S, ∀ o : V, o ∉ D → o ∉ S → groupFarness G S ≤ groupFarness G (insert o (S.erase s))

/-- Characterization of `IsSwapLocalOpt`. -/
theorem isSwapLocalOpt_iff {G : SimpleGraph V} {D S : Finset V} :
    IsSwapLocalOpt G D S ↔
      ∀ s ∈ S, ∀ o : V, o ∉ D → o ∉ S →
        groupFarness G S ≤ groupFarness G (insert o (S.erase s)) := by
  rfl

/-- Local optimality extends automatically to any `o ∉ D`, even when `o ∈ S` (by antitonicity of
group farness). -/
theorem IsSwapLocalOpt.farness_le_swap {G : SimpleGraph V} {D S : Finset V}
    (hloc : IsSwapLocalOpt G D S) {s o : V} (hs : s ∈ S) (hoD : o ∉ D) :
    groupFarness G S ≤ groupFarness G (insert o (S.erase s)) := by
  by_cases hoS : o ∈ S
  · have hsub : insert o (S.erase s) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hoS
      · exact Finset.mem_of_mem_erase hx'
    exact groupFarness_anti (Finset.insert_nonempty o _) hsub
  · exact hloc s hs o hoD hoS

/-- **Arya–Angriman–Schulz–Ternes–Woydt 5-approximation for restricted swap local search**
(`main.tex:673-685`): if `D` is a valid dominated set with `1 ≤ k ≤ |V \ D|`, and `S` is a
size-`k` subset locally optimal under single swaps into `V \ D`, then
$f(S) \le 5 f(S^*)$ for every size-`k` subset $S^* \subseteq V$. -/
theorem restricted_local_opt_farness_le_five_mul {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ} (hk : 1 ≤ k)
    (hkD : k ≤ (Finset.univ \ D).card) {S : Finset V} (hSk : S.card = k)
    (hloc : IsSwapLocalOpt G D S) (S_star : Finset V) (hStar_k : S_star.card = k) :
    groupFarness G S ≤ 5 * groupFarness G S_star := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨O, hOD, hOk, hO_le⟩ := exists_subset_compl_farness_le hconn hD hkD S_star hStar_k
  suffices h5 : groupFarness G S ≤ 5 * groupFarness G O by omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
  -- Choose closest vertices `σ j ∈ S` and `σ* j ∈ O` for every vertex `j : V`.
  choose σ hσ_mem hσ_dist using fun j : V ↦ exists_mem_dist_eq_distToSet (G := G) (v := j) hSne
  choose σStar hσStar_mem hσStar_dist using
    fun j : V ↦ exists_mem_dist_eq_distToSet (G := G) (v := j) hOne
  -- Map each `o ∈ O` to its closest vertex `φ o = σ o ∈ S`.
  let φ : V → V := σ
  let deg : V → ℕ := fun s ↦ (O.filter fun o ↦ φ o = s).card
  let R₀ : Finset V := S.filter fun s ↦ deg s = 0
  let R₁ : Finset V := S.filter fun s ↦ deg s = 1
  let R₂ : Finset V := S.filter fun s ↦ 2 ≤ deg s
  let O' : Finset V := O.filter fun o ↦ 2 ≤ deg (φ o)
  -- Partition accounting on `S` and `O`.
  have hsum_deg : ∑ s ∈ S, deg s = k := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := O) (t := S) (g := φ)
      (fun o _ ↦ hσ_mem o) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [← hOk]
    exact hfib
  have hS_part : R₀.card + R₁.card + R₂.card = k := by
    have h1 : R₀.card + R₁.card + R₂.card = ∑ s ∈ S, 1 := by
      have hdisj01 : Disjoint R₀ R₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
      have hdisj012 : Disjoint (R₀ ∪ R₁) R₂ := by
        rw [Finset.disjoint_left]
        intro s hs h2
        rcases Finset.mem_union.mp hs with h0 | h1
        · have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
        · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : (R₀ ∪ R₁) ∪ R₂ = S := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, R₀, R₁, R₂]
        constructor
        · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
        · intro hs
          by_cases h0 : deg s = 0
          · exact Or.inl (Or.inl ⟨hs, h0⟩)
          · by_cases h1 : deg s = 1
            · exact Or.inl (Or.inr ⟨hs, h1⟩)
            · exact Or.inr ⟨hs, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
        hunion, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, hSk]
  have hsum_deg_split : ∑ s ∈ S, deg s = R₁.card + ∑ s ∈ R₂, deg s := by
    have hdisj01 : Disjoint R₀ R₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hdisj012 : Disjoint (R₀ ∪ R₁) R₂ := by
      rw [Finset.disjoint_left]
      intro s hs h2
      rcases Finset.mem_union.mp hs with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
      · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (R₀ ∪ R₁) ∪ R₂ = S := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, R₀, R₁, R₂]
      constructor
      · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
      · intro hs
        by_cases h0 : deg s = 0
        · exact Or.inl (Or.inl ⟨hs, h0⟩)
        · by_cases h1 : deg s = 1
          · exact Or.inl (Or.inr ⟨hs, h1⟩)
          · exact Or.inr ⟨hs, by omega⟩
    rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have hR0 : ∑ s ∈ R₀, deg s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ (Finset.mem_filter.mp hs).2
    have hR1 : ∑ s ∈ R₁, deg s = R₁.card := by
      rw [Finset.sum_congr rfl fun s hs ↦ (Finset.mem_filter.mp hs).2,
        Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hO'_card : O'.card = ∑ s ∈ R₂, deg s := by
    have hmaps : ∀ o ∈ O', φ o ∈ R₂ := fun o ho ↦
      Finset.mem_filter.mpr ⟨hσ_mem o, (Finset.mem_filter.mp ho).2⟩
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs2 : 2 ≤ deg s := (Finset.mem_filter.mp hs).2
    congr 1
    ext o
    simp only [Finset.mem_filter, O']
    constructor
    · rintro ⟨⟨hoO, _⟩, hφ⟩; exact ⟨hoO, hφ⟩
    · rintro ⟨hoO, hφ⟩; exact ⟨⟨hoO, hφ ▸ hs2⟩, hφ⟩
  have hO'_le : O'.card ≤ 2 * R₀.card := by
    have h2 : ∑ s ∈ R₂, deg s ≤ 2 * (∑ s ∈ R₂, deg s - R₂.card) := by
      have hterm : ∀ s ∈ R₂, deg s + 2 ≤ 2 * deg s := fun s hs ↦ by
        have := (Finset.mem_filter.mp hs).2; omega
      have hsum_le : ∑ s ∈ R₂, (deg s + 2) ≤ ∑ s ∈ R₂, 2 * deg s :=
        Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_le
      omega
    omega
  -- Construct pairing `pair : V → V` sending `O'` into `R₀` (at most 2-to-1) and `O \ O'` via `φ`.
  obtain ⟨g, hg_mem, hg_fib⟩ := exists_map_fiber_le_two O' R₀ hO'_le
  let pair : V → V := fun o ↦ if o ∈ O' then g o else φ o
  have hpair_mem : ∀ o ∈ O, pair o ∈ S := by
    intro o ho
    by_cases ho' : o ∈ O'
    · simp only [pair, ho', ↓reduceIte]
      exact (Finset.mem_filter.mp (hg_mem o ho')).1
    · simp only [pair, ho', ↓reduceIte]
      exact hσ_mem o
  have hpair_fib : ∀ s ∈ S, (O.filter fun o ↦ pair o = s).card ≤ 2 := by
    intro s hs
    by_cases h0 : deg s = 0
    · have hsR₀ : s ∈ R₀ := Finset.mem_filter.mpr ⟨hs, h0⟩
      have hsub : O.filter (fun o ↦ pair o = s) ⊆ O'.filter (fun o ↦ g o = s) := by
        intro o ho
        have hoO : o ∈ O := (Finset.mem_filter.mp ho).1
        have hps : pair o = s := (Finset.mem_filter.mp ho).2
        by_cases ho' : o ∈ O'
        · simp only [pair, ho', ↓reduceIte] at hps
          exact Finset.mem_filter.mpr ⟨ho', hps⟩
        · simp only [pair, ho', ↓reduceIte] at hps
          exfalso
          have hmem : o ∈ O.filter (fun x ↦ φ x = s) := Finset.mem_filter.mpr ⟨hoO, hps⟩
          have hpos : 0 < deg s := Finset.card_pos.mpr ⟨o, hmem⟩
          omega
      exact (Finset.card_le_card hsub).trans (hg_fib s hsR₀)
    · have hsub : O.filter (fun o ↦ pair o = s) ⊆ O.filter (fun o ↦ φ o = s) := by
        intro o ho
        have hoO : o ∈ O := (Finset.mem_filter.mp ho).1
        have hps : pair o = s := (Finset.mem_filter.mp ho).2
        by_cases ho' : o ∈ O'
        · simp only [pair, ho', ↓reduceIte] at hps
          exfalso
          have := (Finset.mem_filter.mp (hg_mem o ho')).2
          rw [hps] at this
          exact h0 this
        · simp only [pair, ho', ↓reduceIte] at hps
          exact Finset.mem_filter.mpr ⟨hoO, hps⟩
      by_cases h1 : deg s = 1
      · exact (Finset.card_le_card hsub).trans (by change deg s ≤ 2; omega)
      · have hempty : O.filter (fun o ↦ pair o = s) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro o ho
          have hoO : o ∈ O := (Finset.mem_filter.mp ho).1
          have hps : pair o = s := (Finset.mem_filter.mp ho).2
          by_cases ho' : o ∈ O'
          · simp only [pair, ho', ↓reduceIte] at hps
            have := (Finset.mem_filter.mp (hg_mem o ho')).2
            rw [hps] at this
            exact h0 this
          · simp only [pair, ho', ↓reduceIte] at hps
            have hlt2 : ¬(2 ≤ deg (φ o)) := fun h2 ↦
              ho' (Finset.mem_filter.mpr ⟨hoO, h2⟩)
            rw [hps] at hlt2
            omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le 2
  have hpair_sep : ∀ o ∈ O, ∀ o' ∈ O, o' ≠ o → φ o' ≠ pair o := by
    intro o ho o' ho' hne hEq
    by_cases ho_in : o ∈ O'
    · simp only [pair, ho_in, ↓reduceIte] at hEq
      have hdeg0 : deg (g o) = 0 := (Finset.mem_filter.mp (hg_mem o ho_in)).2
      have hmem : o' ∈ O.filter (fun x ↦ φ x = g o) := Finset.mem_filter.mpr ⟨ho', hEq⟩
      have hpos : 0 < deg (g o) := Finset.card_pos.mpr ⟨o', hmem⟩
      omega
    · simp only [pair, ho_in, ↓reduceIte] at hEq
      have hlt2 : ¬(2 ≤ deg (φ o)) := fun h2 ↦ ho_in (Finset.mem_filter.mpr ⟨ho, h2⟩)
      have hmem1 : o ∈ O.filter (fun x ↦ φ x = φ o) := Finset.mem_filter.mpr ⟨ho, rfl⟩
      have hmem2 : o' ∈ O.filter (fun x ↦ φ x = φ o) := Finset.mem_filter.mpr ⟨ho', hEq⟩
      have hcard2 : 2 ≤ deg (φ o) :=
        Finset.one_lt_card.mpr ⟨o', hmem2, o, hmem1, hne⟩
      exact hlt2 hcard2
  -- Per-swap bound for each `o ∈ O`.
  have hswap_bound : ∀ o ∈ O,
      ∑ j ∈ Finset.univ.filter (fun j ↦ σStar j = o), distToSet G j S ≤
        (∑ j ∈ Finset.univ.filter (fun j ↦ σStar j = o), distToSet G j O) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ σ j = pair o), 2 * distToSet G j O := by
    intro o ho
    let s := pair o
    have hsS : s ∈ S := hpair_mem o ho
    have hoD : o ∉ D := (Finset.mem_sdiff.mp (hOD ho)).2
    let S' := insert o (S.erase s)
    have hloc_o : groupFarness G S ≤ groupFarness G S' := hloc.farness_le_swap hsS hoD
    have hpt : ∀ j : V,
        distToSet G j S' + (if σStar j = o then distToSet G j S else 0) ≤
          distToSet G j S + (if σStar j = o then distToSet G j O else 0) +
            (if σ j = s then 2 * distToSet G j O else 0) := by
      intro j
      by_cases h1 : σStar j = o
      · have hle : distToSet G j S' ≤ distToSet G j O := by
          rw [← hσStar_dist j, h1]
          exact distToSet_le_of_mem (Finset.mem_insert_self o _)
        simp only [h1, ↓reduceIte]
        omega
      · simp only [h1, ↓reduceIte, add_zero]
        by_cases h2 : σ j = s
        · simp only [h2, ↓reduceIte]
          have hφ_ne : φ (σStar j) ≠ s := hpair_sep o ho (σStar j) (hσStar_mem j) h1
          have hφ_mem : φ (σStar j) ∈ S' :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hφ_ne, hσ_mem (σStar j)⟩)
          have hd1 : distToSet G j S' ≤ G.dist j (φ (σStar j)) := distToSet_le_of_mem hφ_mem
          have htri1 :
              G.dist j (φ (σStar j)) ≤ G.dist j (σStar j) + G.dist (σStar j) (φ (σStar j)) :=
            hconn.dist_triangle
          have hdφ : G.dist (σStar j) (φ (σStar j)) ≤ G.dist (σStar j) (σ j) := by
            rw [hσ_dist (σStar j)]
            exact distToSet_le_of_mem (hσ_mem j)
          have htri2 : G.dist (σStar j) (σ j) ≤ G.dist (σStar j) j + G.dist j (σ j) :=
            hconn.dist_triangle
          rw [SimpleGraph.dist_comm (u := σStar j) (v := j)] at htri2
          rw [hσStar_dist j] at htri1 htri2
          rw [hσ_dist j] at htri2
          omega
        · simp only [h2, ↓reduceIte, add_zero]
          have hσ_in : σ j ∈ S' :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, hσ_mem j⟩)
          rw [← hσ_dist j]
          exact distToSet_le_of_mem hσ_in
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun j _ ↦ hpt j
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← groupFarness_eq_sum] at hsum
    dsimp only [s] at hsum
    omega
  -- Sum the per-swap inequality over all `o ∈ O`.
  have htot := Finset.sum_le_sum hswap_bound
  rw [Finset.sum_add_distrib] at htot
  have hlhs : ∑ o ∈ O, ∑ j ∈ Finset.univ.filter (fun j ↦ σStar j = o), distToSet G j S =
      groupFarness G S := by
    rw [groupFarness_eq_sum]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := O) (g := σStar)
      (fun j _ ↦ hσStar_mem j) (fun j ↦ distToSet G j S)
  have hrhs1 : ∑ o ∈ O, ∑ j ∈ Finset.univ.filter (fun j ↦ σStar j = o), distToSet G j O =
      groupFarness G O := by
    rw [groupFarness_eq_sum]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := O) (g := σStar)
      (fun j _ ↦ hσStar_mem j) (fun j ↦ distToSet G j O)
  have hrhs2 :
      ∑ o ∈ O, ∑ j ∈ Finset.univ.filter (fun j ↦ σ j = pair o), 2 * distToSet G j O ≤
        4 * groupFarness G O := by
    let w : V → ℕ := fun s ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ σ j = s), 2 * distToSet G j O
    have hfib_pair : ∑ o ∈ O, w (pair o) =
        ∑ s ∈ S, (O.filter fun o ↦ pair o = s).card * w s := by
      rw [← Finset.sum_fiberwise_of_maps_to hpair_mem (fun o ↦ w (pair o))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_congr rfl (fun o ho ↦ by rw [(Finset.mem_filter.mp ho).2]),
        Finset.sum_const, smul_eq_mul]
    have hle_two : ∑ s ∈ S, (O.filter fun o ↦ pair o = s).card * w s ≤ ∑ s ∈ S, 2 * w s :=
      Finset.sum_le_sum fun s hs ↦ Nat.mul_le_mul_right (w s) (hpair_fib s hs)
    have h2w : ∑ s ∈ S, 2 * w s = 4 * groupFarness G O := by
      rw [← Finset.mul_sum]
      have hw_sum : ∑ s ∈ S, w s = 2 * groupFarness G O := by
        have hpull : ∀ s : V, w s =
            2 * ∑ j ∈ Finset.univ.filter (fun j ↦ σ j = s), distToSet G j O :=
          fun s ↦ (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_congr rfl fun s _ ↦ hpull s, ← Finset.mul_sum, groupFarness_eq_sum]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := σ)
          (fun j _ ↦ hσ_mem j) (fun j ↦ distToSet G j O)
      rw [hw_sum]
      ring
    exact (hfib_pair.le.trans hle_two).trans h2w.le
  rw [hlhs, hrhs1] at htot
  omega

/-- **$1/5$-approximation for group closeness centrality** (`main.tex:676, 684`): under the same
hypotheses with `k < |V|`, any size-`k` subset `S` locally optimal under swaps into `V \ D`
satisfies $c(S) \ge \frac{1}{5} c(S^*)$. -/
theorem restricted_local_opt_closeness_ge_one_fifth {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ} (hk : 1 ≤ k) (hklt : k < Fintype.card V)
    (hkD : k ≤ (Finset.univ \ D).card) {S : Finset V} (hSk : S.card = k)
    (hloc : IsSwapLocalOpt G D S) (S_star : Finset V) (hStar_k : S_star.card = k) :
    (1 / 5 : ℝ) * groupCloseness G S_star ≤ groupCloseness G S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hStar_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
  have hfS : (0 : ℝ) < (groupFarness G S : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hSne (hSk ▸ hklt)
  have hfStar : (0 : ℝ) < (groupFarness G S_star : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hStar_ne (hStar_k ▸ hklt)
  have h5 : (groupFarness G S : ℝ) ≤ 5 * (groupFarness G S_star : ℝ) := by
    exact_mod_cast
      restricted_local_opt_farness_le_five_mul hconn hD hk hkD hSk hloc S_star hStar_k
  have hnum : (0 : ℝ) ≤ ((Fintype.card V - k : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [groupCloseness_eq_div G hSne, groupCloseness_eq_div G hStar_ne, hSk, hStar_k,
    one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hfS]
  have hmul : ((Fintype.card V - k : ℕ) : ℝ) * (groupFarness G S : ℝ) ≤
      ((Fintype.card V - k : ℕ) : ℝ) * (5 * (groupFarness G S_star : ℝ)) :=
    mul_le_mul_of_nonneg_left h5 hnum
  linarith

/-- **$1/5$-approximation for constant-numerator group closeness centrality** $c_x(S) = x / f(S)$
(`main.tex:154, 676, 684`). -/
theorem restricted_local_opt_closenessConst_ge_one_fifth {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ} (hk : 1 ≤ k) (hklt : k < Fintype.card V)
    (hkD : k ≤ (Finset.univ \ D).card) {S : Finset V} (hSk : S.card = k)
    (hloc : IsSwapLocalOpt G D S) {x : ℝ} (hx : 0 ≤ x)
    (S_star : Finset V) (hStar_k : S_star.card = k) :
    (1 / 5 : ℝ) * groupClosenessConst G x S_star ≤ groupClosenessConst G x S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hStar_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
  have hfS : (0 : ℝ) < (groupFarness G S : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hSne (hSk ▸ hklt)
  have hfStar : (0 : ℝ) < (groupFarness G S_star : ℝ) := by
    exact_mod_cast groupFarness_pos_of_card_lt hconn hStar_ne (hStar_k ▸ hklt)
  have h5 : (groupFarness G S : ℝ) ≤ 5 * (groupFarness G S_star : ℝ) := by
    exact_mod_cast
      restricted_local_opt_farness_le_five_mul hconn hD hk hkD hSk hloc S_star hStar_k
  rw [groupClosenessConst_eq_div x hSne (hSk ▸ hklt),
    groupClosenessConst_eq_div x hStar_ne (hStar_k ▸ hklt),
    one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hfS]
  have hmul : x * (groupFarness G S : ℝ) ≤ x * (5 * (groupFarness G S_star : ℝ)) :=
    mul_le_mul_of_nonneg_left h5 hx
  linarith

/-! ### Terminating Restricted Swap-Based Local Search Procedure -/

omit [DecidableEq V] in
/-- Restricted swap-based local search (`main.tex:677-684`): starting from any subset `S₀`,
iteratively performs a strictly improving swap `(s ∈ S, o ∈ (V \ D) \ S)` until no improving
swap exists, terminating by well-founded descent on `groupFarness G S : ℕ`. -/
noncomputable def restrictedLocalSearch (G : SimpleGraph V) (D : Finset V) (S : Finset V) :
    Finset V :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  if h : ∃ s ∈ S, ∃ o : V, o ∉ D ∧ o ∉ S ∧
      groupFarness G (insert o (S.erase s)) < groupFarness G S then
    let s := h.choose
    let hs := h.choose_spec
    let o := hs.2.choose
    restrictedLocalSearch G D (insert o (S.erase s))
  else S
termination_by groupFarness G S
decreasing_by
  exact hs.2.choose_spec.2.2

omit [DecidableEq V] in
/-- `restrictedLocalSearch` preserves subset cardinality. -/
theorem restrictedLocalSearch_card (G : SimpleGraph V) (D S : Finset V) :
    (restrictedLocalSearch G D S).card = S.card := by
  classical
  induction hf : groupFarness G S using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rw [restrictedLocalSearch]
    split_ifs with h
    · let s := h.choose
      have hs : s ∈ S := h.choose_spec.1
      let o := h.choose_spec.2.choose
      have hoS : o ∉ S := h.choose_spec.2.choose_spec.2.1
      have hlt : groupFarness G (insert o (S.erase s)) < m :=
        hf ▸ h.choose_spec.2.choose_spec.2.2
      rw [ih _ hlt _ rfl]
      have ho_not : o ∉ S.erase s := fun hm ↦ hoS (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem ho_not, Finset.card_erase_of_mem hs]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    · rfl

/-- The output of `restrictedLocalSearch` is locally optimal with respect to single swaps into
`V \ D`. -/
theorem restrictedLocalSearch_isSwapLocalOpt (G : SimpleGraph V) (D S : Finset V) :
    IsSwapLocalOpt G D (restrictedLocalSearch G D S) := by
  induction hf : groupFarness G S using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    rw [restrictedLocalSearch]
    split_ifs with h
    · exact ih _ (hf ▸ h.choose_spec.2.choose_spec.2.2) _ rfl
    · intro s hs o hoD hoS
      by_contra hlt
      refine h ⟨s, hs, o, hoD, hoS, ?_⟩
      convert Nat.lt_of_not_ge hlt

/-- **End-to-end 5-approximation guarantee for `restrictedLocalSearch`** (`main.tex:673-685`). -/
theorem restrictedLocalSearch_farness_le_five_mul {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ} (hk : 1 ≤ k)
    (hkD : k ≤ (Finset.univ \ D).card) (S₀ : Finset V) (hS₀ : S₀.card = k)
    (S_star : Finset V) (hStar_k : S_star.card = k) :
    groupFarness G (restrictedLocalSearch G D S₀) ≤ 5 * groupFarness G S_star :=
  restricted_local_opt_farness_le_five_mul hconn hD hk hkD
    ((restrictedLocalSearch_card G D S₀).trans hS₀)
    (restrictedLocalSearch_isSwapLocalOpt G D S₀) S_star hStar_k

/-- **End-to-end $1/5$-approximation guarantee for `restrictedLocalSearch`** in group closeness
centrality (`main.tex:673-685`). -/
theorem restrictedLocalSearch_closeness_ge_one_fifth {G : SimpleGraph V} (hconn : G.Connected)
    {D : Finset V} (hD : IsDominatedSet G D) {k : ℕ} (hk : 1 ≤ k) (hklt : k < Fintype.card V)
    (hkD : k ≤ (Finset.univ \ D).card) (S₀ : Finset V) (hS₀ : S₀.card = k)
    (S_star : Finset V) (hStar_k : S_star.card = k) :
    (1 / 5 : ℝ) * groupCloseness G S_star ≤ groupCloseness G (restrictedLocalSearch G D S₀) :=
  restricted_local_opt_closeness_ge_one_fifth hconn hD hk hklt hkD
    ((restrictedLocalSearch_card G D S₀).trans hS₀)
    (restrictedLocalSearch_isSwapLocalOpt G D S₀) S_star hStar_k

end RestrictedLocalSearch

end Papers.arxiv_2603_25642
