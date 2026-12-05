module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Inclusion-Exclusion for Ordered Pairs of Consistent Matchings

This module formalizes Section 3 (`\label{section:ieformula}`) of Stefan Kratsch,
*"A faster polynomial-space algorithm for Hamiltonian cycle parameterized by treedepth"*
(`arXiv:2603.24492`):

* The ground set `U_{w, ℓ}` of triples `(E₁, E₂, L)` (`groundTriples`).
* The `2n` coverage requirements `A_{w, ℓ, i}` for `i ∈ V ⊕ V` (`reqSet`, `allReqs`,
  `interComplReqs`).
* Lemma (`card_allReqs_eq_card_consistentMatchingPairs`, `main.tex:245-247`):
  `|⋂_{i ∈ [2n]} A_{w, ℓ, i}| = |ℳ_{w, ℓ}|`.
* Equation (2) (`card_consistentMatchingPairs_eq_ie_sum`, `main.tex:256-259`):
  `|ℳ_{w, ℓ}| = ∑_{I ⊆ [2n]} (-1)^{|I|} |⋂_{i ∈ I} \overline{A}_{w, ℓ, i}|`.
-/

public section

namespace Papers.arxiv_2603_24492

open Finset

section ReqSatisfied

variable {V : Type*} [DecidableEq V]

/-- Requirement `i ∈ V ⊕ V` on a triple `(E₁, E₂, L)`: `Sum.inl v` requires `v ∈ V(E₁) ∪ L`
and `Sum.inr v` requires `v ∈ V(E₂) ∪ L`. -/
def reqSatisfied (t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V) (i : V ⊕ V) : Prop :=
  Sum.elim (fun v => v ∈ edgeVerts t.1 ∪ t.2.2) (fun v => v ∈ edgeVerts t.2.1 ∪ t.2.2) i

theorem reqSatisfied_inl {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} {v : V} :
    reqSatisfied t (Sum.inl v) ↔ v ∈ edgeVerts t.1 ∪ t.2.2 := by
  rfl

theorem reqSatisfied_inr {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} {v : V} :
    reqSatisfied t (Sum.inr v) ↔ v ∈ edgeVerts t.2.1 ∪ t.2.2 := by
  rfl

end ReqSatisfied

section InclusionExclusion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ground set `U_{W, ℓ}` of triples `(E₁, E₂, L)` with `E₁, E₂ ⊆ E(G)`,
`|E₁| = |E₂| = ℓ / 2`, `E₁ ∩ E₂ = ∅`, `w(E₁ ∪ E₂) = W`, and `|L| = n - ℓ`. -/
noncomputable def groundTriples (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (W ℓ : ℕ) :
    Finset (Finset (Sym2 V) × Finset (Sym2 V) × Finset V) := by
  classical
  let dom := G.edgeFinset.powerset ×ˢ (G.edgeFinset.powerset ×ˢ (Finset.univ : Finset V).powerset)
  exact dom.filter fun t =>
    2 * t.1.card = ℓ ∧ 2 * t.2.1.card = ℓ ∧ Disjoint t.1 t.2.1 ∧
      edgeWeight w (t.1 ∪ t.2.1) = W ∧ t.2.2.card = Fintype.card V - ℓ

/-- The requirement set `A_{W, ℓ, i} ⊆ U_{W, ℓ}` for `i ∈ V ⊕ V`. -/
noncomputable def reqSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (W ℓ : ℕ) (i : V ⊕ V) :
    Finset (Finset (Sym2 V) × Finset (Sym2 V) × Finset V) := by
  classical
  exact (groundTriples G w W ℓ).filter fun t => reqSatisfied t i

/-- The intersection `⋂_{i ∈ [2n]} A_{W, ℓ, i}` inside `U_{W, ℓ}`. -/
noncomputable def allReqs (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (W ℓ : ℕ) :
    Finset (Finset (Sym2 V) × Finset (Sym2 V) × Finset V) := by
  classical
  exact (groundTriples G w W ℓ).filter fun t => ∀ i : V ⊕ V, reqSatisfied t i

/-- The intersection `⋂_{i ∈ I} \overline{A}_{W, ℓ, i}` of complements inside `U_{W, ℓ}`. -/
noncomputable def interComplReqs (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (W ℓ : ℕ) (I : Finset (V ⊕ V)) :
    Finset (Finset (Sym2 V) × Finset (Sym2 V) × Finset V) := by
  classical
  exact (groundTriples G w W ℓ).filter fun t => ∀ i ∈ I, ¬reqSatisfied t i

theorem mem_groundTriples {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} {W ℓ : ℕ} {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    t ∈ groundTriples G w W ℓ ↔
      t.1 ⊆ G.edgeFinset ∧ t.2.1 ⊆ G.edgeFinset ∧ 2 * t.1.card = ℓ ∧ 2 * t.2.1.card = ℓ ∧
        Disjoint t.1 t.2.1 ∧ edgeWeight w (t.1 ∪ t.2.1) = W ∧
        t.2.2.card = Fintype.card V - ℓ := by
  classical
  simp only [groundTriples, mem_filter, mem_product, mem_powerset, subset_univ, and_true]
  tauto

theorem mem_reqSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} {W ℓ : ℕ} {i : V ⊕ V}
    {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    t ∈ reqSet G w W ℓ i ↔ t ∈ groundTriples G w W ℓ ∧ reqSatisfied t i := by
  classical
  simp [reqSet]

theorem mem_allReqs {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} {W ℓ : ℕ} {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    t ∈ allReqs G w W ℓ ↔ t ∈ groundTriples G w W ℓ ∧ ∀ i : V ⊕ V, reqSatisfied t i := by
  classical
  simp [allReqs]

theorem mem_allReqs_iff_forall_mem_reqSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} {W ℓ : ℕ} {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    t ∈ allReqs G w W ℓ ↔ t ∈ groundTriples G w W ℓ ∧ ∀ i : V ⊕ V, t ∈ reqSet G w W ℓ i := by
  simp only [mem_allReqs, mem_reqSet]
  constructor
  · rintro ⟨ht, hall⟩; exact ⟨ht, fun i => ⟨ht, hall i⟩⟩
  · rintro ⟨ht, hall⟩; exact ⟨ht, fun i => (hall i).2⟩

theorem mem_interComplReqs {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Sym2 V → ℕ} {W ℓ : ℕ} {I : Finset (V ⊕ V)}
    {t : Finset (Sym2 V) × Finset (Sym2 V) × Finset V} :
    t ∈ interComplReqs G w W ℓ I ↔
      t ∈ groundTriples G w W ℓ ∧ ∀ i ∈ I, ¬reqSatisfied t i := by
  classical
  simp [interComplReqs]

/-- Helper: if `E' ⊆ E(G)` has `2 * |E'| = ℓ`, `|L| = n - ℓ` with `ℓ ≤ n`, and `V ⊆ V(E') ∪ L`,
then `E'` is a matching and `V(E') = V \ L` (and `L = V \ V(E')`). -/
private theorem isMatching_and_compl_of_cover {G : SimpleGraph V} [DecidableRel G.Adj]
    {E' : Finset (Sym2 V)} {L : Finset V} {ℓ : ℕ}
    (hE' : E' ⊆ G.edgeFinset) (hE'card : 2 * E'.card = ℓ) (hLcard : L.card = Fintype.card V - ℓ)
    (hℓ_le : ℓ ≤ Fintype.card V) (hcov : ∀ v : V, v ∈ edgeVerts E' ∪ L) :
    IsMatchingEdgeSet G E' ∧ edgeVerts E' = Finset.univ \ L ∧ L = Finset.univ \ edgeVerts E' := by
  have huniv : edgeVerts E' ∪ L = Finset.univ := by
    ext v; simp [hcov v]
  have hle_verts : (edgeVerts E').card ≤ ℓ := by
    rw [← hE'card]
    exact card_edgeVerts_le_two_mul hE'
  have hsum_union := card_union_add_card_inter (edgeVerts E') L
  rw [huniv, card_univ] at hsum_union
  have hcard_verts : (edgeVerts E').card = ℓ := by omega
  have hinter_zero : (edgeVerts E' ∩ L).card = 0 := by omega
  have hdisj : Disjoint (edgeVerts E') L :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_zero)
  have hmatch : IsMatchingEdgeSet G E' :=
    (isMatchingEdgeSet_iff_card_edgeVerts hE').mpr (hcard_verts.trans hE'card.symm)
  have hVE : edgeVerts E' = Finset.univ \ L := by
    ext v
    simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · intro hv
      exact Finset.disjoint_left.mp hdisj hv
    · intro hv
      rcases mem_union.mp (hcov v) with h1 | h2
      · exact h1
      · exact False.elim (hv h2)
  have hL : L = Finset.univ \ edgeVerts E' := by
    ext v
    simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · intro hv
      exact Finset.disjoint_right.mp hdisj hv
    · intro hv
      rcases mem_union.mp (hcov v) with h1 | h2
      · exact False.elim (hv h1)
      · exact h2
  exact ⟨hmatch, hVE, hL⟩

/-- **Section 3 Lemma** (`main.tex:245-247`): for `ℓ ≤ n`, the number of triples in `U_{W, ℓ}`
satisfying all `2n` requirements `A_{W, ℓ, i}` equals `|ℳ_{W, ℓ}|`. -/
theorem card_allReqs_eq_card_consistentMatchingPairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (W ℓ : ℕ) (hℓ_le : ℓ ≤ Fintype.card V) :
    (allReqs G w W ℓ).card = (consistentMatchingPairs G w W ℓ).card := by
  refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht
    rw [mem_allReqs, mem_groundTriples] at ht
    obtain ⟨⟨hE1, hE2, hc1, hc2, hdisj, hw, hL⟩, hall⟩ := ht
    have hcov1 : ∀ v : V, v ∈ edgeVerts t.1 ∪ t.2.2 := fun v => hall (Sum.inl v)
    have hcov2 : ∀ v : V, v ∈ edgeVerts t.2.1 ∪ t.2.2 := fun v => hall (Sum.inr v)
    obtain ⟨hm1, hVE1, _⟩ := isMatching_and_compl_of_cover hE1 hc1 hL hℓ_le hcov1
    obtain ⟨hm2, hVE2, _⟩ := isMatching_and_compl_of_cover hE2 hc2 hL hℓ_le hcov2
    rw [mem_consistentMatchingPairs, isConsistentMatchingPair_iff]
    exact ⟨⟨hm1, hm2, hdisj, hVE1.trans hVE2.symm⟩, hc1, hc2, hw⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [mem_allReqs, mem_groundTriples] at ht₁ ht₂
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hL1 := (isMatching_and_compl_of_cover ht₁.1.1 ht₁.1.2.2.1 ht₁.1.2.2.2.2.2.2 hℓ_le
      fun v => ht₁.2 (Sum.inl v)).2.2
    have hL2 := (isMatching_and_compl_of_cover ht₂.1.1 ht₂.1.2.2.1 ht₂.1.2.2.2.2.2.2 hℓ_le
      fun v => ht₂.2 (Sum.inl v)).2.2
    have hL : t₁.2.2 = t₂.2.2 := by rw [hL1, hL2, h1]
    exact Prod.ext h1 (Prod.ext h2 hL)
  · intro p hp
    rw [mem_consistentMatchingPairs, isConsistentMatchingPair_iff] at hp
    obtain ⟨⟨hm1, hm2, hdisj, hVE⟩, hc1, hc2, hw⟩ := hp
    have hm1_sub : p.1 ⊆ G.edgeFinset := (isMatchingEdgeSet_iff.mp hm1).1
    have hm2_sub : p.2 ⊆ G.edgeFinset := (isMatchingEdgeSet_iff.mp hm2).1
    let L := Finset.univ \ edgeVerts p.1
    have hcard_VE1 : (edgeVerts p.1).card = ℓ := by
      rw [(isMatchingEdgeSet_iff_card_edgeVerts hm1_sub).mp hm1, hc1]
    have hLcard : L.card = Fintype.card V - ℓ := by
      rw [card_sdiff, inter_univ, card_univ, hcard_VE1]
    refine ⟨(p.1, p.2, L), ?_, rfl⟩
    rw [mem_allReqs, mem_groundTriples]
    refine ⟨⟨hm1_sub, hm2_sub, hc1, hc2, hdisj, hw, hLcard⟩, fun i => ?_⟩
    cases i with
    | inl v =>
      change v ∈ edgeVerts p.1 ∪ L
      by_cases hv : v ∈ edgeVerts p.1
      · exact mem_union_left _ hv
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
    | inr v =>
      change v ∈ edgeVerts p.2 ∪ L
      rw [← hVE]
      by_cases hv : v ∈ edgeVerts p.1
      · exact mem_union_left _ hv
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, hv⟩)

/-- Alternating sum over subsets of a finite set equals `1` if empty and `0` otherwise. -/
theorem sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [powerset_insert, sum_union]
    · have hmap : ∑ t ∈ s.powerset.image (insert a), (-1 : ℤ) ^ t.card =
          -∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card := by
        rw [sum_image]
        · rw [← sum_neg_distrib]
          refine sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
          rw [card_insert_of_notMem hat, pow_succ, mul_neg_one]
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 : a ∉ t₁ := fun h => ha (mem_powerset.mp ht₁ h)
          have h2 : a ∉ t₂ := fun h => ha (mem_powerset.mp ht₂ h)
          have := congrArg (fun u => u.erase a) heq
          simpa [erase_insert h1, erase_insert h2] using this
      simp [hmap, insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := mem_image.mp ht2
      exact ha (mem_powerset.mp ht1 (mem_insert_self a u))

/-- **Equation (2)** (`\label{math:ie:wdmp}`, `main.tex:256-259`): inclusion-exclusion formula
for `|ℳ_{W, ℓ}|` over subsets `I ⊆ V ⊕ V`. -/
theorem card_consistentMatchingPairs_eq_ie_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (W ℓ : ℕ) (hℓ_le : ℓ ≤ Fintype.card V) :
    ((consistentMatchingPairs G w W ℓ).card : ℤ) =
      ∑ I : Finset (V ⊕ V), (-1 : ℤ) ^ I.card * ((interComplReqs G w W ℓ I).card : ℤ) := by
  classical
  rw [← card_allReqs_eq_card_consistentMatchingPairs G w W ℓ hℓ_le]
  have hrhs :
      ∑ I : Finset (V ⊕ V), (-1 : ℤ) ^ I.card * ((interComplReqs G w W ℓ I).card : ℤ) =
        ∑ t ∈ groundTriples G w W ℓ,
          ∑ I ∈ (Finset.univ.filter fun i : V ⊕ V => ¬reqSatisfied t i).powerset,
            (-1 : ℤ) ^ I.card := by
    have hstep1 : ∀ I : Finset (V ⊕ V),
        (-1 : ℤ) ^ I.card * ((interComplReqs G w W ℓ I).card : ℤ) =
          ∑ t ∈ groundTriples G w W ℓ,
            if ∀ i ∈ I, ¬reqSatisfied t i then (-1 : ℤ) ^ I.card else 0 := by
      intro I
      rw [interComplReqs, card_filter, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    simp_rw [hstep1]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext I
    simp [mem_powerset, subset_iff]
  rw [hrhs]
  have hinner : ∀ t ∈ groundTriples G w W ℓ,
      ∑ I ∈ (Finset.univ.filter fun i : V ⊕ V => ¬reqSatisfied t i).powerset, (-1 : ℤ) ^ I.card =
        if ∀ i : V ⊕ V, reqSatisfied t i then (1 : ℤ) else 0 := by
    intro t _
    rw [sum_powerset_neg_one_pow_card]
    congr 1
    simp [Finset.filter_eq_empty_iff]
  rw [sum_congr rfl hinner, allReqs, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

end InclusionExclusion

end Papers.arxiv_2603_24492
