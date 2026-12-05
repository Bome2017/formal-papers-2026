module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prarthana Agrawal, Abdurrahman Hadi Erturk,
   Ard A. Louis, "Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle",
   arXiv:2607.11923 (v1), https://arxiv.org/abs/2607.11923. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11923.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin

/-!
# Inclusion–Exclusion and Multi-Seed Counting Formulas for Puzzle Assembly

Formalization of Sections 4.1 and 4.2 of Prarthana Agrawal, Abdurrahman Hadi Erturk, and
Ard A. Louis, *Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle*
(`puzzle_paper_arxiv.tex`, `arXiv:2607.11923v1`).

## Main declarations

- `Papers.arxiv_2607_11923.badSetOrderings`,
  `Papers.arxiv_2607_11923.badSetOrderings_eq_empty_of_not_isIndepSet`:
  Bad-vertex event $B_I$ and its vanishing when $I$ is not independent.
- `Papers.arxiv_2607_11923.sigma_eq_sum_badSetOrderings`:
  Inclusion–exclusion identity $\sigma(G) = \sum_{I \subseteq V} (-1)^{|I|} |B_I|$.
- `Papers.arxiv_2607_11923.card_badSetOrderings_eq`:
  Exact count $|B_I| = (|V| - 1)!\,a(I)\,b(I)$ for independent sets $I$.
- `Papers.arxiv_2607_11923.sigma_eq_sum_indepSet`:
  Single-seed formula $\sigma(G) = |V|! \sum_{I \text{ indep.}} (-1)^{|I|} \frac{a(I)}{|V|} b(I)$.
- `Papers.arxiv_2607_11923.tau_eq_sum_indepSet`:
  Multi-seed connected assembly formula
  $\tau(G, S) = |S|!(|V| - |S|)! \sum_{I \subseteq W \text{ indep.}} (-1)^{|I|} b_H(I)$.

## Source correspondence

- `puzzle_paper_arxiv.tex`, Sections 4.1–4.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_11923

open Finset SimpleGraph
open scoped Nat

private noncomputable def decFilter {β : Type*} (s : Finset β) (p : β → Prop) : Finset β := by
  classical exact s.filter p

@[simp]
private theorem mem_decFilter {β : Type*} {s : Finset β} {p : β → Prop} {x : β} :
    x ∈ decFilter s p ↔ x ∈ s ∧ p x := by classical simp [decFilter]

private theorem card_decFilter_eq_sum_fiberwise {ι M : Type*}
    (s : Finset ι) (t : Finset M) (f : ι → M) (H : ∀ x ∈ s, f x ∈ t) :
    s.card = ∑ b ∈ t, (decFilter s fun a ↦ f a = b).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t) H]
  exact Finset.sum_congr rfl fun b _ ↦ by congr 1

@[instance_reducible]
private noncomputable def permFintype (β : Type*) [Fintype β] : Fintype (VertexOrdering β) := by
  classical exact Equiv.instFintype

/-! ### 1. Bad-Vertex Events and Inclusion–Exclusion -/

section BadSetEvents

variable {V : Type*} [Fintype V]

/-- The event $B_I$ of linear vertex orderings in which every vertex $v \in I$ is bad. -/
noncomputable def badSetOrderings (G : SimpleGraph V) (I : Finset V) :
    Finset (VertexOrdering V) :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  Finset.univ.filter fun π : VertexOrdering V ↦ ∀ v ∈ I, IsBadVertex G π v

theorem badSetOrderings_def (G : SimpleGraph V) (I : Finset V) :
    badSetOrderings G I =
      let _ := Classical.decEq V
      let _ := Classical.propDecidable
      let _ : Fintype (VertexOrdering V) := Equiv.instFintype
      Finset.univ.filter fun π : VertexOrdering V ↦ ∀ v ∈ I, IsBadVertex G π v := rfl

@[simp]
theorem mem_badSetOrderings {G : SimpleGraph V} {I : Finset V} {π : VertexOrdering V} :
    π ∈ badSetOrderings G I ↔ ∀ v ∈ I, IsBadVertex G π v := by classical simp [badSetOrderings]

theorem mem_badSetOrderings_iff_subset {G : SimpleGraph V} {I : Finset V}
    {π : VertexOrdering V} : π ∈ badSetOrderings G I ↔ I ⊆ badVertices G π := by
  simp only [mem_badSetOrderings, Finset.subset_iff, mem_badVertices]

/-- If $I$ is not an independent set of $G$, no linear ordering can make every vertex of $I$
simultaneously bad, so $B_I = \emptyset$. -/
theorem badSetOrderings_eq_empty_of_not_isIndepSet (G : SimpleGraph V) {I : Finset V}
    (hI : ¬G.IsIndepSet (I : Set V)) : badSetOrderings G I = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun π hπ ↦ hI ((isIndepSet_badVertices G π).mono
    (Finset.coe_subset.mpr (mem_badSetOrderings_iff_subset.mp hπ)))

private theorem sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ I ∈ B.powerset, (-1 : ℚ) ^ I.card = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun J hJ1 hJ2 ↦ by
        rcases Finset.mem_image.mp hJ2 with ⟨K, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hJ1 (Finset.mem_insert_self a K))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
      rw [← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hJ₁ h)), heq,
        Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hJ₂ h))]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hneg : ∑ J ∈ s.powerset, (-1 : ℚ) ^ (insert a J).card =
        -∑ J ∈ s.powerset, (-1 : ℚ) ^ J.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hJ h)),
        pow_succ, mul_neg_one]
    rw [hneg, add_neg_cancel, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.insert_ne_empty a s))]

/-- Inclusion–exclusion expansion for the number $\sigma(G)$ of single-seed connected assembly
sequences. -/
theorem sigma_eq_sum_badSetOrderings (G : SimpleGraph V) :
    (sigma G : ℚ) =
      ∑ I : Finset V, (-1 : ℚ) ^ I.card * ((badSetOrderings G I).card : ℚ) := by
  have hmc : multiComponentCount G 0 =
      let _ := Classical.decEq V; let _ := Classical.propDecidable
      let _ : Fintype (VertexOrdering V) := Equiv.instFintype
      (Finset.univ.filter fun π : VertexOrdering V ↦ (badVertices G π).card = 0).card := rfl
  classical
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  have h0 : (sigma G : ℚ) =
      ∑ π : VertexOrdering V, if badVertices G π = ∅ then (1 : ℚ) else 0 := by
    rw [← multiComponentCount_zero_eq_sigma, hmc, Finset.card_filter, Nat.cast_sum]
    convert Finset.sum_congr rfl fun π _ ↦ ?_; simp [Finset.card_eq_zero]
  rw [h0]
  have hpoint : ∀ π : VertexOrdering V,
      (if badVertices G π = ∅ then (1 : ℚ) else 0) =
        ∑ I : Finset V, (-1 : ℚ) ^ I.card *
          (if π ∈ badSetOrderings G I then (1 : ℚ) else 0) := fun π ↦ by
    rw [← sum_powerset_neg_one_pow_card (badVertices G π)]
    symm; rw [← Finset.sum_subset (Finset.subset_univ (badVertices G π).powerset)]
    · exact Finset.sum_congr rfl fun I hI ↦ by
        simp [mem_badSetOrderings_iff_subset.mpr (Finset.mem_powerset.mp hI)]
    · intro I _ hI
      have hnot : π ∉ badSetOrderings G I := by
        rwa [mem_badSetOrderings_iff_subset, ← Finset.mem_powerset]
      simp [hnot]
  simp_rw [hpoint]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.mul_sum, badSetOrderings_def, Finset.card_filter, Nat.cast_sum]
  congr 1; convert Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases h : ∀ v ∈ I, IsBadVertex G π v <;> simp [h]

end BadSetEvents

/-! ### 2. Induced Sub-Orderings and Uniform Fiber Counts -/

section InducedOrderings

private noncomputable def posFinset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (π : VertexOrdering α) : Finset (Fin (Fintype.card α)) :=
  Finset.univ.filter fun i ↦ π i ∈ S

@[simp]
private theorem mem_posFinset {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} {π : VertexOrdering α} {i : Fin (Fintype.card α)} :
    i ∈ posFinset S π ↔ π i ∈ S := by simp [posFinset]

private theorem card_posFinset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (π : VertexOrdering α) : (posFinset S π).card = S.card :=
  Finset.card_bij (fun i _ ↦ π i) (fun _ hi ↦ mem_posFinset.mp hi)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun x hx ↦ ⟨π.symm x, mem_posFinset.mpr (by simpa using hx), π.apply_symm_apply x⟩)

private noncomputable def restrictOrdering {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (π : VertexOrdering α) : VertexOrdering S :=
  let e : Fin S.card ≃o posFinset S π := (posFinset S π).orderIsoOfFin (card_posFinset S π)
  ((Fin.castOrderIso (Fintype.card_coe S)).toEquiv.trans e.toEquiv).trans
    { toFun := fun i ↦ ⟨π i.1, mem_posFinset.mp i.2⟩
      invFun := fun x ↦ ⟨π.symm x.1, mem_posFinset.mpr (by simp)⟩
      left_inv := fun i ↦ Subtype.ext (π.symm_apply_apply i.1)
      right_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1) }

private theorem restrictOrdering_symm_lt_iff {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (π : VertexOrdering α) (x y : S) :
    (restrictOrdering S π).symm x < (restrictOrdering S π).symm y ↔ π.symm x.1 < π.symm y.1 := by
  dsimp [restrictOrdering]; rw [OrderIso.lt_iff_lt, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]

private def extendPerm {α : Type*} [DecidableEq α] (S : Finset α) (τ : Equiv.Perm S) :
    Equiv.Perm α where
  toFun x := if hx : x ∈ S then (τ ⟨x, hx⟩).1 else x
  invFun x := if hx : x ∈ S then (τ.symm ⟨x, hx⟩).1 else x
  left_inv x := by by_cases hx : x ∈ S <;> simp [hx]
  right_inv x := by by_cases hx : x ∈ S <;> simp [hx]

private theorem extendPerm_of_mem {α : Type*} [DecidableEq α] {S : Finset α}
    (τ : Equiv.Perm S) {x : α} (hx : x ∈ S) : extendPerm S τ x = (τ ⟨x, hx⟩).1 := by
  simp [extendPerm, hx]

private theorem extendPerm_of_notMem {α : Type*} [DecidableEq α] {S : Finset α}
    (τ : Equiv.Perm S) {x : α} (hx : x ∉ S) : extendPerm S τ x = x := by simp [extendPerm, hx]

private theorem extendPerm_mem_iff {α : Type*} [DecidableEq α] (S : Finset α)
    (τ : Equiv.Perm S) (x : α) : extendPerm S τ x ∈ S ↔ x ∈ S := by
  by_cases hx : x ∈ S <;> simp [extendPerm_of_mem, extendPerm_of_notMem, hx]

private theorem restrictOrdering_trans_extendPerm {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (π : VertexOrdering α) (τ : Equiv.Perm S) :
    restrictOrdering S (π.trans (extendPerm S τ)) = (restrictOrdering S π).trans τ := by
  ext j
  have hpos : posFinset S (π.trans (extendPerm S τ)) = posFinset S π := by
    ext i; simp [extendPerm_mem_iff]
  let idx := ((posFinset S π).orderIsoOfFin (card_posFinset S π)).toEquiv
    ((Fin.castOrderIso (Fintype.card_coe S)).toEquiv j)
  have heq_idx :
      (((posFinset S (π.trans (extendPerm S τ))).orderIsoOfFin
        (card_posFinset S (π.trans (extendPerm S τ)))).toEquiv
        ((Fin.castOrderIso (Fintype.card_coe S)).toEquiv j)).1 = idx.1 := by
    generalize_proofs h1 h2; revert h1 h2; rw [hpos]; intro _ _; rfl
  simp only [restrictOrdering, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [heq_idx, extendPerm_of_mem τ (mem_posFinset.mp idx.2)]

private theorem card_filter_restrictOrdering_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {P : Finset (VertexOrdering α)}
    (hP : ∀ π ∈ P, ∀ τ : Equiv.Perm S, π.trans (extendPerm S τ) ∈ P)
    (σ : VertexOrdering S) :
    (decFilter P fun π ↦ restrictOrdering S π = σ).card * S.card ! = P.card := by
  let _ := permFintype S
  have hfiber : ∀ σ' : VertexOrdering S,
      (decFilter P fun π ↦ restrictOrdering S π = σ').card =
        (decFilter P fun π ↦ restrictOrdering S π = σ).card := fun σ' ↦ by
    let τ : Equiv.Perm S := σ.symm.trans σ'
    refine Finset.card_bij (fun π _ ↦ π.trans (extendPerm S τ.symm))
      (fun π hπ ↦ by
        rw [mem_decFilter] at hπ ⊢
        exact ⟨hP π hπ.1 τ.symm, by rw [restrictOrdering_trans_extendPerm, hπ.2]; ext j; simp [τ]⟩)
      (fun _ _ _ _ h ↦ by ext i; exact (extendPerm S τ.symm).injective (Equiv.congr_fun h i))
      (fun π hπ ↦ by
        rw [mem_decFilter] at hπ
        refine ⟨π.trans (extendPerm S τ), mem_decFilter.mpr ⟨hP π hπ.1 τ, ?_⟩, ?_⟩
        · rw [restrictOrdering_trans_extendPerm, hπ.2]; ext j; simp [τ]
        · ext i; change (extendPerm S τ.symm) ((extendPerm S τ) (π i)) = π i
          by_cases hx : π i ∈ S <;> simp [extendPerm_of_mem, extendPerm_of_notMem, hx])
  rw [card_decFilter_eq_sum_fiberwise P Finset.univ (restrictOrdering S)
    (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [hfiber]; rw [Finset.sum_const, Finset.card_univ, card_vertexOrdering S,
    Fintype.card_coe, smul_eq_mul, mul_comm]

private theorem card_decFilter_restrictOrdering_mem {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {P : Finset (VertexOrdering α)}
    (hP : ∀ π ∈ P, ∀ τ : Equiv.Perm S, π.trans (extendPerm S τ) ∈ P)
    (Q : Finset (VertexOrdering S)) :
    (decFilter P fun π ↦ restrictOrdering S π ∈ Q).card * S.card ! = Q.card * P.card := by
  rw [card_decFilter_eq_sum_fiberwise (decFilter P fun π ↦ restrictOrdering S π ∈ Q) Q
    (restrictOrdering S) (fun π hπ ↦ (mem_decFilter.mp hπ).2), Finset.sum_mul]
  have h2 : ∀ σ ∈ Q,
      (decFilter (decFilter P fun π ↦ restrictOrdering S π ∈ Q)
        fun π ↦ restrictOrdering S π = σ).card * S.card ! = P.card := fun σ hσ ↦ by
    have heq : decFilter (decFilter P fun π ↦ restrictOrdering S π ∈ Q)
        (fun π ↦ restrictOrdering S π = σ) = decFilter P fun π ↦ restrictOrdering S π = σ := by
      ext π; simp only [mem_decFilter]
      exact ⟨fun ⟨⟨hp, _⟩, hr⟩ ↦ ⟨hp, hr⟩, fun ⟨hp, hr⟩ ↦ ⟨⟨hp, hr ▸ hσ⟩, hr⟩⟩
    rw [heq]; exact card_filter_restrictOrdering_eq S hP σ
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

private theorem card_filter_apply_zero_eq {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype (VertexOrdering α)] (hα : 0 < Fintype.card α) (x : α) :
    (Finset.univ.filter fun π : VertexOrdering α ↦ π ⟨0, hα⟩ = x).card =
      (Fintype.card α - 1)! := by
  have hfiber : ∀ y : α,
      (Finset.univ.filter fun π : VertexOrdering α ↦ π ⟨0, hα⟩ = y).card =
        (Finset.univ.filter fun π : VertexOrdering α ↦ π ⟨0, hα⟩ = x).card := fun y ↦
    Finset.card_bij (fun π _ ↦ π.trans (Equiv.swap x y))
      (fun π hπ ↦ by rw [Finset.mem_filter] at hπ ⊢; simp [hπ.2])
      (fun _ _ _ _ h ↦ by ext i; exact (Equiv.swap x y).injective (Equiv.congr_fun h i))
      (fun π hπ ↦ by
        rw [Finset.mem_filter] at hπ
        exact ⟨π.trans (Equiv.swap x y), by rw [Finset.mem_filter]; simp [hπ.2], by ext i; simp⟩)
  have htot : (Fintype.card α)! =
      ∑ y ∈ (Finset.univ : Finset α),
        (Finset.univ.filter fun π : VertexOrdering α ↦ π ⟨0, hα⟩ = y).card := by
    rw [← card_vertexOrdering α, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := fun π : VertexOrdering α ↦ π ⟨0, hα⟩)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp_rw [hfiber] at htot
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.mul_factorial_pred hα.ne'] at htot
  exact (Nat.eq_of_mul_eq_mul_left hα htot).symm

private theorem card_filter_apply_zero_notMem {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype (VertexOrdering α)] (hα : 0 < Fintype.card α) (N : Finset α) :
    (Finset.univ.filter fun π : VertexOrdering α ↦ π ⟨0, hα⟩ ∉ N).card =
      (Finset.univ \ N).card * (Fintype.card α - 1)! := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π : VertexOrdering α ↦ π ⟨0, hα⟩)
    (t := Finset.univ \ N) fun π hπ ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hπ
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hπ.2⟩]
  have hterm : ∀ x ∈ Finset.univ \ N,
      ((Finset.univ.filter fun π : VertexOrdering α ↦ π ⟨0, hα⟩ ∉ N).filter
        fun π ↦ π ⟨0, hα⟩ = x).card = (Fintype.card α - 1)! := fun x hx ↦ by
    rw [← card_filter_apply_zero_eq hα x]; congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_sdiff.mp hx).2, h⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

end InducedOrderings

/-! ### 3. Exact Count of $B_I$ and Single-Seed Formula $\sigma(G)$ -/

section SingleSeedFormula

variable {V : Type*} [Fintype V]

private noncomputable def goodRestricted [DecidableEq V] (G : SimpleGraph V) (I : Finset V) :
    Finset (VertexOrdering (G.finsetClosedNeighborFinset I)) :=
  let _ := permFintype (G.finsetClosedNeighborFinset I)
  decFilter Finset.univ fun σ ↦
    ∀ v ∈ I, ∀ u : V, G.Adj v u →
      ∀ (hv : v ∈ G.finsetClosedNeighborFinset I) (hu : u ∈ G.finsetClosedNeighborFinset I),
        σ.symm ⟨v, hv⟩ < σ.symm ⟨u, hu⟩

private theorem mem_goodRestricted [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {σ : VertexOrdering (G.finsetClosedNeighborFinset I)} :
    σ ∈ goodRestricted G I ↔
      ∀ v ∈ I, ∀ u : V, G.Adj v u →
        ∀ (hv : v ∈ G.finsetClosedNeighborFinset I) (hu : u ∈ G.finsetClosedNeighborFinset I),
          σ.symm ⟨v, hv⟩ < σ.symm ⟨u, hu⟩ := by simp [goodRestricted]

private theorem card_goodRestricted_eq [DecidableEq V] (G : SimpleGraph V) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) :
    ((goodRestricted G I).card : ℚ) =
      ((G.finsetClosedNeighborFinset I).card ! : ℚ) * bCoeff G I := by
  induction hcard : I.card using Nat.strong_induction_on generalizing I with
  | ind k ih =>
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · let _ := permFintype (G.finsetClosedNeighborFinset (∅ : Finset V))
      have huniv : goodRestricted G ∅ = Finset.univ := by ext σ; simp [mem_goodRestricted]
      rw [huniv, Finset.card_univ, card_vertexOrdering, Fintype.card_coe,
        G.finsetClosedNeighborFinset_empty, Finset.card_empty, Nat.factorial_zero,
        Nat.cast_one, bCoeff_empty, mul_one]
    · let N : Finset V := G.finsetClosedNeighborFinset I
      have hN_pos : 0 < Fintype.card N := by
        rw [Fintype.card_coe]; exact card_finsetClosedNeighborFinset_pos (G := G) hIne
      have hfirst_mem_I : ∀ σ ∈ goodRestricted G I, (σ ⟨0, hN_pos⟩).1 ∈ I := fun σ hσ ↦ by
        by_contra hnotI
        rcases (G.mem_finsetClosedNeighborFinset I _).mp (σ ⟨0, hN_pos⟩).2 with
          h1 | ⟨v, hv, hadj⟩
        · exact hnotI h1
        · have hlt := (mem_goodRestricted.mp hσ) v hv (σ ⟨0, hN_pos⟩).1 hadj
            (subset_finsetClosedNeighborFinset G I hv) (σ ⟨0, hN_pos⟩).2
          rw [Subtype.coe_eta, σ.symm_apply_apply] at hlt
          exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt)
      have hpart : (goodRestricted G I).card =
          ∑ v ∈ I, ((goodRestricted G I).filter fun σ ↦ (σ ⟨0, hN_pos⟩).1 = v).card :=
        Finset.card_eq_sum_card_fiberwise
          (f := fun σ : VertexOrdering N ↦ (σ ⟨0, hN_pos⟩).1) (t := I) hfirst_mem_I
      have hterm : ∀ v ∈ I,
          (((goodRestricted G I).filter fun σ ↦ (σ ⟨0, hN_pos⟩).1 = v).card : ℚ) =
            ((N.card - 1)! : ℚ) * bCoeff G (I.erase v) := by
        intro v hv
        let I' : Finset V := I.erase v; let N' : Finset V := G.finsetClosedNeighborFinset I'
        have hvN : v ∈ N := subset_finsetClosedNeighborFinset G I hv
        have hN'_sub_N : N' ⊆ N := finsetClosedNeighborFinset_mono G (Finset.erase_subset v I)
        have hv_not_N' : v ∉ N' := fun hvN' ↦ by
          rcases (G.mem_finsetClosedNeighborFinset I' v).mp hvN' with h1 | ⟨w, hw, hadj⟩
          · exact Finset.notMem_erase v I h1
          · exact hI (Finset.mem_of_mem_erase hw) hv (G.ne_of_adj hadj) hadj
        let N'sub : Finset N := N'.subtype (fun x ↦ x ∈ N)
        have hcard_N'sub : N'sub.card = N'.card :=
          Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun x hx ↦ ⟨⟨x, hN'_sub_N hx⟩, Finset.mem_subtype.mpr hx, rfl⟩)
        have hcard_coe : Fintype.card N'sub = Fintype.card N' := by
          rw [Fintype.card_coe, Fintype.card_coe, hcard_N'sub]
        let eN' : N'sub ≃ N' :=
          { toFun := fun x ↦ ⟨x.1.1, Finset.mem_subtype.mp x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, hN'_sub_N x.2⟩, Finset.mem_subtype.mpr x.2⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl }
        let eOrd : VertexOrdering N'sub ≃ VertexOrdering N' :=
          Equiv.equivCongr (Fin.castOrderIso hcard_coe).toEquiv eN'
        let _ := permFintype N
        let _ := permFintype N'sub
        let P₂ : Finset (VertexOrdering N) :=
          Finset.univ.filter fun σ : VertexOrdering N ↦ σ ⟨0, hN_pos⟩ = ⟨v, hvN⟩
        have hP₂_inv : ∀ σ ∈ P₂, ∀ τ : Equiv.Perm N'sub, σ.trans (extendPerm N'sub τ) ∈ P₂ := by
          intro σ hσ τ; rw [Finset.mem_filter] at hσ ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          have hv_not_sub : (⟨v, hvN⟩ : N) ∉ N'sub := by rwa [Finset.mem_subtype]
          change extendPerm N'sub τ (σ ⟨0, hN_pos⟩) = ⟨v, hvN⟩
          rw [hσ.2]; exact extendPerm_of_notMem τ hv_not_sub
        have hP₂_card : P₂.card = (N.card - 1)! := by
          have hP₂_eq : P₂ =
              Finset.univ.filter fun π : VertexOrdering N ↦ π ⟨0, hN_pos⟩ = ⟨v, hvN⟩ := by
            ext π; simp [P₂]
          rw [hP₂_eq, card_filter_apply_zero_eq hN_pos ⟨v, hvN⟩, Fintype.card_coe N]
        let Q' : Finset (VertexOrdering N'sub) := (goodRestricted G I').image eOrd.symm
        have hQ'_card : Q'.card = (goodRestricted G I').card :=
          Finset.card_image_of_injective _ eOrd.symm.injective
        have hfilter_eq :
            ((goodRestricted G I).filter fun σ ↦ (σ ⟨0, hN_pos⟩).1 = v) =
              decFilter P₂ fun σ ↦ restrictOrdering N'sub σ ∈ Q' := by
          ext σ
          have hord_lt : ∀ {w u : V} (hwN' : w ∈ N') (huN' : u ∈ N'),
              (eOrd (restrictOrdering N'sub σ)).symm ⟨w, hwN'⟩ <
                (eOrd (restrictOrdering N'sub σ)).symm ⟨u, huN'⟩ ↔
              σ.symm ⟨w, hN'_sub_N hwN'⟩ < σ.symm ⟨u, hN'_sub_N huN'⟩ := fun {w u} hwN' huN' ↦
            restrictOrdering_symm_lt_iff N'sub σ
              ⟨⟨w, hN'_sub_N hwN'⟩, Finset.mem_subtype.mpr hwN'⟩
              ⟨⟨u, hN'_sub_N huN'⟩, Finset.mem_subtype.mpr huN'⟩
          simp only [Finset.mem_filter, mem_decFilter, P₂, Q', Finset.mem_univ, true_and,
            Finset.mem_image, Equiv.symm_apply_eq]
          constructor
          · rintro ⟨hgood, hfirst⟩; rw [mem_goodRestricted] at hgood
            refine ⟨Subtype.ext hfirst, eOrd (restrictOrdering N'sub σ), ?_, rfl⟩
            rw [mem_goodRestricted]
            exact fun w hw u hadj hwN' huN' ↦ (hord_lt hwN' huN').mpr
              (hgood w (Finset.mem_of_mem_erase hw) u hadj (hN'_sub_N hwN') (hN'_sub_N huN'))
          · rintro ⟨h0, _, hgood', rfl⟩; rw [mem_goodRestricted] at hgood' ⊢
            refine ⟨fun w hw u hadj hwN huN ↦ ?_, congrArg Subtype.val h0⟩
            by_cases hwv : w = v
            · subst hwv
              have hne : (⟨u, huN⟩ : N) ≠ ⟨w, hwN⟩ :=
                fun h ↦ G.ne_of_adj hadj.symm (congrArg Subtype.val h)
              have hu_pos : 0 < (σ.symm ⟨u, huN⟩ : ℕ) := by
                by_contra hzero; rw [not_lt, Nat.le_zero] at hzero
                apply hne; calc
                  (⟨u, huN⟩ : N) = σ (σ.symm ⟨u, huN⟩) := (σ.apply_symm_apply _).symm
                  _ = σ ⟨0, hN_pos⟩ := congrArg σ (Fin.ext hzero)
                  _ = ⟨w, hwN⟩ := h0
              have hw_zero : σ.symm ⟨w, hwN⟩ = ⟨0, hN_pos⟩ := by rw [← h0, σ.symm_apply_apply]
              rw [hw_zero]; exact Fin.lt_def.mpr hu_pos
            · have hwI' : w ∈ I' := Finset.mem_erase.mpr ⟨hwv, hw⟩
              have hwN' : w ∈ N' := subset_finsetClosedNeighborFinset G I' hwI'
              have huN' : u ∈ N' :=
                (G.mem_finsetClosedNeighborFinset I' u).mpr (Or.inr ⟨w, hwI', hadj⟩)
              exact (hord_lt hwN' huN').mp (hgood' w hwI' u hadj hwN' huN')
        have hfib_sum := card_decFilter_restrictOrdering_mem N'sub hP₂_inv Q'
        rw [hcard_N'sub, hQ'_card, hP₂_card] at hfib_sum; rw [hfilter_eq]
        have hih := ih I'.card (hcard ▸ Finset.card_erase_lt_of_mem hv) I'
          (hI.mono (Finset.coe_subset.mpr (Finset.erase_subset v I))) rfl
        change ((goodRestricted G I').card : ℚ) = (N'.card ! : ℚ) * bCoeff G I' at hih
        have hcast :
            ((decFilter P₂ fun σ ↦ restrictOrdering N'sub σ ∈ Q').card : ℚ) * (N'.card ! : ℚ) =
              ((goodRestricted G I').card : ℚ) * ((N.card - 1)! : ℚ) := by exact_mod_cast hfib_sum
        have hN'_ne : (N'.card ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hih] at hcast
        rw [← mul_div_cancel_right₀
          ((decFilter P₂ fun σ ↦ restrictOrdering N'sub σ ∈ Q').card : ℚ) hN'_ne, hcast]
        field_simp [hN'_ne]; rfl
      rw [hpart, Nat.cast_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        bCoeff_eq_of_nonempty G hIne]
      have hN_ne : (N.card : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_finsetClosedNeighborFinset_pos (G := G) hIne).ne'
      have hfac : (N.card ! : ℚ) = (N.card : ℚ) * ((N.card - 1)! : ℚ) := by
        exact_mod_cast (Nat.mul_factorial_pred
          (card_finsetClosedNeighborFinset_pos (G := G) hIne).ne').symm
      change ((N.card - 1)! : ℚ) * ∑ i ∈ I, bCoeff G (I.erase i) =
        (N.card ! : ℚ) * ((1 / (N.card : ℚ)) * ∑ v ∈ I, bCoeff G (I.erase v))
      rw [hfac]; field_simp [hN_ne]

private theorem card_filter_restrict_goodRestricted {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) {I : Finset α} (hI : H.IsIndepSet (I : Set α))
    {P : Finset (VertexOrdering α)}
    (hP : ∀ π ∈ P, ∀ τ : Equiv.Perm (H.finsetClosedNeighborFinset I),
      π.trans (extendPerm _ τ) ∈ P) :
    ((decFilter P fun π ↦
      restrictOrdering (H.finsetClosedNeighborFinset I) π ∈ goodRestricted H I).card : ℚ) =
      (P.card : ℚ) * bCoeff H I := by
  let N : Finset α := H.finsetClosedNeighborFinset I
  have hcast :
      ((decFilter P fun π ↦ restrictOrdering N π ∈ goodRestricted H I).card : ℚ) *
        (N.card ! : ℚ) = ((goodRestricted H I).card : ℚ) * (P.card : ℚ) := by
    exact_mod_cast card_decFilter_restrictOrdering_mem N hP (goodRestricted H I)
  have hN_ne : (N.card ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hgood := card_goodRestricted_eq H I hI
  change ((goodRestricted H I).card : ℚ) = (N.card ! : ℚ) * bCoeff H I at hgood
  rw [hgood] at hcast
  rw [← mul_div_cancel_right₀
    ((decFilter P fun π ↦ restrictOrdering N π ∈ goodRestricted H I).card : ℚ) hN_ne, hcast]
  field_simp [hN_ne]

/-- Exact cardinality of the bad-vertex event $B_I$ for an independent set $I$ of a nonempty
graph: $|B_I| = (|V| - 1)!\,a(I)\,b(I)$. -/
theorem card_badSetOrderings_eq [Nonempty V] (G : SimpleGraph V) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    ((badSetOrderings G I).card : ℚ) =
      ((Fintype.card V - 1)! : ℚ) * (aCoeff G I : ℚ) * bCoeff G I := by
  let _ := Classical.decEq V; let _ := permFintype V
  have hV : 0 < Fintype.card V := Fintype.card_pos
  let N : Finset V := G.finsetClosedNeighborFinset I
  let P₁ : Finset (VertexOrdering V) :=
    Finset.univ.filter fun π : VertexOrdering V ↦ π ⟨0, hV⟩ ∉ N
  have hP₁_inv : ∀ π ∈ P₁, ∀ τ : Equiv.Perm N, π.trans (extendPerm N τ) ∈ P₁ := by
    intro π hπ τ; rw [Finset.mem_filter] at hπ ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    change extendPerm N τ (π ⟨0, hV⟩) ∉ N; rw [extendPerm_mem_iff]; exact hπ.2
  have hbad_eq :
      badSetOrderings G I = decFilter P₁ fun π ↦ restrictOrdering N π ∈ goodRestricted G I := by
    ext π
    simp only [mem_badSetOrderings, mem_decFilter, Finset.mem_filter, P₁, Finset.mem_univ, true_and]
    change (∀ v ∈ I, 0 < (π.symm v : ℕ) ∧ ∀ u : V, G.Adj v u → π.symm v < π.symm u) ↔ _
    constructor
    · intro hbad; refine ⟨fun h0N ↦ ?_, ?_⟩
      · rcases (G.mem_finsetClosedNeighborFinset I _).mp h0N with h0I | ⟨v, hvI, hadj⟩
        · have hpos := (hbad (π ⟨0, hV⟩) h0I).1; simp at hpos
        · have hlt := (hbad v hvI).2 (π ⟨0, hV⟩) hadj; simp at hlt
      · rw [mem_goodRestricted]
        exact fun v hv u hadj _ _ ↦ by rw [restrictOrdering_symm_lt_iff]; exact (hbad v hv).2 u hadj
    · rintro ⟨h0notN, hgood⟩ v hv; rw [mem_goodRestricted] at hgood
      have hvN : v ∈ N := subset_finsetClosedNeighborFinset G I hv
      refine ⟨?_, fun u hadj ↦ ?_⟩
      · by_contra hzero; rw [not_lt, Nat.le_zero] at hzero
        have hv0 : v = π ⟨0, hV⟩ := by simpa using congrArg π (Fin.ext hzero : π.symm v = ⟨0, hV⟩)
        exact h0notN (hv0 ▸ hvN)
      · have huN : u ∈ N := (G.mem_finsetClosedNeighborFinset I u).mpr (Or.inr ⟨v, hv, hadj⟩)
        rw [← restrictOrdering_symm_lt_iff N π ⟨v, hvN⟩ ⟨u, huN⟩]
        exact hgood v hv u hadj hvN huN
  have hP₁_card : (P₁.card : ℚ) = (aCoeff G I : ℚ) * ((Fintype.card V - 1)! : ℚ) := by
    exact_mod_cast (by rw [aCoeff_eq_card_sdiff]; exact card_filter_apply_zero_notMem hV N)
  rw [hbad_eq, card_filter_restrict_goodRestricted G hI hP₁_inv, hP₁_card]; ring

/-- Closed-form formula for the number $\sigma(G)$ of single-seed connected assembly sequences
of a nonempty graph $G$. -/
theorem sigma_eq_sum_indepSet [Nonempty V] (G : SimpleGraph V) :
    (sigma G : ℚ) = ((Fintype.card V)! : ℚ) *
      ∑ I ∈ G.indepFinsets,
        (-1 : ℚ) ^ I.card * (((aCoeff G I : ℚ) / (Fintype.card V : ℚ)) * bCoeff G I) := by
  rw [sigma_eq_sum_badSetOrderings G,
    ← Finset.sum_subset (Finset.subset_univ G.indepFinsets), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [card_badSetOrderings_eq G ((G.mem_indepFinsets I).mp hI)]
    have hV_ne : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hfac : ((Fintype.card V)! : ℚ) =
        (Fintype.card V : ℚ) * ((Fintype.card V - 1)! : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred Fintype.card_pos.ne').symm
    rw [hfac]; field_simp [hV_ne]
  · intro I _ hI
    rw [G.mem_indepFinsets] at hI; rw [badSetOrderings_eq_empty_of_not_isIndepSet G hI]; simp

end SingleSeedFormula

/-! ### 4. Multi-Seed Connected Assembly Formula $\tau(G, S)$ -/

section MultiSeedFormula

variable {V : Type*} [Fintype V]

private def IsBadOrFirst {α : Type*} [Fintype α] (H : SimpleGraph α)
    (π : VertexOrdering α) (x : α) : Prop :=
  ∀ y : α, H.Adj x y → π.symm x < π.symm y

private noncomputable def badOrFirstOrderings {α : Type*} [Fintype α] (H : SimpleGraph α)
    (I : Finset α) : Finset (VertexOrdering α) :=
  let _ := permFintype α
  decFilter Finset.univ fun π ↦ ∀ x ∈ I, IsBadOrFirst H π x

@[simp]
private theorem mem_badOrFirstOrderings {α : Type*} [Fintype α] {H : SimpleGraph α}
    {I : Finset α} {π : VertexOrdering α} :
    π ∈ badOrFirstOrderings H I ↔ ∀ x ∈ I, IsBadOrFirst H π x := by simp [badOrFirstOrderings]

private theorem badOrFirstOrderings_eq_empty_of_not_isIndepSet {α : Type*} [Fintype α]
    (H : SimpleGraph α) {I : Finset α} (hI : ¬H.IsIndepSet (I : Set α)) :
    badOrFirstOrderings H I = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun π hπ ↦ hI fun x hx y hy _ hadj ↦
    lt_asymm ((mem_badOrFirstOrderings.mp hπ x hx) y hadj)
      ((mem_badOrFirstOrderings.mp hπ y hy) x hadj.symm)

private theorem card_badOrFirstOrderings_eq {α : Type*} [Fintype α]
    (H : SimpleGraph α) {I : Finset α} (hI : H.IsIndepSet (I : Set α)) :
    ((badOrFirstOrderings H I).card : ℚ) = ((Fintype.card α)! : ℚ) * bCoeff H I := by
  let _ := Classical.decEq α; let _ := permFintype α
  let N : Finset α := H.finsetClosedNeighborFinset I
  have heq :
      badOrFirstOrderings H I =
        decFilter Finset.univ fun π : VertexOrdering α ↦
          restrictOrdering N π ∈ goodRestricted H I := by
    ext π
    simp only [mem_badOrFirstOrderings, mem_decFilter, Finset.mem_univ, true_and, IsBadOrFirst]
    constructor
    · intro hbad; rw [mem_goodRestricted]
      exact fun x hx y hadj _ _ ↦ by rw [restrictOrdering_symm_lt_iff]; exact hbad x hx y hadj
    · intro hgood x hx y hadj; rw [mem_goodRestricted] at hgood
      have hxN : x ∈ N := subset_finsetClosedNeighborFinset H I hx
      have hyN : y ∈ N := (H.mem_finsetClosedNeighborFinset I y).mpr (Or.inr ⟨x, hx, hadj⟩)
      rw [← restrictOrdering_symm_lt_iff N π ⟨x, hxN⟩ ⟨y, hyN⟩]
      exact hgood x hx y hadj hxN hyN
  rw [heq, card_filter_restrict_goodRestricted H hI (fun _ _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, card_vertexOrdering α]

private theorem card_no_badOrFirst_eq {α : Type*} [Fintype α]
    (H : SimpleGraph α) (W : Finset α) :
    let _ := permFintype α
    ((decFilter Finset.univ fun π : VertexOrdering α ↦ ∀ x ∈ W, ¬IsBadOrFirst H π x).card : ℚ) =
      ((Fintype.card α)! : ℚ) *
        ∑ I ∈ decFilter H.indepFinsets (fun I ↦ I ⊆ W), (-1 : ℚ) ^ I.card * bCoeff H I := by
  dsimp only
  classical
  let _ := permFintype α
  have hpoint : ∀ π : VertexOrdering α,
      (if ∀ x ∈ W, ¬IsBadOrFirst H π x then (1 : ℚ) else 0) =
        ∑ I ∈ W.powerset, (-1 : ℚ) ^ I.card *
          (if π ∈ badOrFirstOrderings H I then (1 : ℚ) else 0) := fun π ↦ by
    let B : Finset α := decFilter W (IsBadOrFirst H π)
    have hB : B = ∅ ↔ ∀ x ∈ W, ¬IsBadOrFirst H π x := by
      simp [B, Finset.eq_empty_iff_forall_notMem]
    have hif : (if B = ∅ then (1 : ℚ) else 0) =
        if ∀ x ∈ W, ¬IsBadOrFirst H π x then 1 else 0 := by
      by_cases h : ∀ x ∈ W, ¬IsBadOrFirst H π x <;> simp [hB, h]
    rw [← hif, ← sum_powerset_neg_one_pow_card B]
    symm; rw [← Finset.sum_subset (Finset.powerset_mono.mpr fun x hx ↦ (mem_decFilter.mp hx).1)]
    · refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hmem : π ∈ badOrFirstOrderings H I :=
        mem_badOrFirstOrderings.mpr fun x hx ↦ (mem_decFilter.mp (Finset.mem_powerset.mp hI hx)).2
      simp [hmem]
    · intro I hIW hIB
      have hnot : π ∉ badOrFirstOrderings H I := fun hmem ↦ hIB <|
        Finset.mem_powerset.mpr fun x hx ↦
          mem_decFilter.mpr ⟨Finset.mem_powerset.mp hIW hx, mem_badOrFirstOrderings.mp hmem x hx⟩
      simp [hnot]
  have hcard_eq :
      ((decFilter Finset.univ fun π : VertexOrdering α ↦ ∀ x ∈ W, ¬IsBadOrFirst H π x).card : ℚ) =
        ∑ π : VertexOrdering α, if ∀ x ∈ W, ¬IsBadOrFirst H π x then (1 : ℚ) else 0 := by
    have hfeq : (decFilter Finset.univ fun π : VertexOrdering α ↦ ∀ x ∈ W, ¬IsBadOrFirst H π x) =
        Finset.univ.filter fun π : VertexOrdering α ↦ ∀ x ∈ W, ¬IsBadOrFirst H π x := by ext π; simp
    rw [hfeq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_; split_ifs <;> simp
  rw [hcard_eq]; simp_rw [hpoint]; rw [Finset.sum_comm]
  have hswap :
      ∑ I ∈ W.powerset, ∑ π : VertexOrdering α,
        (-1 : ℚ) ^ I.card * (if π ∈ badOrFirstOrderings H I then (1 : ℚ) else 0) =
      ∑ I ∈ W.powerset, (-1 : ℚ) ^ I.card * ((badOrFirstOrderings H I).card : ℚ) := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    have hfeq : badOrFirstOrderings H I =
        Finset.univ.filter fun π : VertexOrdering α ↦ ∀ x ∈ I, IsBadOrFirst H π x := by ext π; simp
    rw [hfeq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_; by_cases h : ∀ x ∈ I, IsBadOrFirst H π x <;> simp [h]
  rw [hswap]
  have hpow_eq : W.powerset.filter (fun I : Finset α ↦ H.IsIndepSet (I : Set α)) =
      decFilter H.indepFinsets (fun I ↦ I ⊆ W) := by ext I; simp [Finset.mem_powerset, and_comm]
  rw [← Finset.sum_filter_of_ne (p := fun I : Finset α ↦ H.IsIndepSet (I : Set α))]
  · rw [hpow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [card_badOrFirstOrderings_eq H ((H.mem_indepFinsets I).mp (mem_decFilter.mp hI).1)]; ring
  · intro I _ hne; by_contra hnotI; apply hne
    rw [badOrFirstOrderings_eq_empty_of_not_isIndepSet H hnotI]; simp

private noncomputable def joinOrdering {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    [Fintype (Sᶜ : Set α)] (hcard_sum : S.card + Fintype.card (Sᶜ : Set α) = Fintype.card α)
    (π_S : VertexOrdering S) (π_H : VertexOrdering (Sᶜ : Set α)) : VertexOrdering α :=
  ((finCongr hcard_sum).symm.trans finSumFinEquiv.symm).trans
    ((Equiv.sumCongr ((Fin.castOrderIso (Fintype.card_coe S).symm).toEquiv.trans π_S) π_H).trans
      (Equiv.Set.sumCompl (S : Set α)))

private theorem joinOrdering_lt {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    [Fintype (Sᶜ : Set α)] {hcard_sum : S.card + Fintype.card (Sᶜ : Set α) = Fintype.card α}
    (π_S : VertexOrdering S) (π_H : VertexOrdering (Sᶜ : Set α))
    (i : Fin (Fintype.card α)) (hi : (i : ℕ) < S.card) :
    joinOrdering S hcard_sum π_S π_H i = (π_S ⟨i.1, (Fintype.card_coe S).symm ▸ hi⟩).1 := by
  have hsum : finSumFinEquiv.symm ((finCongr hcard_sum).symm i) = Sum.inl ⟨i.1, hi⟩ :=
    finSumFinEquiv.injective (by ext; simp)
  simp only [joinOrdering, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl]; rfl

private theorem joinOrdering_ge_idx {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    [Fintype (Sᶜ : Set α)] {hcard_sum : S.card + Fintype.card (Sᶜ : Set α) = Fintype.card α}
    (π_S : VertexOrdering S) (π_H : VertexOrdering (Sᶜ : Set α))
    (i : Fin (Fintype.card α)) (hi : ¬(i : ℕ) < S.card) :
    joinOrdering S hcard_sum π_S π_H i = (π_H ⟨i.1 - S.card, by have := i.2; omega⟩).1 := by
  have hsum : finSumFinEquiv.symm ((finCongr hcard_sum).symm i) =
      Sum.inr ⟨i.1 - S.card, by have := i.2; omega⟩ :=
    finSumFinEquiv.injective (by ext; simp [Nat.add_sub_of_le (not_lt.mp hi)])
  simp only [joinOrdering, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inr]; rfl

private theorem joinOrdering_ge {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    [Fintype (Sᶜ : Set α)] {hcard_sum : S.card + Fintype.card (Sᶜ : Set α) = Fintype.card α}
    (π_S : VertexOrdering S) (π_H : VertexOrdering (Sᶜ : Set α)) (y : (Sᶜ : Set α)) :
    ((joinOrdering S hcard_sum π_S π_H).symm y.1 : ℕ) = S.card + (π_H.symm y : ℕ) := by
  have hsymm_eq : (joinOrdering S hcard_sum π_S π_H).symm y.1 =
      (finCongr hcard_sum) (finSumFinEquiv (Sum.inr (π_H.symm y))) :=
    (joinOrdering S hcard_sum π_S π_H).injective (by
      rw [Equiv.apply_symm_apply]; simp [joinOrdering]; rfl)
  rw [hsymm_eq]; simp

private theorem joinOrdering_injective {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    [Fintype (Sᶜ : Set α)] {hcard_sum : S.card + Fintype.card (Sᶜ : Set α) = Fintype.card α} :
    Function.Injective
      (fun q : VertexOrdering S × VertexOrdering (Sᶜ : Set α) ↦
        joinOrdering S hcard_sum q.1 q.2) := by
  rintro ⟨π_S₁, π_H₁⟩ ⟨π_S₂, π_H₂⟩ heq
  have heq' :
      Equiv.sumCongr ((Fin.castOrderIso (Fintype.card_coe S).symm).toEquiv.trans π_S₁) π_H₁ =
      Equiv.sumCongr ((Fin.castOrderIso (Fintype.card_coe S).symm).toEquiv.trans π_S₂) π_H₂ := by
    ext z; rcases z with z | z
    · have h := Equiv.congr_fun heq ((finCongr hcard_sum) (finSumFinEquiv (Sum.inl z)))
      simp only [joinOrdering, Equiv.trans_apply, Equiv.symm_apply_apply] at h
      exact (Equiv.Set.sumCompl (S : Set α)).injective h
    · have h := Equiv.congr_fun heq ((finCongr hcard_sum) (finSumFinEquiv (Sum.inr z)))
      simp only [joinOrdering, Equiv.trans_apply, Equiv.symm_apply_apply] at h
      exact (Equiv.Set.sumCompl (S : Set α)).injective h
  ext j
  · have h := Equiv.congr_fun heq'
      (Sum.inl ((Fin.castOrderIso (Fintype.card_coe S).symm).toEquiv.symm j))
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact congrArg Subtype.val (Sum.inl.inj h)
  · have h := Equiv.congr_fun heq' (Sum.inr j)
    simp only [Equiv.sumCongr_apply, Sum.map_inr] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

private theorem tau_eq_card_prod (G : SimpleGraph V) (S : Finset V) :
    let _ := Classical.decEq V; let _ := permFintype (Sᶜ : Set V)
    let H : SimpleGraph (Sᶜ : Set V) := G.induce (Sᶜ : Set V)
    let W : Finset (Sᶜ : Set V) :=
      (Finset.univ \ G.finsetClosedNeighborFinset S).subtype (fun v ↦ v ∉ S)
    tau G S = S.card ! *
      (decFilter Finset.univ fun π_H : VertexOrdering (Sᶜ : Set V) ↦
        ∀ x ∈ W, ¬IsBadOrFirst H π_H x).card := by
  have htau_def : tau G S =
      let _ := Classical.decEq V; let _ := Classical.propDecidable
      let _ : Fintype (VertexOrdering V) := Equiv.instFintype
      (Finset.univ.filter (IsMultiSeedConnected G S)).card := rfl
  let _ := Classical.decEq V; let _ := permFintype V; let _ := permFintype S
  let _ := permFintype (Sᶜ : Set V)
  let H : SimpleGraph (Sᶜ : Set V) := G.induce (Sᶜ : Set V)
  let W : Finset (Sᶜ : Set V) :=
    (Finset.univ \ G.finsetClosedNeighborFinset S).subtype (fun v ↦ v ∉ S)
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hcard_compl : Fintype.card (Sᶜ : Set V) = Fintype.card V - S.card := by
    rw [Fintype.card_compl_set]; exact congrArg (Fintype.card V - ·) (Fintype.card_coe S)
  have hcard_sum : S.card + Fintype.card (Sᶜ : Set V) = Fintype.card V := by omega
  have hpref_eq : ∀ (π : VertexOrdering V),
      (∀ i : Fin (Fintype.card V), (i : ℕ) < S.card → π i ∈ S) → prefixSet π S.card = S :=
    fun π hf ↦ Finset.eq_of_subset_of_card_le
      (fun v hv ↦ by rw [mem_prefixSet] at hv; simpa using hf (π.symm v) hv)
      (card_prefixSet_of_le π hS_le).ge
  have hcond : ∀ (π_S : VertexOrdering S) (π_H : VertexOrdering (Sᶜ : Set V)),
      IsMultiSeedConnected G S (joinOrdering S hcard_sum π_S π_H) ↔
        ∀ x ∈ W, ¬IsBadOrFirst H π_H x := by
    intro π_S π_H
    let π := joinOrdering S hcard_sum π_S π_H
    have hπ_def : π = joinOrdering S hcard_sum π_S π_H := rfl
    have hfirst : ∀ i : Fin (Fintype.card V), (i : ℕ) < S.card → π i ∈ S := fun i hi ↦ by
      rw [hπ_def, joinOrdering_lt S π_S π_H i hi]; exact (π_S _).2
    have hlt_S : ∀ x : S, (π.symm x.1 : ℕ) < S.card := fun x ↦
      mem_prefixSet.mp (by rw [hpref_eq π hfirst]; exact x.2)
    constructor
    · intro hconn x hxW hbad
      have hx_not_N : x.1 ∉ G.finsetClosedNeighborFinset S :=
        (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hxW)).2
      have hx_ge : S.card ≤ (π.symm x.1 : ℕ) := by
        rw [hπ_def, joinOrdering_ge S π_S π_H x]; exact Nat.le_add_right _ _
      obtain ⟨u, hadj, hult⟩ := hconn.2 (π.symm x.1) hx_ge; rw [π.apply_symm_apply] at hadj
      by_cases huS : u ∈ S
      · exact hx_not_N ((G.mem_finsetClosedNeighborFinset S x.1).mpr (Or.inr ⟨u, huS, hadj.symm⟩))
      · have hlt_H : (π_H.symm x : ℕ) < (π_H.symm ⟨u, huS⟩ : ℕ) :=
          Fin.lt_def.mp (hbad ⟨u, huS⟩ hadj)
        have hult_nat : (π.symm (⟨u, huS⟩ : (Sᶜ : Set V)).1 : ℕ) < (π.symm x.1 : ℕ) :=
          Fin.lt_def.mp hult
        rw [hπ_def, joinOrdering_ge S π_S π_H x, joinOrdering_ge S π_S π_H ⟨u, huS⟩] at hult_nat
        omega
    · intro hnoBad; refine ⟨hfirst, fun i hi ↦ ?_⟩
      have hpi_notS : π i ∉ S := fun hmS ↦ by have hlt := hlt_S ⟨π i, hmS⟩; simp at hlt; omega
      let x : (Sᶜ : Set V) := ⟨π i, hpi_notS⟩
      by_cases hxN : x.1 ∈ G.finsetClosedNeighborFinset S
      · rcases (G.mem_finsetClosedNeighborFinset S x.1).mp hxN with h1 | ⟨u, huS, hadj⟩
        · exact absurd h1 hpi_notS
        · exact ⟨u, hadj.symm, Fin.lt_def.mpr (lt_of_lt_of_le (hlt_S ⟨u, huS⟩) hi)⟩
      · have hnot_bad :=
          hnoBad x (Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxN⟩))
        dsimp only [IsBadOrFirst] at hnot_bad; push Not at hnot_bad
        obtain ⟨y, hadj, hle⟩ := hnot_bad
        have hle_nat : (π_H.symm y : ℕ) ≤ (π_H.symm x : ℕ) := Fin.le_def.mp hle
        have hx_idx : (π.symm x.1 : ℕ) = (i : ℕ) := by simp [x]
        have hidx_ne : (π.symm y.1 : ℕ) ≠ (i : ℕ) := fun heq ↦ hadj.ne' <| Subtype.ext <| by
          simpa using congrArg π (Fin.ext heq : π.symm y.1 = i)
        have hy_ge : (π.symm y.1 : ℕ) = S.card + (π_H.symm y : ℕ) := by
          rw [hπ_def, joinOrdering_ge S π_S π_H y]
        have hx_ge : (i : ℕ) = S.card + (π_H.symm x : ℕ) := by
          rw [← hx_idx, hπ_def, joinOrdering_ge S π_S π_H x]
        exact ⟨y.1, hadj, Fin.lt_def.mpr (lt_of_le_of_ne (by linarith) hidx_ne)⟩
  have hbij :
      ((Finset.univ : Finset (VertexOrdering S)) ×ˢ
        (decFilter Finset.univ fun π_H : VertexOrdering (Sᶜ : Set V) ↦
          ∀ x ∈ W, ¬IsBadOrFirst H π_H x)).card =
      (decFilter Finset.univ (IsMultiSeedConnected G S)).card := by
    refine Finset.card_bij (fun q _ ↦ joinOrdering S hcard_sum q.1 q.2)
      (fun q hq ↦ by
        rw [Finset.mem_product, mem_decFilter] at hq
        exact mem_decFilter.mpr ⟨Finset.mem_univ _, (hcond q.1 q.2).mpr hq.2.2⟩)
      (fun _ _ _ _ h ↦ joinOrdering_injective S h) fun π hπ ↦ ?_
    have hconn : IsMultiSeedConnected G S π := (mem_decFilter.mp hπ).2
    have hpref := hpref_eq π hconn.1
    have hlt_S : ∀ x : S, (π.symm x.1 : ℕ) < S.card := fun x ↦
      mem_prefixSet.mp (by rw [hpref]; exact x.2)
    have hge_compl : ∀ y : (Sᶜ : Set V), S.card ≤ (π.symm y.1 : ℕ) := fun y ↦ by
      by_contra hlt; rw [not_le] at hlt
      have hy_mem : y.1 ∈ prefixSet π S.card := mem_prefixSet.mpr hlt
      rw [hpref] at hy_mem; exact y.2 hy_mem
    let fS : Fin S.card ≃ S :=
      { toFun := fun j ↦ ⟨π ⟨j.1, lt_of_lt_of_le j.2 hS_le⟩, hconn.1 _ j.2⟩
        invFun := fun x ↦ ⟨(π.symm x.1 : ℕ), hlt_S x⟩
        left_inv := fun _ ↦ Fin.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) }
    let π_S : VertexOrdering S := (Fin.castOrderIso (Fintype.card_coe S)).toEquiv.trans fS
    let π_H : VertexOrdering (Sᶜ : Set V) :=
      { toFun := fun j ↦ ⟨π ⟨S.card + j.1, by have := j.2; omega⟩, fun hmS ↦ by
          have hlt := hlt_S ⟨_, hmS⟩; simp at hlt⟩
        invFun := fun y ↦
          have hlt := (π.symm y.1).isLt; have hge := hge_compl y
          ⟨(π.symm y.1 : ℕ) - S.card, by omega⟩
        left_inv := fun _ ↦ Fin.ext (by simp)
        right_inv := fun y ↦ Subtype.ext (by
          have hge := hge_compl y; have hlt := (π.symm y.1).isLt
          have hidx : (⟨S.card + ((π.symm y.1 : ℕ) - S.card), by omega⟩ :
              Fin (Fintype.card V)) = π.symm y.1 := Fin.ext (Nat.add_sub_of_le hge)
          change π ⟨S.card + ((π.symm y.1 : ℕ) - S.card), _⟩ = y.1
          rw [hidx, π.apply_symm_apply]) }
    have hjoin_eq : joinOrdering S hcard_sum π_S π_H = π := by
      ext i; by_cases hi : (i : ℕ) < S.card
      · rw [joinOrdering_lt S π_S π_H i hi]; rfl
      · rw [joinOrdering_ge_idx S π_S π_H i hi]; dsimp [π_H]; congr 1; ext
        exact Nat.add_sub_of_le (not_lt.mp hi)
    refine ⟨(π_S, π_H), ?_, hjoin_eq⟩; rw [Finset.mem_product, mem_decFilter]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _,
      (hcond π_S π_H).mp (by rw [hjoin_eq]; exact hconn)⟩
  have htau_eq : tau G S = (decFilter Finset.univ (IsMultiSeedConnected G S)).card := by
    rw [htau_def]
    refine Finset.card_bij (fun π _ ↦ π) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun π hπ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      exact mem_decFilter.mpr ⟨Finset.mem_univ _, hπ⟩
    · obtain ⟨_, hc⟩ := mem_decFilter.mp hπ
      exact ⟨π, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hc, rfl⟩
  rw [htau_eq, ← hbij, Finset.card_product, Finset.card_univ, card_vertexOrdering S,
    Fintype.card_coe]

/-- Multi-seed connected assembly formula for $\tau(G, S)$ starting from a nonempty independent
seed set $S \subseteq V$, where $H = G - S$ and $W = V \setminus N_G[S]$. -/
theorem tau_eq_sum_indepSet [DecidableEq V] (G : SimpleGraph V) {S : Finset V}
    (_hS : G.IsIndepSet (S : Set V)) (_hSne : S.Nonempty) :
    let H : SimpleGraph (Sᶜ : Set V) := G.induce (Sᶜ : Set V)
    let W : Finset (Sᶜ : Set V) :=
      (Finset.univ \ G.finsetClosedNeighborFinset S).subtype (fun v ↦ v ∉ S)
    (tau G S : ℚ) = (S.card ! * (Fintype.card V - S.card)! : ℚ) *
      ∑ I ∈ H.indepFinsets.filter (fun I ↦ I ⊆ W), (-1 : ℚ) ^ I.card * bCoeff H I := by
  dsimp only; let _ := permFintype (Sᶜ : Set V)
  let H : SimpleGraph (Sᶜ : Set V) := G.induce (Sᶜ : Set V)
  let W : Finset (Sᶜ : Set V) :=
    (Finset.univ \ G.finsetClosedNeighborFinset S).subtype (fun v ↦ v ∉ S)
  have hcard_compl : Fintype.card (Sᶜ : Set V) = Fintype.card V - S.card := by
    rw [Fintype.card_compl_set]; exact congrArg (Fintype.card V - ·) (Fintype.card_coe S)
  have htau := tau_eq_card_prod G S
  rw [Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›] at htau
  have hcast :
      (tau G S : ℚ) = (S.card ! : ℚ) *
        ((decFilter Finset.univ fun π_H : VertexOrdering (Sᶜ : Set V) ↦
          ∀ x ∈ W, ¬IsBadOrFirst H π_H x).card : ℚ) := by exact_mod_cast htau
  have hno := card_no_badOrFirst_eq H W
  have hfilt_eq : decFilter H.indepFinsets (fun I ↦ I ⊆ W) =
      H.indepFinsets.filter (fun I ↦ I ⊆ W) := by classical ext I; simp
  rw [hfilt_eq] at hno; rw [hcast, hno, hcard_compl, mul_assoc]

end MultiSeedFormula

end Papers.arxiv_2607_11923
