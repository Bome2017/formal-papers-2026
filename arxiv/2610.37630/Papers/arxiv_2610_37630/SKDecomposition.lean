module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Augmented Graphs and Path/Cycle Decomposition for the SK Model

Formalization under standard Lean axioms of Section 4.2 (`\label{subsec:sk-evaluation}`, L860–981)
and L1183 of Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields
via Cluster Expansion"* (`arXiv:2610.37630v1`):

- **Augmented edges & degrees**: `AugEdge`, `mkAugEdge`, `augUsedVertices`, `augDegree`,
  `embedOrigEdge`, `auxAugEdge`, `restrictOrigEdges`, and `origEdgeCount`.
- **Augmented SK graph & bijection**: `augmentSKGraph`, `augEdgeWeight`, `augPairWeight`,
  `prod_augEdgeWeight_augmentSKGraph`, `augDegree_augmentSKGraph_succ`,
  `even_augDegree_augmentSKGraph`, `mem_branchingVertices_iff_four_le_augDegree`,
  `augDegree_outside_eq_two`, and `augmentSKGraph_restrictOrigEdges_of_even`.
- **Pieces & Lemma 4.3**: `enlargedSet`, `outsideSet`,
  `pathWalkEdges`, `cycleWalkEdges`, `pathPieces`, `cyclePieces`, `IsDirectEdgePiece`,
  `existsUnique_piece_decomposition`, `sk_piece_decomposition`, and `sk_piece_converse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset
open scoped BigOperators

section AugmentedEdges

/-- Undirected pair edge on $\{0, 1, \ldots, N\} \cong \mathrm{Fin}\,(N + 1)$. -/
abbrev AugEdge (N : ℕ) : Type := { e : Finset (Fin (N + 1)) // e.card = 2 }

/-- Construct the undirected augmented edge $\{u, v\}$ from distinct vertices $u \ne v$. -/
def mkAugEdge {N : ℕ} {u v : Fin (N + 1)} (h : u ≠ v) : AugEdge N := ⟨{u, v}, Finset.card_pair h⟩

lemma mkAugEdge_val {N : ℕ} {u v : Fin (N + 1)} (h : u ≠ v) : (mkAugEdge h).1 = {u, v} := by
  unfold mkAugEdge; rfl
lemma mkAugEdge_def {N : ℕ} {u v : Fin (N + 1)} (h : u ≠ v) :
    mkAugEdge h = ⟨{u, v}, Finset.card_pair h⟩ := by unfold mkAugEdge; rfl
lemma mkAugEdge_comm {N : ℕ} {u v : Fin (N + 1)} (h : u ≠ v) : mkAugEdge h.symm = mkAugEdge h :=
  Subtype.ext (by simp [mkAugEdge_val, Finset.pair_comm])
@[simp] lemma mem_mkAugEdge_iff {N : ℕ} {u v w : Fin (N + 1)} (h : u ≠ v) :
    w ∈ (mkAugEdge h).1 ↔ w = u ∨ w = v := by simp [mkAugEdge_val]

@[simp] lemma mkAugEdge_eq_iff {N : ℕ} {u v u' v' : Fin (N + 1)} (h : u ≠ v) (h' : u' ≠ v') :
    mkAugEdge h = mkAugEdge h' ↔ (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rw [Subtype.ext_iff, mkAugEdge_val, mkAugEdge_val, Finset.ext_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun heq ↦ ?_, fun h12 x ↦ by rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  rcases (heq u).mp (Or.inl rfl) with rfl | rfl <;>
    rcases (heq v).mp (Or.inr rfl) with rfl | rfl <;> first | exact absurd rfl h | tauto

lemma exists_eq_mkAugEdge {N : ℕ} (e : AugEdge N) :
    ∃ (u v : Fin (N + 1)) (huv : u ≠ v), e = mkAugEdge huv := by
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp e.2
  exact ⟨u, v, huv, Subtype.ext (he.trans (mkAugEdge_val huv).symm)⟩

private lemma exists_adj_mkAugEdge {N : ℕ} {H : Finset (AugEdge N)} {u : Fin (N + 1)}
    {e : AugEdge N} (he : e ∈ H) (hu : u ∈ e.1) :
    ∃ (w : Fin (N + 1)) (huw : u ≠ w), e = mkAugEdge huw ∧ mkAugEdge huw ∈ H := by
  obtain ⟨x₁, x₂, hx12, rfl⟩ := exists_eq_mkAugEdge e
  rcases (mem_mkAugEdge_iff hx12).mp hu with rfl | rfl
  · exact ⟨x₂, hx12, rfl, he⟩
  · exact ⟨x₁, hx12.symm, (mkAugEdge_comm hx12).symm, mkAugEdge_comm hx12 ▸ he⟩

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  have hd : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) := Finset.disjoint_left.mpr
    fun x h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_filter_biUnion_of_pairwiseDisjoint {α ι : Type*} [DecidableEq α]
    {S : Finset ι} {f : ι → Finset α} (hd : (S : Set ι).PairwiseDisjoint f)
    (p : α → Prop) [DecidablePred p] :
    ((S.biUnion f).filter p).card = ∑ x ∈ S, ((f x).filter p).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb ↦ hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        fun h ↦ ha (h ▸ hb)
    rw [Finset.biUnion_insert, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Finset.sum_insert ha,
      ih (hd.subset (Finset.subset_insert a s))]

private lemma sum_card_filter_mem {α β : Type*} [Fintype α] [DecidableEq α] (s : Finset β)
    (g : β → Finset α) (hg : ∀ e ∈ s, (g e).card = 2) :
    ∑ v : α, (s.filter fun e ↦ v ∈ g e).card = 2 * s.card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
  have hcard : ∀ e ∈ s, (∑ x : α, if x ∈ g e then 1 else 0) = 2 := fun e he ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.card_eq_sum_ones, hg e he]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_eq_sum_ones]

/-- Used vertex set $V(H) = \bigcup_{e \in H} e$ of an augmented edge set $H$. -/
def augUsedVertices {N : ℕ} (H : Finset (AugEdge N)) : Finset (Fin (N + 1)) := H.biUnion Subtype.val

lemma augUsedVertices_def {N : ℕ} (H : Finset (AugEdge N)) :
    augUsedVertices H = H.biUnion Subtype.val := by unfold augUsedVertices; rfl
@[simp] lemma mem_augUsedVertices_iff {N : ℕ} (H : Finset (AugEdge N)) (v : Fin (N + 1)) :
    v ∈ augUsedVertices H ↔ ∃ e ∈ H, v ∈ e.1 := by simp [augUsedVertices_def]
@[simp] lemma augUsedVertices_empty {N : ℕ} : augUsedVertices (∅ : Finset (AugEdge N)) = ∅ := by
  simp [augUsedVertices_def]
@[simp] lemma augUsedVertices_singleton {N : ℕ} (e : AugEdge N) : augUsedVertices {e} = e.1 := by
  simp [augUsedVertices_def]
@[simp] lemma augUsedVertices_union {N : ℕ} (H₁ H₂ : Finset (AugEdge N)) :
    augUsedVertices (H₁ ∪ H₂) = augUsedVertices H₁ ∪ augUsedVertices H₂ := by
  ext v; simp [or_and_right, exists_or]
lemma augUsedVertices_biUnion {N : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Finset (AugEdge N)) :
    augUsedVertices (S.biUnion f) = S.biUnion (fun x ↦ augUsedVertices (f x)) := by
  ext v; simp only [mem_augUsedVertices_iff, Finset.mem_biUnion]
  exact ⟨fun ⟨e, ⟨x, hx, he⟩, hv⟩ ↦ ⟨x, hx, e, he, hv⟩,
    fun ⟨x, hx, e, he, hv⟩ ↦ ⟨e, ⟨x, hx, he⟩, hv⟩⟩
lemma augUsedVertices_mono {N : ℕ} {H₁ H₂ : Finset (AugEdge N)} (h : H₁ ⊆ H₂) :
    augUsedVertices H₁ ⊆ augUsedVertices H₂ := fun v hv ↦ by
  obtain ⟨e, he, hv⟩ := (mem_augUsedVertices_iff H₁ v).mp hv
  exact (mem_augUsedVertices_iff H₂ v).mpr ⟨e, h he, hv⟩
lemma augUsedVertices_nonempty_of_nonempty {N : ℕ} {H : Finset (AugEdge N)} (hne : H.Nonempty) :
    (augUsedVertices H).Nonempty := by
  obtain ⟨e, he⟩ := hne; obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [e.2]; omega)
  exact ⟨u, (mem_augUsedVertices_iff H u).mpr ⟨e, he, hu⟩⟩

/-- Vertex degree $\deg_H(v) = |\{e \in H : v \in e\}|$ in an augmented edge set $H$. -/
def augDegree {N : ℕ} (H : Finset (AugEdge N)) (v : Fin (N + 1)) : ℕ :=
  (H.filter fun e ↦ v ∈ e.1).card

lemma augDegree_def {N : ℕ} (H : Finset (AugEdge N)) (v : Fin (N + 1)) :
    augDegree H v = (H.filter fun e ↦ v ∈ e.1).card := by unfold augDegree; rfl
@[simp] lemma augDegree_empty {N : ℕ} (v : Fin (N + 1)) :
    augDegree (∅ : Finset (AugEdge N)) v = 0 := by simp [augDegree_def]
lemma augDegree_pos_iff {N : ℕ} (H : Finset (AugEdge N)) (v : Fin (N + 1)) :
    0 < augDegree H v ↔ v ∈ augUsedVertices H := by
  rw [augDegree_def, Finset.card_pos, Finset.filter_nonempty_iff, mem_augUsedVertices_iff]
lemma augDegree_eq_zero_iff {N : ℕ} (H : Finset (AugEdge N)) (v : Fin (N + 1)) :
    augDegree H v = 0 ↔ v ∉ augUsedVertices H :=
  ⟨fun h hv ↦ by have := (augDegree_pos_iff H v).mpr hv; omega,
   fun hv ↦ by by_contra h; exact hv ((augDegree_pos_iff H v).mp (Nat.pos_of_ne_zero h))⟩
lemma augDegree_union_of_disjoint {N : ℕ} {H₁ H₂ : Finset (AugEdge N)}
    (hd : Disjoint H₁ H₂) (v : Fin (N + 1)) :
    augDegree (H₁ ∪ H₂) v = augDegree H₁ v + augDegree H₂ v := by
  simp only [augDegree_def, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
lemma augDegree_biUnion_of_pairwiseDisjoint {N : ℕ} {ι : Type*} {S : Finset ι}
    {f : ι → Finset (AugEdge N)} (hd : (S : Set ι).PairwiseDisjoint f) (v : Fin (N + 1)) :
    augDegree (S.biUnion f) v = ∑ x ∈ S, augDegree (f x) v := by
  simp only [augDegree_def]; exact card_filter_biUnion_of_pairwiseDisjoint hd _

/-- Handshaking identity $\sum_{v=0}^N \deg_H(v) = 2 |H|$ for an augmented edge set $H$. -/
lemma sum_augDegree {N : ℕ} (H : Finset (AugEdge N)) :
    ∑ v : Fin (N + 1), augDegree H v = 2 * H.card := by
  simp only [augDegree_def]; exact sum_card_filter_mem H Subtype.val fun e _ ↦ e.2

lemma card_interaction_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e : Interaction M N) : e.1.card = 2 := by
  let s : Finset (Fin N) := e.1; have hs : s.card ∈ M.orders := e.2
  rwa [((MixedSpinOrders.isSK_iff M).mp hM).1, Finset.mem_singleton] at hs

lemma sum_hyperDegree_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) : ∑ i : Fin N, hyperDegree Γ i = 2 * Γ.card := by
  simp only [hyperDegree_def]
  exact sum_card_filter_mem Γ Subtype.val fun e _ ↦ card_interaction_of_isSK hM e

/-- Embed an original SK interaction $e \in \mathcal E_{N, 2}$ into `AugEdge N` via `Fin.succ`. -/
def embedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (e : Interaction M N) : AugEdge N :=
  ⟨e.1.map ⟨Fin.succ, Fin.succ_injective N⟩, by rw [Finset.card_map, card_interaction_of_isSK hM e]⟩

lemma embedOrigEdge_val {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (e : Interaction M N) :
    (embedOrigEdge hM e).1 = e.1.map ⟨Fin.succ, Fin.succ_injective N⟩ := by
  unfold embedOrigEdge; rfl
lemma embedOrigEdge_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (e : Interaction M N) :
    embedOrigEdge hM e = ⟨e.1.map ⟨Fin.succ, Fin.succ_injective N⟩, by
      rw [Finset.card_map, card_interaction_of_isSK hM e]⟩ := by unfold embedOrigEdge; rfl
@[simp] lemma zero_notMem_embedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e : Interaction M N) : (0 : Fin (N + 1)) ∉ (embedOrigEdge hM e).1 := by
  simp [embedOrigEdge_val]
@[simp] lemma succ_mem_embedOrigEdge_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e : Interaction M N) (i : Fin N) :
    Fin.succ i ∈ (embedOrigEdge hM e).1 ↔ i ∈ e.1 := by simp [embedOrigEdge_val]
lemma embedOrigEdge_injective {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} :
    Function.Injective (embedOrigEdge hM (N := N)) := fun _ _ h ↦ Subtype.ext <| Finset.ext
  fun i ↦ by simpa using congrArg (fun x : AugEdge N ↦ Fin.succ i ∈ x.1) h
@[simp] lemma embedOrigEdge_inj {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    {e₁ e₂ : Interaction M N} : embedOrigEdge hM e₁ = embedOrigEdge hM e₂ ↔ e₁ = e₂ :=
  (embedOrigEdge_injective hM).eq_iff

/-- Auxiliary augmented edge $\{0, i\}$ connecting $0$ to original vertex `Fin.succ i`. -/
def auxAugEdge {N : ℕ} (i : Fin N) : AugEdge N := mkAugEdge (Fin.succ_ne_zero i).symm

lemma auxAugEdge_def {N : ℕ} (i : Fin N) : auxAugEdge i = mkAugEdge (Fin.succ_ne_zero i).symm := by
  unfold auxAugEdge; rfl
@[simp] lemma zero_mem_auxAugEdge {N : ℕ} (i : Fin N) : (0 : Fin (N + 1)) ∈ (auxAugEdge i).1 := by
  simp [auxAugEdge_def]
@[simp] lemma succ_mem_auxAugEdge_iff {N : ℕ} (i j : Fin N) :
    Fin.succ j ∈ (auxAugEdge i).1 ↔ j = i := by simp [auxAugEdge_def, eq_comm]
lemma auxAugEdge_injective {N : ℕ} : Function.Injective (auxAugEdge (N := N)) := fun i _ h ↦ by
  simpa using congrArg (fun x : AugEdge N ↦ Fin.succ i ∈ x.1) h
@[simp] lemma auxAugEdge_inj {N : ℕ} {i j : Fin N} : auxAugEdge i = auxAugEdge j ↔ i = j :=
  auxAugEdge_injective.eq_iff
@[simp] lemma embedOrigEdge_ne_auxAugEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e : Interaction M N) (i : Fin N) : embedOrigEdge hM e ≠ auxAugEdge i := fun h ↦
  zero_notMem_embedOrigEdge hM e (by simp [h])
@[simp] lemma auxAugEdge_ne_embedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (i : Fin N) (e : Interaction M N) : auxAugEdge i ≠ embedOrigEdge hM e :=
  (embedOrigEdge_ne_auxAugEdge hM e i).symm

/-- Recover the original SK interaction from an augmented edge $e$ with $0 \notin e$. -/
def unembedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e : AugEdge N) (he : (0 : Fin (N + 1)) ∉ e.1) : Interaction M N :=
  ⟨Finset.univ.filter fun i : Fin N ↦ Fin.succ i ∈ e.1, by
    have hmap : (Finset.univ.filter fun i : Fin N ↦ Fin.succ i ∈ e.1).map
        ⟨Fin.succ, Fin.succ_injective N⟩ = e.1 := by
      ext v; cases v using Fin.cases with | zero => simp [he] | succ i => simp
    rw [show (Finset.univ.filter fun i : Fin N ↦ Fin.succ i ∈ e.1).card = 2 by
      rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective N⟩, hmap, e.2],
      ((MixedSpinOrders.isSK_iff M).mp hM).1]
    exact Finset.mem_singleton_self 2⟩

@[simp] lemma embedOrigEdge_unembedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e : AugEdge N) (he : (0 : Fin (N + 1)) ∉ e.1) :
    embedOrigEdge hM (unembedOrigEdge hM e he) = e := by
  apply Subtype.ext; ext v
  cases v using Fin.cases with | zero => simp [he] | succ i => simp [unembedOrigEdge]

@[simp] lemma unembedOrigEdge_embedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e₀ : Interaction M N) :
    unembedOrigEdge hM (embedOrigEdge hM e₀) (zero_notMem_embedOrigEdge hM e₀) = e₀ :=
  embedOrigEdge_injective hM (embedOrigEdge_unembedOrigEdge hM _ _)

lemma zero_mem_augEdge_iff {N : ℕ} (e : AugEdge N) :
    (0 : Fin (N + 1)) ∈ e.1 ↔ ∃ i : Fin N, e = auxAugEdge i := by
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ zero_mem_auxAugEdge i⟩
  obtain ⟨w, h0w, rfl, -⟩ := exists_adj_mkAugEdge (Finset.mem_singleton_self e) h0
  cases w using Fin.cases with
  | zero => exact absurd rfl h0w
  | succ i => exact ⟨i, Subtype.ext (by simp [mkAugEdge_val, auxAugEdge_def])⟩

lemma zero_notMem_augEdge_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (e : AugEdge N) :
    (0 : Fin (N + 1)) ∉ e.1 ↔ ∃ e₀ : Interaction M N, e = embedOrigEdge hM e₀ :=
  ⟨fun he ↦ ⟨unembedOrigEdge hM e he, (embedOrigEdge_unembedOrigEdge hM e he).symm⟩,
   fun ⟨e₀, he⟩ ↦ he ▸ zero_notMem_embedOrigEdge hM e₀⟩

lemma augEdge_eq_auxAugEdge_or_embedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (e : AugEdge N) :
    (∃ i : Fin N, e = auxAugEdge i) ∨ (∃ e₀ : Interaction M N, e = embedOrigEdge hM e₀) :=
  if h0 : (0 : Fin (N + 1)) ∈ e.1 then Or.inl ((zero_mem_augEdge_iff e).mp h0)
  else Or.inr ((zero_notMem_augEdge_iff hM e).mp h0)

/-- Restriction $H \cap \mathcal E_{N, 2}$ of an augmented edge set $H$ to original SK edges. -/
def restrictOrigEdges {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (H : Finset (AugEdge N)) : Finset (Interaction M N) :=
  Finset.univ.filter fun e₀ ↦ embedOrigEdge hM e₀ ∈ H

lemma restrictOrigEdges_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (H : Finset (AugEdge N)) :
    restrictOrigEdges hM H = Finset.univ.filter fun e₀ ↦ embedOrigEdge hM e₀ ∈ H := by
  unfold restrictOrigEdges; rfl
@[simp] lemma mem_restrictOrigEdges_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (H : Finset (AugEdge N)) (e₀ : Interaction M N) :
    e₀ ∈ restrictOrigEdges hM H ↔ embedOrigEdge hM e₀ ∈ H := by simp [restrictOrigEdges_def]

lemma image_embedOrigEdge_restrictOrigEdges {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (H : Finset (AugEdge N)) :
    (restrictOrigEdges hM H).image (embedOrigEdge hM) =
      H.filter fun e ↦ (0 : Fin (N + 1)) ∉ e.1 := by
  ext e; simp only [Finset.mem_image, mem_restrictOrigEdges_iff, Finset.mem_filter]
  exact ⟨fun ⟨e₀, he₀, he⟩ ↦ ⟨he ▸ he₀, he ▸ zero_notMem_embedOrigEdge hM e₀⟩,
    fun ⟨he, h0⟩ ↦ ⟨unembedOrigEdge hM e h0, by simpa using he,
      embedOrigEdge_unembedOrigEdge hM e h0⟩⟩

/-- Count $|H \cap \mathcal E_{N, 2}|$ of non-auxiliary edges in an augmented edge set $H$. -/
def origEdgeCount {N : ℕ} (H : Finset (AugEdge N)) : ℕ :=
  (H.filter fun e ↦ (0 : Fin (N + 1)) ∉ e.1).card

lemma origEdgeCount_def {N : ℕ} (H : Finset (AugEdge N)) :
    origEdgeCount H = (H.filter fun e ↦ (0 : Fin (N + 1)) ∉ e.1).card := by
  unfold origEdgeCount; rfl
@[simp] lemma origEdgeCount_empty {N : ℕ} : origEdgeCount (∅ : Finset (AugEdge N)) = 0 := by
  simp [origEdgeCount_def]
@[simp] lemma card_restrictOrigEdges {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (H : Finset (AugEdge N)) : (restrictOrigEdges hM H).card = origEdgeCount H := by
  rw [← Finset.card_image_of_injective _ (embedOrigEdge_injective hM),
    image_embedOrigEdge_restrictOrigEdges, origEdgeCount_def]

lemma augDegree_zero_add_origEdgeCount {N : ℕ} (H : Finset (AugEdge N)) :
    augDegree H 0 + origEdgeCount H = H.card := by
  rw [augDegree_def, origEdgeCount_def]; exact card_filter_add_card_filter_not H _

lemma origEdgeCount_union_of_disjoint {N : ℕ} {H₁ H₂ : Finset (AugEdge N)}
    (hd : Disjoint H₁ H₂) : origEdgeCount (H₁ ∪ H₂) = origEdgeCount H₁ + origEdgeCount H₂ := by
  simp only [origEdgeCount_def, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

lemma origEdgeCount_biUnion_of_pairwiseDisjoint {N : ℕ} {ι : Type*} {S : Finset ι}
    {f : ι → Finset (AugEdge N)} (hd : (S : Set ι).PairwiseDisjoint f) :
    origEdgeCount (S.biUnion f) = ∑ x ∈ S, origEdgeCount (f x) := by
  simp only [origEdgeCount_def]; exact card_filter_biUnion_of_pairwiseDisjoint hd _

end AugmentedEdges

section AugmentedSKGraph

/-- Augmented SK graph $\Gamma^+ = \Gamma \cup \{\{0, i\} : i \in \partial \Gamma\}$. -/
noncomputable def augmentSKGraph {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) : Finset (AugEdge N) :=
  Γ.image (embedOrigEdge hM) ∪ (oddVertices Γ).image auxAugEdge

lemma augmentSKGraph_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) :
    augmentSKGraph hM Γ = Γ.image (embedOrigEdge hM) ∪ (oddVertices Γ).image auxAugEdge := by
  unfold augmentSKGraph; rfl

lemma disjoint_image_embedOrigEdge_auxAugEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) (S : Finset (Fin N)) :
    Disjoint (Γ.image (embedOrigEdge hM)) (S.image auxAugEdge) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i, _, h⟩ := Finset.mem_image.mp h2
  exact embedOrigEdge_ne_auxAugEdge hM e₀ i h.symm

@[simp] lemma augmentSKGraph_empty {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} :
    augmentSKGraph hM (∅ : Finset (Interaction M N)) = ∅ := by simp [augmentSKGraph_def]
@[simp] lemma embedOrigEdge_mem_augmentSKGraph_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) (e₀ : Interaction M N) :
    embedOrigEdge hM e₀ ∈ augmentSKGraph hM Γ ↔ e₀ ∈ Γ := by simp [augmentSKGraph_def]
@[simp] lemma auxAugEdge_mem_augmentSKGraph_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) (i : Fin N) :
    auxAugEdge i ∈ augmentSKGraph hM Γ ↔ i ∈ oddVertices Γ := by simp [augmentSKGraph_def]

/-- Edge weight $\omega_e$ on `AugEdge N`: equals $\tanh h$ if $0 \in e$, else $\omega(e_0)$. -/
noncomputable def augEdgeWeight {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (e : AugEdge N) : ℝ :=
  if he : (0 : Fin (N + 1)) ∈ e.1 then Real.tanh h else ω (unembedOrigEdge hM e he)

lemma augEdgeWeight_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (e : AugEdge N) :
    augEdgeWeight hM h ω e =
      if he : (0 : Fin (N + 1)) ∈ e.1 then Real.tanh h else ω (unembedOrigEdge hM e he) := by
  unfold augEdgeWeight; rfl
lemma augEdgeWeight_of_zero_mem {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) {e : AugEdge N} (he : (0 : Fin (N + 1)) ∈ e.1) :
    augEdgeWeight hM h ω e = Real.tanh h := by rw [augEdgeWeight_def]; split_ifs; rfl
@[simp] lemma augEdgeWeight_auxAugEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (i : Fin N) :
    augEdgeWeight hM h ω (auxAugEdge i) = Real.tanh h :=
  augEdgeWeight_of_zero_mem hM h ω (zero_mem_auxAugEdge i)
@[simp] lemma augEdgeWeight_embedOrigEdge {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (e₀ : Interaction M N) :
    augEdgeWeight hM h ω (embedOrigEdge hM e₀) = ω e₀ := by
  rw [augEdgeWeight_def]; split_ifs with he
  · exact absurd he (zero_notMem_embedOrigEdge hM e₀)
  · rw [unembedOrigEdge_embedOrigEdge]

/-- Symmetric pair-weight lookup $\omega_{uv}$ on $\mathrm{Fin}\,(N + 1)$ ($0$ on diagonal). -/
noncomputable def augPairWeight {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (u v : Fin (N + 1)) : ℝ :=
  if huv : u = v then 0 else augEdgeWeight hM h ω (mkAugEdge huv)

lemma augPairWeight_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (u v : Fin (N + 1)) :
    augPairWeight hM h ω u v = if huv : u = v then 0 else augEdgeWeight hM h ω (mkAugEdge huv) := by
  unfold augPairWeight; rfl
@[simp] lemma augPairWeight_self {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (u : Fin (N + 1)) :
    augPairWeight hM h ω u u = 0 := by simp [augPairWeight_def]
lemma augPairWeight_of_ne {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) {u v : Fin (N + 1)} (huv : u ≠ v) :
    augPairWeight hM h ω u v = augEdgeWeight hM h ω (mkAugEdge huv) := by
  rw [augPairWeight_def]; split_ifs with heq
  · exact absurd heq huv
  · rfl
lemma augPairWeight_comm {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (u v : Fin (N + 1)) :
    augPairWeight hM h ω u v = augPairWeight hM h ω v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [augPairWeight_of_ne hM h ω huv, augPairWeight_of_ne hM h ω (Ne.symm huv), mkAugEdge_comm]
@[simp] lemma augPairWeight_zero_succ {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (i : Fin N) :
    augPairWeight hM h ω 0 (Fin.succ i) = Real.tanh h := by
  rw [augPairWeight_of_ne hM h ω (Fin.succ_ne_zero i).symm, ← auxAugEdge_def,
    augEdgeWeight_auxAugEdge]
@[simp] lemma augPairWeight_succ_zero {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (i : Fin N) :
    augPairWeight hM h ω (Fin.succ i) 0 = Real.tanh h := by
  rw [augPairWeight_comm, augPairWeight_zero_succ]

/-- Product of `augEdgeWeight` over $\Gamma^+$ equals `clusterWeight h ω Γ`. -/
theorem prod_augEdgeWeight_augmentSKGraph {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) (Γ : Finset (Interaction M N)) :
    ∏ e ∈ augmentSKGraph hM Γ, augEdgeWeight hM h ω e = clusterWeight h ω Γ := by
  rw [augmentSKGraph_def,
    Finset.prod_union (disjoint_image_embedOrigEdge_auxAugEdge hM Γ (oddVertices Γ)),
    Finset.prod_image fun _ _ _ _ heq ↦ embedOrigEdge_injective hM heq,
    Finset.prod_image fun _ _ _ _ heq ↦ auxAugEdge_injective heq]
  simp [clusterWeight_def, clusterEdgeProd_def, mul_comm]

/-- Restricting $\Gamma^+$ to original edges recovers $\Gamma$. -/
@[simp] theorem restrictOrigEdges_augmentSKGraph {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) : restrictOrigEdges hM (augmentSKGraph hM Γ) = Γ := by
  ext e₀; simp

/-- Original edge count of $\Gamma^+$ equals $|\Gamma|$. -/
@[simp] theorem origEdgeCount_augmentSKGraph {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) : origEdgeCount (augmentSKGraph hM Γ) = Γ.card := by
  rw [← card_restrictOrigEdges hM, restrictOrigEdges_augmentSKGraph]

lemma augDegree_succ_eq_hyperDegree_restrictOrigEdges {M : MixedSpinOrders} (hM : M.IsSK)
    {N : ℕ} (H : Finset (AugEdge N)) (i : Fin N) :
    augDegree H (Fin.succ i) =
      hyperDegree (restrictOrigEdges hM H) i + if auxAugEdge i ∈ H then 1 else 0 := by
  rw [augDegree_def, ← card_filter_add_card_filter_not (H.filter fun e ↦ Fin.succ i ∈ e.1)
    (fun e : AugEdge N ↦ (0 : Fin (N + 1)) ∉ e.1)]
  have h1 : ((H.filter fun e ↦ Fin.succ i ∈ e.1).filter fun e ↦ (0 : Fin (N + 1)) ∉ e.1) =
      ((restrictOrigEdges hM H).filter fun e₀ ↦ i ∈ e₀.1).image (embedOrigEdge hM) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_image, mem_restrictOrigEdges_iff]
    refine ⟨fun ⟨⟨he, hi⟩, h0⟩ ↦ ⟨unembedOrigEdge hM e h0, ⟨by simpa using he, ?_⟩,
      embedOrigEdge_unembedOrigEdge hM e h0⟩, fun ⟨e₀, ⟨he₀, hi⟩, h⟩ ↦
      ⟨⟨h ▸ he₀, h ▸ (succ_mem_embedOrigEdge_iff hM e₀ i).mpr hi⟩,
       h ▸ zero_notMem_embedOrigEdge hM e₀⟩⟩
    rwa [← succ_mem_embedOrigEdge_iff hM, embedOrigEdge_unembedOrigEdge]
  have h2 : ((H.filter fun e ↦ Fin.succ i ∈ e.1).filter fun e ↦ ¬ (0 : Fin (N + 1)) ∉ e.1) =
      if auxAugEdge i ∈ H then {auxAugEdge i} else ∅ := by
    ext e; simp only [Finset.mem_filter, not_not]; constructor
    · rintro ⟨⟨he, hi⟩, h0⟩; obtain ⟨j, rfl⟩ := (zero_mem_augEdge_iff e).mp h0
      obtain rfl : i = j := (succ_mem_auxAugEdge_iff j i).mp hi
      split_ifs; exact Finset.mem_singleton_self _
    · intro hmem; split_ifs at hmem with haux
      · rw [Finset.mem_singleton] at hmem; subst hmem
        exact ⟨⟨haux, (succ_mem_auxAugEdge_iff i i).mpr rfl⟩, zero_mem_auxAugEdge i⟩
      · simp at hmem
  rw [h1, Finset.card_image_of_injective _ (embedOrigEdge_injective hM), ← hyperDegree_def, h2]
  split_ifs <;> simp

@[simp] lemma augDegree_augmentSKGraph_zero {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) : augDegree (augmentSKGraph hM Γ) 0 = (oddVertices Γ).card := by
  rw [augDegree_def]
  have hfilt : ((augmentSKGraph hM Γ).filter fun e ↦ (0 : Fin (N + 1)) ∈ e.1) =
      (oddVertices Γ).image auxAugEdge := by
    ext e; rcases augEdge_eq_auxAugEdge_or_embedOrigEdge hM e with ⟨i, rfl⟩ | ⟨e₀, rfl⟩ <;> simp
  rw [hfilt, Finset.card_image_of_injective _ auxAugEdge_injective]

/-- Augmented degree of original vertex `Fin.succ i` in $\Gamma^+$. -/
theorem augDegree_augmentSKGraph_succ {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) (i : Fin N) :
    augDegree (augmentSKGraph hM Γ) (Fin.succ i) =
      hyperDegree Γ i + if i ∈ oddVertices Γ then 1 else 0 := by
  classical simp [augDegree_succ_eq_hyperDegree_restrictOrigEdges hM]

private lemma sum_mod_two_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, f x % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]; omega

lemma even_card_oddVertices_of_isSK {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) : Even (oddVertices Γ).card := by
  classical
  have hcard : (oddVertices Γ).card = ∑ i : Fin N, hyperDegree Γ i % 2 := by
    rw [show oddVertices Γ = Finset.univ.filter (· ∈ oddVertices Γ) by ext; simp,
      Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi
    · exact (Nat.odd_iff.mp ((mem_oddVertices_iff Γ i).mp hi)).symm
    · have := (mem_oddVertices_iff Γ i).not.mp hi; rw [Nat.odd_iff] at this; omega
  rw [Nat.even_iff, hcard, ← sum_mod_two_eq, sum_hyperDegree_of_isSK hM Γ]; omega

/-- Every vertex of $\mathrm{Fin}\,(N + 1)$ has even degree in $\Gamma^+$. -/
theorem even_augDegree_augmentSKGraph {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) (v : Fin (N + 1)) :
    Even (augDegree (augmentSKGraph hM Γ) v) := by
  cases v using Fin.cases with
  | zero => rw [augDegree_augmentSKGraph_zero]; exact even_card_oddVertices_of_isSK hM Γ
  | succ i =>
    rw [augDegree_augmentSKGraph_succ]; split_ifs with hodd
    · obtain ⟨k, hk⟩ := (mem_oddVertices_iff Γ i).mp hodd; exact ⟨k + 1, by omega⟩
    · simpa using Nat.not_odd_iff_even.mp ((mem_oddVertices_iff Γ i).not.mp hodd)

lemma succ_mem_augUsedVertices_augmentSKGraph_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) (i : Fin N) :
    Fin.succ i ∈ augUsedVertices (augmentSKGraph hM Γ) ↔ i ∈ usedVertices Γ := by
  refine ⟨fun hv ↦ ?_, fun hi ↦ ?_⟩
  · rw [← augDegree_pos_iff] at hv
    obtain ⟨k, hk⟩ := even_augDegree_augmentSKGraph hM Γ (Fin.succ i)
    have h2 : 2 ≤ augDegree (augmentSKGraph hM Γ) (Fin.succ i) := by omega
    rw [augDegree_augmentSKGraph_succ] at h2
    exact (hyperDegree_pos_iff Γ i).mp (by split_ifs at h2 <;> omega)
  · obtain ⟨e₀, he₀, hi⟩ := (mem_usedVertices_iff Γ i).mp hi
    exact (mem_augUsedVertices_iff _ _).mpr ⟨embedOrigEdge hM e₀,
      (embedOrigEdge_mem_augmentSKGraph_iff hM Γ e₀).mpr he₀,
      (succ_mem_embedOrigEdge_iff hM e₀ i).mpr hi⟩

/-- Branching membership $i \in \mathrm{Br}(\Gamma)$ is equivalent to $\deg_{\Gamma^+}(i) \ge 4$. -/
theorem mem_branchingVertices_iff_four_le_augDegree {M : MixedSpinOrders} (hM : M.IsSK)
    {N : ℕ} (Γ : Finset (Interaction M N)) (i : Fin N) :
    i ∈ branchingVertices Γ ↔ 4 ≤ augDegree (augmentSKGraph hM Γ) (Fin.succ i) := by
  rw [mem_branchingVertices_iff, augDegree_augmentSKGraph_succ]
  split_ifs with hodd <;> (rw [mem_oddVertices_iff, Nat.odd_iff] at hodd; omega)

/-- Outside used vertices of $\Gamma^+$ have exact augmented degree $2$ when
$\mathrm{Br}(\Gamma) = A$. -/
theorem augDegree_outside_eq_two {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    {Γ : Finset (Interaction M N)} {A : Finset (Fin N)} (hA : branchingVertices Γ = A)
    {i : Fin N} (hi : i ∉ A) (hused : Fin.succ i ∈ augUsedVertices (augmentSKGraph hM Γ)) :
    augDegree (augmentSKGraph hM Γ) (Fin.succ i) = 2 := by
  have hpos := (augDegree_pos_iff _ _).mpr hused
  have hlt : ¬ 4 ≤ augDegree (augmentSKGraph hM Γ) (Fin.succ i) := by
    rwa [← mem_branchingVertices_iff_four_le_augDegree hM Γ i, hA]
  obtain ⟨k, hk⟩ := even_augDegree_augmentSKGraph hM Γ (Fin.succ i); omega

/-- Bijection inverse: any augmented edge set $H$ with all even degrees satisfies
`(restrictOrigEdges hM H)⁺ = H`. -/
theorem augmentSKGraph_restrictOrigEdges_of_even {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    {H : Finset (AugEdge N)} (heven : ∀ v : Fin (N + 1), Even (augDegree H v)) :
    augmentSKGraph hM (restrictOrigEdges hM H) = H := by
  ext e; rcases augEdge_eq_auxAugEdge_or_embedOrigEdge hM e with ⟨i, rfl⟩ | ⟨e₀, rfl⟩
  · rw [auxAugEdge_mem_augmentSKGraph_iff, mem_oddVertices_iff, Nat.odd_iff]
    have hdeg := augDegree_succ_eq_hyperDegree_restrictOrigEdges hM H i
    obtain ⟨k, hk⟩ := heven (Fin.succ i)
    split_ifs at hdeg with hmem
    · exact ⟨fun _ ↦ hmem, fun _ ↦ by omega⟩
    · exact ⟨fun hodd ↦ by omega, fun h ↦ absurd h hmem⟩
  · rw [embedOrigEdge_mem_augmentSKGraph_iff, mem_restrictOrigEdges_iff]

/-- An augmented graph $H$ equals $\Gamma^+$ for some SK graph $\Gamma$ iff every vertex of $H$
has even degree. -/
theorem exists_augmentSKGraph_eq_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (H : Finset (AugEdge N)) :
    (∃ Γ : Finset (Interaction M N), augmentSKGraph hM Γ = H) ↔
      ∀ v : Fin (N + 1), Even (augDegree H v) :=
  ⟨fun ⟨Γ, h⟩ ↦ h ▸ even_augDegree_augmentSKGraph hM Γ,
   fun heven ↦ ⟨restrictOrigEdges hM H, augmentSKGraph_restrictOrigEdges_of_even hM heven⟩⟩

end AugmentedSKGraph

section PathAndCyclePieces

/-- Enlarged branching set $A^+ = A \cup \{0\} \subseteq \mathrm{Fin}\,(N + 1)$. -/
def enlargedSet {N : ℕ} (A : Finset (Fin N)) : Finset (Fin (N + 1)) :=
  insert 0 (A.map ⟨Fin.succ, Fin.succ_injective N⟩)

lemma enlargedSet_def {N : ℕ} (A : Finset (Fin N)) :
    enlargedSet A = insert 0 (A.map ⟨Fin.succ, Fin.succ_injective N⟩) := by unfold enlargedSet; rfl
@[simp] lemma zero_mem_enlargedSet {N : ℕ} (A : Finset (Fin N)) :
    (0 : Fin (N + 1)) ∈ enlargedSet A := by simp [enlargedSet_def]
@[simp] lemma succ_mem_enlargedSet_iff {N : ℕ} (A : Finset (Fin N)) (i : Fin N) :
    Fin.succ i ∈ enlargedSet A ↔ i ∈ A := by simp [enlargedSet_def]
@[simp] lemma card_enlargedSet {N : ℕ} (A : Finset (Fin N)) :
    (enlargedSet A).card = A.card + 1 := by
  rw [enlargedSet_def, Finset.card_insert_of_notMem (by simp), Finset.card_map]

/-- Outside vertex set $A^c = [N] \setminus A$ embedded via `Fin.succ`. -/
def outsideSet {N : ℕ} (A : Finset (Fin N)) : Finset (Fin (N + 1)) :=
  (Finset.univ \ A).map ⟨Fin.succ, Fin.succ_injective N⟩

lemma outsideSet_def {N : ℕ} (A : Finset (Fin N)) :
    outsideSet A = (Finset.univ \ A).map ⟨Fin.succ, Fin.succ_injective N⟩ := by
  unfold outsideSet; rfl
@[simp] lemma zero_notMem_outsideSet {N : ℕ} (A : Finset (Fin N)) :
    (0 : Fin (N + 1)) ∉ outsideSet A := by simp [outsideSet_def]
@[simp] lemma succ_mem_outsideSet_iff {N : ℕ} (A : Finset (Fin N)) (i : Fin N) :
    Fin.succ i ∈ outsideSet A ↔ i ∉ A := by simp [outsideSet_def]
lemma outsideSet_eq_univ_sdiff_enlargedSet {N : ℕ} (A : Finset (Fin N)) :
    outsideSet A = Finset.univ \ enlargedSet A := by ext v; cases v using Fin.cases <;> simp
lemma mem_outsideSet_iff_notMem_enlargedSet {N : ℕ} (A : Finset (Fin N)) (v : Fin (N + 1)) :
    v ∈ outsideSet A ↔ v ∉ enlargedSet A := by
  rw [outsideSet_eq_univ_sdiff_enlargedSet, Finset.mem_sdiff]; simp
lemma disjoint_enlargedSet_outsideSet {N : ℕ} (A : Finset (Fin N)) :
    Disjoint (enlargedSet A) (outsideSet A) := by
  rw [outsideSet_eq_univ_sdiff_enlargedSet]; exact disjoint_sdiff_self_right
lemma enlargedSet_union_outsideSet {N : ℕ} (A : Finset (Fin N)) :
    enlargedSet A ∪ outsideSet A = Finset.univ := by
  ext v; cases v using Fin.cases with | zero => simp | succ i => simp [em (i ∈ A)]

/-- Used outside vertices of $\Gamma^+$ match $(V(\Gamma) \setminus A)$ embedded via `Fin.succ`. -/
theorem augUsedVertices_augmentSKGraph_inter_outsideSet {M : MixedSpinOrders} (hM : M.IsSK)
    {N : ℕ} (Γ : Finset (Interaction M N)) (A : Finset (Fin N)) :
    augUsedVertices (augmentSKGraph hM Γ) ∩ outsideSet A =
      (usedVertices Γ \ A).map ⟨Fin.succ, Fin.succ_injective N⟩ := by
  ext v; cases v using Fin.cases with
  | zero => simp
  | succ i =>
    simp [Finset.mem_inter, succ_mem_augUsedVertices_augmentSKGraph_iff hM Γ i]

private abbrev pathEdgeAt {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1))
    (hinj : Function.Injective v) (j : Fin ℓ) : AugEdge N :=
  mkAugEdge (hinj.ne (Fin.ne_of_val_ne (by simp : (j.castSucc : ℕ) ≠ j.succ)))

/-- Edge set $\{\{v_j, v_{j+1}\} : 0 \le j < \ell\}$ of an injective path walk. -/
def pathWalkEdges {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1))
    (hinj : Function.Injective v) : Finset (AugEdge N) := Finset.univ.image (pathEdgeAt v hinj)

lemma pathWalkEdges_def {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1)) (hinj : Function.Injective v) :
    pathWalkEdges v hinj = Finset.univ.image fun j : Fin ℓ ↦
      mkAugEdge (hinj.ne (Fin.ne_of_val_ne (by simp : (j.castSucc : ℕ) ≠ j.succ))) := by
  unfold pathWalkEdges; rfl

private lemma pathEdgeAt_injective {N ℓ : ℕ} {v : Fin (ℓ + 1) → Fin (N + 1)}
    (hinj : Function.Injective v) : Function.Injective (pathEdgeAt v hinj) := by
  intro j₁ j₂ heq
  rcases (mkAugEdge_eq_iff _ _).mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_injective ℓ (hinj h1)
  · have hv1 := congrArg Fin.val (hinj h1); have hv2 := congrArg Fin.val (hinj h2)
    simp at hv1 hv2; omega

@[simp] lemma card_pathWalkEdges {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1))
    (hinj : Function.Injective v) : (pathWalkEdges v hinj).card = ℓ :=
  (pathWalkEdges_def v hinj ▸ Finset.card_image_of_injective _ (pathEdgeAt_injective hinj)).trans
    (by simp)

lemma augUsedVertices_pathWalkEdges {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (v : Fin (ℓ + 1) → Fin (N + 1)) (hinj : Function.Injective v) :
    augUsedVertices (pathWalkEdges v hinj) = Finset.univ.image v := by
  ext u; simp only [mem_augUsedVertices_iff, pathWalkEdges_def, Finset.mem_image, Finset.mem_univ,
    true_and, exists_exists_eq_and, mem_mkAugEdge_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ hk ▸ if hlt : k.1 < ℓ then ⟨⟨k.1, hlt⟩, Or.inl (by congr 1)⟩
    else ⟨⟨ℓ - 1, by omega⟩, Or.inr (by congr 1; ext; simp; omega)⟩⟩
  rintro ⟨j, rfl | rfl⟩
  · exact ⟨j.castSucc, rfl⟩
  · exact ⟨j.succ, rfl⟩

lemma augDegree_pathWalkEdges_zero {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (v : Fin (ℓ + 1) → Fin (N + 1)) (hinj : Function.Injective v) :
    augDegree (pathWalkEdges v hinj) (v 0) = 1 := by
  rw [augDegree_def, pathWalkEdges_def, Finset.filter_image,
    Finset.card_image_of_injective _ (pathEdgeAt_injective hinj),
    show (Finset.univ.filter fun j : Fin ℓ ↦ v 0 ∈ (pathEdgeAt v hinj j).1) = {⟨0, by omega⟩} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathEdgeAt, mem_mkAugEdge_iff,
        hinj.eq_iff, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_castSucc,
        Fin.val_succ]; omega, Finset.card_singleton]
lemma augDegree_pathWalkEdges_last {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (v : Fin (ℓ + 1) → Fin (N + 1)) (hinj : Function.Injective v) :
    augDegree (pathWalkEdges v hinj) (v (Fin.last ℓ)) = 1 := by
  rw [augDegree_def, pathWalkEdges_def, Finset.filter_image,
    Finset.card_image_of_injective _ (pathEdgeAt_injective hinj),
    show (Finset.univ.filter fun j : Fin ℓ ↦ v (Fin.last ℓ) ∈ (pathEdgeAt v hinj j).1) =
        {⟨ℓ - 1, by omega⟩} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathEdgeAt, mem_mkAugEdge_iff,
        hinj.eq_iff, Finset.mem_singleton, Fin.ext_iff, Fin.val_last, Fin.val_castSucc,
        Fin.val_succ]; have := j.isLt; omega, Finset.card_singleton]
lemma augDegree_pathWalkEdges_internal {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1))
    (hinj : Function.Injective v) {k : Fin (ℓ + 1)} (hk0 : k ≠ 0) (hkl : k ≠ Fin.last ℓ) :
    augDegree (pathWalkEdges v hinj) (v k) = 2 := by
  have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
  have hklt : k.1 < ℓ := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h ↦ hkl (Fin.ext h)
  rw [augDegree_def, pathWalkEdges_def, Finset.filter_image,
    Finset.card_image_of_injective _ (pathEdgeAt_injective hinj)]
  let j₁ : Fin ℓ := ⟨k.1, hklt⟩; let j₂ : Fin ℓ := ⟨k.1 - 1, by omega⟩
  rw [show (Finset.univ.filter fun j : Fin ℓ ↦ v k ∈ (pathEdgeAt v hinj j).1) = {j₁, j₂} by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pathEdgeAt, mem_mkAugEdge_iff,
      hinj.eq_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, j₁, j₂]; omega,
    Finset.card_pair (Fin.ne_of_val_ne (by simp [j₁, j₂]; omega))]

/-- Cyclic successor index $(j + 1) \bmod \ell$ on $\mathrm{Fin}\,\ell$ for $\ell \ge 3$. -/
def cycleNext {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : Fin ℓ) : Fin ℓ := ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
lemma cycleNext_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j : Fin ℓ) : j ≠ cycleNext hℓ j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [cycleNext] at hv
  by_cases hlt : j.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show j.1 + 1 = ℓ by omega, Nat.mod_self] at hv; omega

private abbrev cycleEdgeAt {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) (j : Fin ℓ) : AugEdge N :=
  mkAugEdge (hinj.ne (cycleNext_ne_self hℓ j))

/-- Edge set $\{\{v_j, v_{(j+1) \bmod \ell}\} : 0 \le j < \ell\}$ of an injective cycle walk. -/
def cycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) : Finset (AugEdge N) := Finset.univ.image (cycleEdgeAt hℓ v hinj)
lemma cycleWalkEdges_def {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) : cycleWalkEdges hℓ v hinj =
      Finset.univ.image fun j : Fin ℓ ↦ mkAugEdge (hinj.ne (cycleNext_ne_self hℓ j)) := by
  unfold cycleWalkEdges; rfl
private lemma cycleEdgeAt_injective {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) {v : Fin ℓ → Fin (N + 1)}
    (hinj : Function.Injective v) : Function.Injective (cycleEdgeAt hℓ v hinj) := by
  intro j₁ j₂ heq
  rcases (mkAugEdge_eq_iff _ _).mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · have v1 := congrArg Fin.val (hinj h1); have v2 := congrArg Fin.val (hinj h2)
    simp only [cycleNext] at v1 v2
    by_cases hlt2 : j₂.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt2] at v1
      by_cases hlt1 : j₁.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt1] at v2; omega
      · rw [show j₁.1 + 1 = ℓ by omega, Nat.mod_self] at v2; omega
    · rw [show j₂.1 + 1 = ℓ by omega, Nat.mod_self] at v1
      rw [Nat.mod_eq_of_lt (show j₁.1 + 1 < ℓ by omega)] at v2; omega
@[simp] lemma card_cycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) : (cycleWalkEdges hℓ v hinj).card = ℓ :=
  (cycleWalkEdges_def hℓ v hinj ▸
    Finset.card_image_of_injective _ (cycleEdgeAt_injective hℓ hinj)).trans (by simp)

lemma augUsedVertices_cycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (v : Fin ℓ → Fin (N + 1)) (hinj : Function.Injective v) :
    augUsedVertices (cycleWalkEdges hℓ v hinj) = Finset.univ.image v := by
  ext u; simp only [mem_augUsedVertices_iff, cycleWalkEdges_def, Finset.mem_image, Finset.mem_univ,
    true_and, exists_exists_eq_and, mem_mkAugEdge_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k, Or.inl hk.symm⟩⟩
  rintro ⟨j, rfl | rfl⟩
  · exact ⟨j, rfl⟩
  · exact ⟨cycleNext hℓ j, rfl⟩

lemma augDegree_cycleWalkEdges {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) (k : Fin ℓ) :
    augDegree (cycleWalkEdges hℓ v hinj) (v k) = 2 := by
  rw [augDegree_def, cycleWalkEdges_def, Finset.filter_image,
    Finset.card_image_of_injective _ (cycleEdgeAt_injective hℓ hinj)]
  let prev : Fin ℓ := ⟨if k.1 = 0 then ℓ - 1 else k.1 - 1, by split_ifs <;> omega⟩
  have hprev_ne : k ≠ prev := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [prev] at hv; split_ifs at hv <;> omega
  have hstep_iff : ∀ j : Fin ℓ, cycleNext hℓ j = k ↔ j = prev := fun j ↦ by
    simp only [Fin.ext_iff, cycleNext, prev]
    by_cases hlt : j.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt]; split_ifs <;> omega
    · rw [show j.1 + 1 = ℓ by omega, Nat.mod_self]; split_ifs <;> omega
  rw [show (Finset.univ.filter fun j : Fin ℓ ↦ v k ∈ (cycleEdgeAt hℓ v hinj j).1) = {k, prev} by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleEdgeAt, mem_mkAugEdge_iff,
      hinj.eq_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [eq_comm (a := k), eq_comm (a := k) (b := cycleNext hℓ j), hstep_iff],
    Finset.card_pair hprev_ne]

/-- Predicate characterizing a path piece $Q \in \mathscr P_A$. -/
def IsPathPiece {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) : Prop :=
  ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ) (v : Fin (ℓ + 1) → Fin (N + 1)) (hinj : Function.Injective v),
    v 0 ∈ enlargedSet A ∧ v (Fin.last ℓ) ∈ enlargedSet A ∧
    (∀ j : Fin (ℓ + 1), j ≠ 0 → j ≠ Fin.last ℓ → v j ∈ outsideSet A) ∧ Q = pathWalkEdges v hinj
lemma isPathPiece_iff {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) :
    IsPathPiece A Q ↔
      ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ) (v : Fin (ℓ + 1) → Fin (N + 1)) (hinj : Function.Injective v),
        v 0 ∈ enlargedSet A ∧ v (Fin.last ℓ) ∈ enlargedSet A ∧
        (∀ j : Fin (ℓ + 1), j ≠ 0 → j ≠ Fin.last ℓ → v j ∈ outsideSet A) ∧
        Q = pathWalkEdges v hinj := by unfold IsPathPiece; rfl

/-- Collection $\mathscr P_A$ of path pieces relative to candidate branching set $A$. -/
noncomputable def pathPieces (N : ℕ) (A : Finset (Fin N)) : Finset (Finset (AugEdge N)) := by
  classical exact Finset.univ.filter (IsPathPiece A)
@[simp] lemma mem_pathPieces_iff {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) :
    Q ∈ pathPieces N A ↔ IsPathPiece A Q := by unfold pathPieces; classical simp

/-- Predicate characterizing a cycle piece $Q \in \mathscr C_A$. -/
def IsCyclePiece {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) : Prop :=
  ∃ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1)) (hinj : Function.Injective v),
    ((Finset.univ.image v) ∩ enlargedSet A).card ≤ 1 ∧ Q = cycleWalkEdges hℓ v hinj
lemma isCyclePiece_iff {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) :
    IsCyclePiece A Q ↔
      ∃ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1)) (hinj : Function.Injective v),
        ((Finset.univ.image v) ∩ enlargedSet A).card ≤ 1 ∧ Q = cycleWalkEdges hℓ v hinj := by
  unfold IsCyclePiece; rfl

/-- Collection $\mathscr C_A$ of cycle pieces relative to candidate branching set $A$. -/
noncomputable def cyclePieces (N : ℕ) (A : Finset (Fin N)) : Finset (Finset (AugEdge N)) := by
  classical exact Finset.univ.filter (IsCyclePiece A)
@[simp] lemma mem_cyclePieces_iff {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) :
    Q ∈ cyclePieces N A ↔ IsCyclePiece A Q := by unfold cyclePieces; classical simp

/-- Predicate characterizing a direct-edge piece $Q = \{e\}$ with $e \subseteq A^+$. -/
def IsDirectEdgePiece {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) : Prop :=
  ∃ e : AugEdge N, e.1 ⊆ enlargedSet A ∧ Q = {e}
lemma isDirectEdgePiece_iff {N : ℕ} (A : Finset (Fin N)) (Q : Finset (AugEdge N)) :
    IsDirectEdgePiece A Q ↔ ∃ e : AugEdge N, e.1 ⊆ enlargedSet A ∧ Q = {e} := by
  unfold IsDirectEdgePiece; rfl

lemma singleton_mem_pathPieces_of_subset_enlargedSet {N : ℕ} {A : Finset (Fin N)}
    {e : AugEdge N} (he : e.1 ⊆ enlargedSet A) : ({e} : Finset (AugEdge N)) ∈ pathPieces N A := by
  rw [mem_pathPieces_iff, isPathPiece_iff]
  obtain ⟨u, w, huw, rfl⟩ := exists_eq_mkAugEdge e
  let v : Fin 2 → Fin (N + 1) := fun j ↦ if j = 0 then u else w
  have hinj : Function.Injective v := fun j₁ j₂ h ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> simp [v, huw, huw.symm] at h ⊢
  refine ⟨1, le_rfl, v, hinj, he ((mem_mkAugEdge_iff huw).mpr (Or.inl rfl)),
    he ((mem_mkAugEdge_iff huw).mpr (Or.inr rfl)), ?_, by ext e'; simp [pathWalkEdges_def, v]⟩
  intro j hj0 hjl; fin_cases j <;> contradiction

lemma nonempty_of_mem_pieces {N : ℕ} {A : Finset (Fin N)} {Q : Finset (AugEdge N)}
    (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A) : Q.Nonempty := by
  rcases Finset.mem_union.mp hQ with hp | hc
  · obtain ⟨ℓ, hℓ, v, hinj, _, _, _, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
    rw [← Finset.card_pos, card_pathWalkEdges]; omega
  · obtain ⟨ℓ, hℓ, v, hinj, _, rfl⟩ := (mem_cyclePieces_iff A Q).mp hc
    rw [← Finset.card_pos, card_cycleWalkEdges]; omega

lemma augDegree_eq_two_of_mem_cyclePieces {N : ℕ} {A : Finset (Fin N)} {Q : Finset (AugEdge N)}
    (hQ : Q ∈ cyclePieces N A) {u : Fin (N + 1)} (hu : u ∈ augUsedVertices Q) :
    augDegree Q u = 2 := by
  obtain ⟨ℓ, hℓ, v, hinj, _, rfl⟩ := (mem_cyclePieces_iff A Q).mp hQ
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ((augUsedVertices_cycleWalkEdges hℓ v hinj) ▸ hu)
  exact augDegree_cycleWalkEdges hℓ v hinj k

lemma augDegree_le_two_of_mem_pieces {N : ℕ} {A : Finset (Fin N)} {Q : Finset (AugEdge N)}
    (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A) (u : Fin (N + 1)) : augDegree Q u ≤ 2 := by
  by_cases hu : u ∈ augUsedVertices Q
  · rcases Finset.mem_union.mp hQ with hp | hc
    · obtain ⟨ℓ, hℓ, v, hinj, _, _, _, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ((augUsedVertices_pathWalkEdges hℓ v hinj) ▸ hu)
      by_cases hk0 : k = 0
      · subst hk0; rw [augDegree_pathWalkEdges_zero hℓ]; omega
      · by_cases hkl : k = Fin.last ℓ
        · subst hkl; rw [augDegree_pathWalkEdges_last hℓ]; omega
        · rw [augDegree_pathWalkEdges_internal v hinj hk0 hkl]
    · rw [augDegree_eq_two_of_mem_cyclePieces hc hu]
  · rw [(augDegree_eq_zero_iff Q u).mpr hu]; omega

/-- Path pieces and cycle pieces are disjoint: $\mathscr P_A \cap \mathscr C_A = \varnothing$. -/
theorem disjoint_pathPieces_cyclePieces (N : ℕ) (A : Finset (Fin N)) :
    Disjoint (pathPieces N A) (cyclePieces N A) := by
  rw [Finset.disjoint_left]; intro Q hp hc
  obtain ⟨ℓ, hℓ, v, hinj, _, _, _, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
  have hv0 : v 0 ∈ augUsedVertices (pathWalkEdges v hinj) := by
    rw [augUsedVertices_pathWalkEdges hℓ]; exact Finset.mem_image_of_mem v (Finset.mem_univ 0)
  have h1 := augDegree_pathWalkEdges_zero hℓ v hinj
  have h2 := augDegree_eq_two_of_mem_cyclePieces hc hv0; omega

/-- Every used outside vertex $u \in V(Q) \cap A^c$ of a piece $Q \in \mathscr P_A \cup
\mathscr C_A$ has exact augmented degree $2$ in $Q$. -/
theorem augDegree_piece_eq_two_of_mem_outsideSet {N : ℕ} {A : Finset (Fin N)}
    {Q : Finset (AugEdge N)} (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A)
    {u : Fin (N + 1)} (hu_used : u ∈ augUsedVertices Q) (hu_out : u ∈ outsideSet A) :
    augDegree Q u = 2 := by
  rcases Finset.mem_union.mp hQ with hp | hc
  · obtain ⟨ℓ, hℓ, v, hinj, hv0, hvl, _, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ((augUsedVertices_pathWalkEdges hℓ v hinj) ▸ hu_used)
    have hnot := (mem_outsideSet_iff_notMem_enlargedSet A (v k)).mp hu_out
    exact augDegree_pathWalkEdges_internal v hinj (fun h ↦ hnot (h ▸ hv0)) (fun h ↦ hnot (h ▸ hvl))
  · exact augDegree_eq_two_of_mem_cyclePieces hc hu_used

/-- A piece $Q \in \mathscr P_A \cup \mathscr C_A$ avoids `outsideSet A` iff it is a singleton
direct edge inside `enlargedSet A`. -/
theorem augUsedVertices_inter_outsideSet_eq_empty_iff {N : ℕ} {A : Finset (Fin N)}
    {Q : Finset (AugEdge N)} (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A) :
    augUsedVertices Q ∩ outsideSet A = ∅ ↔ IsDirectEdgePiece A Q := by
  refine ⟨fun hemp ↦ ?_, ?_⟩
  · have hsub_enl : augUsedVertices Q ⊆ enlargedSet A := fun u hu ↦ by
      by_contra hnot
      exact Finset.notMem_empty u (hemp ▸ Finset.mem_inter.mpr
        ⟨hu, (mem_outsideSet_iff_notMem_enlargedSet A u).mpr hnot⟩)
    rcases Finset.mem_union.mp hQ with hp | hc
    · obtain ⟨ℓ, hℓ, v, hinj, _, _, hint, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
      by_cases hℓ1 : ℓ = 1
      · subst hℓ1; obtain ⟨e, he⟩ := Finset.card_eq_one.mp (card_pathWalkEdges v hinj)
        exact ⟨e, by simpa [he] using hsub_enl, he⟩
      · let k : Fin (ℓ + 1) := ⟨1, by omega⟩
        have hout := hint k (Fin.ne_of_val_ne (by simp [k])) (Fin.ne_of_val_ne (by simp [k]; omega))
        have hused : v k ∈ augUsedVertices (pathWalkEdges v hinj) := by
          rw [augUsedVertices_pathWalkEdges hℓ]; exact Finset.mem_image_of_mem v (Finset.mem_univ k)
        exact absurd (Finset.mem_inter.mpr ⟨hused, hout⟩) (by simp [hemp])
    · obtain ⟨ℓ, hℓ, v, hinj, hcap, rfl⟩ := (mem_cyclePieces_iff A Q).mp hc
      rw [augUsedVertices_cycleWalkEdges hℓ] at hsub_enl
      rw [Finset.inter_eq_left.mpr hsub_enl, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin] at hcap; omega
  · rintro ⟨e, he, rfl⟩; ext u
    simp only [augUsedVertices_singleton, Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    exact fun hu hout ↦ (mem_outsideSet_iff_notMem_enlargedSet A u).mp hout (he hu)

/-- Every non-direct piece $Q \in \mathscr P_A \cup \mathscr C_A$ meeting `outsideSet A` contains
at least one original edge (`1 ≤ origEdgeCount Q`). -/
theorem one_le_origEdgeCount_of_outsideSet_nonempty {N : ℕ} {A : Finset (Fin N)}
    {Q : Finset (AugEdge N)} (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A)
    (hne : (augUsedVertices Q ∩ outsideSet A).Nonempty) : 1 ≤ origEdgeCount Q := by
  have hpart := augDegree_zero_add_origEdgeCount Q
  rcases Finset.mem_union.mp hQ with hp | hc
  · obtain ⟨ℓ, hℓ, v, hinj, hv0, hvl, hint, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hlt; obtain rfl : ℓ = 1 := by omega
      obtain ⟨u, hu⟩ := hne; rw [Finset.mem_inter, augUsedVertices_pathWalkEdges le_rfl] at hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu.1
      have hnot := (mem_outsideSet_iff_notMem_enlargedSet A (v k)).mp hu.2
      fin_cases k
      · exact hnot hv0
      · exact hnot hvl
    have hcard := card_pathWalkEdges v hinj
    have hd0 : augDegree (pathWalkEdges v hinj) 0 ≤ 1 := by
      by_cases h0 : (0 : Fin (N + 1)) ∈ augUsedVertices (pathWalkEdges v hinj)
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ((augUsedVertices_pathWalkEdges hℓ v hinj) ▸ h0)
        by_cases hk0 : k = 0
        · subst hk0; rw [← hk, augDegree_pathWalkEdges_zero hℓ]
        · by_cases hkl : k = Fin.last ℓ
          · subst hkl; rw [← hk, augDegree_pathWalkEdges_last hℓ]
          · exact absurd (hk ▸ hint k hk0 hkl) (zero_notMem_outsideSet A)
      · rw [(augDegree_eq_zero_iff _ _).mpr h0]; omega
    omega
  · have hdeg := augDegree_le_two_of_mem_pieces (Finset.mem_union_right _ hc) 0
    obtain ⟨ℓ, hℓ, v, hinj, _, rfl⟩ := (mem_cyclePieces_iff A Q).mp hc
    rw [card_cycleWalkEdges hℓ] at hpart; omega

end PathAndCyclePieces

section DecompositionAndConverse

private lemma pathEdgeAt_mem {N ℓ : ℕ} (v : Fin (ℓ + 1) → Fin (N + 1))
    (hinj : Function.Injective v) (j : Fin ℓ) : pathEdgeAt v hinj j ∈ pathWalkEdges v hinj :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)
private lemma cycleEdgeAt_mem {N ℓ : ℕ} (hℓ : 3 ≤ ℓ) (v : Fin ℓ → Fin (N + 1))
    (hinj : Function.Injective v) (j : Fin ℓ) :
    cycleEdgeAt hℓ v hinj j ∈ cycleWalkEdges hℓ v hinj :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

private lemma mem_of_sub_of_augDegree_eq_two {N : ℕ} {A : Finset (Fin N)}
    {Q₀ Q : Finset (AugEdge N)} (hsub : Q₀ ⊆ Q) (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A)
    {u : Fin (N + 1)} (hd : augDegree Q₀ u = 2) {e : AugEdge N} (he : e ∈ Q) (hu : u ∈ e.1) :
    e ∈ Q₀ := by
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub)
    (by rw [← augDegree_def, ← augDegree_def, hd]; exact augDegree_le_two_of_mem_pieces hQ u)
  exact (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨he, hu⟩)).1

private lemma endpoints_subset_used_inter_enlarged {N ℓ : ℕ} {A : Finset (Fin N)} (hℓ : 1 ≤ ℓ)
    {v : Fin (ℓ + 1) → Fin (N + 1)} (hinj : Function.Injective v)
    (hv0 : v 0 ∈ enlargedSet A) (hvl : v (Fin.last ℓ) ∈ enlargedSet A) :
    ({v 0, v (Fin.last ℓ)} : Finset (Fin (N + 1))) ⊆
      augUsedVertices (pathWalkEdges v hinj) ∩ enlargedSet A := fun x hx ↦ by
  rw [augUsedVertices_pathWalkEdges hℓ]
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ 0), hv0⟩
  · obtain rfl := Finset.mem_singleton.mp hx'
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ (Fin.last ℓ)), hvl⟩

/-- No piece in $\mathscr P_A \cup \mathscr C_A$ is a proper subset of another piece. -/
lemma piece_subset_piece_eq {N : ℕ} {A : Finset (Fin N)} {Q₀ Q : Finset (AugEdge N)}
    (hQ₀ : Q₀ ∈ pathPieces N A ∪ cyclePieces N A)
    (hQ : Q ∈ pathPieces N A ∪ cyclePieces N A) (hsub : Q₀ ⊆ Q) : Q₀ = Q := by
  rcases Finset.mem_union.mp hQ₀ with hp0 | hc0 <;> rcases Finset.mem_union.mp hQ with hp | hc
  · obtain ⟨ℓ, hℓ, v, hinj, hv0, hvl, _, rfl⟩ := (mem_pathPieces_iff A Q₀).mp hp0
    obtain ⟨m, hm, w, hwinj, hw0, hwm, hwint, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
    have hpair_sub : ({v 0, v (Fin.last ℓ)} : Finset (Fin (N + 1))) ⊆ {w 0, w (Fin.last m)} := by
      intro x hx
      obtain ⟨hx_u0, hx_enl⟩ :=
        Finset.mem_inter.mp (endpoints_subset_used_inter_enlarged hℓ hinj hv0 hvl hx)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp
        ((augUsedVertices_pathWalkEdges hm w hwinj) ▸ augUsedVertices_mono hsub hx_u0)
      by_cases hk0 : k = 0; · subst hk0; simp
      by_cases hkl : k = Fin.last m; · subst hkl; simp
      exact absurd hx_enl ((mem_outsideSet_iff_notMem_enlargedSet A (w k)).mp (hwint k hk0 hkl))
    have hpair_eq : ({v 0, v (Fin.last ℓ)} : Finset (Fin (N + 1))) = {w 0, w (Fin.last m)} :=
      Finset.eq_of_subset_of_card_le hpair_sub (by
        rw [Finset.card_pair (hinj.ne (Fin.ne_of_val_ne (by simp; omega))),
          Finset.card_pair (hwinj.ne (Fin.ne_of_val_ne (by simp; omega)))])
    have hw0_used : w 0 ∈ augUsedVertices (pathWalkEdges v hinj) :=
      (Finset.mem_inter.mp
        (endpoints_subset_used_inter_enlarged hℓ hinj hv0 hvl (by rw [hpair_eq]; simp))).1
    have hall : ∀ t : ℕ, (ht : t < m) → pathEdgeAt w hwinj ⟨t, ht⟩ ∈ pathWalkEdges v hinj := by
      intro t; induction t with
      | zero =>
        intro ht
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hsub)
          (by rw [← augDegree_def, ← augDegree_def, augDegree_pathWalkEdges_zero hm w hwinj]
              exact (augDegree_pos_iff _ _).mpr hw0_used)
        exact (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr
          ⟨pathEdgeAt_mem w hwinj ⟨0, ht⟩, by simp [pathEdgeAt]⟩)).1
      | succ t ih =>
        intro ht1; let k : Fin (m + 1) := ⟨t + 1, by omega⟩
        have hwk_used : w k ∈ augUsedVertices (pathWalkEdges v hinj) :=
          (mem_augUsedVertices_iff _ _).mpr ⟨_, ih (by omega), by simp [pathEdgeAt, k]⟩
        have hwk_out := hwint k (Fin.ne_of_val_ne (by simp [k]))
          (Fin.ne_of_val_ne (by simp [k]; omega))
        exact mem_of_sub_of_augDegree_eq_two hsub hQ
          (augDegree_piece_eq_two_of_mem_outsideSet (Finset.mem_union_left _ hp0) hwk_used hwk_out)
          (pathEdgeAt_mem w hwinj ⟨t + 1, ht1⟩) (by simp [pathEdgeAt, k])
    refine Finset.Subset.antisymm hsub fun e he ↦ ?_
    rw [pathWalkEdges_def] at he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact hall j.1 j.isLt
  · obtain ⟨ℓ, hℓ, v, hinj, hv0, hvl, _, rfl⟩ := (mem_pathPieces_iff A Q₀).mp hp0
    obtain ⟨m, hm, w, hwinj, hcap, rfl⟩ := (mem_cyclePieces_iff A Q).mp hc
    have hsub2 : ({v 0, v (Fin.last ℓ)} : Finset (Fin (N + 1))) ⊆
        (Finset.univ.image w) ∩ enlargedSet A := fun x hx ↦ by
      obtain ⟨hu, he⟩ :=
        Finset.mem_inter.mp (endpoints_subset_used_inter_enlarged hℓ hinj hv0 hvl hx)
      rw [← augUsedVertices_cycleWalkEdges hm w hwinj]
      exact Finset.mem_inter.mpr ⟨augUsedVertices_mono hsub hu, he⟩
    have h2 := Finset.card_le_card hsub2
    rw [Finset.card_pair (hinj.ne (Fin.ne_of_val_ne (by simp; omega)))] at h2; omega
  · obtain ⟨m, hm, w, hwinj, _, _, _, rfl⟩ := (mem_pathPieces_iff A Q).mp hp
    obtain ⟨u₀, hu₀_used0⟩ :=
      augUsedVertices_nonempty_of_nonempty (nonempty_of_mem_pieces (Finset.mem_union_right _ hc0))
    obtain ⟨k_init, _, rfl⟩ := Finset.mem_image.mp
      ((augUsedVertices_pathWalkEdges hm w hwinj) ▸ augUsedVertices_mono hsub hu₀_used0)
    let S := Finset.univ.filter fun k : Fin (m + 1) ↦ w k ∈ augUsedVertices Q₀
    have hSne : S.Nonempty := ⟨k_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀_used0⟩⟩
    let k₀ := S.min' hSne
    have hk₀_mem : w k₀ ∈ augUsedVertices Q₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hd2 := augDegree_eq_two_of_mem_cyclePieces hc0 hk₀_mem
    have hle : 2 ≤ augDegree (pathWalkEdges w hwinj) (w k₀) := by
      rw [← hd2, augDegree_def, augDegree_def]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have hk₀_pos : 0 < k₀.1 := Nat.pos_of_ne_zero fun h ↦ by
      rw [show k₀ = 0 from Fin.ext h, augDegree_pathWalkEdges_zero hm] at hle; omega
    have hk₀_lt : k₀.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k₀.isLt) fun h ↦ by
      rw [show k₀ = Fin.last m from Fin.ext h, augDegree_pathWalkEdges_last hm] at hle; omega
    let j_prev : Fin m := ⟨k₀.1 - 1, by omega⟩
    have he_prev : pathEdgeAt w hwinj j_prev ∈ Q₀ :=
      mem_of_sub_of_augDegree_eq_two hsub hQ hd2 (pathEdgeAt_mem w hwinj j_prev)
        (by simp [pathEdgeAt, show j_prev.succ = k₀ from Fin.ext (by simp [j_prev]; omega)])
    have hcast_used : w j_prev.castSucc ∈ augUsedVertices Q₀ :=
      (mem_augUsedVertices_iff _ _).mpr ⟨_, he_prev, by simp [pathEdgeAt]⟩
    have hmin := Finset.min'_le S j_prev.castSucc
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcast_used⟩)
    change k₀ ≤ j_prev.castSucc at hmin
    rw [Fin.le_iff_val_le_val] at hmin; simp [j_prev] at hmin; omega
  · obtain ⟨m, hm, w, hwinj, _, rfl⟩ := (mem_cyclePieces_iff A Q).mp hc
    obtain ⟨u₀, hu₀_used0⟩ :=
      augUsedVertices_nonempty_of_nonempty (nonempty_of_mem_pieces (Finset.mem_union_right _ hc0))
    obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp
      ((augUsedVertices_cycleWalkEdges hm w hwinj) ▸ augUsedVertices_mono hsub hu₀_used0)
    let idx (t : ℕ) : Fin m := ⟨(k₀.1 + t) % m, Nat.mod_lt _ (by omega)⟩
    have hall : ∀ t : ℕ,
        w (idx t) ∈ augUsedVertices Q₀ ∧ cycleEdgeAt hm w hwinj (idx t) ∈ Q₀ := by
      intro t; induction t with
      | zero =>
        rw [show idx 0 = k₀ from Fin.ext (by simp [idx, Nat.mod_eq_of_lt k₀.isLt])]
        exact ⟨hu₀_used0, mem_of_sub_of_augDegree_eq_two hsub hQ
          (augDegree_eq_two_of_mem_cyclePieces hc0 hu₀_used0)
          (cycleEdgeAt_mem hm w hwinj k₀) (by simp [cycleEdgeAt])⟩
      | succ t ih =>
        have hnext : cycleNext hm (idx t) = idx (t + 1) := by ext; simp [cycleNext, idx, add_assoc]
        have hw_next : w (idx (t + 1)) ∈ augUsedVertices Q₀ :=
          (mem_augUsedVertices_iff _ _).mpr ⟨_, ih.2, by rw [← hnext]; simp [cycleEdgeAt]⟩
        exact ⟨hw_next, mem_of_sub_of_augDegree_eq_two hsub hQ
          (augDegree_eq_two_of_mem_cyclePieces hc0 hw_next)
          (cycleEdgeAt_mem hm w hwinj (idx (t + 1))) (by simp [cycleEdgeAt])⟩
    refine Finset.Subset.antisymm hsub fun e he ↦ ?_
    rw [cycleWalkEdges_def] at he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    have hj : idx (j.1 + m - k₀.1) = j := by
      ext; simp [idx, show k₀.1 + (j.1 + m - k₀.1) = j.1 + m by omega, Nat.mod_eq_of_lt j.isLt]
    simpa [cycleEdgeAt, hj] using (hall (j.1 + m - k₀.1)).2

private lemma mem_of_piece_subset {N : ℕ} {A : Finset (Fin N)}
    {𝒬 : Finset (Finset (AugEdge N))} {H Q₀ : Finset (AugEdge N)}
    (h𝒬 : 𝒬 ⊆ pathPieces N A ∪ cyclePieces N A) (hcov : 𝒬.biUnion id = H)
    (hsep : ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ≠ Q' → augUsedVertices Q ∩ augUsedVertices Q' ⊆ enlargedSet A)
    (hQ₀ : Q₀ ∈ pathPieces N A ∪ cyclePieces N A) (hQ₀H : Q₀ ⊆ H) : Q₀ ∈ 𝒬 := by
  have hglue : ∀ {Q₁ Q₂ : Finset (AugEdge N)} {e₁ e₂ : AugEdge N} {u : Fin (N + 1)},
      Q₁ ∈ 𝒬 → Q₂ ∈ 𝒬 → e₁ ∈ Q₁ → e₂ ∈ Q₂ → u ∈ outsideSet A →
        u ∈ e₁.1 → u ∈ e₂.1 → Q₁ = Q₂ := fun h1 h2 he1 he2 huout hu1 hu2 ↦ by
    by_contra hne
    exact (mem_outsideSet_iff_notMem_enlargedSet A _).mp huout (hsep _ h1 _ h2 hne
      (Finset.mem_inter.mpr ⟨(mem_augUsedVertices_iff _ _).mpr ⟨_, he1, hu1⟩,
        (mem_augUsedVertices_iff _ _).mpr ⟨_, he2, hu2⟩⟩))
  rcases Finset.mem_union.mp hQ₀ with hp0 | hc0
  · obtain ⟨ℓ, hℓ, v, hinj, _, _, hint, rfl⟩ := (mem_pathPieces_iff A Q₀).mp hp0
    obtain ⟨Q, hQ_mem, he0_Q⟩ := Finset.mem_biUnion.mp
      (hcov ▸ hQ₀H (pathEdgeAt_mem v hinj ⟨0, by omega⟩))
    have hall : ∀ t : ℕ, (ht : t < ℓ) → pathEdgeAt v hinj ⟨t, ht⟩ ∈ Q := by
      intro t; induction t with
      | zero => intro _; exact he0_Q
      | succ t ih =>
        intro ht1
        obtain ⟨Q', hQ'_mem, he_Q'⟩ := Finset.mem_biUnion.mp
          (hcov ▸ hQ₀H (pathEdgeAt_mem v hinj ⟨t + 1, ht1⟩))
        let k : Fin (ℓ + 1) := ⟨t + 1, by omega⟩
        have hk_out := hint k (Fin.ne_of_val_ne (by simp [k]))
          (Fin.ne_of_val_ne (by simp [k]; omega))
        exact hglue hQ_mem hQ'_mem (ih (by omega)) he_Q' hk_out
          (by simp [pathEdgeAt, k]) (by simp [pathEdgeAt, k]) ▸ he_Q'
    refine piece_subset_piece_eq hQ₀ (h𝒬 hQ_mem) (fun e he ↦ ?_) ▸ hQ_mem
    rw [pathWalkEdges_def] at he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    exact hall j.1 j.isLt
  · obtain ⟨ℓ, hℓ, v, hinj, hcap, rfl⟩ := (mem_cyclePieces_iff A Q₀).mp hc0
    obtain ⟨k₀, hk₀_out⟩ : ∃ k₀ : Fin ℓ, ∀ k : Fin ℓ, k ≠ k₀ → v k ∈ outsideSet A := by
      by_cases hex : ∃ k₀ : Fin ℓ, v k₀ ∈ enlargedSet A
      · obtain ⟨k₀, hk₀⟩ := hex; refine ⟨k₀, fun k hne ↦ ?_⟩
        rw [mem_outsideSet_iff_notMem_enlargedSet]; intro hk_enl
        have hsub2 : ({v k₀, v k} : Finset (Fin (N + 1))) ⊆
            (Finset.univ.image v) ∩ enlargedSet A := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ k₀), hk₀⟩
          · obtain rfl := Finset.mem_singleton.mp hx'
            exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ k), hk_enl⟩
        have h2 := Finset.card_le_card hsub2
        rw [Finset.card_pair (hinj.ne hne.symm)] at h2; omega
      · push Not at hex
        exact ⟨⟨0, by omega⟩, fun k _ ↦ (mem_outsideSet_iff_notMem_enlargedSet A (v k)).mpr (hex k)⟩
    let idx (t : ℕ) : Fin ℓ := ⟨(k₀.1 + t) % ℓ, Nat.mod_lt _ (by omega)⟩
    obtain ⟨Q, hQ_mem, he0_Q⟩ := Finset.mem_biUnion.mp
      (hcov ▸ hQ₀H (cycleEdgeAt_mem hℓ v hinj (idx 0)))
    have hall : ∀ t : ℕ, t < ℓ → cycleEdgeAt hℓ v hinj (idx t) ∈ Q := by
      intro t; induction t with
      | zero => intro _; exact he0_Q
      | succ t ih =>
        intro ht1
        obtain ⟨Q', hQ'_mem, he_Q'⟩ := Finset.mem_biUnion.mp
          (hcov ▸ hQ₀H (cycleEdgeAt_mem hℓ v hinj (idx (t + 1))))
        have hidx_ne : idx (t + 1) ≠ k₀ := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [idx] at hv
          by_cases hlt : k₀.1 + (t + 1) < ℓ
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · rw [show k₀.1 + (t + 1) = (k₀.1 + (t + 1) - ℓ) + ℓ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show k₀.1 + (t + 1) - ℓ < ℓ by omega)] at hv; omega
        have hnext : cycleNext hℓ (idx t) = idx (t + 1) := by ext; simp [cycleNext, idx, add_assoc]
        exact hglue hQ_mem hQ'_mem (ih (by omega)) he_Q' (hk₀_out _ hidx_ne)
          (by rw [← hnext]; simp [cycleEdgeAt]) (by simp [cycleEdgeAt]) ▸ he_Q'
    refine piece_subset_piece_eq hQ₀ (h𝒬 hQ_mem) (fun e he ↦ ?_) ▸ hQ_mem
    rw [cycleWalkEdges_def] at he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    have hj : idx ((j.1 + ℓ - k₀.1) % ℓ) = j := by
      ext
      have hmod : (k₀.1 + (j.1 + ℓ - k₀.1) % ℓ) % ℓ = (k₀.1 + (j.1 + ℓ - k₀.1)) % ℓ :=
        Nat.add_mod k₀.1 _ ℓ ▸ by simp [Nat.add_mod]
      simp [idx, hmod, show k₀.1 + (j.1 + ℓ - k₀.1) = j.1 + ℓ by omega, Nat.mod_eq_of_lt j.isLt]
    simpa [cycleEdgeAt, hj] using hall ((j.1 + ℓ - k₀.1) % ℓ) (Nat.mod_lt _ (by omega))

private def snocWalk {N m : ℕ} (v : Fin (m + 1) → Fin (N + 1)) (w : Fin (N + 1))
    (k : Fin (m + 2)) : Fin (N + 1) := if hk : k.1 < m + 1 then v ⟨k.1, hk⟩ else w

private lemma snocWalk_injective {N m : ℕ} {v : Fin (m + 1) → Fin (N + 1)}
    (hinj : Function.Injective v) {w : Fin (N + 1)} (hw : ∀ k : Fin (m + 1), v k ≠ w) :
    Function.Injective (snocWalk v w) := fun k₁ k₂ h ↦ by
  by_cases h1 : k₁.1 < m + 1 <;> by_cases h2 : k₂.1 < m + 1 <;>
    simp only [snocWalk, h1, h2, ↓reduceDIte] at h
  · exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) (hinj h))
  · exact absurd h (hw ⟨k₁.1, h1⟩)
  · exact absurd h.symm (hw ⟨k₂.1, h2⟩)
  · ext; omega

private lemma pathWalkEdges_snocWalk {N m : ℕ} {v : Fin (m + 1) → Fin (N + 1)}
    (hinj : Function.Injective v) {w : Fin (N + 1)} (hw : ∀ k : Fin (m + 1), v k ≠ w) :
    pathWalkEdges (snocWalk v w) (snocWalk_injective hinj hw) =
      insert (mkAugEdge (hw (Fin.last m))) (pathWalkEdges v hinj) := by
  ext e
  simp only [pathWalkEdges_def, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl⟩; by_cases hj : j.1 < m
    · exact Or.inr ⟨⟨j.1, hj⟩, Subtype.ext (by
        simp [mkAugEdge_val, snocWalk, show j.1 < m + 1 by omega, show j.1 + 1 < m + 1 by omega])⟩
    · exact Or.inl (Subtype.ext (by
        simp [mkAugEdge_val, snocWalk, show j.1 = m by omega, Fin.last]))
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨⟨m, by omega⟩, Subtype.ext (by simp [mkAugEdge_val, snocWalk, Fin.last])⟩
    · refine ⟨⟨j.1, by omega⟩, Subtype.ext ?_⟩
      have h1 : j.1 < m + 1 := by omega
      have h2 : j.1 + 1 < m + 1 := Nat.add_lt_add_right j.isLt 1
      have hc : (⟨j.1, h1⟩ : Fin (m + 1)) = j.castSucc := rfl
      have hs : (⟨j.1 + 1, h2⟩ : Fin (m + 1)) = j.succ := rfl
      simp [mkAugEdge_val, snocWalk, h1, h2, hc, hs]

private lemma exists_peel_piece {N : ℕ} {A : Finset (Fin N)} {H : Finset (AugEdge N)}
    (hdeg : ∀ u ∈ outsideSet A, u ∈ augUsedVertices H → augDegree H u = 2)
    (hno_dir : ∀ e ∈ H, ¬ (e.1 ⊆ enlargedSet A)) (hne : H.Nonempty) :
    ∃ Q ∈ pathPieces N A ∪ cyclePieces N A, Q ⊆ H := by
  classical
  obtain ⟨r, hr_used, hr_max⟩ : ∃ r ∈ augUsedVertices H,
      ∀ w ∈ augUsedVertices H, w ∈ enlargedSet A → r ∈ enlargedSet A := by
    by_cases henl : (augUsedVertices H ∩ enlargedSet A).Nonempty
    · obtain ⟨r, hr⟩ := henl
      exact ⟨r, (Finset.mem_inter.mp hr).1, fun _ _ _ ↦ (Finset.mem_inter.mp hr).2⟩
    · obtain ⟨r, hr⟩ := augUsedVertices_nonempty_of_nonempty hne
      exact ⟨r, hr, fun w hw hwe ↦ absurd ⟨w, Finset.mem_inter.mpr ⟨hw, hwe⟩⟩ henl⟩
  let trailProp (m : ℕ) : Prop :=
    ∃ (v : Fin (m + 1) → Fin (N + 1)) (hinj : Function.Injective v),
      v 0 = r ∧ (∀ k : Fin (m + 1), k ≠ 0 → v k ∈ outsideSet A) ∧ pathWalkEdges v hinj ⊆ H
  have htrail1 : trailProp 1 := by
    obtain ⟨e₀, he₀, hr_e₀⟩ := (mem_augUsedVertices_iff H r).mp hr_used
    obtain ⟨u₁, hru₁, _, he₁⟩ := exists_adj_mkAugEdge he₀ hr_e₀
    have hu₁_out : u₁ ∈ outsideSet A :=
      (mem_outsideSet_iff_notMem_enlargedSet A u₁).mpr fun hu₁_enl ↦ by
        have hr_enl := hr_max u₁
          ((mem_augUsedVertices_iff _ _).mpr ⟨_, he₁, (mem_mkAugEdge_iff hru₁).mpr (Or.inr rfl)⟩)
          hu₁_enl
        exact hno_dir _ he₁ fun x hx ↦ by
          rcases (mem_mkAugEdge_iff hru₁).mp hx with rfl | rfl <;> assumption
    let v : Fin 2 → Fin (N + 1) := fun k ↦ if k = 0 then r else u₁
    have hinj : Function.Injective v := fun k₁ k₂ h ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp [v, hru₁, hru₁.symm] at h ⊢
    refine ⟨v, hinj, rfl, fun k hk0 ↦ ?_, fun e he ↦ ?_⟩
    · fin_cases k
      · contradiction
      · exact hu₁_out
    · rw [pathWalkEdges_def] at he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      fin_cases j; simpa [v] using he₁
  have htrail_le : ∀ m : ℕ, trailProp m → m ≤ N := by
    rintro m ⟨v, hinj, _, _, _⟩; have := Fintype.card_le_of_injective v hinj; simp at this; omega
  let S := (Finset.Icc 1 N).filter trailProp
  have hSne : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, htrail_le 1 htrail1⟩, htrail1⟩⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, S.max' hSne = m := ⟨_, rfl⟩
  have hm_mem : m ∈ Finset.Icc 1 N ∧ trailProp m :=
    Finset.mem_filter.mp (hm_eq ▸ Finset.max'_mem S hSne)
  have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
  have hm_not_succ : ¬ trailProp (m + 1) := fun hsucc ↦ by
    have hle := hm_eq ▸ Finset.le_max' S (m + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, htrail_le (m + 1) hsucc⟩, hsucc⟩)
    omega
  obtain ⟨v, hinj, hv0, hv_out, hP_sub⟩ := hm_mem.2
  let P := pathWalkEdges v hinj; let um := v (Fin.last m)
  have hum_out : um ∈ outsideSet A := hv_out (Fin.last m) (Fin.ne_of_val_ne (by simp; omega))
  have hum_usedP : um ∈ augUsedVertices P := by
    rw [augUsedVertices_pathWalkEdges hm_ge1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ (Fin.last m))
  have hdiff_ne : ((H.filter fun e ↦ um ∈ e.1) \ (P.filter fun e ↦ um ∈ e.1)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hP_sub),
      ← augDegree_def, ← augDegree_def, hdeg um hum_out (augUsedVertices_mono hP_sub hum_usedP),
      augDegree_pathWalkEdges_last hm_ge1 v hinj]; omega
  obtain ⟨enext, henext⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at henext
  have henext_notP : enext ∉ P := fun h ↦ henext.2 ⟨h, henext.1.2⟩
  obtain ⟨w, huw, rfl, henext_H⟩ := exists_adj_mkAugEdge henext.1.1 henext.1.2
  have hw_not_pos : ∀ k : Fin (m + 1), k ≠ 0 → v k ≠ w := by
    intro k hk0 hvk; subst hvk
    by_cases hkl : k = Fin.last m
    · exact huw (congrArg v hkl.symm)
    · have hdegP2 : augDegree P (v k) = 2 := augDegree_pathWalkEdges_internal v hinj hk0 hkl
      have hdegH2 : augDegree H (v k) = 2 := hdeg (v k) (hv_out k hk0) (augUsedVertices_mono hP_sub
        (by rw [augUsedVertices_pathWalkEdges hm_ge1]
            exact Finset.mem_image_of_mem v (Finset.mem_univ k)))
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hP_sub)
        (by rw [← augDegree_def, ← augDegree_def, hdegP2, hdegH2])
      exact henext_notP (Finset.mem_filter.mp
        (heq ▸ Finset.mem_filter.mpr ⟨henext_H, (mem_mkAugEdge_iff huw).mpr (Or.inr rfl)⟩)).1
  by_cases hwr : w = r
  · subst hwr
    have hm2 : 2 ≤ m := by
      by_contra hlt; obtain rfl : m = 1 := by omega
      refine henext_notP (by
        rw [show P = pathWalkEdges v hinj from rfl, pathWalkEdges_def]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0,
          Subtype.ext (by simp [mkAugEdge_val, hv0, um, Fin.last, Finset.pair_comm])⟩)
    have hℓ3 : 3 ≤ m + 1 := by omega
    have hcyc_eq : cycleWalkEdges hℓ3 v hinj = insert (mkAugEdge huw) P := by
      ext e; simp only [cycleWalkEdges_def, P, pathWalkEdges_def, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩; by_cases hj : j.1 < m
        · exact Or.inr ⟨⟨j.1, hj⟩, Subtype.ext (by
            simp [mkAugEdge_val, cycleNext, Nat.mod_eq_of_lt (show j.1 + 1 < m + 1 by omega)])⟩
        · left
          have hj_last : j = Fin.last m := Fin.ext (by simp [Fin.last]; have := j.isLt; omega)
          have hstep : cycleNext hℓ3 (Fin.last m) = 0 := by ext; simp [cycleNext]
          exact Subtype.ext (by rw [mkAugEdge_val, mkAugEdge_val, hj_last, hstep, hv0])
      · rintro (rfl | ⟨j, rfl⟩)
        · have hstep : cycleNext hℓ3 (Fin.last m) = 0 := by ext; simp [cycleNext]
          exact ⟨Fin.last m, Subtype.ext (by rw [mkAugEdge_val, mkAugEdge_val, hstep, hv0])⟩
        · have hlt1 : j.1 + 1 < m + 1 := Nat.add_lt_add_right j.isLt 1
          have hc : (⟨j.1, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
          have hs : cycleNext hℓ3 j.castSucc = j.succ :=
            Fin.ext (by simp [cycleNext, Nat.mod_eq_of_lt hlt1])
          exact ⟨⟨j.1, by omega⟩, Subtype.ext (by rw [mkAugEdge_val, mkAugEdge_val, hc, hs])⟩
    refine ⟨cycleWalkEdges hℓ3 v hinj, Finset.mem_union_right _ ?_,
      hcyc_eq ▸ Finset.insert_subset henext_H hP_sub⟩
    rw [mem_cyclePieces_iff, isCyclePiece_iff]; refine ⟨m + 1, hℓ3, v, hinj, ?_, rfl⟩
    refine le_trans (Finset.card_le_card (s := _ ∩ _) (t := {v 0}) fun x hx ↦ ?_) (by simp)
    obtain ⟨himg, henl⟩ := Finset.mem_inter.mp hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
    by_cases hk0 : k = 0; · subst hk0; simp
    exact absurd henl ((mem_outsideSet_iff_notMem_enlargedSet A (v k)).mp (hv_out k hk0))
  · have hw_no_v : ∀ k : Fin (m + 1), v k ≠ w := fun k ↦
      if hk0 : k = 0 then hk0 ▸ hv0 ▸ Ne.symm hwr else hw_not_pos k hk0
    have hw_enl : w ∈ enlargedSet A := by
      by_contra hw_not_enl
      have hw_out := (mem_outsideSet_iff_notMem_enlargedSet A w).mpr hw_not_enl
      refine hm_not_succ ⟨snocWalk v w, snocWalk_injective hinj hw_no_v, by simp [snocWalk, hv0],
        fun k hk0 ↦ ?_,
        pathWalkEdges_snocWalk hinj hw_no_v ▸ Finset.insert_subset henext_H hP_sub⟩
      simp only [snocWalk]; split_ifs with hlt
      · exact hv_out ⟨k.1, hlt⟩ fun h ↦ hk0 (Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h))
      · exact hw_out
    have hr_enl : r ∈ enlargedSet A := hr_max w ((mem_augUsedVertices_iff _ _).mpr
      ⟨_, henext_H, (mem_mkAugEdge_iff huw).mpr (Or.inr rfl)⟩) hw_enl
    refine ⟨pathWalkEdges (snocWalk v w) (snocWalk_injective hinj hw_no_v),
      Finset.mem_union_left _ ?_,
      pathWalkEdges_snocWalk hinj hw_no_v ▸ Finset.insert_subset henext_H hP_sub⟩
    rw [mem_pathPieces_iff, isPathPiece_iff]
    refine ⟨m + 1, by omega, snocWalk v w, snocWalk_injective hinj hw_no_v,
      by simp [snocWalk, hv0, hr_enl], by simp [snocWalk, Fin.last, hw_enl], fun k hk0 hkl ↦ ?_,
      rfl⟩
    have hklt : k.1 < m + 1 :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) fun h ↦ hkl (Fin.ext h)
    simp only [snocWalk, hklt, ↓reduceDIte]
    exact hv_out ⟨k.1, hklt⟩ fun h ↦ hk0 (Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) h))

private def IsPieceDecomp {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N))
    (𝒬 : Finset (Finset (AugEdge N))) : Prop :=
  𝒬 ⊆ pathPieces N A ∪ cyclePieces N A ∧
    (𝒬 : Set (Finset (AugEdge N))).PairwiseDisjoint id ∧
    𝒬.biUnion id = H ∧
    ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ≠ Q' → augUsedVertices Q ∩ augUsedVertices Q' ⊆ enlargedSet A

/-- General existence and uniqueness of path/cycle decomposition for any augmented edge set $H$
whose used outside vertices all have degree $2$. -/
theorem existsUnique_piece_decomposition {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N))
    (hdeg : ∀ u ∈ outsideSet A, u ∈ augUsedVertices H → augDegree H u = 2) :
    ∃! 𝒬 : Finset (Finset (AugEdge N)),
      𝒬 ⊆ pathPieces N A ∪ cyclePieces N A ∧
      (𝒬 : Set (Finset (AugEdge N))).PairwiseDisjoint id ∧
      𝒬.biUnion id = H ∧
      ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ≠ Q' → augUsedVertices Q ∩ augUsedVertices Q' ⊆ enlargedSet A := by
  classical
  have hex : ∀ n : ℕ, ∀ H' : Finset (AugEdge N), H'.card = n →
      (∀ u ∈ outsideSet A, u ∈ augUsedVertices H' → augDegree H' u = 2) →
      ∃ 𝒬, IsPieceDecomp A H' 𝒬 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H' hcard hdeg'
      by_cases hemp : H' = ∅
      · subst hemp; refine ⟨∅, by simp, ?_, by simp, by simp⟩; simp [Set.PairwiseDisjoint]
      · obtain ⟨Q, hQ_mem, hQ_sub⟩ : ∃ Q ∈ pathPieces N A ∪ cyclePieces N A, Q ⊆ H' := by
          by_cases hdir : ∃ e ∈ H', e.1 ⊆ enlargedSet A
          · obtain ⟨e, he, hsub⟩ := hdir
            exact ⟨{e}, Finset.mem_union_left _
              (singleton_mem_pathPieces_of_subset_enlargedSet hsub),
              Finset.singleton_subset_iff.mpr he⟩
          · push Not at hdir
            exact exists_peel_piece hdeg' hdir (Finset.nonempty_iff_ne_empty.mpr hemp)
        let H'' := H' \ Q
        have hlt_card : H''.card < n := by
          rw [← hcard]
          have hpos : 0 < Q.card := Finset.card_pos.mpr (nonempty_of_mem_pieces hQ_mem)
          have hadd := Finset.card_sdiff_add_card_eq_card hQ_sub
          change H''.card + Q.card = H'.card at hadd; omega
        have hdisj_QH : Disjoint Q H'' := disjoint_sdiff_self_right
        have hunion_QH : Q ∪ H'' = H' := Finset.union_sdiff_of_subset hQ_sub
        have hno_share : augUsedVertices Q ∩ augUsedVertices H'' ⊆ enlargedSet A := fun u hu ↦ by
          obtain ⟨huQ, huH''⟩ := Finset.mem_inter.mp hu; by_contra hu_not_enl
          have hu_out := (mem_outsideSet_iff_notMem_enlargedSet A u).mpr hu_not_enl
          have hadd := augDegree_union_of_disjoint hdisj_QH u
          rw [hunion_QH, hdeg' u hu_out (augUsedVertices_mono hQ_sub huQ),
            augDegree_piece_eq_two_of_mem_outsideSet hQ_mem huQ hu_out] at hadd
          exact (augDegree_eq_zero_iff H'' u).mp (by omega) huH''
        have hdeg'' : ∀ u ∈ outsideSet A, u ∈ augUsedVertices H'' → augDegree H'' u = 2 := by
          intro u hu_out hu_H''
          have hu_notQ : u ∉ augUsedVertices Q := fun huQ ↦
            (mem_outsideSet_iff_notMem_enlargedSet A u).mp hu_out
              (hno_share (Finset.mem_inter.mpr ⟨huQ, hu_H''⟩))
          have hadd := augDegree_union_of_disjoint hdisj_QH u
          rw [hunion_QH, hdeg' u hu_out (augUsedVertices_mono sdiff_subset hu_H''),
            (augDegree_eq_zero_iff Q u).mpr hu_notQ, zero_add] at hadd
          exact hadd.symm
        obtain ⟨𝒬'', h1, h2, h3, h4⟩ := ih H''.card hlt_card H'' rfl hdeg''
        refine ⟨insert Q 𝒬'', Finset.insert_subset hQ_mem h1, ?_,
          by rw [Finset.biUnion_insert, id, h3, hunion_QH], ?_⟩
        · rw [Finset.coe_insert]; refine h2.insert fun Q' hQ' _ ↦ ?_
          exact Disjoint.mono_right (fun e he ↦ h3 ▸ Finset.mem_biUnion.mpr ⟨Q', hQ', he⟩) hdisj_QH
        · intro Q₁ hQ₁ Q₂ hQ₂ hne12
          rcases Finset.mem_insert.mp hQ₁ with rfl | hQ₁'
          · rcases Finset.mem_insert.mp hQ₂ with h2eq | hQ₂'
            · exact absurd h2eq.symm hne12
            · intro u hu; obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
              exact hno_share (Finset.mem_inter.mpr ⟨hu1, augUsedVertices_mono
                (fun e he ↦ h3 ▸ Finset.mem_biUnion.mpr ⟨Q₂, hQ₂', he⟩) hu2⟩)
          · rcases Finset.mem_insert.mp hQ₂ with rfl | hQ₂'
            · intro u hu; obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
              exact hno_share (Finset.mem_inter.mpr ⟨hu2, augUsedVertices_mono
                (fun e he ↦ h3 ▸ Finset.mem_biUnion.mpr ⟨Q₁, hQ₁', he⟩) hu1⟩)
            · exact h4 Q₁ hQ₁' Q₂ hQ₂' hne12
  obtain ⟨𝒬, h𝒬⟩ := hex H.card H rfl hdeg
  refine ⟨𝒬, h𝒬, fun 𝒬' h𝒬' ↦ Finset.ext fun Q₀ ↦ ?_⟩
  exact ⟨fun h ↦ mem_of_piece_subset h𝒬.1 h𝒬.2.2.1 h𝒬.2.2.2 (h𝒬'.1 h)
      (fun e he ↦ h𝒬'.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q₀, h, he⟩),
    fun h ↦ mem_of_piece_subset h𝒬'.1 h𝒬'.2.2.1 h𝒬'.2.2.2 (h𝒬.1 h)
      (fun e he ↦ h𝒬.2.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q₀, h, he⟩)⟩

/-- Unique path and cycle piece decomposition of $\Gamma^+$ for an SK graph $\Gamma$ with
$\mathrm{Br}(\Gamma) = A$. -/
theorem sk_piece_decomposition {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (Γ : Finset (Interaction M N)) (A : Finset (Fin N)) (hA : branchingVertices Γ = A) :
    ∃! 𝒬 : Finset (Finset (AugEdge N)),
      𝒬 ⊆ pathPieces N A ∪ cyclePieces N A ∧
      (𝒬 : Set (Finset (AugEdge N))).PairwiseDisjoint id ∧
      𝒬.biUnion id = augmentSKGraph hM Γ ∧
      ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ≠ Q' → augUsedVertices Q ∩ augUsedVertices Q' ⊆ enlargedSet A := by
  refine existsUnique_piece_decomposition A (augmentSKGraph hM Γ) fun u hu_out hu_used ↦ ?_
  cases u using Fin.cases with
  | zero => exact absurd hu_out (zero_notMem_outsideSet A)
  | succ i =>
    exact augDegree_outside_eq_two hM hA ((succ_mem_outsideSet_iff A i).mp hu_out) hu_used

/-- Outside vertex degrees in a disjoint union $H = \bigsqcup_{Q \in \mathcal Q} Q$ of pieces
sharing vertices only inside $A^+$ belong to $\{0, 2\}$. -/
theorem augDegree_biUnion_outsideSet {N : ℕ} {A : Finset (Fin N)}
    {𝒬 : Finset (Finset (AugEdge N))} (h𝒬 : 𝒬 ⊆ pathPieces N A ∪ cyclePieces N A)
    (hdisj : (𝒬 : Set (Finset (AugEdge N))).PairwiseDisjoint id)
    (hsep : ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ≠ Q' → augUsedVertices Q ∩ augUsedVertices Q' ⊆ enlargedSet A)
    {u : Fin (N + 1)} (hu : u ∈ outsideSet A) :
    (augDegree (𝒬.biUnion id) u = 0 ∨ augDegree (𝒬.biUnion id) u = 2) ∧
      (augDegree (𝒬.biUnion id) u = 2 ↔ u ∈ augUsedVertices (𝒬.biUnion id)) := by
  by_cases hused : u ∈ augUsedVertices (𝒬.biUnion id)
  · rw [augUsedVertices_biUnion] at hused
    obtain ⟨Q₀, hQ₀, huQ₀⟩ := Finset.mem_biUnion.mp hused
    have hd2 : augDegree (𝒬.biUnion id) u = 2 := by
      rw [augDegree_biUnion_of_pairwiseDisjoint hdisj,
        Finset.sum_eq_single Q₀
          (fun Q hQ hne ↦ by
            rw [augDegree_eq_zero_iff]; intro huQ
            exact (mem_outsideSet_iff_notMem_enlargedSet A u).mp hu
              (hsep Q₀ hQ₀ Q hQ hne.symm (Finset.mem_inter.mpr ⟨huQ₀, huQ⟩)))
          (fun hnot ↦ absurd hQ₀ hnot)]
      exact augDegree_piece_eq_two_of_mem_outsideSet (h𝒬 hQ₀) huQ₀ hu
    rw [augUsedVertices_biUnion]
    exact ⟨Or.inr hd2, ⟨fun _ ↦ Finset.mem_biUnion.mpr ⟨Q₀, hQ₀, huQ₀⟩, fun _ ↦ hd2⟩⟩
  · have hd0 := (augDegree_eq_zero_iff _ _).mpr hused
    exact ⟨Or.inl hd0, ⟨fun h ↦ by omega, fun h ↦ absurd h hused⟩⟩

/-- Converse part of the path and cycle decomposition: for edge-disjoint pieces in
$\mathscr P_A \cup \mathscr C_A$ meeting only in $A^+$, their union
$H = \bigsqcup_{Q \in \mathcal Q} Q$ equals $\Gamma^+$ for a unique SK graph $\Gamma$ with
$\mathrm{Br}(\Gamma) = A$ iff every degree in $H$ is even and every vertex of $A$ has degree at
least $4$; under those degree conditions, $\Gamma = H \cap \mathcal E_{N, 2}$ satisfies
$V(H) \cap A^c = V(\Gamma) \setminus A$, $|H \cap \mathcal E_{N, 2}| = |\Gamma|$, and
$\prod_{Q \in \mathcal Q} \prod_{e \in Q} \omega_e = W_h(\Gamma)$. -/
theorem sk_piece_converse {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) (𝒬 : Finset (Finset (AugEdge N)))
    (h𝒬 : 𝒬 ⊆ pathPieces N A ∪ cyclePieces N A)
    (hdisj : (𝒬 : Set (Finset (AugEdge N))).PairwiseDisjoint id)
    (hsep : ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ≠ Q' → augUsedVertices Q ∩ augUsedVertices Q' ⊆ enlargedSet A) :
    let H := 𝒬.biUnion id
    (∀ u ∈ outsideSet A,
      (augDegree H u = 0 ∨ augDegree H u = 2) ∧
        (augDegree H u = 2 ↔ u ∈ augUsedVertices H)) ∧
    ((∃ Γ : Finset (Interaction M N), branchingVertices Γ = A ∧ augmentSKGraph hM Γ = H) ↔
      (∀ v : Fin (N + 1), Even (augDegree H v)) ∧
        ∀ a ∈ A, 4 ≤ augDegree H (Fin.succ a)) ∧
    ((∀ v : Fin (N + 1), Even (augDegree H v)) →
      (∀ a ∈ A, 4 ≤ augDegree H (Fin.succ a)) →
      let Γ := restrictOrigEdges hM H
      branchingVertices Γ = A ∧
      augmentSKGraph hM Γ = H ∧
      (∀ Γ' : Finset (Interaction M N), augmentSKGraph hM Γ' = H → Γ' = Γ) ∧
      augUsedVertices H ∩ outsideSet A =
        (usedVertices Γ \ A).map ⟨Fin.succ, Fin.succ_injective N⟩ ∧
      origEdgeCount H = Γ.card ∧
      ∀ (h : ℝ) (ω : Interaction M N → ℝ),
        (∏ Q ∈ 𝒬, ∏ e ∈ Q, augEdgeWeight hM h ω e) = clusterWeight h ω Γ) := by
  dsimp only
  have hout : ∀ u ∈ outsideSet A,
      (augDegree (𝒬.biUnion id) u = 0 ∨ augDegree (𝒬.biUnion id) u = 2) ∧
        (augDegree (𝒬.biUnion id) u = 2 ↔ u ∈ augUsedVertices (𝒬.biUnion id)) :=
    fun u hu ↦ augDegree_biUnion_outsideSet h𝒬 hdisj hsep hu
  have hbr_of : ∀ (heven : ∀ v : Fin (N + 1), Even (augDegree (𝒬.biUnion id) v)),
      (∀ a ∈ A, 4 ≤ augDegree (𝒬.biUnion id) (Fin.succ a)) →
      branchingVertices (restrictOrigEdges hM (𝒬.biUnion id)) = A := by
    intro heven hfour
    have haug := augmentSKGraph_restrictOrigEdges_of_even hM heven
    ext i; rw [mem_branchingVertices_iff_four_le_augDegree hM _ i, haug]
    refine ⟨fun h4 ↦ ?_, fun hi ↦ hfour i hi⟩
    by_contra hi
    rcases (hout (Fin.succ i) ((succ_mem_outsideSet_iff A i).mpr hi)).1 with h0 | h2 <;> omega
  refine ⟨hout, ⟨?_, fun ⟨heven, hfour⟩ ↦ ⟨restrictOrigEdges hM (𝒬.biUnion id),
    hbr_of heven hfour, augmentSKGraph_restrictOrigEdges_of_even hM heven⟩⟩,
    fun heven hfour ↦ ?_⟩
  · rintro ⟨Γ, rfl, haug⟩; rw [← haug]
    exact ⟨even_augDegree_augmentSKGraph hM Γ,
      fun a ha ↦ (mem_branchingVertices_iff_four_le_augDegree hM Γ a).mp ha⟩
  · have haug := augmentSKGraph_restrictOrigEdges_of_even hM heven
    refine ⟨hbr_of heven hfour, haug, fun Γ' hΓ' ↦ ?_, ?_,
      (card_restrictOrigEdges hM _).symm, fun h ω ↦ ?_⟩
    · rw [← restrictOrigEdges_augmentSKGraph hM Γ', hΓ']
    · conv_lhs => rw [← haug]
      exact augUsedVertices_augmentSKGraph_inter_outsideSet hM _ A
    · refine (Finset.prod_biUnion hdisj (f := augEdgeWeight hM h ω)).symm.trans ?_
      conv_lhs => rw [← haug]
      exact prod_augEdgeWeight_augmentSKGraph hM h ω _

/-- Exists-unique formulation of the converse characterization in Lemma 4.3. -/
theorem sk_piece_converse_existsUnique {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) (𝒬 : Finset (Finset (AugEdge N)))
    (h𝒬 : 𝒬 ⊆ pathPieces N A ∪ cyclePieces N A)
    (hdisj : (𝒬 : Set (Finset (AugEdge N))).PairwiseDisjoint id)
    (hsep : ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, Q ≠ Q' → augUsedVertices Q ∩ augUsedVertices Q' ⊆ enlargedSet A) :
    (∃! Γ : Finset (Interaction M N),
        branchingVertices Γ = A ∧ augmentSKGraph hM Γ = 𝒬.biUnion id) ↔
      (∀ v : Fin (N + 1), Even (augDegree (𝒬.biUnion id) v)) ∧
        ∀ a ∈ A, 4 ≤ augDegree (𝒬.biUnion id) (Fin.succ a) := by
  have hconv := sk_piece_converse hM A 𝒬 h𝒬 hdisj hsep
  refine ⟨fun ⟨Γ, hΓ, _⟩ ↦ hconv.2.1.mp ⟨Γ, hΓ⟩, fun ⟨heven, hfour⟩ ↦ ?_⟩
  obtain ⟨hbr, haug, huniq, -⟩ := hconv.2.2 heven hfour
  exact ⟨restrictOrigEdges hM (𝒬.biUnion id), ⟨hbr, haug⟩, fun Γ' hΓ' ↦ huniq Γ' hΓ'.2⟩

end DecompositionAndConverse

end Papers.arxiv_2610_37630
