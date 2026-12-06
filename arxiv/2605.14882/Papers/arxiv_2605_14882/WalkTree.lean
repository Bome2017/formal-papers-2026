module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.HypertreeSpectrum
public import Mathlib.Order.RelClasses

import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Order

/-!
# The `k`-Walk-Tree `T(H, ≺, u)`

This module formalizes Definition 2.3 of the `k`-walk-tree `T(H, ≺, u)`
of a `k`-graph `H` with respect to a linear order `≺` on `V(H)`, proves that `T(H, ≺, u)` is a
`k`-tree (`walkTree_isKTree`), shows `T(T, ≺, u) ≃ T` when `T` is a `k`-tree
(`walkTree_iso_of_isKTree`), and establishes the rooted child-subtree isomorphism
(`childTree_walkTree_iso`), all under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_14882`:
- `walkSeqEnd`, `stepForbidden`, `walkSeqForbidden`, `IsConflictFreeSeq`, `walkTreeEdge`,
  `walkTree`, `walkTree_isKTree`, `walkTree_isSubhypergraph_of_isSubhypergraph`,
  `walkTree_ne_of_exists_incEdge_notMem`, `walkTree_iso_of_isKTree`, `childTreeWalkTreeIso`,
  `childTree_walkTree_iso`.

## Source correspondence

- `arXiv:2605.14882v1`, Section 2.3, Definition 2.3 (lines 971–991).

## Formalization notes

None in this module.
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

/-! ### Section 1: The `k`-walk-tree `T(H, lt, u)` and its structural properties -/

section WalkTreeDef

variable {V : Type*}

/-- Terminal vertex of a reverse-ordered step list `P : List (Set V × V)` starting at `u`. -/
@[nolint defsWithUnderscore]
def walkSeqEnd (u : V) : List (Set V × V) → V
  | [] => u
  | (_, w) :: _ => w

lemma walkSeqEnd_def (u : V) :
    (walkSeqEnd u : List (Set V × V) → V) = fun P ↦ match P with
      | [] => u | (_, w) :: _ => w := by rfl

@[simp, grind =] theorem walkSeqEnd_nil (u : V) : walkSeqEnd u [] = u := by rfl
@[simp, grind =] theorem walkSeqEnd_cons (u : V) (e : Set V) (w : V) (P : List (Set V × V)) :
    walkSeqEnd u ((e, w) :: P) = w := by rfl

/-- Forbidden vertices `C_i` contributed by a single walk step from `v` through `e` to `w`. -/
@[nolint defsWithUnderscore]
def stepForbidden (lt : V → V → Prop) (v : V) (e : Set V) (w : V) : Set V :=
  {v} ∪ {x ∈ e \ {v, w} | lt x w}

lemma stepForbidden_def (lt : V → V → Prop) (v : V) (e : Set V) (w : V) :
    stepForbidden lt v e w = {v} ∪ {x ∈ e \ {v, w} | lt x w} := by rfl

@[simp, grind =] theorem mem_stepForbidden_iff {lt : V → V → Prop} {v w x : V} {e : Set V} :
    x ∈ stepForbidden lt v e w ↔ x = v ∨ (x ∈ e \ {v, w} ∧ lt x w) := Iff.rfl

/-- Cumulative forbidden vertex set along a reverse-ordered step list `P` from `u`. -/
@[nolint defsWithUnderscore]
def walkSeqForbidden (lt : V → V → Prop) (u : V) : List (Set V × V) → Set V
  | [] => ∅
  | (e, w) :: tail => walkSeqForbidden lt u tail ∪ stepForbidden lt (walkSeqEnd u tail) e w

lemma walkSeqForbidden_def (lt : V → V → Prop) (u : V) :
    (walkSeqForbidden lt u : List (Set V × V) → Set V) = fun P ↦ match P with
      | [] => ∅
      | (e, w) :: tail =>
          walkSeqForbidden lt u tail ∪ stepForbidden lt (walkSeqEnd u tail) e w := by
  funext P; cases P <;> rfl

@[simp, grind =] theorem walkSeqForbidden_nil (lt : V → V → Prop) (u : V) :
    walkSeqForbidden lt u [] = ∅ := by rfl

@[simp, grind =] theorem walkSeqForbidden_cons (lt : V → V → Prop) (u : V) (e : Set V) (w : V)
    (tail : List (Set V × V)) :
    walkSeqForbidden lt u ((e, w) :: tail) =
      walkSeqForbidden lt u tail ∪ stepForbidden lt (walkSeqEnd u tail) e w := by rfl

/-- Predicate expressing that a reverse-ordered step list `P` represents a conflict-free walk
starting at `u` in `H` with respect to `lt`. -/
@[nolint defsWithUnderscore]
def IsConflictFreeSeq (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    List (Set V × V) → Prop
  | [] => u ∈ V(H)
  | (e, w) :: tail =>
      IsConflictFreeSeq H lt u tail ∧ e ∈ H.incEdges (walkSeqEnd u tail) ∧
        w ∈ e \ {walkSeqEnd u tail} ∧ Disjoint e (walkSeqForbidden lt u tail)

lemma isConflictFreeSeq_def (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    (IsConflictFreeSeq H lt u : List (Set V × V) → Prop) = fun P ↦ match P with
      | [] => u ∈ V(H)
      | (e, w) :: tail =>
          IsConflictFreeSeq H lt u tail ∧ e ∈ H.incEdges (walkSeqEnd u tail) ∧
            w ∈ e \ {walkSeqEnd u tail} ∧ Disjoint e (walkSeqForbidden lt u tail) := by
  funext P; cases P <;> rfl

@[simp, grind =] theorem isConflictFreeSeq_nil_iff {H : Hypergraph V} {lt : V → V → Prop}
    {u : V} : IsConflictFreeSeq H lt u [] ↔ u ∈ V(H) := Iff.rfl

@[simp, grind =] theorem isConflictFreeSeq_cons_iff {H : Hypergraph V} {lt : V → V → Prop}
    {u : V} {e : Set V} {w : V} {tail : List (Set V × V)} :
    IsConflictFreeSeq H lt u ((e, w) :: tail) ↔
      IsConflictFreeSeq H lt u tail ∧ e ∈ H.incEdges (walkSeqEnd u tail) ∧
        w ∈ e \ {walkSeqEnd u tail} ∧ Disjoint e (walkSeqForbidden lt u tail) := Iff.rfl

/-- Terminal vertex of any conflict-free sequence belongs to `V(H)`. -/
theorem IsConflictFreeSeq.walkSeqEnd_mem {H : Hypergraph V} {lt : V → V → Prop} {u : V}
    {P : List (Set V × V)} (hP : IsConflictFreeSeq H lt u P) : walkSeqEnd u P ∈ V(H) := by
  cases P with
  | nil => exact isConflictFreeSeq_nil_iff.mp hP
  | cons _ _ =>
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨_, he, hw, _⟩
    exact H.mem_vertexSet_of_mem_edgeSet he.1 hw.1

/-- Hyperedge of the `k`-walk-tree formed by extending `P₀` along `e`. -/
@[nolint defsWithUnderscore]
def walkTreeEdge (u : V) (P₀ : List (Set V × V)) (e : Set V) : Set (List (Set V × V)) :=
  insert P₀ ((fun w ↦ (e, w) :: P₀) '' (e \ {walkSeqEnd u P₀}))

lemma walkTreeEdge_def (u : V) (P₀ : List (Set V × V)) (e : Set V) :
    walkTreeEdge u P₀ e =
      insert P₀ ((fun w ↦ (e, w) :: P₀) '' (e \ {walkSeqEnd u P₀})) := by rfl

@[simp, grind =] theorem mem_walkTreeEdge_iff {u : V} {P₀ Q : List (Set V × V)} {e : Set V} :
    Q ∈ walkTreeEdge u P₀ e ↔ Q = P₀ ∨ ∃ w ∈ e \ {walkSeqEnd u P₀}, Q = (e, w) :: P₀ := by
  rw [walkTreeEdge_def, Set.mem_insert_iff, Set.mem_image]
  exact or_congr_right ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h.symm⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h.symm⟩⟩

/-- The `k`-walk-tree `T(H, lt, u)` of `H` rooted at `u` with respect to `lt`. -/
@[nolint defsWithUnderscore]
def walkTree (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    Hypergraph (List (Set V × V)) where
  vertexSet := {P | IsConflictFreeSeq H lt u P}
  edgeSet := {f | ∃ P₀ e, IsConflictFreeSeq H lt u P₀ ∧ e ∈ H.incEdges (walkSeqEnd u P₀) ∧
    Disjoint e (walkSeqForbidden lt u P₀) ∧ f = walkTreeEdge u P₀ e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨P₀, e, hP₀, he, hd, rfl⟩ Q hQ
    rcases mem_walkTreeEdge_iff.mp hQ with rfl | ⟨w, hw, rfl⟩
    exacts [hP₀, isConflictFreeSeq_cons_iff.mpr ⟨hP₀, he, hw, hd⟩]

lemma walkTree_def (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    V(walkTree H lt u) = {P | IsConflictFreeSeq H lt u P} ∧
      E(walkTree H lt u) = {f | ∃ P₀ e, IsConflictFreeSeq H lt u P₀ ∧
        e ∈ H.incEdges (walkSeqEnd u P₀) ∧ Disjoint e (walkSeqForbidden lt u P₀) ∧
        f = walkTreeEdge u P₀ e} := ⟨by rfl, by rfl⟩

@[simp] theorem walkTree_vertexSet (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    V(walkTree H lt u) = {P | IsConflictFreeSeq H lt u P} := by rfl

@[grind =] theorem mem_walkTree_vertexSet_iff {H : Hypergraph V} {lt : V → V → Prop}
    {u : V} {P : List (Set V × V)} :
    P ∈ V(walkTree H lt u) ↔ IsConflictFreeSeq H lt u P := Iff.rfl

theorem walkTree_edgeSet (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    E(walkTree H lt u) = {f | ∃ P₀ e, IsConflictFreeSeq H lt u P₀ ∧
      e ∈ H.incEdges (walkSeqEnd u P₀) ∧ Disjoint e (walkSeqForbidden lt u P₀) ∧
      f = walkTreeEdge u P₀ e} := by rfl

@[simp, grind =] theorem mem_walkTree_edgeSet_iff {H : Hypergraph V} {lt : V → V → Prop}
    {u : V} {f : Set (List (Set V × V))} :
    f ∈ E(walkTree H lt u) ↔ ∃ P₀ e, IsConflictFreeSeq H lt u P₀ ∧
      e ∈ H.incEdges (walkSeqEnd u P₀) ∧ Disjoint e (walkSeqForbidden lt u P₀) ∧
      f = walkTreeEdge u P₀ e := Iff.rfl

theorem walkSeqForbidden_subset_vertexSet {H : Hypergraph V} {lt : V → V → Prop} {u : V} :
    ∀ {P : List (Set V × V)}, IsConflictFreeSeq H lt u P → walkSeqForbidden lt u P ⊆ V(H)
  | [], _ => Set.empty_subset _
  | (e, _) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, _, _⟩
    rw [walkSeqForbidden_cons]
    refine Set.union_subset (walkSeqForbidden_subset_vertexSet htail) fun x hx ↦ ?_
    rcases mem_stepForbidden_iff.mp hx with rfl | ⟨hx', _⟩
    exacts [htail.walkSeqEnd_mem, H.mem_vertexSet_of_mem_edgeSet he.1 hx'.1]

theorem walkSeqEnd_notMem_walkSeqForbidden {H : Hypergraph V} {lt : V → V → Prop} {u : V} :
    ∀ {P : List (Set V × V)}, IsConflictFreeSeq H lt u P →
      walkSeqEnd u P ∉ walkSeqForbidden lt u P
  | [], _ => by simp
  | (e, w) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨_, _, hw, hd⟩
    rw [walkSeqEnd_cons, walkSeqForbidden_cons, Set.mem_union]
    rintro (hm | hm)
    · exact Set.disjoint_left.mp hd hw.1 hm
    · rcases mem_stepForbidden_iff.mp hm with heq | ⟨⟨_, hnot⟩, _⟩
      exacts [hw.2 heq, hnot (Or.inr rfl)]

private lemma walkSeqForbidden_length_le_ncard {H : Hypergraph V} (hfin : V(H).Finite)
    {lt : V → V → Prop} {u : V} :
    ∀ {P : List (Set V × V)}, IsConflictFreeSeq H lt u P →
      P.length ≤ (walkSeqForbidden lt u P).ncard
  | [], _ => by simp
  | (e, w) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, _, _, _⟩
    have ih := walkSeqForbidden_length_le_ncard hfin htail
    have hsub : walkSeqForbidden lt u tail ⊂ walkSeqForbidden lt u ((e, w) :: tail) := by
      rw [walkSeqForbidden_cons, ssubset_iff_subset_ne]
      refine ⟨Set.subset_union_left, fun heq ↦ walkSeqEnd_notMem_walkSeqForbidden htail ?_⟩
      exact heq ▸ Or.inr (Or.inl rfl)
    have hlt := Set.ncard_lt_ncard hsub (hfin.subset (walkSeqForbidden_subset_vertexSet hP))
    simp only [List.length_cons]; omega

private lemma mem_edges_verts_of_mem_isConflictFreeSeq {H : Hypergraph V} {lt : V → V → Prop}
    {u : V} : ∀ {P : List (Set V × V)}, IsConflictFreeSeq H lt u P →
      ∀ p ∈ P, p.1 ∈ E(H) ∧ p.2 ∈ V(H)
  | [], _ => fun _ h ↦ by simp at h
  | _ :: tail, hP => fun p hp ↦ by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, hw, _⟩
    rcases List.mem_cons.mp hp with rfl | hpt
    exacts [⟨he.1, H.mem_vertexSet_of_mem_edgeSet he.1 hw.1⟩,
      mem_edges_verts_of_mem_isConflictFreeSeq htail p hpt]

private lemma finite_list_length_le_mem {α : Type*} {S : Set α} (hS : S.Finite) :
    ∀ n : ℕ, {L : List α | L.length ≤ n ∧ ∀ a ∈ L, a ∈ S}.Finite
  | 0 => (Set.finite_singleton ([] : List α)).subset fun L hL ↦ by
      simp only [Set.mem_ofPred_eq, Nat.le_zero, List.length_eq_zero_iff] at hL
      exact Set.mem_singleton_iff.mpr hL.1
  | n + 1 => by
      let prev := {L : List α | L.length ≤ n ∧ ∀ a ∈ L, a ∈ S}
      refine ((hS.prod (finite_list_length_le_mem hS n)).image
        (fun p : α × List α ↦ p.1 :: p.2)).insert [] |>.subset fun L hL ↦ ?_
      cases L with
      | nil => exact Set.mem_insert _ _
      | cons a t =>
        exact Set.mem_insert_of_mem _ ⟨(a, t), ⟨hL.2 a List.mem_cons_self,
          Nat.succ_le_succ_iff.mp hL.1, fun x hx ↦ hL.2 x (List.mem_cons_of_mem a hx)⟩, rfl⟩

theorem walkTree_finite_vertexSet {H : Hypergraph V} (hfin : V(H).Finite)
    (lt : V → V → Prop) (u : V) : V(walkTree H lt u).Finite := by
  have hEV : (E(H) ×ˢ V(H)).Finite := (H.finite_edgeSet_of_finite_vertexSet hfin).prod hfin
  refine (finite_list_length_le_mem hEV H.order).subset fun P hP ↦ ?_
  rw [mem_walkTree_vertexSet_iff] at hP
  exact ⟨(walkSeqForbidden_length_le_ncard hfin hP).trans
    (Set.ncard_le_ncard (walkSeqForbidden_subset_vertexSet hP) hfin),
    fun p hp ↦ mem_edges_verts_of_mem_isConflictFreeSeq hP p hp⟩

theorem walkTreeEdge_injective_of_nonempty {u : V} {P₁ P₂ : List (Set V × V)}
    {e₁ e₂ : Set V} (hne₁ : (e₁ \ {walkSeqEnd u P₁}).Nonempty)
    (hne₂ : (e₂ \ {walkSeqEnd u P₂}).Nonempty)
    (heq : walkTreeEdge u P₁ e₁ = walkTreeEdge u P₂ e₂) : P₁ = P₂ ∧ e₁ = e₂ := by
  have hlen_le : ∀ {P₀ : List (Set V × V)} {e : Set V} {Q : List (Set V × V)},
      Q ∈ walkTreeEdge u P₀ e → P₀.length ≤ Q.length := fun hQ ↦ by
    rcases mem_walkTreeEdge_iff.mp hQ with rfl | ⟨_, _, rfl⟩ <;> simp
  have hP₁ : P₁ ∈ walkTreeEdge u P₂ e₂ := heq ▸ (mem_walkTreeEdge_iff.mpr (Or.inl rfl))
  have hP₂ : P₂ ∈ walkTreeEdge u P₁ e₁ := heq.symm ▸ (mem_walkTreeEdge_iff.mpr (Or.inl rfl))
  have hlen₁₂ := hlen_le hP₁; have hlen₂₁ := hlen_le hP₂
  have hP : P₁ = P₂ := by
    rcases mem_walkTreeEdge_iff.mp hP₁ with rfl | ⟨_, _, h⟩
    · rfl
    · have : P₁.length = P₂.length + 1 := by simp [h]
      omega
  subst hP; refine ⟨rfl, ?_⟩
  obtain ⟨w₁, hw₁⟩ := hne₁
  have hmem : (e₁, w₁) :: P₁ ∈ walkTreeEdge u P₁ e₂ :=
    heq ▸ mem_walkTreeEdge_iff.mpr (Or.inr ⟨w₁, hw₁, rfl⟩)
  rcases mem_walkTreeEdge_iff.mp hmem with hnil | ⟨_, _, hcons⟩
  · have : P₁.length + 1 = P₁.length := by simpa using congrArg List.length hnil
    omega
  · exact (Prod.mk.inj (List.cons.inj hcons).1).1

private lemma walkTree_isUniform {k : ℕ} {H : Hypergraph V} (hU : H.IsUniform k)
    (lt : V → V → Prop) (u : V) : (walkTree H lt u).IsUniform k := by
  rintro f ⟨P₀, e, _, he, _, rfl⟩
  have hef : e.Finite := hU.finite_of_mem he.1
  let g : V → List (Set V × V) := fun w ↦ (e, w) :: P₀
  have hginj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj (List.cons.inj h).1).2
  have hnot : P₀ ∉ g '' (e \ {walkSeqEnd u P₀}) := by
    rintro ⟨w, _, h⟩
    have : P₀.length + 1 = P₀.length := by simpa [g] using congrArg List.length h
    omega
  have hfin_img : (g '' (e \ {walkSeqEnd u P₀})).Finite := hef.sdiff.image g
  rw [walkTreeEdge_def]
  refine ⟨hfin_img.insert P₀, ?_⟩
  rw [Set.ncard_insert_of_notMem hnot hfin_img, Set.ncard_image_of_injective _ hginj]
  have hsub := Set.ncard_sdiff_singleton_add_one he.2 hef
  rw [hU.ncard_eq he.1] at hsub; omega

private lemma vertReachable_nil_walkTree {H : Hypergraph V} {lt : V → V → Prop} {u : V} :
    ∀ {P : List (Set V × V)}, IsConflictFreeSeq H lt u P →
      (walkTree H lt u).VertReachable [] P
  | [], hP => VertReachable.refl (mem_walkTree_vertexSet_iff.mpr hP)
  | (e, w) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, hw, hd⟩
    exact (vertReachable_nil_walkTree htail).trans (VertReachable.of_mem_edgeSet
      (mem_walkTree_edgeSet_iff.mpr ⟨tail, e, htail, he, hd, rfl⟩)
      (mem_walkTreeEdge_iff.mpr (Or.inl rfl))
      (mem_walkTreeEdge_iff.mpr (Or.inr ⟨w, hw, rfl⟩)))

private lemma walk_enter_leave_of_ne {G : Hypergraph V} :
    ∀ {a b : V} (p : G.Walk a b), p.edges.Nodup → ∀ {M : V}, M ∈ p.vertices → M ≠ a → M ≠ b →
      ∃ f₁ ∈ p.edges, ∃ f₂ ∈ p.edges, f₁ ≠ f₂ ∧
        (∃ X₁ ∈ p.vertices, X₁ ≠ M ∧ M ∈ f₁ ∧ X₁ ∈ f₁) ∧
        (∃ X₂ ∈ p.vertices, X₂ ≠ M ∧ M ∈ f₂ ∧ X₂ ∈ f₂)
  | _, _, .nil _, _, _, hM, hMa, _ => (hMa (by simpa using hM)).elim
  | a, b, .cons (v := v₁) f₁ hf₁ ha hv₁ hne₁ q, hnd, M, hM, hMa, hMb => by
    rcases List.mem_cons.mp (by simpa using hM) with rfl | hMq
    · exact (hMa rfl).elim
    · obtain ⟨hf₁_not, hnd_q⟩ := List.nodup_cons.mp hnd
      by_cases hMv₁ : M = v₁
      · subst hMv₁
        cases q with
        | nil _ => exact (hMb rfl).elim
        | @cons _ v₂ _ f₂ hf₂ hm hv₂ hne₂ r =>
          refine ⟨f₁, List.mem_cons_self, f₂, List.mem_cons_of_mem _ List.mem_cons_self,
            fun heq ↦ hf₁_not (heq ▸ List.mem_cons_self),
            ⟨a, List.mem_cons_self, hMa.symm, hv₁, ha⟩,
            ⟨v₂, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ r.start_mem_vertices),
              hne₂.symm, hm, hv₂⟩⟩
      · obtain ⟨g₁, hg₁, g₂, hg₂, hgne, ⟨X₁, hX₁, hX₁M, hMg₁, hX₁g₁⟩,
            ⟨X₂, hX₂, hX₂M, hMg₂, hX₂g₂⟩⟩ := walk_enter_leave_of_ne q hnd_q hMq hMv₁ hMb
        exact ⟨g₁, List.mem_cons_of_mem _ hg₁, g₂, List.mem_cons_of_mem _ hg₂, hgne,
          ⟨X₁, List.mem_cons_of_mem _ hX₁, hX₁M, hMg₁, hX₁g₁⟩,
          ⟨X₂, List.mem_cons_of_mem _ hX₂, hX₂M, hMg₂, hX₂g₂⟩⟩

private lemma walk_two_edges_of_isCycle {G : Hypergraph V} {a : V} {w : G.Walk a a}
    (hw : w.IsCycle) {M : V} (hM : M ∈ w.vertices) :
    ∃ f₁ ∈ w.edges, ∃ f₂ ∈ w.edges, f₁ ≠ f₂ ∧
      (∃ X₁ ∈ w.vertices, X₁ ≠ M ∧ M ∈ f₁ ∧ X₁ ∈ f₁) ∧
      (∃ X₂ ∈ w.vertices, X₂ ≠ M ∧ M ∈ f₂ ∧ X₂ ∈ f₂) := by
  by_cases hMa : M = a
  · subst hMa
    cases w with
    | nil _ => simp at hw
    | @cons _ v₁ _ f₁ hf₁ ha hv₁ hne₁ p =>
      have hf₁_not : f₁ ∉ p.edges := (List.nodup_cons.mp (by simpa using hw.2.2)).1
      have hne_rev : p.reverse.length ≥ 1 := by
        have hlen := hw.1; simp only [Walk.length_cons] at hlen; simp; omega
      cases hpr : p.reverse with
      | nil _ => simp [hpr] at hne_rev
      | @cons _ v₂ _ f₂ hf₂ ha₂ hv₂ hne₂ q =>
        have hf₂_mem : f₂ ∈ p.edges := by
          have : f₂ ∈ p.reverse.edges := by simp [hpr]
          rwa [Walk.edges_reverse, List.mem_reverse] at this
        have hv₂_mem : v₂ ∈ p.vertices := by
          have : v₂ ∈ p.reverse.vertices := by
            simp only [hpr, Walk.vertices_cons, List.mem_cons]
            exact Or.inr q.start_mem_vertices
          rwa [Walk.vertices_reverse, List.mem_reverse] at this
        exact ⟨f₁, List.mem_cons_self, f₂, List.mem_cons_of_mem _ hf₂_mem,
          fun heq ↦ hf₁_not (heq ▸ hf₂_mem),
          ⟨v₁, List.mem_cons_of_mem _ p.start_mem_vertices, hne₁.symm, ha, hv₁⟩,
          ⟨v₂, List.mem_cons_of_mem _ hv₂_mem, hne₂.symm, ha₂, hv₂⟩⟩
  · exact walk_enter_leave_of_ne w hw.2.2 hM hMa hMa

private lemma walkTree_isAcyclic (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    (walkTree H lt u).IsAcyclic := by
  classical
  intro P₀ w hw
  obtain ⟨M, hM_fin, hM_max⟩ := w.vertices.toFinset.exists_max_image List.length
    ⟨P₀, List.mem_toFinset.mpr w.start_mem_vertices⟩
  obtain ⟨f₁, hf₁, f₂, hf₂, hfne, ⟨X₁, hX₁, hX₁M, hMf₁, hX₁f₁⟩,
    ⟨X₂, hX₂, hX₂M, hMf₂, hX₂f₂⟩⟩ :=
    walk_two_edges_of_isCycle hw (List.mem_toFinset.mp hM_fin)
  have huniq : ∀ {f X : _}, f ∈ w.edges → X ∈ w.vertices → X ≠ M → M ∈ f → X ∈ f →
      ∃ a tail, M = a :: tail ∧ f = walkTreeEdge u tail a.1 := by
    intro f X hf hX hXM hMf hXf
    obtain ⟨Q, e, _, _, _, rfl⟩ := mem_walkTree_edgeSet_iff.mp (w.mem_edgeSet_of_mem_edges hf)
    rcases mem_walkTreeEdge_iff.mp hMf with rfl | ⟨z, _, rfl⟩
    · rcases mem_walkTreeEdge_iff.mp hXf with rfl | ⟨z, _, rfl⟩
      · exact (hXM rfl).elim
      · have hle := hM_max ((e, z) :: M) (List.mem_toFinset.mpr hX)
        simp only [List.length_cons] at hle; omega
    · exact ⟨(e, z), Q, rfl, rfl⟩
  obtain ⟨a₁, tail₁, hM₁, hf₁_eq⟩ := huniq hf₁ hX₁ hX₁M hMf₁ hX₁f₁
  obtain ⟨a₂, tail₂, hM₂, hf₂_eq⟩ := huniq hf₂ hX₂ hX₂M hMf₂ hX₂f₂
  obtain ⟨ha, htail⟩ := List.cons.inj (hM₁.symm.trans hM₂)
  exact hfne (by rw [hf₁_eq, hf₂_eq, ha, htail])

/-- For `2 ≤ k`, any finite `k`-uniform hypergraph `H`, `u ∈ V(H)`, and relation `lt`
on `V`, the `k`-walk-tree `walkTree H lt u` is a finite `k`-uniform hypertree (`IsKTree k`). -/
theorem walkTree_isKTree {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {lt : V → V → Prop} {u : V} (hu : u ∈ V(H)) :
    IsKTree k (walkTree H lt u) := by
  have hfin := walkTree_finite_vertexSet hH.finite_vertexSet lt u
  have hU := walkTree_isUniform hH.isUniform lt u
  have hConn : (walkTree H lt u).IsConnected :=
    ⟨⟨[], mem_walkTree_vertexSet_iff.mpr (isConflictFreeSeq_nil_iff.mpr hu)⟩, fun P hP Q hQ ↦
      (vertReachable_nil_walkTree hP).symm.trans (vertReachable_nil_walkTree hQ)⟩
  exact isKTree_iff.mpr ⟨isKGraph_iff.mpr ⟨hfin, hU⟩,
    ⟨hConn, hU.hasNonemptyEdges (by omega), walkTree_isAcyclic H lt u⟩⟩

theorem isConflictFreeSeq_mono {G H : Hypergraph V} (hsub : G.IsSubhypergraph H)
    (lt : V → V → Prop) (u : V) :
    ∀ {P : List (Set V × V)}, IsConflictFreeSeq G lt u P → IsConflictFreeSeq H lt u P
  | [], hP => hsub.1 hP
  | (_, _) :: _, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, hw, hd⟩
    exact isConflictFreeSeq_cons_iff.mpr
      ⟨isConflictFreeSeq_mono hsub lt u htail, ⟨hsub.2 he.1, he.2⟩, hw, hd⟩

/-- Subhypergraph monotonicity of `walkTree`: if `G.IsSubhypergraph H`, then
`(walkTree G lt u).IsSubhypergraph (walkTree H lt u)`. -/
theorem walkTree_isSubhypergraph_of_isSubhypergraph {G H : Hypergraph V} (lt : V → V → Prop)
    (u : V) (hsub : G.IsSubhypergraph H) :
    (walkTree G lt u).IsSubhypergraph (walkTree H lt u) := by
  refine ⟨fun P hP ↦ isConflictFreeSeq_mono hsub lt u hP, ?_⟩
  rintro _ ⟨P₀, e, hP₀, he, hd, rfl⟩
  exact mem_walkTree_edgeSet_iff.mpr
    ⟨P₀, e, isConflictFreeSeq_mono hsub lt u hP₀, ⟨hsub.2 he.1, he.2⟩, hd, rfl⟩

theorem exists_sdiff_singleton_nonempty {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hU : H.IsUniform k) {e : Set V} (he : e ∈ E(H)) (u : V) : (e \ {u}).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcard := (Set.ncard_le_ncard (Set.sdiff_eq_empty.mp hemp)
    (Set.finite_singleton u)).trans_eq (Set.ncard_singleton u)
  rw [hU.ncard_eq he] at hcard; omega

/-- If `2 ≤ k`, `H.IsUniform k`, `G.IsSubhypergraph H`, and there exists `e ∈ E(H) \ E(G)`
containing `u`, then `walkTree G lt u ≠ walkTree H lt u`. -/
theorem walkTree_ne_of_exists_incEdge_notMem {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hU : H.IsUniform k) (hsub : G.IsSubhypergraph H) (lt : V → V → Prop) {u : V}
    (hex : ∃ e ∈ E(H) \ E(G), u ∈ e) :
    walkTree G lt u ≠ walkTree H lt u := by
  obtain ⟨e, ⟨heH, heG⟩, hue⟩ := hex
  intro heq
  have hfG : walkTreeEdge u [] e ∈ E(walkTree G lt u) := heq ▸
    mem_walkTree_edgeSet_iff.mpr ⟨[], e, H.mem_vertexSet_of_mem_edgeSet heH hue,
      ⟨heH, hue⟩, disjoint_bot_right, rfl⟩
  obtain ⟨P₀, e₀, _, he₀, _, hfeq⟩ := mem_walkTree_edgeSet_iff.mp hfG
  have hP₀_nil : P₀ = [] := by
    have hmem : P₀ ∈ walkTreeEdge u [] e := hfeq ▸ mem_walkTreeEdge_iff.mpr (Or.inl rfl)
    rcases mem_walkTreeEdge_iff.mp hmem with rfl | ⟨w, _, rfl⟩
    · rfl
    · obtain ⟨w₀, hw₀⟩ := exists_sdiff_singleton_nonempty hk hU (hsub.2 he₀.1) w
      have hmem2 : (e₀, w₀) :: [(e, w)] ∈ walkTreeEdge u [] e :=
        hfeq ▸ mem_walkTreeEdge_iff.mpr (Or.inr ⟨w₀, hw₀, rfl⟩)
      rcases mem_walkTreeEdge_iff.mp hmem2 with h0 | ⟨_, _, h1⟩
      · simp at h0
      · simp at h1
  subst hP₀_nil
  have huniq := walkTreeEdge_injective_of_nonempty
    (exists_sdiff_singleton_nonempty hk hU heH u)
    (exists_sdiff_singleton_nonempty hk hU (hsub.2 he₀.1) u) hfeq
  exact heG (huniq.2 ▸ he₀.1)

private def seqToWalk (H : Hypergraph V) (lt : V → V → Prop) (u : V) :
    ∀ (P : List (Set V × V)), IsConflictFreeSeq H lt u P → H.Walk u (walkSeqEnd u P)
  | [], hP => Walk.nil (isConflictFreeSeq_nil_iff.mp hP)
  | (e, _) :: tail, hP =>
    (seqToWalk H lt u tail (isConflictFreeSeq_cons_iff.mp hP).1).append
      (Walk.single e (mem_incEdges_iff.mp (isConflictFreeSeq_cons_iff.mp hP).2.1).1
        (mem_incEdges_iff.mp (isConflictFreeSeq_cons_iff.mp hP).2.1).2
        (isConflictFreeSeq_cons_iff.mp hP).2.2.1.1
        (fun h ↦ (isConflictFreeSeq_cons_iff.mp hP).2.2.1.2 h.symm))

private lemma seqToWalk_invariants {H : Hypergraph V} (lt : V → V → Prop) (u : V) :
    ∀ (P : List (Set V × V)) (hP : IsConflictFreeSeq H lt u P),
      (seqToWalk H lt u P hP).IsPath ∧
      (∀ x ∈ (seqToWalk H lt u P hP).vertices,
        x = walkSeqEnd u P ∨ x ∈ walkSeqForbidden lt u P) ∧
      (∀ f ∈ (seqToWalk H lt u P hP).edges, ∃ v ∈ f, v ∈ walkSeqForbidden lt u P)
  | [], hP =>
    ⟨Walk.isPath_nil (isConflictFreeSeq_nil_iff.mp hP),
      fun _ hx ↦ Or.inl (by
        have h : _ ∈ [u] := hx
        exact List.mem_singleton.mp h),
      fun _ hf ↦ by
        have h : _ ∈ ([] : List (Set V)) := hf
        exact (List.not_mem_nil h).elim⟩
  | (e, w) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, hw, hd⟩
    obtain ⟨heE, heu⟩ := mem_incEdges_iff.mp he
    obtain ⟨ih_path, ih_v, ih_e⟩ := seqToWalk_invariants lt u tail htail
    let p := seqToWalk H lt u tail htail
    let s := Walk.single e heE heu hw.1 (fun h ↦ hw.2 h.symm)
    have hvert_disj : List.Disjoint p.vertices s.vertices.tail := fun x hxp hxs ↦ by
      have hxw : x = w := by simpa [s] using hxs
      subst hxw
      rcases ih_v x hxp with hwe | hwf
      exacts [hw.2 hwe, Set.disjoint_left.mp hd hw.1 hwf]
    have hedge_disj : List.Disjoint p.edges s.edges := fun f hfp hfs ↦ by
      have hfe : f = e := by simpa [s] using hfs
      subst hfe
      obtain ⟨v, hvf, hvf_forb⟩ := ih_e f hfp
      exact Set.disjoint_left.mp hd hvf hvf_forb
    have hpath : (p.append s).IsPath :=
      ih_path.append (Walk.isPath_single _ _ _ _ _) hvert_disj hedge_disj
    refine ⟨hpath, fun x hx ↦ ?_, fun f hf ↦ ?_⟩
    · change x ∈ (p.append s).vertices at hx
      rw [Walk.mem_vertices_append] at hx
      rcases hx with hxp | hxs
      · rcases ih_v x hxp with rfl | hxf
        · exact Or.inr (by rw [walkSeqForbidden_cons]; exact Or.inr (Or.inl rfl))
        · exact Or.inr (by rw [walkSeqForbidden_cons]; exact Or.inl hxf)
      · simp only [s, Walk.vertices_single, List.mem_cons, List.not_mem_nil, or_false] at hxs
        rcases hxs with rfl | rfl
        · exact Or.inr (by rw [walkSeqForbidden_cons]; exact Or.inr (Or.inl rfl))
        · exact Or.inl rfl
    · change f ∈ (p.append s).edges at hf
      rw [Walk.edges_append, List.mem_append] at hf
      rcases hf with hfp | hfs
      · obtain ⟨v, hvf, hvf_forb⟩ := ih_e f hfp
        exact ⟨v, hvf, by rw [walkSeqForbidden_cons]; exact Or.inl hvf_forb⟩
      · have hfe : f = e := by simpa [s] using hfs
        subst hfe
        exact ⟨walkSeqEnd u tail, heu, by rw [walkSeqForbidden_cons]; exact Or.inr (Or.inl rfl)⟩

private lemma seqToWalk_edges {H : Hypergraph V} {lt : V → V → Prop} {u : V} :
    ∀ (P : List (Set V × V)) (hP : IsConflictFreeSeq H lt u P),
      (seqToWalk H lt u P hP).edges = (P.map Prod.fst).reverse
  | [], _ => rfl
  | (e, w) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, hw, _⟩
    obtain ⟨heE, heu⟩ := mem_incEdges_iff.mp he
    have hwE : w ∈ e := hw.1
    have hwne : walkSeqEnd u tail ≠ w := fun h ↦ hw.2 h.symm
    have hstep : (seqToWalk H lt u ((e, w) :: tail) hP).edges =
        ((seqToWalk H lt u tail htail).append (Walk.single e heE heu hwE hwne)).edges := rfl
    rw [hstep, Walk.edges_append, Walk.edges_single, seqToWalk_edges tail htail]
    simp

private lemma seqToWalk_vertices {H : Hypergraph V} {lt : V → V → Prop} {u : V} :
    ∀ (P : List (Set V × V)) (hP : IsConflictFreeSeq H lt u P),
      (seqToWalk H lt u P hP).vertices = u :: (P.map Prod.snd).reverse
  | [], _ => rfl
  | (e, w) :: tail, hP => by
    rcases isConflictFreeSeq_cons_iff.mp hP with ⟨htail, he, hw, _⟩
    obtain ⟨heE, heu⟩ := mem_incEdges_iff.mp he
    have hwE : w ∈ e := hw.1
    have hwne : walkSeqEnd u tail ≠ w := fun h ↦ hw.2 h.symm
    have hstep : (seqToWalk H lt u ((e, w) :: tail) hP).vertices =
        ((seqToWalk H lt u tail htail).append (Walk.single e heE heu hwE hwne)).vertices := rfl
    rw [hstep, Walk.vertices_append, Walk.vertices_single, List.tail_cons, ← List.cons_append,
      ← Walk.vertices_eq_cons_tail, seqToWalk_vertices tail htail]
    simp

private def walkToSeq {T : Hypergraph V} :
    ∀ {x y : V}, T.Walk x y → List (Set V × V) → List (Set V × V)
  | _, _, .nil _, acc => acc
  | _, _, .cons (v := z) e _ _ _ _ p, acc => walkToSeq p ((e, z) :: acc)

private lemma walkToSeq_spec {T : Hypergraph V} (hT : T.IsHypertree) (lt : V → V → Prop) (u : V) :
    ∀ {x y : V} (p : T.Walk x y), p.IsPath → ∀ (acc : List (Set V × V)),
      IsConflictFreeSeq T lt u acc → walkSeqEnd u acc = x →
      (∀ a ∈ walkSeqForbidden lt u acc, ∃ f ∈ E(T), ∃ w ∈ f, a ∈ f \ {w} ∧
        f ∉ p.edges ∧ (f ∈ acc.map Prod.fst) ∧ (T.deleteEdge f).VertReachable w x) →
      IsConflictFreeSeq T lt u (walkToSeq p acc) ∧
        walkSeqEnd u (walkToSeq p acc) = y ∧
        (∀ a ∈ walkSeqForbidden lt u (walkToSeq p acc), ∃ f ∈ E(T), ∃ w ∈ f, a ∈ f \ {w} ∧
          (f ∈ acc.map Prod.fst ∨ f ∈ p.edges) ∧ (T.deleteEdge f).VertReachable w y)
  | _, _, .nil _, _, acc, hacc, hend, hforb =>
    ⟨hacc, hend, fun a ha ↦ by
      obtain ⟨f, hf, w, hw, haw, _, hmem, hreach⟩ := hforb a ha
      exact ⟨f, hf, w, hw, haw, Or.inl hmem, hreach⟩⟩
  | x, y, .cons (v := z) e he hx hz hne p', hp, acc, hacc, hend, hforb => by
    have hdisj : Disjoint e (walkSeqForbidden lt u acc) := by
      rw [Set.disjoint_left]; intro a hae ha_forb
      obtain ⟨f, hf, w, hw, haw, hf_not, _, hreach⟩ := hforb a ha_forb
      have hfe : f ≠ e := fun h ↦ hf_not (h ▸ List.mem_cons_self)
      have hreach_a := hreach.trans (VertReachable.of_mem_edgeSet (H := T.deleteEdge f)
        (mem_deleteEdge_edgeSet_iff.mpr ⟨he, hfe.symm⟩) hx hae)
      exact hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hf hw haw.1 (fun h ↦ haw.2 h.symm)
        hreach_a
    have hacc' : IsConflictFreeSeq T lt u ((e, z) :: acc) :=
      isConflictFreeSeq_cons_iff.mpr
        ⟨hacc, hend ▸ ⟨he, hx⟩, ⟨hz, hend.symm ▸ hne.symm⟩, hdisj⟩
    have hp' : p'.IsPath := ⟨(List.nodup_cons.mp hp.1).2, (List.nodup_cons.mp hp.2).2⟩
    have he_not : e ∉ p'.edges := (List.nodup_cons.mp hp.2).1
    have hforb' : ∀ a ∈ walkSeqForbidden lt u ((e, z) :: acc),
        ∃ f ∈ E(T), ∃ w ∈ f, a ∈ f \ {w} ∧ f ∉ p'.edges ∧
          (f ∈ ((e, z) :: acc).map Prod.fst) ∧ (T.deleteEdge f).VertReachable w z := by
      intro a ha
      rw [walkSeqForbidden_cons, Set.mem_union] at ha
      rcases ha with ha_old | ha_step
      · obtain ⟨f, hf, w, hw, haw, hf_not, hmem, hreach⟩ := hforb a ha_old
        have hfe : f ≠ e := fun h ↦ hf_not (h ▸ List.mem_cons_self)
        exact ⟨f, hf, w, hw, haw, fun hm ↦ hf_not (List.mem_cons_of_mem e hm),
          List.mem_cons_of_mem _ hmem, hreach.trans (VertReachable.of_mem_edgeSet
            (H := T.deleteEdge f) (mem_deleteEdge_edgeSet_iff.mpr ⟨he, hfe.symm⟩) hx hz)⟩
      · refine ⟨e, he, z, hz, ?_, he_not, List.mem_cons_self,
          VertReachable.refl (T.mem_vertexSet_of_mem_edgeSet he hz)⟩
        rcases mem_stepForbidden_iff.mp ha_step with rfl | ⟨⟨hae, hnot⟩, _⟩
        · exact ⟨hend ▸ hx, fun h ↦ hne (hend ▸ h)⟩
        · exact ⟨hae, fun h ↦ hnot (Or.inr h)⟩
    obtain ⟨hcf, hy, hres⟩ := walkToSeq_spec hT lt u p' hp' ((e, z) :: acc) hacc' rfl hforb'
    refine ⟨hcf, hy, fun a ha ↦ ?_⟩
    obtain ⟨f, hf, w, hw, haw, hmem, hreach⟩ := hres a ha
    refine ⟨f, hf, w, hw, haw, ?_, hreach⟩
    rcases hmem with hmem | hmem
    · simp only [List.map_cons, List.mem_cons] at hmem
      exact hmem.elim (fun h ↦ Or.inr (h ▸ List.mem_cons_self)) Or.inl
    · exact Or.inr (List.mem_cons_of_mem e hmem)

private noncomputable def walkTreeIsoOfIsKTree {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) (lt : V → V → Prop) {u : V} (hu : u ∈ V(T)) :
    (walkTree T lt u).Iso T := by
  let toFun : V(walkTree T lt u) → V(T) := fun P ↦ ⟨walkSeqEnd u P.1, P.2.walkSeqEnd_mem⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro P₁ P₂ heq
      have hend : walkSeqEnd u P₁.1 = walkSeqEnd u P₂.1 := congrArg Subtype.val heq
      have hcast : ∀ {a b : V} (h : a = b) (p : T.Walk u a),
          (h ▸ p).IsPath = p.IsPath ∧ (h ▸ p).edges = p.edges ∧ (h ▸ p).vertices = p.vertices := by
        rintro a _ rfl p; exact ⟨rfl, rfl, rfl⟩
      have hcast₂ := hcast hend.symm (seqToWalk T lt u P₂.1 P₂.2)
      let w₁ : T.Walk u (walkSeqEnd u P₁.1) := seqToWalk T lt u P₁.1 P₁.2
      let w₂ : T.Walk u (walkSeqEnd u P₁.1) := hend.symm ▸ seqToWalk T lt u P₂.1 P₂.2
      have hw₁ := (seqToWalk_invariants lt u P₁.1 P₁.2).1
      have hw₂ : w₂.IsPath := hcast₂.1.symm ▸ (seqToWalk_invariants lt u P₂.1 P₂.2).1
      have hweq : w₁ = w₂ := hT.isHypertree.unique_isPath hw₁ hw₂
      have hfst : P₁.1.map Prod.fst = P₂.1.map Prod.fst := by
        have h1 := seqToWalk_edges P₁.1 P₁.2
        have h2 : w₂.edges = (P₂.1.map Prod.fst).reverse :=
          hcast₂.2.1.trans (seqToWalk_edges P₂.1 P₂.2)
        exact List.reverse_injective (h1.symm.trans ((congrArg Walk.edges hweq).trans h2))
      have hsnd : P₁.1.map Prod.snd = P₂.1.map Prod.snd := by
        have h1 := seqToWalk_vertices P₁.1 P₁.2
        have h2 : w₂.vertices = u :: (P₂.1.map Prod.snd).reverse :=
          hcast₂.2.2.trans (seqToWalk_vertices P₂.1 P₂.2)
        exact List.reverse_injective
          (List.cons.inj (h1.symm.trans ((congrArg Walk.vertices hweq).trans h2))).2
      apply Subtype.ext
      have hz : ∀ L : List (Set V × V), List.zip (L.map Prod.fst) (L.map Prod.snd) = L := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
      rw [← hz P₁.1, ← hz P₂.1, hfst, hsnd]
    · rintro ⟨v, hv⟩
      obtain ⟨p, hp, -⟩ := hT.isConnected.exists_isPath_length_eq_dist hu hv
      have hspec := walkToSeq_spec hT.isHypertree lt u p hp []
        (isConflictFreeSeq_nil_iff.mpr hu) rfl (fun _ ha ↦ by simp at ha)
      exact ⟨⟨walkToSeq p [], hspec.1⟩, Subtype.ext hspec.2.1⟩
  let eqv := Equiv.ofBijective toFun hbij
  have hmap_edge : ∀ {P₀ : List (Set V × V)} {e : Set V},
      IsConflictFreeSeq T lt u P₀ → e ∈ T.incEdges (walkSeqEnd u P₀) →
      Disjoint e (walkSeqForbidden lt u P₀) →
      Hypergraph.mapSet eqv (walkTreeEdge u P₀ e) = e := by
    intro P₀ e hP₀ he hd
    ext x; simp only [Hypergraph.mem_mapSet_iff, eqv, Equiv.ofBijective_apply, toFun]
    constructor
    · rintro ⟨Q, hQ, hQx⟩; rw [← hQx]
      rcases mem_walkTreeEdge_iff.mp hQ with rfl | ⟨w, hw, hq⟩
      · exact he.2
      · rw [hq]; exact hw.1
    · intro hx
      by_cases hxe : x = walkSeqEnd u P₀
      · subst hxe; exact ⟨⟨P₀, hP₀⟩, mem_walkTreeEdge_iff.mpr (Or.inl rfl), rfl⟩
      · exact ⟨⟨(e, x) :: P₀, isConflictFreeSeq_cons_iff.mpr ⟨hP₀, he, ⟨hx, hxe⟩, hd⟩⟩,
          mem_walkTreeEdge_iff.mpr (Or.inr ⟨x, ⟨hx, hxe⟩, rfl⟩), rfl⟩
  refine Iso.ofBijectiveEdges eqv ?_ ?_
  · rintro _ ⟨P₀, e, hP₀, he, hd, rfl⟩
    rw [hmap_edge hP₀ he hd]; exact he.1
  · intro f hf
    obtain ⟨z, hz⟩ := hT.isKGraph.hasNonemptyEdges (by omega) f hf
    obtain ⟨p, hp, -⟩ :=
      hT.isConnected.exists_isPath_length_eq_dist hu (T.mem_vertexSet_of_mem_edgeSet hf hz)
    obtain ⟨v₁, hv₁, v₂, hv₂, q, hq_path, _, hq_only⟩ :=
      hp.exists_minimal_connector (Set.mem_singleton u) hz
    have hv₁u : v₁ = u := Set.mem_singleton_iff.mp hv₁
    subst hv₁u
    have hf_not : f ∉ q.edges := fun hfq ↦ by
      obtain ⟨x, hx, y, hy, hxy, hxf, hyf⟩ := q.exists_mem_vertices_of_mem_edges hfq
      exact hxy ((hq_only x hx hxf).trans (hq_only y hy hyf).symm)
    have hspec := walkToSeq_spec hT.isHypertree lt v₁ q hq_path []
      (isConflictFreeSeq_nil_iff.mpr hu) rfl (fun _ ha ↦ by simp at ha)
    have hdisj : Disjoint f (walkSeqForbidden lt v₁ (walkToSeq q [])) := by
      rw [Set.disjoint_left]; intro a haf ha_forb
      obtain ⟨g, hg, w, hw, haw, hgmem, hreach⟩ := hspec.2.2 a ha_forb
      have hgf : g ≠ f := fun h ↦ hf_not (h ▸ by simpa using hgmem)
      exact hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hg hw haw.1 (fun h ↦ haw.2 h.symm)
        (hreach.trans (VertReachable.of_mem_edgeSet (H := T.deleteEdge g)
          (mem_deleteEdge_edgeSet_iff.mpr ⟨hf, hgf.symm⟩) hv₂ haf))
    have hmem : walkTreeEdge v₁ (walkToSeq q []) f ∈ E(walkTree T lt v₁) :=
      mem_walkTree_edgeSet_iff.mpr
        ⟨walkToSeq q [], f, hspec.1, ⟨hf, hspec.2.1.symm ▸ hv₂⟩, hdisj, rfl⟩
    have hsub := (walkTree T lt v₁).subset_vertexSet_of_mem_edgeSet hmem
    rw [← hmap_edge hspec.1 ⟨hf, hspec.2.1.symm ▸ hv₂⟩ hdisj,
      Hypergraph.mapSet_symm_mapSet eqv hsub]
    exact hmem

/-- For `2 ≤ k`, any `k`-tree `T`, relation `lt` on `V`, and `u ∈ V(T)`, the
`k`-walk-tree `walkTree T lt u` is isomorphic to `T`. -/
theorem walkTree_iso_of_isKTree {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T)
    {lt : V → V → Prop} {u : V} (hu : u ∈ V(T)) :
    Nonempty ((walkTree T lt u).Iso T) :=
  ⟨walkTreeIsoOfIsKTree hk hT lt hu⟩

private lemma walkSeqEnd_append_singleton (u : V) (e : Set V) (w : V) (Q : List (Set V × V)) :
    walkSeqEnd u (Q ++ [(e, w)]) = walkSeqEnd w Q := by
  cases Q <;> rfl

private lemma walkSeqForbidden_append_singleton (lt : V → V → Prop) (u : V) (e : Set V) (w : V) :
    ∀ Q : List (Set V × V),
      walkSeqForbidden lt u (Q ++ [(e, w)]) = walkSeqForbidden lt w Q ∪ stepForbidden lt u e w
  | [] => by simp
  | (e', w') :: tail => by
    rw [List.cons_append, walkSeqForbidden_cons, walkSeqForbidden_cons,
      walkSeqForbidden_append_singleton lt u e w tail, walkSeqEnd_append_singleton]
    exact Set.union_right_comm _ _ _

private lemma isConflictFreeSeq_induce_sdiff_iff {H : Hypergraph V} {lt : V → V → Prop} {u : V}
    (hu : u ∈ V(H)) {e : Set V} (he : e ∈ H.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    ∀ Q : List (Set V × V),
      IsConflictFreeSeq (H.induce (V(H) \ stepForbidden lt u e w)) lt w Q ↔
        IsConflictFreeSeq H lt u (Q ++ [(e, w)]) := by
  intro Q
  let S := stepForbidden lt u e w
  let H' := H.induce (V(H) \ S)
  have hw_notS : w ∉ S := fun h ↦ by
    rcases mem_stepForbidden_iff.mp h with hwu | ⟨⟨_, hnot⟩, _⟩
    exacts [hw.2 hwu, hnot (Or.inr rfl)]
  induction Q with
  | nil =>
    simp only [isConflictFreeSeq_nil_iff, induce_vertexSet, Set.mem_inter_iff, Set.mem_sdiff,
      List.nil_append, isConflictFreeSeq_cons_iff, walkSeqEnd_nil, walkSeqForbidden_nil]
    exact ⟨fun ⟨hwH, _⟩ ↦ ⟨hu, he, hw, disjoint_bot_right⟩,
      fun _ ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he.1 hw.1,
        H.mem_vertexSet_of_mem_edgeSet he.1 hw.1, hw_notS⟩⟩
  | cons p tail ih =>
    rcases p with ⟨e', w'⟩
    simp only [List.cons_append, isConflictFreeSeq_cons_iff, ih,
      walkSeqEnd_append_singleton, walkSeqForbidden_append_singleton]
    have hinc_iff : e' ∈ H'.incEdges (walkSeqEnd w tail) ↔
        e' ∈ H.incEdges (walkSeqEnd w tail) ∧ Disjoint e' S := by
      simp only [H', mem_incEdges_iff, mem_induce_edgeSet_iff, Set.subset_sdiff]
      exact ⟨fun ⟨⟨he'H, _, hdisj⟩, hw'⟩ ↦ ⟨⟨he'H, hw'⟩, hdisj⟩,
        fun ⟨⟨he'H, hw'⟩, hdisj⟩ ↦ ⟨⟨he'H, H.subset_vertexSet_of_mem_edgeSet he'H, hdisj⟩, hw'⟩⟩
    rw [hinc_iff, Set.disjoint_union_right]; tauto

private lemma childTree_walkTree_mem_iff {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {lt : V → V → Prop} {u : V} (hu : u ∈ V(H))
    {e : Set V} (he : e ∈ H.incEdges u) {w : V} (hw : w ∈ e \ {u}) (P : List (Set V × V)) :
    P ∈ V(childTree (walkTree H lt u) [] (walkTreeEdge u [] e) [(e, w)]) ↔
      ∃ Q, P = Q ++ [(e, w)] ∧ IsConflictFreeSeq H lt u (Q ++ [(e, w)]) := by
  let T := walkTree H lt u
  have hT := walkTree_isKTree hk hH (lt := lt) hu
  let f₀ := walkTreeEdge u [] e
  have hf₀ : f₀ ∈ T.incEdges [] :=
    ⟨mem_walkTree_edgeSet_iff.mpr ⟨[], e, hu, he, disjoint_bot_right, rfl⟩,
      mem_walkTreeEdge_iff.mpr (Or.inl rfl)⟩
  have hw₀ : [(e, w)] ∈ f₀ \ {[]} :=
    ⟨mem_walkTreeEdge_iff.mpr (Or.inr ⟨w, hw, rfl⟩), fun h ↦ by simp at h⟩
  rw [hT.childTree_vertexSet hf₀ hw₀, mem_componentOf_iff]
  constructor
  · rintro ⟨_, -, hrel⟩
    have hbase : ∃ Q, [(e, w)] = Q ++ [(e, w)] ∧ IsConflictFreeSeq H lt u (Q ++ [(e, w)]) :=
      ⟨[], rfl, isConflictFreeSeq_cons_iff.mpr ⟨hu, he, hw, disjoint_bot_right⟩⟩
    induction hrel with
    | refl => exact hbase
    | @tail A B _ hadj ih =>
      obtain ⟨Q_A, rfl, hQ_A⟩ := ih
      obtain ⟨g, hg, hAg, hBg⟩ := hadj
      obtain ⟨hgT, hgne⟩ := mem_deleteEdge_edgeSet_iff.mp hg
      obtain ⟨P₀, e₀, hP₀, he₀, hd₀, rfl⟩ := mem_walkTree_edgeSet_iff.mp hgT
      have hP₀_ne : P₀ ≠ [] := fun hnil ↦ by
        subst hnil
        rcases mem_walkTreeEdge_iff.mp hAg with h0 | ⟨z, _, hz⟩
        · exact List.append_ne_nil_of_right_ne_nil Q_A (List.cons_ne_nil _ _) h0
        · have hq : Q_A = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length hz; simp only [List.length_append, List.length_cons,
              List.length_nil] at this; omega)
          subst hq
          have he_eq : e = e₀ := (Prod.mk.inj (List.cons.inj hz).1).1
          exact hgne (by dsimp only [f₀]; rw [he_eq])
      have hP₀_suf : ∃ Q₀, P₀ = Q₀ ++ [(e, w)] := by
        rcases mem_walkTreeEdge_iff.mp hAg with rfl | ⟨_, _, hcons⟩
        · exact ⟨Q_A, rfl⟩
        · cases Q_A with
          | nil =>
            simp only [List.nil_append] at hcons
            exact (hP₀_ne (List.cons.inj hcons).2.symm).elim
          | cons _ t => exact ⟨t, (List.cons.inj hcons).2.symm⟩
      obtain ⟨Q₀, rfl⟩ := hP₀_suf
      rcases mem_walkTreeEdge_iff.mp hBg with rfl | ⟨z, hz, rfl⟩
      · exact ⟨Q₀, rfl, hP₀⟩
      · exact ⟨(e₀, z) :: Q₀, rfl, isConflictFreeSeq_cons_iff.mpr ⟨hP₀, he₀, hz, hd₀⟩⟩
  · rintro ⟨Q, rfl, hQ⟩
    induction Q with
    | nil => exact VertReachable.refl (mem_walkTree_vertexSet_iff.mpr hQ)
    | cons p tail ih =>
      rcases p with ⟨e', w'⟩
      have hQ' : IsConflictFreeSeq H lt u ((e', w') :: (tail ++ [(e, w)])) := by
        simpa [List.cons_append] using hQ
      rcases isConflictFreeSeq_cons_iff.mp hQ' with ⟨htail, he', hw', hd'⟩
      have hne_f₀ : walkTreeEdge u (tail ++ [(e, w)]) e' ≠ f₀ := fun heq ↦ by
        have hmem : [] ∈ walkTreeEdge u (tail ++ [(e, w)]) e' :=
          heq ▸ mem_walkTreeEdge_iff.mpr (Or.inl rfl)
        rcases mem_walkTreeEdge_iff.mp hmem with h0 | ⟨_, _, h1⟩
        · simp at h0
        · simp at h1
      have hedge : walkTreeEdge u (tail ++ [(e, w)]) e' ∈ E(T.deleteEdge f₀) :=
        mem_deleteEdge_edgeSet_iff.mpr
          ⟨mem_walkTree_edgeSet_iff.mpr ⟨tail ++ [(e, w)], e', htail, he', hd', rfl⟩, hne_f₀⟩
      exact (ih htail).trans (VertReachable.of_mem_edgeSet hedge
        (mem_walkTreeEdge_iff.mpr (Or.inl rfl))
        (mem_walkTreeEdge_iff.mpr (Or.inr ⟨w', hw', rfl⟩)))

/-- Explicit isomorphism between the induced walk-tree on `V(H) \ stepForbidden lt u e w` and
the rooted child subtree `childTree (walkTree H lt u) [] (walkTreeEdge u [] e) [(e, w)]`. -/
@[nolint defsWithUnderscore]
noncomputable def childTreeWalkTreeIso {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) {lt : V → V → Prop} {u : V} (hu : u ∈ V(H))
    {e : Set V} (he : e ∈ H.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    (walkTree (H.induce (V(H) \ stepForbidden lt u e w)) lt w).Iso
      (childTree (walkTree H lt u) [] (walkTreeEdge u [] e) [(e, w)]) := by
  let S := stepForbidden lt u e w
  let H' := H.induce (V(H) \ S)
  let G₁ := walkTree H' lt w
  let G₂ := childTree (walkTree H lt u) [] (walkTreeEdge u [] e) [(e, w)]
  have hT := walkTree_isKTree hk hH (lt := lt) hu
  have hf₀ : walkTreeEdge u [] e ∈ (walkTree H lt u).incEdges [] :=
    ⟨mem_walkTree_edgeSet_iff.mpr ⟨[], e, hu, he, disjoint_bot_right, rfl⟩,
      mem_walkTreeEdge_iff.mpr (Or.inl rfl)⟩
  have hw₀ : [(e, w)] ∈ walkTreeEdge u [] e \ {[]} :=
    ⟨mem_walkTreeEdge_iff.mpr (Or.inr ⟨w, hw, rfl⟩), fun h ↦ by simp at h⟩
  let toFun : V(G₁) → V(G₂) := fun Q ↦
    ⟨Q.1 ++ [(e, w)], (childTree_walkTree_mem_iff hk hH hu he hw _).mpr
      ⟨Q.1, rfl, (isConflictFreeSeq_induce_sdiff_iff hu he hw Q.1).mp Q.2⟩⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun Q₁ Q₂ heq ↦ Subtype.ext (List.append_cancel_right (congrArg Subtype.val heq)), ?_⟩
    rintro ⟨P, hP⟩
    obtain ⟨Q, rfl, hQ⟩ := (childTree_walkTree_mem_iff hk hH hu he hw P).mp hP
    exact ⟨⟨Q, (isConflictFreeSeq_induce_sdiff_iff hu he hw Q).mpr hQ⟩, rfl⟩
  let eqv := Equiv.ofBijective toFun hbij
  have hmap_eq : ∀ s ⊆ V(G₁),
      Hypergraph.mapSet eqv s = (fun Q ↦ Q ++ [(e, w)]) '' s := fun s hs ↦ by
    ext P; simp only [Hypergraph.mem_mapSet_iff, Set.mem_image, eqv, Equiv.ofBijective_apply,
      toFun]
    exact ⟨fun ⟨Q, hQs, hQP⟩ ↦ ⟨Q.1, hQs, hQP⟩,
      fun ⟨Q, hQs, hQP⟩ ↦ ⟨⟨Q, hs hQs⟩, hQs, hQP⟩⟩
  have hG₂_edge : ∀ g, g ∈ E(G₂) ↔ g ∈ E(walkTree H lt u) ∧ g ⊆ V(G₂) := fun g ↦ by
    change g ∈ E(childTree (walkTree H lt u) [] (walkTreeEdge u [] e) [(e, w)]) ↔ _
    rw [hT.childTree_eq_induce_deleteEdge hf₀ hw₀, mem_induce_edgeSet_iff,
      hT.childTree_vertexSet hf₀ hw₀]
  refine Iso.ofBijectiveEdges eqv ?_ ?_
  · rintro _ ⟨P₀, e₀, hP₀, he₀, hd₀, rfl⟩
    have hsub : walkTreeEdge w P₀ e₀ ⊆ V(G₁) := G₁.subset_vertexSet_of_mem_edgeSet
      (mem_walkTree_edgeSet_iff.mpr ⟨P₀, e₀, hP₀, he₀, hd₀, rfl⟩)
    rw [hmap_eq _ hsub]
    have himg : (fun Q ↦ Q ++ [(e, w)]) '' walkTreeEdge w P₀ e₀ =
        walkTreeEdge u (P₀ ++ [(e, w)]) e₀ := by
      ext P; simp only [Set.mem_image, mem_walkTreeEdge_iff, walkSeqEnd_append_singleton]
      exact ⟨fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸ hQ.elim (fun h ↦ Or.inl (congrArg (· ++ [(e, w)]) h))
          fun ⟨z, hz, h⟩ ↦ Or.inr ⟨z, hz, by subst h; rfl⟩,
        fun h ↦ h.elim (fun h ↦ ⟨P₀, Or.inl rfl, h.symm⟩)
          fun ⟨z, hz, h⟩ ↦ ⟨(e₀, z) :: P₀, Or.inr ⟨z, hz, rfl⟩, h.symm⟩⟩
    rw [himg, hG₂_edge]
    have hP₀' : IsConflictFreeSeq H lt u (P₀ ++ [(e, w)]) :=
      (isConflictFreeSeq_induce_sdiff_iff hu he hw P₀).mp hP₀
    have he₀' : e₀ ∈ H.incEdges (walkSeqEnd u (P₀ ++ [(e, w)])) := by
      rw [walkSeqEnd_append_singleton]; exact ⟨(mem_induce_edgeSet_iff.mp he₀.1).1, he₀.2⟩
    have hd₀' : Disjoint e₀ (walkSeqForbidden lt u (P₀ ++ [(e, w)])) := by
      rw [walkSeqForbidden_append_singleton, Set.disjoint_union_right]
      exact ⟨hd₀, (Set.subset_sdiff.mp (mem_induce_edgeSet_iff.mp he₀.1).2).2⟩
    refine ⟨mem_walkTree_edgeSet_iff.mpr ⟨P₀ ++ [(e, w)], e₀, hP₀', he₀', hd₀', rfl⟩,
      fun P hP ↦ ?_⟩
    rcases mem_walkTreeEdge_iff.mp hP with rfl | ⟨z, hz, rfl⟩
    · exact (childTree_walkTree_mem_iff hk hH hu he hw _).mpr ⟨P₀, rfl, hP₀'⟩
    · exact (childTree_walkTree_mem_iff hk hH hu he hw _).mpr
        ⟨(e₀, z) :: P₀, rfl, isConflictFreeSeq_cons_iff.mpr ⟨hP₀', he₀', hz, hd₀'⟩⟩
  · intro g hg
    obtain ⟨hgT, hgV⟩ := (hG₂_edge g).mp hg
    obtain ⟨P₁, e₀, hP₁, he₀, hd₀, rfl⟩ := mem_walkTree_edgeSet_iff.mp hgT
    obtain ⟨P₀, rfl, hP₀'⟩ := (childTree_walkTree_mem_iff hk hH hu he hw P₁).mp
      (hgV (mem_walkTreeEdge_iff.mpr (Or.inl rfl)))
    have hP₀ : IsConflictFreeSeq H' lt w P₀ :=
      (isConflictFreeSeq_induce_sdiff_iff hu he hw P₀).mpr hP₀'
    rw [walkSeqForbidden_append_singleton, Set.disjoint_union_right] at hd₀
    rw [walkSeqEnd_append_singleton] at he₀
    have he₀' : e₀ ∈ H'.incEdges (walkSeqEnd w P₀) := ⟨mem_induce_edgeSet_iff.mpr
      ⟨he₀.1, Set.subset_sdiff.mpr ⟨H.subset_vertexSet_of_mem_edgeSet he₀.1, hd₀.2⟩⟩, he₀.2⟩
    have hfG₁ : walkTreeEdge w P₀ e₀ ∈ E(G₁) :=
      mem_walkTree_edgeSet_iff.mpr ⟨P₀, e₀, hP₀, he₀', hd₀.1, rfl⟩
    have hsub : walkTreeEdge w P₀ e₀ ⊆ V(G₁) := G₁.subset_vertexSet_of_mem_edgeSet hfG₁
    have himg : Hypergraph.mapSet eqv (walkTreeEdge w P₀ e₀) =
        walkTreeEdge u (P₀ ++ [(e, w)]) e₀ := by
      rw [hmap_eq _ hsub]
      ext P; simp only [Set.mem_image, mem_walkTreeEdge_iff, walkSeqEnd_append_singleton]
      exact ⟨fun ⟨Q, hQ, hQP⟩ ↦ hQP ▸ hQ.elim (fun h ↦ Or.inl (congrArg (· ++ [(e, w)]) h))
          fun ⟨z, hz, h⟩ ↦ Or.inr ⟨z, hz, by subst h; rfl⟩,
        fun h ↦ h.elim (fun h ↦ ⟨P₀, Or.inl rfl, h.symm⟩)
          fun ⟨z, hz, h⟩ ↦ ⟨(e₀, z) :: P₀, Or.inr ⟨z, hz, rfl⟩, h.symm⟩⟩
    rw [← himg, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact hfG₁

/-- Action of `childTreeWalkTreeIso` on vertices: appends `[(e, w)]`. -/
@[simp] theorem childTreeWalkTreeIso_toEquiv_apply {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) {lt : V → V → Prop} {u : V} (hu : u ∈ V(H)) {e : Set V}
    (he : e ∈ H.incEdges u) {w : V} (hw : w ∈ e \ {u})
    (Q : V(walkTree (H.induce (V(H) \ stepForbidden lt u e w)) lt w)) :
    ((childTreeWalkTreeIso hk hH hu he hw).toEquiv Q).1 = Q.1 ++ [(e, w)] := by
  simp [childTreeWalkTreeIso]; rfl

/-- **Child-subtree walk-tree isomorphism**: for `2 ≤ k`, `IsKGraph k H`, strict total order
`lt`, `u ∈ V(H)`, `e ∈ H.incEdges u`, and `w ∈ e \ {u}`,
`walkTree (H.induce (V(H) \ stepForbidden lt u e w)) lt w` is isomorphic to the rooted child
subtree `childTree (walkTree H lt u) [] (walkTreeEdge u [] e) [(e, w)]`. -/
theorem childTree_walkTree_iso {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {lt : V → V → Prop} {u : V} (hu : u ∈ V(H))
    {e : Set V} (he : e ∈ H.incEdges u) {w : V} (hw : w ∈ e \ {u}) :
    Nonempty ((walkTree (H.induce (V(H) \ stepForbidden lt u e w)) lt w).Iso
      (childTree (walkTree H lt u) [] (walkTreeEdge u [] e) [(e, w)])) :=
  ⟨childTreeWalkTreeIso hk hH hu he hw⟩

end WalkTreeDef


end Papers.arxiv_2605_14882
