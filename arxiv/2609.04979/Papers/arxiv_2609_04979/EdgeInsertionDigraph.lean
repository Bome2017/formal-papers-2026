module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.EdgeInsertionChoices

/-!
# Merged Insertion Digraph, Adjacency API, and Acyclicity

Defines `mergeInsertDigraph`, its full edge-characterization `@[simp]` API, elimination principle,
and topological-rank acyclicity proof for Section 3 of Yu and Zhang (`arXiv:2609.04979`).
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation
open BinaryPhylogeneticNetwork (isReticEdge_iff isTreeEdge_iff)

section MergeDigraph
variable {V₁ L₁ V₂ L₂ : Type*} [Fintype V₁] [Fintype L₁] [Fintype V₂] [Fintype L₂]

theorem ne_root_of_adj_src (A_src : BinaryPhylogeneticNetwork V₁ L₁) {u v : V₁}
    (h : A_src.digraph.Adj u v) : v ≠ A_src.root := fun hv ↦ by
  have := A_src.root_inDegree; have := Digraph.inDegree_pos_iff.mpr ⟨u, hv ▸ h⟩; omega
theorem ne_root_of_adj_tgt (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {u v : V₂}
    (h : A_tgt.digraph.Adj u v) : v ≠ A_tgt.root := fun hv ↦ by
  have := A_tgt.root_inDegree; have := Digraph.inDegree_pos_iff.mpr ⟨u, hv ▸ h⟩; omega

variable [DecidableEq V₁] [DecidableEq V₂]

/-- Directed graph of the cross-edge insertion construction on `(A_src, A_tgt, b, tc)`. -/
def mergeInsertDigraph (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    Digraph (MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c) where
  Adj x y := (x = .root ∧ y = .w) ∨
    (∃ u v : V₁, A_src.IsReticEdge u v ∧
      x = toMergeSrc A_src A_tgt c u ∧ y = toMergeSrc A_src A_tgt c v) ∨
    (∃ e : TreeEdges A_src, InChain (toMergeSrc A_src A_tgt c e.1.1)
      (toMergeSrc A_src A_tgt c e.1.2) ((b.buckets e).map .subSrc) x y) ∨
    (∃ r : Fin c, x = .subSrc r ∧ y = .subTgt r) ∨
    (∃ u v : V₂, A_tgt.digraph.Adj u v ∧ (∀ r : Fin c, (u, v) ≠ tcTargetEdge A_tgt tc r) ∧
      x = toMergeTgt A_src A_tgt c u ∧ y = toMergeTgt A_src A_tgt c v) ∨
    (∃ r : Fin c, (x = toMergeTgt A_src A_tgt c (tcTargetEdge A_tgt tc r).1 ∧ y = .subTgt r) ∨
      (x = .subTgt r ∧ y = toMergeTgt A_src A_tgt c (tcTargetEdge A_tgt tc r).2))

section AdjAPI
variable (A_src : BinaryPhylogeneticNetwork V₁ L₁)
  (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
  (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c)

theorem mergeInsertDigraph_adj_def (x y : MergeVert {x : V₁ // x ≠ A_src.root}
    {x : V₂ // x ≠ A_tgt.root} c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj x y ↔ (x = .root ∧ y = .w) ∨
      (∃ u v : V₁, A_src.IsReticEdge u v ∧
        x = toMergeSrc A_src A_tgt c u ∧ y = toMergeSrc A_src A_tgt c v) ∨
      (∃ e : TreeEdges A_src, InChain (toMergeSrc A_src A_tgt c e.1.1)
        (toMergeSrc A_src A_tgt c e.1.2) ((b.buckets e).map .subSrc) x y) ∨
      (∃ r : Fin c, x = .subSrc r ∧ y = .subTgt r) ∨
      (∃ u v : V₂, A_tgt.digraph.Adj u v ∧ (∀ r : Fin c, (u, v) ≠ tcTargetEdge A_tgt tc r) ∧
        x = toMergeTgt A_src A_tgt c u ∧ y = toMergeTgt A_src A_tgt c v) ∨
      (∃ r : Fin c, (x = toMergeTgt A_src A_tgt c (tcTargetEdge A_tgt tc r).1 ∧ y = .subTgt r) ∨
        (x = .subTgt r ∧ y = toMergeTgt A_src A_tgt c (tcTargetEdge A_tgt tc r).2)) := Iff.rfl

theorem mem_map_subSrc {V₁' V₂' : Type*} {c : ℕ} {l : List (Fin c)}
    {x : MergeVert V₁' V₂' c} (h : x ∈ l.map .subSrc) : ∃ r, x = .subSrc r :=
  let ⟨r, _, hr⟩ := List.mem_map.mp h; ⟨r, hr.symm⟩

private lemma map_subSrc_eq_append_cons {V₁' V₂' : Type*} {c : ℕ} {r₁ r₂ : Fin c} :
    ∀ {l : List (Fin c)} {l₁ l₂ : List (MergeVert V₁' V₂' c)},
      l.map .subSrc = l₁ ++ .subSrc r₁ :: .subSrc r₂ :: l₂ → ∃ a b, l = a ++ r₁ :: r₂ :: b
  | [], [], _, h | [], _ :: _, _, h | [_], [], _, h | [_], _ :: _, _, h => by simp at h
  | _ :: _ :: t, [], _, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq, MergeVert.subSrc.injEq] at h
    exact ⟨[], t, by rw [h.1, h.2.1, List.nil_append]⟩
  | a :: _, _ :: _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨a', b', hab⟩ := map_subSrc_eq_append_cons h.2; exact ⟨a :: a', b', by rw [hab]; rfl⟩

omit [DecidableEq V₂] in
private lemma inChain_bucket_cases {e : TreeEdges A_src} {x y}
    (he : InChain (toMergeSrc A_src A_tgt c e.1.1) (toMergeSrc A_src A_tgt c e.1.2)
      ((b.buckets e).map .subSrc) x y) :
    (b.buckets e = [] ∧ x = toMergeSrc A_src A_tgt c e.1.1 ∧
      y = toMergeSrc A_src A_tgt c e.1.2) ∨
    (∃ r, (b.buckets e).head? = some r ∧ x = toMergeSrc A_src A_tgt c e.1.1 ∧ y = .subSrc r) ∨
    (∃ l₁ l₂ r₁ r₂, b.buckets e = l₁ ++ r₁ :: r₂ :: l₂ ∧ x = .subSrc r₁ ∧ y = .subSrc r₂) ∨
    (∃ r, (b.buckets e).getLast? = some r ∧ x = .subSrc r ∧
      y = toMergeSrc A_src A_tgt c e.1.2) := by
  rcases InChain_cases he with ⟨hms, hx, hy⟩ | ⟨_, _, hms, hx, hy⟩ |
      ⟨_, _, m₁, m₂, hms, hx, hy⟩ | ⟨_, m, hms, hx, hy⟩
  · exact .inl ⟨List.map_eq_nil_iff.mp hms, hx, hy⟩
  · cases hbk : b.buckets e <;> simp_all
  · obtain ⟨r₁, rfl⟩ := mem_map_subSrc (by rw [hms]; simp : m₁ ∈ _)
    obtain ⟨r₂, rfl⟩ := mem_map_subSrc (by rw [hms]; simp : m₂ ∈ _)
    obtain ⟨a, d, had⟩ := map_subSrc_eq_append_cons hms
    exact .inr (.inr (.inl ⟨a, d, r₁, r₂, had, hx, hy⟩))
  · obtain ⟨r, rfl⟩ := mem_map_subSrc (by rw [hms]; simp : m ∈ _)
    cases hgl : (b.buckets e).getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp hgl] at hms
    | some r' =>
      have hl := congrArg List.getLast? hms
      rw [List.getLast?_map, hgl, List.getLast?_append_cons] at hl
      simp only [Option.map_some, List.getLast?_singleton, Option.some.injEq,
        MergeVert.subSrc.injEq] at hl
      exact .inr (.inr (.inr ⟨r', rfl, hl ▸ hx, hy⟩))

theorem mergeInsertDigraph_adj_elim {P : Prop} {x y : MergeVert {x : V₁ // x ≠ A_src.root}
    {x : V₂ // x ≠ A_tgt.root} c} (h : (mergeInsertDigraph A_src A_tgt b tc).Adj x y)
    (h1 : x = .root → y = .w → P := by intro _ _; simp_all)
    (h2 : ∀ u v : V₁, v ≠ A_src.root → A_src.IsReticEdge u v →
      toMergeSrc A_src A_tgt c u = x → toMergeSrc A_src A_tgt c v = y → P := by
      intro _ _ _ _ _ _; simp_all)
    (h3 : ∀ e : TreeEdges A_src, e.1.2 ≠ A_src.root →
      InChain (toMergeSrc A_src A_tgt c e.1.1) (toMergeSrc A_src A_tgt c e.1.2)
        ((b.buckets e).map .subSrc) x y → P := by
      intro e _ he
      rcases InChain.snd_mem he with hy | hy <;> rcases InChain.fst_mem he with hx | hx
      all_goals try obtain ⟨_, hx⟩ := mem_map_subSrc hx
      all_goals try obtain ⟨_, hy⟩ := mem_map_subSrc hy
      all_goals have hx' := hx.symm; have hy' := hy.symm
      all_goals first | (clear hx hy; simp_all; done) | (clear hx' hy'; simp_all; done) |
        (clear hx hy'; simp_all; done) | (clear hx' hy; simp_all; done))
    (h4 : ∀ r : Fin c, x = .subSrc r → y = .subTgt r → P := by intro _ _ _; simp_all)
    (h5 : ∀ u v : V₂, v ≠ A_tgt.root → A_tgt.digraph.Adj u v →
      (∀ r, (u, v) ≠ tcTargetEdge A_tgt tc r) →
      toMergeTgt A_src A_tgt c u = x → toMergeTgt A_src A_tgt c v = y → P := by
      intro _ _ _ _ _ _ _; simp_all)
    (h6 : ∀ r : Fin c, toMergeTgt A_src A_tgt c (tcTargetEdge A_tgt tc r).1 = x →
      y = .subTgt r → P := by intro _ _ _; simp_all)
    (h7 : ∀ r : Fin c, (tcTargetEdge A_tgt tc r).2 ≠ A_tgt.root →
      x = .subTgt r → toMergeTgt A_src A_tgt c (tcTargetEdge A_tgt tc r).2 = y → P := by
      intro _ _ _ _; simp_all) : P := by
  rcases (mergeInsertDigraph_adj_def A_src A_tgt b tc x y).mp h with
      ⟨h1', h2'⟩ | ⟨u, v, hr, hx, hy⟩ | ⟨e, he⟩ | ⟨r, hx, hy⟩ |
      ⟨u, v, hadj, hno, hx, hy⟩ | ⟨r, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
  · exact h1 h1' h2'
  · exact h2 u v (ne_root_of_adj_src A_src (isReticEdge_iff.mp hr).1) hr hx.symm hy.symm
  · exact h3 e (ne_root_of_adj_src A_src (isTreeEdge_iff.mp e.2).1) he
  · exact h4 r hx hy
  · exact h5 u v (ne_root_of_adj_tgt A_tgt hadj) hadj hno hx.symm hy.symm
  · exact h6 r hx.symm hy
  · exact h7 r (ne_root_of_adj_tgt A_tgt (tcTargetEdge_adj A_tgt tc r)) hx hy.symm

@[simp] theorem mergeInsertDigraph_adj_root (y) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj .root y ↔ y = .w :=
  ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h (h1 := fun _ hy ↦ hy),
   fun hy ↦ .inl ⟨rfl, hy⟩⟩
@[simp] theorem mergeInsertDigraph_adj_left_root (x) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj x .root :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_toMergeSrc_toMergeSrc (u v : V₁) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (toMergeSrc A_src A_tgt c u)
      (toMergeSrc A_src A_tgt c v) ↔
      A_src.IsReticEdge u v ∨ ∃ e : TreeEdges A_src, e.1 = (u, v) ∧ b.buckets e = [] := by
  refine ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
    (h2 := fun _ _ _ hr h1 h2 ↦ .inl ((toMergeSrc_inj ..).mp h1 ▸ (toMergeSrc_inj ..).mp h2 ▸ hr))
    (h3 := fun e _ he ↦ by
      rcases inChain_bucket_cases A_src A_tgt b he with ⟨hn, h1, h2⟩ | h'
      · exact .inr ⟨e, Prod.ext ((toMergeSrc_inj ..).mp h1.symm) ((toMergeSrc_inj ..).mp h2.symm),
          hn⟩
      · rcases h' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> simp_all)
    (h5 := fun _ _ hv _ _ _ h2 ↦ (hv ((toMergeSrc_eq_toMergeTgt_iff ..).mp h2.symm).2).elim), ?_⟩
  rintro (hr | ⟨e, he, hn⟩)
  exacts [.inr (.inl ⟨u, v, hr, rfl, rfl⟩), .inr (.inr (.inl ⟨e, by simp [hn, he]⟩))]
@[simp] theorem mergeInsertDigraph_adj_src_src (u v : {x : V₁ // x ≠ A_src.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.src u) (.src v) ↔ A_src.IsReticEdge u.1 v.1 ∨
      ∃ e : TreeEdges A_src, e.1 = (u.1, v.1) ∧ b.buckets e = [] := by
  simpa [toMergeSrc_of_ne _ _ _ u.2, toMergeSrc_of_ne _ _ _ v.2] using
    mergeInsertDigraph_adj_toMergeSrc_toMergeSrc A_src A_tgt b tc u.1 v.1
@[simp] theorem mergeInsertDigraph_adj_toMergeSrc_subSrc (u : V₁) (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (toMergeSrc A_src A_tgt c u) (.subSrc r) ↔
      ∃ e : TreeEdges A_src, e.1.1 = u ∧ (b.buckets e).head? = some r := by
  refine ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h (h3 := fun e _ he ↦ by
      rcases inChain_bucket_cases A_src A_tgt b he with
          ⟨_, _, h⟩ | ⟨_, hhd, h1, h2⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩
      exacts [(toMergeSrc_ne_subSrc _ _ _ _ _ h.symm).elim,
        ⟨e, (toMergeSrc_inj ..).mp h1.symm, (MergeVert.subSrc.inj h2).symm ▸ hhd⟩,
        (toMergeSrc_ne_subSrc _ _ _ _ _ h).elim, (toMergeSrc_ne_subSrc _ _ _ _ _ h).elim]), ?_⟩
  rintro ⟨e, rfl, hhd⟩; cases hbk : b.buckets e with
  | nil => simp [hbk] at hhd
  | cons _ _ =>
    simp only [hbk, List.head?_cons, Option.some.injEq] at hhd; subst hhd
    exact .inr (.inr (.inl ⟨e, by simp [hbk]⟩))
@[simp] theorem mergeInsertDigraph_adj_src_subSrc (u : {x : V₁ // x ≠ A_src.root}) (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.src u) (.subSrc r) ↔
      ∃ e : TreeEdges A_src, e.1.1 = u.1 ∧ (b.buckets e).head? = some r := by
  simpa [toMergeSrc_of_ne _ _ _ u.2] using
    mergeInsertDigraph_adj_toMergeSrc_subSrc A_src A_tgt b tc u.1 r
@[simp] theorem mergeInsertDigraph_adj_subSrc_toMergeSrc (r : Fin c) (v : V₁) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r) (toMergeSrc A_src A_tgt c v) ↔
      ∃ e : TreeEdges A_src, e.1.2 = v ∧ (b.buckets e).getLast? = some r := by
  refine ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h (h3 := fun e _ he ↦ by
      rcases inChain_bucket_cases A_src A_tgt b he with
          ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, hgl, h1, h2⟩
      exacts [(toMergeSrc_ne_subSrc _ _ _ _ _ h.symm).elim,
        (toMergeSrc_ne_subSrc _ _ _ _ _ h.symm).elim, (toMergeSrc_ne_subSrc _ _ _ _ _ h).elim,
        ⟨e, (toMergeSrc_inj ..).mp h2.symm, (MergeVert.subSrc.inj h1).symm ▸ hgl⟩]), ?_⟩
  rintro ⟨e, rfl, hgl⟩
  exact .inr (.inr (.inl ⟨e, (InChain_end_iff (fun hm ↦ let ⟨r', hr'⟩ := mem_map_subSrc hm
    toMergeSrc_ne_subSrc _ _ _ _ r' hr')).mpr (by rw [chainLast_map, hgl])⟩))
@[simp] theorem mergeInsertDigraph_adj_subSrc_src (r : Fin c) (v : {x : V₁ // x ≠ A_src.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r) (.src v) ↔
      ∃ e : TreeEdges A_src, e.1.2 = v.1 ∧ (b.buckets e).getLast? = some r := by
  simpa [toMergeSrc_of_ne _ _ _ v.2] using
    mergeInsertDigraph_adj_subSrc_toMergeSrc A_src A_tgt b tc r v.1
@[simp] theorem mergeInsertDigraph_adj_subSrc_subSrc (r₁ r₂ : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r₁) (.subSrc r₂) ↔
      ∃ e : TreeEdges A_src, ∃ l₁ l₂, b.buckets e = l₁ ++ r₁ :: r₂ :: l₂ := by
  refine ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h (h3 := fun e _ he ↦ by
      rcases inChain_bucket_cases A_src A_tgt b he with
          ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨l₁, l₂, _, _, hbk, h1, h2⟩ | ⟨_, _, _, h⟩
      exacts [(toMergeSrc_ne_subSrc _ _ _ _ _ h.symm).elim,
        (toMergeSrc_ne_subSrc _ _ _ _ _ h.symm).elim,
        ⟨e, l₁, l₂, (MergeVert.subSrc.inj h1).symm ▸ (MergeVert.subSrc.inj h2).symm ▸ hbk⟩,
        (toMergeSrc_ne_subSrc _ _ _ _ _ h.symm).elim]), ?_⟩
  rintro ⟨e, l₁, l₂, hbk⟩; refine .inr (.inr (.inl ⟨e, ?_⟩))
  rw [hbk, List.map_append, List.map_cons, List.map_cons, InChain_append_mid, InChain_cons]
  exact .inr (.inl ⟨rfl, rfl⟩)
@[simp] theorem mergeInsertDigraph_adj_subSrc_subTgt (r₁ r₂ : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r₁) (.subTgt r₂) ↔ r₁ = r₂ :=
  ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
    (h4 := fun _ h1 h2 ↦ (MergeVert.subSrc.inj h1).trans (MergeVert.subTgt.inj h2).symm),
   fun h ↦ h ▸ .inr (.inr (.inr (.inl ⟨r₁, rfl, rfl⟩)))⟩
@[simp] theorem mergeInsertDigraph_adj_toMergeTgt_toMergeTgt (u v : V₂) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (toMergeTgt A_src A_tgt c u)
      (toMergeTgt A_src A_tgt c v) ↔
      A_tgt.digraph.Adj u v ∧ ∀ r : Fin c, (u, v) ≠ tcTargetEdge A_tgt tc r :=
  ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
    (h5 := fun _ _ _ hadj hno h1 h2 ↦
      ⟨(toMergeTgt_inj ..).mp h1 ▸ (toMergeTgt_inj ..).mp h2 ▸ hadj,
       (toMergeTgt_inj ..).mp h1 ▸ (toMergeTgt_inj ..).mp h2 ▸ hno⟩),
   fun ⟨hadj, hno⟩ ↦ .inr (.inr (.inr (.inr (.inl ⟨u, v, hadj, hno, rfl, rfl⟩))))⟩
@[simp] theorem mergeInsertDigraph_adj_tgt_tgt (u v : {x : V₂ // x ≠ A_tgt.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.tgt u) (.tgt v) ↔
      A_tgt.digraph.Adj u.1 v.1 ∧ ∀ r : Fin c, (u.1, v.1) ≠ tcTargetEdge A_tgt tc r := by
  simpa [toMergeTgt_of_ne _ _ _ u.2, toMergeTgt_of_ne _ _ _ v.2] using
    mergeInsertDigraph_adj_toMergeTgt_toMergeTgt A_src A_tgt b tc u.1 v.1
@[simp] theorem mergeInsertDigraph_adj_toMergeTgt_subTgt (u : V₂) (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (toMergeTgt A_src A_tgt c u) (.subTgt r) ↔
      (tcTargetEdge A_tgt tc r).1 = u :=
  ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
    (h6 := fun _ h1 h2 ↦ (MergeVert.subTgt.inj h2).symm ▸ (toMergeTgt_inj ..).mp h1),
   fun h ↦ h ▸ .inr (.inr (.inr (.inr (.inr ⟨r, .inl ⟨rfl, rfl⟩⟩))))⟩
@[simp] theorem mergeInsertDigraph_adj_tgt_subTgt (u : {x : V₂ // x ≠ A_tgt.root}) (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.tgt u) (.subTgt r) ↔
      (tcTargetEdge A_tgt tc r).1 = u.1 := by
  simpa [toMergeTgt_of_ne _ _ _ u.2] using
    mergeInsertDigraph_adj_toMergeTgt_subTgt A_src A_tgt b tc u.1 r
@[simp] theorem mergeInsertDigraph_adj_subTgt_toMergeTgt (r : Fin c) (v : V₂) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.subTgt r) (toMergeTgt A_src A_tgt c v) ↔
      (tcTargetEdge A_tgt tc r).2 = v :=
  ⟨fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
    (h7 := fun _ _ h1 h2 ↦ (MergeVert.subTgt.inj h1).symm ▸ (toMergeTgt_inj ..).mp h2),
   fun h ↦ h ▸ .inr (.inr (.inr (.inr (.inr ⟨r, .inr ⟨rfl, rfl⟩⟩))))⟩
@[simp] theorem mergeInsertDigraph_adj_subTgt_tgt (r : Fin c) (v : {x : V₂ // x ≠ A_tgt.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj (.subTgt r) (.tgt v) ↔
      (tcTargetEdge A_tgt tc r).2 = v.1 := by
  simpa [toMergeTgt_of_ne _ _ _ v.2] using
    mergeInsertDigraph_adj_subTgt_toMergeTgt A_src A_tgt b tc r v.1
@[simp] theorem mergeInsertDigraph_adj_w_src (v : {x : V₁ // x ≠ A_src.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj .w (.src v) ↔
      v.1 = rootChild A_src ∧ b.buckets (rootTreeEdge A_src) = [] := by
  rw [← toMergeSrc_root A_src A_tgt c, ← toMergeSrc_of_ne A_src A_tgt c v.2,
    mergeInsertDigraph_adj_toMergeSrc_toMergeSrc]
  refine ⟨?_, fun ⟨hrc, hnil⟩ ↦ .inr ⟨rootTreeEdge A_src, by simp [hrc], hnil⟩⟩
  rintro (hr | ⟨e, he, hnil⟩)
  · exact (A_src.not_isReticNode_of_adj_root (isReticEdge_iff.mp hr).1
      (isReticEdge_iff.mp hr).2).elim
  · have h := (isTreeEdge_iff.mp e.2).1; rw [he] at h
    have hrc : v.1 = rootChild A_src := rootChild_eq h
    exact ⟨hrc, (Subtype.ext (he.trans (by simp [hrc])) : e = rootTreeEdge A_src) ▸ hnil⟩
@[simp] theorem mergeInsertDigraph_adj_w_subSrc (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj .w (.subSrc r) ↔
      (b.buckets (rootTreeEdge A_src)).head? = some r := by
  rw [← toMergeSrc_root A_src A_tgt c, mergeInsertDigraph_adj_toMergeSrc_subSrc]
  exact ⟨fun ⟨e, hfst, hhd⟩ ↦ (Subtype.ext (by
      rw [rootTreeEdge_val]
      exact Prod.ext hfst (rootChild_eq (hfst ▸ (isTreeEdge_iff.mp e.2).1))) :
        e = rootTreeEdge A_src) ▸ hhd,
    fun hhd ↦ ⟨rootTreeEdge A_src, by simp, hhd⟩⟩
@[simp] theorem mergeInsertDigraph_adj_w_tgt (v : {x : V₂ // x ≠ A_tgt.root}) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj .w (.tgt v) ↔
      v.1 = rootChild A_tgt ∧ ∀ r : Fin c, (tcTargetEdge A_tgt tc r).1 ≠ A_tgt.root := by
  rw [← toMergeTgt_root A_src A_tgt c, ← toMergeTgt_of_ne A_src A_tgt c v.2,
    mergeInsertDigraph_adj_toMergeTgt_toMergeTgt]
  exact ⟨fun ⟨hadj, hno⟩ ↦ ⟨rootChild_eq hadj, fun r h ↦ hno r (Prod.ext h.symm (by
      rw [tcTargetEdge_snd_eq, h, tcTargetChild_root]; exact rootChild_eq hadj))⟩,
    fun ⟨hrc, hno⟩ ↦ ⟨hrc ▸ adj_rootChild A_tgt, fun r h ↦ hno r (congrArg Prod.fst h).symm⟩⟩
@[simp] theorem mergeInsertDigraph_adj_w_subTgt (r : Fin c) :
    (mergeInsertDigraph A_src A_tgt b tc).Adj .w (.subTgt r) ↔
      (tcTargetEdge A_tgt tc r).1 = A_tgt.root := by
  simpa [toMergeTgt_root] using
    mergeInsertDigraph_adj_toMergeTgt_subTgt A_src A_tgt b tc A_tgt.root r

@[simp] theorem mergeInsertDigraph_adj_w_w : ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj .w .w :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_src_w (u : {x : V₁ // x ≠ A_src.root}) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.src u) .w :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_tgt_w (u : {x : V₂ // x ≠ A_tgt.root}) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.tgt u) .w :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_subSrc_w (r : Fin c) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r) .w :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_subTgt_w (r : Fin c) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.subTgt r) .w :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_src_tgt (u : {x : V₁ // x ≠ A_src.root})
    (v : {x : V₂ // x ≠ A_tgt.root}) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.src u) (.tgt v) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_src_subTgt (u : {x : V₁ // x ≠ A_src.root}) (r : Fin c) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.src u) (.subTgt r) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_subSrc_tgt (r : Fin c) (v : {x : V₂ // x ≠ A_tgt.root}) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.subSrc r) (.tgt v) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_tgt_src (u : {x : V₂ // x ≠ A_tgt.root})
    (v : {x : V₁ // x ≠ A_src.root}) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.tgt u) (.src v) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_tgt_subSrc (u : {x : V₂ // x ≠ A_tgt.root}) (r : Fin c) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.tgt u) (.subSrc r) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_subTgt_src (r : Fin c) (v : {x : V₁ // x ≠ A_src.root}) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.subTgt r) (.src v) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_subTgt_subSrc (r₁ r₂ : Fin c) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.subTgt r₁) (.subSrc r₂) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
@[simp] theorem mergeInsertDigraph_adj_subTgt_subTgt (r₁ r₂ : Fin c) :
    ¬ (mergeInsertDigraph A_src A_tgt b tc).Adj (.subTgt r₁) (.subTgt r₂) :=
  fun h ↦ mergeInsertDigraph_adj_elim A_src A_tgt b tc h
end AdjAPI

private lemma idxOf_lt_of_append_cons {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x y : α}
    (hnd : (l₁ ++ x :: y :: l₂).Nodup) :
    (l₁ ++ x :: y :: l₂).idxOf x < (l₁ ++ x :: y :: l₂).idxOf y := by
  have hx : x ∉ l₁ := fun h ↦ (List.nodup_append.mp hnd).2.2 x h x List.mem_cons_self rfl
  have hy : y ∉ l₁ := fun h ↦
    (List.nodup_append.mp hnd).2.2 y h y (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have hyx : x ≠ y := fun h ↦
    (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (h ▸ List.mem_cons_self)
  rw [List.idxOf_append_of_notMem hx, List.idxOf_cons_self, add_zero,
    List.idxOf_append_of_notMem hy, List.idxOf_cons_ne _ hyx, List.idxOf_cons_self]; omega

theorem mergeInsertDigraph_isAcyclic (A_src : BinaryPhylogeneticNetwork V₁ L₁)
    (A_tgt : BinaryPhylogeneticNetwork V₂ L₂) {c : ℕ}
    (b : BucketPartition (TreeEdges A_src) c) (tc : TargetChoice (FreeTreeNodes A_tgt) c) :
    (mergeInsertDigraph A_src A_tgt b tc).IsAcyclic := by
  classical
  obtain ⟨r₁, hr₁⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp A_src.acyclic
  obtain ⟨r₂, hr₂⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp A_tgt.acyclic
  let B : ℕ := 1 + (c + 1) * Fintype.card V₁
  let bucketOf (r : Fin c) : TreeEdges A_src := Classical.choose (b.exists_mem r)
  let rank : MergeVert {x : V₁ // x ≠ A_src.root} {x : V₂ // x ≠ A_tgt.root} c → ℕ
    | .root => 0 | .w => 1 + (c + 1) * (r₁ A_src.root).val | .src v => 1 + (c + 1) * (r₁ v.1).val
    | .subSrc r =>
        1 + (c + 1) * (r₁ (bucketOf r).1.1).val + ((b.buckets (bucketOf r)).idxOf r + 1)
    | .tgt v => B + 2 * (r₂ v.1).val
    | .subTgt r => B + 2 * (r₂ (tcTargetEdge A_tgt tc r).1).val + 1
  have hmul : ∀ v : V₁, (c + 1) * (r₁ v).val + (c + 1) ≤ (c + 1) * Fintype.card V₁ := fun v ↦ by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (c + 1) (Nat.succ_le_of_lt (r₁ v).isLt)
  have hw_lt : rank .w < B := by have := hmul A_src.root; dsimp only [rank, B]; omega
  have hrS : ∀ u : V₁, rank (toMergeSrc A_src A_tgt c u) = 1 + (c + 1) * (r₁ u).val := fun u ↦ by
    by_cases h : u = A_src.root <;> simp [rank, toMergeSrc_def, h]
  have hrT : ∀ v : V₂, v ≠ A_tgt.root → rank (toMergeTgt A_src A_tgt c v) = B + 2 * (r₂ v).val :=
    fun v hv ↦ by simp [rank, toMergeTgt_def, hv]
  have hleT : ∀ v : V₂, rank (toMergeTgt A_src A_tgt c v) ≤ B + 2 * (r₂ v).val := fun v ↦ by
    by_cases hv : v = A_tgt.root
    · rw [hv, toMergeTgt_root]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le hw_lt (by omega))
    · rw [hrT v hv]
  have hadj_lt : ∀ {x y}, (mergeInsertDigraph A_src A_tgt b tc).Adj x y → rank x < rank y := by
    intro x y hxy
    rcases (mergeInsertDigraph_adj_def A_src A_tgt b tc x y).mp hxy with
        ⟨rfl, rfl⟩ | ⟨u, v, hr, rfl, rfl⟩ | ⟨e, he⟩ | ⟨r, rfl, rfl⟩ |
        ⟨u, v, hadj, _, rfl, rfl⟩ | ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · dsimp only [rank]; omega
    · rw [hrS, hrS]; nlinarith [Fin.lt_def.mp (hr₁ (isReticEdge_iff.mp hr).1)]
    · rcases inChain_bucket_cases A_src A_tgt b he with ⟨_, rfl, rfl⟩ | ⟨r, hhd, rfl, rfl⟩ |
          ⟨_, _, r₁', r₂', hbk, rfl, rfl⟩ | ⟨r, hgl, rfl, rfl⟩
      · rw [hrS, hrS]; nlinarith [Fin.lt_def.mp (hr₁ (isTreeEdge_iff.mp e.2).1)]
      · have hbk := b.eq_of_mem (Classical.choose_spec (b.exists_mem r)) (List.mem_of_head? hhd)
        rw [hrS]; dsimp only [rank, bucketOf]; rw [hbk]; omega
      · have h1 := b.eq_of_mem (Classical.choose_spec (b.exists_mem r₁')) (by rw [hbk]; simp)
        have h2 := b.eq_of_mem (Classical.choose_spec (b.exists_mem r₂')) (by rw [hbk]; simp)
        have hidx := idxOf_lt_of_append_cons (hbk ▸ b.nodup e)
        rw [← hbk] at hidx; dsimp only [rank, bucketOf]; rw [h1, h2]; omega
      · have hmem := List.mem_of_getLast? hgl
        have hbk := b.eq_of_mem (Classical.choose_spec (b.exists_mem r)) hmem
        have h12 := Fin.lt_def.mp (hr₁ (isTreeEdge_iff.mp e.2).1)
        have := List.idxOf_lt_length_of_mem hmem
        have : (b.buckets e).length ≤ c := by simpa using (b.nodup e).length_le_card
        rw [hrS]; dsimp only [rank, bucketOf]; rw [hbk]; nlinarith
    · have := List.idxOf_lt_length_of_mem (Classical.choose_spec (b.exists_mem r))
      have : (b.buckets (bucketOf r)).length ≤ c := by
        simpa using (b.nodup (bucketOf r)).length_le_card
      have := hmul (bucketOf r).1.1; dsimp only [rank, bucketOf, B] at *; omega
    · have := hleT u; rw [hrT v (ne_root_of_adj_tgt A_tgt hadj)]
      have := Fin.lt_def.mp (hr₂ hadj); omega
    · exact Nat.lt_of_le_of_lt (hleT (tcTargetEdge A_tgt tc r).1) (by dsimp only [rank]; omega)
    · rw [hrT _ (ne_root_of_adj_tgt A_tgt (tcTargetEdge_adj A_tgt tc r))]
      have := Fin.lt_def.mp (hr₂ (tcTargetEdge_adj A_tgt tc r)); dsimp only [rank]; omega
  have htrans : ∀ {x y}, TransGen (mergeInsertDigraph A_src A_tgt b tc).Adj x y →
      rank x < rank y := fun h ↦ by
    induction h with | single ha => exact hadj_lt ha | tail _ ha ih => exact ih.trans (hadj_lt ha)
  exact fun _ hx ↦ Nat.lt_irrefl _ (htrans hx)
end MergeDigraph

end Papers.arxiv_2609_04979
