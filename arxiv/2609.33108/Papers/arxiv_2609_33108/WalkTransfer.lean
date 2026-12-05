module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Lu, Jingru Zhao, Li Zhang, "Vizing's
   theorem for signed multigraphs", arXiv:2609.33108, https://arxiv.org/abs/2609.33108. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33108.KempeChain
public import Papers.arxiv_2609_33108.SignedFan

/-!
# Walk Segment Transfer and Fan-Chain Lifting

This module provides walk-transfer and segment-extraction utilities bridging `KempeChain.lean`
and `SignedFan.lean` for the proofs of the extension lemmas in Section 3 of You Lu, Jingru Zhao,
and Li Zhang, *Vizing's theorem for signed multigraphs* (`arXiv:2609.33108`).

## Main declarations

- `transferWalk`, `transferWalkDeleteEdges`: lifts a walk across subgraphs (and edge-deleted
  graphs `Sg.deleteEdges F₁` to `Sg.deleteEdges F₂`) while preserving edges, trail property,
  half-edge colors, `IsKempeWalk`, and `swapOnWalk`.
- `isMaximalKempeChain_of_next_missing`: establishes `IsMaximalKempeChain` for any nonempty
  Kempe subtrail whose next required color is missing at its terminal vertex.
- `fanShift_eq_of_notMem_tail`: proves that two fan shifts `γ_s` and `γ_t` (`t ≤ s`) agree on
  every edge outside `{e_t, ..., e_{s-1}}`.
- `signedFan_kempeChain_at_hinge`: constructs and decomposes the canonical Kempe chain
  `K_{c_s, -σ(e_s)a}^{γ_s}(v_s, u)` ending at `v_ℓ e_ℓ u` (`ℓ < s`).

## Formalization Notes

None.
-/

public section

open Finset Set
open scoped Graph

universe u v

namespace Papers.arxiv_2609_33108

/-! ### Walk transfer between graphs and edge-deleted subgraphs -/

section WalkTransfer

variable {α : Type u} {β : Type v}

/-- Transport a walk `p : H₁.Walk x y` to `H₂.Walk x y` whenever every edge of `p` preserves
adjacency links from `H₁` to `H₂`. -/
def transferWalk {H₁ H₂ : Graph α β} :
    ∀ {x y : α} (p : H₁.Walk x y),
      (∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b) → H₂.Walk x y
  | _, _, .nil, _ => .nil
  | _, _, .cons e h p', hlink =>
    Graph.Walk.cons e (hlink e (by simp) _ _ h)
      (transferWalk p' fun f hf a b hab ↦ hlink f (by simp [hf]) a b hab)

/-- Definitional unfolding of `transferWalk` on `.nil`. -/
@[simp]
theorem transferWalk_nil {H₁ H₂ : Graph α β} {x : α}
    (hlink : ∀ e ∈ (.nil : H₁.Walk x x).edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b) :
    transferWalk (.nil : H₁.Walk x x) hlink = .nil :=
  (rfl)

/-- Definitional unfolding of `transferWalk` on `.cons`. -/
@[simp]
theorem transferWalk_cons {H₁ H₂ : Graph α β} {x y z : α} (e : β) (h : H₁.IsLink e x y)
    (p : H₁.Walk y z)
    (hlink : ∀ f ∈ (Graph.Walk.cons e h p).edges, ∀ a b, H₁.IsLink f a b → H₂.IsLink f a b) :
    transferWalk (Graph.Walk.cons e h p) hlink =
      Graph.Walk.cons e (hlink e (by simp) x y h)
        (transferWalk p fun f hf a b hab ↦ hlink f (by simp [hf]) a b hab) :=
  (rfl)

/-- `transferWalk` preserves the edge list of the walk. -/
@[simp]
theorem edges_transferWalk {H₁ H₂ : Graph α β} {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b) :
    (transferWalk p hlink).edges = p.edges := by
  induction p with
  | nil => rw [transferWalk_nil, Graph.Walk.edges_nil, Graph.Walk.edges_nil]
  | cons e h p' ih =>
    rw [transferWalk_cons, Graph.Walk.edges_cons, Graph.Walk.edges_cons, ih]

/-- `transferWalk` preserves the length of the walk. -/
@[simp]
theorem length_transferWalk {H₁ H₂ : Graph α β} {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b) :
    (transferWalk p hlink).length = p.length := by
  rw [← Graph.Walk.length_edges, edges_transferWalk, Graph.Walk.length_edges]

/-- `transferWalk p hlink` is nil iff `p` is nil. -/
@[simp]
theorem nil_transferWalk_iff {H₁ H₂ : Graph α β} {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b) :
    (transferWalk p hlink).Nil ↔ p.Nil := by
  rw [← Graph.Walk.edges_eq_nil, edges_transferWalk, Graph.Walk.edges_eq_nil]

/-- `transferWalk` preserves the trail property. -/
@[simp]
theorem isTrail_transferWalk_iff {H₁ H₂ : Graph α β} {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b) :
    (transferWalk p hlink).IsTrail ↔ p.IsTrail := by
  rw [Graph.Walk.isTrail_def, edges_transferWalk, Graph.Walk.isTrail_def]

/-- `transferWalk` preserves `firstColorOfWalk` when colorings agree along `p`. -/
theorem firstColorOfWalk_transferWalk {H₁ H₂ : Graph α β} {γ₁ γ₂ : β → α → ℤ} (d₀ : ℤ)
    {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b)
    (hagree : ∀ e ∈ p.edges, ∀ v, H₁.Inc e v → γ₂ e v = γ₁ e v) :
    firstColorOfWalk γ₂ d₀ (transferWalk p hlink) = firstColorOfWalk γ₁ d₀ p := by
  cases p with
  | nil => rw [transferWalk_nil, firstColorOfWalk_nil, firstColorOfWalk_nil]
  | cons e h p' =>
    rw [transferWalk_cons, firstColorOfWalk_cons, firstColorOfWalk_cons]
    exact hagree e (by simp) _ h.inc_left

/-- `transferWalk` preserves `lastColorOfWalk` when colorings agree along `p`. -/
theorem lastColorOfWalk_transferWalk {H₁ H₂ : Graph α β} {γ₁ γ₂ : β → α → ℤ} (d₀ : ℤ)
    {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b)
    (hagree : ∀ e ∈ p.edges, ∀ v, H₁.Inc e v → γ₂ e v = γ₁ e v) :
    lastColorOfWalk γ₂ d₀ (transferWalk p hlink) = lastColorOfWalk γ₁ d₀ p := by
  induction p with
  | nil => rw [transferWalk_nil, lastColorOfWalk_nil, lastColorOfWalk_nil]
  | cons e h p' ih =>
    cases p' with
    | nil =>
      rw [transferWalk_cons, transferWalk_nil, lastColorOfWalk_singleton, lastColorOfWalk_singleton]
      exact hagree e (by simp) _ h.inc_right
    | cons e' h' p'' =>
      rw [transferWalk_cons, transferWalk_cons, lastColorOfWalk_cons_cons,
        lastColorOfWalk_cons_cons]
      have hsub := ih
        (fun f hf a b hab ↦ hlink f (by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem e hf)
          a b hab)
        (fun f hf v hv ↦ hagree f (by rw [Graph.Walk.edges_cons]; exact List.mem_cons_of_mem e hf)
          v hv)
      rw [transferWalk_cons] at hsub
      exact hsub

/-- `transferWalk` preserves `nextColorOfWalk` under matching colorings and permutations. -/
theorem nextColorOfWalk_transferWalk {H₁ H₂ : Graph α β} {γ₁ γ₂ : β → α → ℤ}
    {a₁ b₁ a₂ b₂ req : ℤ} {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b)
    (hagree : ∀ e ∈ p.edges, ∀ v, H₁.Inc e v → γ₂ e v = γ₁ e v)
    (hperm : ∀ z, kempePerm a₂ b₂ z = kempePerm a₁ b₁ z) :
    nextColorOfWalk H₂ γ₂ a₂ b₂ req (transferWalk p hlink) =
      nextColorOfWalk H₁ γ₁ a₁ b₁ req p := by
  induction p generalizing req with
  | nil => rw [transferWalk_nil, nextColorOfWalk_nil, nextColorOfWalk_nil]
  | cons e h p' ih =>
    rw [transferWalk_cons, nextColorOfWalk_cons, nextColorOfWalk_cons,
      hagree e (by simp) _ h.inc_right, hperm]
    exact ih _ (fun f hf v hv ↦ hagree f (by simp [hf]) v hv)

/-- `transferWalk` preserves `IsKempeWalk` under matching colorings and permutations. -/
theorem isKempeWalk_transferWalk_iff {H₁ H₂ : Graph α β} {γ₁ γ₂ : β → α → ℤ}
    {a₁ b₁ a₂ b₂ req : ℤ} {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ a b, H₁.IsLink e a b → H₂.IsLink e a b)
    (hagree : ∀ e ∈ p.edges, ∀ v, H₁.Inc e v → γ₂ e v = γ₁ e v)
    (hperm : ∀ z, kempePerm a₂ b₂ z = kempePerm a₁ b₁ z) :
    IsKempeWalk H₂ γ₂ a₂ b₂ (transferWalk p hlink) req ↔ IsKempeWalk H₁ γ₁ a₁ b₁ p req := by
  induction p generalizing req with
  | nil => rw [transferWalk_nil]; simp
  | cons e h p' ih =>
    rw [transferWalk_cons, isKempeWalk_cons, isKempeWalk_cons,
      hagree e (by simp) _ h.inc_left, hagree e (by simp) _ h.inc_right, hperm]
    exact and_congr_right fun _ ↦ ih _ (fun f hf v hv ↦ hagree f (by simp [hf]) v hv)

/-- `swapOnWalk` on a transferred walk agrees with `swapOnWalk` on the original walk when the
Kempe permutations agree. -/
theorem swapOnWalk_transferWalk {H₁ H₂ : Graph α β} (γ : β → α → ℤ) {a₁ b₁ a₂ b₂ : ℤ}
    {x y : α} (p : H₁.Walk x y)
    (hlink : ∀ e ∈ p.edges, ∀ u v, H₁.IsLink e u v → H₂.IsLink e u v)
    (hperm : ∀ z, kempePerm a₂ b₂ z = kempePerm a₁ b₁ z) :
    swapOnWalk γ a₂ b₂ (transferWalk p hlink) = swapOnWalk γ a₁ b₁ p := by
  funext e v
  by_cases he : e ∈ p.edges
  · have he' : e ∈ (transferWalk p hlink).edges := by rwa [edges_transferWalk]
    rw [swapOnWalk_eq_of_mem _ _ _ he', swapOnWalk_eq_of_mem _ _ _ he, hperm]
  · have he' : e ∉ (transferWalk p hlink).edges := by rwa [edges_transferWalk]
    rw [swapOnWalk_eq_of_notMem _ _ _ he', swapOnWalk_eq_of_notMem _ _ _ he]

/-- An adjacency link in `Sg.deleteEdges F₁` remains valid in `Sg.deleteEdges F₂` whenever the
edge does not lie in `F₂`. -/
theorem deleteEdges_isLink_of_notMem {Sg : SignedGraph α β} {F₁ F₂ : Set β}
    {e : β} {a b : α} (h : (Sg.deleteEdges F₁).graph.IsLink e a b) (he : e ∉ F₂) :
    (Sg.deleteEdges F₂).graph.IsLink e a b := by
  rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h ⊢
  exact ⟨h.1, he⟩

/-- Transport a walk from `(Sg.deleteEdges F₁).graph` to `(Sg.deleteEdges F₂).graph` whenever
none of its edges lie in `F₂`. -/
def transferWalkDeleteEdges {Sg : SignedGraph α β} {F₁ F₂ : Set β} {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂) :
    (Sg.deleteEdges F₂).graph.Walk x y :=
  transferWalk p fun e he _ _ h ↦ deleteEdges_isLink_of_notMem h (hp e he)

/-- Definitional unfolding of `transferWalkDeleteEdges`. -/
theorem transferWalkDeleteEdges_def {Sg : SignedGraph α β} {F₁ F₂ : Set β} {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂) :
    transferWalkDeleteEdges p hp =
      transferWalk p fun e he _ _ h ↦ deleteEdges_isLink_of_notMem h (hp e he) :=
  (rfl)

/-- `transferWalkDeleteEdges` preserves the edge list. -/
@[simp]
theorem edges_transferWalkDeleteEdges {Sg : SignedGraph α β} {F₁ F₂ : Set β} {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂) :
    (transferWalkDeleteEdges p hp).edges = p.edges :=
  edges_transferWalk p _

/-- `transferWalkDeleteEdges p hp` is nil iff `p` is nil. -/
@[simp]
theorem nil_transferWalkDeleteEdges_iff {Sg : SignedGraph α β} {F₁ F₂ : Set β} {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂) :
    (transferWalkDeleteEdges p hp).Nil ↔ p.Nil :=
  nil_transferWalk_iff p _

/-- `transferWalkDeleteEdges` preserves the trail property. -/
@[simp]
theorem isTrail_transferWalkDeleteEdges_iff {Sg : SignedGraph α β} {F₁ F₂ : Set β} {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂) :
    (transferWalkDeleteEdges p hp).IsTrail ↔ p.IsTrail :=
  isTrail_transferWalk_iff p _

/-- `transferWalkDeleteEdges` preserves `firstColorOfWalk` when colorings agree along `p`. -/
theorem firstColorOfWalk_transferWalkDeleteEdges {Sg : SignedGraph α β} {F₁ F₂ : Set β}
    {γ₁ γ₂ : β → α → ℤ} (d₀ : ℤ) {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂)
    (hagree : ∀ e ∈ p.edges, ∀ v, γ₂ e v = γ₁ e v) :
    firstColorOfWalk γ₂ d₀ (transferWalkDeleteEdges p hp) = firstColorOfWalk γ₁ d₀ p :=
  firstColorOfWalk_transferWalk d₀ p _ fun e he v _ ↦ hagree e he v

/-- `transferWalkDeleteEdges` preserves `lastColorOfWalk` when colorings agree along `p`. -/
theorem lastColorOfWalk_transferWalkDeleteEdges {Sg : SignedGraph α β} {F₁ F₂ : Set β}
    {γ₁ γ₂ : β → α → ℤ} (d₀ : ℤ) {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂)
    (hagree : ∀ e ∈ p.edges, ∀ v, γ₂ e v = γ₁ e v) :
    lastColorOfWalk γ₂ d₀ (transferWalkDeleteEdges p hp) = lastColorOfWalk γ₁ d₀ p :=
  lastColorOfWalk_transferWalk d₀ p _ fun e he v _ ↦ hagree e he v

/-- `transferWalkDeleteEdges` preserves `IsKempeWalk` under matching colorings and Kempe
permutations. -/
theorem isKempeWalk_transferWalkDeleteEdges_iff {Sg : SignedGraph α β} {F₁ F₂ : Set β}
    {γ₁ γ₂ : β → α → ℤ} {a₁ b₁ a₂ b₂ req : ℤ} {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂)
    (hagree : ∀ e ∈ p.edges, ∀ v, γ₂ e v = γ₁ e v)
    (hperm : ∀ z, kempePerm a₂ b₂ z = kempePerm a₁ b₁ z) :
    IsKempeWalk (Sg.deleteEdges F₂).graph γ₂ a₂ b₂ (transferWalkDeleteEdges p hp) req ↔
      IsKempeWalk (Sg.deleteEdges F₁).graph γ₁ a₁ b₁ p req :=
  isKempeWalk_transferWalk_iff p _ (fun e he v _ ↦ hagree e he v) hperm

/-- `swapOnWalk` on `transferWalkDeleteEdges` matches `swapOnWalk` on the original walk when the
Kempe permutations agree. -/
theorem swapOnWalk_transferWalkDeleteEdges {Sg : SignedGraph α β} {F₁ F₂ : Set β}
    (γ : β → α → ℤ) {a₁ b₁ a₂ b₂ : ℤ} {x y : α}
    (p : (Sg.deleteEdges F₁).graph.Walk x y) (hp : ∀ e ∈ p.edges, e ∉ F₂)
    (hperm : ∀ z, kempePerm a₂ b₂ z = kempePerm a₁ b₁ z) :
    swapOnWalk γ a₂ b₂ (transferWalkDeleteEdges p hp) = swapOnWalk γ a₁ b₁ p :=
  swapOnWalk_transferWalk γ p _ hperm

end WalkTransfer

/-! ### Trail splitting, subwalk Kempe characterization, and fan-shift agreement -/

section SegmentHelpers

variable {α : Type u} {β : Type v}

/-- The left factor of a concatenated trail is a trail. -/
theorem isTrail_append_left {H : Graph α β} {x y z : α} {p : H.Walk x y} {q : H.Walk y z}
    (h : (p.append q).IsTrail) : p.IsTrail := by
  rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, List.nodup_append] at h
  rw [Graph.Walk.isTrail_def]
  exact h.1

/-- The right factor of a concatenated trail is a trail. -/
theorem isTrail_append_right {H : Graph α β} {x y z : α} {p : H.Walk x y} {q : H.Walk y z}
    (h : (p.append q).IsTrail) : q.IsTrail := by
  rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, List.nodup_append] at h
  rw [Graph.Walk.isTrail_def]
  exact h.2.1

/-- The edge lists of the two factors of a concatenated trail are disjoint. -/
theorem disjoint_edges_of_isTrail_append {H : Graph α β} {x y z : α}
    {p : H.Walk x y} {q : H.Walk y z} (h : (p.append q).IsTrail) :
    List.Disjoint p.edges q.edges := by
  rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, List.nodup_append] at h
  intro a ha hb
  exact h.2.2 a ha a hb rfl

/-- A nonempty `IsKempeWalk` begins with half-edge color equal to its initial requirement. -/
theorem IsKempeWalk.firstColorOfWalk_eq {H : Graph α β} {γ : β → α → ℤ} {a b req : ℤ}
    {x y : α} {p : H.Walk x y} (hp : ¬ p.Nil) (hkw : IsKempeWalk H γ a b p req) :
    firstColorOfWalk γ 0 p = req := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons _ _ _ =>
    rw [firstColorOfWalk_cons]
    rw [isKempeWalk_cons] at hkw
    exact hkw.1

/-- Any nonempty prefix of an `IsKempeWalk` followed by a link `e_next` satisfies `IsKempeWalk`
with initial color `firstColorOfWalk γ 0 q` and requires `kempePerm a b (lastColorOfWalk γ 0 q)`
on `e_next`. -/
theorem isKempeWalk_prefix_next {H : Graph α β} {γ : β → α → ℤ} {a b req : ℤ}
    {x y z w : α} {q : H.Walk x y} {e_next : β} {h_next : H.IsLink e_next y z}
    {rest : H.Walk z w}
    (hq : ¬ q.Nil) (hkw : IsKempeWalk H γ a b (q.append (.cons e_next h_next rest)) req) :
    IsKempeWalk H γ a b q (firstColorOfWalk γ 0 q) ∧
      γ e_next y = kempePerm a b (lastColorOfWalk γ 0 q) := by
  rw [isKempeWalk_append_iff, isKempeWalk_cons, nextColorOfWalk_eq_kempePerm_last _ _ _ _ _ hq]
    at hkw
  rw [hkw.1.firstColorOfWalk_eq hq]
  exact ⟨hkw.1, hkw.2.1⟩

/-- Any nonempty suffix or middle segment `q` inside `p₁.append (q.append (.cons e_next ...))`
satisfies `IsKempeWalk` with its own first half-edge color and connects into `e_next` via
`kempePerm a b (lastColorOfWalk γ 0 q)`. -/
theorem isKempeWalk_middle_next {H : Graph α β} {γ : β → α → ℤ} {a b req : ℤ}
    {v₀ x y z w : α} {p₁ : H.Walk v₀ x} {q : H.Walk x y} {e_next : β}
    {h_next : H.IsLink e_next y z} {rest : H.Walk z w}
    (hq : ¬ q.Nil)
    (hkw : IsKempeWalk H γ a b (p₁.append (q.append (.cons e_next h_next rest))) req) :
    IsKempeWalk H γ a b q (firstColorOfWalk γ 0 q) ∧
      γ e_next y = kempePerm a b (lastColorOfWalk γ 0 q) := by
  rw [isKempeWalk_append_iff] at hkw
  exact isKempeWalk_prefix_next hq hkw.2

/-- A nonempty Kempe subtrail whose next Kempe-required color is missing at its terminal vertex
`y` is automatically a maximal signed Kempe chain. -/
theorem isMaximalKempeChain_of_next_missing {Sg : SignedGraph α β} [Finite E(Sg.graph)]
    {k : ℕ} {γ : β → α → ℤ} {a b : ℤ} {x y : α} {p : Sg.graph.Walk x y}
    (hne : ¬ p.Nil) (htrail : p.IsTrail) (hkw : IsKempeWalk Sg.graph γ a b p b)
    (hmiss : kempePerm a b (lastColorOfWalk γ 0 p) ∈ missingColors Sg.graph k γ y) :
    IsMaximalKempeChain Sg γ a b x y p := by
  refine ⟨hne, htrail, hkw, fun e he hcol ↦ False.elim ?_⟩
  exact (mem_missingColors_iff.mp hmiss).2 e he hcol

/-- Two fan shifts `γ_s` and `γ_t` (`t ≤ s`) assign the same half-edge colors to any edge `e`
that is not among `F.edges[t], ..., F.edges[s-1]`. -/
theorem fanShift_eq_of_notMem_tail {Sg : SignedGraph α β} {e₀ : β} {u : α}
    {γ₀ : β → α → ℤ} {c : β → ℤ} (F : SignedFan Sg e₀ u γ₀ c)
    {t s : ℕ} (hts : t ≤ s)
    {e : β} (he : ∀ i, t ≤ i → i < F.edges.length → F.edge i ≠ e) (w : α) :
    fanShift Sg u γ₀ c F s e w = fanShift Sg u γ₀ c F t e w := by
  by_cases heF : e ∈ F.edges
  · obtain ⟨i, hi, rfl⟩ := F.mem_edges_iff.mp heF
    have hit : i < t := by
      by_contra hge
      exact he i (Nat.not_lt.mp hge) hi (F.edge_eq_getElem hi)
    exact fanShift_eq_of_lt hi (hit.trans_le hts) hit w
  · rw [fanShift_eq_of_notMem heF, fanShift_eq_of_notMem heF]

/-- Any two fan shifts `γ_s` and `γ_t` assign the same half-edge colors to every edge outside `F`.
-/
theorem fanShift_eq_of_notMem_fan {Sg : SignedGraph α β} {e₀ : β} {u : α}
    {γ₀ : β → α → ℤ} {c : β → ℤ} (F : SignedFan Sg e₀ u γ₀ c)
    {t : ℕ} {e : β} (he : e ∉ F.edges) (w : α) :
    fanShift Sg u γ₀ c F t e w = γ₀ e w :=
  fanShift_eq_of_notMem he w

end SegmentHelpers

/-! ### Canonical Kempe chain from the shifted fan in extension lemmas -/

section FanKempeChain

variable {α : Type u} {β : Type v}

/-- Under the extension-lemma contradiction assumptions on a signed fan `F` with hinge `u`
and missing color `a ∈ \overline{C}_{γ₀}(u)`, the maximal Kempe chain
`K_{c_s, -σ(e_s)a}^{γ_s}(v_s, w)` terminates at `w = u` with last edge `e_ℓ = v_ℓ u` (`ℓ < s`)
carrying color `b = r_s` at `u`. -/
theorem signedFan_kempeChain_at_hinge {Sg : SignedGraph α β} [Sg.graph.Loopless]
    [Finite E(Sg.graph)] {k : ℕ} {e₀ : β} {u : α} {γ₀ : β → α → ℤ} {c : β → ℤ}
    (F : SignedFan Sg e₀ u γ₀ c)
    (hc : IsFanColorAssignment Sg k e₀ u γ₀ c)
    (hγ₀ : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e₀}) k γ₀)
    {a : ℤ} (ha : a ∈ missingColors (Sg.deleteEdges {e₀}).graph k γ₀ u)
    (hfail : ∀ γ', IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {F.edge F.lastIndex}) k γ' →
      a ∈ missingColors (Sg.deleteEdges {F.edge F.lastIndex}).graph k γ' u →
      -(signToInt (Sg.sign (F.edge F.lastIndex))) * a ∈
        missingColors (Sg.deleteEdges {F.edge F.lastIndex}).graph k γ'
          (F.otherVertex F.lastIndex) → False)
    (hb_pres : fanReturnColor Sg c (F.edge F.lastIndex) ∈
      presentColors (Sg.deleteEdges {F.edge F.lastIndex}).graph
        (fanShift Sg u γ₀ c F F.lastIndex) u)
    (hneg_pres : -(signToInt (Sg.sign (F.edge F.lastIndex))) * a ∈
      presentColors (Sg.deleteEdges {F.edge F.lastIndex}).graph
        (fanShift Sg u γ₀ c F F.lastIndex) (F.otherVertex F.lastIndex)) :
    ∃ (T : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk (F.otherVertex F.lastIndex) u)
      (ℓ : ℕ) (_ : ℓ < F.lastIndex)
      (h_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.IsLink
        (F.edge ℓ) (F.otherVertex ℓ) u)
      (q_last : (Sg.deleteEdges {F.edge F.lastIndex}).graph.Walk
        (F.otherVertex F.lastIndex) (F.otherVertex ℓ)),
      IsMaximalKempeChain (Sg.deleteEdges {F.edge F.lastIndex})
        (fanShift Sg u γ₀ c F F.lastIndex) (c (F.edge F.lastIndex))
        (-(signToInt (Sg.sign (F.edge F.lastIndex))) * a)
        (F.otherVertex F.lastIndex) u T ∧
        lastColorOfWalk (fanShift Sg u γ₀ c F F.lastIndex) 0 T =
          fanReturnColor Sg c (F.edge F.lastIndex) ∧
        fanReturnColor Sg c (F.edge ℓ) = fanReturnColor Sg c (F.edge F.lastIndex) ∧
        T = q_last.append h_last.toWalk ∧ F.edge ℓ ∉ q_last.edges := by
  let s := F.lastIndex
  have hs_lt : s < F.edges.length := F.lastIndex_lt
  have hes_eq : F.edge s = F.edges[s] := F.edge_eq_getElem hs_lt
  let e_s := F.edge s
  let v_s := F.otherVertex s
  let c_s := c e_s
  let b := fanReturnColor Sg c e_s
  let γ_s := fanShift Sg u γ₀ c F s
  let neg_sa := -(signToInt (Sg.sign e_s)) * a
  have _ : Finite E((Sg.deleteEdges {e_s}).graph) := finite_edgeSet_deleteEdges {e_s}
  have _ : (Sg.deleteEdges {e_s}).graph.Loopless :=
    ‹Sg.graph.Loopless›.anti Graph.deleteEdges_le
  have hγ_s : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_s}) k γ_s := by
    have h := F.isZeroFreeSignedEdgeColoring_fanShift hc hγ₀ hs_lt
    rwa [← hes_eq] at h
  have ha_s : a ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s u := by
    have h := F.missingColors_fanShift_hinge (k := k) (γ₀ := γ₀) (c := c) hs_lt
    rw [← hes_eq] at h
    exact h.symm ▸ ha
  have hc_s : c_s ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s v_s := by
    have h := F.missingColors_fanShift_other (γ₀ := γ₀) hc le_rfl hs_lt
    rwa [← hes_eq] at h
  have ha0 : a ≠ 0 := ne_zero_of_mem_missingColors_of_even hγ_s.even ha_s
  have hc_s0 : c_s ≠ 0 := ne_zero_of_mem_missingColors_of_even hγ_s.even hc_s
  have hb0 : b ≠ 0 := by
    intro hb0
    have hcs0 : c_s = 0 := by
      calc c_s = -(signToInt (Sg.sign e_s)) * b :=
          (neg_signToInt_mul_fanReturnColor Sg c e_s).symm
        _ = 0 := by rw [hb0, mul_zero]
    exact hc_s0 hcs0
  have hneg_sa0 : neg_sa ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (signToInt_ne_zero _)) ha0
  obtain ⟨w, T, hT⟩ := exists_kempeChain (Sg.deleteEdges {e_s}) γ_s c_s neg_sa v_s hneg_pres
  let γ_s' := swapOnWalk γ_s c_s neg_sa T
  have hγ_s' : IsZeroFreeSignedEdgeColoring (Sg.deleteEdges {e_s}) k γ_s' :=
    hγ_s.swap_of_isMaximalKempeChain hT hc_s hneg_pres
  have hneg_sa_miss' : neg_sa ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s' v_s :=
    swapOnWalk_mem_missingColors_start hγ_s.coloring hc_s0 hneg_sa0 hT hc_s hneg_pres
  have ha_pres' : a ∈ presentColors (Sg.deleteEdges {e_s}).graph γ_s' u := by
    by_contra hnot
    have ha_miss' : a ∈ missingColors (Sg.deleteEdges {e_s}).graph k γ_s' u :=
      (mem_missingColors_iff_notMem_presentColors (mem_colorSet_of_mem_missingColors ha_s)).mpr hnot
    exact hfail γ_s' hγ_s' ha_miss' hneg_sa_miss'
  have hw : w = u := by
    by_contra hwu
    have hvs_ne_u : u ≠ v_s := (F.otherVertex_ne s).symm
    have hpeq := swapOnWalk_presentColors_of_ne hγ_s.coloring hc_s0 hneg_sa0 hT hvs_ne_u
      (Ne.symm hwu)
    rw [hpeq] at ha_pres'
    exact (mem_missingColors_iff_notMem_presentColors
      (mem_colorSet_of_mem_missingColors ha_s)).mp ha_s ha_pres'
  subst w
  have hperm_eq : ∀ z, kempePerm c_s neg_sa z = kempePerm a b z := fun z ↦ by
    have hcs_eq : c_s = -(signToInt (Sg.sign e_s)) * b :=
      (neg_signToInt_mul_fanReturnColor Sg c e_s).symm
    dsimp only [neg_sa]
    rw [hcs_eq, kempePerm_neg_signToInt_mul_both (Sg.sign e_s) hb0 ha0, kempePerm_comm]
  have hlast_eq : lastColorOfWalk γ_s 0 T = b := by
    have hvs_ne_u : v_s ≠ u := F.otherVertex_ne s
    have hpeq := swapOnWalk_presentColors_of_ne_ends_end hγ_s.coloring hc_s0 hneg_sa0 hT
      hc_s hneg_pres hvs_ne_u
    rw [hpeq, Finset.mem_insert, Finset.mem_sdiff] at ha_pres'
    rcases ha_pres' with h_eq | ⟨ha_old, _⟩
    · have ha_old_eq : kempePerm a b (lastColorOfWalk γ_s 0 T) = a := by
        rw [← hperm_eq]; exact h_eq.symm
      have harg := congrArg (kempePerm a b) ha_old_eq
      simpa [kempePerm_invol ha0 hb0, kempePerm_apply_left] using harg
    · exact ((mem_missingColors_iff_notMem_presentColors
        (mem_colorSet_of_mem_missingColors ha_s)).mp ha_s ha_old).elim
  have hb_pres0 : fanReturnColor Sg c (F.edges.getLast F.ne_nil) ∈
      presentColors (Sg.deleteEdges {e₀}).graph γ₀ u := by
    have hpres := F.presentColors_fanShift_hinge (γ₀ := γ₀) (c := c) hs_lt
    rw [← hes_eq] at hpres
    rw [← hpres, ← F.edge_lastIndex]
    exact hb_pres
  obtain ⟨ℓ, ⟨hℓ_lt, hℓ_eq⟩, _⟩ := F.existsUnique_fanReturnColor_eq_last hγ₀.coloring hb_pres0
  rw [← F.edge_lastIndex] at hℓ_eq
  have hℓ_s : ℓ < s := by simpa only [s, SignedFan.lastIndex_def] using hℓ_lt
  obtain ⟨w₀, e_last, h_last, q_last, hT_eq, _, h_last_col⟩ := hT.exists_last_edge
  have hℓ_len : ℓ < F.edges.length := by omega
  have heℓ_ne : F.edge ℓ ≠ e_s := fun h ↦ by
    have := F.edge_inj hℓ_len hs_lt h
    omega
  have heℓ_inc_s : (Sg.deleteEdges {e_s}).graph.Inc (F.edge ℓ) u := by
    rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_inc, Set.mem_singleton_iff]
    exact ⟨F.inc_edge ℓ, heℓ_ne⟩
  have heℓ_col : γ_s (F.edge ℓ) u = b := by
    dsimp only [γ_s]
    rw [F.edge_eq_getElem hℓ_len, fanShift_lt_at_hinge (hi := hℓ_len) hℓ_s,
      ← F.edge_eq_getElem hℓ_len]
    exact hℓ_eq.symm
  have he_last_eq : e_last = F.edge ℓ :=
    hγ_s.coloring.inj_at_vertex h_last.inc_right heℓ_inc_s
      (h_last_col.trans (hlast_eq.trans heℓ_col.symm))
  subst he_last_eq
  have hw₀ : w₀ = F.otherVertex ℓ := by
    have hlink_ℓ : Sg.graph.IsLink (F.edge ℓ) u (F.otherVertex ℓ) := F.isLink_edge ℓ
    have hlink_last : Sg.graph.IsLink (F.edge ℓ) u w₀ := by
      rw [SignedGraph.graph_deleteEdges, Graph.deleteEdges_isLink] at h_last
      exact h_last.1.symm
    exact hlink_last.right_unique hlink_ℓ
  subst hw₀
  have hnot_mem : F.edge ℓ ∉ q_last.edges := by
    have htr := hT.isTrail
    rw [hT_eq, Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.IsLink.edges_toWalk,
      List.nodup_append] at htr
    intro hmem
    exact htr.2.2 (F.edge ℓ) hmem (F.edge ℓ) (by simp) rfl
  exact ⟨T, ℓ, hℓ_s, h_last, q_last, hT, hlast_eq, hℓ_eq.symm, hT_eq, hnot_mem⟩

end FanKempeChain

end Papers.arxiv_2609_33108
