module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew I. Jones, Zachary Winkeler,
   "Counting Strict Gridlock on Graphs", arXiv:2603.18289, https://arxiv.org/abs/2603.18289v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18289.LowDegree
public import Papers.arxiv_2603_18289.PartitionsAndProperties
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum

/-!
# Graph Modification Operator and General-Degree Recurrence

Formalizes the graph modification operator (`NVGraph.modify`, `SimpleGraph.subdivideAt`), local
optimality and degree preservation under modification, the general-degree local recurrence
(`thm:any-degree`), and its degree-four specialization (`ex:degree-four`) from Section 3.2
(`main.tex:271-334`) of `arXiv:2603.18289v1`.

## Main declarations

* `Papers.arxiv_2603_18289.NVGraph.modify`,
  `Papers.arxiv_2603_18289.SimpleGraph.subdivideAt`: simultaneous edge subdivision, leaf
  attachment, and non-voting clique insertion at a vertex.
* `Papers.arxiv_2603_18289.isLocallyOptimalNV_modify_iff`,
  `Papers.arxiv_2603_18289.loCountNV_modify_eq_card_filter`: characterization and filtered
  coloring count under `NVGraph.modify`.
* `Papers.arxiv_2603_18289.loCountNV_any_degree`,
  `Papers.arxiv_2603_18289.loCount_any_degree`,
  `Papers.arxiv_2603_18289.loPolyNV_any_degree`,
  `Papers.arxiv_2603_18289.loPoly_any_degree`: general-degree local recurrence (`thm:any-degree`).
* `Papers.arxiv_2603_18289.loCountNV_ex_degree_four`,
  `Papers.arxiv_2603_18289.loCount_ex_degree_four`,
  `Papers.arxiv_2603_18289.loPoly_ex_degree_four`: degree-four specialization
  (`ex:degree-four`).

## Source correspondence

Corresponds to Section 3.2 (`main.tex:271-334`) of `arXiv:2603.18289v1`, matching
`degree_four_recursion_1.png`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_18289

open SimpleGraph Finset

public section

section ModifyOperator

variable {V : Type*}

/-- Modify an `NVGraph` at `v` by attaching `ℓ` leaves to `v`, subdividing voting edges `vw` for
`w ∈ S`, and adding non-voting cliques on each `T ∈ 𝒯`. -/
def NVGraph.modify (G : NVGraph V) (v : V) (ℓ : ℕ) (S : Finset V)
    (𝒯 : Finset (Finset V)) : NVGraph (V ⊕ ↥S ⊕ Fin ℓ) where
  voting :=
    { Adj := fun a b ↦ match a, b with
        | .inl x, .inl y => G.voting.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
        | .inl x, .inr (.inl w) | .inr (.inl w), .inl x => x = v ∨ x = w.1
        | .inl x, .inr (.inr _) | .inr (.inr _), .inl x => x = v
        | .inr _, .inr _ => False
      symm := ⟨fun a b h ↦ by
        rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
          first | exact ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩ | exact h⟩
      loopless := ⟨fun a h ↦ by
        rcases a with x | (_ | _) <;> [exact G.voting.loopless.irrefl x h.1; exact h; exact h]⟩ }
  nonVoting :=
    { Adj := fun a b ↦ match a, b with
        | .inl x, .inl y => G.nonVoting.Adj x y ∨ (x ≠ y ∧ ∃ T ∈ 𝒯, x ∈ T ∧ y ∈ T)
        | _, _ => False
      symm := ⟨fun a b h ↦ by
        rcases a with _ | _ <;> rcases b with _ | _ <;> try exact h
        exact h.elim (fun h1 ↦ Or.inl h1.symm)
          (fun ⟨hne, T, hT, hx, hy⟩ ↦ Or.inr ⟨hne.symm, T, hT, hy, hx⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases a with x | _ <;> try exact h
        exact h.elim (G.nonVoting.loopless.irrefl x) (fun ⟨hne, _⟩ ↦ hne rfl)⟩ }

section ModifyAdj
variable (G : NVGraph V) (v : V) (ℓ : ℕ) (S : Finset V) (𝒯 : Finset (Finset V))

lemma NVGraph.modify_voting_adj_def (a b : V ⊕ ↥S ⊕ Fin ℓ) :
    (G.modify v ℓ S 𝒯).voting.Adj a b = match a, b with
      | .inl x, .inl y => G.voting.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
      | .inl x, .inr (.inl w) | .inr (.inl w), .inl x => x = v ∨ x = w.1
      | .inl x, .inr (.inr _) | .inr (.inr _), .inl x => x = v
      | .inr _, .inr _ => False := by unfold NVGraph.modify; rfl

lemma NVGraph.modify_nonVoting_adj_def (a b : V ⊕ ↥S ⊕ Fin ℓ) :
    (G.modify v ℓ S 𝒯).nonVoting.Adj a b = match a, b with
      | .inl x, .inl y => G.nonVoting.Adj x y ∨ (x ≠ y ∧ ∃ T ∈ 𝒯, x ∈ T ∧ y ∈ T)
      | _, _ => False := by unfold NVGraph.modify; rfl

@[simp] lemma NVGraph.modify_voting_adj_inl_inl (x y : V) :
    (G.modify v ℓ S 𝒯).voting.Adj (.inl x) (.inl y) ↔
      G.voting.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S)) := by
  rw [NVGraph.modify_voting_adj_def]

@[simp] lemma NVGraph.modify_voting_adj_inl_inr_inl (x : V) (w : ↥S) :
    (G.modify v ℓ S 𝒯).voting.Adj (.inl x) (.inr (.inl w)) ↔ x = v ∨ x = w.1 := by
  rw [NVGraph.modify_voting_adj_def]

@[simp] lemma NVGraph.modify_voting_adj_inr_inl_inl (w : ↥S) (y : V) :
    (G.modify v ℓ S 𝒯).voting.Adj (.inr (.inl w)) (.inl y) ↔ y = v ∨ y = w.1 := by
  rw [NVGraph.modify_voting_adj_def]

@[simp] lemma NVGraph.modify_voting_adj_inl_inr_inr (x : V) (i : Fin ℓ) :
    (G.modify v ℓ S 𝒯).voting.Adj (.inl x) (.inr (.inr i)) ↔ x = v := by
  rw [NVGraph.modify_voting_adj_def]

@[simp] lemma NVGraph.modify_voting_adj_inr_inr_inl (i : Fin ℓ) (y : V) :
    (G.modify v ℓ S 𝒯).voting.Adj (.inr (.inr i)) (.inl y) ↔ y = v := by
  rw [NVGraph.modify_voting_adj_def]

@[simp] lemma NVGraph.modify_voting_adj_inr_inr (a b : ↥S ⊕ Fin ℓ) :
    ¬(G.modify v ℓ S 𝒯).voting.Adj (.inr a) (.inr b) := by
  rw [NVGraph.modify_voting_adj_def]; rcases a with _ | _ <;> rcases b with _ | _ <;> exact id

@[simp] lemma NVGraph.modify_nonVoting_adj_inl_inl (x y : V) :
    (G.modify v ℓ S 𝒯).nonVoting.Adj (.inl x) (.inl y) ↔
      G.nonVoting.Adj x y ∨ (x ≠ y ∧ ∃ T ∈ 𝒯, x ∈ T ∧ y ∈ T) := by
  rw [NVGraph.modify_nonVoting_adj_def]

@[simp] lemma NVGraph.modify_nonVoting_adj_inr_right (a : V ⊕ ↥S ⊕ Fin ℓ) (b : ↥S ⊕ Fin ℓ) :
    ¬(G.modify v ℓ S 𝒯).nonVoting.Adj a (.inr b) := by
  rw [NVGraph.modify_nonVoting_adj_def]; rcases a with _ | _ <;> exact id

@[simp] lemma NVGraph.modify_nonVoting_adj_inr_left (a : ↥S ⊕ Fin ℓ) (b : V ⊕ ↥S ⊕ Fin ℓ) :
    ¬(G.modify v ℓ S 𝒯).nonVoting.Adj (.inr a) b := by
  rw [NVGraph.modify_nonVoting_adj_def]; rcases b with _ | _ <;> exact id

end ModifyAdj

instance instDecidableRelModifyVotingAdj [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (ℓ : ℕ) (S : Finset V) (𝒯 : Finset (Finset V)) :
    DecidableRel (G.modify v ℓ S 𝒯).voting.Adj := fun a b ↦ match a, b with
  | .inl x, .inl y =>
      decidable_of_iff (G.voting.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))) (by simp)
  | .inl x, .inr (.inl w) | .inr (.inl w), .inl x => decidable_of_iff (x = v ∨ x = w.1) (by simp)
  | .inl x, .inr (.inr _) | .inr (.inr _), .inl x => decidable_of_iff (x = v) (by simp)
  | .inr _, .inr _ => decidable_of_iff False (by simp)

/-- Simultaneous subdivision of the edges `vw` for `w ∈ S` in a `SimpleGraph`. -/
def SimpleGraph.subdivideAt (G : SimpleGraph V) (v : V) (S : Finset V) : SimpleGraph (V ⊕ ↥S) where
  Adj a b := match a, b with
    | .inl x, .inl y => G.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
    | .inl x, .inr w | .inr w, .inl x => x = v ∨ x = w.1
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by
    rcases a with _ | _ <;> rcases b with _ | _ <;>
      first | exact ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩ | exact h⟩
  loopless := ⟨fun a h ↦ by rcases a with x | _ <;> [exact G.loopless.irrefl x h.1; exact h]⟩

section SubdivideAtAdj
variable (G : SimpleGraph V) (v : V) (S : Finset V)

lemma SimpleGraph.subdivideAt_def (a b : V ⊕ ↥S) :
    (SimpleGraph.subdivideAt G v S).Adj a b = match a, b with
      | .inl x, .inl y => G.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))
      | .inl x, .inr w | .inr w, .inl x => x = v ∨ x = w.1
      | .inr _, .inr _ => False := by unfold SimpleGraph.subdivideAt; rfl

@[simp] lemma SimpleGraph.subdivideAt_adj_inl_inl (x y : V) :
    (SimpleGraph.subdivideAt G v S).Adj (.inl x) (.inl y) ↔
      G.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S)) := by rw [SimpleGraph.subdivideAt_def]

@[simp] lemma SimpleGraph.subdivideAt_adj_inl_inr (x : V) (w : ↥S) :
    (SimpleGraph.subdivideAt G v S).Adj (.inl x) (.inr w) ↔ x = v ∨ x = w.1 := by
  rw [SimpleGraph.subdivideAt_def]

@[simp] lemma SimpleGraph.subdivideAt_adj_inr_inl (w : ↥S) (y : V) :
    (SimpleGraph.subdivideAt G v S).Adj (.inr w) (.inl y) ↔ y = v ∨ y = w.1 := by
  rw [SimpleGraph.subdivideAt_def]

@[simp] lemma SimpleGraph.subdivideAt_adj_inr_inr (w₁ w₂ : ↥S) :
    ¬(SimpleGraph.subdivideAt G v S).Adj (.inr w₁) (.inr w₂) := by
  rw [SimpleGraph.subdivideAt_def]; exact id

end SubdivideAtAdj

instance instDecidableRelSubdivideAtAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) : DecidableRel (SimpleGraph.subdivideAt G v S).Adj := fun a b ↦
  match a, b with
  | .inl x, .inl y =>
      decidable_of_iff (G.Adj x y ∧ ¬((x = v ∧ y ∈ S) ∨ (y = v ∧ x ∈ S))) (by simp)
  | .inl x, .inr w | .inr w, .inl x => decidable_of_iff (x = v ∨ x = w.1) (by simp)
  | .inr _, .inr _ => decidable_of_iff False (by simp)

/-- Isomorphism between `((NVGraph.ofSimpleGraph G).modify v 0 S ∅).voting` and
`SimpleGraph.subdivideAt G v S`. -/
def modifyZeroVotingIsoSubdivideAt (G : SimpleGraph V) (v : V) (S : Finset V) :
    ((NVGraph.ofSimpleGraph G).modify v 0 S ∅).voting ≃g SimpleGraph.subdivideAt G v S where
  toFun | .inl x => .inl x | .inr (.inl w) => .inr w | .inr (.inr i) => i.elim0
  invFun | .inl x => .inl x | .inr w => .inr (.inl w)
  left_inv | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr i) => i.elim0
  right_inv | .inl _ => rfl | .inr _ => rfl
  map_rel_iff' := by
    intro a b; rcases a with _ | (_ | i₁) <;> rcases b with _ | (_ | i₂) <;>
      first | exact i₁.elim0 | exact i₂.elim0 | simp

/-- For `ℓ = 0` and `𝒯 = ∅`, `loCountNV` on `(NVGraph.ofSimpleGraph G).modify v 0 S ∅` equals
`loCount` on `SimpleGraph.subdivideAt G v S`. -/
theorem loCountNV_modify_eq_loCount_subdivideAt [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) (k : ℕ) :
    loCountNV ((NVGraph.ofSimpleGraph G).modify v 0 S ∅) k =
      loCount (SimpleGraph.subdivideAt G v S) k := by
  classical
  have hnv : ((NVGraph.ofSimpleGraph G).modify v 0 S ∅).nonVoting = ⊥ := by
    ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp
  have hset : loSetNV ((NVGraph.ofSimpleGraph G).modify v 0 S ∅) k =
      loSet ((NVGraph.ofSimpleGraph G).modify v 0 S ∅).voting k := by
    ext c; simp [isLocallyOptimalNV_iff, hnv]
  rw [loCountNV_def, hset, ← loCount_def]
  exact loCount_iso (modifyZeroVotingIsoSubdivideAt G v S) k

private lemma mem_S_ne [Fintype V] {G : NVGraph V} [DecidableRel G.voting.Adj]
    {v : V} {S : Finset V} (hS : S ⊆ G.voting.neighborFinset v) {w : V} (hw : w ∈ S) :
    w ≠ v := ((G.voting.mem_neighborFinset v w).mp (hS hw)).ne.symm

lemma modify_voting_neighborFinset_inr_inl [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (ℓ : ℕ) (S : Finset V) (𝒯 : Finset (Finset V))
    (w : ↥S) : (G.modify v ℓ S 𝒯).voting.neighborFinset (.inr (.inl w)) = {.inl v, .inl w.1} := by
  ext a; rw [mem_neighborFinset]; rcases a with _ | (_ | _) <;> simp [mem_insert, mem_singleton]

lemma modify_voting_degree_inr_inl [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) (w : ↥S) :
    (G.modify v ℓ S 𝒯).voting.degree (.inr (.inl w)) = 2 := by
  rw [← card_neighborFinset_eq_degree, modify_voting_neighborFinset_inr_inl]
  exact Finset.card_pair (Sum.inl_injective.ne (mem_S_ne hS w.2).symm)

lemma modify_voting_neighborFinset_inr_inr [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (ℓ : ℕ) (S : Finset V) (𝒯 : Finset (Finset V))
    (i : Fin ℓ) : (G.modify v ℓ S 𝒯).voting.neighborFinset (.inr (.inr i)) = {.inl v} := by
  ext a; rw [mem_neighborFinset]; rcases a with _ | (_ | _) <;> simp

lemma modify_voting_degree_inr_inr [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (ℓ : ℕ) (S : Finset V) (𝒯 : Finset (Finset V))
    (i : Fin ℓ) : (G.modify v ℓ S 𝒯).voting.degree (.inr (.inr i)) = 1 := by
  rw [← card_neighborFinset_eq_degree, modify_voting_neighborFinset_inr_inr, Finset.card_singleton]

private lemma card_filter_neighborFinset_inl_v [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V))
    (P : V ⊕ ↥S ⊕ Fin ℓ → Prop) [DecidablePred P]
    (hPS : ∀ w : ↥S, P (.inr (.inl w)) ↔ P (.inl w.1)) :
    (((G.modify v ℓ S 𝒯).voting.neighborFinset (.inl v)).filter P).card =
      ((G.voting.neighborFinset v).filter fun y ↦ P (.inl y)).card +
        ((Finset.univ : Finset (Fin ℓ)).filter fun i ↦ P (.inr (.inr i))).card := by
  rw [← Finset.card_disjSum]
  let φ : V ⊕ ↥S ⊕ Fin ℓ → V ⊕ Fin ℓ
    | .inl y => .inl y | .inr (.inl w) => .inl w.1 | .inr (.inr i) => .inr i
  let ψ : V ⊕ Fin ℓ → V ⊕ ↥S ⊕ Fin ℓ
    | .inl y => if hy : y ∈ S then .inr (.inl ⟨y, hy⟩) else .inl y | .inr i => .inr (.inr i)
  refine Finset.card_bij' (fun a _ ↦ φ a) (fun b _ ↦ ψ b) ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_filter, mem_neighborFinset] at ha
    rcases a with y | (w | i)
    · rw [NVGraph.modify_voting_adj_inl_inl] at ha
      exact Finset.inl_mem_disjSum.mpr
        (mem_filter.mpr ⟨(G.voting.mem_neighborFinset v y).mpr ha.1.1, ha.2⟩)
    · exact Finset.inl_mem_disjSum.mpr (mem_filter.mpr ⟨hS w.2, (hPS w).mp ha.2⟩)
    · exact Finset.inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ i, ha.2⟩)
  · intro b hb; rcases b with y | i
    · rw [Finset.inl_mem_disjSum, mem_filter, G.voting.mem_neighborFinset] at hb
      dsimp only [ψ]; split_ifs with hy
      · simpa [mem_filter, mem_neighborFinset] using (hPS ⟨y, hy⟩).mpr hb.2
      · refine mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ?_, hb.2⟩
        exact (NVGraph.modify_voting_adj_inl_inl ..).mpr
          ⟨hb.1, fun h ↦ h.elim (fun h1 ↦ hy h1.2) (fun h2 ↦ hb.1.ne.symm h2.1)⟩
    · rw [Finset.inr_mem_disjSum, mem_filter] at hb
      simpa [ψ, mem_filter, mem_neighborFinset] using hb.2
  · intro a ha; rw [mem_filter, mem_neighborFinset] at ha
    rcases a with y | (w | i)
    · rw [NVGraph.modify_voting_adj_inl_inl] at ha
      have hyS : y ∉ S := fun h ↦ ha.1.2 (Or.inl ⟨rfl, h⟩)
      simp [φ, ψ, hyS]
    · simp [φ, ψ, w.2]
    · rfl
  · intro b _; rcases b with y | i
    · dsimp only [φ, ψ]; by_cases hy : y ∈ S <;> simp [hy]
    · rfl

lemma modify_voting_degree_inl_v [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) :
    (G.modify v ℓ S 𝒯).voting.degree (.inl v) = G.voting.degree v + ℓ := by
  rw [← card_neighborFinset_eq_degree, ← G.voting.card_neighborFinset_eq_degree,
    ← Finset.filter_true ((G.modify v ℓ S 𝒯).voting.neighborFinset (.inl v)),
    card_filter_neighborFinset_inl_v G ℓ hS 𝒯 (fun _ ↦ True) (fun _ ↦ Iff.rfl)]
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_neighborFinset_inl_ne [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) {x : V} (hx : x ≠ v)
    (P : V ⊕ ↥S ⊕ Fin ℓ → Prop) [DecidablePred P]
    (hP : ∀ hxS : x ∈ S, P (.inr (.inl ⟨x, hxS⟩)) ↔ P (.inl v)) :
    (((G.modify v ℓ S 𝒯).voting.neighborFinset (.inl x)).filter P).card =
      ((G.voting.neighborFinset x).filter fun y ↦ P (.inl y)).card := by
  let φ : V ⊕ ↥S ⊕ Fin ℓ → V | .inl y => y | .inr _ => v
  let ψ : V → V ⊕ ↥S ⊕ Fin ℓ :=
    fun y ↦ if h : y = v ∧ x ∈ S then .inr (.inl ⟨x, h.2⟩) else .inl y
  refine Finset.card_bij' (fun a _ ↦ φ a) (fun y _ ↦ ψ y) ?_ ?_ ?_ ?_
  · intro a ha; rw [mem_filter, mem_neighborFinset] at ha; dsimp only [φ]
    rcases a with y | (w | i)
    · rw [NVGraph.modify_voting_adj_inl_inl] at ha
      exact mem_filter.mpr ⟨(G.voting.mem_neighborFinset x y).mpr ha.1.1, ha.2⟩
    · rw [NVGraph.modify_voting_adj_inl_inr_inl] at ha
      have hxw : x = w.1 := ha.1.resolve_left hx
      have hvw : G.voting.Adj v x := hxw ▸ (G.voting.mem_neighborFinset v w.1).mp (hS w.2)
      refine mem_filter.mpr ⟨(G.voting.mem_neighborFinset x v).mpr hvw.symm, ?_⟩
      have hw : w = ⟨x, hxw ▸ w.2⟩ := Subtype.ext hxw.symm
      rw [← hP (hxw ▸ w.2), ← hw]; exact ha.2
    · rw [NVGraph.modify_voting_adj_inl_inr_inr] at ha; exact absurd ha.1 hx
  · intro y hy; rw [mem_filter, G.voting.mem_neighborFinset] at hy; dsimp only [ψ]
    split_ifs with hcond
    · refine mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
        ((NVGraph.modify_voting_adj_inl_inr_inl ..).mpr (Or.inr rfl)), ?_⟩
      rw [hP hcond.2, ← hcond.1]; exact hy.2
    · refine mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ?_, hy.2⟩
      exact (NVGraph.modify_voting_adj_inl_inl ..).mpr
        ⟨hy.1, fun h ↦ h.elim (fun h1 ↦ hx h1.1) hcond⟩
  · intro a ha; rw [mem_filter, mem_neighborFinset] at ha; dsimp only [φ, ψ]
    rcases a with y | (w | i)
    · rw [NVGraph.modify_voting_adj_inl_inl] at ha; split_ifs with hcond
      · exact absurd (Or.inr hcond) ha.1.2
      · rfl
    · rw [NVGraph.modify_voting_adj_inl_inr_inl] at ha
      have hxw : x = w.1 := ha.1.resolve_left hx
      split_ifs with hcond; · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hxw)
      · exact absurd ⟨rfl, hxw ▸ w.2⟩ hcond
    · rw [NVGraph.modify_voting_adj_inl_inr_inr] at ha; exact absurd ha.1 hx
  · intro y _; dsimp only [φ, ψ]; split_ifs with hcond
    · exact hcond.1.symm
    · rfl

lemma modify_voting_degree_inl_ne [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) {x : V} (hx : x ≠ v) :
    (G.modify v ℓ S 𝒯).voting.degree (.inl x) = G.voting.degree x := by
  rw [← card_neighborFinset_eq_degree, ← G.voting.card_neighborFinset_eq_degree,
    ← Finset.filter_true ((G.modify v ℓ S 𝒯).voting.neighborFinset (.inl x)),
    card_filter_neighborFinset_inl_ne G ℓ hS 𝒯 hx (fun _ ↦ True) (fun _ ↦ Iff.rfl)]
  simp only [Finset.filter_true]

lemma bivalentNeighborCount_modify_inl_ne [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] {v : V} (hv : G.voting.degree v ≠ 2) (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) {x : V} (hx : x ≠ v) :
    bivalentNeighborCount G.voting x ≤
      bivalentNeighborCount (G.modify v ℓ S 𝒯).voting (.inl x) := by
  rw [bivalentNeighborCount_def, bivalentNeighborCount_def]
  refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h)
  intro y hy; simp only [mem_coe, mem_filter, G.voting.mem_neighborFinset] at hy
  have hyv : y ≠ v := fun h ↦ hv (h ▸ hy.2)
  refine mem_coe.mpr (mem_filter.mpr ⟨by simp [mem_neighborFinset, hy.1, hx, hyv], ?_⟩)
  rw [modify_voting_degree_inl_ne G ℓ hS 𝒯 hyv, hy.2]

lemma bivalentNeighborCount_le_modify_inl_v [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) :
    bivalentNeighborCount G.voting v ≤
      bivalentNeighborCount (G.modify v ℓ S 𝒯).voting (.inl v) := by
  classical
  rw [bivalentNeighborCount_def, bivalentNeighborCount_def]
  let f : V → V ⊕ ↥S ⊕ Fin ℓ := fun y ↦ if hy : y ∈ S then .inr (.inl ⟨y, hy⟩) else .inl y
  refine Finset.card_le_card_of_injOn f ?_ fun y₁ _ y₂ _ h ↦ ?_
  · intro y hy; simp only [mem_coe, mem_filter, G.voting.mem_neighborFinset] at hy ⊢
    refine ⟨?_, ?_⟩
    · by_cases hyS : y ∈ S
      · simp [f, hyS, mem_neighborFinset]
      · simp only [f, hyS, ↓reduceDIte, mem_neighborFinset, NVGraph.modify_voting_adj_inl_inl]
        exact ⟨hy.1, fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ hy.1.ne.symm h2.1)⟩
    · by_cases hyS : y ∈ S
      · have hfy : f y = .inr (.inl ⟨y, hyS⟩) := by simp only [f, hyS, ↓reduceDIte]
        rw [hfy]
        exact modify_voting_degree_inr_inl G ℓ hS 𝒯 ⟨y, hyS⟩
      · have hfy : f y = .inl y := by simp only [f, hyS, ↓reduceDIte]
        rw [hfy]
        exact (modify_voting_degree_inl_ne G ℓ hS 𝒯 hy.1.ne.symm).trans hy.2
  · by_cases h1 : y₁ ∈ S <;> by_cases h2 : y₂ ∈ S <;> simp only [f, h1, h2, ↓reduceDIte] at h
    · exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))
    · cases h
    · cases h
    · exact Sum.inl.inj h

/-- Predicate on `c : V → α` capturing local optimality on `G` when `v` receives `ℓ` extra
votes of color `c v`. -/
def IsLocallyOptimalWithLeaves [Fintype V] (G : NVGraph V) [DecidableRel G.voting.Adj] (v : V)
    (ℓ : ℕ) {α : Type*} [DecidableEq α] (c : V → α) : Prop :=
  (∀ x : V, x ≠ v → 0 < colorCount G.voting c x (c x) ∧
      ∀ γ : α, γ ≠ c x → colorCount G.voting c x γ < colorCount G.voting c x (c x)) ∧
  (0 < colorCount G.voting c v (c v) + ℓ ∧
    ∀ γ : α, γ ≠ c v → colorCount G.voting c v γ < colorCount G.voting c v (c v) + ℓ) ∧
  (∀ x y : V, G.nonVoting.Adj x y → c x = c y)

lemma isLocallyOptimalWithLeaves_def [Fintype V] (G : NVGraph V) [DecidableRel G.voting.Adj]
    (v : V) (ℓ : ℕ) {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimalWithLeaves G v ℓ c =
      ((∀ x : V, x ≠ v → 0 < colorCount G.voting c x (c x) ∧
          ∀ γ : α, γ ≠ c x → colorCount G.voting c x γ < colorCount G.voting c x (c x)) ∧
      (0 < colorCount G.voting c v (c v) + ℓ ∧
        ∀ γ : α, γ ≠ c v → colorCount G.voting c v γ < colorCount G.voting c v (c v) + ℓ) ∧
      (∀ x y : V, G.nonVoting.Adj x y → c x = c y)) := by
  unfold IsLocallyOptimalWithLeaves; rfl

@[simp] lemma isLocallyOptimalWithLeaves_iff [Fintype V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (ℓ : ℕ) {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimalWithLeaves G v ℓ c ↔
      (∀ x : V, x ≠ v → 0 < colorCount G.voting c x (c x) ∧
          ∀ γ : α, γ ≠ c x → colorCount G.voting c x γ < colorCount G.voting c x (c x)) ∧
      (0 < colorCount G.voting c v (c v) + ℓ ∧
        ∀ γ : α, γ ≠ c v → colorCount G.voting c v γ < colorCount G.voting c v (c v) + ℓ) ∧
      (∀ x y : V, G.nonVoting.Adj x y → c x = c y) := by rw [isLocallyOptimalWithLeaves_def]

lemma isLocallyOptimalWithLeaves_zero_iff [Fintype V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) {α : Type*} [DecidableEq α] (c : V → α) :
    IsLocallyOptimalWithLeaves G v 0 c ↔ IsLocallyOptimalNV G c := by
  rw [isLocallyOptimalWithLeaves_iff, isLocallyOptimalNV_iff, isLocallyOptimal_iff]
  simp only [add_zero]
  constructor
  · rintro ⟨hx, hv, hnv⟩; refine ⟨fun u ↦ ?_, hnv⟩
    by_cases huv : u = v; · exact huv.symm ▸ hv
    · exact hx u huv
  · rintro ⟨hc, hnv⟩; exact ⟨fun x _ ↦ hc x, hc v, hnv⟩

lemma colorCount_modify_inl_v [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) {α : Type*} [DecidableEq α]
    {c' : V ⊕ ↥S ⊕ Fin ℓ → α}
    (hS_eq : ∀ w : ↥S, c' (.inr (.inl w)) = c' (.inl v) ∧ c' (.inl w.1) = c' (.inl v))
    (hL_eq : ∀ i : Fin ℓ, c' (.inr (.inr i)) = c' (.inl v)) (γ : α) :
    colorCount (G.modify v ℓ S 𝒯).voting c' (.inl v) γ =
      colorCount G.voting (c' ∘ .inl) v γ + if γ = c' (.inl v) then ℓ else 0 := by
  rw [colorCount_def, colorCount_def, card_filter_neighborFinset_inl_v G ℓ hS 𝒯
    (fun a ↦ c' a = γ) (fun w ↦ by rw [(hS_eq w).1, (hS_eq w).2])]
  congr 1; split_ifs with hγ
  · rw [Finset.filter_true_of_mem (fun i _ ↦ (hL_eq i).trans hγ.symm), Finset.card_univ,
      Fintype.card_fin]
  · rw [Finset.filter_false_of_mem (fun i _ h ↦ hγ (h.symm.trans (hL_eq i))), Finset.card_empty]

lemma colorCount_modify_inl_ne [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) {α : Type*} [DecidableEq α]
    {c' : V ⊕ ↥S ⊕ Fin ℓ → α} (hS_eq : ∀ w : ↥S, c' (.inr (.inl w)) = c' (.inl v))
    {x : V} (hx : x ≠ v) (γ : α) :
    colorCount (G.modify v ℓ S 𝒯).voting c' (.inl x) γ = colorCount G.voting (c' ∘ .inl) x γ := by
  rw [colorCount_def, colorCount_def]
  exact card_filter_neighborFinset_inl_ne G ℓ hS 𝒯 hx (fun a ↦ c' a = γ)
    fun hxS ↦ by rw [hS_eq ⟨x, hxS⟩]

lemma lo_at_of_const_nbrs {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {α : Type*} [DecidableEq α] {c : W → α} {u : W} (hpos : 0 < (H.neighborFinset u).card)
    (hconst : ∀ b ∈ H.neighborFinset u, c b = c u) :
    0 < colorCount H c u (c u) ∧
      ∀ γ : α, γ ≠ c u → colorCount H c u γ < colorCount H c u (c u) := by
  have h1 : colorCount H c u (c u) = (H.neighborFinset u).card := by
    rw [colorCount_def, Finset.filter_true_of_mem hconst]
  refine ⟨h1 ▸ hpos, fun γ hγ ↦ ?_⟩
  rw [h1, colorCount_def, Finset.filter_false_of_mem (fun b hb h ↦ hγ (h.symm.trans (hconst b hb))),
    Finset.card_empty]
  exact hpos

/-- Characterization of locally-optimal colorings of `G.modify v ℓ S 𝒯` whenever
`S ⊆ G.voting.neighborFinset v`. -/
theorem isLocallyOptimalNV_modify_iff [Fintype V] [DecidableEq V] {G : NVGraph V}
    [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) {α : Type*} [DecidableEq α]
    (c' : V ⊕ ↥S ⊕ Fin ℓ → α) :
    IsLocallyOptimalNV (G.modify v ℓ S 𝒯) c' ↔
      IsLocallyOptimalWithLeaves G v ℓ (c' ∘ .inl) ∧
      (∀ w : ↥S, c' (.inr (.inl w)) = c' (.inl v) ∧ c' (.inl w.1) = c' (.inl v)) ∧
      (∀ i : Fin ℓ, c' (.inr (.inr i)) = c' (.inl v)) ∧
      (∀ T ∈ 𝒯, ∀ x ∈ T, ∀ y ∈ T, c' (.inl x) = c' (.inl y)) := by
  rw [isLocallyOptimalNV_iff, isLocallyOptimal_iff, isLocallyOptimalWithLeaves_iff]
  constructor
  · rintro ⟨hlo, hnv⟩
    have hsub_lo : IsLocallyOptimalNV (G.modify v ℓ S 𝒯) c' :=
      (isLocallyOptimalNV_iff _ _).mpr ⟨(isLocallyOptimal_iff _ _).mpr hlo, hnv⟩
    have hS_eq : ∀ w : ↥S, c' (.inr (.inl w)) = c' (.inl v) ∧ c' (.inl w.1) = c' (.inl v) :=
      fun w ↦ by
        have hdeg := modify_voting_degree_inr_inl G ℓ hS 𝒯 w
        have h1 := bivalent_adj_color_eq_nv hsub_lo hdeg (by simp : (G.modify v ℓ S 𝒯).voting.Adj
          (.inr (.inl w)) (.inl v))
        have h2 := bivalent_adj_color_eq_nv hsub_lo hdeg (by simp : (G.modify v ℓ S 𝒯).voting.Adj
          (.inr (.inl w)) (.inl w.1))
        exact ⟨h1, h2.symm.trans h1⟩
    have hL_eq : ∀ i : Fin ℓ, c' (.inr (.inr i)) = c' (.inl v) := fun i ↦
      leaf_color_eq_nv hsub_lo (modify_voting_degree_inr_inr G v ℓ S 𝒯 i)
        (by simp : (G.modify v ℓ S 𝒯).voting.Adj (.inr (.inr i)) (.inl v))
    refine ⟨⟨?_, ?_, fun x y hxy ↦ hnv (.inl x) (.inl y) (by simp [hxy])⟩, hS_eq, hL_eq, ?_⟩
    · intro x hx
      have hcnt := fun γ ↦ colorCount_modify_inl_ne G ℓ hS 𝒯 (fun w ↦ (hS_eq w).1) hx γ
      simpa only [hcnt, Function.comp_apply] using hlo (.inl x)
    · have hcnt := fun γ ↦ colorCount_modify_inl_v G ℓ hS 𝒯 hS_eq hL_eq γ
      have hv := hlo (.inl v)
      have hv_self : colorCount (G.modify v ℓ S 𝒯).voting c' (.inl v) (c' (.inl v)) =
          colorCount G.voting (c' ∘ .inl) v (c' (.inl v)) + ℓ := by rw [hcnt]; simp
      refine ⟨hv_self ▸ hv.1, fun γ hγ ↦ ?_⟩
      have hne : γ ≠ c' (.inl v) := hγ
      have hγ_eq : colorCount (G.modify v ℓ S 𝒯).voting c' (.inl v) γ =
          colorCount G.voting (c' ∘ .inl) v γ := by rw [hcnt]; simp [hne]
      exact hγ_eq ▸ hv_self ▸ hv.2 γ hγ
    · intro T hT x hx y hy; by_cases hxy : x = y; · rw [hxy]
      · exact hnv (.inl x) (.inl y)
          ((NVGraph.modify_nonVoting_adj_inl_inl G v ℓ S 𝒯 x y).mpr (Or.inr ⟨hxy, T, hT, hx, hy⟩))
  · rintro ⟨⟨hx_lo, hv_lo, hnv_G⟩, hS_eq, hL_eq, hT_eq⟩
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases a with x | (w | i)
      · by_cases hxv : x = v
        · rw [hxv]
          have hcnt := fun γ ↦ colorCount_modify_inl_v G ℓ hS 𝒯 hS_eq hL_eq γ
          have hv_self : colorCount (G.modify v ℓ S 𝒯).voting c' (.inl v) (c' (.inl v)) =
              colorCount G.voting (c' ∘ .inl) v (c' (.inl v)) + ℓ := by rw [hcnt]; simp
          refine ⟨hv_self.symm ▸ hv_lo.1, fun γ hγ ↦ ?_⟩
          have hne : γ ≠ c' (.inl v) := hγ
          have hγ_eq : colorCount (G.modify v ℓ S 𝒯).voting c' (.inl v) γ =
              colorCount G.voting (c' ∘ .inl) v γ := by rw [hcnt]; simp [hne]
          exact hγ_eq.symm ▸ hv_self.symm ▸ hv_lo.2 γ hγ
        · have hcnt := fun γ ↦ colorCount_modify_inl_ne G ℓ hS 𝒯 (fun w ↦ (hS_eq w).1) hxv γ
          simpa only [hcnt, Function.comp_apply] using hx_lo x hxv
      · refine lo_at_of_const_nbrs _ (by rw [modify_voting_neighborFinset_inr_inl]; simp)
          (fun b hb ↦ ?_)
        rw [modify_voting_neighborFinset_inr_inl, mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl; · exact (hS_eq w).1.symm
        · exact (hS_eq w).2.trans (hS_eq w).1.symm
      · refine lo_at_of_const_nbrs _ (by rw [modify_voting_neighborFinset_inr_inr]; simp)
          (fun b hb ↦ ?_)
        rw [modify_voting_neighborFinset_inr_inr, mem_singleton] at hb
        rw [hb]; exact (hL_eq i).symm
    · rcases a with x | _ <;> rcases b with y | _
      · rw [NVGraph.modify_nonVoting_adj_inl_inl] at hab
        exact hab.elim (hnv_G x y) (fun ⟨_, T, hT, hx, hy⟩ ↦ hT_eq T hT x hx y hy)
      all_goals simp at hab

/-- Finite set of `k`-colorings satisfying `IsLocallyOptimalWithLeaves G v ℓ`. -/
noncomputable def loBaseSetNV [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (ℓ k : ℕ) : Finset (V → Fin k) := by
  classical exact Finset.univ.filter fun c ↦ IsLocallyOptimalWithLeaves G v ℓ c

lemma loBaseSetNV_def [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (ℓ k : ℕ) :
    loBaseSetNV G v ℓ k = @Finset.filter (V → Fin k)
      (fun c ↦ IsLocallyOptimalWithLeaves G v ℓ c) (Classical.decPred _) Finset.univ := by
  unfold loBaseSetNV; rfl

@[simp] lemma mem_loBaseSetNV [Fintype V] [DecidableEq V] {G : NVGraph V}
    [DecidableRel G.voting.Adj] {v : V} {ℓ k : ℕ} {c : V → Fin k} :
    c ∈ loBaseSetNV G v ℓ k ↔ IsLocallyOptimalWithLeaves G v ℓ c := by
  classical simp [loBaseSetNV_def]

@[simp] lemma loBaseSetNV_zero [Fintype V] [DecidableEq V] (G : NVGraph V)
    [DecidableRel G.voting.Adj] (v : V) (k : ℕ) :
    loBaseSetNV G v 0 k = loSetNV G k := by
  ext c; rw [mem_loBaseSetNV, mem_loSetNV, isLocallyOptimalWithLeaves_zero_iff]

/-- Counting locally-optimal `k`-colorings of `G.modify v ℓ S 𝒯` as a filtered cardinality on
`loBaseSetNV G v ℓ k`. -/
theorem loCountNV_modify_eq_card_filter [Fintype V] [DecidableEq V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {v : V} (ℓ : ℕ) {S : Finset V}
    (hS : S ⊆ G.voting.neighborFinset v) (𝒯 : Finset (Finset V)) (k : ℕ) :
    loCountNV (G.modify v ℓ S 𝒯) k =
      ((loBaseSetNV G v ℓ k).filter fun c ↦
        (∀ w ∈ S, c w = c v) ∧ (∀ T ∈ 𝒯, ∀ x ∈ T, ∀ y ∈ T, c x = c y)).card := by
  classical
  rw [loCountNV_def]
  refine Finset.card_bij (fun c' _ ↦ c' ∘ Sum.inl) ?_ ?_ ?_
  · intro c' hc'; rw [mem_loSetNV, isLocallyOptimalNV_modify_iff ℓ hS 𝒯 c'] at hc'
    exact mem_filter.mpr ⟨mem_loBaseSetNV.mpr hc'.1, fun w hw ↦ (hc'.2.1 ⟨w, hw⟩).2, hc'.2.2.2⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [mem_loSetNV, isLocallyOptimalNV_modify_iff ℓ hS 𝒯 c₁] at hc₁
    rw [mem_loSetNV, isLocallyOptimalNV_modify_iff ℓ hS 𝒯 c₂] at hc₂
    ext a; rcases a with x | (w | i)
    · exact congrArg Fin.val (congrFun heq x)
    · exact congrArg Fin.val ((hc₁.2.1 w).1.trans ((congrFun heq v).trans (hc₂.2.1 w).1.symm))
    · exact congrArg Fin.val ((hc₁.2.2.1 i).trans ((congrFun heq v).trans (hc₂.2.2.1 i).symm))
  · intro c hc; rw [mem_filter, mem_loBaseSetNV] at hc
    let c' : V ⊕ ↥S ⊕ Fin ℓ → Fin k := Sum.elim c (Sum.elim (fun _ ↦ c v) (fun _ ↦ c v))
    refine ⟨c', mem_loSetNV.mpr ((isLocallyOptimalNV_modify_iff ℓ hS 𝒯 c').mpr ?_), rfl⟩
    exact ⟨hc.1, fun w ↦ ⟨rfl, hc.2.1 w.1 w.2⟩, fun _ ↦ rfl, hc.2.2⟩

private lemma loCount_subdivideAt_eq_filter [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S : Finset V}
    (hS : S ⊆ G.neighborFinset v) (k : ℕ) :
    loCount (SimpleGraph.subdivideAt G v S) k =
      ((loSet G k).filter fun c ↦ ∀ w ∈ S, c w = c v).card := by
  classical
  rw [← loCountNV_modify_eq_loCount_subdivideAt, loCountNV_modify_eq_card_filter 0 hS ∅ k]
  congr 1; ext c; simp

/-- Bridge between `SimpleGraph.subdivideAt` on `{a, b}` and `subdivideTwo`. -/
theorem loCount_subdivideAt_pair [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) (k : ℕ) :
    loCount (SimpleGraph.subdivideAt G v {a, b}) k = loCount (subdivideTwo G v a b) k := by
  have hS : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw'
    · exact (G.mem_neighborFinset _ _).mpr hva
    · rw [mem_singleton.mp hw']; exact (G.mem_neighborFinset _ _).mpr hvb
  rw [loCount_subdivideAt_eq_filter hS k, loCount_subdivideTwo hva hvb hab k]
  congr 1; ext c; simp only [mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  tauto

/-- Bridge between `SimpleGraph.subdivideAt` on `{a, b, c}` and `subdivideThree`. -/
theorem loCount_subdivideAt_triple [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : G.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : ℕ) :
    loCount (SimpleGraph.subdivideAt G v {a, b, c}) k =
      loCount (subdivideThree G v a b c) k := by
  have hS : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw; rcases mem_insert.mp hw with rfl | hw'
    · exact (G.mem_neighborFinset _ _).mpr hva
    · rcases mem_insert.mp hw' with rfl | hw''
      · exact (G.mem_neighborFinset _ _).mpr hvb
      · rw [mem_singleton.mp hw'']; exact (G.mem_neighborFinset _ _).mpr hvc
  rw [loCount_subdivideAt_eq_filter hS k, loCount_subdivideThree hva hvb hvc hab hac hbc k]
  congr 1; ext col; simp only [mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  tauto

end ModifyOperator

section AnyDegree

private lemma alternating_sum_Icc_sub_one_mul_choose {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, (-1 : ℤ) ^ j * ((j : ℤ) - 1) * (m.choose j : ℤ) = 1 := by
  have hIco2 : Finset.Ico 2 (m + 1) = Finset.Icc 2 m := by ext x; simp
  have hsum0 : ∑ j ∈ Finset.Icc 2 m, (-1 : ℤ) ^ j * (m.choose j : ℤ) = (m : ℤ) - 1 := by
    have hfull : ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (m.choose j : ℤ) = 0 := by
      exact_mod_cast Int.alternating_sum_range_choose_of_ne (by omega)
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (by omega), hIco2] at hfull
    simp only [zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      Nat.choose_one_right] at hfull; linarith
  have hsum1 : ∑ j ∈ Finset.Icc 2 m, (-1 : ℤ) ^ j * (j : ℤ) * (m.choose j : ℤ) = m := by
    have hfull : ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * ((m - 1).choose i : ℤ) = 0 := by
      have h0 := Int.alternating_sum_range_choose_of_ne (n := m - 1) (by omega)
      rwa [show (m - 1) + 1 = m by omega] at h0
    have hshift : ∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℤ) ^ j * (j : ℤ) * (m.choose j : ℤ) =
        -(m : ℤ) * ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * ((m - 1).choose i : ℤ) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show m + 1 - 1 = m by omega]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hch : (m.choose (i + 1) : ℤ) * ((i : ℤ) + 1) = (m : ℤ) * ((m - 1).choose i : ℤ) := by
        have hnat : m.choose (i + 1) * (i + 1) = m * (m - 1).choose i := by
          have hm1 : (m - 1) + 1 = m := by omega
          have heq := (Nat.add_one_mul_choose_eq (m - 1) i).symm
          rwa [hm1] at heq
        exact_mod_cast hnat
      rw [show (1 + i : ℕ) = i + 1 from Nat.add_comm 1 i, pow_succ', Nat.cast_add, Nat.cast_one]
      calc ((-1 : ℤ) * (-1) ^ i) * ((i : ℤ) + 1) * (m.choose (i + 1) : ℤ)
          = -((-1 : ℤ) ^ i * ((m.choose (i + 1) : ℤ) * ((i : ℤ) + 1))) := by ring
        _ = -(m : ℤ) * ((-1 : ℤ) ^ i * ((m - 1).choose i : ℤ)) := by rw [hch]; ring
    rw [hfull, mul_zero, Finset.sum_eq_sum_Ico_succ_bot (by omega), hIco2] at hshift
    simp only [pow_one, Nat.cast_one, Nat.choose_one_right] at hshift; linarith
  calc ∑ j ∈ Finset.Icc 2 m, (-1 : ℤ) ^ j * ((j : ℤ) - 1) * (m.choose j : ℤ)
      = (∑ j ∈ Finset.Icc 2 m, (-1 : ℤ) ^ j * (j : ℤ) * (m.choose j : ℤ)) -
          ∑ j ∈ Finset.Icc 2 m, (-1 : ℤ) ^ j * (m.choose j : ℤ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 1 := by rw [hsum1, hsum0]; ring

private lemma two_le_colorCount_of_isLocallyOptimalNV {V : Type*} [Fintype V]
    {G : NVGraph V} [DecidableRel G.voting.Adj] {v : V} (hn : 2 ≤ G.voting.degree v)
    {α : Type*} [DecidableEq α] {c : V → α} (hc : IsLocallyOptimalNV G c) :
    2 ≤ colorCount G.voting c v (c v) := by
  have hv := (isLocallyOptimal_iff G.voting c).mp ((isLocallyOptimalNV_iff G c).mp hc).1 v
  by_contra hlt; push Not at hlt
  have hex : ∃ w ∈ G.voting.neighborFinset v, c w ≠ c v := by
    by_contra hnone; push Not at hnone
    have hall : colorCount G.voting c v (c v) = G.voting.degree v := by
      rw [colorCount_def, Finset.filter_true_of_mem hnone, G.voting.card_neighborFinset_eq_degree]
    omega
  rcases hex with ⟨w, hw, hne⟩
  have hcw : 1 ≤ colorCount G.voting c v (c w) := by
    rw [colorCount_def, Nat.succ_le_iff, Finset.card_pos]
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
  have hlt' := hv.2 (c w) hne; omega

/-- General-degree local recurrence (`thm:any-degree`) for `NVGraph`. -/
theorem loCountNV_any_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (v : V) (hn : 2 ≤ G.voting.degree v) (k : ℕ) :
    (loCountNV G k : ℤ) =
      ∑ j ∈ Finset.Icc 2 (G.voting.degree v), (-1 : ℤ) ^ j * ((j : ℤ) - 1) *
        ∑ S ∈ (G.voting.neighborFinset v).powersetCard j,
          (loCountNV (G.modify v 0 S ∅) k : ℤ) := by
  classical
  let N := G.voting.neighborFinset v
  let n := G.voting.degree v
  let M : (V → Fin k) → Finset V := fun c ↦ N.filter fun w ↦ c w = c v
  have hterm : ∀ j ∈ Finset.Icc 2 n,
      ∑ S ∈ N.powersetCard j, (loCountNV (G.modify v 0 S ∅) k : ℤ) =
        ∑ S ∈ N.powersetCard j, ∑ c ∈ loSetNV G k, if S ⊆ M c then (1 : ℤ) else 0 := by
    intro j _; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSsub : S ⊆ N := (Finset.mem_powersetCard.mp hS).1
    rw [loCountNV_modify_eq_card_filter 0 hSsub ∅ k]
    have hfilt : ((loBaseSetNV G v 0 k).filter fun c ↦
        (∀ w ∈ S, c w = c v) ∧ (∀ T ∈ (∅ : Finset (Finset V)), ∀ x ∈ T, ∀ y ∈ T, c x = c y)) =
        (loSetNV G k).filter fun c ↦ S ⊆ M c := by
      ext c; simp only [mem_filter, loBaseSetNV_zero, notMem_empty, false_implies, implies_true,
        and_true]
      exact and_congr_right fun _ ↦ ⟨fun h w hw ↦ mem_filter.mpr ⟨hSsub hw, h w hw⟩,
        fun h w hw ↦ (mem_filter.mp (h hw)).2⟩
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  symm
  calc ∑ j ∈ Finset.Icc 2 n, (-1 : ℤ) ^ j * ((j : ℤ) - 1) *
          ∑ S ∈ N.powersetCard j, (loCountNV (G.modify v 0 S ∅) k : ℤ)
      = ∑ j ∈ Finset.Icc 2 n, (-1 : ℤ) ^ j * ((j : ℤ) - 1) *
          ∑ S ∈ N.powersetCard j, ∑ c ∈ loSetNV G k, if S ⊆ M c then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun j hj ↦ congrArg _ (hterm j hj)
    _ = ∑ c ∈ loSetNV G k, ∑ j ∈ Finset.Icc 2 n, (-1 : ℤ) ^ j * ((j : ℤ) - 1) *
          ∑ S ∈ N.powersetCard j, if S ⊆ M c then (1 : ℤ) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ _c ∈ loSetNV G k, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hMc_sub : M c ⊆ N := Finset.filter_subset _ _
        have hm_lo : 2 ≤ (M c).card := by
          have hcc := two_le_colorCount_of_isLocallyOptimalNV hn (mem_loSetNV.mp hc)
          rwa [colorCount_def] at hcc
        have hm_hi : (M c).card ≤ n := by
          dsimp only [n]; rw [← G.voting.card_neighborFinset_eq_degree]
          exact Finset.card_le_card hMc_sub
        have hinner : ∀ j : ℕ, (∑ S ∈ N.powersetCard j, if S ⊆ M c then (1 : ℤ) else 0) =
            ((M c).card.choose j : ℤ) := fun j ↦ by
          have hflt : (N.powersetCard j).filter (fun S ↦ S ⊆ M c) = (M c).powersetCard j := by
            ext S; simp only [mem_filter, mem_powersetCard]
            exact ⟨fun ⟨⟨_, hj⟩, hSM⟩ ↦ ⟨hSM, hj⟩, fun ⟨hSM, hj⟩ ↦ ⟨⟨hSM.trans hMc_sub, hj⟩, hSM⟩⟩
          rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_powersetCard]
        simp_rw [hinner]
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hm_hi)]
        · exact alternating_sum_Icc_sub_one_mul_choose hm_lo
        · intro j hj hjn; simp only [Finset.mem_Icc, not_and, not_le] at hj hjn
          rw [Nat.choose_eq_zero_of_lt (hjn hj.1), Nat.cast_zero, mul_zero]
    _ = (loCountNV G k : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, loCountNV_def]

/-- General-degree local recurrence (`thm:any-degree`) for `SimpleGraph` using
`SimpleGraph.subdivideAt`. -/
theorem loCount_any_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hn : 2 ≤ G.degree v) (k : ℕ) :
    (loCount G k : ℤ) =
      ∑ j ∈ Finset.Icc 2 (G.degree v), (-1 : ℤ) ^ j * ((j : ℤ) - 1) *
        ∑ S ∈ (G.neighborFinset v).powersetCard j,
          (loCount (SimpleGraph.subdivideAt G v S) k : ℤ) := by
  have h := loCountNV_any_degree (NVGraph.ofSimpleGraph G) v hn k
  simp only [NVGraph.ofSimpleGraph_voting, loCountNV_ofSimpleGraph] at h
  rw [h]; refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun S _ ↦ ?_)
  rw [loCountNV_modify_eq_loCount_subdivideAt]

/-- Polynomial form of `thm:any-degree` for `NVGraph`. -/
theorem loPolyNV_any_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] (v : V) (hn : 2 ≤ G.voting.degree v) :
    loPolyNV G =
      ∑ j ∈ Finset.Icc 2 (G.voting.degree v),
        Polynomial.C ((-1 : ℤ) ^ j * ((j : ℤ) - 1)) *
          ∑ S ∈ (G.voting.neighborFinset v).powersetCard j, loPolyNV (G.modify v 0 S ∅) := by
  symm; refine eq_loPolyNV_of_eval_eq G fun k ↦ ?_
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    loPolyNV_eval_natCast]
  exact (loCountNV_any_degree G v hn k).symm

/-- Polynomial form of `thm:any-degree` for `SimpleGraph`. -/
theorem loPoly_any_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hn : 2 ≤ G.degree v) :
    loPoly G =
      ∑ j ∈ Finset.Icc 2 (G.degree v),
        Polynomial.C ((-1 : ℤ) ^ j * ((j : ℤ) - 1)) *
          ∑ S ∈ (G.neighborFinset v).powersetCard j, loPoly (SimpleGraph.subdivideAt G v S) := by
  symm; refine eq_loPoly_of_eval_eq G fun k ↦ ?_
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    loPoly_eval_natCast]
  exact (loCount_any_degree G v hn k).symm

private lemma neighborFinset_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b c d : V}
    (hdeg : G.degree v = 4) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : G.Adj v c) (hvd : G.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    G.neighborFinset v = {a, b, c, d} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [mem_neighborFinset, hva, hvb, hvc, hvd]
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd, G.card_neighborFinset_eq_degree, hdeg]

private lemma powersetCard_two_four {α : Type*} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).powersetCard 2 =
      {{a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {c, d}} := by
  have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
  have hb : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
  have hc2 : ({c, d} : Finset α).card = 2 := Finset.card_pair hcd
  rw [Finset.powersetCard_succ_insert ha, Finset.powersetCard_succ_insert hb]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
  rw [← hc2, Finset.powersetCard_self, Finset.powersetCard_one, Finset.powersetCard_one]
  ext S
  simp only [mem_union, mem_singleton, mem_image, mem_map, Function.Embedding.coeFn_mk,
    mem_insert]
  constructor
  · rintro ((rfl | ⟨T, ⟨x, (rfl | rfl), rfl⟩, rfl⟩) | ⟨T, ⟨x, (rfl | rfl | rfl), rfl⟩, rfl⟩)
    · right; right; right; right; right; rfl
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr ⟨{b}, ⟨b, Or.inl rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨{c}, ⟨c, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
    · exact Or.inr ⟨{d}, ⟨d, Or.inr (Or.inr rfl), rfl⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨{c}, ⟨c, Or.inl rfl, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨{d}, ⟨d, Or.inr rfl, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl rfl)

private lemma powersetCard_three_four {α : Type*} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).powersetCard 3 = {{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} := by
  have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
  have hb : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
  have hbcd : ({b, c, d} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem hb, Finset.card_pair hcd]
  have hcd2 : ({c, d} : Finset α).card = 2 := Finset.card_pair hcd
  rw [Finset.powersetCard_succ_insert ha]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
  rw [← hbcd, Finset.powersetCard_self, Finset.powersetCard_succ_insert hb]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
  rw [← hcd2, Finset.powersetCard_self, Finset.powersetCard_one]
  ext S
  simp only [mem_union, mem_singleton, mem_image, mem_map, Function.Embedding.coeFn_mk,
    mem_insert]
  constructor
  · rintro (rfl | ⟨T, (rfl | ⟨U, ⟨x, (rfl | rfl), rfl⟩, rfl⟩), rfl⟩)
    · right; right; right; rfl
    · right; right; left; rfl
    · left; rfl
    · right; left; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr ⟨{b, c}, Or.inr ⟨{c}, ⟨c, Or.inl rfl, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨{b, d}, Or.inr ⟨{d}, ⟨d, Or.inr rfl, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨{c, d}, Or.inl rfl, rfl⟩
    · exact Or.inl rfl

private lemma powersetCard_four_four {α : Type*} [DecidableEq α] (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).powersetCard 4 = {{a, b, c, d}} := by
  have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
  have hb : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
  have h4 : ({a, b, c, d} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_pair hcd]
  rw [← h4, Finset.powersetCard_self]

private lemma finset_ne_of_mem_notMem {α : Type*} {s t : Finset α} {x : α}
    (hxs : x ∈ s) (hxt : x ∉ t) : s ≠ t :=
  fun h ↦ hxt (h ▸ hxs)

/-- Degree-four specialization of `thm:any-degree` (`ex:degree-four`) for `NVGraph`. -/
theorem loCountNV_ex_degree_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : NVGraph V) [DecidableRel G.voting.Adj] {v a b c d : V}
    (hdeg : G.voting.degree v = 4) (hva : G.voting.Adj v a) (hvb : G.voting.Adj v b)
    (hvc : G.voting.Adj v c) (hvd : G.voting.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    (loCountNV G k : ℤ) =
      ((loCountNV (G.modify v 0 {a, b} ∅) k : ℤ) + (loCountNV (G.modify v 0 {a, c} ∅) k : ℤ) +
       (loCountNV (G.modify v 0 {a, d} ∅) k : ℤ) + (loCountNV (G.modify v 0 {b, c} ∅) k : ℤ) +
       (loCountNV (G.modify v 0 {b, d} ∅) k : ℤ) + (loCountNV (G.modify v 0 {c, d} ∅) k : ℤ)) -
      2 * ((loCountNV (G.modify v 0 {a, b, c} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {a, b, d} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {a, c, d} ∅) k : ℤ) +
           (loCountNV (G.modify v 0 {b, c, d} ∅) k : ℤ)) +
      3 * (loCountNV (G.modify v 0 {a, b, c, d} ∅) k : ℤ) := by
  have hnbr := neighborFinset_eq_four hdeg hva hvb hvc hvd hab hac had hbc hbd hcd
  have h := loCountNV_any_degree G v (by omega) k
  rw [hdeg, hnbr] at h
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  rw [powersetCard_two_four a b c d hab hac had hbc hbd hcd,
    powersetCard_three_four a b c d hab hac had hbc hbd hcd,
    powersetCard_four_four a b c d hab hac had hbc hbd hcd] at h
  have hsum : ∀ (f : Finset V → ℤ),
      ∑ S ∈ ({{a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {c, d}} : Finset (Finset V)), f S =
        f {a, b} + f {a, c} + f {a, d} + f {b, c} + f {b, d} + f {c, d} := fun f ↦ by
    have h1 : ({a, b} : Finset V) ∉
        ({{a, c}, {a, d}, {b, c}, {b, d}, {c, d}} : Finset (Finset V)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨finset_ne_of_mem_notMem (by simp : b ∈ ({a, b} : Finset V))
          (by simp [hab.symm, hbc]),
        finset_ne_of_mem_notMem (by simp : b ∈ ({a, b} : Finset V)) (by simp [hab.symm, hbd]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, b} : Finset V)) (by simp [hab, hac]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, b} : Finset V)) (by simp [hab, had]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, b} : Finset V)) (by simp [hac, had])⟩
    have h2 : ({a, c} : Finset V) ∉
        ({{a, d}, {b, c}, {b, d}, {c, d}} : Finset (Finset V)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨finset_ne_of_mem_notMem (by simp : c ∈ ({a, c} : Finset V)) (by simp [hac.symm, hcd]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, c} : Finset V)) (by simp [hab, hac]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, c} : Finset V)) (by simp [hab, had]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, c} : Finset V)) (by simp [hac, had])⟩
    have h3 : ({a, d} : Finset V) ∉ ({{b, c}, {b, d}, {c, d}} : Finset (Finset V)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨finset_ne_of_mem_notMem (by simp : a ∈ ({a, d} : Finset V)) (by simp [hab, hac]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, d} : Finset V)) (by simp [hab, had]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, d} : Finset V)) (by simp [hac, had])⟩
    have h4 : ({b, c} : Finset V) ∉ ({{b, d}, {c, d}} : Finset (Finset V)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨finset_ne_of_mem_notMem (by simp : c ∈ ({b, c} : Finset V)) (by simp [hbc.symm, hcd]),
        finset_ne_of_mem_notMem (by simp : b ∈ ({b, c} : Finset V)) (by simp [hbc, hbd])⟩
    have h5 : ({b, d} : Finset V) ∉ ({{c, d}} : Finset (Finset V)) := by
      simp only [mem_singleton]
      exact finset_ne_of_mem_notMem (by simp : b ∈ ({b, d} : Finset V)) (by simp [hbc, hbd])
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
    ring
  have hsum3 : ∀ (f : Finset V → ℤ),
      ∑ S ∈ ({{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset V)), f S =
        f {a, b, c} + f {a, b, d} + f {a, c, d} + f {b, c, d} := fun f ↦ by
    have h1 : ({a, b, c} : Finset V) ∉
        ({{a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset V)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨finset_ne_of_mem_notMem (by simp : c ∈ ({a, b, c} : Finset V))
          (by simp [hac.symm, hbc.symm, hcd]),
        finset_ne_of_mem_notMem (by simp : b ∈ ({a, b, c} : Finset V))
          (by simp [hab.symm, hbc, hbd]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, b, c} : Finset V)) (by simp [hab, hac, had])⟩
    have h2 : ({a, b, d} : Finset V) ∉ ({{a, c, d}, {b, c, d}} : Finset (Finset V)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨finset_ne_of_mem_notMem (by simp : b ∈ ({a, b, d} : Finset V))
          (by simp [hab.symm, hbc, hbd]),
        finset_ne_of_mem_notMem (by simp : a ∈ ({a, b, d} : Finset V)) (by simp [hab, hac, had])⟩
    have h3 : ({a, c, d} : Finset V) ∉ ({{b, c, d}} : Finset (Finset V)) := by
      simp only [mem_singleton]
      exact finset_ne_of_mem_notMem (by simp : a ∈ ({a, c, d} : Finset V)) (by simp [hab, hac, had])
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    ring
  rw [hsum, hsum3, Finset.sum_singleton] at h
  norm_num at h
  linarith

/-- Degree-four specialization (`ex:degree-four`) for `SimpleGraph`. -/
theorem loCount_ex_degree_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c d : V}
    (hdeg : G.degree v = 4) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : G.Adj v c) (hvd : G.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (k : ℕ) :
    (loCount G k : ℤ) =
      ((loCount (SimpleGraph.subdivideAt G v {a, b}) k : ℤ) +
       (loCount (SimpleGraph.subdivideAt G v {a, c}) k : ℤ) +
       (loCount (SimpleGraph.subdivideAt G v {a, d}) k : ℤ) +
       (loCount (SimpleGraph.subdivideAt G v {b, c}) k : ℤ) +
       (loCount (SimpleGraph.subdivideAt G v {b, d}) k : ℤ) +
       (loCount (SimpleGraph.subdivideAt G v {c, d}) k : ℤ)) -
      2 * ((loCount (SimpleGraph.subdivideAt G v {a, b, c}) k : ℤ) +
           (loCount (SimpleGraph.subdivideAt G v {a, b, d}) k : ℤ) +
           (loCount (SimpleGraph.subdivideAt G v {a, c, d}) k : ℤ) +
           (loCount (SimpleGraph.subdivideAt G v {b, c, d}) k : ℤ)) +
      3 * (loCount (SimpleGraph.subdivideAt G v {a, b, c, d}) k : ℤ) := by
  have h := loCountNV_ex_degree_four (NVGraph.ofSimpleGraph G) hdeg hva hvb hvc hvd
    hab hac had hbc hbd hcd k
  simpa only [NVGraph.ofSimpleGraph_voting, loCountNV_ofSimpleGraph,
    loCountNV_modify_eq_loCount_subdivideAt] using h

/-- Polynomial form of `ex:degree-four` for `SimpleGraph`. -/
theorem loPoly_ex_degree_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c d : V}
    (hdeg : G.degree v = 4) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hvc : G.Adj v c) (hvd : G.Adj v d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    loPoly G =
      (loPoly (SimpleGraph.subdivideAt G v {a, b}) + loPoly (SimpleGraph.subdivideAt G v {a, c}) +
       loPoly (SimpleGraph.subdivideAt G v {a, d}) + loPoly (SimpleGraph.subdivideAt G v {b, c}) +
       loPoly (SimpleGraph.subdivideAt G v {b, d}) + loPoly (SimpleGraph.subdivideAt G v {c, d})) -
      2 * (loPoly (SimpleGraph.subdivideAt G v {a, b, c}) +
           loPoly (SimpleGraph.subdivideAt G v {a, b, d}) +
           loPoly (SimpleGraph.subdivideAt G v {a, c, d}) +
           loPoly (SimpleGraph.subdivideAt G v {b, c, d})) +
      3 * loPoly (SimpleGraph.subdivideAt G v {a, b, c, d}) := by
  symm; refine eq_loPoly_of_eval_eq G fun k ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    loPoly_eval_natCast]
  exact (loCount_ex_degree_four G hdeg hva hvb hvc hvd hab hac had hbc hbd hcd k).symm

end AnyDegree

end

end Papers.arxiv_2603_18289
