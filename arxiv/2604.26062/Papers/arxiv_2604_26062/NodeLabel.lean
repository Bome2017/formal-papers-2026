module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Deng, Samuel McCauley, Aidin
   Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg,
   "Incremental Strongly Connected Components with Predictions", arXiv:2604.26062,
   https://arxiv.org/abs/2604.26062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Node Label Data Structure

This module formalizes the Node Label Data Structure from Section 3.2 of
*Incremental Strongly Connected Components with Predictions* (`arXiv:2604.26062`):

- `NodeLabelState`: array `label : V → V` of vertex labels together with per-label vertex
  classes `members : V → Finset V` (modeling the doubly linked lists of vertices per label).
- `NodeLabelState.query`: $O(1)$-time SCC equivalence query (`label u = label v`).
- `NodeLabelState.mergePair`, `NodeLabelState.mergeList`, `NodeLabelState.mergeSCCs`:
  small-to-large merging that relabels the smaller class into the larger class.
- `NodeLabelState.potential`: the doubling potential $\Phi(s) = \sum_{v \in V} \lfloor\log_2
  |\mathrm{members}(L[v])|\rfloor$, proving that the total relabeling cost across any
  sequence of merges is at most $n \lfloor\log_2 n\rfloor$ (Section 4, Proof of Theorem 1.1).
-/

public section

namespace Papers.arxiv_2604_26062

/-- State of the Node Label Data Structure (Section 3.2): stores a label `label v` for each
vertex `v` and the set `members ℓ` of vertices currently carrying label `ℓ`. -/
@[ext]
structure NodeLabelState (V : Type*) where
  /-- Current component label $L[v]$ of each vertex. -/
  label : V → V
  /-- Collection of all vertices currently having label `ℓ` (doubly linked list in Section 3.2). -/
  members : V → Finset V

namespace NodeLabelState

variable {V : Type*}

/-- Structural invariant of `NodeLabelState`: `members ℓ` holds exactly the vertices with
`label v = ℓ`. -/
def IsValid (s : NodeLabelState V) : Prop :=
  ∀ ℓ v : V, v ∈ s.members ℓ ↔ s.label v = ℓ

/-- Initial state where every vertex has its own distinct label $L[v] = v$. -/
def init (V : Type*) : NodeLabelState V where
  label := id
  members v := {v}

/-- In the initial state, every vertex carries its own label. -/
@[simp] theorem label_init (V : Type*) (v : V) : (init V).label v = v := by
  unfold init; rfl

/-- The initial state satisfies `IsValid`. -/
theorem isValid_init (V : Type*) : (init V).IsValid := by
  intro ℓ v
  simp [init]

/-- Constant-time ($O(1)$) query testing whether `u` and `v` currently share the same label. -/
def query [DecidableEq V] (s : NodeLabelState V) (u v : V) : Bool :=
  decide (s.label u = s.label v)

/-- `query` returns `true` iff `s.label u = s.label v`. -/
@[simp] theorem query_eq_true [DecidableEq V] (s : NodeLabelState V) (u v : V) :
    s.query u v = true ↔ s.label u = s.label v := by
  simp [query]

/-- Auxiliary relabeling step merging label `src` into `dst` (for `src ≠ dst`). -/
private def relabelClass [DecidableEq V] (s : NodeLabelState V) (src dst : V) :
    NodeLabelState V where
  label w := if s.label w = src then dst else s.label w
  members ℓ :=
    if ℓ = dst then s.members dst ∪ s.members src
    else if ℓ = src then ∅
    else s.members ℓ

private theorem isValid_relabelClass [DecidableEq V] {s : NodeLabelState V} (hs : s.IsValid)
    {src dst : V} (hne : src ≠ dst) : (relabelClass s src dst).IsValid := by
  intro ℓ v
  simp only [relabelClass]
  by_cases hld : ℓ = dst
  · subst hld
    simp only [↓reduceIte, Finset.mem_union]
    rw [hs ℓ v, hs src v]
    by_cases hvs : s.label v = src
    · simp [hvs]
    · simp [hvs]
  · by_cases hls : ℓ = src
    · subst hls
      simp only [hld, ↓reduceIte, Finset.notMem_empty, false_iff]
      intro h
      split_ifs at h with hvs
      · exact hne.symm h
      · exact hvs h
    · simp only [hld, hls, ↓reduceIte]
      rw [hs ℓ v]
      by_cases hvs : s.label v = src
      · simp [hvs, Ne.symm hls, Ne.symm hld]
      · simp [hvs]

/-- Small-to-large merge of the classes of `u` and `v` (Section 3.2), returning the updated
state together with the exact operation cost: `1` if already in the same class, or
`1 + min |members(L[u])| |members(L[v])|` when relabeling the smaller class into the larger. -/
def mergePair [DecidableEq V] (s : NodeLabelState V) (u v : V) : NodeLabelState V × ℕ :=
  let lu := s.label u
  let lv := s.label v
  if lu = lv then
    (s, 1)
  else if (s.members lu).card ≤ (s.members lv).card then
    (relabelClass s lu lv, (s.members lu).card + 1)
  else
    (relabelClass s lv lu, (s.members lv).card + 1)

/-- `mergePair` preserves `IsValid`. -/
theorem isValid_mergePair [DecidableEq V] {s : NodeLabelState V} (hs : s.IsValid) (u v : V) :
    (s.mergePair u v).1.IsValid := by
  unfold mergePair
  dsimp only
  split_ifs with h1 h2
  · exact hs
  · exact isValid_relabelClass hs h1
  · exact isValid_relabelClass hs (Ne.symm h1)

/-- Exact label equivalence after `mergePair u v`: two vertices share a label iff they
already shared a label or their old labels were `{L[u], L[v]}`. -/
theorem mergePair_label_eq_iff [DecidableEq V] (s : NodeLabelState V) (u v a b : V) :
    (s.mergePair u v).1.label a = (s.mergePair u v).1.label b ↔
      s.label a = s.label b ∨
        (s.label a = s.label u ∧ s.label b = s.label v) ∨
        (s.label a = s.label v ∧ s.label b = s.label u) := by
  unfold mergePair
  dsimp only
  split_ifs with h1 h2
  · constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact h
      · rw [ha, hb, h1]
      · rw [ha, hb, h1]
  · simp only [relabelClass]
    by_cases ha : s.label a = s.label u <;> by_cases hb : s.label b = s.label u
    · simp [ha, hb]
    · constructor
      · intro h
        simp only [ha, hb, ↓reduceIte] at h
        exact Or.inr (Or.inl ⟨ha, h.symm⟩)
      · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact absurd (h ▸ ha) hb
        · simp [ha, h]
        · exact absurd (ha.symm.trans h) h1
    · constructor
      · intro h
        simp only [ha, hb, ↓reduceIte] at h
        exact Or.inr (Or.inr ⟨h, hb⟩)
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd (h.trans hb) ha
        · exact absurd h ha
        · simp [hb, h]
    · simp [ha, hb]
  · simp only [relabelClass]
    by_cases ha : s.label a = s.label v <;> by_cases hb : s.label b = s.label v
    · simp [ha, hb]
    · constructor
      · intro h
        simp only [ha, hb, ↓reduceIte] at h
        exact Or.inr (Or.inr ⟨ha, h.symm⟩)
      · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd (h ▸ ha) hb
        · exact absurd (h.symm.trans ha) h1
        · simp [ha, h]
    · constructor
      · intro h
        simp only [ha, hb, ↓reduceIte] at h
        exact Or.inr (Or.inl ⟨h, hb⟩)
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd (h.trans hb) ha
        · simp [hb, h]
        · exact absurd h ha
    · simp [ha, hb]

/-- In particular, `mergePair` preserves existing label equalities. -/
theorem mergePair_label_eq_of_eq [DecidableEq V] (s : NodeLabelState V) (u v a b : V)
    (h : s.label a = s.label b) :
    (s.mergePair u v).1.label a = (s.mergePair u v).1.label b :=
  (mergePair_label_eq_iff s u v a b).2 (Or.inl h)

/-- After `mergePair u v`, `u` and `v` have equal labels. -/
theorem mergePair_label_self [DecidableEq V] (s : NodeLabelState V) (u v : V) :
    (s.mergePair u v).1.label u = (s.mergePair u v).1.label v :=
  (mergePair_label_eq_iff s u v u v).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Merging a list of vertices $v_{c_1}, \dots, v_{c_k}$ into a single SCC by sequentially
merging consecutive pairs $(v_{c_i}, v_{c_{i+1}})$ (Section 3.2), returning the updated
state and total operation cost. -/
def mergeList [DecidableEq V] (s : NodeLabelState V) : List V → NodeLabelState V × ℕ
  | [] => (s, 0)
  | [_] => (s, 0)
  | u :: v :: rest =>
    let r₁ := s.mergePair u v
    let r₂ := r₁.1.mergeList (v :: rest)
    (r₂.1, r₁.2 + r₂.2)

/-- `mergeList` preserves `IsValid`. -/
theorem isValid_mergeList [DecidableEq V] :
    ∀ (vs : List V) (s : NodeLabelState V), s.IsValid → (s.mergeList vs).1.IsValid
  | [], _, hs => hs
  | [_], _, hs => hs
  | u :: v :: rest, s, hs =>
    isValid_mergeList (v :: rest) (s.mergePair u v).1 (isValid_mergePair hs u v)

/-- `mergeList` preserves existing label equalities. -/
theorem mergeList_label_eq_of_eq [DecidableEq V] :
    ∀ (vs : List V) (s : NodeLabelState V) {a b : V},
      s.label a = s.label b → (s.mergeList vs).1.label a = (s.mergeList vs).1.label b
  | [], _, _, _, h => h
  | [_], _, _, _, h => h
  | u :: v :: rest, s, _, _, h =>
    mergeList_label_eq_of_eq (v :: rest) (s.mergePair u v).1 (mergePair_label_eq_of_eq s u v _ _ h)

/-- After `mergeList vs`, any two elements of `vs` have equal labels. -/
theorem mergeList_label_eq_of_mem [DecidableEq V] :
    ∀ (vs : List V) (s : NodeLabelState V) {a b : V},
      a ∈ vs → b ∈ vs → (s.mergeList vs).1.label a = (s.mergeList vs).1.label b
  | [], _, _, _, ha, _ => by simp at ha
  | [x], _, a, b, ha, hb => by
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]
  | u :: v :: rest, s, a, b, ha, hb => by
    simp only [mergeList]
    have huv : (s.mergePair u v).1.label u = (s.mergePair u v).1.label v :=
      mergePair_label_self s u v
    have huv' : ((s.mergePair u v).1.mergeList (v :: rest)).1.label u =
        ((s.mergePair u v).1.mergeList (v :: rest)).1.label v :=
      mergeList_label_eq_of_eq (v :: rest) (s.mergePair u v).1 huv
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · rw [ha', huv']
      exact mergeList_label_eq_of_mem (v :: rest) (s.mergePair u v).1 List.mem_cons_self hb'
    · rw [hb', huv']
      exact mergeList_label_eq_of_mem (v :: rest) (s.mergePair u v).1 ha' List.mem_cons_self
    · exact mergeList_label_eq_of_mem (v :: rest) (s.mergePair u v).1 ha' hb'

/-- Soundness of `mergeList`: if a symmetric, transitive relation `R` contains the prior
label equivalence and relates all pairs within `vs`, then `R` contains the post-merge
label equivalence. -/
theorem mergeList_sound [DecidableEq V] (R : V → V → Prop)
    (hR_symm : ∀ {x y}, R x y → R y x) (hR_trans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (vs : List V) (s : NodeLabelState V),
      (∀ a b, s.label a = s.label b → R a b) →
      (∀ a ∈ vs, ∀ b ∈ vs, R a b) →
      ∀ a b, (s.mergeList vs).1.label a = (s.mergeList vs).1.label b → R a b
  | [], _, hprev, _, a, b, hab => hprev a b hab
  | [_], _, hprev, _, a, b, hab => hprev a b hab
  | u :: v :: rest, s, hprev, hvs, a, b, hab => by
    apply mergeList_sound R hR_symm hR_trans (v :: rest) (s.mergePair u v).1
    · intro x y hxy
      rcases (mergePair_label_eq_iff s u v x y).1 hxy with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hprev x y h
      · exact hR_trans (hprev x u hx)
          (hR_trans (hvs u List.mem_cons_self v (List.mem_cons_of_mem u List.mem_cons_self))
            (hR_symm (hprev y v hy)))
      · exact hR_trans (hprev x v hx)
          (hR_trans (hvs v (List.mem_cons_of_mem u List.mem_cons_self) u List.mem_cons_self)
            (hR_symm (hprev y u hy)))
    · intro x hx y hy
      exact hvs x (List.mem_cons_of_mem u hx) y (List.mem_cons_of_mem u hy)
    · exact hab

/-- Merge a list of SCC vertex lists in the Node Label Data Structure, returning the
updated state and total operation cost. -/
def mergeSCCs [DecidableEq V] (s : NodeLabelState V) : List (List V) → NodeLabelState V × ℕ
  | [] => (s, 0)
  | c :: cs =>
    let r₁ := s.mergeList c
    let r₂ := r₁.1.mergeSCCs cs
    (r₂.1, r₁.2 + r₂.2)

/-- `mergeSCCs` preserves `IsValid`. -/
theorem isValid_mergeSCCs [DecidableEq V] :
    ∀ (comps : List (List V)) (s : NodeLabelState V), s.IsValid → (s.mergeSCCs comps).1.IsValid
  | [], _, hs => hs
  | c :: cs, s, hs =>
    isValid_mergeSCCs cs (s.mergeList c).1 (isValid_mergeList c s hs)

/-- `mergeSCCs` preserves existing label equalities. -/
theorem mergeSCCs_label_eq_of_eq [DecidableEq V] :
    ∀ (comps : List (List V)) (s : NodeLabelState V) {a b : V},
      s.label a = s.label b → (s.mergeSCCs comps).1.label a = (s.mergeSCCs comps).1.label b
  | [], _, _, _, h => h
  | c :: cs, s, _, _, h =>
    mergeSCCs_label_eq_of_eq cs (s.mergeList c).1 (mergeList_label_eq_of_eq c s h)

/-- After `mergeSCCs comps`, any two vertices belonging to the same component `c ∈ comps`
have equal labels. -/
theorem mergeSCCs_label_eq_of_mem [DecidableEq V] :
    ∀ (comps : List (List V)) (s : NodeLabelState V) {c : List V} {a b : V},
      c ∈ comps → a ∈ c → b ∈ c →
      (s.mergeSCCs comps).1.label a = (s.mergeSCCs comps).1.label b
  | [], _, _, _, _, hc, _, _ => by simp at hc
  | c₀ :: cs, s, c, a, b, hc, ha, hb => by
    simp only [mergeSCCs]
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact mergeSCCs_label_eq_of_eq cs (s.mergeList c).1
        (mergeList_label_eq_of_mem c s ha hb)
    · exact mergeSCCs_label_eq_of_mem cs (s.mergeList c₀).1 hc' ha hb

/-- Soundness of `mergeSCCs` with respect to any symmetric, transitive relation `R`. -/
theorem mergeSCCs_sound [DecidableEq V] (R : V → V → Prop)
    (hR_symm : ∀ {x y}, R x y → R y x) (hR_trans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (comps : List (List V)) (s : NodeLabelState V),
      (∀ a b, s.label a = s.label b → R a b) →
      (∀ c ∈ comps, ∀ a ∈ c, ∀ b ∈ c, R a b) →
      ∀ a b, (s.mergeSCCs comps).1.label a = (s.mergeSCCs comps).1.label b → R a b
  | [], _, hprev, _, a, b, hab => hprev a b hab
  | c :: cs, s, hprev, hcomps, a, b, hab => by
    apply mergeSCCs_sound R hR_symm hR_trans cs (s.mergeList c).1
    · exact mergeList_sound R hR_symm hR_trans c s hprev
        (hcomps c List.mem_cons_self)
    · intro c' hc'
      exact hcomps c' (List.mem_cons_of_mem c hc')
    · exact hab

/-! ### Doubling potential and $O(n \log n)$ total merge cost -/

/-- Potential function $\Phi(s) = \sum_{v \in V} \lfloor \log_2 |\mathrm{members}(L[v])| \rfloor$
for the small-to-large doubling analysis (Section 4, Proof of Theorem 1.1). -/
def potential [Fintype V] (s : NodeLabelState V) : ℕ :=
  ∑ v : V, Nat.log 2 (s.members (s.label v)).card

/-- The initial state has potential `0`. -/
@[simp] theorem potential_init [Fintype V] : (init V).potential = 0 := by
  simp [potential, init]

/-- For any state, `potential s ≤ n * Nat.log 2 n`. -/
theorem potential_le [Fintype V] (s : NodeLabelState V) :
    s.potential ≤ Fintype.card V * Nat.log 2 (Fintype.card V) := by
  unfold potential
  calc
    ∑ v : V, Nat.log 2 (s.members (s.label v)).card
        ≤ ∑ _v : V, Nat.log 2 (Fintype.card V) := by
          apply Finset.sum_le_sum
          intro v _
          exact Nat.log_mono_right (Finset.card_le_univ _)
    _ = Fintype.card V * Nat.log 2 (Fintype.card V) := by
          simp

private theorem relabelClass_potential_ge [Fintype V] [DecidableEq V]
    {s : NodeLabelState V} (hs : s.IsValid) {src dst : V} (hne : src ≠ dst)
    (hle : (s.members src).card ≤ (s.members dst).card) :
    s.potential + (s.members src).card ≤ (relabelClass s src dst).potential := by
  have hdisj : Disjoint (s.members dst) (s.members src) := by
    rw [Finset.disjoint_left]
    intro w hwd hws
    exact hne (((hs src w).1 hws).symm.trans ((hs dst w).1 hwd))
  have hcard_union : (s.members dst ∪ s.members src).card =
      (s.members dst).card + (s.members src).card :=
    Finset.card_union_of_disjoint hdisj
  have hsum_src : (s.members src).card =
      ∑ v : V, if s.label v = src then 1 else 0 := by
    have hfilt : s.members src = Finset.univ.filter (fun v : V ↦ s.label v = src) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs src v
    rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold potential
  rw [hsum_src, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  simp only [relabelClass]
  by_cases hvs : s.label v = src
  · simp only [hvs, ↓reduceIte]
    have hpos : 0 < (s.members src).card :=
      Finset.card_pos.2 ⟨v, (hs src v).2 hvs⟩
    rw [hcard_union]
    have h2 : (s.members src).card * 2 ≤ (s.members dst).card + (s.members src).card := by omega
    have hlog : Nat.log 2 (s.members src).card + 1 ≤ Nat.log 2 ((s.members src).card * 2) := by
      rw [Nat.log_mul_base (by norm_num) (by omega)]
    exact le_trans hlog (Nat.log_mono_right h2)
  · simp only [hvs, ↓reduceIte, add_zero]
    by_cases hvd : s.label v = dst
    · simp only [hvd, ↓reduceIte, hcard_union]
      exact Nat.log_mono_right (Nat.le_add_right _ _)
    · simp only [hvd, ↓reduceIte]
      exact le_rfl

/-- Amortized cost bound for a single `mergePair`: the operation cost is bounded by
`1 + (Φ(s') - Φ(s))`. -/
theorem mergePair_cost_add_potential_le [Fintype V] [DecidableEq V]
    {s : NodeLabelState V} (hs : s.IsValid) (u v : V) :
    (s.mergePair u v).2 + s.potential ≤ (s.mergePair u v).1.potential + 1 := by
  unfold mergePair
  dsimp only
  split_ifs with h1 h2
  · dsimp only; omega
  · dsimp only
    have h := relabelClass_potential_ge hs h1 h2
    omega
  · dsimp only
    have h := relabelClass_potential_ge hs (Ne.symm h1) (by omega)
    omega

/-- Amortized cost bound for `mergeList vs`: `cost + Φ(s) ≤ Φ(s') + vs.length`. -/
theorem mergeList_cost_add_potential_le [Fintype V] [DecidableEq V] :
    ∀ (vs : List V) (s : NodeLabelState V), s.IsValid →
      (s.mergeList vs).2 + s.potential ≤ (s.mergeList vs).1.potential + vs.length
  | [], _, _ => by simp [mergeList]
  | [_], _, _ => by simp [mergeList]
  | u :: v :: rest, s, hs => by
    simp only [mergeList, List.length_cons]
    have h1 := mergePair_cost_add_potential_le hs u v
    have h2 := mergeList_cost_add_potential_le (v :: rest) (s.mergePair u v).1
      (isValid_mergePair hs u v)
    simp only [List.length_cons] at h2
    omega

/-- Amortized cost bound for `mergeSCCs comps`:
`cost + Φ(s) ≤ Φ(s') + comps.flatten.length`. -/
theorem mergeSCCs_cost_add_potential_le [Fintype V] [DecidableEq V] :
    ∀ (comps : List (List V)) (s : NodeLabelState V), s.IsValid →
      (s.mergeSCCs comps).2 + s.potential ≤ (s.mergeSCCs comps).1.potential + comps.flatten.length
  | [], _, _ => by simp [mergeSCCs]
  | c :: cs, s, hs => by
    simp only [mergeSCCs, List.flatten_cons, List.length_append]
    have h1 := mergeList_cost_add_potential_le c s hs
    have h2 := mergeSCCs_cost_add_potential_le cs (s.mergeList c).1 (isValid_mergeList c s hs)
    omega

end NodeLabelState

end Papers.arxiv_2604_26062
