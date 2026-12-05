module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Maintenance of Loop Nesting Forests in Reducible Flow Graphs", arXiv:2604.13664,
   https://arxiv.org/abs/2604.13664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Data.List.Chain

/-!
# Directed Flow Graphs and Dominance

This module develops directed walks, flow graphs, and the dominance relation on `Digraph V`.

## Main definitions

* `Papers.arxiv_2604_13664.IsWalk`: vertex lists forming directed walks from `u` to `v` in `G`.
* `Papers.arxiv_2604_13664.IsFlowGraph`: a rooted digraph `(G, r)` in which every vertex is
  reachable from the distinguished root `r`.
* `Papers.arxiv_2604_13664.Dominates`, `Papers.arxiv_2604_13664.domSet`: dominance relation
  (`d` lies on every directed walk from `r` to `v`) and dominator sets `Dom(v)`.

## Main results

* `Papers.arxiv_2604_13664.exists_isWalk_iff_reflTransGen`: equivalence between list walks and
  `Relation.ReflTransGen G.Adj`.
* `Papers.arxiv_2604_13664.dominates_refl`, `Papers.arxiv_2604_13664.dominates_root`,
  `Papers.arxiv_2604_13664.dominates_trans`, `Papers.arxiv_2604_13664.dominates_antisymm`,
  `Papers.arxiv_2604_13664.dominates_total`: partial-order and chain properties of dominance.
* `Papers.arxiv_2604_13664.domSet_root`,
  `Papers.arxiv_2604_13664.domSet_eq_insert_biInter`: fixed-point equation for dominator sets.
* `Papers.arxiv_2604_13664.dominates_iff_avoiding`: vertex-avoiding reachability
  characterization of dominance.

## References

* T. Lengauer and R. E. Tarjan, *A fast algorithm for finding dominators in a flowgraph*,
  ACM Transactions on Programming Languages and Systems 1(1), 1979, pp. 121–141,
  `doi:10.1145/357062.357071`.
* R. E. Tarjan, *Testing flow graph reducibility*, Journal of Computer and System Sciences 9(3),
  1974, pp. 355–365, `doi:10.1016/S0022-0000(74)80049-8`.
-/

public section

namespace Papers.arxiv_2604_13664

section Walks

variable {V : Type*}

/-- A directed walk from `u` to `v` in `G`, represented as a nonempty vertex list starting at `u`
and ending at `v` whose consecutive vertices are adjacent in `G`. -/
def IsWalk (G : Digraph V) (u v : V) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ l.head? = some u ∧ l.getLast? = some v

/-- Characterization of directed walks via list chain, head, and last vertex. -/
theorem isWalk_iff {G : Digraph V} {u v : V} {l : List V} :
    IsWalk G u v l ↔ l.IsChain G.Adj ∧ l.head? = some u ∧ l.getLast? = some v :=
  Iff.rfl

/-- A directed walk forms a `G.Adj`-chain. -/
theorem IsWalk.isChain {G : Digraph V} {u v : V} {l : List V} (h : IsWalk G u v l) :
    l.IsChain G.Adj :=
  h.1

/-- The first vertex of a directed walk from `u` to `v` is `u`. -/
theorem IsWalk.head? {G : Digraph V} {u v : V} {l : List V} (h : IsWalk G u v l) :
    l.head? = some u :=
  h.2.1

/-- The last vertex of a directed walk from `u` to `v` is `v`. -/
theorem IsWalk.getLast? {G : Digraph V} {u v : V} {l : List V} (h : IsWalk G u v l) :
    l.getLast? = some v :=
  h.2.2

/-- A directed walk list is always nonempty. -/
theorem IsWalk.ne_nil {G : Digraph V} {u v : V} {l : List V} (h : IsWalk G u v l) : l ≠ [] := by
  intro hnil
  have hh := h.head?
  simp [hnil] at hh

/-- The start vertex belongs to a directed walk. -/
theorem IsWalk.head_mem {G : Digraph V} {u v : V} {l : List V} (h : IsWalk G u v l) : u ∈ l :=
  List.mem_of_mem_head? h.head?

/-- The end vertex belongs to a directed walk. -/
theorem IsWalk.getLast_mem {G : Digraph V} {u v : V} {l : List V} (h : IsWalk G u v l) : v ∈ l :=
  List.mem_of_mem_getLast? h.getLast?

/-- The singleton list `[v]` is a trivial walk from `v` to `v`. -/
theorem isWalk_singleton (G : Digraph V) (v : V) : IsWalk G v v [v] :=
  ⟨List.isChain_singleton v, rfl, rfl⟩

/-- Prepending a vertex along an incoming edge yields a longer directed walk. -/
theorem IsWalk.cons {G : Digraph V} {a u v : V} {l : List V} (hau : G.Adj a u)
    (h : IsWalk G u v l) : IsWalk G a v (a :: l) := by
  rcases l with _ | ⟨x, xs⟩
  · exact absurd rfl h.ne_nil
  · have hxu : x = u := Option.some.inj h.head?
    subst hxu
    refine ⟨List.isChain_cons_cons.mpr ⟨hau, h.isChain⟩, rfl, ?_⟩
    simpa [List.getLast?_cons_cons] using h.getLast?

/-- Appending a vertex along an outgoing edge yields a longer directed walk. -/
theorem IsWalk.concat {G : Digraph V} {u v w : V} {l : List V} (h : IsWalk G u v l)
    (hvw : G.Adj v w) : IsWalk G u w (l ++ [w]) := by
  refine ⟨?_, ?_, by simp⟩
  · refine h.isChain.append (List.isChain_singleton w) fun a ha b hb => ?_
    rw [h.getLast?] at ha
    have hav : a = v := (Option.mem_some_iff.mp ha).symm
    have hbw : b = w := by
      simp only [List.head?_cons, Option.mem_some_iff] at hb
      exact hb.symm
    rw [hav, hbw]
    exact hvw
  · rcases l with _ | ⟨a, as⟩
    · exact absurd rfl h.ne_nil
    · simpa using h.head?

/-- Monotonicity of directed walks under digraph inclusion. -/
theorem IsWalk.mono {G H : Digraph V} (hGH : G ≤ H) {u v : V} {l : List V}
    (h : IsWalk G u v l) : IsWalk H u v l :=
  ⟨h.isChain.imp fun _ _ hab => hGH hab, h.head?, h.getLast?⟩

/-- Every directed walk from `u` to `v` witnesses `Relation.ReflTransGen G.Adj u v`. -/
theorem IsWalk.reflTransGen {G : Digraph V} {u v : V} {l : List V}
    (h : IsWalk G u v l) : Relation.ReflTransGen G.Adj u v := by
  induction l generalizing u with
  | nil => exact absurd rfl h.ne_nil
  | cons a rest ih =>
    have hau : a = u := Option.some.inj h.head?
    subst hau
    cases rest with
    | nil =>
      have hav : a = v := Option.some.inj h.getLast?
      rw [hav]
    | cons b bs =>
      have hab : G.Adj a b := (List.isChain_cons_cons.mp h.isChain).1
      have htail : IsWalk G b v (b :: bs) :=
        ⟨(List.isChain_cons_cons.mp h.isChain).2, rfl, by simpa using h.getLast?⟩
      exact .head hab (ih htail)

/-- Reachability gives a concrete directed walk list. -/
theorem exists_isWalk_of_reflTransGen {G : Digraph V} {u v : V}
    (h : Relation.ReflTransGen G.Adj u v) : ∃ l, IsWalk G u v l := by
  induction h with
  | refl => exact ⟨[u], isWalk_singleton G u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [c], hl.concat hbc⟩

/-- Existence of a directed walk is equivalent to `Relation.ReflTransGen G.Adj`. -/
theorem exists_isWalk_iff_reflTransGen {G : Digraph V} {u v : V} :
    (∃ l, IsWalk G u v l) ↔ Relation.ReflTransGen G.Adj u v :=
  ⟨fun ⟨_, h⟩ => h.reflTransGen, exists_isWalk_of_reflTransGen⟩

/-- Concatenating two directed walks sharing an intermediate vertex yields a walk. -/
theorem IsWalk.append {G : Digraph V} {u w v : V} {l₁ l₂ : List V}
    (h₁ : IsWalk G u w l₁) (h₂ : IsWalk G w v l₂) :
    IsWalk G u v (l₁ ++ l₂.tail) := by
  rcases l₂ with _ | ⟨a, as⟩
  · exact absurd rfl h₂.ne_nil
  · have haw : a = w := Option.some.inj h₂.head?
    subst haw
    cases as with
    | nil =>
      have hav : a = v := Option.some.inj h₂.getLast?
      subst hav
      simpa using h₁
    | cons b bs =>
      have hab : G.Adj a b := (List.isChain_cons_cons.mp h₂.isChain).1
      have hchain2 : (b :: bs).IsChain G.Adj := (List.isChain_cons_cons.mp h₂.isChain).2
      refine ⟨?_, ?_, ?_⟩
      · refine h₁.isChain.append hchain2 fun x hx y hy => ?_
        rw [h₁.getLast?] at hx
        have hxw : x = a := (Option.mem_some_iff.mp hx).symm
        have hyb : y = b := by cases hy; rfl
        rw [hxw, hyb]
        exact hab
      · rcases l₁ with _ | ⟨c, cs⟩
        · exact absurd rfl h₁.ne_nil
        · simpa using h₁.head?
      · simp only [List.tail_cons]
        rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil b bs)]
        simpa [List.getLast?_cons_cons] using h₂.getLast?

/-- Membership in the concatenation `l₁ ++ l₂.tail` equals membership in `l₁` or `l₂`. -/
theorem IsWalk.mem_append_iff {l₁ l₂ : List V} (h₂ : l₂ ≠ [])
    (heq : l₁.getLast? = l₂.head?) {x : V} :
    x ∈ l₁ ++ l₂.tail ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  rcases l₂ with _ | ⟨a, as⟩
  · exact absurd rfl h₂
  · simp only [List.tail_cons, List.mem_append, List.mem_cons]
    have ha : a ∈ l₁ := List.mem_of_mem_getLast? (by simpa using heq)
    constructor
    · rintro (hx | hx)
      · exact .inl hx
      · exact .inr (.inr hx)
    · rintro (hx | rfl | hx)
      · exact .inl hx
      · exact .inl ha
      · exact .inr hx

/-- Splitting a walk at the first occurrence of an intermediate vertex `x`. -/
theorem IsWalk.split_first {G : Digraph V} {u v x : V} {l : List V}
    (h : IsWalk G u v l) (hx : x ∈ l) :
    ∃ l₁ l₂, IsWalk G u x l₁ ∧ IsWalk G x v l₂ ∧
      (∀ z ∈ l₁, z ∈ l) ∧ (∀ z ∈ l₂, z ∈ l) ∧
      (∀ z ∈ l₁.dropLast, z ≠ x) ∧
      (x ≠ v → ∀ z ∈ l₁, z ∈ l.dropLast) := by
  classical
  induction l generalizing u with
  | nil => simp at hx
  | cons a rest ih =>
    have hau : a = u := Option.some.inj h.head?
    subst hau
    by_cases hxa : x = a
    · subst hxa
      refine ⟨[x], x :: rest, isWalk_singleton G x, h, by simp, fun _ hz => hz, by simp,
        fun hxv z hz => ?_⟩
      cases rest with
      | nil => exact absurd (Option.some.inj h.getLast?) hxv
      | cons b bs =>
        simp only [List.mem_singleton] at hz
        rw [hz, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
        exact List.mem_cons_self
    · cases rest with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        exact absurd hx hxa
      | cons b bs =>
        have hxb : x ∈ b :: bs := by simpa [hxa] using hx
        have hab : G.Adj a b := (List.isChain_cons_cons.mp h.isChain).1
        have htail : IsWalk G b v (b :: bs) :=
          ⟨(List.isChain_cons_cons.mp h.isChain).2, rfl, by simpa using h.getLast?⟩
        obtain ⟨l₁, l₂, hl₁, hl₂, hsub1, hsub2, hdrop, hdl⟩ := ih htail hxb
        refine ⟨a :: l₁, l₂, hl₁.cons hab, hl₂, ?_, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub1 z hz)
        · intro z hz
          exact List.mem_cons_of_mem a (hsub2 z hz)
        · intro z hz
          rw [List.dropLast_cons_of_ne_nil hl₁.ne_nil] at hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Ne.symm hxa
          · exact hdrop z hz
        · intro hxv z hz
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs)]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hdl hxv z hz)

/-- Splitting a walk at the first vertex belonging to a target set `S`. -/
theorem IsWalk.split_first_set {G : Digraph V} {u v : V} {S : Set V} {l : List V}
    (h : IsWalk G u v l) (hS : ∃ x ∈ l, x ∈ S) :
    ∃ m l₁ l₂, m ∈ S ∧ IsWalk G u m l₁ ∧ IsWalk G m v l₂ ∧
      (∀ z ∈ l₁, z ∈ l) ∧ (∀ z ∈ l₂, z ∈ l) ∧
      (∀ z ∈ l₁.dropLast, z ∉ S) ∧
      l₂.length ≤ l.length ∧ (u ∉ S → l₂.length < l.length) := by
  classical
  induction l generalizing u with
  | nil =>
    obtain ⟨x, hx, _⟩ := hS
    simp at hx
  | cons a rest ih =>
    have hau : a = u := Option.some.inj h.head?
    by_cases haS : a ∈ S
    · refine ⟨a, [a], a :: rest, haS, ?_, ?_, ?_, fun _ hz => hz, by simp, le_rfl, fun huS => ?_⟩
      · rw [← hau]; exact isWalk_singleton G a
      · exact hau ▸ h
      · intro z hz; simp [List.mem_singleton.mp hz]
      · exact absurd (hau ▸ haS) huS
    · cases rest with
      | nil =>
        obtain ⟨x, hx, hxS⟩ := hS
        have hxa : x = a := List.mem_singleton.mp hx
        exact absurd (hxa ▸ hxS) haS
      | cons b bs =>
        have hrest : ∃ x ∈ b :: bs, x ∈ S := by
          obtain ⟨x, hx, hxS⟩ := hS
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hxS haS
          · exact ⟨x, hx, hxS⟩
        have hab : G.Adj u b := by
          have hc := (List.isChain_cons_cons.mp h.isChain).1
          rwa [hau] at hc
        have htail : IsWalk G b v (b :: bs) :=
          ⟨(List.isChain_cons_cons.mp h.isChain).2, rfl, by simpa using h.getLast?⟩
        obtain ⟨m, l₁, l₂, hmS, hl₁, hl₂, hsub1, hsub2, hdrop, hle, _⟩ := ih htail hrest
        refine ⟨m, u :: l₁, l₂, hmS, hl₁.cons hab, hl₂, ?_, ?_, ?_, ?_, fun _ => ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · rw [← hau]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub1 z hz)
        · intro z hz
          exact List.mem_cons_of_mem a (hsub2 z hz)
        · intro z hz
          rw [List.dropLast_cons_of_ne_nil hl₁.ne_nil] at hz
          rcases List.mem_cons.mp hz with rfl | hz
          · rwa [← hau]
          · exact hdrop z hz
        · simp only [List.length_cons] at hle ⊢; omega
        · simp only [List.length_cons] at hle ⊢; omega

/-- Splitting a walk at the last vertex belonging to a target set `S`. -/
theorem IsWalk.split_last_set {G : Digraph V} {u v : V} {S : Set V} {l : List V}
    (h : IsWalk G u v l) (hS : ∃ x ∈ l, x ∈ S) :
    ∃ m l₁ l₂, m ∈ S ∧ IsWalk G u m l₁ ∧ IsWalk G m v l₂ ∧
      (∀ z ∈ l₁, z ∈ l) ∧ (∀ z ∈ l₂, z ∈ l) ∧
      ∀ z ∈ l₂.tail, z ∉ S := by
  classical
  induction l generalizing u with
  | nil =>
    obtain ⟨x, hx, _⟩ := hS
    simp at hx
  | cons a rest ih =>
    have hau : a = u := Option.some.inj h.head?
    cases rest with
    | nil =>
      obtain ⟨x, hx, hxS⟩ := hS
      have hxa : x = a := List.mem_singleton.mp hx
      have hav : a = v := Option.some.inj h.getLast?
      refine ⟨a, [a], [a], hxa ▸ hxS, ?_, ?_, by simp, by simp, by simp⟩
      · rw [← hau]; exact isWalk_singleton G a
      · rw [← hav]; exact isWalk_singleton G a
    | cons b bs =>
      have hab : G.Adj u b := by
        have hc := (List.isChain_cons_cons.mp h.isChain).1
        rwa [hau] at hc
      have htail : IsWalk G b v (b :: bs) :=
        ⟨(List.isChain_cons_cons.mp h.isChain).2, rfl, by simpa using h.getLast?⟩
      by_cases hrest : ∃ x ∈ b :: bs, x ∈ S
      · obtain ⟨m, l₁, l₂, hmS, hl₁, hl₂, hsub1, hsub2, htailS⟩ := ih htail hrest
        refine ⟨m, u :: l₁, l₂, hmS, hl₁.cons hab, hl₂, ?_, ?_, htailS⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · rw [← hau]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub1 z hz)
        · intro z hz
          exact List.mem_cons_of_mem a (hsub2 z hz)
      · obtain ⟨x, hx, hxS⟩ := hS
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨x, [x], x :: b :: bs, hxS, ?_, ?_, ?_, fun _ hz => hz, ?_⟩
          · rw [← hau]; exact isWalk_singleton G x
          · exact hau ▸ h
          · intro z hz; simp [List.mem_singleton.mp hz]
          · intro z hz hzS
            exact hrest ⟨z, hz, hzS⟩
        · exact absurd ⟨x, hx, hxS⟩ hrest

/-- Removing the final vertex from a walk of length at least 2 yields a prefix walk ending at a
predecessor of `v`. -/
theorem IsWalk.dropLast_snoc {G : Digraph V} {u v : V} {l : List V}
    (h : IsWalk G u v l) (hlen : 2 ≤ l.length) :
    ∃ p : V, IsWalk G u p l.dropLast ∧ G.Adj p v ∧
      ∀ z ∈ l.dropLast, z ∈ l := by
  induction l generalizing u with
  | nil => simp at hlen
  | cons a rest ih =>
    have hau : a = u := Option.some.inj h.head?
    subst hau
    cases rest with
    | nil => simp at hlen
    | cons b bs =>
      have hab : G.Adj a b := (List.isChain_cons_cons.mp h.isChain).1
      have htail : IsWalk G b v (b :: bs) :=
        ⟨(List.isChain_cons_cons.mp h.isChain).2, rfl, by simpa using h.getLast?⟩
      cases bs with
      | nil =>
        have hbv : b = v := by simpa using htail.getLast?
        refine ⟨a, ?_, hbv ▸ hab, fun z hz => ?_⟩
        · simpa using isWalk_singleton G a
        · simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b []),
            List.dropLast_singleton, List.mem_singleton] at hz
          subst hz
          exact List.mem_cons_self
      | cons c cs =>
        obtain ⟨p, hp_walk, hpv, hsub⟩ := ih htail (by simp)
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b (c :: cs))]
        refine ⟨p, hp_walk.cons hab, hpv, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hsub z hz)

/-- A directed walk disjoint from `S` witnesses reachability in `G` with `S` deleted. -/
theorem IsWalk.avoid_set_reflTransGen {G : Digraph V} {u v : V} {S : Set V} {l : List V}
    (h : IsWalk G u v l) (hno : ∀ z ∈ l, z ∉ S) :
    Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∉ S ∧ y ∉ S) u v := by
  induction l generalizing u with
  | nil => exact absurd rfl h.ne_nil
  | cons a rest ih =>
    have hau : a = u := Option.some.inj h.head?
    subst hau
    cases rest with
    | nil =>
      have hav : a = v := Option.some.inj h.getLast?
      rw [hav]
    | cons b bs =>
      have hab : G.Adj a b := (List.isChain_cons_cons.mp h.isChain).1
      have htail : IsWalk G b v (b :: bs) :=
        ⟨(List.isChain_cons_cons.mp h.isChain).2, rfl, by simpa using h.getLast?⟩
      have haS : a ∉ S := hno a List.mem_cons_self
      have hbS : b ∉ S := hno b (List.mem_cons_of_mem a List.mem_cons_self)
      exact .head ⟨hab, haS, hbS⟩ (ih htail fun z hz => hno z (List.mem_cons_of_mem a hz))

end Walks

section Dominance

variable {V : Type*}

/-- A rooted digraph `(G, r)` is a **flow graph** if every vertex is reachable from `r`. -/
def IsFlowGraph (G : Digraph V) (r : V) : Prop :=
  ∀ v : V, Relation.ReflTransGen G.Adj r v

/-- Definitional characterization of `IsFlowGraph`. -/
theorem isFlowGraph_iff {G : Digraph V} {r : V} :
    IsFlowGraph G r ↔ ∀ v : V, Relation.ReflTransGen G.Adj r v :=
  Iff.rfl

/-- Every vertex of a flow graph is reachable from the root. -/
theorem IsFlowGraph.reachable {G : Digraph V} {r : V} (hG : IsFlowGraph G r) (v : V) :
    Relation.ReflTransGen G.Adj r v :=
  hG v

/-- Every non-root vertex of a flow graph has at least one incoming edge. -/
theorem IsFlowGraph.pred_nonempty {G : Digraph V} {r v : V} (hG : IsFlowGraph G r)
    (hvr : v ≠ r) : ∃ p : V, G.Adj p v := by
  cases Relation.ReflTransGen.cases_tail (hG v) with
  | inl hr => exact absurd hr.symm hvr.symm
  | inr h =>
    obtain ⟨p, _, hpv⟩ := h
    exact ⟨p, hpv⟩

/-- Vertex `d` **dominates** vertex `v` in `(G, r)` if every directed walk from `r` to `v`
passes through `d`. -/
def Dominates (G : Digraph V) (r d v : V) : Prop :=
  ∀ l : List V, IsWalk G r v l → d ∈ l

/-- Definitional characterization of dominance. -/
theorem dominates_iff {G : Digraph V} {r d v : V} :
    Dominates G r d v ↔ ∀ l : List V, IsWalk G r v l → d ∈ l :=
  Iff.rfl

/-- If `d` dominates `v`, then `d` lies on every walk from `r` to `v`. -/
theorem Dominates.mem {G : Digraph V} {r d v : V} (hd : Dominates G r d v)
    {l : List V} (hl : IsWalk G r v l) : d ∈ l :=
  hd l hl

/-- The set of all dominators of `v` in `(G, r)`. -/
def domSet (G : Digraph V) (r v : V) : Set V :=
  {d | Dominates G r d v}

/-- Membership in `domSet G r v` is equivalent to `Dominates G r d v`. -/
@[simp]
theorem mem_domSet_iff {G : Digraph V} {r d v : V} : d ∈ domSet G r v ↔ Dominates G r d v :=
  Iff.rfl

/-- Every vertex dominates itself. -/
theorem dominates_refl (G : Digraph V) (r v : V) : Dominates G r v v :=
  fun _ hl => hl.getLast_mem

/-- The root vertex `r` dominates every vertex. -/
theorem dominates_root (G : Digraph V) (r v : V) : Dominates G r r v :=
  fun _ hl => hl.head_mem

/-- Only the root vertex `r` dominates `r`. -/
theorem dominates_eq_root {G : Digraph V} {r d : V} (h : Dominates G r d r) : d = r := by
  have hmem : d ∈ [r] := h [r] (isWalk_singleton G r)
  simpa using hmem

/-- Dominance is transitive. -/
theorem dominates_trans {G : Digraph V} {r a b c : V}
    (hab : Dominates G r a b) (hbc : Dominates G r b c) : Dominates G r a c := by
  intro l hl
  obtain ⟨l₁, _, hl₁, _, hsub1, _, _⟩ := hl.split_first (hbc l hl)
  exact hsub1 a (hab l₁ hl₁)

/-- Dominance is antisymmetric on vertices reachable from `r`. -/
theorem dominates_antisymm {G : Digraph V} {r u v : V}
    (hrv : Relation.ReflTransGen G.Adj r v)
    (huv : Dominates G r u v) (hvu : Dominates G r v u) : u = v := by
  obtain ⟨l, hl⟩ := exists_isWalk_of_reflTransGen hrv
  obtain ⟨l₁, _, hl₁, _, _, _, hdrop, _⟩ := hl.split_first (huv l hl)
  have hv1 : v ∈ l₁ := hvu l₁ hl₁
  by_contra hne
  obtain ⟨l₃, _, hl₃, _, _, _, _, hdl⟩ := hl₁.split_first hv1
  exact hdrop u (hdl (Ne.symm hne) u (huv l₃ hl₃)) rfl

/-- Dominance is antimonotone with respect to adding edges to `G`. -/
theorem dominates_mono {G H : Digraph V} {r d v : V} (hGH : G ≤ H)
    (h : Dominates H r d v) : Dominates G r d v :=
  fun l hl => h l (hl.mono hGH)

/-- Dominators of a common reachable vertex `v` are comparable (forming a chain). -/
theorem dominates_total {G : Digraph V} {r a b v : V}
    (hrv : Relation.ReflTransGen G.Adj r v)
    (ha : Dominates G r a v) (hb : Dominates G r b v) :
    Dominates G r a b ∨ Dominates G r b a := by
  classical
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnab, hnba⟩ := hneither
  simp only [Dominates, not_forall] at hnab hnba
  obtain ⟨lb, hlb, hab_nmem⟩ := hnab
  obtain ⟨la, hla, hba_nmem⟩ := hnba
  obtain ⟨l, hl⟩ := exists_isWalk_of_reflTransGen hrv
  have hab_mem : ∃ x ∈ l, x ∈ ({a, b} : Set V) := ⟨a, ha l hl, Set.mem_insert a {b}⟩
  obtain ⟨m, _, l₂, hm, _, hl₂, _, _, htail⟩ := hl.split_last_set hab_mem
  have hm_tail : ∀ z ∈ l₂.tail, z ≠ a ∧ z ≠ b := by
    intro z hz
    have hns := htail z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hns
    exact hns
  rcases hm with rfl | rfl
  · have hl' := hla.append hl₂
    have hb_mem : b ∈ la ++ l₂.tail := hb (la ++ l₂.tail) hl'
    rw [IsWalk.mem_append_iff hl₂.ne_nil (hla.getLast?.trans hl₂.head?.symm)] at hb_mem
    rcases hb_mem with h | h
    · exact hba_nmem h
    · rcases l₂ with _ | ⟨c, cs⟩
      · exact absurd rfl hl₂.ne_nil
      · rcases List.mem_cons.mp h with rfl | h'
        · exact hba_nmem (by simpa [Option.some.inj hl₂.head?] using hla.getLast_mem)
        · exact (hm_tail b h').2 rfl
  · have hl' := hlb.append hl₂
    have ha_mem : a ∈ lb ++ l₂.tail := ha (lb ++ l₂.tail) hl'
    rw [IsWalk.mem_append_iff hl₂.ne_nil (hlb.getLast?.trans hl₂.head?.symm)] at ha_mem
    rcases ha_mem with h | h
    · exact hab_nmem h
    · rcases l₂ with _ | ⟨c, cs⟩
      · exact absurd rfl hl₂.ne_nil
      · rcases List.mem_cons.mp h with rfl | h'
        · exact hab_nmem (by simpa [Option.some.inj hl₂.head?] using hlb.getLast_mem)
        · exact (hm_tail a h').1 rfl

/-- Fixed-point predecessor characterization of dominance for non-root vertices. -/
theorem dominates_ne_iff_pred {G : Digraph V} {r d v : V} (hvr : v ≠ r) :
    Dominates G r d v ↔ d = v ∨ ∀ p, G.Adj p v → Dominates G r d p := by
  constructor
  · intro h
    by_cases hdv : d = v
    · exact .inl hdv
    · refine .inr fun p hpv l hl => ?_
      have hmem := h (l ++ [v]) (hl.concat hpv)
      simp only [List.mem_append, List.mem_singleton] at hmem
      exact hmem.resolve_right hdv
  · rintro (rfl | hpred) l hl
    · exact hl.getLast_mem
    · have hlen : 2 ≤ l.length := by
        rcases l with _ | ⟨a, _ | ⟨b, bs⟩⟩
        · exact absurd rfl hl.ne_nil
        · exfalso
          have har : a = r := Option.some.inj hl.head?
          have hav : a = v := Option.some.inj hl.getLast?
          exact hvr (hav.symm.trans har)
        · simp
      obtain ⟨p, hp_walk, hpv, hsub⟩ := hl.dropLast_snoc hlen
      exact hsub d (hpred p hpv l.dropLast hp_walk)

/-- The dominator set of the root `r` is `{r}`. -/
theorem domSet_root (G : Digraph V) (r : V) : domSet G r r = {r} := by
  ext d
  exact ⟨dominates_eq_root, fun h => h ▸ dominates_root G r r⟩

/-- Dataflow fixed-point equation for dominator sets of non-root vertices. -/
theorem domSet_eq_insert_biInter {G : Digraph V} {r v : V} (hvr : v ≠ r) :
    domSet G r v = insert v (⋂ p ∈ {p | G.Adj p v}, domSet G r p) := by
  ext d
  simp only [mem_domSet_iff, Set.mem_insert_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact dominates_ne_iff_pred hvr

/-- Characterization of dominance via vertex-avoiding reachability from `r` to `v`. -/
theorem dominates_iff_avoiding {G : Digraph V} {r d v : V} :
    Dominates G r d v ↔
      d = r ∨ d = v ∨ ¬ Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ≠ d ∧ y ≠ d) r v := by
  constructor
  · intro h
    by_cases hdr : d = r
    · exact .inl hdr
    · by_cases hdv : d = v
      · exact .inr (.inl hdv)
      · refine .inr (.inr fun hreach => ?_)
        let G' : Digraph V := { Adj := fun x y => G.Adj x y ∧ x ≠ d ∧ y ≠ d }
        obtain ⟨l, hl⟩ := exists_isWalk_of_reflTransGen (G := G') hreach
        have hlG : IsWalk G r v l := hl.mono (show G' ≤ G from fun _ _ hab => hab.1)
        have hd_mem := h l hlG
        have hmem_ne : ∀ {m : List V}, m.IsChain G'.Adj →
            2 ≤ m.length → ∀ x ∈ m, x ≠ d := by
          intro m hm hlen x hx
          induction m with
          | nil => simp at hx
          | cons a rest ih =>
            cases rest with
            | nil => simp at hlen
            | cons b bs =>
              have hab := (List.isChain_cons_cons.mp hm).1
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hab.2.1
              · cases bs with
                | nil =>
                  have hxb : x = b := by simpa using hx
                  rw [hxb]
                  exact hab.2.2
                | cons c cs =>
                  exact ih (List.isChain_cons_cons.mp hm).2 (by simp) hx
        rcases l with _ | ⟨a, _ | ⟨b, bs⟩⟩
        · exact absurd rfl hl.ne_nil
        · have har : a = r := Option.some.inj hl.head?
          simp only [List.mem_singleton] at hd_mem
          exact hdr (hd_mem.trans har)
        · exact hmem_ne hl.isChain (by simp) d hd_mem rfl
  · rintro (hdr | hdv | hnavoid) l hl
    · rw [hdr]; exact dominates_root G r v l hl
    · rw [hdv]; exact dominates_refl G r v l hl
    · by_contra hnd
      exact hnavoid (hl.avoid_set_reflTransGen (S := {d}) fun z hz hzd =>
        hnd (Set.mem_singleton_iff.mp hzd ▸ hz))

end Dominance

end Papers.arxiv_2604_13664
