module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Wheeler Graphs, Wheeler Automata, and Wheeler Determinization

This module formalizes the automata-theoretic and combinatorial foundations of
Philip Bille, Inge Li Gørtz, Máximo Pérez-López, and Simon R. Tarnow,
*Tighter Bounds for Wheeler Determinization* (`arXiv:2607.01007`, Section 2 and Appendix B).

## Main definitions

* `Papers.arxiv_2607_01007.Automaton`: finite directed labelled automaton `(V, E, Σ, s, F)`
  bridged to `Cslib.Automata.NA.FinAcc`.
* `Papers.arxiv_2607_01007.Automaton.IsWheeler`,
  `Papers.arxiv_2607_01007.Automaton.IsWheelerNFA`,
  `Papers.arxiv_2607_01007.Automaton.IsWheelerDFA`: Wheeler graph, WNFA, and WDFA predicates.
* `Papers.arxiv_2607_01007.Interval`: nonempty closed intervals `[lo, hi]` over `Fin n` with
  dominance partial order and endpoint sum `lo + hi`.
* `Papers.arxiv_2607_01007.IsPrefixSuffixFamily`: prefix/suffix families of intervals.
* `Papers.arxiv_2607_01007.wheelerDet`: the Wheeler determinization `D` of a finite WNFA `A`.

## Main results

* `Papers.arxiv_2607_01007.path_coherence`: reachable vertex sets from an interval are intervals.
* `Papers.arxiv_2607_01007.reachableIntervals_isPrefixSuffix`: the reachable intervals of a WNFA
  form a prefix/suffix family.
* `Papers.arxiv_2607_01007.IsPrefixSuffixFamily.card_le`: every prefix/suffix family over
  `Fin n` has cardinality at most `2 * n - 1` and strictly increasing endpoint sum `lo + hi`.
* `Papers.arxiv_2607_01007.wheelerDet_language`: `L(D) = L(A)`.
* `Papers.arxiv_2607_01007.wheelerDet_isWheelerDFA`: `D` is a deterministic Wheeler automaton.
* `Papers.arxiv_2607_01007.wheelerDet_card_vertices_le`: `n_D ≤ 2 * n_A - 1 - σ_used`.
* `Papers.arxiv_2607_01007.wheeler_card_edges_le`: `m_W ≤ n_W * (σ + 1)` (Gibney–Thankachan
  edge bound).
* `Papers.arxiv_2607_01007.wheelerDet_final_iff_rank`: Appendix B final-state rank criterion.
-/

public section

namespace Papers.arxiv_2607_01007

universe u v

/-! ### Finite labelled automata and Cslib bridge -/

/-- A finite automaton `(V, E, Σ, s, F)` with finite edge set `edges ⊆ V × V × Σ`, start vertex
`start`, and accepting set `accept`. -/
@[ext]
structure Automaton (V : Type u) (α : Type v) where
  /-- Directed labelled edges `(tail, head, label)`. -/
  edges : Finset (V × V × α)
  /-- Start state `s ∈ V`. -/
  start : V
  /-- Set of accepting (final) states `F ⊆ V`. -/
  accept : Finset V

namespace Automaton

variable {V : Type u} {α : Type v}

/-- View an `Automaton` as a `Cslib.Automata.NA.FinAcc`. -/
@[expose]
def toCslibNA (A : Automaton V α) : Cslib.Automata.NA.FinAcc V α where
  Tr u a v := (u, v, a) ∈ A.edges
  start := {A.start}
  accept := (A.accept : Set V)

/-- The language accepted by `A`, via `Cslib.Automata.Acceptor.language`. -/
def language (A : Automaton V α) : Language α :=
  Cslib.Automata.Acceptor.language A.toCslibNA

/-- Set of all prefixes of words in a language `L`. -/
def prefLanguage (L : Language α) : Language α :=
  {w | ∃ suf, w ++ suf ∈ L}

/-- A vertex `v` has positive in-degree in `A`. -/
def HasInEdge (A : Automaton V α) (v : V) : Prop :=
  ∃ u a, (u, v, a) ∈ A.edges

/-- A vertex `u` is deterministic if no two distinct outgoing edges share a label. -/
def IsDeterministic (A : Automaton V α) : Prop :=
  ∀ u v₁ v₂ a, (u, v₁, a) ∈ A.edges → (u, v₂, a) ∈ A.edges → v₁ = v₂

/-- Standard Wheeler graph axioms (Gagie et al., 2017; Alanko et al., 2020/2021) with strict W1
(input consistency), W2, and sources preceding positive in-degree vertices. -/
structure IsWheeler [LinearOrder V] [LinearOrder α] (A : Automaton V α) : Prop where
  /-- Axiom W1 (strict / input-consistent): `a < a' → v < v'`. -/
  w1 : ∀ u v a u' v' a', (u, v, a) ∈ A.edges → (u', v', a') ∈ A.edges → a < a' → v < v'
  /-- Axiom W2: `(a = a') ∧ (u < u') → v ≤ v'`. -/
  w2 : ∀ u v u' v' a, (u, v, a) ∈ A.edges → (u', v', a) ∈ A.edges → u < u' → v ≤ v'
  /-- Sources (zero in-degree) precede vertices with positive in-degree. -/
  sources_first : ∀ v v', ¬ A.HasInEdge v → A.HasInEdge v' → v < v'

/-- A Wheeler NFA (WNFA) is a Wheeler automaton whose start vertex has zero in-degree. -/
def IsWheelerNFA [LinearOrder V] [LinearOrder α] (A : Automaton V α) : Prop :=
  A.IsWheeler ∧ ¬ A.HasInEdge A.start

/-- A Wheeler DFA (WDFA) is a deterministic Wheeler automaton. -/
def IsWheelerDFA [LinearOrder V] [LinearOrder α] (A : Automaton V α) : Prop :=
  A.IsWheeler ∧ A.IsDeterministic

/-- Number of vertices `n_A = |V|`. -/
def numVertices [Fintype V] (_A : Automaton V α) : ℕ :=
  Fintype.card V

/-- Number of edges `m_A = |E|`. -/
def numEdges (A : Automaton V α) : ℕ :=
  A.edges.card

/-- Total size `|A| = n_A + m_A`. -/
def size [Fintype V] (A : Automaton V α) : ℕ :=
  A.numVertices + A.numEdges

/-- The set of alphabet labels occurring on at least one edge of `A`. -/
def usedAlphabet [DecidableEq α] (A : Automaton V α) : Finset α :=
  A.edges.image fun e ↦ e.2.2

/-- Vertices reachable in one step from a vertex set `S` by reading label `a`. -/
def stepSet (A : Automaton V α) (S : Set V) (a : α) : Set V :=
  {v | ∃ u ∈ S, (u, v, a) ∈ A.edges}

/-- Vertices reachable from a vertex set `S` by spelling word `w`. -/
def reachFrom (A : Automaton V α) (S : Set V) : List α → Set V
  | [] => S
  | a :: w => A.reachFrom (A.stepSet S a) w

/-- Vertices reachable from `A.start` by spelling word `w`. -/
def reachSet (A : Automaton V α) (w : List α) : Set V :=
  A.reachFrom {A.start} w

@[simp]
theorem toCslibNA_tr (A : Automaton V α) (u : V) (a : α) (v : V) :
    A.toCslibNA.Tr u a v ↔ (u, v, a) ∈ A.edges :=
  Iff.rfl

@[simp]
theorem toCslibNA_start (A : Automaton V α) : A.toCslibNA.start = {A.start} :=
  rfl

@[simp]
theorem toCslibNA_accept (A : Automaton V α) : A.toCslibNA.accept = (A.accept : Set V) :=
  rfl

theorem numVertices_eq [Fintype V] (A : Automaton V α) : A.numVertices = Fintype.card V := by
  unfold numVertices; rfl

theorem numEdges_eq (A : Automaton V α) : A.numEdges = A.edges.card := by
  unfold numEdges; rfl

theorem size_eq [Fintype V] (A : Automaton V α) : A.size = A.numVertices + A.numEdges := by
  unfold size; rfl

theorem hasInEdge_iff (A : Automaton V α) (v : V) :
    A.HasInEdge v ↔ ∃ u a, (u, v, a) ∈ A.edges :=
  Iff.rfl

theorem isDeterministic_iff (A : Automaton V α) :
    A.IsDeterministic ↔ ∀ u v₁ v₂ a, (u, v₁, a) ∈ A.edges → (u, v₂, a) ∈ A.edges → v₁ = v₂ :=
  Iff.rfl

theorem isWheelerNFA_iff [LinearOrder V] [LinearOrder α] (A : Automaton V α) :
    A.IsWheelerNFA ↔ A.IsWheeler ∧ ¬ A.HasInEdge A.start :=
  Iff.rfl

theorem IsWheelerNFA.isWheeler [LinearOrder V] [LinearOrder α] {A : Automaton V α}
    (h : A.IsWheelerNFA) : A.IsWheeler :=
  h.1

theorem IsWheelerNFA.not_hasInEdge_start [LinearOrder V] [LinearOrder α] {A : Automaton V α}
    (h : A.IsWheelerNFA) : ¬ A.HasInEdge A.start :=
  h.2

theorem isWheelerDFA_iff [LinearOrder V] [LinearOrder α] (A : Automaton V α) :
    A.IsWheelerDFA ↔ A.IsWheeler ∧ A.IsDeterministic :=
  Iff.rfl

theorem IsWheelerDFA.isWheeler [LinearOrder V] [LinearOrder α] {A : Automaton V α}
    (h : A.IsWheelerDFA) : A.IsWheeler :=
  h.1

theorem IsWheelerDFA.isDeterministic [LinearOrder V] [LinearOrder α] {A : Automaton V α}
    (h : A.IsWheelerDFA) : A.IsDeterministic :=
  h.2

theorem mem_stepSet_iff (A : Automaton V α) (S : Set V) (a : α) (v : V) :
    v ∈ A.stepSet S a ↔ ∃ u ∈ S, (u, v, a) ∈ A.edges :=
  Iff.rfl

@[simp]
theorem stepSet_empty (A : Automaton V α) (a : α) : A.stepSet ∅ a = ∅ := by
  ext v
  simp [mem_stepSet_iff]

@[simp]
theorem reachSet_nil (A : Automaton V α) : A.reachSet [] = {A.start} := by
  unfold reachSet reachFrom; rfl

theorem mem_reachFrom_iff_mtr (A : Automaton V α) (S : Set V) (w : List α) (v : V) :
    v ∈ A.reachFrom S w ↔ ∃ u ∈ S, A.toCslibNA.MTr u w v := by
  induction w generalizing S with
  | nil =>
    simp only [reachFrom, Cslib.LTS.MTr.nil_iff, exists_eq_right]
  | cons a w ih =>
    simp only [reachFrom, ih, stepSet, Set.mem_ofPred_eq, Cslib.LTS.MTr.cons_iff, toCslibNA_tr]
    constructor
    · rintro ⟨u', ⟨u, hu, hedge⟩, hmtr⟩
      exact ⟨u, hu, u', hedge, hmtr⟩
    · rintro ⟨u, hu, u', hedge, hmtr⟩
      exact ⟨u', ⟨u, hu, hedge⟩, hmtr⟩

theorem mem_reachSet_iff_mtr (A : Automaton V α) (w : List α) (v : V) :
    v ∈ A.reachSet w ↔ A.toCslibNA.MTr A.start w v := by
  simp only [reachSet, mem_reachFrom_iff_mtr, Set.mem_singleton_iff, exists_eq_left]

theorem reachFrom_append (A : Automaton V α) (S : Set V) (w₁ w₂ : List α) :
    A.reachFrom S (w₁ ++ w₂) = A.reachFrom (A.reachFrom S w₁) w₂ := by
  induction w₁ generalizing S with
  | nil => rfl
  | cons a w₁ ih => exact ih (A.stepSet S a)

theorem reachSet_append (A : Automaton V α) (w₁ w₂ : List α) :
    A.reachSet (w₁ ++ w₂) = A.reachFrom (A.reachSet w₁) w₂ :=
  A.reachFrom_append {A.start} w₁ w₂

theorem reachSet_snoc (A : Automaton V α) (w : List α) (a : α) :
    A.reachSet (w ++ [a]) = A.stepSet (A.reachSet w) a := by
  rw [reachSet_append]
  rfl

theorem mem_language_iff (A : Automaton V α) (w : List α) :
    w ∈ A.language ↔ ∃ v ∈ A.reachSet w, v ∈ A.accept := by
  change (∃ s ∈ ({A.start} : Set V), ∃ v ∈ (A.accept : Set V), A.toCslibNA.MTr s w v) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left, Finset.mem_coe, mem_reachSet_iff_mtr]
  exact ⟨fun ⟨v, hv, hmtr⟩ ↦ ⟨v, hmtr, hv⟩, fun ⟨v, hmtr, hv⟩ ↦ ⟨v, hv, hmtr⟩⟩

/-- In a deterministic automaton, every `reachSet w` has at most one vertex. -/
theorem IsDeterministic.reachSet_subsingleton {A : Automaton V α} (hdet : A.IsDeterministic)
    (w : List α) : (A.reachSet w).Subsingleton := by
  induction w using List.reverseRecOn with
  | nil =>
    intro x hx y hy
    simp only [reachSet, reachFrom, Set.mem_singleton_iff] at hx hy
    exact hx.trans hy.symm
  | append_singleton w a ih =>
    intro x hx y hy
    rw [reachSet_snoc] at hx hy
    obtain ⟨ux, hux, hex⟩ := hx
    obtain ⟨uy, huy, hey⟩ := hy
    have hu : ux = uy := ih hux huy
    subst hu
    exact hdet ux x y a hex hey

/-- Input consistency implied by strict W1: all incoming edges to `v` have the same label. -/
theorem IsWheeler.input_consistent [LinearOrder V] [LinearOrder α] {A : Automaton V α}
    (hW : A.IsWheeler) {u₁ u₂ v : V} {a₁ a₂ : α}
    (h₁ : (u₁, v, a₁) ∈ A.edges) (h₂ : (u₂, v, a₂) ∈ A.edges) : a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · exact absurd (hW.w1 u₁ v a₁ u₂ v a₂ h₁ h₂ hlt) (lt_irrefl v)
  · exact heq
  · exact absurd (hW.w1 u₂ v a₂ u₁ v a₁ h₂ h₁ hgt) (lt_irrefl v)

/-- Every vertex in `reachSet w` for nonempty `w` has positive in-degree. -/
theorem hasInEdge_of_mem_reachSet_ne_nil {A : Automaton V α} {w : List α} (hw : w ≠ [])
    {v : V} (hv : v ∈ A.reachSet w) : A.HasInEdge v := by
  cases w using List.reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton p a =>
    rw [reachSet_snoc] at hv
    obtain ⟨u, _, he⟩ := hv
    exact ⟨u, a, he⟩

/-- Gibney–Thankachan (2022, Theorem 4) edge bound: every Wheeler graph on `n` vertices over
alphabet `α` of size `σ` has at most `n * (σ + 1)` edges. -/
theorem wheeler_card_edges_le [Fintype V] [LinearOrder V] [Fintype α] [LinearOrder α]
    {A : Automaton V α} (hW : A.IsWheeler) :
    A.numEdges ≤ A.numVertices * (Fintype.card α + 1) := by
  classical
  let n := Fintype.card V
  let eV : Fin n ≃o (Finset.univ : Finset V) := (Finset.univ : Finset V).orderIsoOfFin rfl
  let rankV (x : V) : Fin n := eV.symm ⟨x, Finset.mem_univ x⟩
  have hrankV_mono : StrictMono rankV := fun x y hxy ↦
    eV.symm.strictMono (show (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset V)) <
      ⟨y, Finset.mem_univ y⟩ from hxy)
  let edgesOf (a : α) : Finset (V × V) :=
    (A.edges.filter fun e ↦ e.2.2 = a).image fun e ↦ (e.1, e.2.1)
  let headsOf (a : α) : Finset V :=
    (A.edges.filter fun e ↦ e.2.2 = a).image fun e ↦ e.2.1
  have hsum : A.edges.card = ∑ a : α, (edgesOf a).card := by
    have hpart : A.edges = Finset.univ.biUnion fun a : α ↦ A.edges.filter fun e ↦ e.2.2 = a := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun h ↦ ⟨e.2.2, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      symm
      refine Finset.card_image_of_injOn ?_
      intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2 (he₁.2.trans he₂.2.symm))
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
  have hbound : ∀ a : α, (edgesOf a).card ≤ n + (headsOf a).card := by
    intro a
    by_cases hempty : (edgesOf a).Nonempty
    · let k := (headsOf a).card
      let eH : Fin k ≃o (headsOf a) := (headsOf a).orderIsoOfFin rfl
      let f : V × V → ℕ := fun p ↦
        if hp : p.2 ∈ headsOf a then (rankV p.1).val + (eH.symm ⟨p.2, hp⟩).val else 0
      have hinj : Set.InjOn f (edgesOf a) := by
        intro p₁ hp₁ p₂ hp₂ hfeq
        simp only [Finset.mem_coe, edgesOf, Finset.mem_image, Finset.mem_filter] at hp₁ hp₂
        obtain ⟨⟨u₁, v₁, c₁⟩, ⟨he₁, hc₁⟩, rfl⟩ := hp₁
        obtain ⟨⟨u₂, v₂, c₂⟩, ⟨he₂, hc₂⟩, rfl⟩ := hp₂
        dsimp only at hc₁ hc₂
        rw [hc₁] at he₁
        rw [hc₂] at he₂
        have hv₁ : v₁ ∈ headsOf a := Finset.mem_image.2
          ⟨(u₁, v₁, a), Finset.mem_filter.2 ⟨he₁, rfl⟩, rfl⟩
        have hv₂ : v₂ ∈ headsOf a := Finset.mem_image.2
          ⟨(u₂, v₂, a), Finset.mem_filter.2 ⟨he₂, rfl⟩, rfl⟩
        have hf₁ : f (u₁, v₁) = (rankV u₁).val + (eH.symm ⟨v₁, hv₁⟩).val :=
          dite_eq_left hv₁
        have hf₂ : f (u₂, v₂) = (rankV u₂).val + (eH.symm ⟨v₂, hv₂⟩).val :=
          dite_eq_left hv₂
        rw [hf₁, hf₂] at hfeq
        rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
        · have hvle : v₁ ≤ v₂ := hW.w2 u₁ v₁ u₂ v₂ a he₁ he₂ hlt
          have h1 : (rankV u₁).val < (rankV u₂).val := hrankV_mono hlt
          have h2 : (eH.symm ⟨v₁, hv₁⟩).val ≤ (eH.symm ⟨v₂, hv₂⟩).val :=
            eH.symm.monotone hvle
          omega
        · subst heq
          have h2 : (eH.symm ⟨v₁, hv₁⟩).val = (eH.symm ⟨v₂, hv₂⟩).val := by omega
          have hv : (⟨v₁, hv₁⟩ : headsOf a) = ⟨v₂, hv₂⟩ := eH.symm.injective (Fin.ext h2)
          exact Prod.ext rfl (congrArg Subtype.val hv)
        · have hvle : v₂ ≤ v₁ := hW.w2 u₂ v₂ u₁ v₁ a he₂ he₁ hgt
          have h1 : (rankV u₂).val < (rankV u₁).val := hrankV_mono hgt
          have h2 : (eH.symm ⟨v₂, hv₂⟩).val ≤ (eH.symm ⟨v₁, hv₁⟩).val :=
            eH.symm.monotone hvle
          omega
      have himg : (edgesOf a).image f ⊆ Finset.range (n + k) := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_range, f]
        split_ifs with hmem
        · exact Nat.add_lt_add (rankV p.1).isLt (eH.symm ⟨p.2, hmem⟩).isLt
        · have hn : 0 < n := by
            obtain ⟨q, _⟩ := hempty
            exact Fin.pos (rankV q.1)
          omega
      calc
        (edgesOf a).card = ((edgesOf a).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (n + k)).card := Finset.card_le_card himg
        _ = n + k := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hheads_disj : (∑ a : α, (headsOf a).card) ≤ n := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_univ _
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [headsOf, Finset.mem_image, Finset.mem_filter] at hv₁ hv₂
      obtain ⟨⟨u₁, v₁, c₁⟩, ⟨he₁, hc₁⟩, rfl⟩ := hv₁
      obtain ⟨⟨u₂, v₂, c₂⟩, ⟨he₂, hc₂⟩, hvEq⟩ := hv₂
      subst hc₁
      subst hc₂
      subst hvEq
      exact hne (hW.input_consistent he₁ he₂)
  calc
    A.numEdges = ∑ a : α, (edgesOf a).card := hsum
    _ ≤ ∑ a : α, (n + (headsOf a).card) := Finset.sum_le_sum fun a _ ↦ hbound a
    _ = Fintype.card α * n + ∑ a : α, (headsOf a).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ Fintype.card α * n + n := Nat.add_le_add_left hheads_disj _
    _ = A.numVertices * (Fintype.card α + 1) := by
      simp only [numVertices, n]
      ring

/-- Every strict-W1 Wheeler graph has at most `n^2` edges (each `(u, v)` has at most one label). -/
theorem wheeler_card_edges_le_sq [Fintype V] [LinearOrder V] [LinearOrder α]
    {A : Automaton V α} (hW : A.IsWheeler) :
    A.numEdges ≤ A.numVertices * A.numVertices := by
  classical
  have hinj : Set.InjOn (fun e : V × V × α ↦ (e.1, e.2.1)) A.edges := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [Prod.mk.injEq] at heq
    have h1 : e₁.1 = e₂.1 := heq.1
    have h2 : e₁.2.1 = e₂.2.1 := heq.2
    have h3 : e₁.2.2 = e₂.2.2 := by
      apply hW.input_consistent (u₁ := e₁.1) (u₂ := e₂.1) (v := e₁.2.1)
      · exact he₁
      · rw [h2]; exact he₂
    exact Prod.ext h1 (Prod.ext h2 h3)
  calc
    A.numEdges = (A.edges.image fun e ↦ (e.1, e.2.1)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (V × V) := Finset.card_le_univ _
    _ = A.numVertices * A.numVertices := by simp [numVertices, Fintype.card_prod]

end Automaton

/-! ### Nonempty closed intervals and prefix/suffix families -/

/-- A nonempty closed interval `[lo, hi]` over `Fin n`. -/
@[ext]
structure Interval (n : ℕ) where
  /-- Smallest vertex in the interval. -/
  lo : Fin n
  /-- Largest vertex in the interval. -/
  hi : Fin n
  /-- Nonemptiness invariant `lo ≤ hi`. -/
  le : lo ≤ hi
  deriving DecidableEq

namespace Interval

variable {n : ℕ}

/-- Membership of a vertex in an interval. -/
def mem (I : Interval n) (v : Fin n) : Prop :=
  I.lo ≤ v ∧ v ≤ I.hi

instance : Membership (Fin n) (Interval n) where
  mem I v := I.mem v

instance decidableMem (I : Interval n) (v : Fin n) : Decidable (v ∈ I) :=
  inferInstanceAs (Decidable (I.lo ≤ v ∧ v ≤ I.hi))

theorem mem_iff (I : Interval n) (v : Fin n) : v ∈ I ↔ I.lo ≤ v ∧ v ≤ I.hi :=
  Iff.rfl

/-- Underlying finite set `Finset.Icc I.lo I.hi` of vertices. -/
def toFinset (I : Interval n) : Finset (Fin n) :=
  Finset.Icc I.lo I.hi

@[simp]
theorem mem_toFinset (I : Interval n) (v : Fin n) : v ∈ I.toFinset ↔ v ∈ I :=
  Finset.mem_Icc

theorem lo_mem (I : Interval n) : I.lo ∈ I :=
  ⟨le_rfl, I.le⟩

theorem hi_mem (I : Interval n) : I.hi ∈ I :=
  ⟨I.le, le_rfl⟩

theorem toFinset_nonempty (I : Interval n) : I.toFinset.Nonempty :=
  ⟨I.lo, (I.mem_toFinset I.lo).2 I.lo_mem⟩

/-- Underlying set of vertices in `I`. -/
def toSet (I : Interval n) : Set (Fin n) :=
  {v | v ∈ I}

@[simp]
theorem mem_toSet (I : Interval n) (v : Fin n) : v ∈ I.toSet ↔ v ∈ I :=
  Iff.rfl

theorem toSet_eq_coe_toFinset (I : Interval n) : I.toSet = (I.toFinset : Set (Fin n)) := by
  ext v
  simp [toSet, mem_toFinset]

theorem toSet_injective : Function.Injective (@Interval.toSet n) := by
  intro I J h
  have hlo : I.lo = J.lo := by
    apply le_antisymm
    · have : J.lo ∈ I.toSet := h ▸ J.lo_mem
      exact this.1
    · have : I.lo ∈ J.toSet := h.symm ▸ I.lo_mem
      exact this.1
  have hhi : I.hi = J.hi := by
    apply le_antisymm
    · have : I.hi ∈ J.toSet := h.symm ▸ I.hi_mem
      exact this.2
    · have : J.hi ∈ I.toSet := h ▸ J.hi_mem
      exact this.2
  exact Interval.ext hlo hhi

/-- Singleton interval `[v, v]`. -/
@[expose, simps]
def singleton (v : Fin n) : Interval n :=
  ⟨v, v, le_rfl⟩

@[simp]
theorem mem_singleton (v x : Fin n) : x ∈ singleton v ↔ x = v := by
  simp only [mem_iff, singleton_lo, singleton_hi]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

theorem toSet_singleton (v : Fin n) : (singleton v).toSet = {v} := by
  ext x
  simp [toSet]

/-- Sum of the endpoints `m_I + M_I` (0-indexed: lies in `[0, 2n - 2]`). -/
def endpointSum (I : Interval n) : ℕ :=
  I.lo.val + I.hi.val

theorem endpointSum_eq (I : Interval n) : I.endpointSum = I.lo.val + I.hi.val := by
  unfold endpointSum; rfl

theorem endpointSum_lt (I : Interval n) : I.endpointSum < 2 * n - 1 := by
  have h1 := I.lo.isLt
  have h2 := I.hi.isLt
  unfold endpointSum
  omega

/-- Coordinatewise dominance partial order on intervals: `I ≤ J ↔ I.lo ≤ J.lo ∧ I.hi ≤ J.hi`. -/
instance : PartialOrder (Interval n) where
  le I J := I.lo ≤ J.lo ∧ I.hi ≤ J.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := Interval.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

instance decidableLe (I J : Interval n) : Decidable (I ≤ J) :=
  inferInstanceAs (Decidable (I.lo ≤ J.lo ∧ I.hi ≤ J.hi))

theorem le_iff (I J : Interval n) : I ≤ J ↔ I.lo ≤ J.lo ∧ I.hi ≤ J.hi :=
  Iff.rfl

theorem lt_iff (I J : Interval n) :
    I < J ↔ I.lo ≤ J.lo ∧ I.hi ≤ J.hi ∧ (I.lo < J.lo ∨ I.hi < J.hi) := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hne⟩
    refine ⟨hlo, hhi, ?_⟩
    by_contra h
    push Not at h
    exact hne (Interval.ext (le_antisymm hlo h.1) (le_antisymm hhi h.2))
  · rintro ⟨hlo, hhi, hlt⟩
    refine ⟨⟨hlo, hhi⟩, fun heq ↦ ?_⟩
    subst heq
    rcases hlt with h | h <;> exact lt_irrefl _ h

/-- The endpoint sum `m_I + M_I` is strictly monotone with respect to interval dominance. -/
theorem endpointSum_strictMono : StrictMono (@Interval.endpointSum n) := by
  intro I J hlt
  rw [lt_iff] at hlt
  obtain ⟨hlo, hhi, hstrict⟩ := hlt
  unfold endpointSum
  rcases hstrict with h | h
  · exact Nat.add_lt_add_of_lt_of_le h hhi
  · exact Nat.add_lt_add_of_le_of_lt hlo h

instance : Fintype (Interval n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1 ≤ p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun I ↦ ⟨(I.lo, I.hi), I.le⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Interval

/-- A family `C` of intervals over `Fin n` is a *prefix/suffix family* if every two intervals in
`C` are comparable in the dominance order (`m_I ≤ m_J ∧ M_I ≤ M_J` or vice versa). Equivalently,
no interval lies strictly inside another on both sides. -/
def IsPrefixSuffixFamily {n : ℕ} (C : Set (Interval n)) : Prop :=
  ∀ I ∈ C, ∀ J ∈ C, I ≤ J ∨ J ≤ I

theorem isPrefixSuffixFamily_iff_no_strict_containment {n : ℕ} (C : Set (Interval n)) :
    IsPrefixSuffixFamily C ↔
      ∀ I ∈ C, ∀ J ∈ C, ¬ (I.lo < J.lo ∧ J.hi < I.hi) := by
  constructor
  · intro h I hI J hJ ⟨hlo, hhi⟩
    rcases h I hI J hJ with hIJ | hJI
    · exact not_lt_of_ge hIJ.2 hhi
    · exact not_lt_of_ge hJI.1 hlo
  · intro h I hI J hJ
    rcases le_or_gt I.lo J.lo with hlo | hlo
    · rcases le_or_gt I.hi J.hi with hhi | hhi
      · exact Or.inl ⟨hlo, hhi⟩
      · rcases eq_or_lt_of_le hlo with heq | hlt
        · exact Or.inr ⟨heq.symm.le, hhi.le⟩
        · exact absurd ⟨hlt, hhi⟩ (h I hI J hJ)
    · rcases le_or_gt J.hi I.hi with hhi | hhi
      · exact Or.inr ⟨hlo.le, hhi⟩
      · exact absurd ⟨hlo, hhi⟩ (h J hJ I hI)

theorem isPrefixSuffixFamily_iff_subset_prefix_or_suffix {n : ℕ} (C : Set (Interval n)) :
    IsPrefixSuffixFamily C ↔
      ∀ I ∈ C, ∀ J ∈ C, (∀ v, v ∈ J → v ∈ I) → J.lo = I.lo ∨ J.hi = I.hi := by
  rw [isPrefixSuffixFamily_iff_no_strict_containment]
  constructor
  · intro h I hI J hJ hsub
    have hlo : I.lo ≤ J.lo := (hsub J.lo J.lo_mem).1
    have hhi : J.hi ≤ I.hi := (hsub J.hi J.hi_mem).2
    by_contra hne
    push Not at hne
    exact h I hI J hJ ⟨lt_of_le_of_ne hlo (Ne.symm hne.1), lt_of_le_of_ne hhi hne.2⟩
  · intro h I hI J hJ ⟨hlo, hhi⟩
    have hsub : ∀ v, v ∈ J → v ∈ I := fun v hv ↦ ⟨hlo.le.trans hv.1, hv.2.trans hhi.le⟩
    rcases h I hI J hJ hsub with heq | heq
    · exact ne_of_lt hlo heq.symm
    · exact ne_of_lt hhi heq

namespace IsPrefixSuffixFamily

variable {n : ℕ} {C : Set (Interval n)}

/-- On a prefix/suffix family, `I ↦ m_I + M_I` is injective. -/
theorem endpointSum_injOn (hC : IsPrefixSuffixFamily C) :
    Set.InjOn Interval.endpointSum C := by
  intro I hI J hJ heq
  rcases hC I hI J hJ with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd heq (ne_of_lt (Interval.endpointSum_strictMono hlt))
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact absurd heq.symm (ne_of_lt (Interval.endpointSum_strictMono hlt))

/-- On a prefix/suffix family, `I < J` iff `m_I + M_I < m_J + M_J`. -/
theorem lt_iff_endpointSum_lt (hC : IsPrefixSuffixFamily C) {I J : Interval n}
    (hI : I ∈ C) (hJ : J ∈ C) :
    I < J ↔ I.endpointSum < J.endpointSum := by
  constructor
  · exact fun h ↦ Interval.endpointSum_strictMono h
  · intro hlt
    rcases hC I hI J hJ with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | h
      · exact absurd hlt (lt_irrefl _)
      · exact h
    · rcases eq_or_lt_of_le hle with rfl | h
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (Interval.endpointSum_strictMono h) (not_lt_of_gt hlt)

/-- A finite prefix/suffix family of intervals whose endpoints all lie in a subset `S ⊆ Fin n`
has size at most `2 * S.card - 1`. -/
theorem card_le_of_subset {F : Finset (Interval n)} {S : Finset (Fin n)}
    (hF : IsPrefixSuffixFamily (F : Set (Interval n)))
    (hsub : ∀ I ∈ F, I.lo ∈ S ∧ I.hi ∈ S) :
    F.card ≤ 2 * S.card - 1 := by
  by_cases hEmpty : F.Nonempty
  · obtain ⟨I₀, hI₀⟩ := hEmpty
    have hSpos : 0 < S.card := Finset.card_pos.2 ⟨I₀.lo, (hsub I₀ hI₀).1⟩
    let k := S.card
    let eS : Fin k ≃o S := S.orderIsoOfFin rfl
    let f : Interval n → ℕ := fun I ↦
      if h : I.lo ∈ S ∧ I.hi ∈ S then
        (eS.symm ⟨I.lo, h.1⟩).val + (eS.symm ⟨I.hi, h.2⟩).val
      else 0
    have hinj : Set.InjOn f F := by
      intro I hI J hJ hfeq
      have hIS := hsub I hI
      have hJS := hsub J hJ
      have hfI : f I = (eS.symm ⟨I.lo, hIS.1⟩).val + (eS.symm ⟨I.hi, hIS.2⟩).val :=
        dite_eq_left hIS
      have hfJ : f J = (eS.symm ⟨J.lo, hJS.1⟩).val + (eS.symm ⟨J.hi, hJS.2⟩).val :=
        dite_eq_left hJS
      rw [hfI, hfJ] at hfeq
      rcases hF I hI J hJ with hle | hle
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · rw [Interval.lt_iff] at hlt
          have h1 : (eS.symm ⟨I.lo, hIS.1⟩).val ≤ (eS.symm ⟨J.lo, hJS.1⟩).val :=
            eS.symm.monotone hlt.1
          have h2 : (eS.symm ⟨I.hi, hIS.2⟩).val ≤ (eS.symm ⟨J.hi, hJS.2⟩).val :=
            eS.symm.monotone hlt.2.1
          rcases hlt.2.2 with hs | hs
          · have : (eS.symm ⟨I.lo, hIS.1⟩).val < (eS.symm ⟨J.lo, hJS.1⟩).val :=
              eS.symm.strictMono hs
            omega
          · have : (eS.symm ⟨I.hi, hIS.2⟩).val < (eS.symm ⟨J.hi, hJS.2⟩).val :=
              eS.symm.strictMono hs
            omega
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · rw [Interval.lt_iff] at hlt
          have h1 : (eS.symm ⟨J.lo, hJS.1⟩).val ≤ (eS.symm ⟨I.lo, hIS.1⟩).val :=
            eS.symm.monotone hlt.1
          have h2 : (eS.symm ⟨J.hi, hJS.2⟩).val ≤ (eS.symm ⟨I.hi, hIS.2⟩).val :=
            eS.symm.monotone hlt.2.1
          rcases hlt.2.2 with hs | hs
          · have : (eS.symm ⟨J.lo, hJS.1⟩).val < (eS.symm ⟨I.lo, hIS.1⟩).val :=
              eS.symm.strictMono hs
            omega
          · have : (eS.symm ⟨J.hi, hJS.2⟩).val < (eS.symm ⟨I.hi, hIS.2⟩).val :=
              eS.symm.strictMono hs
            omega
    have himg : F.image f ⊆ Finset.range (2 * k - 1) := by
      intro x hx
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hx
      have hIS := hsub I hI
      rw [Finset.mem_range]
      dsimp only [f]
      rw [dite_eq_left hIS]
      have h1 := (eS.symm ⟨I.lo, hIS.1⟩).isLt
      have h2 := (eS.symm ⟨I.hi, hIS.2⟩).isLt
      omega
    calc
      F.card = (F.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 * k - 1)).card := Finset.card_le_card himg
      _ = 2 * S.card - 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.1 hEmpty, Finset.card_empty]
    exact Nat.zero_le _

/-- Every prefix/suffix family of intervals over `Fin n` has at most `2 * n - 1` elements. -/
theorem card_le {F : Finset (Interval n)} (hF : IsPrefixSuffixFamily (F : Set (Interval n))) :
    F.card ≤ 2 * n - 1 := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    hF.card_le_of_subset (S := Finset.univ) fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩

end IsPrefixSuffixFamily

/-! ### Path coherence and interval transitions on finite WNFAs -/

/-- Set of all intervals reachable from `A.start` by some string. -/
def Automaton.reachableIntervals {n : ℕ} {α : Type v} (A : Automaton (Fin n) α) :
    Set (Interval n) :=
  {I | ∃ w : List α, I.toSet = A.reachSet w}

theorem Automaton.mem_reachableIntervals_iff {n : ℕ} {α : Type v} (A : Automaton (Fin n) α)
    (I : Interval n) : I ∈ A.reachableIntervals ↔ ∃ w : List α, I.toSet = A.reachSet w :=
  Iff.rfl

section WheelerTheory

variable {n : ℕ} {α : Type v} [LinearOrder α]

/-- Step-1 path coherence: the vertices reached from an interval `I` along edges labelled `a`
form a closed interval whenever nonempty. -/
theorem stepSet_isInterval {A : Automaton (Fin n) α} (hW : A.IsWheeler)
    (I : Interval n) (a : α) (hne : (A.stepSet I.toSet a).Nonempty) :
    ∃ J : Interval n, J.toSet = A.stepSet I.toSet a := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∈ A.stepSet I.toSet a
  have hSne : S.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
  let lo := S.min' hSne
  let hi := S.max' hSne
  have hle : lo ≤ hi := Finset.min'_le S hi (Finset.max'_mem S hSne)
  refine ⟨⟨lo, hi, hle⟩, ?_⟩
  ext x
  simp only [Interval.toSet, Set.mem_ofPred_eq, Interval.mem_iff]
  constructor
  · rintro ⟨hxlo, hxhi⟩
    by_cases h1 : x = lo
    · exact h1 ▸ (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
    by_cases h2 : x = hi
    · exact h2 ▸ (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
    have hlt1 : lo < x := lt_of_le_of_ne hxlo (Ne.symm h1)
    have hlt2 : x < hi := lt_of_le_of_ne hxhi h2
    have hlo_mem : lo ∈ A.stepSet I.toSet a := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
    have hhi_mem : hi ∈ A.stepSet I.toSet a := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
    obtain ⟨u₁, hu₁I, he₁⟩ := hlo_mem
    obtain ⟨u₂, hu₂I, he₂⟩ := hhi_mem
    have hx_in : A.HasInEdge x := by
      by_contra hno
      exact absurd (hW.sources_first x lo hno ⟨u₁, a, he₁⟩) (not_lt_of_gt hlt1)
    obtain ⟨ux, c, hex⟩ := hx_in
    have hc : c = a := by
      rcases lt_trichotomy c a with hca | rfl | hac
      · exact absurd (hW.w1 ux x c u₁ lo a hex he₁ hca) (not_lt_of_gt hlt1)
      · rfl
      · exact absurd (hW.w1 u₂ hi a ux x c he₂ hex hac) (not_lt_of_gt hlt2)
    subst hc
    have hu₁_le : u₁ ≤ ux := by
      by_contra hlt
      push Not at hlt
      exact absurd (hW.w2 ux x u₁ lo c hex he₁ hlt) (not_le_of_gt hlt1)
    have hux_le : ux ≤ u₂ := by
      by_contra hlt
      push Not at hlt
      exact absurd (hW.w2 u₂ hi ux x c he₂ hex hlt) (not_le_of_gt hlt2)
    exact ⟨ux, ⟨hu₁I.1.trans hu₁_le, hux_le.trans hu₂I.2⟩, hex⟩
  · intro hx
    have hxS : x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
    exact ⟨Finset.min'_le S x hxS, Finset.le_max' S x hxS⟩

/-- **Path coherence** (Gagie et al., 2017): for any interval `I` and any string `w`, the set of
vertices reachable from `I` by spelling `w` is an interval whenever it is nonempty. -/
theorem path_coherence {A : Automaton (Fin n) α} (hW : A.IsWheeler)
    (I : Interval n) (w : List α) (hne : (A.reachFrom I.toSet w).Nonempty) :
    ∃ J : Interval n, J.toSet = A.reachFrom I.toSet w := by
  induction w generalizing I with
  | nil => exact ⟨I, rfl⟩
  | cons a w ih =>
    have hstep_ne : (A.stepSet I.toSet a).Nonempty := by
      obtain ⟨v, hv⟩ := hne
      rw [Automaton.reachFrom, Automaton.mem_reachFrom_iff_mtr] at hv
      obtain ⟨u, hu, _⟩ := hv
      exact ⟨u, hu⟩
    obtain ⟨K, hK⟩ := stepSet_isInterval hW I a hstep_ne
    rw [Automaton.reachFrom, ← hK] at hne ⊢
    exact ih K hne

/-- Reachable sets from `A.start` are intervals whenever nonempty. -/
theorem reachSet_isInterval {A : Automaton (Fin n) α} (hW : A.IsWheeler)
    (w : List α) (hne : (A.reachSet w).Nonempty) :
    ∃ J : Interval n, J.toSet = A.reachSet w := by
  have hstart : (Interval.singleton A.start).toSet = {A.start} := Interval.toSet_singleton A.start
  rw [Automaton.reachSet, ← hstart] at hne ⊢
  exact path_coherence hW (Interval.singleton A.start) w hne

/-- Monotonicity of interval transitions under dominance order: if `I ≤ J` and both transition
intervals under label `a` exist, then `I' ≤ J'`. -/
theorem stepInterval_mono {A : Automaton (Fin n) α} (hW : A.IsWheeler)
    {I J I' J' : Interval n} {a : α}
    (hIJ : I ≤ J) (hI' : I'.toSet = A.stepSet I.toSet a) (hJ' : J'.toSet = A.stepSet J.toSet a) :
    I' ≤ J' := by
  constructor
  · have hJlo : J'.lo ∈ A.stepSet J.toSet a := hJ' ▸ J'.lo_mem
    obtain ⟨y, hyJ, hey⟩ := hJlo
    by_cases hyI : y ∈ I
    · have : J'.lo ∈ I'.toSet := hI' ▸ ⟨y, hyI, hey⟩
      exact this.1
    · have hIhi_lt : I.hi < y := by
        simp only [Interval.mem_iff, not_and_or, not_le] at hyI
        rcases hyI with h | h
        · exact absurd (hIJ.1.trans hyJ.1) (not_le_of_gt h)
        · exact h
      have hIlo : I'.lo ∈ A.stepSet I.toSet a := hI' ▸ I'.lo_mem
      obtain ⟨x, hxI, hex⟩ := hIlo
      exact hW.w2 x I'.lo y J'.lo a hex hey (lt_of_le_of_lt hxI.2 hIhi_lt)
  · have hIhi : I'.hi ∈ A.stepSet I.toSet a := hI' ▸ I'.hi_mem
    obtain ⟨x, hxI, hex⟩ := hIhi
    by_cases hxJ : x ∈ J
    · have : I'.hi ∈ J'.toSet := hJ' ▸ ⟨x, hxJ, hex⟩
      exact this.2
    · have hx_lt_Jlo : x < J.lo := by
        simp only [Interval.mem_iff, not_and_or, not_le] at hxJ
        rcases hxJ with h | h
        · exact h
        · exact absurd (hxI.2.trans hIJ.2) (not_le_of_gt h)
      have hJhi : J'.hi ∈ A.stepSet J.toSet a := hJ' ▸ J'.hi_mem
      obtain ⟨y, hyJ, hey⟩ := hJhi
      exact hW.w2 x I'.hi y J'.hi a hex hey (lt_of_lt_of_le hx_lt_Jlo hyJ.1)

/-- Multi-step monotonicity of interval transitions along any word `w`. -/
theorem reachInterval_mono {A : Automaton (Fin n) α} (hW : A.IsWheeler)
    (w : List α) {I J I' J' : Interval n}
    (hIJ : I ≤ J)
    (hI' : I'.toSet = A.reachFrom I.toSet w)
    (hJ' : J'.toSet = A.reachFrom J.toSet w) :
    I' ≤ J' := by
  induction w generalizing I J with
  | nil =>
    have h1 : I' = I := Interval.toSet_injective hI'
    have h2 : J' = J := Interval.toSet_injective hJ'
    exact h1 ▸ h2 ▸ hIJ
  | cons a w ih =>
    have hIne : (A.stepSet I.toSet a).Nonempty := by
      have : I'.lo ∈ A.reachFrom (A.stepSet I.toSet a) w := hI' ▸ I'.lo_mem
      rw [Automaton.mem_reachFrom_iff_mtr] at this
      obtain ⟨u, hu, _⟩ := this
      exact ⟨u, hu⟩
    have hJne : (A.stepSet J.toSet a).Nonempty := by
      have : J'.lo ∈ A.reachFrom (A.stepSet J.toSet a) w := hJ' ▸ J'.lo_mem
      rw [Automaton.mem_reachFrom_iff_mtr] at this
      obtain ⟨u, hu, _⟩ := this
      exact ⟨u, hu⟩
    obtain ⟨K₁, hK₁⟩ := stepSet_isInterval hW I a hIne
    obtain ⟨K₂, hK₂⟩ := stepSet_isInterval hW J a hJne
    have hK : K₁ ≤ K₂ := stepInterval_mono hW hIJ hK₁ hK₂
    rw [Automaton.reachFrom, ← hK₁] at hI'
    rw [Automaton.reachFrom, ← hK₂] at hJ'
    exact ih hK hI' hJ'

/-- Every pair of reachable intervals in a WNFA is comparable in dominance order: `V^D` is a
prefix/suffix family of intervals over `Fin n` (Alanko et al., 2020/2021). -/
theorem reachableIntervals_isPrefixSuffix {A : Automaton (Fin n) α} (hA : A.IsWheelerNFA) :
    IsPrefixSuffixFamily A.reachableIntervals := by
  obtain ⟨hW, hstart⟩ := hA
  intro I hI J hJ
  obtain ⟨w₁, hw₁⟩ := hI
  obtain ⟨w₂, hw₂⟩ := hJ
  suffices ∀ (k : ℕ) (u v : List α) (IU IV : Interval n),
      u.length + v.length = k →
      IU.toSet = A.reachSet u → IV.toSet = A.reachSet v → IU ≤ IV ∨ IV ≤ IU from
    this (w₁.length + w₂.length) w₁ w₂ I J rfl hw₁ hw₂
  intro k u v IU IV hlen hIU hIV
  have hsplit : ∀ (m : ℕ) (u v : List α), u.length + v.length = m →
      (∃ δ, v = δ ++ u) ∨ (∃ δ, u = δ ++ v) ∨
      ∃ p q γ a b, a ≠ b ∧ u = p ++ [a] ++ γ ∧ v = q ++ [b] ++ γ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u v hm
      cases u using List.reverseRecOn with
      | nil => exact Or.inl ⟨v, by simp⟩
      | append_singleton u' a =>
        cases v using List.reverseRecOn with
        | nil => exact Or.inr (Or.inl ⟨u' ++ [a], by simp⟩)
        | append_singleton v' b =>
          by_cases hab : a = b
          · subst hab
            have hlt : u'.length + v'.length < m := by simp at hm; omega
            rcases ih (u'.length + v'.length) hlt u' v' rfl with
              ⟨δ, rfl⟩ | ⟨δ, rfl⟩ | ⟨p, q, γ, c, d, hcd, hu', hv'⟩
            · exact Or.inl ⟨δ, by simp [List.append_assoc]⟩
            · exact Or.inr (Or.inl ⟨δ, by simp [List.append_assoc]⟩)
            · refine Or.inr (Or.inr ⟨p, q, γ ++ [a], c, d, hcd, ?_, ?_⟩) <;>
                simp [hu', hv', List.append_assoc]
          · exact Or.inr (Or.inr ⟨u', v', [], a, b, hab, by simp, by simp⟩)
  rcases hsplit k u v hlen with ⟨δ, rfl⟩ | ⟨δ, rfl⟩ | ⟨p, q, γ, a, b, hab, rfl, rfl⟩
  · by_cases hδ : δ = []
    · subst hδ
      simp only [List.nil_append] at hIV
      exact Or.inl (Interval.toSet_injective (hIU.trans hIV.symm)).le
    · have hne : (A.reachSet δ).Nonempty := by
        have : IV.lo ∈ A.reachFrom (A.reachSet δ) u := by
          rw [← Automaton.reachSet_append]; exact hIV ▸ IV.lo_mem
        rw [Automaton.mem_reachFrom_iff_mtr] at this
        obtain ⟨x, hx, _⟩ := this
        exact ⟨x, hx⟩
      obtain ⟨K, hK⟩ := reachSet_isInterval hW δ hne
      have hsK : Interval.singleton A.start ≤ K := by
        have hlo : A.start < K.lo :=
          hW.sources_first A.start K.lo hstart
            (A.hasInEdge_of_mem_reachSet_ne_nil hδ (hK ▸ K.lo_mem))
        exact ⟨hlo.le, hlo.le.trans K.le⟩
      have hIU' : IU.toSet = A.reachFrom (Interval.singleton A.start).toSet u := by
        rw [Interval.toSet_singleton]; exact hIU
      have hIV' : IV.toSet = A.reachFrom K.toSet u := by
        rw [hK, ← Automaton.reachSet_append]; exact hIV
      exact Or.inl (reachInterval_mono hW u hsK hIU' hIV')
  · by_cases hδ : δ = []
    · subst hδ
      simp only [List.nil_append] at hIU
      exact Or.inr (Interval.toSet_injective (hIV.trans hIU.symm)).le
    · have hne : (A.reachSet δ).Nonempty := by
        have : IU.lo ∈ A.reachFrom (A.reachSet δ) v := by
          rw [← Automaton.reachSet_append]; exact hIU ▸ IU.lo_mem
        rw [Automaton.mem_reachFrom_iff_mtr] at this
        obtain ⟨x, hx, _⟩ := this
        exact ⟨x, hx⟩
      obtain ⟨K, hK⟩ := reachSet_isInterval hW δ hne
      have hsK : Interval.singleton A.start ≤ K := by
        have hlo : A.start < K.lo :=
          hW.sources_first A.start K.lo hstart
            (A.hasInEdge_of_mem_reachSet_ne_nil hδ (hK ▸ K.lo_mem))
        exact ⟨hlo.le, hlo.le.trans K.le⟩
      have hIV' : IV.toSet = A.reachFrom (Interval.singleton A.start).toSet v := by
        rw [Interval.toSet_singleton]; exact hIV
      have hIU' : IU.toSet = A.reachFrom K.toSet v := by
        rw [hK, ← Automaton.reachSet_append]; exact hIU
      exact Or.inr (reachInterval_mono hW v hsK hIV' hIU')
  · have hneA : (A.reachSet (p ++ [a])).Nonempty := by
      have : IU.lo ∈ A.reachFrom (A.reachSet (p ++ [a])) γ := by
        rw [← Automaton.reachSet_append]; exact hIU ▸ IU.lo_mem
      rw [Automaton.mem_reachFrom_iff_mtr] at this
      obtain ⟨x, hx, _⟩ := this
      exact ⟨x, hx⟩
    have hneB : (A.reachSet (q ++ [b])).Nonempty := by
      have : IV.lo ∈ A.reachFrom (A.reachSet (q ++ [b])) γ := by
        rw [← Automaton.reachSet_append]; exact hIV ▸ IV.lo_mem
      rw [Automaton.mem_reachFrom_iff_mtr] at this
      obtain ⟨x, hx, _⟩ := this
      exact ⟨x, hx⟩
    obtain ⟨KA, hKA⟩ := reachSet_isInterval hW (p ++ [a]) hneA
    obtain ⟨KB, hKB⟩ := reachSet_isInterval hW (q ++ [b]) hneB
    have hIU' : IU.toSet = A.reachFrom KA.toSet γ := by
      rw [hKA, ← Automaton.reachSet_append]; exact hIU
    have hIV' : IV.toSet = A.reachFrom KB.toSet γ := by
      rw [hKB, ← Automaton.reachSet_append]; exact hIV
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hK : KA ≤ KB := by
        have hhiA : KA.hi ∈ A.stepSet (A.reachSet p) a := by
          rw [← Automaton.reachSet_snoc, ← hKA]; exact KA.hi_mem
        have hloB : KB.lo ∈ A.stepSet (A.reachSet q) b := by
          rw [← Automaton.reachSet_snoc, ← hKB]; exact KB.lo_mem
        obtain ⟨u₁, _, he₁⟩ := hhiA
        obtain ⟨u₂, _, he₂⟩ := hloB
        have hsep : KA.hi < KB.lo := hW.w1 u₁ KA.hi a u₂ KB.lo b he₁ he₂ hlt
        exact ⟨KA.le.trans hsep.le, hsep.le.trans KB.le⟩
      exact Or.inl (reachInterval_mono hW γ hK hIU' hIV')
    · have hK : KB ≤ KA := by
        have hhiB : KB.hi ∈ A.stepSet (A.reachSet q) b := by
          rw [← Automaton.reachSet_snoc, ← hKB]; exact KB.hi_mem
        have hloA : KA.lo ∈ A.stepSet (A.reachSet p) a := by
          rw [← Automaton.reachSet_snoc, ← hKA]; exact KA.lo_mem
        obtain ⟨u₁, _, he₁⟩ := hhiB
        obtain ⟨u₂, _, he₂⟩ := hloA
        have hsep : KB.hi < KA.lo := hW.w1 u₁ KB.hi b u₂ KA.lo a he₁ he₂ hgt
        exact ⟨KB.le.trans hsep.le, hsep.le.trans KA.le⟩
      exact Or.inr (reachInterval_mono hW γ hK hIV' hIU')

/-! ### Wheeler determinization `D` -/

end WheelerTheory

section WheelerDet

variable {n : ℕ} {α : Type v}

/-- The vertex type of the Wheeler determinization of `A`: reachable intervals `I_w`. -/
abbrev DetState (A : Automaton (Fin n) α) :=
  {I : Interval n // I ∈ A.reachableIntervals}

/-- Linear order on `DetState A` induced by interval dominance (equivalently endpoint sum). -/
@[instance_reducible]
noncomputable def detStateLinearOrder [LinearOrder α] {A : Automaton (Fin n) α}
    (hA : A.IsWheelerNFA) : LinearOrder (DetState A) := by
  classical
  exact
    { (inferInstance : PartialOrder (DetState A)) with
      le_total := fun I J ↦ reachableIntervals_isPrefixSuffix hA I.1 I.2 J.1 J.2
      toDecidableLE := inferInstance
      toDecidableEq := inferInstance
      toDecidableLT := inferInstance }

/-- The Wheeler determinization `D` of a finite WNFA `A` (Alanko et al., 2020/2021):
states are reachable nonempty intervals `I_w`, transitions `(I, J, a)` satisfy `J = δ(I, a)`,
start state is `[s, s]`, and final states are intervals intersecting `A.accept`. -/
noncomputable def wheelerDet [Fintype α] (A : Automaton (Fin n) α) :
    Automaton (DetState A) α := by
  classical
  exact
    { edges := Finset.univ.filter fun e : DetState A × DetState A × α ↦
        e.2.1.1.toSet = A.stepSet e.1.1.toSet e.2.2
      start := ⟨Interval.singleton A.start, ⟨[], Interval.toSet_singleton A.start⟩⟩
      accept := Finset.univ.filter fun I : DetState A ↦ ∃ v ∈ I.1, v ∈ A.accept }

theorem mem_wheelerDet_edges [Fintype α] (A : Automaton (Fin n) α)
    (I J : DetState A) (a : α) :
    (I, J, a) ∈ (wheelerDet A).edges ↔ J.1.toSet = A.stepSet I.1.toSet a := by
  classical
  simp [wheelerDet]

theorem wheelerDet_start [Fintype α] (A : Automaton (Fin n) α) :
    ((wheelerDet A).start).1 = Interval.singleton A.start := by
  classical
  simp [wheelerDet]

theorem mem_wheelerDet_accept [Fintype α] (A : Automaton (Fin n) α) (I : DetState A) :
    I ∈ (wheelerDet A).accept ↔ ∃ v ∈ I.1, v ∈ A.accept := by
  classical
  simp [wheelerDet]

/-- The Wheeler determinization `D` is deterministic. -/
theorem wheelerDet_isDeterministic [Fintype α] (A : Automaton (Fin n) α) :
    (wheelerDet A).IsDeterministic := by
  intro I J₁ J₂ a h₁ h₂
  rw [mem_wheelerDet_edges] at h₁ h₂
  exact Subtype.ext (Interval.toSet_injective (h₁.trans h₂.symm))

/-- Multistep transitions in `wheelerDet A` track `A.reachSet` exactly. -/
theorem wheelerDet_mtr_iff [LinearOrder α] [Fintype α] {A : Automaton (Fin n) α}
    (hW : A.IsWheeler) (w : List α) (I : DetState A) :
    (wheelerDet A).toCslibNA.MTr (wheelerDet A).start w I ↔ I.1.toSet = A.reachSet w := by
  induction w using List.reverseRecOn generalizing I with
  | nil =>
    simp only [Cslib.LTS.MTr.nil_iff, Automaton.reachSet, Automaton.reachFrom]
    constructor
    · rintro rfl
      rw [wheelerDet_start]
      exact Interval.toSet_singleton A.start
    · intro h
      refine Subtype.ext (Interval.toSet_injective ?_)
      rw [wheelerDet_start]
      exact (Interval.toSet_singleton A.start).trans h.symm
  | append_singleton w a ih =>
    constructor
    · intro hmtr
      rw [Cslib.LTS.MTr.append_iff] at hmtr
      obtain ⟨J, hJ, hstep⟩ := hmtr
      have hJeq : J.1.toSet = A.reachSet w := (ih J).1 hJ
      rw [Cslib.LTS.MTr.cons_iff] at hstep
      obtain ⟨K, hJK, hKI⟩ := hstep
      rw [Cslib.LTS.MTr.nil_iff] at hKI
      subst hKI
      rw [Automaton.toCslibNA_tr, mem_wheelerDet_edges] at hJK
      rw [Automaton.reachSet_snoc, ← hJeq]
      exact hJK
    · intro hI
      have hne : (A.reachSet w).Nonempty := by
        have hlo : I.1.lo ∈ A.stepSet (A.reachSet w) a := by
          rw [← Automaton.reachSet_snoc, ← hI]; exact I.1.lo_mem
        obtain ⟨u, hu, _⟩ := hlo
        exact ⟨u, hu⟩
      obtain ⟨J, hJ⟩ := reachSet_isInterval hW w hne
      let Js : DetState A := ⟨J, ⟨w, hJ⟩⟩
      have hmtrJ : (wheelerDet A).toCslibNA.MTr (wheelerDet A).start w Js := (ih Js).2 hJ
      have hedge : (Js, I, a) ∈ (wheelerDet A).edges := by
        rw [mem_wheelerDet_edges, hJ, ← Automaton.reachSet_snoc]
        exact hI
      exact Cslib.LTS.MTr.stepR _ hmtrJ hedge

/-- Language equivalence: `L(D) = L(A)`. -/
theorem wheelerDet_language [LinearOrder α] [Fintype α] {A : Automaton (Fin n) α}
    (hW : A.IsWheeler) : (wheelerDet A).language = A.language := by
  ext w
  rw [Automaton.mem_language_iff, Automaton.mem_language_iff]
  simp only [Automaton.mem_reachSet_iff_mtr, wheelerDet_mtr_iff hW, mem_wheelerDet_accept]
  constructor
  · rintro ⟨I, hI, v, hvI, hvF⟩
    exact ⟨v, (Automaton.mem_reachSet_iff_mtr A w v).1 (hI ▸ hvI), hvF⟩
  · rintro ⟨v, hv, hvF⟩
    have hv' : v ∈ A.reachSet w := (Automaton.mem_reachSet_iff_mtr A w v).2 hv
    obtain ⟨I, hI⟩ := reachSet_isInterval hW w ⟨v, hv'⟩
    have hvI : v ∈ I := by
      change v ∈ I.toSet
      rw [hI]
      exact hv'
    exact ⟨⟨I, ⟨w, hI⟩⟩, hI, v, hvI, hvF⟩

/-- Under co-accessibility (every reachable vertex can reach an accepting state), `V^D` equals
`{I_w | w ∈ Pref(L(A))}` verbatim (matching Section 2 of `arXiv:2607.01007`). -/
theorem reachableIntervals_eq_prefLanguage (A : Automaton (Fin n) α)
    (hcoacc : ∀ w v, v ∈ A.reachSet w → ∃ suf f, f ∈ A.accept ∧ A.toCslibNA.MTr v suf f) :
    A.reachableIntervals =
      {I | ∃ w ∈ Automaton.prefLanguage A.language, I.toSet = A.reachSet w} := by
  ext I
  constructor
  · rintro ⟨w, hw⟩
    have hlo : I.lo ∈ A.reachSet w := hw ▸ I.lo_mem
    obtain ⟨suf, f, hf, hmtr⟩ := hcoacc w I.lo hlo
    refine ⟨w, ⟨suf, ?_⟩, hw⟩
    rw [Automaton.mem_language_iff]
    refine ⟨f, ?_, hf⟩
    rw [Automaton.reachSet_append, Automaton.mem_reachFrom_iff_mtr]
    exact ⟨I.lo, hlo, hmtr⟩
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩

/-- The Wheeler determinization `D` is a deterministic Wheeler automaton under the interval
dominance linear order. -/
theorem wheelerDet_isWheelerDFA [LinearOrder α] [Fintype α] {A : Automaton (Fin n) α}
    (hA : A.IsWheelerNFA) :
    @Automaton.IsWheelerDFA (DetState A) α (detStateLinearOrder hA) _ (wheelerDet A) := by
  let _ : LinearOrder (DetState A) := detStateLinearOrder hA
  refine ⟨⟨?_, ?_, ?_⟩, wheelerDet_isDeterministic A⟩
  · intro I₁ J₁ a₁ I₂ J₂ a₂ h₁ h₂ hlt
    rw [mem_wheelerDet_edges] at h₁ h₂
    have hhi₁ : J₁.1.hi ∈ A.stepSet I₁.1.toSet a₁ := h₁ ▸ J₁.1.hi_mem
    have hlo₂ : J₂.1.lo ∈ A.stepSet I₂.1.toSet a₂ := h₂ ▸ J₂.1.lo_mem
    obtain ⟨u₁, _, he₁⟩ := hhi₁
    obtain ⟨u₂, _, he₂⟩ := hlo₂
    have hsep : J₁.1.hi < J₂.1.lo := hA.1.w1 u₁ J₁.1.hi a₁ u₂ J₂.1.lo a₂ he₁ he₂ hlt
    change J₁.1 < J₂.1
    rw [Interval.lt_iff]
    exact ⟨J₁.1.le.trans hsep.le, hsep.le.trans J₂.1.le, Or.inl (lt_of_le_of_lt J₁.1.le hsep)⟩
  · intro I₁ J₁ I₂ J₂ a h₁ h₂ hlt
    rw [mem_wheelerDet_edges] at h₁ h₂
    have hle : I₁.1 ≤ I₂.1 := hlt.le
    exact stepInterval_mono hA.1 hle h₁ h₂
  · intro I J hIno hJhas
    obtain ⟨K, a, hKJ⟩ := hJhas
    rw [mem_wheelerDet_edges] at hKJ
    have hIeq : I = (wheelerDet A).start := by
      obtain ⟨w, hw⟩ := I.2
      cases w using List.reverseRecOn with
      | nil =>
        refine Subtype.ext (Interval.toSet_injective ?_)
        rw [wheelerDet_start]
        exact hw.trans (Interval.toSet_singleton A.start).symm
      | append_singleton w' c =>
        have hne : (A.reachSet w').Nonempty := by
          have hlo : I.1.lo ∈ A.stepSet (A.reachSet w') c := by
            rw [← Automaton.reachSet_snoc, ← hw]; exact I.1.lo_mem
          obtain ⟨u, hu, _⟩ := hlo
          exact ⟨u, hu⟩
        obtain ⟨P, hP⟩ := reachSet_isInterval hA.1 w' hne
        have : (wheelerDet A).HasInEdge I :=
          ⟨⟨P, ⟨w', hP⟩⟩, c, (mem_wheelerDet_edges A _ _ _).2 (by
            rw [hP, ← Automaton.reachSet_snoc]; exact hw)⟩
        exact absurd this hIno
    subst hIeq
    have hJlo : J.1.lo ∈ A.stepSet K.1.toSet a := hKJ ▸ J.1.lo_mem
    obtain ⟨u, _, he⟩ := hJlo
    have hlt : A.start < J.1.lo := hA.1.sources_first A.start J.1.lo hA.2 ⟨u, a, he⟩
    change ((wheelerDet A).start).1 < J.1
    rw [wheelerDet_start, Interval.lt_iff]
    exact ⟨hlt.le, hlt.le.trans J.1.le, Or.inl hlt⟩

/-- Number of vertices `n_D` of the Wheeler determinization of `A`. -/
noncomputable def detNumVertices (A : Automaton (Fin n) α) : ℕ :=
  A.reachableIntervals.ncard

theorem detNumVertices_eq (A : Automaton (Fin n) α) :
    detNumVertices A = A.reachableIntervals.ncard := by
  unfold detNumVertices; rfl

/-- Total size `|D| = n_D + m_D` of the Wheeler determinization of `A`. -/
noncomputable def detSize [Fintype α] (A : Automaton (Fin n) α) : ℕ :=
  detNumVertices A + (wheelerDet A).numEdges

theorem detSize_eq [Fintype α] (A : Automaton (Fin n) α) :
    detSize A = detNumVertices A + (wheelerDet A).numEdges := by
  unfold detSize; rfl

/-- Vertex-count upper bound (Alanko et al., 2020/2021; `main.tex:149`):
`n_D ≤ 2 * n_A - 1 - σ_used`, where `σ_used` is the number of used alphabet symbols. -/
theorem wheelerDet_card_vertices_le [LinearOrder α] {A : Automaton (Fin n) α}
    (hA : A.IsWheelerNFA) :
    detNumVertices A ≤ 2 * A.numVertices - 1 - A.usedAlphabet.card := by
  classical
  let V_all : Finset (Interval n) := Finset.univ.filter fun I ↦ I ∈ A.reachableIntervals
  have hcardD : detNumVertices A = V_all.card := by
    have hcoe : (V_all : Set (Interval n)) = A.reachableIntervals := by
      ext I
      simp [V_all]
    rw [detNumVertices, ← hcoe, Set.ncard_coe_finset]
  let startI : Interval n := Interval.singleton A.start
  let V_a (a : α) : Finset (Fin n) :=
    (A.edges.filter fun e ↦ e.2.2 = a).image fun e ↦ e.2.1
  let D_a (a : α) : Finset (Interval n) :=
    V_all.filter fun I ↦ I.lo ∈ V_a a ∧ I.hi ∈ V_a a
  have hcover : V_all ⊆ insert startI (A.usedAlphabet.biUnion D_a) := by
    intro I hI
    have hIr : I ∈ A.reachableIntervals := (Finset.mem_filter.1 hI).2
    obtain ⟨w, hw⟩ := hIr
    cases w using List.reverseRecOn with
    | nil =>
      have : I = startI :=
        Interval.toSet_injective (hw.trans (Interval.toSet_singleton A.start).symm)
      rw [this]
      exact Finset.mem_insert_self _ _
    | append_singleton w' a =>
      have hlo : I.lo ∈ A.stepSet (A.reachSet w') a := by
        rw [← Automaton.reachSet_snoc, ← hw]; exact I.lo_mem
      have hhi : I.hi ∈ A.stepSet (A.reachSet w') a := by
        rw [← Automaton.reachSet_snoc, ← hw]; exact I.hi_mem
      obtain ⟨u₁, _, he₁⟩ := hlo
      obtain ⟨u₂, _, he₂⟩ := hhi
      have ha_used : a ∈ A.usedAlphabet := Finset.mem_image.2 ⟨(u₁, I.lo, a), he₁, rfl⟩
      have hlo_Va : I.lo ∈ V_a a := Finset.mem_image.2
        ⟨(u₁, I.lo, a), Finset.mem_filter.2 ⟨he₁, rfl⟩, rfl⟩
      have hhi_Va : I.hi ∈ V_a a := Finset.mem_image.2
        ⟨(u₂, I.hi, a), Finset.mem_filter.2 ⟨he₂, rfl⟩, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨a, ha_used, Finset.mem_filter.2 ⟨hI, hlo_Va, hhi_Va⟩⟩)
  have hVa_pos : ∀ a ∈ A.usedAlphabet, 1 ≤ (V_a a).card := by
    intro a ha
    obtain ⟨⟨u, v, c⟩, he, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.card_pos.2 ⟨v, Finset.mem_image.2 ⟨(u, v, c), Finset.mem_filter.2 ⟨he, rfl⟩, rfl⟩⟩
  have hDa_bound : ∀ a ∈ A.usedAlphabet, (D_a a).card ≤ 2 * (V_a a).card - 1 := by
    intro a _
    have hps : IsPrefixSuffixFamily ((D_a a : Finset (Interval n)) : Set (Interval n)) := by
      intro I hI J hJ
      have hI' : I ∈ A.reachableIntervals := (Finset.mem_filter.1 (Finset.mem_filter.1 hI).1).2
      have hJ' : J ∈ A.reachableIntervals := (Finset.mem_filter.1 (Finset.mem_filter.1 hJ).1).2
      exact reachableIntervals_isPrefixSuffix hA I hI' J hJ'
    exact hps.card_le_of_subset fun I hI ↦ (Finset.mem_filter.1 hI).2
  have hVa_sum : (∑ a ∈ A.usedAlphabet, (V_a a).card) ≤ n - 1 := by
    have hdisj : Set.PairwiseDisjoint (A.usedAlphabet : Set α) V_a := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [V_a, Finset.mem_image, Finset.mem_filter] at hv₁ hv₂
      obtain ⟨⟨u₁, v₁, c₁⟩, ⟨he₁, hc₁⟩, rfl⟩ := hv₁
      obtain ⟨⟨u₂, v₂, c₂⟩, ⟨he₂, hc₂⟩, hvEq⟩ := hv₂
      subst hc₁; subst hc₂; subst hvEq
      exact hne (hA.1.input_consistent he₁ he₂)
    rw [← Finset.card_biUnion hdisj]
    have hsub : A.usedAlphabet.biUnion V_a ⊆ Finset.univ.erase A.start := by
      intro v hv
      obtain ⟨a, _, hvVa⟩ := Finset.mem_biUnion.1 hv
      simp only [V_a, Finset.mem_image, Finset.mem_filter] at hvVa
      obtain ⟨⟨u, v', c⟩, ⟨he, _⟩, rfl⟩ := hvVa
      refine Finset.mem_erase.2 ⟨fun hEq ↦ hA.2 (hEq ▸ ⟨u, c, he⟩), Finset.mem_univ _⟩
    calc
      (A.usedAlphabet.biUnion V_a).card ≤ (Finset.univ.erase A.start).card :=
        Finset.card_le_card hsub
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have hsum_le :
      (∑ a ∈ A.usedAlphabet, (D_a a).card) + A.usedAlphabet.card ≤
        2 * (∑ a ∈ A.usedAlphabet, (V_a a).card) := by
    calc
      (∑ a ∈ A.usedAlphabet, (D_a a).card) + A.usedAlphabet.card
          = ∑ a ∈ A.usedAlphabet, ((D_a a).card + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ a ∈ A.usedAlphabet, (2 * (V_a a).card) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have h1 := hDa_bound a ha
        have h2 := hVa_pos a ha
        omega
      _ = 2 * ∑ a ∈ A.usedAlphabet, (V_a a).card := (Finset.mul_sum ..).symm
  have hVcard : V_all.card ≤ 1 + ∑ a ∈ A.usedAlphabet, (D_a a).card := by
    calc
      V_all.card ≤ (insert startI (A.usedAlphabet.biUnion D_a)).card := Finset.card_le_card hcover
      _ ≤ 1 + (A.usedAlphabet.biUnion D_a).card := by
        have := Finset.card_insert_le startI (A.usedAlphabet.biUnion D_a)
        omega
      _ ≤ 1 + ∑ a ∈ A.usedAlphabet, (D_a a).card :=
        Nat.add_le_add_left Finset.card_biUnion_le 1
  have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos A.start)
  have hnumV : A.numVertices = n := Fintype.card_fin n
  rw [hcardD, hnumV]
  omega

/-- When every symbol in `α` occurs on at least one edge of `A`, `n_D ≤ 2 * n_A - 1 - σ`. -/
theorem wheelerDet_card_vertices_le_full [LinearOrder α] [Fintype α] {A : Automaton (Fin n) α}
    (hA : A.IsWheelerNFA) (hfull : ∀ a : α, ∃ u v, (u, v, a) ∈ A.edges) :
    detNumVertices A ≤ 2 * A.numVertices - 1 - Fintype.card α := by
  classical
  have hused : A.usedAlphabet = Finset.univ := by
    ext a
    simp only [Automaton.usedAlphabet, Finset.mem_image, Finset.mem_univ, iff_true]
    obtain ⟨u, v, he⟩ := hfull a
    exact ⟨(u, v, a), he, rfl⟩
  have hcard : A.usedAlphabet.card = Fintype.card α := by
    rw [hused, Finset.card_univ]
  simpa only [hcard] using wheelerDet_card_vertices_le hA

/-- Size upper bound `|D| = O(n_A * σ)` (`main.tex:210`): explicitly
`detSize A ≤ 2 * n_A * (σ + 2)`. -/
theorem wheelerDet_size_le [LinearOrder α] [Fintype α] {A : Automaton (Fin n) α}
    (hA : A.IsWheelerNFA) :
    detSize A ≤ 2 * A.numVertices * (Fintype.card α + 2) := by
  classical
  let _ : LinearOrder (DetState A) := detStateLinearOrder hA
  let _ : Fintype (DetState A) := Fintype.ofFinite _
  have hWDFA := wheelerDet_isWheelerDFA hA
  have hEdges := Automaton.wheeler_card_edges_le hWDFA.1
  have hcard_eq : (wheelerDet A).numVertices = detNumVertices A := by
    simp only [Automaton.numVertices, detNumVertices]
    rw [Set.ncard_eq_toFinset_card' A.reachableIntervals, Fintype.card_subtype]
    congr 1
    ext x
    simp
  have hV : detNumVertices A ≤ 2 * A.numVertices :=
    (wheelerDet_card_vertices_le hA).trans (by omega)
  rw [hcard_eq] at hEdges
  unfold detSize
  calc
    detNumVertices A + (wheelerDet A).numEdges
        ≤ detNumVertices A + detNumVertices A * (Fintype.card α + 1) :=
      Nat.add_le_add_left hEdges _
    _ = detNumVertices A * (Fintype.card α + 2) := by ring
    _ ≤ 2 * A.numVertices * (Fintype.card α + 2) := Nat.mul_le_mul_right _ hV

/-! ### Appendix B: Final-state prefix-rank characterization -/

/-- Prefix count of accepting vertices in `[0, k)`. -/
def acceptRank (A : Automaton (Fin n) α) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ v ∈ A.accept).card

/-- Appendix B (`main.tex:387–388`): an interval `[lo, hi]` contains an accepting state iff
`rank₁(hi + 1, B_F) - rank₁(lo, B_F) > 0` (i.e. `acceptRank A lo < acceptRank A (hi + 1)`). -/
theorem wheelerDet_final_iff_rank [Fintype α] (A : Automaton (Fin n) α) (I : DetState A) :
    I ∈ (wheelerDet A).accept ↔ acceptRank A I.1.lo.val < acceptRank A (I.1.hi.val + 1) := by
  rw [mem_wheelerDet_accept]
  let S₁ := Finset.univ.filter fun v : Fin n ↦ v.val < I.1.lo.val ∧ v ∈ A.accept
  let S₂ := Finset.univ.filter fun v : Fin n ↦ v.val < I.1.hi.val + 1 ∧ v ∈ A.accept
  have hsub : S₁ ⊆ S₂ := by
    intro v hv
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨lt_of_lt_of_le hv.1 (Nat.le_succ_of_le I.1.le), hv.2⟩
  change (∃ v ∈ I.1, v ∈ A.accept) ↔ S₁.card < S₂.card
  constructor
  · rintro ⟨v, hvI, hvF⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ ?_⟩)
    have hvS₂ : v ∈ S₂ := Finset.mem_filter.2
      ⟨Finset.mem_univ v, Nat.lt_succ_of_le hvI.2, hvF⟩
    have hvS₁ : v ∈ S₁ := heq ▸ hvS₂
    exact not_lt_of_ge hvI.1 (Finset.mem_filter.1 hvS₁).2.1
  · intro hlt
    have hss : S₁ ⊂ S₂ := Finset.ssubset_iff_subset_ne.2
      ⟨hsub, fun heq ↦ lt_irrefl _ (heq ▸ hlt)⟩
    obtain ⟨v, hvS₂, hvNotS₁⟩ := Finset.exists_of_ssubset hss
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hvS₂ hvNotS₁
    refine ⟨v, ⟨?_, Nat.le_of_lt_succ hvS₂.1⟩, hvS₂.2⟩
    by_contra hlt'
    exact hvNotS₁ ⟨not_le.1 hlt', hvS₂.2⟩

/-! ### Rank-space relabelling (`main.tex:158–160`) -/

/-- Under strict W1, comparing edges by `(head, tail)` agrees with the natural label order on
distinct labels, justifying linear-time rank-space relabelling (`main.tex:158–160`). -/
theorem rankSpace_head_lt_of_label_lt [LinearOrder α] {A : Automaton (Fin n) α}
    (hW : A.IsWheeler) {u₁ v₁ u₂ v₂ : Fin n} {a₁ a₂ : α}
    (h₁ : (u₁, v₁, a₁) ∈ A.edges) (h₂ : (u₂, v₂, a₂) ∈ A.edges) :
    a₁ < a₂ → v₁ < v₂ :=
  hW.w1 u₁ v₁ a₁ u₂ v₂ a₂ h₁ h₂

/-- Sorting edges by head vertex groups equal labels contiguously in strictly increasing order
of label (`a₁ ≤ a₂` whenever `v₁ ≤ v₂`). -/
theorem rankSpace_label_le_of_head_le [LinearOrder α] {A : Automaton (Fin n) α}
    (hW : A.IsWheeler) {u₁ v₁ u₂ v₂ : Fin n} {a₁ a₂ : α}
    (h₁ : (u₁, v₁, a₁) ∈ A.edges) (h₂ : (u₂, v₂, a₂) ∈ A.edges)
    (hv : v₁ ≤ v₂) : a₁ ≤ a₂ := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hv (hW.w1 u₂ v₂ a₂ u₁ v₁ a₁ h₂ h₁ hlt)

end WheelerDet

end Papers.arxiv_2607_01007
