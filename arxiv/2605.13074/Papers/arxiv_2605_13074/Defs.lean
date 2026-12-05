module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.List.Chain
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Set.Basic

/-!
# Core Definitions for Directed Graphs, Bidirected Graphs, and Graph Doubling

Core graph-theoretic carriers for `arXiv:2605.13074` ("Computing Ultrabubbles in Linear Time by
Reduction to Weak Superbubbles in the Double Covering Graph", Section 2 *Preliminaries* and the
splitting operation of Section 3).

## Main definitions

* `Papers.«arxiv-2605.13074».Sign`, `Papers.«arxiv-2605.13074».SignedNode`: orientation signs
  `+` / `-` with involution `flip` (`\hat{\alpha}`), and signed nodes `v\alpha`.
* `Papers.«arxiv-2605.13074».DigraphSubgraph`: subgraph `(verts, Adj)` of a `Digraph V`, together
  with induced subgraph `induced`, reverse digraph `reverse`, and arc deletion `deleteArc`.
* `Papers.«arxiv-2605.13074».Digraph.IsWalk`, `Digraph.IsProperCycle`, `Digraph.IsAcyclic`,
  `Digraph.IsTip`: directed walks, proper cycles, acyclicity, and tips on `Digraph V`, paired with
  `Digraph.IsDipath` from `CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity`.
* `Papers.«arxiv-2605.13074».BidirectedGraph`, `Papers.«arxiv-2605.13074».BidirectedSubgraph`:
  bidirected graphs whose edges are unordered pairs `Sym2 (SignedNode V)` of signed nodes,
  sign-alternating walks (`IsWalk`), bidirected paths (`IsPath`), proper cycloids
  (`IsProperCycloid`), and tips (`IsTip`).
* `Papers.«arxiv-2605.13074».BidirectedGraph.double`: the double covering directed graph
  `G' : Digraph (SignedNode V)`.
* `Papers.«arxiv-2605.13074».SplitVertex`, `Papers.«arxiv-2605.13074».BidirectedGraph.splitPair`:
  the node-splitting operation of Section 3 applied to a pair `{u\alpha, v\beta}`.

## Main results

* `Papers.«arxiv-2605.13074».BidirectedGraph.isWalk_iff_double_isWalk` (`lem:connectivity`,
  `main.tex:316-320`): a sequence of signed nodes is a walk in `G` iff it is a walk in `G.double`.
* Walk-to-path shortcutting (`isDipath_singleton`, `isDipath_pair`), walk reversal under
  sign-flipping, and skew-symmetry of `G.double`.
-/

public section

namespace Papers.arxiv_2605_13074

/-! ### Signs and signed nodes -/

/-- Orientation sign `+` or `-` on the incidence of a bidirected edge (`main.tex:294`). -/
inductive Sign : Type
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

instance : Fintype Sign where
  elems := {.pos, .neg}
  complete := fun a => by cases a <;> simp

namespace Sign

/-- Opposite sign `\hat{\alpha}` (`\hat{+} = -`, `\hat{-} = +`, `main.tex:295`). -/
@[expose] def flip : Sign → Sign
  | pos => neg
  | neg => pos

@[simp] theorem flip_pos : pos.flip = neg := rfl

@[simp] theorem flip_neg : neg.flip = pos := rfl

@[simp] theorem flip_flip (α : Sign) : α.flip.flip = α := by
  cases α <;> rfl

theorem flip_ne (α : Sign) : α.flip ≠ α := by
  cases α <;> decide

theorem ne_flip (α : Sign) : α ≠ α.flip :=
  (flip_ne α).symm

theorem flip_injective : Function.Injective flip := fun α β h => by
  have := congrArg flip h
  simpa only [flip_flip] using this

@[simp] theorem flip_inj {α β : Sign} : α.flip = β.flip ↔ α = β :=
  flip_injective.eq_iff

theorem eq_or_eq_flip (α β : Sign) : β = α ∨ β = α.flip := by
  cases α <;> cases β <;> simp

/-- Equivalence with `Fin 2` (`pos ↦ 0`, `neg ↦ 1`). -/
@[expose] def toNat : Sign → ℕ
  | pos => 0
  | neg => 1

@[simp] theorem toNat_pos : Sign.pos.toNat = 0 := rfl

@[simp] theorem toNat_neg : Sign.neg.toNat = 1 := rfl

/-- Decode a parity bit into a `Sign`. -/
@[expose] def ofBit (b : ℕ) : Sign :=
  if b % 2 = 0 then pos else neg

theorem ofBit_of_even {b : ℕ} (h : b % 2 = 0) : ofBit b = pos := by
  simp [ofBit, h]

theorem ofBit_of_odd {b : ℕ} (h : b % 2 ≠ 0) : ofBit b = neg := by
  simp [ofBit, h]

theorem toNat_lt (α : Sign) : α.toNat < 2 := by
  cases α <;> decide

@[simp] theorem ofBit_toNat (α : Sign) : ofBit α.toNat = α := by
  cases α <;> rfl

end Sign

/-- A signed node `v\alpha = (v, \alpha)` (`main.tex:296`). -/
abbrev SignedNode (V : Type*) := V × Sign

namespace SignedNode

variable {V : Type*}

/-- Flip the sign of a signed node: `(v, \alpha) ↦ (v, \hat{\alpha})`. -/
@[expose] def flip (x : SignedNode V) : SignedNode V :=
  (x.1, x.2.flip)

@[simp] theorem flip_fst (x : SignedNode V) : x.flip.1 = x.1 := rfl

@[simp] theorem flip_snd (x : SignedNode V) : x.flip.2 = x.2.flip := rfl

@[simp] theorem flip_mk (v : V) (α : Sign) : flip (v, α) = (v, α.flip) := rfl

@[simp] theorem flip_flip (x : SignedNode V) : x.flip.flip = x := by
  rcases x with ⟨v, α⟩
  simp [flip]

theorem flip_ne (x : SignedNode V) : x.flip ≠ x := by
  intro h
  exact Sign.flip_ne x.2 (congrArg Prod.snd h)

theorem ne_flip (x : SignedNode V) : x ≠ x.flip :=
  (flip_ne x).symm

theorem flip_injective : Function.Injective (flip (V := V)) := fun x y h => by
  have := congrArg flip h
  simpa only [flip_flip] using this

@[simp] theorem flip_inj {x y : SignedNode V} : x.flip = y.flip ↔ x = y :=
  flip_injective.eq_iff

theorem eq_or_eq_flip_of_fst_eq {x y : SignedNode V} (h : x.1 = y.1) :
    y = x ∨ y = x.flip := by
  rcases x with ⟨u, α⟩
  rcases y with ⟨v, β⟩
  dsimp only at h
  subst h
  rcases Sign.eq_or_eq_flip α β with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end SignedNode

/-! ### Directed graph operations, subgraphs, walks, paths, and cycles -/

section DirectedGraphs

variable {V : Type*}

/-- The reverse directed graph `\overleftarrow{G}` (`main.tex:284`). -/
@[expose] def reverseDigraph (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

@[simp] theorem reverseDigraph_adj (G : Digraph V) (u v : V) :
    (reverseDigraph G).Adj u v ↔ G.Adj v u := Iff.rfl

@[simp] theorem reverseDigraph_reverseDigraph (G : Digraph V) :
    reverseDigraph (reverseDigraph G) = G := by
  ext u v
  rfl

/-- Delete a single arc `(a, b)` from a directed graph `G`. -/
@[expose] def deleteArc (G : Digraph V) (a b : V) : Digraph V where
  Adj x y := G.Adj x y ∧ ¬(x = a ∧ y = b)

@[simp] theorem deleteArc_adj (G : Digraph V) (a b x y : V) :
    (deleteArc G a b).Adj x y ↔ G.Adj x y ∧ ¬(x = a ∧ y = b) := Iff.rfl

/-- A subgraph `B` of a directed graph `G`: a vertex set `verts` and an arc relation `Adj`
contained in `G.Adj` whose endpoints lie in `verts`. -/
@[ext]
structure DigraphSubgraph (G : Digraph V) where
  /-- Vertex set `V(B)` of the subgraph. -/
  verts : Set V
  /-- Arc relation `E(B)` of the subgraph. -/
  Adj : V → V → Prop
  /-- Every arc of `B` is an arc of `G`. -/
  adj_sub : ∀ ⦃x y⦄, Adj x y → G.Adj x y
  /-- Tail of every arc of `B` lies in `V(B)`. -/
  left_mem : ∀ ⦃x y⦄, Adj x y → x ∈ verts
  /-- Head of every arc of `B` lies in `V(B)`. -/
  right_mem : ∀ ⦃x y⦄, Adj x y → y ∈ verts

namespace DigraphSubgraph

/-- View a subgraph `B` of `G` as a `Digraph V` (retaining only the arcs of `B`). -/
@[expose] def toDigraph {G : Digraph V} (B : DigraphSubgraph G) : Digraph V where
  Adj := B.Adj

@[simp] theorem toDigraph_adj {G : Digraph V} (B : DigraphSubgraph G) (x y : V) :
    B.toDigraph.Adj x y ↔ B.Adj x y := Iff.rfl

/-- Induced subgraph `G[U]` of a vertex set `U ⊆ V` (`main.tex:283`). -/
@[expose] def induced (G : Digraph V) (U : Set V) : DigraphSubgraph G where
  verts := U
  Adj x y := x ∈ U ∧ y ∈ U ∧ G.Adj x y
  adj_sub _ _ h := h.2.2
  left_mem _ _ h := h.1
  right_mem _ _ h := h.2.1

@[simp] theorem induced_verts (G : Digraph V) (U : Set V) :
    (induced G U).verts = U := rfl

@[simp] theorem induced_adj (G : Digraph V) (U : Set V) (x y : V) :
    (induced G U).Adj x y ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y := Iff.rfl

/-- Delete a single arc `(a, b)` from a subgraph `B` (keeping its vertex set unchanged). -/
@[expose] def deleteArc {G : Digraph V} (B : DigraphSubgraph G) (a b : V) :
    DigraphSubgraph G where
  verts := B.verts
  Adj x y := B.Adj x y ∧ ¬(x = a ∧ y = b)
  adj_sub _ _ h := B.adj_sub h.1
  left_mem _ _ h := B.left_mem h.1
  right_mem _ _ h := B.right_mem h.1

@[simp] theorem deleteArc_verts {G : Digraph V} (B : DigraphSubgraph G) (a b : V) :
    (B.deleteArc a b).verts = B.verts := rfl

@[simp] theorem deleteArc_adj {G : Digraph V} (B : DigraphSubgraph G) (a b x y : V) :
    (B.deleteArc a b).Adj x y ↔ B.Adj x y ∧ ¬(x = a ∧ y = b) := Iff.rfl

/-- Reverse of a subgraph `B` inside `reverseDigraph G`. -/
@[expose] def reverse {G : Digraph V} (B : DigraphSubgraph G) :
    DigraphSubgraph (reverseDigraph G) where
  verts := B.verts
  Adj x y := B.Adj y x
  adj_sub _ _ h := B.adj_sub h
  left_mem _ _ h := B.right_mem h
  right_mem _ _ h := B.left_mem h

@[simp] theorem reverse_verts {G : Digraph V} (B : DigraphSubgraph G) :
    B.reverse.verts = B.verts := rfl

@[simp] theorem reverse_adj {G : Digraph V} (B : DigraphSubgraph G) (x y : V) :
    B.reverse.Adj x y ↔ B.Adj y x := Iff.rfl

end DigraphSubgraph

/-- A directed `s`–`t` walk in `G`: a nonempty list of vertices starting at `s` and ending at `t`
whose consecutive pairs are arcs of `G` (`main.tex:285`). -/
@[expose] def IsDiwalk (G : Digraph V) (s t : V) (w : List V) : Prop :=
  w.head? = some s ∧ w.getLast? = some t ∧ w.IsChain G.Adj

theorem isDiwalk_iff {G : Digraph V} {s t : V} {w : List V} :
    IsDiwalk G s t w ↔ w.head? = some s ∧ w.getLast? = some t ∧ w.IsChain G.Adj := Iff.rfl

/-- A proper directed walk contains at least one arc, i.e., has length `≥ 2` (`main.tex:289`). -/
@[expose] def IsProperDiwalk (G : Digraph V) (s t : V) (w : List V) : Prop :=
  IsDiwalk G s t w ∧ 2 ≤ w.length

/-- A proper directed cycle is a proper `v`–`v` walk for some vertex `v` (`main.tex:286,289`). -/
@[expose] def IsProperDicycle (G : Digraph V) (v : V) (w : List V) : Prop :=
  IsProperDiwalk G v v w

/-- A directed graph (or subgraph via `.toDigraph`) is acyclic iff it has no proper cycle. -/
@[expose] def IsDigraphAcyclic (G : Digraph V) : Prop :=
  ∀ v w, ¬IsProperDicycle G v w

/-- A directed tip is a node with only incoming or only outgoing arcs (`main.tex:290`). -/
@[expose] def IsDigraphTip (G : Digraph V) (v : V) : Prop :=
  ((∃ x, G.Adj x v) ∧ ¬∃ y, G.Adj v y) ∨ ((∃ y, G.Adj v y) ∧ ¬∃ x, G.Adj x v)

/-- Every consecutive pair `(x, y)` in a list `w` is a pair in `w.zip w.tail`. -/
theorem mem_zip_tail_iff_exists_getElem {α : Type*} {w : List α} {x y : α} :
    (x, y) ∈ w.zip w.tail ↔
      ∃ (i : ℕ) (hi : i + 1 < w.length), w[i] = x ∧ w[i + 1] = y := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | h)
        · exact ⟨0, by simp, rfl, rfl⟩
        · obtain ⟨i, hi, h1, h2⟩ := ih.mp h
          exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        cases i with
        | zero => exact Or.inl ⟨h1.symm, h2.symm⟩
        | succ j =>
          exact Or.inr (ih.mpr ⟨j, Nat.lt_of_succ_lt_succ hi, h1, h2⟩)

theorem isDiwalk_of_isDipath {G : Digraph V} {s t : V} {p : List V} (hp : G.IsDipath s t p) :
    IsDiwalk G s t p :=
  ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩

theorem isDipath_iff_nodup_isDiwalk {G : Digraph V} {s t : V} {p : List V} :
    G.IsDipath s t p ↔ p.Nodup ∧ IsDiwalk G s t p := by
  simp only [Digraph.IsDipath, IsDiwalk]

theorem isDipath_singleton (G : Digraph V) (v : V) : G.IsDipath v v [v] := by
  simp [Digraph.IsDipath]

theorem isDiwalk_singleton (G : Digraph V) (v : V) : IsDiwalk G v v [v] := by
  simp [IsDiwalk]

theorem isDiwalk_pair {G : Digraph V} {u v : V} (h : G.Adj u v) : IsDiwalk G u v [u, v] := by
  simp [IsDiwalk, h]

theorem isDipath_pair {G : Digraph V} {u v : V} (hne : u ≠ v) (h : G.Adj u v) :
    G.IsDipath u v [u, v] := by
  simp [Digraph.IsDipath, hne, h]

theorem isDiwalk_ne_nil {G : Digraph V} {s t : V} {w : List V} (hw : IsDiwalk G s t w) :
    w ≠ [] := by
  intro h
  simp [IsDiwalk, h] at hw

theorem head_mem_of_isDiwalk {G : Digraph V} {s t : V} {w : List V} (hw : IsDiwalk G s t w) :
    s ∈ w :=
  List.mem_of_head? hw.1

theorem last_mem_of_isDiwalk {G : Digraph V} {s t : V} {w : List V} (hw : IsDiwalk G s t w) :
    t ∈ w :=
  List.mem_of_getLast? hw.2.1

theorem adj_of_mem_zip_tail_isDiwalk {G : Digraph V} {s t : V} {w : List V}
    (hw : IsDiwalk G s t w) {x y : V} (hxy : (x, y) ∈ w.zip w.tail) : G.Adj x y :=
  (Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) (x, y) hxy

/-- Concatenating two directed walks `w₁` (`a ⇝ b`) and `w₂` (`b ⇝ c`) via `w₁ ++ w₂.tail`. -/
theorem isDiwalk_append_tail {G : Digraph V} {a b c : V} {w₁ w₂ : List V}
    (h₁ : IsDiwalk G a b w₁) (h₂ : IsDiwalk G b c w₂) :
    IsDiwalk G a c (w₁ ++ w₂.tail) := by
  cases w₂ with
  | nil => simp [IsDiwalk] at h₂
  | cons x r =>
    have hxb : x = b := Option.some.inj h₂.1
    subst x
    have h₁_ne : w₁ ≠ [] := isDiwalk_ne_nil h₁
    refine ⟨?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ h₁_ne]; exact h₁.1
    · cases r with
      | nil =>
        simp only [List.tail_cons, List.append_nil]
        have hbc : b = c := Option.some.inj h₂.2.1
        rw [← hbc]; exact h₁.2.1
      | cons y r' =>
        simp only [List.tail_cons]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y r')]
        have hlast : (b :: y :: r').getLast? = (y :: r').getLast? := by simp
        rw [← hlast]; exact h₂.2.1
    · simp only [List.tail_cons]
      cases r with
      | nil => simpa using h₁.2.2
      | cons y r' =>
        rw [List.isChain_append]
        refine ⟨h₁.2.2, (List.isChain_cons_cons.mp h₂.2.2).2, ?_⟩
        intro z hz y' hy'
        rw [h₁.2.1] at hz
        have hzb : z = b := Option.some.inj hz.symm
        have hyy' : y' = y := Option.some.inj (by simpa using hy'.symm)
        subst z y'
        exact (List.isChain_cons_cons.mp h₂.2.2).1

theorem length_append_tail_of_isDiwalk {G : Digraph V} {b c : V} {w₁ w₂ : List V}
    (h₂ : IsDiwalk G b c w₂) :
    (w₁ ++ w₂.tail).length = w₁.length + w₂.length - 1 := by
  cases w₂ with
  | nil => simp [IsDiwalk] at h₂
  | cons _ r => simp

theorem mem_append_tail_of_isDiwalk {G : Digraph V} {a b c : V} {w₁ w₂ : List V}
    (h₁ : IsDiwalk G a b w₁) (h₂ : IsDiwalk G b c w₂) {x : V} :
    x ∈ w₁ ++ w₂.tail ↔ x ∈ w₁ ∨ x ∈ w₂ := by
  cases w₂ with
  | nil => simp [IsDiwalk] at h₂
  | cons y r =>
    have hyb : y = b := Option.some.inj h₂.1
    subst y
    simp only [List.tail_cons, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (last_mem_of_isDiwalk h₁)
      · exact Or.inr h

theorem zip_tail_append_tail {α : Type*} {w₁ w₂ : List α} {b : α}
    (h₁ : w₁.getLast? = some b) (h₂ : w₂.head? = some b) :
    (w₁ ++ w₂.tail).zip (w₁ ++ w₂.tail).tail = w₁.zip w₁.tail ++ w₂.zip w₂.tail := by
  cases w₂ with
  | nil => simp at h₂
  | cons x r =>
    have hxb : x = b := Option.some.inj h₂
    subst x
    induction w₁ with
    | nil => simp at h₁
    | cons a t ih =>
      cases t with
      | nil =>
        have hab : a = b := Option.some.inj (by simpa using h₁)
        subst a
        simp
      | cons c t' =>
        have hlast : (c :: t').getLast? = some b := by simpa using h₁
        have hih := ih hlast
        simpa only [List.cons_append, List.tail_cons, List.zip_cons_cons] using
          congrArg ((a, c) :: ·) hih

/-- Reversing a directed walk yields a directed walk in `reverseDigraph G`. -/
theorem isDiwalk_reverse {G : Digraph V} {s t : V} {w : List V} (hw : IsDiwalk G s t w) :
    IsDiwalk (reverseDigraph G) t s w.reverse := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hw.2.1
  · rw [List.getLast?_reverse]; exact hw.1
  · exact List.isChain_reverse.mpr hw.2.2

theorem isDipath_reverse {G : Digraph V} {s t : V} {p : List V} (hp : G.IsDipath s t p) :
    (reverseDigraph G).IsDipath t s p.reverse :=
  ⟨List.nodup_reverse.mpr hp.1, (isDiwalk_reverse (isDiwalk_of_isDipath hp)).1,
    (isDiwalk_reverse (isDiwalk_of_isDipath hp)).2.1,
    (isDiwalk_reverse (isDiwalk_of_isDipath hp)).2.2⟩

theorem isDipath_reverse_iff {G : Digraph V} {s t : V} {p : List V} :
    (reverseDigraph G).IsDipath t s p.reverse ↔ G.IsDipath s t p :=
  ⟨fun h => by
    have h' := isDipath_reverse h
    simpa only [reverseDigraph_reverseDigraph, List.reverse_reverse] using h',
   isDipath_reverse⟩

theorem isProperDicycle_reverse {G : Digraph V} {v : V} {w : List V}
    (hw : IsProperDicycle G v w) :
    IsProperDicycle (reverseDigraph G) v w.reverse :=
  ⟨isDiwalk_reverse hw.1, by simpa using hw.2⟩

theorem isDigraphAcyclic_reverse_iff {G : Digraph V} :
    IsDigraphAcyclic (reverseDigraph G) ↔ IsDigraphAcyclic G := by
  constructor
  · intro h v w hw
    exact h v w.reverse (isProperDicycle_reverse hw)
  · intro h v w hw
    have h' := isProperDicycle_reverse hw
    rw [reverseDigraph_reverseDigraph] at h'
    exact h v w.reverse h'

private theorem list_head?_eq_getElem?_zero {α : Type*} (l : List α) :
    l.head? = l[0]? := by
  cases l <;> rfl

/-- Any directed walk from `s` to `t` can be shortcut to a simple directed path from `s` to `t`
using only vertices and arcs of the walk. -/
theorem exists_isDipath_of_isDiwalk {G : Digraph V} {s t : V} {w : List V}
    (hw : IsDiwalk G s t w) :
    ∃ p : List V, G.IsDipath s t p ∧ (∀ x ∈ p, x ∈ w) ∧
      (∀ e ∈ p.zip p.tail, e ∈ w.zip w.tail) := by
  classical
  -- Induction on walk length: if `w` is not Nodup, excise a repeated-vertex loop.
  suffices ∀ n (w : List V), w.length = n → IsDiwalk G s t w →
      ∃ p : List V, G.IsDipath s t p ∧ (∀ x ∈ p, x ∈ w) ∧
        (∀ e ∈ p.zip p.tail, e ∈ w.zip w.tail) from
    this w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen hw
    by_cases hnd : w.Nodup
    · exact ⟨w, isDipath_iff_nodup_isDiwalk.mpr ⟨hnd, hw⟩, fun _ hx => hx, fun _ he => he⟩
    · -- Find indices `i < j` with `w[i] = w[j]`
      rw [List.nodup_iff_injective_getElem] at hnd
      simp only [Function.Injective] at hnd
      push Not at hnd
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnd
      have hij_lt : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)
      -- WLOG `a < b` with `w[a] = w[b]`
      obtain ⟨a, b, ha, hb, hab, hwab⟩ :
          ∃ (a b : ℕ) (ha : a < w.length) (hb : b < w.length), a < b ∧ w[a]'ha = w[b]'hb := by
        rcases hij_lt with h | h
        · exact ⟨i.val, j.val, i.isLt, j.isLt, h, hij_eq⟩
        · exact ⟨j.val, i.val, j.isLt, i.isLt, h, hij_eq.symm⟩
      -- Form shorter walk `w' = w.take (a + 1) ++ w.drop (b + 1)`
      let w₁ := w.take (a + 1)
      let w₂ := w.drop b
      have hw₁_head : w₁.head? = some s := by
        have hlen1 : 0 < w₁.length := by simp [w₁]; omega
        rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem hlen1]
        have : w₁[0] = w[0]'(by omega) := List.getElem_take
        rw [this, ← List.getElem?_eq_getElem (by omega), ← list_head?_eq_getElem?_zero]
        exact hw.1
      have hw₁_last : w₁.getLast? = some (w[a]'ha) := by
        have hlen1 : w₁.length = a + 1 := by simp [w₁]; omega
        rw [List.getLast?_eq_getElem?, hlen1]
        simp only [Nat.add_sub_cancel]
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        exact List.getElem_take
      have hw₂_head : w₂.head? = some (w[b]'hb) := by
        have hlen2 : 0 < w₂.length := by simp [w₂]; omega
        rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem hlen2]
        congr 1
        simp [w₂]
      have hw₂_last : w₂.getLast? = some t := by
        have hne2 : w₂ ≠ [] := by simp [w₂]; omega
        have h21 := hw.2.1
        rw [← List.take_append_drop b w, List.getLast?_append_of_ne_nil _ hne2] at h21
        exact h21
      have hw₁_chain : w₁.IsChain G.Adj := hw.2.2.take (a + 1)
      have hw₂_chain : w₂.IsChain G.Adj := hw.2.2.drop b
      have hw₁_walk : IsDiwalk G s (w[a]'ha) w₁ := ⟨hw₁_head, hw₁_last, hw₁_chain⟩
      have hw₂_walk : IsDiwalk G (w[a]'ha) t w₂ := by
        refine ⟨?_, hw₂_last, hw₂_chain⟩
        rw [hwab]; exact hw₂_head
      let w' := w₁ ++ w₂.tail
      have hw'_walk : IsDiwalk G s t w' := isDiwalk_append_tail hw₁_walk hw₂_walk
      have hw'_len : w'.length < n := by
        rw [length_append_tail_of_isDiwalk hw₂_walk]
        have h1 : w₁.length = a + 1 := by simp [w₁]; omega
        have h2 : w₂.length = w.length - b := by simp [w₂]
        omega
      obtain ⟨p, hp, hp_v, hp_e⟩ := ih w'.length hw'_len w' rfl hw'_walk
      refine ⟨p, hp, fun x hx => ?_, fun e he => ?_⟩
      · have hx' := hp_v x hx
        rw [mem_append_tail_of_isDiwalk hw₁_walk hw₂_walk] at hx'
        rcases hx' with h | h
        · exact List.mem_of_mem_take h
        · exact List.mem_of_mem_drop h
      · have he' := hp_e e he
        rw [zip_tail_append_tail hw₁_last (by rw [hwab]; exact hw₂_head)] at he'
        rcases List.mem_append.mp he' with h | h
        · rcases e with ⟨u, v⟩
          obtain ⟨k, hk, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp h
          have hk' : k + 1 < w.length := by simp [w₁] at hk; omega
          refine mem_zip_tail_iff_exists_getElem.mpr ⟨k, hk', ?_, ?_⟩
          · simpa [w₁] using h1
          · simpa [w₁] using h2
        · rcases e with ⟨u, v⟩
          obtain ⟨k, hk, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp h
          have hk' : b + k + 1 < w.length := by simp [w₂] at hk; omega
          refine mem_zip_tail_iff_exists_getElem.mpr ⟨b + k, hk', ?_, ?_⟩
          · simpa [w₂] using h1
          · simpa [w₂, Nat.add_assoc] using h2

/-- Any walk that is NOT duplicate-free contains a proper cycle using only vertices and arcs of the
walk. -/
theorem exists_properDicycle_of_not_nodup {G : Digraph V} {s t : V} {w : List V}
    (hw : IsDiwalk G s t w) (hnd : ¬w.Nodup) :
    ∃ v c, IsProperDicycle G v c ∧ (∀ x ∈ c, x ∈ w) ∧
      (∀ e ∈ c.zip c.tail, e ∈ w.zip w.tail) := by
  classical
  rw [List.nodup_iff_injective_getElem] at hnd
  simp only [Function.Injective] at hnd
  push Not at hnd
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnd
  obtain ⟨a, b, ha, hb, hab, hwab⟩ :
      ∃ (a b : ℕ) (ha : a < w.length) (hb : b < w.length), a < b ∧ w[a]'ha = w[b]'hb := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h | h
    · exact ⟨i.val, j.val, i.isLt, j.isLt, h, hij_eq⟩
    · exact ⟨j.val, i.val, j.isLt, i.isLt, h, hij_eq.symm⟩
  let c := (w.drop a).take (b - a + 1)
  have hc_len : c.length = b - a + 1 := by simp [c]; omega
  have hc_head : c.head? = some (w[a]'ha) := by
    rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem (by omega)]
    congr 1
    simp [c]
  have hc_last : c.getLast? = some (w[a]'ha) := by
    rw [List.getLast?_eq_getElem?, hc_len]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [List.getElem_take, List.getElem_drop]
    simp only [Nat.add_sub_cancel' hab.le]
    exact hwab.symm
  have hc_chain : c.IsChain G.Adj := (hw.2.2.drop a).take (b - a + 1)
  refine ⟨w[a]'ha, c, ⟨⟨hc_head, hc_last, hc_chain⟩, by omega⟩, ?_, ?_⟩
  · intro x hx
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  · rintro ⟨u, v⟩ he
    obtain ⟨k, hk, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp he
    rw [hc_len] at hk
    refine mem_zip_tail_iff_exists_getElem.mpr ⟨a + k, by omega, ?_, ?_⟩
    · simpa [c] using h1
    · simpa [c, Nat.add_assoc] using h2

/-- Splitting a walk `w` at any vertex `x ∈ w` into a prefix `s ⇝ x` and a suffix `x ⇝ t`. -/
theorem split_isDiwalk_at_mem {G : Digraph V} {s t x : V} {w : List V}
    (hw : IsDiwalk G s t w) (hx : x ∈ w) :
    ∃ w₁ w₂ : List V, IsDiwalk G s x w₁ ∧ IsDiwalk G x t w₂ ∧
      w = w₁ ++ w₂.tail ∧
      (∀ z ∈ w₁, z ∈ w) ∧ (∀ z ∈ w₂, z ∈ w) ∧
      (∀ e ∈ w₁.zip w₁.tail, e ∈ w.zip w.tail) ∧
      (∀ e ∈ w₂.zip w₂.tail, e ∈ w.zip w.tail) := by
  obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hx
  let w₁ := w.take (k + 1)
  let w₂ := w.drop k
  have hlen1 : w₁.length = k + 1 := by simp [w₁]; omega
  have hlen2 : 0 < w₂.length := by simp [w₂]; omega
  have h1_head : w₁.head? = some s := by
    rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem (by omega)]
    have : w₁[0]'(by omega) = w[0]'(by omega) := List.getElem_take
    rw [this, ← List.getElem?_eq_getElem (by omega), ← list_head?_eq_getElem?_zero]
    exact hw.1
  have h1_last : w₁.getLast? = some x := by
    rw [List.getLast?_eq_getElem?, hlen1]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [List.getElem_take]; exact hwk
  have h2_head : w₂.head? = some x := by
    rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem hlen2]
    congr 1
    simp [w₂, hwk]
  have h2_last : w₂.getLast? = some t := by
    have hne2 : w₂ ≠ [] := by simp [w₂]; omega
    have h21 := hw.2.1
    rw [← List.take_append_drop k w, List.getLast?_append_of_ne_nil _ hne2] at h21
    exact h21
  have h1 : IsDiwalk G s x w₁ := ⟨h1_head, h1_last, hw.2.2.take (k + 1)⟩
  have h2 : IsDiwalk G x t w₂ := ⟨h2_head, h2_last, hw.2.2.drop k⟩
  have heq : w = w₁ ++ w₂.tail := by
    have hdrop : w₂.tail = w.drop (k + 1) := by
      simp only [w₂]
      rw [List.drop_eq_getElem_cons hk, List.tail_cons]
    rw [hdrop]
    exact (List.take_append_drop (k + 1) w).symm
  refine ⟨w₁, w₂, h1, h2, heq,
    fun _ hz => List.mem_of_mem_take hz,
    fun _ hz => List.mem_of_mem_drop hz, ?_, ?_⟩
  · intro e he
    rw [heq, zip_tail_append_tail h1_last h2_head]
    exact List.mem_append_left _ he
  · intro e he
    rw [heq, zip_tail_append_tail h1_last h2_head]
    exact List.mem_append_right _ he

/-- Splitting a simple directed path `p` at `x ∈ p` yields two simple directed subpaths. -/
theorem split_isDipath_at_mem {G : Digraph V} {s t x : V} {p : List V}
    (hp : G.IsDipath s t p) (hx : x ∈ p) :
    ∃ p₁ p₂ : List V, G.IsDipath s x p₁ ∧ G.IsDipath x t p₂ ∧
      p = p₁ ++ p₂.tail ∧
      (∀ z ∈ p₁, z ∈ p₂ → z = x) := by
  obtain ⟨p₁, p₂, h1, h2, heq, -, -, -, -⟩ := split_isDiwalk_at_mem (isDiwalk_of_isDipath hp) hx
  have hnd : (p₁ ++ p₂.tail).Nodup := heq ▸ hp.1
  have hnd1 : p₁.Nodup := (List.nodup_append.mp hnd).1
  cases p₂ with
  | nil => simp [IsDiwalk] at h2
  | cons y r =>
    have hyx : y = x := Option.some.inj h2.1
    subst y
    simp only [List.tail_cons] at hnd heq
    obtain ⟨_, hndr, hdisj⟩ := List.nodup_append.mp hnd
    have hx_not_r : x ∉ r := fun hxr => hdisj x (last_mem_of_isDiwalk h1) x hxr rfl
    have hnd2 : (x :: r).Nodup := List.nodup_cons.mpr ⟨hx_not_r, hndr⟩
    refine ⟨p₁, x :: r, isDipath_iff_nodup_isDiwalk.mpr ⟨hnd1, h1⟩,
      isDipath_iff_nodup_isDiwalk.mpr ⟨hnd2, h2⟩, heq, ?_⟩
    intro z hz1 hz2
    rcases List.mem_cons.mp hz2 with rfl | hzr
    · rfl
    · exact absurd rfl (hdisj z hz1 z hzr)

/-- Splitting a directed walk `w` at an arc `(a, b) ∈ w.zip w.tail` into a prefix `s ⇝ a` and a
suffix `b ⇝ t`. -/
theorem split_isDiwalk_at_arc {G : Digraph V} {s t a b : V} {w : List V}
    (hw : IsDiwalk G s t w) (hab : (a, b) ∈ w.zip w.tail) :
    ∃ w₁ w₂ : List V, IsDiwalk G s a w₁ ∧ IsDiwalk G b t w₂ ∧ w = w₁ ++ w₂ := by
  obtain ⟨k, hk, hka, hkb⟩ := mem_zip_tail_iff_exists_getElem.mp hab
  let w₁ := w.take (k + 1)
  let w₂ := w.drop (k + 1)
  have hlen1 : w₁.length = k + 1 := by simp [w₁]; omega
  have hlen2 : 0 < w₂.length := by simp [w₂]; omega
  have h1_head : w₁.head? = some s := by
    rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem (by omega)]
    have : w₁[0]'(by omega) = w[0]'(by omega) := List.getElem_take
    rw [this, ← List.getElem?_eq_getElem (by omega), ← list_head?_eq_getElem?_zero]
    exact hw.1
  have h1_last : w₁.getLast? = some a := by
    rw [List.getLast?_eq_getElem?, hlen1]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1; rw [List.getElem_take]; exact hka
  have h2_head : w₂.head? = some b := by
    rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem hlen2]
    congr 1; simp [w₂, hkb]
  have h2_last : w₂.getLast? = some t := by
    have hne2 : w₂ ≠ [] := by simp [w₂]; omega
    have h21 := hw.2.1
    rw [← List.take_append_drop (k + 1) w, List.getLast?_append_of_ne_nil _ hne2] at h21
    exact h21
  exact ⟨w₁, w₂, ⟨h1_head, h1_last, hw.2.2.take (k + 1)⟩,
    ⟨h2_head, h2_last, hw.2.2.drop (k + 1)⟩, (List.take_append_drop (k + 1) w).symm⟩

/-- In a walk starting in `S` and ending outside `S`, there is an arc `(x, y)` with `x ∈ S` and
`y ∉ S`. -/
theorem exists_crossing_arc_out {G : Digraph V} {s t : V} {w : List V} (S : Set V)
    (hw : IsDiwalk G s t w) (hs : s ∈ S) (ht : t ∉ S) :
    ∃ x y, (x, y) ∈ w.zip w.tail ∧ x ∈ S ∧ y ∉ S := by
  classical
  suffices ∀ (l : List V) (s' : V), l.head? = some s' → l.getLast? = some t →
      s' ∈ S → ∃ x y, (x, y) ∈ l.zip l.tail ∧ x ∈ S ∧ y ∉ S from
    this w s hw.1 hw.2.1 hs
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a r ih =>
    intro s' hh hl ha
    have has : a = s' := Option.some.inj hh
    subst has
    cases r with
    | nil =>
      have hat : a = t := Option.some.inj (by simpa using hl)
      subst hat
      exact absurd ha ht
    | cons b r' =>
      by_cases hb : b ∈ S
      · obtain ⟨x, y, hxy, hx, hy⟩ := ih b rfl (by simpa using hl) hb
        exact ⟨x, y, List.mem_cons_of_mem _ hxy, hx, hy⟩
      · exact ⟨a, b, List.mem_cons_self, ha, hb⟩

/-- In a walk starting outside `S` and ending in `S`, there is an arc `(x, y)` with `x ∉ S` and
`y ∈ S`. -/
theorem exists_crossing_arc_in {G : Digraph V} {s t : V} {w : List V} (S : Set V)
    (hw : IsDiwalk G s t w) (hs : s ∉ S) (ht : t ∈ S) :
    ∃ x y, (x, y) ∈ w.zip w.tail ∧ x ∉ S ∧ y ∈ S := by
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_crossing_arc_out (Sᶜ) hw hs (by simpa using ht)
  exact ⟨x, y, hxy, hx, by simpa using hy⟩

/-- Every arc on a walk in `G` has both endpoints in the walk's vertex list. -/
theorem mem_of_mem_zip_tail {α : Type*} {w : List α} {x y : α}
    (h : (x, y) ∈ w.zip w.tail) : x ∈ w ∧ y ∈ w := by
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp h
  exact ⟨List.getElem_mem (by omega), List.getElem_mem hi⟩

/-- Transport a directed walk into a subgraph when all its arcs belong to the subgraph. -/
theorem isDiwalk_mono {G H : Digraph V} {s t : V} {w : List V}
    (hw : IsDiwalk G s t w) (hsub : ∀ a b, (a, b) ∈ w.zip w.tail → H.Adj a b) :
    IsDiwalk H s t w :=
  ⟨hw.1, hw.2.1, Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he => hsub e.1 e.2 he⟩

theorem isDipath_mono {G H : Digraph V} {s t : V} {p : List V}
    (hp : G.IsDipath s t p) (hsub : ∀ a b, (a, b) ∈ p.zip p.tail → H.Adj a b) :
    H.IsDipath s t p :=
  isDipath_iff_nodup_isDiwalk.mpr ⟨hp.1, isDiwalk_mono (isDiwalk_of_isDipath hp) hsub⟩

/-- In a list `w` with an adjacent pair failing `P`, there is a first index `i` where `P` fails. -/
theorem exists_first_arc_not_in {w : List V} (P : V → V → Prop)
    (hnot : ∃ a b, (a, b) ∈ w.zip w.tail ∧ ¬P a b) :
    ∃ (i : ℕ) (hi : i + 1 < w.length),
      ¬P (w[i]'(by omega)) (w[i + 1]'hi) ∧
      ∀ (j : ℕ) (hj : j < i), P (w[j]'(by omega)) (w[j + 1]'(by omega)) := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i + 1 < w.length, ¬P (w[i]'(by omega)) (w[i + 1]'hi) := by
    obtain ⟨a, b, hab, hnab⟩ := hnot
    obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hab
    exact ⟨i, hi, hnab⟩
  let i := Nat.find hex
  obtain ⟨hi, hni⟩ := Nat.find_spec hex
  refine ⟨i, hi, hni, fun j hj => ?_⟩
  by_contra hnj
  exact Nat.find_min hex hj ⟨by omega, hnj⟩

end DirectedGraphs

/-! ### Bidirected graphs, walks, paths, cycloids, doubling, and splitting -/

/-- A bidirected graph `G = (V, E)` whose edges are unordered pairs `{u\alpha, v\beta}` of signed
nodes (`main.tex:293-298`). Self-loops `{v+, v+}`, `{v-, v-}`, `{v+, v-}` are permitted. -/
@[ext]
structure BidirectedGraph (V : Type*) where
  /-- Edge predicate on unordered pairs of signed nodes `{u\alpha, v\beta}`. -/
  Edge : Sym2 (SignedNode V) → Prop

/-- A subgraph `B` of a bidirected graph `G`: a vertex set `verts` and an edge subset `Edge`
whose endpoints lie in `verts`. -/
@[ext]
structure BidirectedSubgraph {V : Type*} (G : BidirectedGraph V) where
  /-- Node set `V(B)`. -/
  verts : Set V
  /-- Bidirected edge predicate `E(B)`. -/
  Edge : Sym2 (SignedNode V) → Prop
  /-- Every edge of `B` is an edge of `G`. -/
  edge_sub : ∀ ⦃e⦄, Edge e → G.Edge e
  /-- Both endpoints of every edge of `B` have their underlying node in `V(B)`. -/
  edge_mem_verts : ∀ ⦃x y⦄, Edge s(x, y) → x.1 ∈ verts ∧ y.1 ∈ verts

namespace BidirectedSubgraph

variable {V : Type*} {G : BidirectedGraph V}

/-- View a bidirected subgraph `B` as a `BidirectedGraph V` on the same ambient node type. -/
@[expose] def toBidirectedGraph (B : BidirectedSubgraph G) : BidirectedGraph V where
  Edge := B.Edge

@[simp] theorem toBidirectedGraph_edge (B : BidirectedSubgraph G) (e : Sym2 (SignedNode V)) :
    B.toBidirectedGraph.Edge e ↔ B.Edge e := Iff.rfl

end BidirectedSubgraph

namespace BidirectedGraph

variable {V : Type*}

/-- Consecutive step relation for bidirected walks: `{x, y.flip} ∈ E(G)` (`main.tex:299`). -/
@[expose] def Step (G : BidirectedGraph V) (x y : SignedNode V) : Prop :=
  G.Edge s(x, y.flip)

/-- The double covering directed graph `G' = (V × {+, -}, E')` (`main.tex:310-313`).
For each edge `{u\alpha, v\beta} ∈ E`, `G'` contains arcs `(u\alpha, v\hat{\beta})` and
`(v\beta, u\hat{\alpha})`. -/
@[expose] def double (G : BidirectedGraph V) : Digraph (SignedNode V) where
  Adj x y := G.Edge s(x, y.flip)

@[simp] theorem double_adj (G : BidirectedGraph V) (x y : SignedNode V) :
    G.double.Adj x y ↔ G.Edge s(x, y.flip) := Iff.rfl

/-- Skew-symmetry of the double covering graph: `(x, y)` is an arc iff `(y.flip, x.flip)` is. -/
theorem double_adj_flip (G : BidirectedGraph V) (x y : SignedNode V) :
    G.double.Adj y.flip x.flip ↔ G.double.Adj x y := by
  simp only [double_adj, SignedNode.flip_flip, Sym2.eq_swap]

/-- Characterisation of `G.double.Adj` in terms of the two arcs generated per bidirected edge. -/
theorem double_adj_iff_exists_edge (G : BidirectedGraph V) (x y : SignedNode V) :
    G.double.Adj x y ↔
      ∃ a b : SignedNode V, G.Edge s(a, b) ∧
        ((x = a ∧ y = b.flip) ∨ (x = b ∧ y = a.flip)) := by
  constructor
  · intro h
    exact ⟨x, y.flip, h, Or.inl ⟨rfl, by simp⟩⟩
  · rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simpa [double_adj] using hab
    · simpa [double_adj, Sym2.eq_swap] using hab

/-- A bidirected `s`–`t` walk in `G` (`main.tex:299-303`): a nonempty sequence of signed nodes
`v₁α₁, ..., vₗαₗ` starting at `s` and ending at `t` with `{vᵢαᵢ, vᵢ₊₁\hat{α}ᵢ₊₁} ∈ E(G)`. -/
@[expose] def IsWalk (G : BidirectedGraph V) (s t : SignedNode V) (w : List (SignedNode V)) :
    Prop :=
  w.head? = some s ∧ w.getLast? = some t ∧ w.IsChain G.Step

/-- A bidirected path is a bidirected walk that repeats no underlying node (`main.tex:306`). -/
@[expose] def IsPath (G : BidirectedGraph V) (s t : SignedNode V) (p : List (SignedNode V)) :
    Prop :=
  IsWalk G s t p ∧ (p.map Prod.fst).Nodup

/-- A proper bidirected walk has at least one edge (`length ≥ 2`). -/
@[expose] def IsProperWalk (G : BidirectedGraph V) (s t : SignedNode V)
    (w : List (SignedNode V)) : Prop :=
  IsWalk G s t w ∧ 2 ≤ w.length

/-- A proper cycloid is a proper `vα`–`vβ` walk for some `v ∈ V` and signs `α, β`
(`main.tex:304,289`). -/
@[expose] def IsProperCycloid (G : BidirectedGraph V) (v : V) (α β : Sign)
    (w : List (SignedNode V)) : Prop :=
  IsProperWalk G (v, α) (v, β) w

/-- A proper bidirected cycle is a proper cycloid with `α = β` (`main.tex:305,289`). -/
@[expose] def IsProperCycle (G : BidirectedGraph V) (v : V) (α : Sign)
    (w : List (SignedNode V)) : Prop :=
  IsProperCycloid G v α α w

/-- A bidirected graph is acyclic iff it contains no proper cycloid (`main.tex:372,400`). -/
@[expose] def IsAcyclic (G : BidirectedGraph V) : Prop :=
  ∀ v α β w, ¬IsProperCycloid G v α β w

/-- A signed node `x` is incident to an edge in `G` iff `∃ y, G.Edge s(x, y)`. -/
@[expose] def HasIncidentEdge (G : BidirectedGraph V) (x : SignedNode V) : Prop :=
  ∃ y : SignedNode V, G.Edge s(x, y)

/-- A bidirected tip is a node with edges incident to only one of its signed nodes
(`main.tex:307`). -/
@[expose] def IsTip (G : BidirectedGraph V) (v : V) : Prop :=
  (G.HasIncidentEdge (v, .pos) ∧ ¬G.HasIncidentEdge (v, .neg)) ∨
  (G.HasIncidentEdge (v, .neg) ∧ ¬G.HasIncidentEdge (v, .pos))

/-- The list of bidirected edges traversed by a walk `w` (`{w[i], w[i+1].flip}`). -/
@[expose] def walkEdges (w : List (SignedNode V)) : List (Sym2 (SignedNode V)) :=
  (w.zip w.tail).map fun p => s(p.1, p.2.flip)

theorem mem_walkEdges_iff {w : List (SignedNode V)} {e : Sym2 (SignedNode V)} :
    e ∈ walkEdges w ↔ ∃ a b, (a, b) ∈ w.zip w.tail ∧ e = s(a, b.flip) := by
  simp only [walkEdges, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨a, b, h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩; exact ⟨(a, b), h, rfl⟩

/-- **Lemma 1 (`lem:connectivity`, `main.tex:316-320`):** A sequence of signed nodes is a walk in a
bidirected graph `G` if and only if it is a walk in the doubled directed graph `G.double`. -/
theorem isWalk_iff_double_isWalk (G : BidirectedGraph V) (s t : SignedNode V)
    (w : List (SignedNode V)) :
    G.IsWalk s t w ↔ IsDiwalk G.double s t w := Iff.rfl

theorem isProperWalk_iff_double_isProperWalk (G : BidirectedGraph V) (s t : SignedNode V)
    (w : List (SignedNode V)) :
    G.IsProperWalk s t w ↔ IsProperDiwalk G.double s t w := Iff.rfl

theorem isProperCycle_iff_double_isProperDicycle (G : BidirectedGraph V) (v : V) (α : Sign)
    (w : List (SignedNode V)) :
    G.IsProperCycle v α w ↔ IsProperDicycle G.double (v, α) w := Iff.rfl

/-- Every bidirected path in `G` is a simple directed path in `G.double`. -/
theorem isDipath_double_of_isPath {G : BidirectedGraph V} {s t : SignedNode V}
    {p : List (SignedNode V)} (hp : G.IsPath s t p) :
    G.double.IsDipath s t p :=
  isDipath_iff_nodup_isDiwalk.mpr ⟨List.Nodup.of_map Prod.fst hp.2, hp.1⟩

/-- Flip-reversal of a signed-node list: reverses order and flips every sign. -/
@[expose] def flipReverse (w : List (SignedNode V)) : List (SignedNode V) :=
  (w.map SignedNode.flip).reverse

@[simp] theorem flipReverse_length (w : List (SignedNode V)) :
    (flipReverse w).length = w.length := by
  simp [flipReverse]

@[simp] theorem flipReverse_flipReverse (w : List (SignedNode V)) :
    flipReverse (flipReverse w) = w := by
  simp [flipReverse, List.map_reverse, List.map_map, Function.comp_def]

theorem mem_flipReverse_iff {w : List (SignedNode V)} {x : SignedNode V} :
    x ∈ flipReverse w ↔ x.flip ∈ w := by
  simp only [flipReverse, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    have : x.flip = y := by rw [← h, SignedNode.flip_flip]
    rwa [this]
  · intro hx
    exact ⟨x.flip, hx, SignedNode.flip_flip x⟩

theorem map_fst_flipReverse (w : List (SignedNode V)) :
    (flipReverse w).map Prod.fst = (w.map Prod.fst).reverse := by
  simp [flipReverse, List.map_reverse, List.map_map, Function.comp_def]

theorem zip_tail_flipReverse (w : List (SignedNode V)) :
    (flipReverse w).zip (flipReverse w).tail =
      ((w.zip w.tail).map fun p => (p.2.flip, p.1.flip)).reverse := by
  induction w with
  | nil => simp [flipReverse]
  | cons a t ih =>
    cases t with
    | nil => simp [flipReverse]
    | cons b r =>
      have hne : (r.map SignedNode.flip).reverse ++ [b.flip] ≠ [] := by simp
      have hzip : ∀ (l : List (SignedNode V)) (y z : SignedNode V),
          (l ++ [y, z]).zip (l ++ [y, z]).tail =
            (l ++ [y]).zip (l ++ [y]).tail ++ [(y, z)] := by
        intro l y z
        induction l with
        | nil => simp
        | cons u l' ihl =>
          cases l' with
          | nil => simp
          | cons v l'' =>
            simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ihl ⊢
            rw [ihl]
      have hfr : flipReverse (a :: b :: r) =
          (r.map SignedNode.flip).reverse ++ [b.flip, a.flip] := by
        simp [flipReverse, List.reverse_cons, List.append_assoc]
      have hfr2 : flipReverse (b :: r) = (r.map SignedNode.flip).reverse ++ [b.flip] := by
        simp [flipReverse, List.reverse_cons]
      rw [hfr, hzip, ← hfr2, ih]
      simp [List.reverse_cons]

theorem walkEdges_flipReverse (w : List (SignedNode V)) :
    walkEdges (flipReverse w) = (walkEdges w).reverse := by
  simp only [walkEdges, zip_tail_flipReverse, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [Sym2.eq_swap]

/-- Reversing a bidirected `s`–`t` walk and flipping all signs gives a `t.flip`–`s.flip` walk. -/
theorem isWalk_flipReverse {G : BidirectedGraph V} {s t : SignedNode V}
    {w : List (SignedNode V)} (hw : G.IsWalk s t w) :
    G.IsWalk t.flip s.flip (flipReverse w) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [flipReverse, List.head?_reverse, List.getLast?_map, hw.2.1, Option.map_some]
  · simp only [flipReverse, List.getLast?_reverse, List.head?_map, hw.1, Option.map_some]
  · rw [Digraph.isChain_iff_forall_mem_zip_tail]
    intro e he
    rw [zip_tail_flipReverse, List.mem_reverse, List.mem_map] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    have hstep : G.Step a b := (Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) (a, b) hab
    simpa only [Step, SignedNode.flip_flip, Sym2.eq_swap] using hstep

theorem isWalk_flipReverse_iff {G : BidirectedGraph V} {s t : SignedNode V}
    {w : List (SignedNode V)} :
    G.IsWalk t.flip s.flip (flipReverse w) ↔ G.IsWalk s t w :=
  ⟨fun h => by
    have h' := isWalk_flipReverse h
    simpa only [SignedNode.flip_flip, flipReverse_flipReverse] using h',
   isWalk_flipReverse⟩

/-- Reversing a bidirected `s`–`t` path and flipping signs gives a `t.flip`–`s.flip` path. -/
theorem isPath_flipReverse {G : BidirectedGraph V} {s t : SignedNode V}
    {p : List (SignedNode V)} (hp : G.IsPath s t p) :
    G.IsPath t.flip s.flip (flipReverse p) :=
  ⟨isWalk_flipReverse hp.1, by rw [map_fst_flipReverse]; exact List.nodup_reverse.mpr hp.2⟩

theorem isPath_flipReverse_iff {G : BidirectedGraph V} {s t : SignedNode V}
    {p : List (SignedNode V)} :
    G.IsPath t.flip s.flip (flipReverse p) ↔ G.IsPath s t p :=
  ⟨fun h => by
    have h' := isPath_flipReverse h
    simpa only [SignedNode.flip_flip, flipReverse_flipReverse] using h',
   isPath_flipReverse⟩

/-- Flip-reversing a directed walk in `G.double` yields a directed walk in `G.double`. -/
theorem double_isDiwalk_flipReverse {G : BidirectedGraph V} {s t : SignedNode V}
    {w : List (SignedNode V)} (hw : IsDiwalk G.double s t w) :
    IsDiwalk G.double t.flip s.flip (flipReverse w) :=
  isWalk_flipReverse hw

/-- Flip-reversing a simple directed path in `G.double` yields a simple directed path in
`G.double`. -/
theorem double_isDipath_flipReverse {G : BidirectedGraph V} {s t : SignedNode V}
    {p : List (SignedNode V)} (hp : G.double.IsDipath s t p) :
    G.double.IsDipath t.flip s.flip (flipReverse p) :=
  isDipath_iff_nodup_isDiwalk.mpr
    ⟨List.nodup_reverse.mpr (hp.1.map SignedNode.flip_injective),
     double_isDiwalk_flipReverse (isDiwalk_of_isDipath hp)⟩

theorem double_isDipath_flipReverse_iff {G : BidirectedGraph V} {s t : SignedNode V}
    {p : List (SignedNode V)} :
    G.double.IsDipath t.flip s.flip (flipReverse p) ↔ G.double.IsDipath s t p :=
  ⟨fun h => by
    have h' := double_isDipath_flipReverse h
    simpa only [SignedNode.flip_flip, flipReverse_flipReverse] using h',
   double_isDipath_flipReverse⟩

/-- In an acyclic bidirected graph (no proper cycloid), every bidirected walk is automatically a
bidirected path (repeats no underlying node). -/
theorem isPath_of_isWalk_of_isAcyclic {G : BidirectedGraph V} (hacyc : G.IsAcyclic)
    {s t : SignedNode V} {w : List (SignedNode V)} (hw : G.IsWalk s t w) :
    G.IsPath s t w := by
  refine ⟨hw, ?_⟩
  by_contra hnd
  rw [List.nodup_iff_injective_getElem] at hnd
  simp only [Function.Injective] at hnd
  push Not at hnd
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnd
  have hlen_map : (w.map Prod.fst).length = w.length := List.length_map _
  obtain ⟨a, b, ha, hb, hab, hwab⟩ :
      ∃ (a b : ℕ) (ha : a < w.length) (hb : b < w.length),
        a < b ∧ (w[a]'ha).1 = (w[b]'hb).1 := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h | h
    · refine ⟨i.val, j.val, hlen_map ▸ i.isLt, hlen_map ▸ j.isLt, h, ?_⟩
      simpa using hij_eq
    · refine ⟨j.val, i.val, hlen_map ▸ j.isLt, hlen_map ▸ i.isLt, h, ?_⟩
      simpa using hij_eq.symm
  let c := (w.drop a).take (b - a + 1)
  have hc_len : c.length = b - a + 1 := by simp [c]; omega
  let x := w[a]'ha
  let y := w[b]'hb
  have hc_head : c.head? = some x := by
    rw [list_head?_eq_getElem?_zero, List.getElem?_eq_getElem (by omega)]
    congr 1; simp [c, x]
  have hc_last : c.getLast? = some (x.1, y.2) := by
    rw [List.getLast?_eq_getElem?, hc_len]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    rw [List.getElem_take, List.getElem_drop]
    simp only [Nat.add_sub_cancel' hab.le]
    exact Prod.ext hwab.symm rfl
  have hc_chain : c.IsChain G.Step := (hw.2.2.drop a).take (b - a + 1)
  exact hacyc x.1 x.2 y.2 c ⟨⟨hc_head, hc_last, hc_chain⟩, by omega⟩

/-! ### Node splitting operation (Section 3, `main.tex:358-360`) -/

/-- Vertices of the graph obtained by splitting a pair of signed nodes `{u\alpha, v\beta}`:
original vertices `orig w` plus the two fresh split copies `splitU` (`u'`) and `splitV` (`v'`). -/
inductive SplitVertex (V : Type*) : Type _
  | orig : V → SplitVertex V
  | splitU : SplitVertex V
  | splitV : SplitVertex V
  deriving DecidableEq

/-- Relation capturing the relabeling of signed node `x` to `y` when splitting `ua` and `vb`:
`ua.flip ↦ (splitU, ua.2.flip)`, `vb.flip ↦ (splitV, vb.2.flip)` (when distinct from `ua.flip`),
and all other signed nodes `x ↦ (orig x.1, x.2)` (`main.tex:358-359,367`). -/
@[expose] def SplitMap (ua vb : SignedNode V) (x : SignedNode V) (y : SignedNode (SplitVertex V)) :
    Prop :=
  (x = ua.flip ∧ y = (.splitU, x.2)) ∨
  (x ≠ ua.flip ∧ x = vb.flip ∧ y = (.splitV, x.2)) ∨
  (x ≠ ua.flip ∧ x ≠ vb.flip ∧ y = (.orig x.1, x.2))

theorem splitMap_exists (ua vb x : SignedNode V) :
    ∃ y : SignedNode (SplitVertex V), SplitMap ua vb x y := by
  classical
  by_cases h1 : x = ua.flip
  · exact ⟨(.splitU, x.2), Or.inl ⟨h1, rfl⟩⟩
  · by_cases h2 : x = vb.flip
    · exact ⟨(.splitV, x.2), Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact ⟨(.orig x.1, x.2), Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩

theorem splitMap_unique {ua vb x : SignedNode V} {y₁ y₂ : SignedNode (SplitVertex V)}
    (h₁ : SplitMap ua vb x y₁) (h₂ : SplitMap ua vb x y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨hx, rfl⟩ | ⟨hx1, hx2, rfl⟩ | ⟨hx1, hx2, rfl⟩ <;>
  rcases h₂ with ⟨hx', rfl⟩ | ⟨hx1', hx2', rfl⟩ | ⟨hx1', hx2', rfl⟩ <;>
  first | rfl | exact absurd hx hx1' | exact absurd hx' hx1 |
          exact absurd hx2 hx2' | exact absurd hx2' hx2

/-- The bidirected graph created by splitting `ua` and `vb` (`main.tex:358-360,367`). -/
@[expose] def splitPair (G : BidirectedGraph V) (ua vb : SignedNode V) :
    BidirectedGraph (SplitVertex V) where
  Edge e := ∃ x y : SignedNode V, ∃ x' y' : SignedNode (SplitVertex V),
    G.Edge s(x, y) ∧ SplitMap ua vb x x' ∧ SplitMap ua vb y y' ∧ e = s(x', y')

/-- Undirected adjacency relation of a bidirected graph on its underlying node type: `a` and `b`
are adjacent iff some bidirected edge has endpoints at `a` and `b`. -/
@[expose] def UndirAdj (G : BidirectedGraph V) (a b : V) : Prop :=
  ∃ α β : Sign, G.Edge s((a, α), (b, β))

theorem undirAdj_symm (G : BidirectedGraph V) {a b : V} (h : G.UndirAdj a b) :
    G.UndirAdj b a := by
  obtain ⟨α, β, hab⟩ := h
  exact ⟨β, α, by simpa [Sym2.eq_swap] using hab⟩

/-- Undirected reachability (same connected component) in a bidirected graph `G`. -/
@[expose] def UndirReachable (G : BidirectedGraph V) (a b : V) : Prop :=
  Relation.ReflTransGen G.UndirAdj a b

theorem undirReachable_refl (G : BidirectedGraph V) (a : V) : G.UndirReachable a a :=
  Relation.ReflTransGen.refl

theorem undirReachable_symm (G : BidirectedGraph V) {a b : V} (h : G.UndirReachable a b) :
    G.UndirReachable b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (G.undirAdj_symm hstep) ih

theorem undirReachable_trans (G : BidirectedGraph V) {a b c : V}
    (h1 : G.UndirReachable a b) (h2 : G.UndirReachable b c) : G.UndirReachable a c :=
  h1.trans h2

end BidirectedGraph

end Papers.arxiv_2605_13074
