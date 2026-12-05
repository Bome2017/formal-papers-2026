module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateus de Oliveira Oliveira, Sam Urmian,
   "TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving",
   arXiv:2605.09732 (v1), https://arxiv.org/abs/2605.09732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.FinCases

/-!
# Instructive Tree Decompositions (ITDs) and Bottom-Up Graph Evaluation

This file formalizes the instruction alphabet $\Sigma_k$, rooted instruction trees, active-label
bag semantics $B(t)$, local validity rules for $k$-instructive tree decompositions
($\mathrm{ITD}_k$) and $k$-instructive path decompositions ($\mathrm{IPD}_k$), bottom-up multigraph
and simple-graph evaluation $G(\tau)$, trailing $\mathsf{ForgetVertex}$ normalization, and the
concrete diamond-graph ITD and IPD examples from `arXiv:2605.09732v1`.

## Main declarations

* `Papers.«arxiv-2605.09732».ITDInstruction`: the instruction alphabet $\Sigma_k$ over labels
  `Fin (k + 1)`.
* `Papers.«arxiv-2605.09732».IsValidInstruction`: validity predicate on $\Sigma_k$ requiring
  distinct endpoints on `introEdge u v`.
* `Papers.«arxiv-2605.09732».ITDTerm`: rooted instruction trees over $\Sigma_k$.
* `Papers.«arxiv-2605.09732».activeBag`: inductively computed active-label set
  $B(t) \subseteq [k + 1]$.
* `Papers.«arxiv-2605.09732».IsValidITD`, `Papers.«arxiv-2605.09732».IsJoinFree`,
  `Papers.«arxiv-2605.09732».IsValidIPD`: validity predicates for $\mathrm{ITD}_k$ and
  $\mathrm{IPD}_k \subseteq \mathrm{ITD}_k$.
* `Papers.«arxiv-2605.09732».ITDVert`, `Papers.«arxiv-2605.09732».labelMap`: bottom-up constructed
  vertex carrier $V_{\mathrm{curr}}(\tau)$ and partial active-label map
  $\ell_\tau : [k + 1] \rightharpoonup V_{\mathrm{curr}}(\tau)$.
* `Papers.«arxiv-2605.09732».itdEdgeMult`, `Papers.«arxiv-2605.09732».itdGraph`: bottom-up
  multigraph edge-multiplicity evaluation and underlying simple graph $G(\tau)$.
* `Papers.«arxiv-2605.09732».forgetList`, `Papers.«arxiv-2605.09732».forgetAll`,
  `Papers.«arxiv-2605.09732».itdGraphForgetAllIso`: trailing $\mathsf{ForgetVertex}$ normalization
  emptying the root active-label bag while preserving $G(\tau)$ up to graph isomorphism.
* `Papers.«arxiv-2605.09732».diamondIPD`, `Papers.«arxiv-2605.09732».diamondJoinITD`,
  `Papers.«arxiv-2605.09732».diamondIPDGraphIso`,
  `Papers.«arxiv-2605.09732».diamondJoinITDGraphIso`: the paper's join-free $2$-IPD and joined
  $2$-ITD constructions of `SimpleGraph.diamondGraph`.

## Source correspondence

* Section 2, Definition 2.1 (`\label{def:itds}`): `ITDInstruction`, `IsValidInstruction`,
  `ITDTerm`, `activeBag`, `IsValidITD`, `IsJoinFree`, `IsValidIPD`, `forgetAll`,
  `itdGraphForgetAllIso`.
* Section 2, lines 11–20, 69–76, 91–93: `ITDVert`, `labelMap`, `isSome_labelMap_iff`,
  `labelMap_injective`, `inlJoin`, `inrJoin`, `itdEdgeMult`, `itdGraph`,
  `itdGraph_adj_iff_pos_itdEdgeMult`.
* Section 2, Figure 1 (`\label{fig:itd-example}`) and Section 3.2, Figure 2
  (`\label{fig:diamond-graph}`, `\label{usage:model checking option two}`):
  `card_edgeFinset_diamondGraph`, `diamondIPD`, `isValidIPD_diamondIPD`, `diamondIPDGraphIso`.
* Appendix A.3 (`\label{appendix:itd_file}`): `diamondJoinITD`, `isValidITD_diamondJoinITD`,
  `diamondJoinITDGraphIso`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09732

/-! ### 1. ITD Instruction Alphabet and Instruction Trees -/

/-- The instruction alphabet $\Sigma_k$ over label pool `Fin (k + 1)`. -/
inductive ITDInstruction (k : ℕ) : Type
  | leaf : ITDInstruction k
  | introVertex (u : Fin (k + 1)) : ITDInstruction k
  | forgetVertex (u : Fin (k + 1)) : ITDInstruction k
  | introEdge (u v : Fin (k + 1)) : ITDInstruction k
  | join : ITDInstruction k
  deriving DecidableEq, Repr

/-- An instruction in $\Sigma_k$ is valid when any `introEdge u v` instruction has distinct label
endpoints `u ≠ v`. -/
def IsValidInstruction {k : ℕ} : ITDInstruction k → Prop
  | .leaf => True
  | .introVertex _ => True
  | .forgetVertex _ => True
  | .introEdge u v => u ≠ v
  | .join => True

theorem isValidInstruction_def {k : ℕ} (inst : ITDInstruction k) :
    IsValidInstruction inst =
      match inst with
      | .leaf => True
      | .introVertex _ => True
      | .forgetVertex _ => True
      | .introEdge u v => u ≠ v
      | .join => True := rfl

@[simp]
theorem isValidInstruction_leaf {k : ℕ} :
    IsValidInstruction (.leaf : ITDInstruction k) := trivial

@[simp]
theorem isValidInstruction_introVertex {k : ℕ} (u : Fin (k + 1)) :
    IsValidInstruction (.introVertex u) := trivial

@[simp]
theorem isValidInstruction_forgetVertex {k : ℕ} (u : Fin (k + 1)) :
    IsValidInstruction (.forgetVertex u) := trivial

@[simp, grind =]
theorem isValidInstruction_introEdge_iff {k : ℕ} (u v : Fin (k + 1)) :
    IsValidInstruction (.introEdge u v) ↔ u ≠ v := Iff.rfl

@[simp]
theorem isValidInstruction_join {k : ℕ} :
    IsValidInstruction (.join : ITDInstruction k) := trivial

instance instDecidablePredIsValidInstruction {k : ℕ} :
    DecidablePred (@IsValidInstruction k)
  | .leaf => isTrue trivial
  | .introVertex _ => isTrue trivial
  | .forgetVertex _ => isTrue trivial
  | .introEdge u v => inferInstanceAs (Decidable (u ≠ v))
  | .join => isTrue trivial

/-- Rooted instruction trees over the instruction alphabet $\Sigma_k$. -/
inductive ITDTerm (k : ℕ) : Type
  | leaf : ITDTerm k
  | introVertex (u : Fin (k + 1)) (t : ITDTerm k) : ITDTerm k
  | forgetVertex (u : Fin (k + 1)) (t : ITDTerm k) : ITDTerm k
  | introEdge (u v : Fin (k + 1)) (t : ITDTerm k) : ITDTerm k
  | join (t₁ t₂ : ITDTerm k) : ITDTerm k
  deriving DecidableEq, Repr

/-- The instruction at the root of an instruction tree. -/
def rootInstruction {k : ℕ} : ITDTerm k → ITDInstruction k
  | .leaf => .leaf
  | .introVertex u _ => .introVertex u
  | .forgetVertex u _ => .forgetVertex u
  | .introEdge u v _ => .introEdge u v
  | .join _ _ => .join

@[simp, grind =]
theorem rootInstruction_leaf {k : ℕ} :
    rootInstruction (.leaf : ITDTerm k) = .leaf := rfl

@[simp, grind =]
theorem rootInstruction_introVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    rootInstruction (.introVertex u t) = .introVertex u := rfl

@[simp, grind =]
theorem rootInstruction_forgetVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    rootInstruction (.forgetVertex u t) = .forgetVertex u := rfl

@[simp, grind =]
theorem rootInstruction_introEdge {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    rootInstruction (.introEdge u v t) = .introEdge u v := rfl

@[simp, grind =]
theorem rootInstruction_join {k : ℕ} (t₁ t₂ : ITDTerm k) :
    rootInstruction (.join t₁ t₂) = .join := rfl

/-- Total number of instruction nodes in an instruction tree. -/
def numNodes {k : ℕ} : ITDTerm k → ℕ
  | .leaf => 1
  | .introVertex _ t => numNodes t + 1
  | .forgetVertex _ t => numNodes t + 1
  | .introEdge _ _ t => numNodes t + 1
  | .join t₁ t₂ => numNodes t₁ + numNodes t₂ + 1

@[simp, grind =]
theorem numNodes_leaf {k : ℕ} : numNodes (.leaf : ITDTerm k) = 1 := rfl

@[simp, grind =]
theorem numNodes_introVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    numNodes (.introVertex u t) = numNodes t + 1 := rfl

@[simp, grind =]
theorem numNodes_forgetVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    numNodes (.forgetVertex u t) = numNodes t + 1 := rfl

@[simp, grind =]
theorem numNodes_introEdge {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    numNodes (.introEdge u v t) = numNodes t + 1 := rfl

@[simp, grind =]
theorem numNodes_join {k : ℕ} (t₁ t₂ : ITDTerm k) :
    numNodes (.join t₁ t₂) = numNodes t₁ + numNodes t₂ + 1 := rfl

theorem numNodes_pos {k : ℕ} (τ : ITDTerm k) : 0 < numNodes τ := by
  cases τ <;> simp

/-- Inductively computed active-label set $B(t) \subseteq [k + 1]$ at the root of an ITD term. -/
def activeBag {k : ℕ} : ITDTerm k → Finset (Fin (k + 1))
  | .leaf => ∅
  | .introVertex u t => insert u (activeBag t)
  | .forgetVertex u t => (activeBag t).erase u
  | .introEdge _ _ t => activeBag t
  | .join t₁ _ => activeBag t₁

@[simp, grind =]
theorem activeBag_leaf {k : ℕ} : activeBag (.leaf : ITDTerm k) = ∅ := rfl

@[simp, grind =]
theorem activeBag_introVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    activeBag (.introVertex u t) = insert u (activeBag t) := rfl

@[simp, grind =]
theorem activeBag_forgetVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    activeBag (.forgetVertex u t) = (activeBag t).erase u := rfl

@[simp, grind =]
theorem activeBag_introEdge {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    activeBag (.introEdge u v t) = activeBag t := rfl

@[simp, grind =]
theorem activeBag_join {k : ℕ} (t₁ t₂ : ITDTerm k) :
    activeBag (.join t₁ t₂) = activeBag t₁ := rfl

/-- At every node of an instruction tree over $\Sigma_k$, the active-label bag has size at most
$k + 1$. -/
theorem card_activeBag_le {k : ℕ} (τ : ITDTerm k) :
    (activeBag τ).card ≤ k + 1 := by
  simpa using Finset.card_le_univ (activeBag τ)

/-- Local side-condition validity predicate characterizing $k$-instructive tree decompositions
($\mathrm{ITD}_k$):
* `introVertex u` introduces only an inactive label (`u ∉ activeBag t`);
* `forgetVertex u` forgets only an active label (`u ∈ activeBag t`);
* `introEdge u v` connects distinct active labels (`u ∈ activeBag t`, `v ∈ activeBag t`, `u ≠ v`);
* `join t₁ t₂` combines children with equal active-label sets (`activeBag t₁ = activeBag t₂`). -/
def IsValidITD {k : ℕ} : ITDTerm k → Prop
  | .leaf => True
  | .introVertex u t => u ∉ activeBag t ∧ IsValidITD t
  | .forgetVertex u t => u ∈ activeBag t ∧ IsValidITD t
  | .introEdge u v t => u ∈ activeBag t ∧ v ∈ activeBag t ∧ u ≠ v ∧ IsValidITD t
  | .join t₁ t₂ => activeBag t₁ = activeBag t₂ ∧ IsValidITD t₁ ∧ IsValidITD t₂

@[simp]
theorem isValidITD_leaf {k : ℕ} : IsValidITD (.leaf : ITDTerm k) := trivial

@[simp, grind =]
theorem isValidITD_introVertex_iff {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    IsValidITD (.introVertex u t) ↔ u ∉ activeBag t ∧ IsValidITD t := Iff.rfl

@[simp, grind =]
theorem isValidITD_forgetVertex_iff {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    IsValidITD (.forgetVertex u t) ↔ u ∈ activeBag t ∧ IsValidITD t := Iff.rfl

@[simp, grind =]
theorem isValidITD_introEdge_iff {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    IsValidITD (.introEdge u v t) ↔
      u ∈ activeBag t ∧ v ∈ activeBag t ∧ u ≠ v ∧ IsValidITD t := Iff.rfl

@[simp, grind =]
theorem isValidITD_join_iff {k : ℕ} (t₁ t₂ : ITDTerm k) :
    IsValidITD (.join t₁ t₂) ↔
      activeBag t₁ = activeBag t₂ ∧ IsValidITD t₁ ∧ IsValidITD t₂ := Iff.rfl

instance instDecidableIsValidITD {k : ℕ} : (τ : ITDTerm k) → Decidable (IsValidITD τ)
  | .leaf => isTrue trivial
  | .introVertex u t =>
      have : Decidable (IsValidITD t) := instDecidableIsValidITD t
      inferInstanceAs (Decidable (u ∉ activeBag t ∧ IsValidITD t))
  | .forgetVertex u t =>
      have : Decidable (IsValidITD t) := instDecidableIsValidITD t
      inferInstanceAs (Decidable (u ∈ activeBag t ∧ IsValidITD t))
  | .introEdge u v t =>
      have : Decidable (IsValidITD t) := instDecidableIsValidITD t
      inferInstanceAs (Decidable (u ∈ activeBag t ∧ v ∈ activeBag t ∧ u ≠ v ∧ IsValidITD t))
  | .join t₁ t₂ =>
      have : Decidable (IsValidITD t₁) := instDecidableIsValidITD t₁
      have : Decidable (IsValidITD t₂) := instDecidableIsValidITD t₂
      inferInstanceAs (Decidable (activeBag t₁ = activeBag t₂ ∧ IsValidITD t₁ ∧ IsValidITD t₂))

theorem IsValidITD.isValidInstruction_rootInstruction {k : ℕ} {τ : ITDTerm k}
    (h : IsValidITD τ) : IsValidInstruction (rootInstruction τ) := by
  cases τ with
  | leaf => trivial
  | introVertex _ _ => trivial
  | forgetVertex _ _ => trivial
  | introEdge _ _ _ => exact h.2.2.1
  | join _ _ => trivial

/-- Join-free instruction trees (unary instruction chains). -/
def IsJoinFree {k : ℕ} : ITDTerm k → Prop
  | .leaf => True
  | .introVertex _ t => IsJoinFree t
  | .forgetVertex _ t => IsJoinFree t
  | .introEdge _ _ t => IsJoinFree t
  | .join _ _ => False

@[simp]
theorem isJoinFree_leaf {k : ℕ} : IsJoinFree (.leaf : ITDTerm k) := trivial

@[simp, grind =]
theorem isJoinFree_introVertex_iff {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    IsJoinFree (.introVertex u t) ↔ IsJoinFree t := Iff.rfl

@[simp, grind =]
theorem isJoinFree_forgetVertex_iff {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    IsJoinFree (.forgetVertex u t) ↔ IsJoinFree t := Iff.rfl

@[simp, grind =]
theorem isJoinFree_introEdge_iff {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    IsJoinFree (.introEdge u v t) ↔ IsJoinFree t := Iff.rfl

@[simp]
theorem not_isJoinFree_join {k : ℕ} (t₁ t₂ : ITDTerm k) :
    ¬IsJoinFree (.join t₁ t₂) := not_false

instance instDecidableIsJoinFree {k : ℕ} : (τ : ITDTerm k) → Decidable (IsJoinFree τ)
  | .leaf => isTrue trivial
  | .introVertex _ t => instDecidableIsJoinFree t
  | .forgetVertex _ t => instDecidableIsJoinFree t
  | .introEdge _ _ t => instDecidableIsJoinFree t
  | .join _ _ => isFalse not_false

/-- Join-free valid instruction trees ($k$-instructive path decompositions,
$\mathrm{IPD}_k \subseteq \mathrm{ITD}_k$). -/
def IsValidIPD {k : ℕ} (τ : ITDTerm k) : Prop :=
  IsValidITD τ ∧ IsJoinFree τ

theorem isValidIPD_def {k : ℕ} (τ : ITDTerm k) :
    IsValidIPD τ = (IsValidITD τ ∧ IsJoinFree τ) := rfl

@[grind =]
theorem isValidIPD_iff {k : ℕ} (τ : ITDTerm k) :
    IsValidIPD τ ↔ IsValidITD τ ∧ IsJoinFree τ := Iff.rfl

theorem IsValidIPD.isValidITD {k : ℕ} {τ : ITDTerm k} (h : IsValidIPD τ) :
    IsValidITD τ := h.1

theorem IsValidIPD.isJoinFree {k : ℕ} {τ : ITDTerm k} (h : IsValidIPD τ) :
    IsJoinFree τ := h.2

instance instDecidableIsValidIPD {k : ℕ} (τ : ITDTerm k) : Decidable (IsValidIPD τ) :=
  inferInstanceAs (Decidable (IsValidITD τ ∧ IsJoinFree τ))

@[simp]
theorem isValidIPD_leaf {k : ℕ} : IsValidIPD (.leaf : ITDTerm k) := ⟨trivial, trivial⟩

@[simp, grind =]
theorem isValidIPD_introVertex_iff {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    IsValidIPD (.introVertex u t) ↔ u ∉ activeBag t ∧ IsValidIPD t := by
  simp [IsValidIPD, and_assoc]

@[simp, grind =]
theorem isValidIPD_forgetVertex_iff {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    IsValidIPD (.forgetVertex u t) ↔ u ∈ activeBag t ∧ IsValidIPD t := by
  simp [IsValidIPD, and_assoc]

@[simp, grind =]
theorem isValidIPD_introEdge_iff {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    IsValidIPD (.introEdge u v t) ↔
      u ∈ activeBag t ∧ v ∈ activeBag t ∧ u ≠ v ∧ IsValidIPD t := by
  simp [IsValidIPD, and_assoc]

@[simp]
theorem not_isValidIPD_join {k : ℕ} (t₁ t₂ : ITDTerm k) :
    ¬IsValidIPD (.join t₁ t₂) := by
  simp [IsValidIPD]

/-! ### 2. Bottom-Up Graph Evaluation $G(\tau)$ -/

/-- For a vertex `x` in the left child of a `join` node, searches for a label `u : Fin (k + 1)`
that maps to `x` in `ℓ₁` and is active in `ℓ₂`, returning the corresponding vertex in `V₂`. -/
def findJoinRight {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁]
    (ℓ₁ : Fin (k + 1) → Option V₁) (ℓ₂ : Fin (k + 1) → Option V₂) (x : V₁) : Option V₂ :=
  (List.finRange (k + 1)).findSome? (fun u => if ℓ₁ u = some x then ℓ₂ u else none)

private theorem findSome?_eq_some_imp {α β : Type*} :
    ∀ {l : List α} {f : α → Option β} {b : β},
      l.findSome? f = some b → ∃ a ∈ l, f a = some b
  | [], _, _, h => by simp at h
  | a :: l, f, b, h => by
      simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | none =>
          rw [hfa] at h
          rcases findSome?_eq_some_imp h with ⟨a', ha', hfa'⟩
          exact ⟨a', List.mem_cons_of_mem a ha', hfa'⟩
      | some b' =>
          rw [hfa] at h
          injection h with hbb'
          subst hbb'
          exact ⟨a, List.mem_cons_self, hfa⟩

/-- `findJoinRight ℓ₁ ℓ₂ x` is `none` if and only if no label assigned to `x` in `ℓ₁` is active in
`ℓ₂`. -/
theorem findJoinRight_eq_none_iff {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁]
    (ℓ₁ : Fin (k + 1) → Option V₁) (ℓ₂ : Fin (k + 1) → Option V₂) (x : V₁) :
    findJoinRight ℓ₁ ℓ₂ x = none ↔ ∀ u : Fin (k + 1), ℓ₁ u = some x → ℓ₂ u = none := by
  unfold findJoinRight
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h u hu
    have hmem : u ∈ List.finRange (k + 1) := List.mem_finRange u
    have h1 := h u hmem
    simpa [hu] using h1
  · intro h u _
    by_cases hu : ℓ₁ u = some x
    · simp [hu, h u hu]
    · simp [hu]

private theorem findJoinRight_eq_some_iff {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁]
    (ℓ₁ : Fin (k + 1) → Option V₁) (ℓ₂ : Fin (k + 1) → Option V₂)
    (h_inj₁ : ∀ {u₁ u₂ : Fin (k + 1)} {z : V₁}, ℓ₁ u₁ = some z → ℓ₁ u₂ = some z → u₁ = u₂)
    (x : V₁) (y : V₂) :
    findJoinRight ℓ₁ ℓ₂ x = some y ↔ ∃ u : Fin (k + 1), ℓ₁ u = some x ∧ ℓ₂ u = some y := by
  constructor
  · intro h
    rcases findSome?_eq_some_imp h with ⟨u, _, hu⟩
    by_cases h1 : ℓ₁ u = some x
    · simp only [h1, ↓reduceIte] at hu
      exact ⟨u, h1, hu⟩
    · simp only [h1, ↓reduceIte, reduceCtorEq] at hu
  · rintro ⟨u, hu₁, hu₂⟩
    cases hfind : findJoinRight ℓ₁ ℓ₂ x with
    | none =>
        have hnone := (findJoinRight_eq_none_iff ℓ₁ ℓ₂ x).mp hfind u hu₁
        rw [hnone] at hu₂
        cases hu₂
    | some y' =>
        rcases findSome?_eq_some_imp hfind with ⟨u', _, hu'⟩
        by_cases h1 : ℓ₁ u' = some x
        · simp only [h1, ↓reduceIte] at hu'
          have huu' : u' = u := h_inj₁ h1 hu₁
          subst huu'
          rw [hu'] at hu₂
          exact hu₂
        · simp only [h1, ↓reduceIte, reduceCtorEq] at hu'

/-- Bundled vertex carrier and active-label partial map for bottom-up ITD evaluation. -/
structure ITDEvalBundle (k : ℕ) where
  /-- Current vertex type created so far at the instruction node. -/
  Vert : Type
  /-- Decidable equality on the current vertex type. -/
  instDecidableEq : DecidableEq Vert
  /-- Finiteness of the current vertex type. -/
  instFintype : Fintype Vert
  /-- Partial active-label assignment mapping each active label in `Fin (k + 1)` to its vertex. -/
  labelMap : Fin (k + 1) → Option Vert
  /-- Distinct active labels denote distinct vertices. -/
  labelMap_injective : ∀ {u₁ u₂ : Fin (k + 1)} {x : Vert},
    labelMap u₁ = some x → labelMap u₂ = some x → u₁ = u₂

attribute [local instance] ITDEvalBundle.instDecidableEq ITDEvalBundle.instFintype

/-- Injection of the left child's vertex set into the vertex set of a `join` node, identifying
vertices that share an active label with the right child. -/
def inlJoinBundle {k : ℕ} (B₁ B₂ : ITDEvalBundle k) (x : B₁.Vert) :
    { z : B₁.Vert // findJoinRight B₁.labelMap B₂.labelMap z = none } ⊕ B₂.Vert :=
  match h : findJoinRight B₁.labelMap B₂.labelMap x with
  | none => Sum.inl ⟨x, h⟩
  | some y => Sum.inr y

private theorem inlJoinBundle_eq_inl_iff {k : ℕ} (B₁ B₂ : ITDEvalBundle k)
    (x : B₁.Vert) (z : { z : B₁.Vert // findJoinRight B₁.labelMap B₂.labelMap z = none }) :
    inlJoinBundle B₁ B₂ x = Sum.inl z ↔ x = z.1 := by
  unfold inlJoinBundle
  split
  · next h =>
      simp only [Sum.inl.injEq, Subtype.ext_iff]
  · next y h =>
      simp only [reduceCtorEq, false_iff]
      intro hxz
      subst hxz
      rw [z.2] at h
      cases h

private theorem inlJoinBundle_eq_inr_iff {k : ℕ} (B₁ B₂ : ITDEvalBundle k)
    (x : B₁.Vert) (y : B₂.Vert) :
    inlJoinBundle B₁ B₂ x = Sum.inr y ↔
      ∃ u : Fin (k + 1), B₁.labelMap u = some x ∧ B₂.labelMap u = some y := by
  rw [← findJoinRight_eq_some_iff B₁.labelMap B₂.labelMap B₁.labelMap_injective x y]
  unfold inlJoinBundle
  split
  · next h =>
      simp [h]
  · next y' h =>
      simp [h]

private theorem inlJoinBundle_injective {k : ℕ} (B₁ B₂ : ITDEvalBundle k) :
    Function.Injective (inlJoinBundle B₁ B₂) := by
  intro x₁ x₂ h
  cases h₁ : inlJoinBundle B₁ B₂ x₁ with
  | inl z =>
      have hx₁ : x₁ = z.1 := (inlJoinBundle_eq_inl_iff B₁ B₂ x₁ z).mp h₁
      have hx₂ : x₂ = z.1 := (inlJoinBundle_eq_inl_iff B₁ B₂ x₂ z).mp (h.symm.trans h₁)
      exact hx₁.trans hx₂.symm
  | inr y =>
      rcases (inlJoinBundle_eq_inr_iff B₁ B₂ x₁ y).mp h₁ with ⟨u₁, hu₁, hy₁⟩
      rcases (inlJoinBundle_eq_inr_iff B₁ B₂ x₂ y).mp (h.symm.trans h₁) with ⟨u₂, hu₂, hy₂⟩
      have hu : u₁ = u₂ := B₂.labelMap_injective hy₁ hy₂
      subst hu
      have hx : some x₁ = some x₂ := hu₁.symm.trans hu₂
      exact Option.some.inj hx

/-- Recursive bottom-up construction of the vertex carrier and active-label partial map. -/
def itdEvalBundle {k : ℕ} : ITDTerm k → ITDEvalBundle k
  | .leaf =>
    { Vert := Empty
      instDecidableEq := inferInstance
      instFintype := inferInstance
      labelMap := fun _ => none
      labelMap_injective := by
        intro _ _ _ h₁
        cases h₁ }
  | .introVertex u t =>
    let B := itdEvalBundle t
    { Vert := Option B.Vert
      instDecidableEq := inferInstance
      instFintype := inferInstance
      labelMap := fun w => if w = u then some none else (B.labelMap w).map Option.some
      labelMap_injective := by
        intro u₁ u₂ x h₁ h₂
        by_cases hu₁ : u₁ = u <;> by_cases hu₂ : u₂ = u
        · exact hu₁.trans hu₂.symm
        · simp only [hu₁, hu₂, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
          subst h₁
          rcases h₂ with ⟨y, _, ⟨⟩⟩
        · simp only [hu₁, hu₂, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
          subst h₂
          rcases h₁ with ⟨y, _, ⟨⟩⟩
        · simp only [hu₁, hu₂, ↓reduceIte, Option.map_eq_some_iff] at h₁ h₂
          rcases h₁ with ⟨y₁, hy₁, rfl⟩
          rcases h₂ with ⟨y₂, hy₂, hsome⟩
          cases hsome
          exact B.labelMap_injective hy₁ hy₂ }
  | .forgetVertex u t =>
    let B := itdEvalBundle t
    { Vert := B.Vert
      instDecidableEq := B.instDecidableEq
      instFintype := B.instFintype
      labelMap := fun w => if w = u then none else B.labelMap w
      labelMap_injective := by
        intro u₁ u₂ x h₁ h₂
        by_cases hu₁ : u₁ = u
        · simp [hu₁] at h₁
        · by_cases hu₂ : u₂ = u
          · simp [hu₂] at h₂
          · simp only [hu₁, hu₂, ↓reduceIte] at h₁ h₂
            exact B.labelMap_injective h₁ h₂ }
  | .introEdge _ _ t => itdEvalBundle t
  | .join t₁ t₂ =>
    let B₁ := itdEvalBundle t₁
    let B₂ := itdEvalBundle t₂
    { Vert := { z : B₁.Vert // findJoinRight B₁.labelMap B₂.labelMap z = none } ⊕ B₂.Vert
      instDecidableEq := inferInstance
      instFintype := inferInstance
      labelMap := fun w => (B₁.labelMap w).map (inlJoinBundle B₁ B₂)
      labelMap_injective := by
        intro u₁ u₂ x h₁ h₂
        simp only [Option.map_eq_some_iff] at h₁ h₂
        rcases h₁ with ⟨x₁, hx₁, rfl⟩
        rcases h₂ with ⟨x₂, hx₂, hEq⟩
        have hx : x₁ = x₂ := inlJoinBundle_injective B₁ B₂ hEq.symm
        subst hx
        exact B₁.labelMap_injective hx₁ hx₂ }

/-- The vertex set $V_{\mathrm{curr}}(\tau)$ constructed by bottom-up evaluation of an ITD term
$\tau$. -/
abbrev ITDVert {k : ℕ} (τ : ITDTerm k) : Type :=
  (itdEvalBundle τ).Vert

instance instDecidableEqITDVert {k : ℕ} (τ : ITDTerm k) : DecidableEq (ITDVert τ) :=
  (itdEvalBundle τ).instDecidableEq

instance instFintypeITDVert {k : ℕ} (τ : ITDTerm k) : Fintype (ITDVert τ) :=
  (itdEvalBundle τ).instFintype

/-- The active-label partial map $\ell_\tau : [k + 1] \rightharpoonup V_{\mathrm{curr}}(\tau)$ at
the root of an ITD term $\tau$. -/
def labelMap {k : ℕ} (τ : ITDTerm k) : Fin (k + 1) → Option (ITDVert τ) :=
  (itdEvalBundle τ).labelMap

/-- Injection of the left child's vertex set into `ITDVert (.join t₁ t₂)`, identifying vertices
that share an active label with the right child. -/
def inlJoin {k : ℕ} (t₁ t₂ : ITDTerm k) : ITDVert t₁ → ITDVert (.join t₁ t₂) :=
  inlJoinBundle (itdEvalBundle t₁) (itdEvalBundle t₂)

/-- Injection of the right child's vertex set into `ITDVert (.join t₁ t₂)`. -/
def inrJoin {k : ℕ} (t₁ t₂ : ITDTerm k) : ITDVert t₂ → ITDVert (.join t₁ t₂) :=
  Sum.inr

@[simp, grind =]
theorem labelMap_leaf {k : ℕ} (u : Fin (k + 1)) :
    labelMap (.leaf : ITDTerm k) u = none := rfl

@[simp, grind =]
theorem labelMap_introVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) (w : Fin (k + 1)) :
    labelMap (.introVertex u t) w =
      if w = u then some none else (labelMap t w).map Option.some := rfl

@[simp, grind =]
theorem labelMap_forgetVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) (w : Fin (k + 1)) :
    labelMap (.forgetVertex u t) w =
      if w = u then none else labelMap t w := rfl

@[simp, grind =]
theorem labelMap_introEdge {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) (w : Fin (k + 1)) :
    labelMap (.introEdge u v t) w = labelMap t w := rfl

@[simp, grind =]
theorem labelMap_join_inl {k : ℕ} (t₁ t₂ : ITDTerm k) (w : Fin (k + 1)) :
    labelMap (.join t₁ t₂) w = (labelMap t₁ w).map (inlJoin t₁ t₂) := rfl

/-- Distinct active labels denote distinct current vertices: `labelMap τ` is partial-injective for
every instruction term `τ`. -/
theorem labelMap_injective {k : ℕ} (τ : ITDTerm k) {u₁ u₂ : Fin (k + 1)} {x : ITDVert τ}
    (h₁ : labelMap τ u₁ = some x) (h₂ : labelMap τ u₂ = some x) : u₁ = u₂ :=
  (itdEvalBundle τ).labelMap_injective h₁ h₂

/-- The domain of the partial map `labelMap τ` is exactly the active-label bag `activeBag τ`. -/
@[simp, grind =]
theorem isSome_labelMap_iff {k : ℕ} (τ : ITDTerm k) (u : Fin (k + 1)) :
    (labelMap τ u).isSome ↔ u ∈ activeBag τ := by
  induction τ generalizing u with
  | leaf =>
      simp
  | introVertex v t ih =>
      change (if u = v then (some none : Option (Option (ITDVert t)))
        else (labelMap t u).map Option.some).isSome = true ↔ u ∈ insert v (activeBag t)
      by_cases h : u = v <;> simp [h, ih u]
  | forgetVertex v t ih =>
      rw [labelMap_forgetVertex, activeBag_forgetVertex, Finset.mem_erase]
      by_cases h : u = v
      · simp [h, Option.isSome]
      · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
        exact ih u
  | introEdge v₁ v₂ t ih =>
      exact ih u
  | join t₁ t₂ ih₁ _ =>
      rw [labelMap_join_inl, activeBag_join, Option.isSome_map]
      exact ih₁ u

@[simp, grind =]
theorem labelMap_eq_none_iff {k : ℕ} (τ : ITDTerm k) (u : Fin (k + 1)) :
    labelMap τ u = none ↔ u ∉ activeBag τ := by
  rw [← Option.not_isSome_iff_eq_none, isSome_labelMap_iff]

theorem inlJoin_injective {k : ℕ} (t₁ t₂ : ITDTerm k) :
    Function.Injective (inlJoin t₁ t₂) :=
  inlJoinBundle_injective (itdEvalBundle t₁) (itdEvalBundle t₂)

theorem inrJoin_injective {k : ℕ} (t₁ t₂ : ITDTerm k) :
    Function.Injective (inrJoin t₁ t₂) :=
  Sum.inr_injective

/-- Under `join t₁ t₂`, a vertex `x` from `t₁` and a vertex `y` from `t₂` are merged if and only
if they carry the same active label `u : Fin (k + 1)`. -/
@[simp, grind =]
theorem inlJoin_eq_inrJoin_iff {k : ℕ} (t₁ t₂ : ITDTerm k)
    (x : ITDVert t₁) (y : ITDVert t₂) :
    inlJoin t₁ t₂ x = inrJoin t₁ t₂ y ↔
      ∃ u : Fin (k + 1), labelMap t₁ u = some x ∧ labelMap t₂ u = some y :=
  inlJoinBundle_eq_inr_iff (itdEvalBundle t₁) (itdEvalBundle t₂) x y

/-- Under `join t₁ t₂`, `inlJoin t₁ t₂ x = Sum.inl z` holds if and only if `x = z.1`. -/
theorem inlJoin_eq_inl_iff {k : ℕ} (t₁ t₂ : ITDTerm k) (x : ITDVert t₁)
    (z : { z : ITDVert t₁ // findJoinRight (labelMap t₁) (labelMap t₂) z = none }) :
    inlJoin t₁ t₂ x = Sum.inl z ↔ x = z.1 :=
  inlJoinBundle_eq_inl_iff (itdEvalBundle t₁) (itdEvalBundle t₂) x z

/-- `findJoinRight (labelMap t₁) (labelMap t₂) x = some y` holds if and only if some label `u`
maps to `x` in `t₁` and to `y` in `t₂`. -/
theorem findJoinRight_labelMap_eq_some_iff {k : ℕ} (t₁ t₂ : ITDTerm k)
    (x : ITDVert t₁) (y : ITDVert t₂) :
    findJoinRight (labelMap t₁) (labelMap t₂) x = some y ↔
      ∃ u : Fin (k + 1), labelMap t₁ u = some x ∧ labelMap t₂ u = some y :=
  findJoinRight_eq_some_iff (labelMap t₁) (labelMap t₂) (labelMap_injective t₁) x y

/-- Under `join t₁ t₂`, `inlJoin t₁ t₂ x = Sum.inr y` holds if and only if `findJoinRight` pairs
`x` with `y`. -/
theorem inlJoin_eq_inr_iff_findJoinRight {k : ℕ} (t₁ t₂ : ITDTerm k)
    (x : ITDVert t₁) (y : ITDVert t₂) :
    inlJoin t₁ t₂ x = Sum.inr y ↔ findJoinRight (labelMap t₁) (labelMap t₂) x = some y :=
  (inlJoin_eq_inrJoin_iff t₁ t₂ x y).trans (findJoinRight_labelMap_eq_some_iff t₁ t₂ x y).symm

/-- Every vertex of `join t₁ t₂` comes from either the left child `t₁` or the right child `t₂`. -/
theorem range_inlJoin_union_range_inrJoin {k : ℕ} (t₁ t₂ : ITDTerm k) :
    Set.range (inlJoin t₁ t₂) ∪ Set.range (inrJoin t₁ t₂) = Set.univ := by
  ext z
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  cases z with
  | inl x =>
      left
      refine ⟨x.1, ?_⟩
      exact (inlJoinBundle_eq_inl_iff (itdEvalBundle t₁) (itdEvalBundle t₂) x.1 x).mpr rfl
  | inr y =>
      right
      exact ⟨y, rfl⟩

/-- When `t₁` and `t₂` have the same active-label bag, the active-label map after `join t₁ t₂`
agrees with the active-label map of `t₂` composed with `inrJoin t₁ t₂`. -/
theorem labelMap_join_inr {k : ℕ} (t₁ t₂ : ITDTerm k)
    (hbag : activeBag t₁ = activeBag t₂) (w : Fin (k + 1)) :
    labelMap (.join t₁ t₂) w = (labelMap t₂ w).map (inrJoin t₁ t₂) := by
  simp only [labelMap_join_inl]
  by_cases hw : w ∈ activeBag t₁
  · have hw₁ : (labelMap t₁ w).isSome := (isSome_labelMap_iff t₁ w).mpr hw
    have hw₂ : (labelMap t₂ w).isSome := (isSome_labelMap_iff t₂ w).mpr (hbag ▸ hw)
    rcases Option.isSome_iff_exists.mp hw₁ with ⟨x, hx⟩
    rcases Option.isSome_iff_exists.mp hw₂ with ⟨y, hy⟩
    rw [hx, hy, Option.map_some, Option.map_some]
    exact congrArg some ((inlJoin_eq_inrJoin_iff t₁ t₂ x y).mpr ⟨w, hx, hy⟩)
  · have hw₁ : labelMap t₁ w = none := (labelMap_eq_none_iff t₁ w).mpr hw
    have hw₂ : labelMap t₂ w = none := (labelMap_eq_none_iff t₂ w).mpr (hbag ▸ hw)
    simp [hw₁, hw₂]

theorem card_itdVert_leaf {k : ℕ} :
    Fintype.card (ITDVert (.leaf : ITDTerm k)) = 0 :=
  Fintype.card_empty

theorem card_itdVert_introVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    Fintype.card (ITDVert (.introVertex u t)) = Fintype.card (ITDVert t) + 1 :=
  Fintype.card_option

theorem card_itdVert_forgetVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    Fintype.card (ITDVert (.forgetVertex u t)) = Fintype.card (ITDVert t) := rfl

theorem card_itdVert_introEdge {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    Fintype.card (ITDVert (.introEdge u v t)) = Fintype.card (ITDVert t) := rfl

/-- The number of currently active labels never exceeds the number of vertices created so far. -/
theorem card_activeBag_le_card_itdVert {k : ℕ} (τ : ITDTerm k) :
    (activeBag τ).card ≤ Fintype.card (ITDVert τ) := by
  let f : activeBag τ → ITDVert τ := fun u =>
    (labelMap τ u.1).get ((isSome_labelMap_iff τ u.1).mpr u.2)
  have hf : Function.Injective f := by
    intro u₁ u₂ h
    apply Subtype.ext
    have h₁ : labelMap τ u₁.1 = some (f u₁) := Option.eq_some_of_isSome _
    have h₂ : labelMap τ u₂.1 = some (f u₂) := Option.eq_some_of_isSome _
    rw [h] at h₁
    exact labelMap_injective τ h₁ h₂
  simpa using Fintype.card_le_of_injective f hf

/-- Joining two subcomputations with equal active-label bag identifies the `|B(t₁)|` shared active
vertices, yielding `|V(t₁)| + |V(t₂)| - |B(t₁)|` vertices in total. -/
theorem card_itdVert_join {k : ℕ} (t₁ t₂ : ITDTerm k)
    (hbag : activeBag t₁ = activeBag t₂) :
    Fintype.card (ITDVert (.join t₁ t₂)) =
      Fintype.card (ITDVert t₁) + Fintype.card (ITDVert t₂) - (activeBag t₁).card := by
  change Fintype.card
    ({ z : ITDVert t₁ //
        findJoinRight (labelMap t₁) (labelMap t₂) z = none } ⊕ ITDVert t₂) = _
  rw [Fintype.card_sum]
  let p : ITDVert t₁ → Prop :=
    fun z => findJoinRight (labelMap t₁) (labelMap t₂) z = none
  have hcompl : Fintype.card { z : ITDVert t₁ // p z } +
      Fintype.card { z : ITDVert t₁ // ¬p z } = Fintype.card (ITDVert t₁) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl p)
  have hact : Fintype.card { z : ITDVert t₁ // ¬p z } = (activeBag t₁).card := by
    rw [← Fintype.card_coe (activeBag t₁)]
    refine Fintype.card_congr
      { toFun := fun z =>
          have hz : ∃ u : Fin (k + 1), labelMap t₁ u = some z.1 := by
            by_contra hno
            push Not at hno
            apply z.2
            exact (findJoinRight_eq_none_iff (labelMap t₁) (labelMap t₂) z.1).mpr
              (fun u hu => False.elim (hno u hu))
          ⟨Classical.choose hz,
            (isSome_labelMap_iff t₁ _).mp (by rw [Classical.choose_spec hz]; rfl)⟩
        invFun := fun u =>
          ⟨(labelMap t₁ u.1).get ((isSome_labelMap_iff t₁ u.1).mpr u.2), by
            intro hnone
            have hu₁ : labelMap t₁ u.1 =
                some ((labelMap t₁ u.1).get ((isSome_labelMap_iff t₁ u.1).mpr u.2)) :=
              Option.eq_some_of_isSome _
            have hu₂ : labelMap t₂ u.1 = none :=
              (findJoinRight_eq_none_iff (labelMap t₁) (labelMap t₂) _).mp hnone u.1 hu₁
            have hmem₂ : u.1 ∉ activeBag t₂ := (labelMap_eq_none_iff t₂ u.1).mp hu₂
            exact hmem₂ (hbag ▸ u.2)⟩
        left_inv := by
          intro z
          apply Subtype.ext
          dsimp
          generalize_proofs hz hget
          have hspec : labelMap t₁ (Classical.choose hz) = some z.1 :=
            Classical.choose_spec hz
          simp [hspec]
        right_inv := by
          intro u
          apply Subtype.ext
          dsimp
          generalize_proofs hget hz
          have hspec : labelMap t₁ (Classical.choose hz) =
              some ((labelMap t₁ u.1).get hget) := Classical.choose_spec hz
          have hu₁ : labelMap t₁ u.1 = some ((labelMap t₁ u.1).get hget) :=
            Option.eq_some_of_isSome _
          exact labelMap_injective t₁ hspec hu₁ }
  dsimp only [p] at hcompl
  rw [← hcompl, hact]
  omega

/-- Computable list enumeration of all vertices in `ITDVert τ`. -/
def itdVertList {k : ℕ} : (τ : ITDTerm k) → List (ITDVert τ)
  | .leaf => []
  | .introVertex _ t => none :: (itdVertList t).map Option.some
  | .forgetVertex _ t => itdVertList t
  | .introEdge _ _ t => itdVertList t
  | .join t₁ t₂ =>
      (itdVertList t₁).filterMap
        (fun x =>
          match h : findJoinRight (itdEvalBundle t₁).labelMap (itdEvalBundle t₂).labelMap x with
          | none => some (Sum.inl ⟨x, h⟩)
          | some _ => none) ++
      (itdVertList t₂).map Sum.inr

theorem mem_itdVertList {k : ℕ} (τ : ITDTerm k) (x : ITDVert τ) :
    x ∈ itdVertList τ := by
  induction τ with
  | leaf => exact Empty.elim x
  | introVertex _ t ih =>
      cases x with
      | none => exact List.mem_cons_self
      | some y => exact List.mem_cons_of_mem none (List.mem_map_of_mem (ih y))
  | forgetVertex _ _ ih => exact ih x
  | introEdge _ _ _ ih => exact ih x
  | join t₁ t₂ ih₁ ih₂ =>
      revert x
      intro (x : { z : ITDVert t₁ //
        findJoinRight (itdEvalBundle t₁).labelMap (itdEvalBundle t₂).labelMap z = none } ⊕
        ITDVert t₂)
      change x ∈ (itdVertList t₁).filterMap
        (fun x =>
          match h : findJoinRight (itdEvalBundle t₁).labelMap (itdEvalBundle t₂).labelMap x with
          | none => some (Sum.inl ⟨x, h⟩)
          | some _ => none) ++
        (itdVertList t₂).map Sum.inr
      cases x with
      | inl z =>
          apply List.mem_append_left
          rw [List.mem_filterMap]
          refine ⟨z.1, ih₁ z.1, ?_⟩
          split
          · rfl
          · next y h =>
              exact False.elim (Option.some_ne_none y (h.symm.trans z.2))
      | inr y =>
          apply List.mem_append_right
          exact List.mem_map_of_mem (ih₂ y)

/-- Bottom-up multigraph edge-multiplicity semantics of an ITD term $\tau$:
* `leaf` starts with multiplicity `0`;
* `introVertex` adds an isolated vertex `none` and preserves multiplicities on `some x`, `some y`;
* `forgetVertex` preserves all edge multiplicities;
* `introEdge u v` increments the multiplicity between the vertices labeled `u` and `v` by `1`
  when both labels are active and denote distinct vertices;
* `join t₁ t₂` sums the edge multiplicities from both branches after merging shared active
  vertices. -/
def itdEdgeMult {k : ℕ} : (τ : ITDTerm k) → ITDVert τ → ITDVert τ → ℕ
  | .leaf, a, _ => Empty.elim a
  | .introVertex _ t, a, b =>
      match a, b with
      | some x, some y => itdEdgeMult t x y
      | _, _ => 0
  | .forgetVertex _ t, a, b => itdEdgeMult t a b
  | .introEdge u v t, (a : ITDVert t), (b : ITDVert t) =>
      have : DecidableEq (ITDVert t) := instDecidableEqITDVert t
      itdEdgeMult t a b +
        if a ≠ b ∧
            ((labelMap t u = some a ∧ labelMap t v = some b) ∨
              (labelMap t u = some b ∧ labelMap t v = some a))
        then 1 else 0
  | .join t₁ t₂, a, b =>
      (Finset.univ.sum fun x₁ : ITDVert t₁ =>
        Finset.univ.sum fun y₁ : ITDVert t₁ =>
          if inlJoin t₁ t₂ x₁ = a ∧ inlJoin t₁ t₂ y₁ = b then itdEdgeMult t₁ x₁ y₁ else 0) +
      (Finset.univ.sum fun x₂ : ITDVert t₂ =>
        Finset.univ.sum fun y₂ : ITDVert t₂ =>
          if inrJoin t₁ t₂ x₂ = a ∧ inrJoin t₁ t₂ y₂ = b then itdEdgeMult t₂ x₂ y₂ else 0)

/-- Multiplicity in the bottom-up multigraph `itdEdgeMult τ` is symmetric in its two endpoints. -/
theorem itdEdgeMult_symm {k : ℕ} (τ : ITDTerm k) (a b : ITDVert τ) :
    itdEdgeMult τ a b = itdEdgeMult τ b a := by
  induction τ with
  | leaf => exact Empty.elim a
  | introVertex u t ih =>
      cases a <;> cases b <;> simp [itdEdgeMult, ih]
  | forgetVertex u t ih =>
      exact ih a b
  | introEdge u v t ih =>
      revert a b
      intro (a : ITDVert t) (b : ITDVert t)
      simp only [itdEdgeMult, ih a b]
      congr 1
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact False.elim (h₂ ⟨h₁.1.symm, h₁.2.symm⟩)
      · exact False.elim (h₁ ⟨h₂.1.symm, h₂.2.symm⟩)
      · rfl
  | join t₁ t₂ ih₁ ih₂ =>
      simp only [itdEdgeMult]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [ih₁ y₁ x₁]
        split_ifs with h₁ h₂ h₂
        · rfl
        · exact False.elim (h₂ ⟨h₁.2, h₁.1⟩)
        · exact False.elim (h₁ ⟨h₂.2, h₂.1⟩)
        · rfl
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        rw [ih₂ y₂ x₂]
        split_ifs with h₁ h₂ h₂
        · rfl
        · exact False.elim (h₂ ⟨h₁.2, h₁.1⟩)
        · exact False.elim (h₁ ⟨h₂.2, h₂.1⟩)
        · rfl

@[simp, grind =]
theorem itdEdgeMult_self {k : ℕ} (τ : ITDTerm k) (a : ITDVert τ) :
    itdEdgeMult τ a a = 0 := by
  induction τ with
  | leaf => exact Empty.elim a
  | introVertex u t ih =>
      cases a with
      | none => rfl
      | some x => exact ih x
  | forgetVertex u t ih =>
      exact ih a
  | introEdge u v t ih =>
      revert a
      intro (a : ITDVert t)
      simp [itdEdgeMult, ih a]
  | join t₁ t₂ ih₁ ih₂ =>
      simp only [itdEdgeMult, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_univ,
        true_imp_iff, ite_eq_right_iff]
      refine ⟨fun x₁ y₁ ⟨hx₁, hy₁⟩ => ?_, fun x₂ y₂ ⟨hx₂, hy₂⟩ => ?_⟩
      · have hxy : x₁ = y₁ := inlJoin_injective t₁ t₂ (hx₁.trans hy₁.symm)
        subst hxy
        exact ih₁ x₁
      · have hxy : x₂ = y₂ := inrJoin_injective t₁ t₂ (hx₂.trans hy₂.symm)
        subst hxy
        exact ih₂ x₂

/-- The underlying simple graph $G(\tau)$ obtained by bottom-up evaluation of an ITD term $\tau$
(suppressing parallel-edge multiplicities). -/
def itdGraph {k : ℕ} : (τ : ITDTerm k) → SimpleGraph (ITDVert τ)
  | .leaf => ⊥
  | .introVertex _ t =>
    { Adj := fun a b => ∃ x y : ITDVert t, a = some x ∧ b = some y ∧ (itdGraph t).Adj x y
      symm := ⟨by
        rintro _ _ ⟨x, y, rfl, rfl, h⟩
        exact ⟨y, x, rfl, rfl, (itdGraph t).adj_symm h⟩⟩
      loopless := ⟨by
        rintro _ ⟨x, y, rfl, hsome, h⟩
        cases hsome
        exact (itdGraph t).loopless.irrefl x h⟩ }
  | .forgetVertex _ t => itdGraph t
  | .introEdge u v t =>
    { Adj := fun a b =>
        (itdGraph t).Adj a b ∨
          (∃ x y : ITDVert t,
            labelMap t u = some x ∧ labelMap t v = some y ∧ x ≠ y ∧
              ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
      symm := ⟨by
        rintro a b (h | ⟨x, y, hu, hv, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact Or.inl ((itdGraph t).adj_symm h)
        · exact Or.inr ⟨a, b, hu, hv, hne, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨b, a, hu, hv, hne, Or.inl ⟨rfl, rfl⟩⟩⟩
      loopless := ⟨by
        rintro a (h | ⟨x, y, _, _, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact (itdGraph t).loopless.irrefl a h
        · exact hne rfl
        · exact hne rfl⟩ }
  | .join t₁ t₂ =>
    { Adj := fun a b =>
        (∃ x₁ y₁ : ITDVert t₁,
          inlJoin t₁ t₂ x₁ = a ∧ inlJoin t₁ t₂ y₁ = b ∧ (itdGraph t₁).Adj x₁ y₁) ∨
        (∃ x₂ y₂ : ITDVert t₂,
          inrJoin t₁ t₂ x₂ = a ∧ inrJoin t₁ t₂ y₂ = b ∧ (itdGraph t₂).Adj x₂ y₂)
      symm := ⟨by
        rintro a b (⟨x₁, y₁, hx₁, hy₁, h₁⟩ | ⟨x₂, y₂, hx₂, hy₂, h₂⟩)
        · exact Or.inl ⟨y₁, x₁, hy₁, hx₁, (itdGraph t₁).adj_symm h₁⟩
        · exact Or.inr ⟨y₂, x₂, hy₂, hx₂, (itdGraph t₂).adj_symm h₂⟩⟩
      loopless := ⟨by
        rintro a (⟨x₁, y₁, hx₁, hy₁, h₁⟩ | ⟨x₂, y₂, hx₂, hy₂, h₂⟩)
        · have hxy : x₁ = y₁ := inlJoin_injective t₁ t₂ (hx₁.trans hy₁.symm)
          subst hxy
          exact (itdGraph t₁).loopless.irrefl x₁ h₁
        · have hxy : x₂ = y₂ := inrJoin_injective t₁ t₂ (hx₂.trans hy₂.symm)
          subst hxy
          exact (itdGraph t₂).loopless.irrefl x₂ h₂⟩ }

@[simp, grind =]
theorem itdGraph_leaf_adj {k : ℕ} (a b : ITDVert (.leaf : ITDTerm k)) :
    (itdGraph (.leaf : ITDTerm k)).Adj a b ↔ False := Iff.rfl

@[simp, grind =]
theorem itdGraph_introVertex_adj {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (a b : ITDVert (.introVertex u t)) :
    (itdGraph (.introVertex u t)).Adj a b ↔
      ∃ x y : ITDVert t, a = some x ∧ b = some y ∧ (itdGraph t).Adj x y := Iff.rfl

@[simp, grind =]
theorem itdGraph_forgetVertex_adj {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (a b : ITDVert (.forgetVertex u t)) :
    (itdGraph (.forgetVertex u t)).Adj a b ↔ (itdGraph t).Adj a b := Iff.rfl

@[simp, grind =]
theorem itdGraph_introEdge_adj {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k)
    (a b : ITDVert (.introEdge u v t)) :
    (itdGraph (.introEdge u v t)).Adj a b ↔
      (itdGraph t).Adj a b ∨
        (∃ x y : ITDVert t,
          labelMap t u = some x ∧ labelMap t v = some y ∧ x ≠ y ∧
            ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) := Iff.rfl

@[simp, grind =]
theorem itdGraph_join_adj {k : ℕ} (t₁ t₂ : ITDTerm k)
    (a b : ITDVert (.join t₁ t₂)) :
    (itdGraph (.join t₁ t₂)).Adj a b ↔
      (∃ x₁ y₁ : ITDVert t₁,
        inlJoin t₁ t₂ x₁ = a ∧ inlJoin t₁ t₂ y₁ = b ∧ (itdGraph t₁).Adj x₁ y₁) ∨
      (∃ x₂ y₂ : ITDVert t₂,
        inrJoin t₁ t₂ x₂ = a ∧ inrJoin t₁ t₂ y₂ = b ∧ (itdGraph t₂).Adj x₂ y₂) := Iff.rfl

theorem exists_introEdge_iff {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k)
    (a b : ITDVert t) :
    (∃ x y : ITDVert t,
        labelMap t u = some x ∧ labelMap t v = some y ∧ x ≠ y ∧
          ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) ↔
      a ≠ b ∧
        ((labelMap t u = some a ∧ labelMap t v = some b) ∨
          (labelMap t u = some b ∧ labelMap t v = some a)) := by
  constructor
  · rintro ⟨x, y, hu, hv, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨hu, hv⟩⟩
  · rintro ⟨hne, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨a, b, hu, hv, hne, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨b, a, hu, hv, hne.symm, Or.inr ⟨rfl, rfl⟩⟩

instance instDecidableRelItdGraphAdj {k : ℕ} :
    (τ : ITDTerm k) → DecidableRel (itdGraph τ).Adj
  | .leaf => fun a _ => Empty.elim a
  | .introVertex _ t =>
      have : DecidableRel (itdGraph t).Adj := instDecidableRelItdGraphAdj t
      fun a b =>
        match a, b with
        | none, _ =>
            isFalse (by rintro ⟨_, _, ⟨⟩, _, _⟩)
        | some _, none =>
            isFalse (by rintro ⟨_, _, _, ⟨⟩, _⟩)
        | some x, some y =>
            decidable_of_iff ((itdGraph t).Adj x y)
              ⟨fun h => ⟨x, y, rfl, rfl, h⟩,
               by rintro ⟨x', y', ⟨rfl⟩, ⟨rfl⟩, h⟩; exact h⟩
  | .forgetVertex _ t => instDecidableRelItdGraphAdj t
  | .introEdge u v t =>
      have : DecidableRel (itdGraph t).Adj := instDecidableRelItdGraphAdj t
      have : DecidableEq (ITDVert t) := instDecidableEqITDVert t
      fun (a : ITDVert t) (b : ITDVert t) =>
        decidable_of_iff
          ((itdGraph t).Adj a b ∨
            (a ≠ b ∧
              ((labelMap t u = some a ∧ labelMap t v = some b) ∨
                (labelMap t u = some b ∧ labelMap t v = some a))))
          (or_congr_right (exists_introEdge_iff u v t a b).symm)
  | .join t₁ t₂ =>
      have : DecidableRel (itdGraph t₁).Adj := instDecidableRelItdGraphAdj t₁
      have : DecidableRel (itdGraph t₂).Adj := instDecidableRelItdGraphAdj t₂
      fun a b =>
        decidable_of_iff
          ((∃ x₁ ∈ itdVertList t₁, ∃ y₁ ∈ itdVertList t₁,
              inlJoin t₁ t₂ x₁ = a ∧ inlJoin t₁ t₂ y₁ = b ∧ (itdGraph t₁).Adj x₁ y₁) ∨
            (∃ x₂ ∈ itdVertList t₂, ∃ y₂ ∈ itdVertList t₂,
              inrJoin t₁ t₂ x₂ = a ∧ inrJoin t₁ t₂ y₂ = b ∧ (itdGraph t₂).Adj x₂ y₂))
          (by
            simp only [itdGraph_join_adj]
            congr! 1
            · constructor
              · rintro ⟨x₁, _, y₁, _, h⟩
                exact ⟨x₁, y₁, h⟩
              · rintro ⟨x₁, y₁, h⟩
                exact ⟨x₁, mem_itdVertList t₁ x₁, y₁, mem_itdVertList t₁ y₁, h⟩
            · constructor
              · rintro ⟨x₂, _, y₂, _, h⟩
                exact ⟨x₂, y₂, h⟩
              · rintro ⟨x₂, y₂, h⟩
                exact ⟨x₂, mem_itdVertList t₂ x₂, y₂, mem_itdVertList t₂ y₂, h⟩)

/-- Two vertices are adjacent in the simple graph $G(\tau)$ if and only if their edge multiplicity
in the multigraph evaluation is strictly positive. -/
theorem itdGraph_adj_iff_pos_itdEdgeMult {k : ℕ} (τ : ITDTerm k) (a b : ITDVert τ) :
    (itdGraph τ).Adj a b ↔ 0 < itdEdgeMult τ a b := by
  induction τ with
  | leaf => exact Empty.elim a
  | introVertex u t ih =>
      revert a b
      intro (a : Option (ITDVert t)) (b : Option (ITDVert t))
      change (∃ x y : ITDVert t, a = some x ∧ b = some y ∧ (itdGraph t).Adj x y) ↔
        0 < itdEdgeMult (.introVertex u t) a b
      cases a <;> cases b <;> simp [itdEdgeMult, ih]
  | forgetVertex u t ih =>
      exact ih a b
  | introEdge u v t ih =>
      revert a b
      intro (a : ITDVert t) (b : ITDVert t)
      change ((itdGraph t).Adj a b ∨
          ∃ x y : ITDVert t,
            labelMap t u = some x ∧ labelMap t v = some y ∧ x ≠ y ∧
              ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) ↔
        0 < itdEdgeMult (.introEdge u v t) a b
      rw [exists_introEdge_iff u v t a b, itdEdgeMult,
        Nat.add_pos_iff_pos_or_pos, ih]
      by_cases h : a ≠ b ∧
          ((labelMap t u = some a ∧ labelMap t v = some b) ∨
            (labelMap t u = some b ∧ labelMap t v = some a))
      · simp [h]
      · simp [h]
  | join t₁ t₂ ih₁ ih₂ =>
      simp only [itdGraph_join_adj, itdEdgeMult, Nat.add_pos_iff_pos_or_pos]
      congr! 1
      · simp only [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ,
          true_imp_iff, not_forall, ite_eq_right_iff]
        simp only [← Nat.pos_iff_ne_zero, ← ih₁]
        constructor
        · rintro ⟨x₁, y₁, hx₁, hy₁, h₁⟩
          exact ⟨x₁, y₁, ⟨hx₁, hy₁⟩, h₁⟩
        · rintro ⟨x₁, y₁, ⟨hx₁, hy₁⟩, h₁⟩
          exact ⟨x₁, y₁, hx₁, hy₁, h₁⟩
      · simp only [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ,
          true_imp_iff, not_forall, ite_eq_right_iff]
        simp only [← Nat.pos_iff_ne_zero, ← ih₂]
        constructor
        · rintro ⟨x₂, y₂, hx₂, hy₂, h₂⟩
          exact ⟨x₂, y₂, ⟨hx₂, hy₂⟩, h₂⟩
        · rintro ⟨x₂, y₂, ⟨hx₂, hy₂⟩, h₂⟩
          exact ⟨x₂, y₂, hx₂, hy₂, h₂⟩

/-! ### 3. Trailing `ForgetVertex` Normalization -/

/-- Appends a sequence of trailing `forgetVertex` instructions to an ITD term. -/
def forgetList {k : ℕ} : List (Fin (k + 1)) → ITDTerm k → ITDTerm k
  | [], τ => τ
  | u :: L, τ => .forgetVertex u (forgetList L τ)

@[simp, grind =]
theorem forgetList_nil {k : ℕ} (τ : ITDTerm k) :
    forgetList [] τ = τ := rfl

@[simp, grind =]
theorem forgetList_cons {k : ℕ} (u : Fin (k + 1)) (L : List (Fin (k + 1))) (τ : ITDTerm k) :
    forgetList (u :: L) τ = .forgetVertex u (forgetList L τ) := rfl

@[simp, grind =]
theorem mem_activeBag_forgetList {k : ℕ} (L : List (Fin (k + 1))) (τ : ITDTerm k)
    (v : Fin (k + 1)) :
    v ∈ activeBag (forgetList L τ) ↔ v ∈ activeBag τ ∧ v ∉ L := by
  induction L with
  | nil => simp
  | cons u L ih =>
      simp only [forgetList_cons, activeBag_forgetVertex, Finset.mem_erase, ih, List.mem_cons,
        not_or]
      tauto

theorem IsValidITD.forgetList {k : ℕ} {L : List (Fin (k + 1))} {τ : ITDTerm k}
    (h : IsValidITD τ) (hnodup : L.Nodup) (hsub : ∀ u ∈ L, u ∈ activeBag τ) :
    IsValidITD (forgetList L τ) := by
  induction L with
  | nil => exact h
  | cons u L ih =>
      rw [List.nodup_cons] at hnodup
      simp only [forgetList_cons, isValidITD_forgetVertex_iff, mem_activeBag_forgetList]
      refine ⟨⟨hsub u List.mem_cons_self, hnodup.1⟩,
        ih hnodup.2 (fun v hv => hsub v (List.mem_cons_of_mem u hv))⟩

theorem IsJoinFree.forgetList {k : ℕ} (L : List (Fin (k + 1))) {τ : ITDTerm k}
    (h : IsJoinFree τ) : IsJoinFree (forgetList L τ) := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih

theorem IsValidIPD.forgetList {k : ℕ} {L : List (Fin (k + 1))} {τ : ITDTerm k}
    (h : IsValidIPD τ) (hnodup : L.Nodup) (hsub : ∀ u ∈ L, u ∈ activeBag τ) :
    IsValidIPD (forgetList L τ) :=
  ⟨h.1.forgetList hnodup hsub, h.2.forgetList L⟩

/-- Graph isomorphism witnessing that appending any list of trailing `forgetVertex` instructions
constructs the same simple graph. -/
def itdGraphForgetListIso {k : ℕ} : (L : List (Fin (k + 1))) → (τ : ITDTerm k) →
    itdGraph (forgetList L τ) ≃g itdGraph τ
  | [], _ => SimpleGraph.Iso.refl
  | _ :: L', τ => itdGraphForgetListIso L' τ

/-- Appends trailing `forgetVertex` instructions for all currently active labels of `τ`, yielding a
normalized term with an empty active-label bag at the root. -/
def forgetAll {k : ℕ} (τ : ITDTerm k) : ITDTerm k :=
  forgetList ((List.finRange (k + 1)).filter (· ∈ activeBag τ)) τ

@[simp, grind =]
theorem activeBag_forgetAll {k : ℕ} (τ : ITDTerm k) :
    activeBag (forgetAll τ) = ∅ := by
  ext v
  simp [forgetAll, List.mem_finRange]

theorem IsValidITD.forgetAll {k : ℕ} {τ : ITDTerm k} (h : IsValidITD τ) :
    IsValidITD (forgetAll τ) := by
  refine h.forgetList ((List.nodup_finRange (k + 1)).filter _) ?_
  intro u hu
  simpa [List.mem_finRange] using hu

theorem IsJoinFree.forgetAll {k : ℕ} {τ : ITDTerm k} (h : IsJoinFree τ) :
    IsJoinFree (forgetAll τ) :=
  h.forgetList _

theorem IsValidIPD.forgetAll {k : ℕ} {τ : ITDTerm k} (h : IsValidIPD τ) :
    IsValidIPD (forgetAll τ) :=
  ⟨h.1.forgetAll, h.2.forgetAll⟩

/-- Appending trailing `forgetVertex` steps for all active labels constructs a graph isomorphic to
$G(\tau)$. -/
def itdGraphForgetAllIso {k : ℕ} (τ : ITDTerm k) :
    itdGraph (forgetAll τ) ≃g itdGraph τ :=
  itdGraphForgetListIso ((List.finRange (k + 1)).filter (· ∈ activeBag τ)) τ

/-! ### 4. Concrete Diamond Graph and Paper ITD/IPD Examples -/

/-- The canonical 4-vertex diamond graph `SimpleGraph.diamondGraph` has `5` edges. -/
theorem card_edgeFinset_diamondGraph :
    SimpleGraph.diamondGraph.edgeFinset.card = 5 := by decide

/-- The 11-node $2$-instructive path decomposition (`diamond.itd`) constructing the diamond graph:
1. `Leaf`
2. `IntroVertex 0`
3. `IntroVertex 1`
4. `IntroEdge 0 1`
5. `IntroVertex 2`
6. `IntroEdge 0 2`
7. `IntroEdge 1 2`
8. `ForgetVertex 0`
9. `IntroVertex 0`
10. `IntroEdge 0 2`
11. `IntroEdge 0 1` -/
def diamondIPD : ITDTerm 2 :=
  .introEdge 0 1
    (.introEdge 0 2
      (.introVertex 0
        (.forgetVertex 0
          (.introEdge 1 2
            (.introEdge 0 2
              (.introVertex 2
                (.introEdge 0 1
                  (.introVertex 1
                    (.introVertex 0 .leaf)))))))))

/-- `diamondIPD` has `11` instruction nodes. -/
theorem numNodes_diamondIPD : numNodes diamondIPD = 11 := rfl

/-- `diamondIPD` is a valid $2$-instructive path decomposition. -/
theorem isValidIPD_diamondIPD : IsValidIPD diamondIPD := by decide

/-- `diamondIPD` is a valid $2$-instructive tree decomposition. -/
theorem isValidITD_diamondIPD : IsValidITD diamondIPD :=
  isValidIPD_diamondIPD.isValidITD

/-- `diamondIPD` constructs `4` vertices. -/
theorem card_itdVert_diamondIPD : Fintype.card (ITDVert diamondIPD) = 4 := rfl

/-- Explicit bijection between the 4 vertices created by `diamondIPD` (in creation order) and
`Fin 4`. -/
def diamondIPDVertEquiv : ITDVert diamondIPD ≃ Fin 4 where
  toFun
    | some (some (some none)) => 0
    | some (some none) => 1
    | some none => 2
    | none => 3
    | some (some (some (some e))) => Empty.elim e
  invFun
    | ⟨0, _⟩ => some (some (some none))
    | ⟨1, _⟩ => some (some none)
    | ⟨2, _⟩ => some none
    | ⟨3, _⟩ => none
  left_inv x := by
    rcases x with _ | _ | _ | _ | e
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Empty.elim e
  right_inv i := by
    fin_cases i <;> rfl

/-- Graph isomorphism witnessing that `diamondIPD` constructs `SimpleGraph.diamondGraph`. -/
def diamondIPDGraphIso : itdGraph diamondIPD ≃g SimpleGraph.diamondGraph where
  toEquiv := diamondIPDVertEquiv
  map_rel_iff' := by
    intro a b
    have h : ∀ x ∈ itdVertList diamondIPD, ∀ y ∈ itdVertList diamondIPD,
        (SimpleGraph.diamondGraph.Adj (diamondIPDVertEquiv x) (diamondIPDVertEquiv y) ↔
          (itdGraph diamondIPD).Adj x y) := by decide
    exact h a (mem_itdVertList diamondIPD a) b (mem_itdVertList diamondIPD b)

/-- First branch (nodes 1–6) of the 16-node joined $2$-ITD for the diamond graph. -/
def diamondJoinBranch1 : ITDTerm 2 :=
  .introEdge 1 2
    (.introVertex 2
      (.introEdge 0 1
        (.introVertex 1
          (.introVertex 0 .leaf))))

/-- Second branch (nodes 7–11) of the 16-node joined $2$-ITD for the diamond graph. -/
def diamondJoinBranch2 : ITDTerm 2 :=
  .introEdge 0 2
    (.introVertex 2
      (.introVertex 1
        (.introVertex 0 .leaf)))

/-- The 16-node $2$-instructive tree decomposition with a `join` node constructing the diamond
graph:
* Nodes 1–6 (`diamondJoinBranch1`): `Leaf`, `IntroVertex 0`, `IntroVertex 1`, `IntroEdge 0 1`,
  `IntroVertex 2`, `IntroEdge 1 2`.
* Nodes 7–11 (`diamondJoinBranch2`): `Leaf`, `IntroVertex 0`, `IntroVertex 1`, `IntroVertex 2`,
  `IntroEdge 0 2`.
* Node 12: `Join(6, 11)`.
* Nodes 13–16: `ForgetVertex 1`, `IntroVertex 1`, `IntroEdge 1 2`, `IntroEdge 0 1`. -/
def diamondJoinITD : ITDTerm 2 :=
  .introEdge 0 1
    (.introEdge 1 2
      (.introVertex 1
        (.forgetVertex 1
          (.join diamondJoinBranch1 diamondJoinBranch2))))

/-- `diamondJoinITD` has `16` instruction nodes. -/
theorem numNodes_diamondJoinITD : numNodes diamondJoinITD = 16 := rfl

/-- `diamondJoinITD` is a valid $2$-instructive tree decomposition. -/
theorem isValidITD_diamondJoinITD : IsValidITD diamondJoinITD := by decide

/-- `diamondJoinITD` constructs `4` vertices. -/
theorem card_itdVert_diamondJoinITD :
    Fintype.card (ITDVert diamondJoinITD) = 4 := by decide

/-- Every vertex in `diamondJoinBranch1` is active at the join, so the unmerged left-branch summand
in `ITDVert (.join diamondJoinBranch1 diamondJoinBranch2)` is empty. -/
theorem diamondJoin_no_inl
    (z : { z : ITDVert diamondJoinBranch1 //
      findJoinRight (labelMap diamondJoinBranch1) (labelMap diamondJoinBranch2) z = none }) :
    False := by
  have h : ∀ x ∈ itdVertList diamondJoinBranch1,
      findJoinRight (labelMap diamondJoinBranch1) (labelMap diamondJoinBranch2) x ≠ none := by
    decide
  exact h z.1 (mem_itdVertList diamondJoinBranch1 z.1) z.2

/-- Explicit bijection between the 4 vertices created by `diamondJoinITD` and `Fin 4`. -/
def diamondJoinITDVertEquiv : ITDVert diamondJoinITD ≃ Fin 4 where
  toFun
    | some (.inr (some none)) => 0
    | some (.inr (some (some none))) => 1
    | some (.inr none) => 2
    | none => 3
    | some (.inr (some (some (some e)))) => Empty.elim e
    | some (.inl z) => False.elim (diamondJoin_no_inl z)
  invFun
    | ⟨0, _⟩ => some (.inr (some none))
    | ⟨1, _⟩ => some (.inr (some (some none)))
    | ⟨2, _⟩ => some (.inr none)
    | ⟨3, _⟩ => none
  left_inv x := by
    rcases x with _ | ⟨z | y⟩
    · rfl
    · exact False.elim (diamondJoin_no_inl z)
    · rcases y with _ | _ | _ | e
      · rfl
      · rfl
      · rfl
      · exact Empty.elim e
  right_inv i := by
    fin_cases i <;> rfl

/-- Graph isomorphism witnessing that the 16-node joined $2$-ITD `diamondJoinITD` constructs
`SimpleGraph.diamondGraph`. -/
def diamondJoinITDGraphIso : itdGraph diamondJoinITD ≃g SimpleGraph.diamondGraph where
  toEquiv := diamondJoinITDVertEquiv
  map_rel_iff' := by
    intro a b
    have h : ∀ x ∈ itdVertList diamondJoinITD, ∀ y ∈ itdVertList diamondJoinITD,
        (SimpleGraph.diamondGraph.Adj (diamondJoinITDVertEquiv x) (diamondJoinITDVertEquiv y) ↔
          (itdGraph diamondJoinITD).Adj x y) := by decide
    exact h a (mem_itdVertList diamondJoinITD a) b (mem_itdVertList diamondJoinITD b)

end Papers.arxiv_2605_09732

end
