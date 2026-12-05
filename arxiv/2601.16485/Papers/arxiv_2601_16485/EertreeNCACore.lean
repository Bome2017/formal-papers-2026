module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Resource
public import Papers.arxiv_2601_16485.EertreeSpecs
public import Papers.arxiv_2601_16485.SemiDynamicNCA

/-!
# Core Definitions, Combinator, and Methods for NCA-Based Online EERTREE (Section 4.1.3)

This module supplies the reusable product combinator and the core representation invariant,
linear-space theorem, NCA–direct-link bridge theorem, and client method suites for **Algorithm 3**
(*Colored Ancestor* method, `main.tex:989-1085, 1114-1143`) of `arXiv:2601.16485`:

- **Product combinator** (`pairSpec`, `pairExec`, `pairImpl`, `pair_bound`): pairs two independent
  `StateTransitionSpec`s (reused here and in Section 4.2 `SuffixTreeOnline`).
- **Ordered EERTREE keys** (`EertreeKey`, `instLinearOrderEertreeKey`): local lexicographic order
  avoiding orphan instances.
- **Representation invariant & bridge** (`EertreeNCARep`, `EertreeNCARep.space_bounds`,
  `EertreeNCARep.inclusiveNCA_eq`, `eertreeNCARep_init`).
- **Dynamic & incremental client method suites** (`eertreeDynamicNCAMethods`,
  `eertreeIncrNCAMethods`).
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure

section PairCombinator

/-- Pure product transition function of two deterministic `StateTransitionSpec`s. -/
@[expose] def pairStepFn {E₁ E₂ : StateTransitionSpec.{0, 0, 0}}
    {f₁ : (s : E₁.State) → (o : E₁.Op) → E₁.State × E₁.Result o} [E₁.HasStepFn f₁]
    {f₂ : (s : E₂.State) → (o : E₂.Op) → E₂.State × E₂.Result o} [E₂.HasStepFn f₂]
    (st : E₁.State × E₂.State) :
    (o : E₁.Op ⊕ E₂.Op) → (E₁.State × E₂.State) × (Sum.elim E₁.Result E₂.Result o)
  | .inl o₁ => let r := E₁.stepFn st.1 o₁; ((r.1, st.2), r.2)
  | .inr o₂ => let r := E₂.stepFn st.2 o₂; ((st.1, r.1), r.2)

/-- Transition equation of `pairStepFn` on a left operation `.inl o₁`. -/
@[simp] theorem pairStepFn_inl {E₁ E₂ : StateTransitionSpec.{0, 0, 0}}
    {f₁ : (s : E₁.State) → (o : E₁.Op) → E₁.State × E₁.Result o} [E₁.HasStepFn f₁]
    {f₂ : (s : E₂.State) → (o : E₂.Op) → E₂.State × E₂.Result o} [E₂.HasStepFn f₂]
    (st : E₁.State × E₂.State) (o₁ : E₁.Op) :
    pairStepFn (E₁ := E₁) (E₂ := E₂) st (.inl o₁) =
      (((E₁.stepFn st.1 o₁).1, st.2), (E₁.stepFn st.1 o₁).2) := rfl

/-- Transition equation of `pairStepFn` on a right operation `.inr o₂`. -/
@[simp] theorem pairStepFn_inr {E₁ E₂ : StateTransitionSpec.{0, 0, 0}}
    {f₁ : (s : E₁.State) → (o : E₁.Op) → E₁.State × E₁.Result o} [E₁.HasStepFn f₁]
    {f₂ : (s : E₂.State) → (o : E₂.Op) → E₂.State × E₂.Result o} [E₂.HasStepFn f₂]
    (st : E₁.State × E₂.State) (o₂ : E₂.Op) :
    pairStepFn (E₁ := E₁) (E₂ := E₂) st (.inr o₂) =
      ((st.1, (E₂.stepFn st.2 o₂).1), (E₂.stepFn st.2 o₂).2) := rfl

/-- Product `StateTransitionSpec` combining two independent lower specs `E₁` and `E₂`. -/
abbrev pairSpec (E₁ E₂ : StateTransitionSpec.{0, 0, 0})
    {f₁ : (s : E₁.State) → (o : E₁.Op) → E₁.State × E₁.Result o} [E₁.HasStepFn f₁]
    {f₂ : (s : E₂.State) → (o : E₂.Op) → E₂.State × E₂.Result o} [E₂.HasStepFn f₂] :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (pairStepFn (E₁ := E₁) (E₂ := E₂))
    (fun st o ↦ match o with | .inl o₁ => E₁.valid st.1 o₁ | .inr o₂ => E₂.valid st.2 o₂)

/-- Product `Execution` for `pairSpec E₁ E₂`. -/
@[expose] def pairExec {E₁ E₂ : StateTransitionSpec.{0, 0, 0}}
    {f₁ : (s : E₁.State) → (o : E₁.Op) → E₁.State × E₁.Result o} [E₁.HasStepFn f₁]
    {f₂ : (s : E₂.State) → (o : E₂.Op) → E₂.State × E₂.Result o} [E₂.HasStepFn f₂]
    {C₁ τ₁ C₂ τ₂ : Type} (exec₁ : Execution E₁ C₁ τ₁) (exec₂ : Execution E₂ C₂ τ₂) :
    Execution (pairSpec E₁ E₂) (C₁ × C₂) (τ₁ ⊕ τ₂) :=
  fun (c₁, c₂) o a (c₁', c₂') t ↦
    match o with
    | .inl o₁ => c₂' = c₂ ∧ ∃ tr₁, t = .inl tr₁ ∧ exec₁ c₁ o₁ a c₁' tr₁
    | .inr o₂ => c₁' = c₁ ∧ ∃ tr₂, t = .inr tr₂ ∧ exec₂ c₂ o₂ a c₂' tr₂

/-- Product `StateTransitionImpl` pairing independent implementations `R₁` and `R₂`. -/
@[expose] def pairImpl {E₁ E₂ : StateTransitionSpec.{0, 0, 0}}
    {f₁ : (s : E₁.State) → (o : E₁.Op) → E₁.State × E₁.Result o} [E₁.HasStepFn f₁]
    {f₂ : (s : E₂.State) → (o : E₂.Op) → E₂.State × E₂.Result o} [E₂.HasStepFn f₂]
    {C₁ τ₁ C₂ τ₂ : Type} {exec₁ : Execution E₁ C₁ τ₁} {exec₂ : Execution E₂ C₂ τ₂}
    (R₁ : StateTransitionImpl E₁ exec₁) (R₂ : StateTransitionImpl E₂ exec₂) :
    StateTransitionImpl (pairSpec E₁ E₂) (pairExec exec₁ exec₂) where
  rep s c := R₁.rep s.1 c.1 ∧ R₂.rep s.2 c.2
  total {s c} o hr hv := by
    rcases s with ⟨s₁, s₂⟩; rcases c with ⟨c₁, c₂⟩; obtain ⟨hr₁, hr₂⟩ := hr
    cases o with
    | inl o₁ =>
      obtain ⟨a, c₁', tr₁, he⟩ := R₁.total o₁ hr₁ hv
      exact ⟨a, (c₁', c₂), .inl tr₁, rfl, tr₁, rfl, he⟩
    | inr o₂ =>
      obtain ⟨a, c₂', tr₂, he⟩ := R₂.total o₂ hr₂ hv
      exact ⟨a, (c₁, c₂'), .inr tr₂, rfl, tr₂, rfl, he⟩
  correct {s c o a c' t} hr hv he := by
    rcases s with ⟨s₁, s₂⟩; rcases c with ⟨c₁, c₂⟩; rcases c' with ⟨c₁', c₂'⟩
    obtain ⟨hr₁, hr₂⟩ := hr
    cases o with
    | inl o₁ =>
      obtain ⟨rfl, tr₁, rfl, he₁⟩ := he
      obtain ⟨s₁', hs₁, hr₁'⟩ := R₁.correct hr₁ hv he₁
      have heq := (E₁.step_iff_stepFn s₁ o₁ s₁' a).mp hs₁
      refine ⟨(s₁', s₂), ?_, hr₁', hr₂⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    | inr o₂ =>
      obtain ⟨rfl, tr₂, rfl, he₂⟩ := he
      obtain ⟨s₂', hs₂, hr₂'⟩ := R₂.correct hr₂ hv he₂
      have heq := (E₂.step_iff_stepFn s₂ o₂ s₂' a).mp hs₂
      refine ⟨(s₁, s₂'), ?_, hr₁, hr₂'⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl

/-- Transport independent resource `Bound`s from `R₁` and `R₂` to `pairImpl R₁ R₂`. -/
theorem pair_bound {E₁ E₂ : StateTransitionSpec.{0, 0, 0}}
    {f₁ : (s : E₁.State) → (o : E₁.Op) → E₁.State × E₁.Result o} [E₁.HasStepFn f₁]
    {f₂ : (s : E₂.State) → (o : E₂.Op) → E₂.State × E₂.Result o} [E₂.HasStepFn f₂]
    {C₁ τ₁ C₂ τ₂ : Type} {exec₁ : Execution E₁ C₁ τ₁} {exec₂ : Execution E₂ C₂ τ₂}
    {R₁ : StateTransitionImpl E₁ exec₁} {R₂ : StateTransitionImpl E₂ exec₂}
    {w₁ : τ₁ → ℕ} {ch₁ : E₁.State → E₁.Op → ℕ} {w₂ : τ₂ → ℕ} {ch₂ : E₂.State → E₂.Op → ℕ}
    (B₁ : Bound R₁ w₁ ch₁) (B₂ : Bound R₂ w₂ ch₂) :
    Bound (pairImpl R₁ R₂) (Sum.elim w₁ w₂)
      (fun st o ↦ match o with | .inl o₁ => ch₁ st.1 o₁ | .inr o₂ => ch₂ st.2 o₂) := by
  intro s c o a c' t hr hv he
  rcases s with ⟨s₁, s₂⟩; rcases c with ⟨c₁, c₂⟩; rcases c' with ⟨c₁', c₂'⟩
  obtain ⟨hr₁, hr₂⟩ := hr
  cases o with
  | inl o₁ =>
    obtain ⟨rfl, tr₁, rfl, he₁⟩ := he
    exact B₁ hr₁ hv he₁
  | inr o₂ =>
    obtain ⟨rfl, tr₂, rfl, he₂⟩ := he
    exact B₂ hr₂ hv he₂

end PairCombinator

section EertreeKeyOrder

/-- Wrapper around `EertreeNode α` carrying a local lexicographic `LinearOrder` for use with
ordered edge dictionaries (`avlEdgeDictImpl`) without adding orphan instances on `Option` or
`List`. -/
@[ext] structure EertreeKey (α : Type) where
  /-- Underlying EERTREE node (`none` = `⊥`, `some p` = palindrome `p`). -/
  node : EertreeNode α
  deriving DecidableEq

/-- Strict lexicographic comparison on `EertreeKey α` with `⊥ < some p`. -/
@[expose] def eertreeKeyLt {α : Type} [LinearOrder α] (x y : EertreeKey α) : Prop :=
  match x.node, y.node with
  | none, some _ => True
  | some p, some q => listLexLt p q
  | _, _ => False

/-- Decidability of `eertreeKeyLt`. -/
instance instDecidableEertreeKeyLt {α : Type} [LinearOrder α] (x y : EertreeKey α) :
    Decidable (eertreeKeyLt x y) := by
  unfold eertreeKeyLt
  cases x.node <;> cases y.node <;> infer_instance

/-- Local `LinearOrder` on `EertreeKey α`. -/
instance instLinearOrderEertreeKey {α : Type} [LinearOrder α] : LinearOrder (EertreeKey α) where
  le x y := eertreeKeyLt x y ∨ x = y
  lt x y := eertreeKeyLt x y
  le_refl x := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with h1 | rfl
    · rcases hyz with h2 | rfl
      · left
        rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
        cases x <;> cases y <;> cases z <;> simp only [eertreeKeyLt] at h1 h2 ⊢
        exact lt_trans (α := PalStr α) h1 h2
      · exact Or.inl h1
    · exact hyz
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inl h, fun hge ↦ ?_⟩
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      rcases hge with h' | heq
      · cases x <;> cases y <;> simp only [eertreeKeyLt] at h h'
        exact lt_asymm (α := PalStr α) h h'
      · cases EertreeKey.mk.inj heq
        cases x <;> simp only [eertreeKeyLt] at h
        exact lt_irrefl (α := PalStr α) _ h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact absurd (Or.inr rfl) hnot
  le_antisymm x y hxy hyx := by
    rcases hxy with h1 | rfl
    · rcases hyx with h2 | rfl
      · rcases x with ⟨x⟩; rcases y with ⟨y⟩
        cases x <;> cases y <;> simp only [eertreeKeyLt] at h1 h2
        exact absurd h2 (lt_asymm (α := PalStr α) h1)
      · rfl
    · rfl
  le_total x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x with
    | none =>
      cases y with
      | none => exact Or.inl (Or.inr rfl)
      | some q => exact Or.inl (Or.inl trivial)
    | some p =>
      cases y with
      | none => exact Or.inr (Or.inl trivial)
      | some q =>
        rcases lt_trichotomy (⟨p⟩ : PalStr α) ⟨q⟩ with h | heq | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (congrArg (fun z : PalStr α ↦ EertreeKey.mk (some z.str)) heq))
        · exact Or.inr (Or.inl h)
  toDecidableLE x y := by
    change Decidable (eertreeKeyLt x y ∨ x = y)
    infer_instance
  toDecidableLT x y := instDecidableEertreeKeyLt x y
  toDecidableEq := inferInstance

end EertreeKeyOrder

section EertreeNCALower

/-- Address keys for the `O(1)` auxiliary metadata store of Algorithm 3. -/
inductive EertreeMetaKey (α : Type)
  /-- Longest palindromic suffix `lps u` of trie node `u`. -/
  | lpsKey (u : List α)
  /-- Suffix-link palindrome `lps p.tail` of non-empty palindrome `p`. -/
  | slinkKey (p : List α)
  /-- Number of trie nodes `u ∈ T.nodes` with `lps u = p`. -/
  | inCountKey (p : List α)
  /-- Number of active EERTREE transition children of `x`. -/
  | childCountKey (x : EertreeNode α)
  /-- Incoming parent transition edge `(par, c)` of non-empty palindrome `p`. -/
  | parentEdgeKey (p : List α)
  /-- Active set of distinct palindromes (maintained by single-element insert/erase). -/
  | palsKey
  deriving DecidableEq

/-- Value type stored in the `O(1)` auxiliary metadata store of Algorithm 3. -/
inductive EertreeMetaVal (α : Type)
  /-- A palindrome string (`lps u` or `slink p`). -/
  | pal (p : List α)
  /-- A natural-number reference/child count. -/
  | cnt (n : ℕ)
  /-- An optional parent transition edge `(par, c)`. -/
  | pedge (e : Option (EertreeNode α × α))
  /-- Active finite set of distinct palindromes. -/
  | palset (s : Finset (List α))

/-- Lower `StateTransitionSpec` for the fully dynamic NCA-based EERTREE (**Corollary 5
Bullet 3**): semi-dynamic NCA on the suffix-link tree (`List α`, colored by `α`), paired with a
per-node transition-edge dictionary (`edgeDictSpec (EertreeKey α) α`) and an `O(1)` metadata
store. -/
abbrev EertreeNCALowerSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec
    (pairSpec (semiDynamicNCASpec (List α) α) (edgeDictSpec (EertreeKey α) α))
    (EertreeMetaKey α) (EertreeMetaVal α)

/-- Lower `StateTransitionSpec` for the incremental NCA-based EERTREE (**Theorem 4 &
Corollary 4**). -/
abbrev EertreeIncrNCALowerSpec (α : Type) [DecidableEq α] : StateTransitionSpec.{0, 0, 0} :=
  withStoreSpec
    (pairSpec (incrSemiDynamicNCASpec (List α) α) (incrEdgeDictSpec (EertreeKey α) α))
    (EertreeMetaKey α) (EertreeMetaVal α)

/-- Exact edge map on `EertreeKey α` corresponding to `T.distinctPalindromes`. -/
@[expose] def eertreeKeyEdgeMap {α : Type} [DecidableEq α] (T : Trie α)
    (k : EertreeKey α) (c : α) : Option (EertreeKey α) :=
  if k.node ∈ T.eertreeNodes ∧ EertreeNode.wrap c k.node ∈ T.distinctPalindromes then
    some ⟨some (EertreeNode.wrap c k.node)⟩
  else none

/-- Conditional formula for `eertreeKeyEdgeMap`. -/
theorem eertreeKeyEdgeMap_eq_ite {α : Type} [DecidableEq α] (T : Trie α)
    (k : EertreeKey α) (c : α) :
    eertreeKeyEdgeMap T k c =
      if k.node ∈ T.eertreeNodes ∧ EertreeNode.wrap c k.node ∈ T.distinctPalindromes then
        some ⟨some (EertreeNode.wrap c k.node)⟩
      else none := rfl

/-- Decidable child predicate in the EERTREE transition tree: `q` is a transition child of `x` iff
`eertreeParent q = (x, some c)` for some `c`. -/
@[expose] def isEertreeChildOf {α : Type} [DecidableEq α] (x : EertreeNode α) (q : List α) : Bool :=
  decide ((eertreeParent q).1 = x) && (eertreeParent q).2.isSome

/-- For any palindrome `q`, `isEertreeChildOf x q = true` iff `∃ c, EertreeNode.wrap c x = q`. -/
theorem isEertreeChildOf_eq_true_iff {α : Type} [DecidableEq α] {x : EertreeNode α} {q : List α}
    (hq : q.Palindrome) :
    isEertreeChildOf x q = true ↔ ∃ c, EertreeNode.wrap c x = q := by
  unfold isEertreeChildOf
  by_cases hnil : q = []
  · subst hnil
    simp only [eertreeParent_nil, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
      false_iff]
    rintro ⟨c, hc⟩
    have hlen := congrArg List.length hc
    cases x <;> simp only [EertreeNode.length_wrap, List.length_nil] at hlen <;> omega
  · obtain ⟨par, c, hpe, hwr, _⟩ := eertreeParent_spec hq hnil
    rw [hpe]
    simp only [Option.isSome_some, Bool.and_true, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨c, hwr⟩
    · rintro ⟨b, hb⟩
      rw [← hwr] at hb
      exact (eertreeNode_wrap_injective hb).1.symm

/-- Representation invariant coupling a forward trie `T` with the lower state
`((T_nca, ed), tbl)` of `EertreeNCALowerSpec α` (and `EertreeIncrNCALowerSpec α`). -/
structure EertreeNCARep {α : Type} [DecidableEq α] (T : Trie α)
    (e : (ColoredTree (List α) α × (EertreeKey α → α → Option (EertreeKey α))) ×
      (EertreeMetaKey α → EertreeMetaVal α)) : Prop where
  /-- The NCA tree is rooted at the empty palindrome `[]`. -/
  nca_root : e.1.1.root = []
  /-- The NCA tree's vertices are exactly `T.distinctPalindromes` (size `D`). -/
  nca_nodes : e.1.1.nodes = T.distinctPalindromes
  /-- Every non-empty palindrome `p` has suffix-link parent `lps p.tail` in `T_nca`. -/
  nca_parent : ∀ p ∈ T.distinctPalindromes, p ≠ [] → e.1.1.parent p = some (lps p.tail)
  /-- Every palindrome `p` is colored by `slinkPrecChar (some p)` (`none` for `[]`). -/
  nca_color : ∀ p ∈ T.distinctPalindromes, e.1.1.color p = slinkPrecChar (some p)
  /-- The transition-edge dictionary represents exactly the active EERTREE edges. -/
  edges_eq : ∀ k c, e.1.2 k c = eertreeKeyEdgeMap T k c
  /-- `lpsKey u` stores `lps u` for every active trie node `u`. -/
  lps_eq : ∀ u ∈ T.nodes, e.2 (.lpsKey u) = .pal (lps u)
  /-- `slinkKey p` stores `lps p.tail` for every non-empty active palindrome `p`. -/
  slink_eq : ∀ p ∈ T.distinctPalindromes, p ≠ [] → e.2 (.slinkKey p) = .pal (lps p.tail)
  /-- `inCountKey p` stores the exact incoming link count `|{u ∈ T.nodes | lps u = p}|`. -/
  inCount_eq : ∀ p ∈ T.distinctPalindromes,
    e.2 (.inCountKey p) = .cnt (T.nodes.filter fun u ↦ lps u = p).card
  /-- `childCountKey x` stores the exact count of outgoing EERTREE transition edges from `x`. -/
  childCount_eq : ∀ x ∈ T.eertreeNodes,
    e.2 (.childCountKey x) =
      .cnt (T.distinctPalindromes.filter fun q ↦ isEertreeChildOf x q = true).card
  /-- `parentEdgeKey p` stores the unique parent edge `(par, c)` with `wrap c par = p`. -/
  parentEdge_eq : ∀ p ∈ T.distinctPalindromes, p ≠ [] →
    ∃ par c, e.2 (.parentEdgeKey p) = .pedge (some (par, c)) ∧
      par ∈ T.eertreeNodes ∧ EertreeNode.wrap c par = p
  /-- `palsKey` stores `T.distinctPalindromes`. -/
  pals_eq : e.2 .palsKey = .palset T.distinctPalindromes

/-- **Exact Linear `O(N)` Space Bounds for Algorithm 3 (`main.tex:1075-1084, 1141`)**:
the suffix-link NCA tree has exactly `D ≤ N + 1` nodes, and the total number of non-empty
transition-edge entries across the entire edge dictionary is at most `D - 1 ≤ N`. -/
theorem EertreeNCARep.space_bounds {α : Type} [DecidableEq α] [Fintype α] {T : Trie α}
    {e : (ColoredTree (List α) α × (EertreeKey α → α → Option (EertreeKey α))) ×
      (EertreeMetaKey α → EertreeMetaVal α)}
    (hr : EertreeNCARep T e) :
    e.1.1.nodes.card = T.distinctPalindromes.card ∧
    e.1.1.nodes.card ≤ T.nodes.card ∧
    (T.eertreeNodes.sigma fun x ↦
      Finset.univ.filter fun c : α ↦ (e.1.2 ⟨x⟩ c).isSome).card ≤ T.nodes.card := by
  have h1 : e.1.1.nodes.card = T.distinctPalindromes.card := by rw [hr.nca_nodes]
  have h2 : T.distinctPalindromes.card ≤ T.nodes.card := by
    have hcard := T.card_distinctPalindromes_le
    have hne : T.numEdges + 1 = T.nodes.card := T.numEdges_add_one
    omega
  refine ⟨h1, h1 ▸ h2, ?_⟩
  have hle_dp :
      (T.eertreeNodes.sigma fun x ↦
        Finset.univ.filter fun c : α ↦ (e.1.2 ⟨x⟩ c).isSome).card ≤
      T.distinctPalindromes.card := by
    refine Finset.card_le_card_of_injOn (fun xc ↦ EertreeNode.wrap xc.2 xc.1) ?_ ?_
    · intro xc hxc
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hxc
      have hsome := hxc.2.2
      rw [hr.edges_eq ⟨xc.1⟩ xc.2, eertreeKeyEdgeMap] at hsome
      split_ifs at hsome with hcond
      · exact hcond.2
      · simp at hsome
    · intro xc₁ _ xc₂ _ heq
      obtain ⟨hx, hc⟩ := eertreeNode_wrap_injective heq
      cases xc₁; cases xc₂; simp only at hx hc; subst hx; subst hc; rfl
  exact hle_dp.trans h2

/-- **Key Bridge Theorem (`main.tex:997-1000`)**: under `EertreeNCARep T e`, querying
`T_nca.inclusiveNCA p c` on the suffix-link tree returns `eertreeDlinkParent (some p) c`. -/
theorem EertreeNCARep.inclusiveNCA_eq {α : Type} [DecidableEq α] {T : Trie α}
    {e : (ColoredTree (List α) α × (EertreeKey α → α → Option (EertreeKey α))) ×
      (EertreeMetaKey α → EertreeMetaVal α)}
    (hr : EertreeNCARep T e) :
    ∀ n (p : List α), p.length = n → p ∈ T.distinctPalindromes → ∀ c : α,
      e.1.1.inclusiveNCA p c = eertreeDlinkParent (some p) c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hp c
    cases p with
    | nil =>
      have hrt : ([] : List α) = e.1.1.root := hr.nca_root.symm
      rw [ColoredTree.inclusiveNCA_eq_find?, hrt, e.1.1.ancList_root, ← hrt]
      have hcol : e.1.1.color [] = none := by
        rw [hr.nca_color [] hp]; rfl
      simp [hcol]
    | cons a rest =>
      have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
      have hp_nca : a :: rest ∈ e.1.1.nodes := hr.nca_nodes ▸ hp
      have hpar : e.1.1.parent (a :: rest) = some (lps rest) := hr.nca_parent (a :: rest) hp hne
      have hpar_mem : lps rest ∈ T.distinctPalindromes := by
        have hne_rt : a :: rest ≠ e.1.1.root := by rw [hr.nca_root]; exact hne
        obtain ⟨q, hq, hqp⟩ := e.1.1.parent_mem (a :: rest) hp_nca hne_rt
        rw [hpar] at hqp
        cases Option.some.inj hqp
        exact hr.nca_nodes ▸ hq
      have hlt : (lps rest).length < n := by
        have := (lps_isSuffix rest).length_le
        simp only [List.length_cons] at hlen; omega
      rw [ColoredTree.inclusiveNCA_eq_find?, e.1.1.ancList_of_parent hp_nca hpar, List.find?_cons,
        hr.nca_color (a :: rest) hp, eertreeDlinkParent_some_cons]
      split_ifs with hmatch
      · simp [hmatch]
      · simp only [decide_eq_false hmatch]
        exact ih (lps rest).length hlt (lps rest) rfl hpar_mem c

/-- Initial lower state for `Trie.rootOnly`. -/
@[expose] def eertreeNCALowerInit (α : Type) :
    (ColoredTree (List α) α × (EertreeKey α → α → Option (EertreeKey α))) ×
      (EertreeMetaKey α → EertreeMetaVal α) :=
  ((ColoredTree.singleton [] none, fun _ _ ↦ none), fun k ↦
    match k with
    | .lpsKey _ => .pal []
    | .slinkKey _ => .pal []
    | .inCountKey p => .cnt (if p = [] then 1 else 0)
    | .childCountKey _ => .cnt 0
    | .parentEdgeKey _ => .pedge none
    | .palsKey => .palset {[]})

/-- `eertreeNCALowerInit` satisfies `EertreeNCARep Trie.rootOnly`. -/
theorem eertreeNCARep_init (α : Type) [DecidableEq α] :
    EertreeNCARep (Trie.rootOnly (α := α)) (eertreeNCALowerInit α) where
  nca_root := rfl
  nca_nodes := by
    ext p
    simp only [eertreeNCALowerInit, ColoredTree.singleton_nodes, Finset.mem_singleton,
      Trie.mem_distinctPalindromes_iff_suffix, Trie.rootOnly_nodes]
    constructor
    · rintro rfl; exact ⟨List.Palindrome.nil, [], rfl, List.suffix_refl _⟩
    · rintro ⟨_, _, rfl, hsuf⟩; exact List.suffix_nil.mp hsuf
  nca_parent p hp hne := by
    rw [Trie.mem_distinctPalindromes_iff_suffix] at hp
    obtain ⟨_, v, hv, hsuf⟩ := hp
    simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
    subst hv; exact absurd (List.suffix_nil.mp hsuf) hne
  nca_color p hp := by
    rw [Trie.mem_distinctPalindromes_iff_suffix] at hp
    obtain ⟨_, v, hv, hsuf⟩ := hp
    simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
    subst hv; have hp0 : p = [] := List.suffix_nil.mp hsuf; subst hp0; rfl
  edges_eq k c := by
    unfold eertreeKeyEdgeMap
    split_ifs with h
    · exfalso
      obtain ⟨_, v, hv, hsuf⟩ := Trie.mem_distinctPalindromes_iff_suffix.mp h.2
      simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
      subst hv
      have hlen := congrArg List.length (List.suffix_nil.mp hsuf)
      rcases k with ⟨node⟩
      cases node <;> simp only [EertreeNode.length_wrap, List.length_nil] at hlen <;> omega
    · rfl
  lps_eq u hu := by
    simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hu
    subst hu; simp [eertreeNCALowerInit, lps_nil]
  slink_eq p hp hne := by
    rw [Trie.mem_distinctPalindromes_iff_suffix] at hp
    obtain ⟨_, v, hv, hsuf⟩ := hp
    simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
    subst hv; exact absurd (List.suffix_nil.mp hsuf) hne
  inCount_eq p hp := by
    rw [Trie.mem_distinctPalindromes_iff_suffix] at hp
    obtain ⟨_, v, hv, hsuf⟩ := hp
    simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
    subst hv; have hp0 : p = [] := List.suffix_nil.mp hsuf; subst hp0
    have hfilt : (Trie.rootOnly (α := α)).nodes.filter (fun u ↦ lps u = []) = {[]} := by
      ext u
      simp only [Trie.rootOnly_nodes, Finset.mem_filter, Finset.mem_singleton,
        and_iff_left_iff_imp]
      rintro rfl; exact lps_nil
    rw [hfilt]; simp [eertreeNCALowerInit]
  childCount_eq x _ := by
    simp only [eertreeNCALowerInit]
    congr 1; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq hch
    obtain ⟨hpal, v, hv, hsuf⟩ := Trie.mem_distinctPalindromes_iff_suffix.mp hq
    simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
    subst hv; have hq0 := List.suffix_nil.mp hsuf; subst hq0
    simp [isEertreeChildOf] at hch
  parentEdge_eq p hp hne := by
    rw [Trie.mem_distinctPalindromes_iff_suffix] at hp
    obtain ⟨_, v, hv, hsuf⟩ := hp
    simp only [Trie.rootOnly_nodes, Finset.mem_singleton] at hv
    subst hv; exact absurd (List.suffix_nil.mp hsuf) hne
  pals_eq := by
    change EertreeMetaVal.palset {[]} =
      EertreeMetaVal.palset (Trie.rootOnly (α := α)).distinctPalindromes
    apply congrArg EertreeMetaVal.palset
    ext p
    simp only [Finset.mem_singleton, Trie.mem_distinctPalindromes_iff_suffix, Trie.rootOnly_nodes]
    constructor
    · rintro rfl; exact ⟨List.Palindrome.nil, [], rfl, List.suffix_refl _⟩
    · rintro ⟨_, _, rfl, hsuf⟩; exact List.suffix_nil.mp hsuf

end EertreeNCALower

section EertreeNCAClients

variable {α : Type} [DecidableEq α]

/-- Decode a stored palindrome payload (`List α`). -/
@[expose] def decodePal : EertreeMetaVal α → List α
  | .pal p => p
  | _ => []

omit [DecidableEq α] in
/-- Decoding a `.pal` payload yields the stored palindrome. -/
@[simp] theorem decodePal_pal (p : List α) : decodePal (.pal p) = p := rfl

/-- Decode a stored natural-number counter. -/
@[expose] def decodeCnt : EertreeMetaVal α → ℕ
  | .cnt n => n
  | _ => 0

omit [DecidableEq α] in
/-- Decoding a `.cnt` payload yields the stored count. -/
@[simp] theorem decodeCnt_cnt (n : ℕ) : decodeCnt (α := α) (.cnt n) = n := rfl

/-- Decode a stored optional parent transition edge `(par, c)`. -/
@[expose] def decodePEdge : EertreeMetaVal α → Option (EertreeNode α × α)
  | .pedge e => e
  | _ => none

omit [DecidableEq α] in
/-- Decoding a `.pedge` payload yields the stored parent edge. -/
@[simp] theorem decodePEdge_pedge (e : Option (EertreeNode α × α)) :
    decodePEdge (.pedge e) = e := rfl

/-- Decode the stored finite set of active distinct palindromes. -/
@[expose] def decodePalSet : EertreeMetaVal α → Finset (List α)
  | .palset s => s
  | _ => ∅

omit [DecidableEq α] in
/-- Decoding a `.palset` payload yields the stored palindrome finset. -/
@[simp] theorem decodePalSet_palset (s : Finset (List α)) : decodePalSet (.palset s) = s := rfl

/-- Dynamic continuation for finishing a newly created palindrome `newPal = wrap c par` with
computed suffix link `sl`. -/
@[expose] def eertreeNCAFinish (u : List α) (c : α) (par : EertreeNode α) (sl : List α) :
    (EertreeNCALowerSpec α).Client Unit :=
  let newPal := EertreeNode.wrap c par
  let col := (precChar (u ++ [c]) (u ++ [c]).length sl.length).getD c
  PFunctor.FreeM.liftBind (.inl (.inr (.insert ⟨par⟩ c ⟨some newPal⟩))) fun _ ↦
  PFunctor.FreeM.liftBind (.inl (.inl (.insertLeaf sl newPal col))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.lpsKey (u ++ [c])) (.pal newPal))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.slinkKey newPal) (.pal sl))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.inCountKey newPal) (.cnt 1))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.get (.childCountKey par))) fun mvCC ↦
  PFunctor.FreeM.liftBind
    (.inr (.set (.childCountKey par) (.cnt (decodeCnt mvCC + 1)))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.childCountKey (some newPal)) (.cnt 0))) fun _ ↦
  PFunctor.FreeM.liftBind
    (.inr (.set (.parentEdgeKey newPal) (.pedge (some (par, c))))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
  (EertreeNCALowerSpec α).call
    (.inr (.set .palsKey (.palset (insert newPal (decodePalSet mvS)))))

/-- Dynamic continuation once parent `par` of `lps (u ++ [c])` has been located. -/
@[expose] def eertreeNCAInsertCont (u : List α) (c : α) (par : EertreeNode α) :
    (EertreeNCALowerSpec α).Client Unit :=
  PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨par⟩ c))) fun oe ↦
    match oe with
    | some ⟨some newPal⟩ =>
      PFunctor.FreeM.liftBind (.inr (.set (.lpsKey (u ++ [c])) (.pal newPal))) fun _ ↦
      PFunctor.FreeM.liftBind (.inr (.get (.inCountKey newPal))) fun mvK ↦
      (EertreeNCALowerSpec α).call
        (.inr (.set (.inCountKey newPal) (.cnt (decodeCnt mvK + 1))))
    | _ =>
      match par with
      | none => eertreeNCAFinish u c none []
      | some q =>
        PFunctor.FreeM.liftBind (.inl (.inl (.nca q c))) fun oy ↦
          match oy with
          | none =>
            PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨none⟩ c))) fun oe2 ↦
              eertreeNCAFinish u c (some q) (match oe2 with | some ⟨some s⟩ => s | _ => [])
          | some y =>
            PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
            PFunctor.FreeM.liftBind
              (.inl (.inr (.lookup ⟨some (decodePal mvS)⟩ c))) fun oe2 ↦
              eertreeNCAFinish u c (some q) (match oe2 with | some ⟨some s⟩ => s | _ => [])

/-- Method suite implementing `dynamicEertreeSpec α` over `EertreeNCALowerSpec α`
(**Algorithm 3**, `main.tex:989-1085, 1114-1143`). -/
@[expose] def eertreeDynamicNCAMethods :
    Methods (dynamicEertreeSpec α) (EertreeNCALowerSpec α)
  | .insertLeaf u c =>
    PFunctor.FreeM.liftBind (.inr (.get (.lpsKey u))) fun mvP ↦
      let p := decodePal mvP
      if precChar u u.length p.length = some c then
        eertreeNCAInsertCont u c (some p)
      else
        PFunctor.FreeM.liftBind (.inl (.inl (.nca p c))) fun oy ↦
          match oy with
          | none => eertreeNCAInsertCont u c none
          | some y =>
            PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
              eertreeNCAInsertCont u c (some (decodePal mvS))
  | .deleteLeaf v =>
    PFunctor.FreeM.liftBind (.inr (.get (.lpsKey v))) fun mvP ↦
      let p := decodePal mvP
      PFunctor.FreeM.liftBind (.inr (.get (.inCountKey p))) fun mvK ↦
      PFunctor.FreeM.liftBind (.inr (.get (.childCountKey (some p)))) fun mvCC ↦
        if decodeCnt mvK = 1 ∧ decodeCnt mvCC = 0 then
          PFunctor.FreeM.liftBind (.inr (.get (.parentEdgeKey p))) fun mvPE ↦
            match decodePEdge mvPE with
            | none => .pure ()
            | some (par, c) =>
              PFunctor.FreeM.liftBind (.inl (.inr (.delete ⟨par⟩ c))) fun _ ↦
              PFunctor.FreeM.liftBind (.inl (.inl (.deleteLeaf p))) fun _ ↦
              PFunctor.FreeM.liftBind (.inr (.set (.inCountKey p) (.cnt 0))) fun _ ↦
              PFunctor.FreeM.liftBind (.inr (.get (.childCountKey par))) fun mvPCC ↦
              PFunctor.FreeM.liftBind
                (.inr (.set (.childCountKey par) (.cnt (decodeCnt mvPCC - 1)))) fun _ ↦
              PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
              (EertreeNCALowerSpec α).call
                (.inr (.set .palsKey (.palset ((decodePalSet mvS).erase p))))
        else
          (EertreeNCALowerSpec α).call (.inr (.set (.inCountKey p) (.cnt (decodeCnt mvK - 1))))
  | .queryEertree =>
    PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
      .pure ((insert none ((decodePalSet mvS).image some) : Finset (EertreeNode α)))
  | .queryDistinctPals =>
    PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
      .pure (decodePalSet mvS)
  | .queryLps v =>
    PFunctor.FreeM.liftBind (.inr (.get (.lpsKey v))) fun mvP ↦
      .pure (decodePal mvP)

/-- Incremental counterpart of `eertreeNCAFinish`. -/
@[expose] def eertreeIncrNCAFinish (u : List α) (c : α) (par : EertreeNode α) (sl : List α) :
    (EertreeIncrNCALowerSpec α).Client Unit :=
  let newPal := EertreeNode.wrap c par
  let col := (precChar (u ++ [c]) (u ++ [c]).length sl.length).getD c
  PFunctor.FreeM.liftBind (.inl (.inr (.insert ⟨par⟩ c ⟨some newPal⟩))) fun _ ↦
  PFunctor.FreeM.liftBind (.inl (.inl (.insertLeaf sl newPal col))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.lpsKey (u ++ [c])) (.pal newPal))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.slinkKey newPal) (.pal sl))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.inCountKey newPal) (.cnt 1))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.get (.childCountKey par))) fun mvCC ↦
  PFunctor.FreeM.liftBind
    (.inr (.set (.childCountKey par) (.cnt (decodeCnt mvCC + 1)))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.set (.childCountKey (some newPal)) (.cnt 0))) fun _ ↦
  PFunctor.FreeM.liftBind
    (.inr (.set (.parentEdgeKey newPal) (.pedge (some (par, c))))) fun _ ↦
  PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
  (EertreeIncrNCALowerSpec α).call
    (.inr (.set .palsKey (.palset (insert newPal (decodePalSet mvS)))))

/-- Incremental counterpart of `eertreeNCAInsertCont`. -/
@[expose] def eertreeIncrNCAInsertCont (u : List α) (c : α) (par : EertreeNode α) :
    (EertreeIncrNCALowerSpec α).Client Unit :=
  PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨par⟩ c))) fun oe ↦
    match oe with
    | some ⟨some newPal⟩ =>
      PFunctor.FreeM.liftBind (.inr (.set (.lpsKey (u ++ [c])) (.pal newPal))) fun _ ↦
      PFunctor.FreeM.liftBind (.inr (.get (.inCountKey newPal))) fun mvK ↦
      (EertreeIncrNCALowerSpec α).call
        (.inr (.set (.inCountKey newPal) (.cnt (decodeCnt mvK + 1))))
    | _ =>
      match par with
      | none => eertreeIncrNCAFinish u c none []
      | some q =>
        PFunctor.FreeM.liftBind (.inl (.inl (.nca q c))) fun oy ↦
          match oy with
          | none =>
            PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨none⟩ c))) fun oe2 ↦
              eertreeIncrNCAFinish u c (some q) (match oe2 with | some ⟨some s⟩ => s | _ => [])
          | some y =>
            PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
            PFunctor.FreeM.liftBind
              (.inl (.inr (.lookup ⟨some (decodePal mvS)⟩ c))) fun oe2 ↦
              eertreeIncrNCAFinish u c (some q) (match oe2 with | some ⟨some s⟩ => s | _ => [])

/-- Incremental method suite for `incrEertreeSpec α` over `EertreeIncrNCALowerSpec α`
(**Theorem 4 & Corollary 4**, `main.tex:1079-1084`). -/
@[expose] def eertreeIncrNCAMethods :
    Methods (incrEertreeSpec α) (EertreeIncrNCALowerSpec α)
  | .insertLeaf u c =>
    PFunctor.FreeM.liftBind (.inr (.get (.lpsKey u))) fun mvP ↦
      let p := decodePal mvP
      if precChar u u.length p.length = some c then
        eertreeIncrNCAInsertCont u c (some p)
      else
        PFunctor.FreeM.liftBind (.inl (.inl (.nca p c))) fun oy ↦
          match oy with
          | none => eertreeIncrNCAInsertCont u c none
          | some y =>
            PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
              eertreeIncrNCAInsertCont u c (some (decodePal mvS))
  | .queryEertree =>
    PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
      .pure ((insert none ((decodePalSet mvS).image some) : Finset (EertreeNode α)))
  | .queryDistinctPals =>
    PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
      .pure (decodePalSet mvS)
  | .queryLps v =>
    PFunctor.FreeM.liftBind (.inr (.get (.lpsKey v))) fun mvP ↦
      .pure (decodePal mvP)

/-- Program expansion of `eertreeNCAFinish`. -/
theorem eertreeNCAFinish_eq_liftBind (u : List α) (c : α) (par : EertreeNode α) (sl : List α) :
    eertreeNCAFinish u c par sl =
      ((let newPal := EertreeNode.wrap c par
        let col := (precChar (u ++ [c]) (u ++ [c]).length sl.length).getD c
        PFunctor.FreeM.liftBind (.inl (.inr (.insert ⟨par⟩ c ⟨some newPal⟩))) fun _ ↦
        PFunctor.FreeM.liftBind (.inl (.inl (.insertLeaf sl newPal col))) fun _ ↦
        PFunctor.FreeM.liftBind (.inr (.set (.lpsKey (u ++ [c])) (.pal newPal))) fun _ ↦
        PFunctor.FreeM.liftBind (.inr (.set (.slinkKey newPal) (.pal sl))) fun _ ↦
        PFunctor.FreeM.liftBind (.inr (.set (.inCountKey newPal) (.cnt 1))) fun _ ↦
        PFunctor.FreeM.liftBind (.inr (.get (.childCountKey par))) fun mvCC ↦
        PFunctor.FreeM.liftBind
          (.inr (.set (.childCountKey par) (.cnt (decodeCnt mvCC + 1)))) fun _ ↦
        PFunctor.FreeM.liftBind (.inr (.set (.childCountKey (some newPal)) (.cnt 0))) fun _ ↦
        PFunctor.FreeM.liftBind
          (.inr (.set (.parentEdgeKey newPal) (.pedge (some (par, c))))) fun _ ↦
        PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
        (EertreeNCALowerSpec α).call
          (.inr (.set .palsKey (.palset (insert newPal (decodePalSet mvS)))))) :
        (EertreeNCALowerSpec α).Client Unit) := rfl

/-- Program expansion of `eertreeNCAInsertCont`. -/
theorem eertreeNCAInsertCont_eq_liftBind (u : List α) (c : α) (par : EertreeNode α) :
    eertreeNCAInsertCont u c par =
      ((PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨par⟩ c))) fun oe ↦
          match oe with
          | some ⟨some newPal⟩ =>
            PFunctor.FreeM.liftBind (.inr (.set (.lpsKey (u ++ [c])) (.pal newPal))) fun _ ↦
            PFunctor.FreeM.liftBind (.inr (.get (.inCountKey newPal))) fun mvK ↦
            (EertreeNCALowerSpec α).call
              (.inr (.set (.inCountKey newPal) (.cnt (decodeCnt mvK + 1))))
          | _ =>
            match par with
            | none => eertreeNCAFinish u c none []
            | some q =>
              PFunctor.FreeM.liftBind (.inl (.inl (.nca q c))) fun oy ↦
                match oy with
                | none =>
                  PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨none⟩ c))) fun oe2 ↦
                    eertreeNCAFinish u c (some q)
                      (match oe2 with | some ⟨some s⟩ => s | _ => [])
                | some y =>
                  PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
                  PFunctor.FreeM.liftBind
                    (.inl (.inr (.lookup ⟨some (decodePal mvS)⟩ c))) fun oe2 ↦
                    eertreeNCAFinish u c (some q)
                      (match oe2 with | some ⟨some s⟩ => s | _ => [])) :
        (EertreeNCALowerSpec α).Client Unit) := rfl

/-- Program expansion of `eertreeIncrNCAInsertCont`. -/
theorem eertreeIncrNCAInsertCont_eq_liftBind (u : List α) (c : α) (par : EertreeNode α) :
    eertreeIncrNCAInsertCont u c par =
      ((PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨par⟩ c))) fun oe ↦
          match oe with
          | some ⟨some newPal⟩ =>
            PFunctor.FreeM.liftBind (.inr (.set (.lpsKey (u ++ [c])) (.pal newPal))) fun _ ↦
            PFunctor.FreeM.liftBind (.inr (.get (.inCountKey newPal))) fun mvK ↦
            (EertreeIncrNCALowerSpec α).call
              (.inr (.set (.inCountKey newPal) (.cnt (decodeCnt mvK + 1))))
          | _ =>
            match par with
            | none => eertreeIncrNCAFinish u c none []
            | some q =>
              PFunctor.FreeM.liftBind (.inl (.inl (.nca q c))) fun oy ↦
                match oy with
                | none =>
                  PFunctor.FreeM.liftBind (.inl (.inr (.lookup ⟨none⟩ c))) fun oe2 ↦
                    eertreeIncrNCAFinish u c (some q)
                      (match oe2 with | some ⟨some s⟩ => s | _ => [])
                | some y =>
                  PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
                  PFunctor.FreeM.liftBind
                    (.inl (.inr (.lookup ⟨some (decodePal mvS)⟩ c))) fun oe2 ↦
                    eertreeIncrNCAFinish u c (some q)
                      (match oe2 with | some ⟨some s⟩ => s | _ => [])) :
        (EertreeIncrNCALowerSpec α).Client Unit) := rfl

/-- Method equation of `eertreeDynamicNCAMethods` on `.insertLeaf`. -/
theorem eertreeDynamicNCAMethods_insertLeaf (u : List α) (c : α) :
    eertreeDynamicNCAMethods (.insertLeaf u c) =
      ((PFunctor.FreeM.liftBind (.inr (.get (.lpsKey u))) fun mvP ↦
          let p := decodePal mvP
          if precChar u u.length p.length = some c then
            eertreeNCAInsertCont u c (some p)
          else
            PFunctor.FreeM.liftBind (.inl (.inl (.nca p c))) fun oy ↦
              match oy with
              | none => eertreeNCAInsertCont u c none
              | some y =>
                PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
                  eertreeNCAInsertCont u c (some (decodePal mvS))) :
        (EertreeNCALowerSpec α).Client Unit) := rfl

/-- Method equation of `eertreeDynamicNCAMethods` on `.deleteLeaf`. -/
theorem eertreeDynamicNCAMethods_deleteLeaf (v : List α) :
    eertreeDynamicNCAMethods (.deleteLeaf v) =
      ((PFunctor.FreeM.liftBind (.inr (.get (.lpsKey v))) fun mvP ↦
          let p := decodePal mvP
          PFunctor.FreeM.liftBind (.inr (.get (.inCountKey p))) fun mvK ↦
          PFunctor.FreeM.liftBind (.inr (.get (.childCountKey (some p)))) fun mvCC ↦
            if decodeCnt mvK = 1 ∧ decodeCnt mvCC = 0 then
              PFunctor.FreeM.liftBind (.inr (.get (.parentEdgeKey p))) fun mvPE ↦
                match decodePEdge mvPE with
                | none => .pure ()
                | some (par, c) =>
                  PFunctor.FreeM.liftBind (.inl (.inr (.delete ⟨par⟩ c))) fun _ ↦
                  PFunctor.FreeM.liftBind (.inl (.inl (.deleteLeaf p))) fun _ ↦
                  PFunctor.FreeM.liftBind (.inr (.set (.inCountKey p) (.cnt 0))) fun _ ↦
                  PFunctor.FreeM.liftBind (.inr (.get (.childCountKey par))) fun mvPCC ↦
                  PFunctor.FreeM.liftBind
                    (.inr (.set (.childCountKey par) (.cnt (decodeCnt mvPCC - 1)))) fun _ ↦
                  PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
                  (EertreeNCALowerSpec α).call
                    (.inr (.set .palsKey (.palset ((decodePalSet mvS).erase p))))
            else
              (EertreeNCALowerSpec α).call
                (.inr (.set (.inCountKey p) (.cnt (decodeCnt mvK - 1))))) :
        (EertreeNCALowerSpec α).Client Unit) := rfl

/-- Method equation of `eertreeDynamicNCAMethods` on `.queryEertree`. -/
theorem eertreeDynamicNCAMethods_queryEertree :
    eertreeDynamicNCAMethods (α := α) .queryEertree =
      ((PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
          .pure ((insert none ((decodePalSet mvS).image some) : Finset (EertreeNode α)))) :
        (EertreeNCALowerSpec α).Client (Finset (EertreeNode α))) := rfl

/-- Method equation of `eertreeDynamicNCAMethods` on `.queryDistinctPals`. -/
theorem eertreeDynamicNCAMethods_queryDistinctPals :
    eertreeDynamicNCAMethods (α := α) .queryDistinctPals =
      ((PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
          .pure (decodePalSet mvS)) :
        (EertreeNCALowerSpec α).Client (Finset (List α))) := rfl

/-- Method equation of `eertreeDynamicNCAMethods` on `.queryLps`. -/
theorem eertreeDynamicNCAMethods_queryLps (v : List α) :
    eertreeDynamicNCAMethods (.queryLps v) =
      ((PFunctor.FreeM.liftBind (.inr (.get (.lpsKey v))) fun mvP ↦
          .pure (decodePal mvP)) :
        (EertreeNCALowerSpec α).Client (List α)) := rfl

/-- Method equation of `eertreeIncrNCAMethods` on `.insertLeaf`. -/
theorem eertreeIncrNCAMethods_insertLeaf (u : List α) (c : α) :
    eertreeIncrNCAMethods (.insertLeaf u c) =
      ((PFunctor.FreeM.liftBind (.inr (.get (.lpsKey u))) fun mvP ↦
          let p := decodePal mvP
          if precChar u u.length p.length = some c then
            eertreeIncrNCAInsertCont u c (some p)
          else
            PFunctor.FreeM.liftBind (.inl (.inl (.nca p c))) fun oy ↦
              match oy with
              | none => eertreeIncrNCAInsertCont u c none
              | some y =>
                PFunctor.FreeM.liftBind (.inr (.get (.slinkKey y))) fun mvS ↦
                  eertreeIncrNCAInsertCont u c (some (decodePal mvS))) :
        (EertreeIncrNCALowerSpec α).Client Unit) := rfl

/-- Method equation of `eertreeIncrNCAMethods` on `.queryEertree`. -/
theorem eertreeIncrNCAMethods_queryEertree :
    eertreeIncrNCAMethods (α := α) .queryEertree =
      ((PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
          .pure ((insert none ((decodePalSet mvS).image some) : Finset (EertreeNode α)))) :
        (EertreeIncrNCALowerSpec α).Client (Finset (EertreeNode α))) := rfl

/-- Method equation of `eertreeIncrNCAMethods` on `.queryDistinctPals`. -/
theorem eertreeIncrNCAMethods_queryDistinctPals :
    eertreeIncrNCAMethods (α := α) .queryDistinctPals =
      ((PFunctor.FreeM.liftBind (.inr (.get .palsKey)) fun mvS ↦
          .pure (decodePalSet mvS)) :
        (EertreeIncrNCALowerSpec α).Client (Finset (List α))) := rfl

/-- Method equation of `eertreeIncrNCAMethods` on `.queryLps`. -/
theorem eertreeIncrNCAMethods_queryLps (v : List α) :
    eertreeIncrNCAMethods (.queryLps v) =
      ((PFunctor.FreeM.liftBind (.inr (.get (.lpsKey v))) fun mvP ↦
          .pure (decodePal mvP)) :
        (EertreeIncrNCALowerSpec α).Client (List α)) := rfl

end EertreeNCAClients

section EertreeNCAStepping

variable {α : Type} [DecidableEq α]

/-- Non-unfolding validity stepping lemma for an NCA lower call. -/
theorem eertreeNCA_vh_nca {β : Type} {nca nca' : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : SemiDynamicNCAOp (List α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inl o))}
    (hs : semiDynamicNCAStepFn nca o = (nca', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inl o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).ValidHistory ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inl (.inl o)) k)) ↔
    semiDynamicNCAValid nca o ∧
      (EertreeNCALowerSpec α).ValidHistory ((nca', ed), tbl)
        ((EertreeNCALowerSpec α).clientHistory ((nca', ed), tbl) (k r)) := by
  change semiDynamicNCAValid nca o ∧
    (EertreeNCALowerSpec α).ValidHistory (((semiDynamicNCAStepFn nca o).1, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory (((semiDynamicNCAStepFn nca o).1, ed), tbl)
        (k (semiDynamicNCAStepFn nca o).2)) ↔ _
  rw [hs]

/-- Non-unfolding result stepping lemma for an NCA lower call. -/
theorem eertreeNCA_res_nca {β : Type} {nca nca' : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : SemiDynamicNCAOp (List α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inl o))}
    (hs : semiDynamicNCAStepFn nca o = (nca', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inl o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientResult ((nca, ed), tbl) (.liftBind (.inl (.inl o)) k) =
      (EertreeNCALowerSpec α).clientResult ((nca', ed), tbl) (k r) := by
  change (EertreeNCALowerSpec α).clientResult (((semiDynamicNCAStepFn nca o).1, ed), tbl)
    (k (semiDynamicNCAStepFn nca o).2) = _
  rw [hs]

/-- Non-unfolding state stepping lemma for an NCA lower call. -/
theorem eertreeNCA_st_nca {β : Type} {nca nca' : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : SemiDynamicNCAOp (List α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inl o))}
    (hs : semiDynamicNCAStepFn nca o = (nca', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inl o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientState ((nca, ed), tbl) (.liftBind (.inl (.inl o)) k) =
      (EertreeNCALowerSpec α).clientState ((nca', ed), tbl) (k r) := by
  change (EertreeNCALowerSpec α).clientState (((semiDynamicNCAStepFn nca o).1, ed), tbl)
    (k (semiDynamicNCAStepFn nca o).2) = _
  rw [hs]

/-- Non-unfolding cost stepping lemma for an NCA lower call. -/
theorem eertreeNCA_cost_nca {β : Type}
    (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    {nca nca' : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : SemiDynamicNCAOp (List α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inl o))}
    (hs : semiDynamicNCAStepFn nca o = (nca', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inl o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).totalCost ch ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inl (.inl o)) k)) =
    ch ((nca, ed), tbl) (.inl (.inl o)) +
      (EertreeNCALowerSpec α).totalCost ch ((nca', ed), tbl)
        ((EertreeNCALowerSpec α).clientHistory ((nca', ed), tbl) (k r)) := by
  change ch ((nca, ed), tbl) (.inl (.inl o)) +
    (EertreeNCALowerSpec α).totalCost ch (((semiDynamicNCAStepFn nca o).1, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory (((semiDynamicNCAStepFn nca o).1, ed), tbl)
        (k (semiDynamicNCAStepFn nca o).2)) = _
  rw [hs]

/-- Non-unfolding validity stepping lemma for an edge-dictionary lower call. -/
theorem eertreeNCA_vh_ed {β : Type} {nca : ColoredTree (List α) α}
    {ed ed' : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : EdgeDictOp (EertreeKey α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inr o))}
    (hs : edgeDictStepFn ed o = (ed', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inr o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).ValidHistory ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inl (.inr o)) k)) ↔
    (EertreeNCALowerSpec α).ValidHistory ((nca, ed'), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed'), tbl) (k r)) := by
  change True ∧
    (EertreeNCALowerSpec α).ValidHistory ((nca, (edgeDictStepFn ed o).1), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, (edgeDictStepFn ed o).1), tbl)
        (k (edgeDictStepFn ed o).2)) ↔ _
  rw [hs]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Non-unfolding result stepping lemma for an edge-dictionary lower call. -/
theorem eertreeNCA_res_ed {β : Type} {nca : ColoredTree (List α) α}
    {ed ed' : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : EdgeDictOp (EertreeKey α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inr o))}
    (hs : edgeDictStepFn ed o = (ed', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inr o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientResult ((nca, ed), tbl) (.liftBind (.inl (.inr o)) k) =
      (EertreeNCALowerSpec α).clientResult ((nca, ed'), tbl) (k r) := by
  change (EertreeNCALowerSpec α).clientResult ((nca, (edgeDictStepFn ed o).1), tbl)
    (k (edgeDictStepFn ed o).2) = _
  rw [hs]

/-- Non-unfolding state stepping lemma for an edge-dictionary lower call. -/
theorem eertreeNCA_st_ed {β : Type} {nca : ColoredTree (List α) α}
    {ed ed' : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : EdgeDictOp (EertreeKey α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inr o))}
    (hs : edgeDictStepFn ed o = (ed', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inr o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientState ((nca, ed), tbl) (.liftBind (.inl (.inr o)) k) =
      (EertreeNCALowerSpec α).clientState ((nca, ed'), tbl) (k r) := by
  change (EertreeNCALowerSpec α).clientState ((nca, (edgeDictStepFn ed o).1), tbl)
    (k (edgeDictStepFn ed o).2) = _
  rw [hs]

/-- Non-unfolding cost stepping lemma for an edge-dictionary lower call. -/
theorem eertreeNCA_cost_ed {β : Type}
    (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    {nca : ColoredTree (List α) α}
    {ed ed' : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {o : EdgeDictOp (EertreeKey α) α} {r : (EertreeNCALowerSpec α).Result (.inl (.inr o))}
    (hs : edgeDictStepFn ed o = (ed', r))
    (k : (EertreeNCALowerSpec α).Result (.inl (.inr o)) → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).totalCost ch ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inl (.inr o)) k)) =
    ch ((nca, ed), tbl) (.inl (.inr o)) +
      (EertreeNCALowerSpec α).totalCost ch ((nca, ed'), tbl)
        ((EertreeNCALowerSpec α).clientHistory ((nca, ed'), tbl) (k r)) := by
  change ch ((nca, ed), tbl) (.inl (.inr o)) +
    (EertreeNCALowerSpec α).totalCost ch ((nca, (edgeDictStepFn ed o).1), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, (edgeDictStepFn ed o).1), tbl)
        (k (edgeDictStepFn ed o).2)) = _
  rw [hs]

/-- Non-unfolding validity stepping lemma for a metadata `get`. -/
theorem eertreeNCA_vh_get {β : Type} (nca : ColoredTree (List α) α)
    (ed : EertreeKey α → α → Option (EertreeKey α)) (tbl : EertreeMetaKey α → EertreeMetaVal α)
    (k : EertreeMetaKey α) (cont : EertreeMetaVal α → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).ValidHistory ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inr (.get k)) cont)) ↔
    (EertreeNCALowerSpec α).ValidHistory ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (cont (tbl k))) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Validity stepping lemma for a metadata `get` with known table entry. -/
theorem eertreeNCA_vh_get_eq {β : Type} {nca : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {k : EertreeMetaKey α} {val : EertreeMetaVal α} (hval : tbl k = val)
    (cont : EertreeMetaVal α → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).ValidHistory ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inr (.get k)) cont)) ↔
    (EertreeNCALowerSpec α).ValidHistory ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (cont val)) := by
  rw [eertreeNCA_vh_get, hval]

/-- Non-unfolding result stepping lemma for a metadata `get`. -/
theorem eertreeNCA_res_get {β : Type} (nca : ColoredTree (List α) α)
    (ed : EertreeKey α → α → Option (EertreeKey α)) (tbl : EertreeMetaKey α → EertreeMetaVal α)
    (k : EertreeMetaKey α) (cont : EertreeMetaVal α → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientResult ((nca, ed), tbl) (.liftBind (.inr (.get k)) cont) =
      (EertreeNCALowerSpec α).clientResult ((nca, ed), tbl) (cont (tbl k)) := rfl

/-- Non-unfolding state stepping lemma for a metadata `get`. -/
theorem eertreeNCA_st_get {β : Type} (nca : ColoredTree (List α) α)
    (ed : EertreeKey α → α → Option (EertreeKey α)) (tbl : EertreeMetaKey α → EertreeMetaVal α)
    (k : EertreeMetaKey α) (cont : EertreeMetaVal α → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientState ((nca, ed), tbl) (.liftBind (.inr (.get k)) cont) =
      (EertreeNCALowerSpec α).clientState ((nca, ed), tbl) (cont (tbl k)) := rfl

/-- State stepping lemma for a metadata `get` with known table entry. -/
theorem eertreeNCA_st_get_eq {β : Type} {nca : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    {k : EertreeMetaKey α} {val : EertreeMetaVal α} (hval : tbl k = val)
    (cont : EertreeMetaVal α → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientState ((nca, ed), tbl) (.liftBind (.inr (.get k)) cont) =
      (EertreeNCALowerSpec α).clientState ((nca, ed), tbl) (cont val) := by
  rw [eertreeNCA_st_get, hval]

/-- Non-unfolding cost stepping lemma for a metadata `get`. -/
theorem eertreeNCA_cost_get {β : Type}
    (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    (nca : ColoredTree (List α) α) (ed : EertreeKey α → α → Option (EertreeKey α))
    (tbl : EertreeMetaKey α → EertreeMetaVal α) (k : EertreeMetaKey α)
    (cont : EertreeMetaVal α → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).totalCost ch ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inr (.get k)) cont)) =
    ch ((nca, ed), tbl) (.inr (.get k)) +
      (EertreeNCALowerSpec α).totalCost ch ((nca, ed), tbl)
        ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (cont (tbl k))) := rfl

/-- Cost stepping lemma for a metadata `get` with known table entry. -/
theorem eertreeNCA_cost_get_eq {β : Type}
    (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    {nca : ColoredTree (List α) α} {ed : EertreeKey α → α → Option (EertreeKey α)}
    {tbl : EertreeMetaKey α → EertreeMetaVal α} {k : EertreeMetaKey α} {val : EertreeMetaVal α}
    (hval : tbl k = val) (cont : EertreeMetaVal α → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).totalCost ch ((nca, ed), tbl)
      ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (.liftBind (.inr (.get k)) cont)) =
    ch ((nca, ed), tbl) (.inr (.get k)) +
      (EertreeNCALowerSpec α).totalCost ch ((nca, ed), tbl)
        ((EertreeNCALowerSpec α).clientHistory ((nca, ed), tbl) (cont val)) := by
  rw [eertreeNCA_cost_get, hval]

/-- Non-unfolding validity stepping lemma for a metadata `set`. -/
theorem eertreeNCA_vh_set {β : Type} (s : (EertreeNCALowerSpec α).State) (k : EertreeMetaKey α)
    (v : EertreeMetaVal α) (cont : Unit → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).ValidHistory s
      ((EertreeNCALowerSpec α).clientHistory s (.liftBind (.inr (.set k v)) cont)) ↔
    (EertreeNCALowerSpec α).ValidHistory (s.1, Function.update s.2 k v)
      ((EertreeNCALowerSpec α).clientHistory (s.1, Function.update s.2 k v) (cont ())) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

/-- Non-unfolding result stepping lemma for a metadata `set`. -/
theorem eertreeNCA_res_set {β : Type} (s : (EertreeNCALowerSpec α).State) (k : EertreeMetaKey α)
    (v : EertreeMetaVal α) (cont : Unit → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientResult s (.liftBind (.inr (.set k v)) cont) =
      (EertreeNCALowerSpec α).clientResult (s.1, Function.update s.2 k v) (cont ()) := rfl

/-- Non-unfolding state stepping lemma for a metadata `set`. -/
theorem eertreeNCA_st_set {β : Type} (s : (EertreeNCALowerSpec α).State) (k : EertreeMetaKey α)
    (v : EertreeMetaVal α) (cont : Unit → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).clientState s (.liftBind (.inr (.set k v)) cont) =
      (EertreeNCALowerSpec α).clientState (s.1, Function.update s.2 k v) (cont ()) := rfl

/-- Non-unfolding cost stepping lemma for a metadata `set`. -/
theorem eertreeNCA_cost_set {β : Type}
    (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    (s : (EertreeNCALowerSpec α).State) (k : EertreeMetaKey α)
    (v : EertreeMetaVal α) (cont : Unit → (EertreeNCALowerSpec α).Client β) :
    (EertreeNCALowerSpec α).totalCost ch s
      ((EertreeNCALowerSpec α).clientHistory s (.liftBind (.inr (.set k v)) cont)) =
    ch s (.inr (.set k v)) +
      (EertreeNCALowerSpec α).totalCost ch (s.1, Function.update s.2 k v)
        ((EertreeNCALowerSpec α).clientHistory (s.1, Function.update s.2 k v) (cont ())) := rfl

/-- Validity of a terminal metadata `set` call. -/
theorem eertreeNCA_vh_call_set (s : (EertreeNCALowerSpec α).State) (k : EertreeMetaKey α)
    (v : EertreeMetaVal α) :
    (EertreeNCALowerSpec α).ValidHistory s
      ((EertreeNCALowerSpec α).clientHistory s
        ((EertreeNCALowerSpec α).call (.inr (.set k v)))) :=
  ⟨trivial, trivial⟩

/-- Cost of a terminal metadata `set` call. -/
theorem eertreeNCA_cost_call_set
    (ch : (EertreeNCALowerSpec α).State → (EertreeNCALowerSpec α).Op → ℕ)
    (s : (EertreeNCALowerSpec α).State) (k : EertreeMetaKey α) (v : EertreeMetaVal α) :
    (EertreeNCALowerSpec α).totalCost ch s
      ((EertreeNCALowerSpec α).clientHistory s
        ((EertreeNCALowerSpec α).call (.inr (.set k v)))) =
    ch s (.inr (.set k v)) := by
  change ch s (.inr (.set k v)) + 0 = _; omega

/-- Resolving `eertreeDlink (some p) c` via 1 NCA query + `≤ 1` `slinkKey` lookup. -/
theorem eertreeNCA_dlink_resolve {T : Trie α} {nca : ColoredTree (List α) α}
    {ed : EertreeKey α → α → Option (EertreeKey α)} {tbl : EertreeMetaKey α → EertreeMetaVal α}
    (hr : EertreeNCARep T ((nca, ed), tbl)) {p : List α} (hp : p ∈ T.distinctPalindromes)
    (c : α) :
    (match nca.inclusiveNCA p c with
      | none => none
      | some y => some (decodePal (tbl (.slinkKey y)))) = eertreeDlink (some p) c := by
  have hinc : nca.inclusiveNCA p c = eertreeDlinkParent (some p) c :=
    hr.inclusiveNCA_eq p.length p rfl hp c
  rw [eertreeDlink_eq_slink_dlinkParent, ← hinc]
  cases h : nca.inclusiveNCA p c with
  | none => rfl
  | some y =>
    have hfind : (nca.ancList p).find? (fun x ↦ decide (nca.color x = some c)) = some y := h
    have hy_mem : y ∈ nca.nodes :=
      nca.mem_nodes_of_mem_ancList (hr.nca_nodes ▸ hp) (List.mem_of_find?_eq_some hfind)
    have hy_dp : y ∈ T.distinctPalindromes := hr.nca_nodes ▸ hy_mem
    have hy_ne : y ≠ [] := by
      intro h0
      have hdec := List.find?_some hfind
      have hcol : nca.color y = some c := of_decide_eq_true hdec
      rw [h0, hr.nca_color [] (h0 ▸ hy_dp)] at hcol
      simp at hcol
    have hsl : tbl (.slinkKey y) = .pal (lps y.tail) := hr.slink_eq y hy_dp hy_ne
    dsimp only
    rw [hsl]
    cases y with
    | nil => exact absurd rfl hy_ne
    | cons a rest => rfl

/-- If `p ∉ T.distinctPalindromes`, then no `wrap c (some p)` can belong to
`T.distinctPalindromes`. -/
theorem wrap_not_mem_of_not_mem {T : Trie α} {p : List α}
    (hnot : p ∉ T.distinctPalindromes) (c : α) :
    EertreeNode.wrap c (some p) ∉ T.distinctPalindromes := by
  intro hmem
  obtain ⟨hpal, v, hv, ⟨pre, hpre⟩⟩ := Trie.mem_distinctPalindromes_iff_suffix.mp hmem
  have hp_pal : p.Palindrome := by
    have hrev : (c :: (p ++ [c])).reverse = c :: (p ++ [c]) := hpal.reverse_eq
    have hrev' : c :: (p.reverse ++ [c]) = c :: (p ++ [c]) := by simpa using hrev
    exact palindrome_of_rev (List.append_inj_left' (List.cons.inj hrev').2 rfl)
  have hpref : (pre ++ [c]) ++ p <+: v :=
    ⟨[c], by simpa [List.append_assoc] using hpre⟩
  exact hnot (Trie.mem_distinctPalindromes_iff_suffix.mpr
    ⟨hp_pal, (pre ++ [c]) ++ p, T.prefix_closed hpref hv, List.suffix_append _ _⟩)

/-- `T.ShouldDeletePal v` iff `inCount = 1 ∧ childCount = 0` using `isEertreeChildOf`. -/
theorem shouldDeletePal_iff_child_counts {T : Trie α} {v : List α} (hv : T.IsLeaf v) :
    T.ShouldDeletePal v ↔
      (T.nodes.filter fun u ↦ lps u = lps v).card = 1 ∧
      (T.distinctPalindromes.filter fun q ↦ isEertreeChildOf (some (lps v)) q = true).card = 0 := by
  have hcond1 : (∀ c : α, EertreeNode.wrap c (some (lps v)) ∉ T.distinctPalindromes) ↔
      (T.distinctPalindromes.filter fun q ↦
        isEertreeChildOf (some (lps v)) q = true).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro hno q hq hch
      have hpal := (Trie.mem_distinctPalindromes_iff_suffix.mp hq).1
      obtain ⟨c, rfl⟩ := (isEertreeChildOf_eq_true_iff hpal).mp hch
      exact hno c hq
    · intro hemp c hc
      have hpal := (Trie.mem_distinctPalindromes_iff_suffix.mp hc).1
      exact hemp hc ((isEertreeChildOf_eq_true_iff hpal).mpr ⟨c, rfl⟩)
  have hcond2 : (∀ u ∈ T.nodes, lps u = lps v → u = v) ↔
      (T.nodes.filter fun u ↦ lps u = lps v).card = 1 := by
    have hv_in : v ∈ T.nodes.filter fun u ↦ lps u = lps v := Finset.mem_filter.mpr ⟨hv.1, rfl⟩
    rw [Finset.card_eq_one]
    constructor
    · intro huniq
      refine ⟨v, ?_⟩; ext u
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq u h.1 h.2, fun h ↦ by rw [h]; exact ⟨hv.1, rfl⟩⟩
    · rintro ⟨w, hw⟩ u hu hlps
      have hu_in : u ∈ T.nodes.filter fun x ↦ lps x = lps v := Finset.mem_filter.mpr ⟨hu, hlps⟩
      rw [hw, Finset.mem_singleton] at hv_in hu_in
      exact hu_in.trans hv_in.symm
  exact (and_congr hcond1 hcond2).trans and_comm

end EertreeNCAStepping

end Papers.arxiv_2601_16485
