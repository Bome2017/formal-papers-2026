module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Sierra Miranda, Yunsong Wang, and
   Lukas Zenger, "Proof Theory for Non-Contingency Logic", arXiv:2609.38975,
   https://arxiv.org/abs/2609.38975. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38975.RuleStep
import Mathlib.Data.Nat.Pairing

/-!
# Proof-Search Trees and Fairness for $\mathrm{NCL}_{\mathbf{G}}$

Formalization of fair proof-search trees, branches, and existence of proof-search trees for the
labelled sequent calculi $\mathrm{NCL}_{\mathbf{G}}$:
- Possibly infinite proof-search trees `ProofSearchTree` on `List Bool` positions and prefix
  preservation `ProofSearchTree.preserves_of_prefix`.
- Unified finite and infinite branches `SearchBranch` (`SearchBranch.HasIndex`,
  `SearchBranch.nodeAt`, `SearchBranch.seqAt`, `SearchBranch.mem_nodeAt`,
  `SearchBranch.preserves_of_le`, `SearchBranch.IsAxiomBranch`,
  `SearchBranch.isAxiomBranch_iff_exists_isInitial`), branch fairness `SearchBranch.IsFair`, and
  `ProofSearchTree.branch_isFair`.
- Countability instances `instCountableNclFormula` and `instCountableLabelledFormula`, and
  existence of fair proof-search trees `exists_proofSearchTree` via a depth-indexed pairing
  schedule.

## Main declarations

- `ProofSearchTree`, `ProofSearchTree.IsProof`, `ProofSearchTree.IsProof.provable`,
  `ProofSearchTree.isProof_iff_forall_isAxiomBranch`, `ProofSearchTree.preserves_of_prefix`
- `SearchBranch`, `SearchBranch.HasIndex`, `SearchBranch.nodeAt`, `SearchBranch.seqAt`,
  `SearchBranch.mem_nodeAt`, `SearchBranch.preserves_of_le`, `SearchBranch.IsAxiomBranch`,
  `SearchBranch.isAxiomBranch_iff_exists_isInitial`, `SearchBranch.IsFair`,
  `ProofSearchTree.branch_isFair`
- `instCountableNclFormula`, `instCountableLabelledFormula`, `exists_proofSearchTree`

## Source correspondence

- `Conference_Final_Version.tex` (Section 4, Definition 15 and Lemma 8): proof-search trees,
  infinite-branch fairness, and existence of proof-search trees for every sequent over countable
  variable and label sets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38975

universe u v

/-! ### Proof-Search Trees and Fairness -/

section ProofSearchTreesAndFairness

variable {V : Type v} {K : Type u}

/-- A possibly infinite proof-search tree for a root sequent `σ` in $\mathrm{NCL}_{\mathbf{G}}$,
indexed by finite binary paths `List Bool`. -/
structure ProofSearchTree {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) : Type (max u v) where
  /-- Set of positions belonging to the tree. -/
  inTree : Set (List Bool)
  /-- Sequent labelling each position. -/
  seq : List Bool → Sequent V K
  /-- The root position `[]` belongs to the tree. -/
  root_mem : [] ∈ inTree
  /-- The root position `[]` is labelled by `σ`. -/
  root_seq : seq [] = σ
  /-- Tree membership is closed under prefixes. -/
  prefix_mem : ∀ {p q : List Bool}, p <+: q → q ∈ inTree → p ∈ inTree
  /-- Rule step applied at each tree node, or `none` at a leaf. -/
  nodeStep : ∀ p : List Bool, p ∈ inTree → Option (RuleStep G (seq p))
  /-- A node is a leaf iff its sequent is initial or saturated. -/
  leaf_iff : ∀ (p : List Bool) (hp : p ∈ inTree),
    nodeStep p hp = none ↔ IsInitial (seq p) ∨ IsSaturated G (seq p)
  /-- Every internal node has a left child (`false`). -/
  child_mem_false : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
    nodeStep p hp = some step → p ++ [false] ∈ inTree
  /-- The left child (`false`) is labelled by `step.leftPremise`. -/
  child_seq_false : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
    nodeStep p hp = some step → seq (p ++ [false]) = step.leftPremise
  /-- An internal node has a right child (`true`) iff `step.hasRightChild = true`. -/
  child_mem_true_iff : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
    nodeStep p hp = some step → (p ++ [true] ∈ inTree ↔ step.hasRightChild = true)
  /-- When `step.hasRightChild = true`, the right child (`true`) is labelled by
  `step.rightPremise`. -/
  child_seq_true : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
    nodeStep p hp = some step → step.hasRightChild = true →
      seq (p ++ [true]) = step.rightPremise
  /-- Leaves have no children in the tree. -/
  leaf_no_child : ∀ (p : List Bool) (hp : p ∈ inTree),
    nodeStep p hp = none → ∀ b : Bool, p ++ [b] ∉ inTree
  /-- Every infinite branch is fair. -/
  fair : ∀ (branch : ℕ → List Bool),
    branch 0 = [] →
    (∀ n : ℕ, ∃ b : Bool, branch (n + 1) = branch n ++ [b]) →
    (∀ n : ℕ, branch n ∈ inTree) →
    (∀ m : ℕ, ¬ ControlSaturated G (seq (branch m)) →
      ∃ n ≥ m, ControlSaturated G (seq (branch n)) ∨
        ∃ (hn : branch n ∈ inTree) (step : RuleStep G (seq (branch n))),
          nodeStep (branch n) hn = some step ∧ step.IsGpc) ∧
    (∀ (m : ℕ) (f : LabelledFormula V K),
      f ∈ (seq (branch m)).ant → ¬ LeftFormulaSaturated (seq (branch m)) f →
      ∃ n ≥ m, LeftFormulaSaturated (seq (branch n)) f ∨
        ∃ (hn : branch n ∈ inTree) (step : RuleStep G (seq (branch n))),
          nodeStep (branch n) hn = some step ∧ step.PrincipalLeft f) ∧
    (∀ (m : ℕ) (f : LabelledFormula V K),
      f ∈ (seq (branch m)).succ → ¬ RightFormulaSaturated (seq (branch m)) f →
      ∃ n ≥ m, RightFormulaSaturated (seq (branch n)) f ∨
        ∃ (hn : branch n ∈ inTree) (step : RuleStep G (seq (branch n))),
          nodeStep (branch n) hn = some step ∧ step.PrincipalRight f)

private theorem preserves_of_prefix_aux {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord}
    (inTree : Set (List Bool)) (seq : List Bool → Sequent V K)
    (prefix_mem : ∀ {p q : List Bool}, p <+: q → q ∈ inTree → p ∈ inTree)
    (nodeStep : ∀ p : List Bool, p ∈ inTree → Option (RuleStep G (seq p)))
    (child_seq_false : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
      nodeStep p hp = some step → seq (p ++ [false]) = step.leftPremise)
    (child_mem_true_iff : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
      nodeStep p hp = some step → (p ++ [true] ∈ inTree ↔ step.hasRightChild = true))
    (child_seq_true : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
      nodeStep p hp = some step → step.hasRightChild = true →
        seq (p ++ [true]) = step.rightPremise)
    (leaf_no_child : ∀ (p : List Bool) (hp : p ∈ inTree),
      nodeStep p hp = none → ∀ b : Bool, p ++ [b] ∉ inTree)
    {p q : List Bool} (hpq : p <+: q) (hq : q ∈ inTree) :
    (seq p).Preserves (seq q) := by
  obtain ⟨t, rfl⟩ := hpq
  induction t using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    exact Sequent.Preserves.refl _
  | append_singleton t b ih =>
    rw [← List.append_assoc] at hq ⊢
    have hq' : p ++ t ∈ inTree := prefix_mem ⟨[b], rfl⟩ hq
    have hprev : (seq p).Preserves (seq (p ++ t)) := ih hq'
    refine Sequent.Preserves.trans hprev ?_
    cases hstep : nodeStep (p ++ t) hq' with
    | none =>
      exact absurd hq (leaf_no_child (p ++ t) hq' hstep b)
    | some step =>
      cases b
      · rw [child_seq_false (p ++ t) hq' step hstep]
        exact step.preserves_leftPremise
      · have hrc : step.hasRightChild = true :=
          (child_mem_true_iff (p ++ t) hq' step hstep).mp hq
        rw [child_seq_true (p ++ t) hq' step hstep hrc]
        exact step.preserves_rightPremise

/-- Sequents along a proof-search tree are monotone along prefix order. -/
theorem ProofSearchTree.preserves_of_prefix {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    (T : ProofSearchTree G σ) {p q : List Bool} (hpq : p <+: q) (hq : q ∈ T.inTree) :
    (T.seq p).Preserves (T.seq q) :=
  preserves_of_prefix_aux T.inTree T.seq T.prefix_mem T.nodeStep T.child_seq_false
    T.child_mem_true_iff T.child_seq_true T.leaf_no_child hpq hq

/-- A maximal branch of a proof-search tree `T`, either ending at a finite leaf or extending
indefinitely. -/
inductive SearchBranch {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ) : Type
  /-- Finite branch terminating at a leaf `leaf`. -/
  | finite (leaf : List Bool) (hmem : leaf ∈ T.inTree)
      (hleaf : T.nodeStep leaf hmem = none) : SearchBranch T
  /-- Infinite branch `path : ℕ → List Bool`. -/
  | infinite (path : ℕ → List Bool) (hroot : path 0 = [])
      (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b])
      (hmem : ∀ n : ℕ, path n ∈ T.inTree) : SearchBranch T

/-- Stage index validity along a branch `b`. -/
def SearchBranch.HasIndex {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ} :
    SearchBranch T → ℕ → Prop
  | .finite leaf _ _, i => i ≤ leaf.length
  | .infinite _ _ _ _, _ => True

@[simp] theorem SearchBranch.hasIndex_finite {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (leaf : List Bool) (hmem : leaf ∈ T.inTree)
    (hleaf : T.nodeStep leaf hmem = none) (i : ℕ) :
    (SearchBranch.finite leaf hmem hleaf).HasIndex i ↔ i ≤ leaf.length := Iff.rfl

@[simp] theorem SearchBranch.hasIndex_infinite {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (path : ℕ → List Bool) (hroot : path 0 = [])
    (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b])
    (hmem : ∀ n : ℕ, path n ∈ T.inTree) (i : ℕ) :
    (SearchBranch.infinite path hroot hstep hmem).HasIndex i ↔ True := Iff.rfl

/-- Tree position at stage `i` along a branch `b`. -/
def SearchBranch.nodeAt {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ} :
    SearchBranch T → ℕ → List Bool
  | .finite leaf _ _, i => leaf.take i
  | .infinite path _ _ _, i => path i

@[simp] theorem SearchBranch.nodeAt_finite {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (leaf : List Bool) (hmem : leaf ∈ T.inTree)
    (hleaf : T.nodeStep leaf hmem = none) (i : ℕ) :
    (SearchBranch.finite leaf hmem hleaf).nodeAt i = leaf.take i := by rfl

@[simp] theorem SearchBranch.nodeAt_infinite {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (path : ℕ → List Bool) (hroot : path 0 = [])
    (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b])
    (hmem : ∀ n : ℕ, path n ∈ T.inTree) (i : ℕ) :
    (SearchBranch.infinite path hroot hstep hmem).nodeAt i = path i := by rfl

/-- Sequent at stage `i` along a branch `b`. -/
def SearchBranch.seqAt {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) (i : ℕ) : Sequent V K :=
  T.seq (b.nodeAt i)

/-- Definitional expansion of `SearchBranch.seqAt`. -/
lemma SearchBranch.seqAt_def {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) (i : ℕ) :
    b.seqAt i = T.seq (b.nodeAt i) := by rfl

/-- Evaluation equation for `SearchBranch.seqAt`. -/
@[simp] theorem SearchBranch.seqAt_apply {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (b : SearchBranch T) (i : ℕ) :
    b.seqAt i = T.seq (b.nodeAt i) := by rfl

/-- Every valid stage `i` along `b` indexes a node in `T`. -/
theorem SearchBranch.mem_nodeAt {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} {i : ℕ} (_ : b.HasIndex i) :
    b.nodeAt i ∈ T.inTree := by
  cases b with
  | finite leaf hmem _ => exact T.prefix_mem (List.take_prefix i leaf) hmem
  | infinite _ _ _ hmem => exact hmem i

private lemma infinite_branch_prefix {path : ℕ → List Bool}
    (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b]) :
    ∀ {i j : ℕ}, i ≤ j → path i <+: path j := by
  intro i j hij
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact List.prefix_refl _
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact List.prefix_refl _
    · obtain ⟨b, hb⟩ := hstep j
      rw [hb]
      exact List.IsPrefix.trans (ih (Nat.lt_succ_iff.mp hlt)) ⟨[b], rfl⟩

/-- Sequents along a branch `b` are monotone with respect to stage indices. -/
theorem SearchBranch.preserves_of_le {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} {b : SearchBranch T} {i j : ℕ}
    (hij : i ≤ j) (_ : b.HasIndex j) :
    (b.seqAt i).Preserves (b.seqAt j) := by
  cases b with
  | finite leaf hmem _ =>
    exact T.preserves_of_prefix (List.take_prefix_take_left hij)
      (T.prefix_mem (List.take_prefix j leaf) hmem)
  | infinite path _ hstep hmem =>
    exact T.preserves_of_prefix (infinite_branch_prefix hstep hij) (hmem j)

/-- Predicate asserting that `b` is a finite branch terminating at an initial sequent. -/
def SearchBranch.IsAxiomBranch {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ} :
    SearchBranch T → Prop
  | .finite leaf _ _ => IsInitial (T.seq leaf)
  | .infinite _ _ _ _ => False

@[simp] theorem SearchBranch.isAxiomBranch_finite {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (leaf : List Bool) (hmem : leaf ∈ T.inTree)
    (hleaf : T.nodeStep leaf hmem = none) :
    (SearchBranch.finite leaf hmem hleaf).IsAxiomBranch ↔ IsInitial (T.seq leaf) := Iff.rfl

@[simp] theorem SearchBranch.isAxiomBranch_infinite {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (path : ℕ → List Bool) (hroot : path 0 = [])
    (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b])
    (hmem : ∀ n : ℕ, path n ∈ T.inTree) :
    (SearchBranch.infinite path hroot hstep hmem).IsAxiomBranch ↔ False := Iff.rfl

/-- A branch terminates at an initial sequent iff some stage along it is initial. -/
theorem SearchBranch.isAxiomBranch_iff_exists_isInitial {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (b : SearchBranch T) :
    b.IsAxiomBranch ↔ ∃ i : ℕ, b.HasIndex i ∧ IsInitial (b.seqAt i) := by
  cases b with
  | finite leaf hmem _ =>
    constructor
    · intro hinit
      refine ⟨leaf.length, le_rfl, ?_⟩
      dsimp [SearchBranch.seqAt, SearchBranch.nodeAt]
      rw [List.take_length]
      exact hinit
    · rintro ⟨i, _, hinit⟩
      exact (T.preserves_of_prefix (List.take_prefix i leaf) hmem).isInitial hinit
  | infinite path _ hstep hmem =>
    simp only [SearchBranch.IsAxiomBranch, SearchBranch.HasIndex, SearchBranch.seqAt,
      SearchBranch.nodeAt, true_and, false_iff, not_exists]
    intro i hinit
    obtain ⟨d, hd⟩ := hstep i
    have hnext : path i ++ [d] ∈ T.inTree := hd ▸ hmem (i + 1)
    cases hns : T.nodeStep (path i) (hmem i) with
    | none => exact T.leaf_no_child (path i) (hmem i) hns d hnext
    | some _ =>
      have hnot := (T.leaf_iff (path i) (hmem i)).not.mp (by simp [hns])
      exact hnot (Or.inl hinit)

/-- Unified fairness property for finite and infinite branches of a proof-search tree `T`. -/
def SearchBranch.IsFair {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    (b : SearchBranch T) : Prop :=
  ¬ b.IsAxiomBranch →
    (∀ i : ℕ, b.HasIndex i → ¬ ControlSaturated G (b.seqAt i) →
      ∃ j ≥ i, b.HasIndex j ∧ ControlSaturated G (b.seqAt j)) ∧
    (∀ (i : ℕ) (f : LabelledFormula V K),
      b.HasIndex i → f ∈ (b.seqAt i).ant → ¬ LeftFormulaSaturated (b.seqAt i) f →
      ∃ j ≥ i, b.HasIndex j ∧ LeftFormulaSaturated (b.seqAt j) f) ∧
    (∀ (i : ℕ) (f : LabelledFormula V K),
      b.HasIndex i → f ∈ (b.seqAt i).succ → ¬ RightFormulaSaturated (b.seqAt i) f →
      ∃ j ≥ i, b.HasIndex j ∧ RightFormulaSaturated (b.seqAt j) f)

/-- Unfolding characterization of `SearchBranch.IsFair`. -/
theorem SearchBranch.isFair_iff {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} {T : ProofSearchTree G σ}
    {b : SearchBranch T} :
    b.IsFair ↔
      (¬ b.IsAxiomBranch →
        (∀ i : ℕ, b.HasIndex i → ¬ ControlSaturated G (b.seqAt i) →
          ∃ j ≥ i, b.HasIndex j ∧ ControlSaturated G (b.seqAt j)) ∧
        (∀ (i : ℕ) (f : LabelledFormula V K),
          b.HasIndex i → f ∈ (b.seqAt i).ant → ¬ LeftFormulaSaturated (b.seqAt i) f →
          ∃ j ≥ i, b.HasIndex j ∧ LeftFormulaSaturated (b.seqAt j) f) ∧
        (∀ (i : ℕ) (f : LabelledFormula V K),
          b.HasIndex i → f ∈ (b.seqAt i).succ → ¬ RightFormulaSaturated (b.seqAt i) f →
          ∃ j ≥ i, b.HasIndex j ∧ RightFormulaSaturated (b.seqAt j) f)) := Iff.rfl

private lemma infinite_branch_seq_succ_of_step {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    (T : ProofSearchTree G σ) (path : ℕ → List Bool)
    (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b])
    (hmem : ∀ n : ℕ, path n ∈ T.inTree)
    (n : ℕ) (hn : path n ∈ T.inTree) (step : RuleStep G (T.seq (path n)))
    (hnode : T.nodeStep (path n) hn = some step) :
    T.seq (path (n + 1)) = step.leftPremise ∨
      (step.hasRightChild = true ∧ T.seq (path (n + 1)) = step.rightPremise) := by
  obtain ⟨b, hb⟩ := hstep n
  cases b
  · exact Or.inl (hb ▸ T.child_seq_false (path n) hn step hnode)
  · have hmem' : path n ++ [true] ∈ T.inTree := hb ▸ hmem (n + 1)
    have hrc : step.hasRightChild = true :=
      (T.child_mem_true_iff (path n) hn step hnode).mp hmem'
    exact Or.inr ⟨hrc, hb ▸ T.child_seq_true (path n) hn step hnode hrc⟩

/-- Every branch (finite or infinite) of a proof-search tree `T` is fair. -/
theorem ProofSearchTree.branch_isFair {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    (T : ProofSearchTree G σ) (b : SearchBranch T) :
    b.IsFair := by
  intro hnax
  cases b with
  | finite leaf hmem hleaf =>
    have hsat : IsSaturated G (T.seq leaf) := by
      rcases (T.leaf_iff leaf hmem).mp hleaf with hinit | hsat
      · exact False.elim (hnax hinit)
      · exact hsat
    obtain ⟨_, hctrl, hant, hsucc⟩ := isSaturated_iff.mp hsat
    refine ⟨?_, ?_, ?_⟩
    · intro i hi _
      refine ⟨leaf.length, hi, le_rfl, ?_⟩
      simpa [SearchBranch.seqAt, SearchBranch.nodeAt] using hctrl
    · intro i f hi hf _
      refine ⟨leaf.length, hi, le_rfl, ?_⟩
      have hsub :=
        (Sequent.preserves_iff.mp (T.preserves_of_prefix (List.take_prefix i leaf) hmem)).2.1
      simpa [SearchBranch.seqAt, SearchBranch.nodeAt] using hant f (hsub hf)
    · intro i f hi hf _
      refine ⟨leaf.length, hi, le_rfl, ?_⟩
      have hsub :=
        (Sequent.preserves_iff.mp (T.preserves_of_prefix (List.take_prefix i leaf) hmem)).2.2
      simpa [SearchBranch.seqAt, SearchBranch.nodeAt] using hsucc f (hsub hf)
  | infinite path hroot hstep hmem =>
    obtain ⟨hctrlFair, hantFair, hsuccFair⟩ := T.fair path hroot hstep hmem
    refine ⟨?_, ?_, ?_⟩
    · intro i _ hnsat
      obtain ⟨n, hin, hsat | ⟨hn, step, hnode, hgpc⟩⟩ := hctrlFair i hnsat
      · exact ⟨n, hin, trivial, hsat⟩
      · refine ⟨n + 1, Nat.le_succ_of_le hin, trivial, ?_⟩
        rcases infinite_branch_seq_succ_of_step T path hstep hmem n hn step hnode with
          hseq | ⟨_, hseq⟩
        · simpa [SearchBranch.seqAt, SearchBranch.nodeAt, hseq] using
            step.controlSaturated_leftPremise_of_isGpc hgpc
        · cases step with
          | gpc _ => simp [SearchBranch.seqAt, SearchBranch.nodeAt, hseq]
          | impL _ _ | impR _ _ | nonContL _ _ | nonContR _ _ _ _ _ => simp at hgpc
    · intro i f _ hf hnsat
      obtain ⟨n, hin, hsat | ⟨hn, step, hnode, hprin⟩⟩ := hantFair i f hf hnsat
      · exact ⟨n, hin, trivial, hsat⟩
      · refine ⟨n + 1, Nat.le_succ_of_le hin, trivial, ?_⟩
        rcases infinite_branch_seq_succ_of_step T path hstep hmem n hn step hnode with
          hseq | ⟨_, hseq⟩
        · simpa [SearchBranch.seqAt, SearchBranch.nodeAt, hseq] using
            step.leftFormulaSaturated_leftPremise_of_principalLeft hprin
        · simpa [SearchBranch.seqAt, SearchBranch.nodeAt, hseq] using
            step.leftFormulaSaturated_rightPremise_of_principalLeft hprin
    · intro i f _ hf hnsat
      obtain ⟨n, hin, hsat | ⟨hn, step, hnode, hprin⟩⟩ := hsuccFair i f hf hnsat
      · exact ⟨n, hin, trivial, hsat⟩
      · refine ⟨n + 1, Nat.le_succ_of_le hin, trivial, ?_⟩
        rcases infinite_branch_seq_succ_of_step T path hstep hmem n hn step hnode with
          hseq | ⟨hrc, hseq⟩
        · simpa [SearchBranch.seqAt, SearchBranch.nodeAt, hseq] using
            step.rightFormulaSaturated_leftPremise_of_principalRight hprin
        · cases step with
          | impR _ _ | nonContR _ _ _ _ _ => simp at hrc
          | gpc _ | impL _ _ | nonContL _ _ => simp at hprin

private lemma infinite_branch_length_aux {path : ℕ → List Bool}
    (hroot : path 0 = [])
    (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b]) :
    ∀ n : ℕ, (path n).length = n := by
  intro n
  induction n with
  | zero => simp [hroot]
  | succ n ih =>
    obtain ⟨b, hb⟩ := hstep n
    simp [hb, ih]

/-- Predicate asserting that a proof-search tree `T : ProofSearchTree G σ` is itself a finite
$\mathrm{NCL}_{\mathbf{G}}$-proof of `σ`: `T` is finite and every leaf of `T` is labelled by an
initial sequent (Definition 11). -/
def ProofSearchTree.IsProof {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ) : Prop :=
  T.inTree.Finite ∧
    ∀ (p : List Bool) (hp : p ∈ T.inTree), T.nodeStep p hp = none → IsInitial (T.seq p)

/-- Definitional expansion of `ProofSearchTree.IsProof`. -/
lemma ProofSearchTree.isProof_def {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ) :
    T.IsProof =
      (T.inTree.Finite ∧
        ∀ (p : List Bool) (hp : p ∈ T.inTree), T.nodeStep p hp = none → IsInitial (T.seq p)) :=
  by rfl

/-- Unfolding characterization of `ProofSearchTree.IsProof`. -/
theorem ProofSearchTree.isProof_iff {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (T : ProofSearchTree G σ) :
    T.IsProof ↔
      T.inTree.Finite ∧
        ∀ (p : List Bool) (hp : p ∈ T.inTree), T.nodeStep p hp = none → IsInitial (T.seq p) :=
  by rfl

/-- If a proof-search tree `T` for `σ` is a finite $\mathrm{NCL}_{\mathbf{G}}$-proof (`T.IsProof`),
then `σ` is provable in $\mathrm{NCL}_{\mathbf{G}}$. -/
theorem ProofSearchTree.IsProof.provable {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    {T : ProofSearchTree G σ} (hproof : T.IsProof) :
    Provable G σ := by
  classical
  obtain ⟨hfin, hinit⟩ := hproof
  let S : Finset (List Bool) := hfin.toFinset
  let M : ℕ := S.sup List.length
  have hle : ∀ p : List Bool, p ∈ T.inTree → p.length ≤ M := fun p hp ↦
    Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hp)
  have hnode : ∀ k : ℕ, ∀ (p : List Bool) (hp : p ∈ T.inTree),
      M - p.length ≤ k → Provable G (T.seq p) := by
    intro k
    induction k with
    | zero =>
      intro p hp hk
      have hplen : p.length = M :=
        Nat.le_antisymm (hle p hp) (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hk))
      cases hstep : T.nodeStep p hp with
      | none => exact provable_of_isInitial (hinit p hp hstep)
      | some step =>
        have hinL : p ++ [false] ∈ T.inTree := T.child_mem_false p hp step hstep
        have hLle := hle (p ++ [false]) hinL
        rw [List.length_append, List.length_singleton, hplen] at hLle
        omega
    | succ k ih =>
      intro p hp hk
      cases hstep : T.nodeStep p hp with
      | none => exact provable_of_isInitial (hinit p hp hstep)
      | some step =>
        have hinL : p ++ [false] ∈ T.inTree := T.child_mem_false p hp step hstep
        have hLle := hle (p ++ [false]) hinL
        have hkL : M - (p ++ [false]).length ≤ k := by
          rw [List.length_append, List.length_singleton]
          omega
        have hprovL : Provable G step.leftPremise := by
          rw [← T.child_seq_false p hp step hstep]
          exact ih (p ++ [false]) hinL hkL
        refine step.provable_of_premises hprovL (fun hrc ↦ ?_)
        have hinR : p ++ [true] ∈ T.inTree := (T.child_mem_true_iff p hp step hstep).mpr hrc
        have hRle := hle (p ++ [true]) hinR
        have hkR : M - (p ++ [true]).length ≤ k := by
          rw [List.length_append, List.length_singleton]
          omega
        rw [← T.child_seq_true p hp step hstep hrc]
        exact ih (p ++ [true]) hinR hkR
  rw [← T.root_seq]
  exact hnode M [] T.root_mem (by simp)

/-- Every proof-search tree `T` that is not a finite $\mathrm{NCL}_{\mathbf{G}}$-proof
(`¬ T.IsProof`) contains a finite or infinite non-axiom branch `b : SearchBranch T`. -/
theorem ProofSearchTree.nonAxiomBranch_of_not_isProof {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    (T : ProofSearchTree G σ) (hnot : ¬ T.IsProof) :
    ∃ b : SearchBranch T, ¬ b.IsAxiomBranch := by
  classical
  by_cases hleaf : ∃ (p : List Bool) (hp : p ∈ T.inTree),
      T.nodeStep p hp = none ∧ ¬ IsInitial (T.seq p)
  · obtain ⟨leaf, hmem, hnone, hninit⟩ := hleaf
    exact ⟨SearchBranch.finite leaf hmem hnone, hninit⟩
  · push Not at hleaf
    have hinf : T.inTree.Infinite := by
      intro hfin
      exact hnot ⟨hfin, hleaf⟩
    let InfExt : List Bool → Prop := fun p ↦ ({q : List Bool | q ∈ T.inTree ∧ p <+: q}).Infinite
    have hinfRoot : InfExt [] := by
      simpa [InfExt, List.nil_prefix] using hinf
    have hstepExt : ∀ p : {p : List Bool // InfExt p},
        {q : {p : List Bool // InfExt p} // ∃ b : Bool, q.1 = p.1 ++ [b]} := by
      rintro ⟨p, hp⟩
      have hsub : {q : List Bool | q ∈ T.inTree ∧ p <+: q} ⊆
          insert p ({q : List Bool | q ∈ T.inTree ∧ p ++ [false] <+: q} ∪
            {q : List Bool | q ∈ T.inTree ∧ p ++ [true] <+: q}) := by
        intro q ⟨hq, r, hr⟩
        cases r with
        | nil =>
          simp only [List.append_nil] at hr
          exact hr ▸ Set.mem_insert _ _
        | cons b r' =>
          cases b
          · exact Set.mem_insert_of_mem _ (Or.inl ⟨hq, r', by simpa [List.append_assoc] using hr⟩)
          · exact Set.mem_insert_of_mem _ (Or.inr ⟨hq, r', by simpa [List.append_assoc] using hr⟩)
      have hU : ({q : List Bool | q ∈ T.inTree ∧ p ++ [false] <+: q} ∪
          {q : List Bool | q ∈ T.inTree ∧ p ++ [true] <+: q}).Infinite := by
        intro hfinU
        exact hp ((hfinU.insert p).subset hsub)
      by_cases hF : InfExt (p ++ [false])
      · exact ⟨⟨p ++ [false], hF⟩, ⟨false, rfl⟩⟩
      · have hT : InfExt (p ++ [true]) := by
          intro hfinT
          exact hU (Set.Finite.union (Set.not_infinite.mp hF) hfinT)
        exact ⟨⟨p ++ [true], hT⟩, ⟨true, rfl⟩⟩
    let state : ℕ → {p : List Bool // InfExt p} :=
      Nat.rec ⟨[], hinfRoot⟩ (fun _ s ↦ (hstepExt s).1)
    let path : ℕ → List Bool := fun n ↦ (state n).1
    have hroot : path 0 = [] := rfl
    have hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b] :=
      fun n ↦ (hstepExt (state n)).2
    have hmem : ∀ n : ℕ, path n ∈ T.inTree := by
      intro n
      obtain ⟨q, hq, hpq⟩ := (state n).2.nonempty
      exact T.prefix_mem hpq hq
    exact ⟨SearchBranch.infinite path hroot hstep hmem, by simp⟩

/-- A proof-search tree `T` is a $\mathrm{NCL}_{\mathbf{G}}$-proof iff every branch of `T`
terminates at an initial sequent. -/
theorem ProofSearchTree.isProof_iff_forall_isAxiomBranch {V : Type v} {K : Type u}
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {σ : Sequent V K}
    (T : ProofSearchTree G σ) :
    T.IsProof ↔ ∀ b : SearchBranch T, b.IsAxiomBranch := by
  constructor
  · intro ⟨hfin, hinit⟩ b
    cases b with
    | finite leaf hmem hleaf => exact hinit leaf hmem hleaf
    | infinite path hroot hstep hmem =>
      have hinj : Function.Injective path := by
        intro m n hmn
        have hlen := congrArg List.length hmn
        rwa [infinite_branch_length_aux hroot hstep m,
          infinite_branch_length_aux hroot hstep n] at hlen
      exact hfin.not_infinite ((Set.infinite_range_of_injective hinj).mono
        (Set.range_subset_iff.mpr hmem))
  · intro hall
    by_contra hnot
    obtain ⟨b, hb⟩ := T.nonAxiomBranch_of_not_isProof hnot
    exact hb (hall b)

end ProofSearchTreesAndFairness

/-! ### Existence of Proof-Search Trees -/

section ExistenceOfProofSearchTrees

variable {V : Type v} {K : Type u}

private def encodeNclFormula {K : Type u} : NclFormula K → List (Fin 3 ⊕ K)
  | .bot => [Sum.inl 0]
  | .var k => [Sum.inr k]
  | .imp φ ψ => Sum.inl 2 :: (encodeNclFormula φ ++ encodeNclFormula ψ)
  | .nonCont φ => Sum.inl 1 :: encodeNclFormula φ

private lemma encodeNclFormula_prefix_inj {K : Type u} :
    ∀ {φ ψ : NclFormula K} {r₁ r₂ : List (Fin 3 ⊕ K)},
      encodeNclFormula φ ++ r₁ = encodeNclFormula ψ ++ r₂ → φ = ψ ∧ r₁ = r₂ := by
  intro φ
  induction φ with
  | bot =>
    intro ψ r₁ r₂ h
    cases ψ with
    | bot =>
      simp only [encodeNclFormula, List.singleton_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | var _ | imp _ _ | nonCont _ => simp [encodeNclFormula] at h
  | var k =>
    intro ψ r₁ r₂ h
    cases ψ with
    | var k' =>
      simp only [encodeNclFormula, List.singleton_append, List.cons.injEq, Sum.inr.injEq] at h
      exact ⟨congrArg NclFormula.var h.1, h.2⟩
    | bot | imp _ _ | nonCont _ => simp [encodeNclFormula] at h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ r₁ r₂ h
    cases ψ with
    | bot | var _ | nonCont _ => simp [encodeNclFormula] at h
    | imp ψ₁ ψ₂ =>
      simp only [encodeNclFormula, List.cons_append, List.cons.injEq, true_and,
        List.append_assoc] at h
      obtain ⟨rfl, h1⟩ := ih₁ h
      obtain ⟨rfl, rfl⟩ := ih₂ h1
      exact ⟨rfl, rfl⟩
  | nonCont φ₁ ih =>
    intro ψ r₁ r₂ h
    cases ψ with
    | bot | var _ | imp _ _ => simp [encodeNclFormula] at h
    | nonCont ψ₁ =>
      simp only [encodeNclFormula, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- Countability of `NclFormula K` when `K` is countable. -/
instance instCountableNclFormula [Countable K] : Countable (NclFormula K) := by
  refine Function.Injective.countable (f := encodeNclFormula) fun φ ψ h ↦ ?_
  exact (encodeNclFormula_prefix_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Countability of `LabelledFormula V K` when `V` and `K` are countable. -/
instance instCountableLabelledFormula [Countable V] [Countable K] :
    Countable (LabelledFormula V K) :=
  Function.Injective.countable (f := fun x : LabelledFormula V K ↦ (x.label, x.formula))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

private def TaskActive {V : Type v} {K : Type u} [DecidableEq V]
    (G : Finset SetRel.PathWord) (τ : Sequent V K) :
    Option (Bool × LabelledFormula V K) → Prop
  | none => ¬ ControlSaturated G τ
  | some (true, f) => f ∈ τ.ant ∧ ¬ LeftFormulaSaturated τ f
  | some (false, f) => f ∈ τ.succ ∧ ¬ RightFormulaSaturated τ f

private lemma exists_taskActive_of_not_isInitial_of_not_isSaturated
    {V : Type v} {K : Type u} [DecidableEq V] {G : Finset SetRel.PathWord}
    {τ : Sequent V K} (hinit : ¬ IsInitial τ) (hsat : ¬ IsSaturated G τ) :
    ∃ t : Option (Bool × LabelledFormula V K), TaskActive G τ t := by
  by_cases hctrl : ControlSaturated G τ
  · by_cases hant : ∀ f ∈ τ.ant, LeftFormulaSaturated τ f
    · by_cases hsucc : ∀ f ∈ τ.succ, RightFormulaSaturated τ f
      · exact False.elim (hsat (isSaturated_iff.mpr ⟨hinit, hctrl, hant, hsucc⟩))
      · push Not at hsucc
        obtain ⟨f, hf, hnsat⟩ := hsucc
        exact ⟨some (false, f), hf, hnsat⟩
    · push Not at hant
      obtain ⟨f, hf, hnsat⟩ := hant
      exact ⟨some (true, f), hf, hnsat⟩
  · exact ⟨none, hctrl⟩

private noncomputable def stepOfTask {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) (τ : Sequent V K)
    (t : Option (Bool × LabelledFormula V K)) (ht : TaskActive G τ t) :
    RuleStep G τ :=
  match t, ht with
  | none, hnsat => RuleStep.gpc hnsat
  | some (true, ⟨_, .bot⟩), ⟨_, hnsat⟩ =>
      False.elim (hnsat (leftFormulaSaturated_bot.mpr trivial))
  | some (true, ⟨_, .var _⟩), ⟨_, hnsat⟩ =>
      False.elim (hnsat (leftFormulaSaturated_var.mpr trivial))
  | some (true, ⟨_, .imp _ _⟩), ⟨hmem, hnsat⟩ => RuleStep.impL hmem hnsat
  | some (true, ⟨_, .nonCont _⟩), ⟨hmem, hnsat⟩ => RuleStep.nonContL hmem hnsat
  | some (false, ⟨_, .bot⟩), ⟨_, hnsat⟩ =>
      False.elim (hnsat (rightFormulaSaturated_bot.mpr trivial))
  | some (false, ⟨_, .var _⟩), ⟨_, hnsat⟩ =>
      False.elim (hnsat (rightFormulaSaturated_var.mpr trivial))
  | some (false, ⟨_, .imp _ _⟩), ⟨hmem, hnsat⟩ => RuleStep.impR hmem hnsat
  | some (false, ⟨_, .nonCont _⟩), ⟨hmem, hnsat⟩ =>
      let y := Classical.choose (Infinite.exists_notMem_finset τ.vars)
      let hy : y ∉ τ.vars := Classical.choose_spec (Infinite.exists_notMem_finset τ.vars)
      let z := Classical.choose (Infinite.exists_notMem_finset (insert y τ.vars))
      let hz_ins : z ∉ insert y τ.vars :=
        Classical.choose_spec (Infinite.exists_notMem_finset (insert y τ.vars))
      let hyz : y ≠ z := fun h ↦ hz_ins (h ▸ Finset.mem_insert_self _ _)
      let hz : z ∉ τ.vars := fun h ↦ hz_ins (Finset.mem_insert_of_mem h)
      RuleStep.nonContR hmem hnsat hyz hy hz

private lemma stepOfTask_isGpc_of_eq {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) (τ : Sequent V K)
    {t : Option (Bool × LabelledFormula V K)} (ht : TaskActive G τ t) (heq : t = none) :
    (stepOfTask G τ t ht).IsGpc := by
  subst heq
  dsimp [TaskActive] at ht
  simp [stepOfTask]

private lemma stepOfTask_principalLeft_of_eq {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) (τ : Sequent V K) (f : LabelledFormula V K)
    {t : Option (Bool × LabelledFormula V K)} (ht : TaskActive G τ t)
    (heq : t = some (true, f)) :
    (stepOfTask G τ t ht).PrincipalLeft f := by
  subst heq
  rcases f with ⟨x, φ⟩
  cases φ with
  | bot => exact False.elim (ht.2 (leftFormulaSaturated_bot.mpr trivial))
  | var _ => exact False.elim (ht.2 (leftFormulaSaturated_var.mpr trivial))
  | imp _ _ => simp [stepOfTask]
  | nonCont _ => simp [stepOfTask]

private lemma stepOfTask_principalRight_of_eq {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) (τ : Sequent V K) (f : LabelledFormula V K)
    {t : Option (Bool × LabelledFormula V K)} (ht : TaskActive G τ t)
    (heq : t = some (false, f)) :
    (stepOfTask G τ t ht).PrincipalRight f := by
  subst heq
  rcases f with ⟨x, φ⟩
  cases φ with
  | bot => exact False.elim (ht.2 (rightFormulaSaturated_bot.mpr trivial))
  | var _ => exact False.elim (ht.2 (rightFormulaSaturated_var.mpr trivial))
  | imp _ _ => simp [stepOfTask]
  | nonCont _ => simp [stepOfTask]

private noncomputable def chooseStep {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord)
    (enumTask : ℕ → Option (Bool × LabelledFormula V K))
    (henum : Function.Surjective enumTask)
    (d : ℕ) (τ : Sequent V K) : Option (RuleStep G τ) := by
  classical
  by_cases hstop : IsInitial τ ∨ IsSaturated G τ
  · exact none
  · push Not at hstop
    let scheduled := enumTask (Nat.unpair d).1
    by_cases hact : TaskActive G τ scheduled
    · exact some (stepOfTask G τ scheduled hact)
    · have hex : ∃ n : ℕ, TaskActive G τ (enumTask n) := by
        obtain ⟨t, ht⟩ := exists_taskActive_of_not_isInitial_of_not_isSaturated hstop.1 hstop.2
        obtain ⟨n, rfl⟩ := henum t
        exact ⟨n, ht⟩
      exact some (stepOfTask G τ (enumTask (Nat.find hex)) (Nat.find_spec hex))

private lemma chooseStep_eq_none_iff {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord)
    (enumTask : ℕ → Option (Bool × LabelledFormula V K))
    (henum : Function.Surjective enumTask)
    (d : ℕ) (τ : Sequent V K) :
    chooseStep G enumTask henum d τ = none ↔ IsInitial τ ∨ IsSaturated G τ := by
  classical
  rw [chooseStep]
  split_ifs with hstop
  · exact iff_of_true rfl hstop
  · simp only [hstop, iff_false]
    split_ifs <;> simp

private lemma chooseStep_of_taskActive {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord)
    (enumTask : ℕ → Option (Bool × LabelledFormula V K))
    (henum : Function.Surjective enumTask)
    (d : ℕ) (τ : Sequent V K)
    (hstop : ¬ (IsInitial τ ∨ IsSaturated G τ))
    (hact : TaskActive G τ (enumTask (Nat.unpair d).1)) :
    chooseStep G enumTask henum d τ =
      some (stepOfTask G τ (enumTask (Nat.unpair d).1) hact) := by
  classical
  simp only [chooseStep, hstop, ↓reduceDIte, hact]

private structure SearchNode (V : Type v) (K : Type u) [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) : Type (max u v) where
  seq : Sequent V K
  step : Option (RuleStep G seq)

private noncomputable def evalPath {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord)
    (enumTask : ℕ → Option (Bool × LabelledFormula V K))
    (henum : Function.Surjective enumTask) :
    ℕ → Option (SearchNode V K G) → List Bool → Option (SearchNode V K G)
  | _, state, [] => state
  | _, none, _ :: _ => none
  | _, some ⟨_, none⟩, _ :: _ => none
  | d, some ⟨_, some step⟩, false :: rest =>
      let τ' := step.leftPremise
      evalPath G enumTask henum (d + 1)
        (some ⟨τ', chooseStep G enumTask henum (d + 1) τ'⟩) rest
  | d, some ⟨_, some step⟩, true :: rest =>
      if step.hasRightChild = true then
        let τ' := step.rightPremise
        evalPath G enumTask henum (d + 1)
          (some ⟨τ', chooseStep G enumTask henum (d + 1) τ'⟩) rest
      else
        none

private lemma evalPath_none {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord)
    (enumTask : ℕ → Option (Bool × LabelledFormula V K))
    (henum : Function.Surjective enumTask)
    (d : ℕ) (p : List Bool) :
    evalPath G enumTask henum d none p = none := by
  cases p <;> rfl

private lemma evalPath_append_singleton {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord)
    (enumTask : ℕ → Option (Bool × LabelledFormula V K))
    (henum : Function.Surjective enumTask)
    (d : ℕ) (state : Option (SearchNode V K G)) (p : List Bool) (b : Bool) :
    evalPath G enumTask henum d state (p ++ [b]) =
      evalPath G enumTask henum (d + p.length) (evalPath G enumTask henum d state p) [b] := by
  induction p generalizing d state with
  | nil => simp [evalPath]
  | cons a rest ih =>
    rcases state with _ | ⟨τ, _ | step⟩
    · simp [evalPath]
    · simp [evalPath]
    · have hlen : d + 1 + rest.length = d + (rest.length + 1) := by omega
      cases a
      · simp only [List.cons_append, evalPath, List.length_cons]
        rw [ih, hlen]
      · simp only [List.cons_append, evalPath, List.length_cons]
        split_ifs
        · rw [ih, hlen]
        · simp [evalPath]

private lemma isSome_evalPath_prefix {V : Type v} {K : Type u}
    [Infinite V] [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord)
    (enumTask : ℕ → Option (Bool × LabelledFormula V K))
    (henum : Function.Surjective enumTask)
    (d : ℕ) (state : Option (SearchNode V K G)) {p q : List Bool}
    (hpq : p <+: q) (hq : (evalPath G enumTask henum d state q).isSome = true) :
    (evalPath G enumTask henum d state p).isSome = true := by
  obtain ⟨t, rfl⟩ := hpq
  induction t using List.reverseRecOn with
  | nil => simpa using hq
  | append_singleton t b ih =>
    rw [← List.append_assoc, evalPath_append_singleton] at hq
    refine ih ?_
    cases h : evalPath G enumTask henum d state (p ++ t)
    · rw [h, evalPath_none] at hq
      simp at hq
    · rfl

private lemma infinite_branch_length {path : ℕ → List Bool}
    (hroot : path 0 = [])
    (hstep : ∀ n : ℕ, ∃ b : Bool, path (n + 1) = path n ++ [b]) :
    ∀ n : ℕ, (path n).length = n := by
  intro n
  induction n with
  | zero => simp [hroot]
  | succ n ih =>
    obtain ⟨b, hb⟩ := hstep n
    simp [hb, ih]

private lemma eqRec_heq {α : Sort*} {a b : α} (h : a = b) {P : α → Sort*} (x : P a) :
    HEq (h ▸ x) x := by
  subst h
  exact HEq.rfl

/-- Every sequent `σ` admits a fair proof-search tree in $\mathrm{NCL}_{\mathbf{G}}$ whenever the
label and variable types `V` and `K` are countable and `V` is infinite. -/
theorem exists_proofSearchTree {V : Type v} {K : Type u}
    [Countable V] [Infinite V] [DecidableEq V] [Countable K] [DecidableEq K]
    (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    Nonempty (ProofSearchTree G σ) := by
  obtain ⟨enumTask, henum⟩ := exists_surjective_nat (Option (Bool × LabelledFormula V K))
  let rootNode : SearchNode V K G := ⟨σ, chooseStep G enumTask henum 0 σ⟩
  let treeState : List Bool → Option (SearchNode V K G) :=
    fun p ↦ evalPath G enumTask henum 0 (some rootNode) p
  let inTree : Set (List Bool) := {p | (treeState p).isSome = true}
  let seq : List Bool → Sequent V K := fun p ↦
    match treeState p with
    | some node => node.seq
    | none => σ
  let nodeStep : ∀ p : List Bool, p ∈ inTree → Option (RuleStep G (seq p)) := fun p hp ↦
    match h : treeState p with
    | some node =>
        have hseq : seq p = node.seq := by simp [seq, h]
        hseq ▸ node.step
    | none => False.elim (by simp [inTree, h] at hp)
  have htreeState_eq : ∀ (p : List Bool) (hp : p ∈ inTree),
      treeState p = some ⟨seq p, nodeStep p hp⟩ := by
    intro p hp
    simp only [nodeStep]
    split
    next node h =>
      have hseq : seq p = node.seq := by simp [seq, h]
      rcases node with ⟨τ, st⟩
      cases hseq
      exact h
    next h => exact False.elim (by simp [inTree, h] at hp)
  have hprefix_mem : ∀ {p q : List Bool}, p <+: q → q ∈ inTree → p ∈ inTree :=
    fun hpq hq ↦ isSome_evalPath_prefix G enumTask henum 0 (some rootNode) hpq hq
  have hts_step : ∀ (p : List Bool) (b : Bool),
      treeState (p ++ [b]) = evalPath G enumTask henum p.length (treeState p) [b] := by
    intro p b
    have h := evalPath_append_singleton G enumTask henum 0 (some rootNode) p b
    rwa [Nat.zero_add] at h
  have hnodeStep_of_ts : ∀ (p : List Bool) (hp : p ∈ inTree) (τ' : Sequent V K)
      (st' : Option (RuleStep G τ')),
      treeState p = some ⟨τ', st'⟩ →
      seq p = τ' ∧ HEq (nodeStep p hp) st' := by
    intro p hp τ' st' h
    refine ⟨by simp [seq, h], ?_⟩
    simp only [nodeStep]
    split
    next node h' =>
      rw [h, Option.some.injEq] at h'
      subst h'
      exact eqRec_heq (P := fun x : Sequent V K ↦ Option (RuleStep G x)) _ st'
    next h' => rw [h] at h'; exact absurd h' (by simp)
  have hnodeStep_eq_chooseStep : ∀ (p : List Bool) (hp : p ∈ inTree),
      nodeStep p hp = chooseStep G enumTask henum p.length (seq p) := by
    intro p hp
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton p b _ =>
      have hp' : p ∈ inTree := hprefix_mem ⟨[b], rfl⟩ hp
      have hts := hts_step p b
      rw [htreeState_eq p hp'] at hts
      cases hst : nodeStep p hp' with
      | none =>
        rw [hst, evalPath] at hts
        simp [inTree, hts] at hp
      | some step =>
        rw [hst] at hts
        cases b
        · rw [evalPath] at hts
          obtain ⟨hseq, hheq⟩ := hnodeStep_of_ts (p ++ [false]) hp step.leftPremise
            (chooseStep G enumTask henum (p.length + 1) step.leftPremise) hts
          have hheq' : HEq (chooseStep G enumTask henum (p.length + 1) step.leftPremise)
              (chooseStep G enumTask henum (p ++ [false]).length (seq (p ++ [false]))) := by
            rw [List.length_append, List.length_singleton]
            generalize seq (p ++ [false]) = τ₁ at hseq ⊢
            subst hseq
            exact HEq.rfl
          exact eq_of_heq (hheq.trans hheq')
        · rw [evalPath] at hts
          split_ifs at hts with hrc
          · obtain ⟨hseq, hheq⟩ := hnodeStep_of_ts (p ++ [true]) hp step.rightPremise
              (chooseStep G enumTask henum (p.length + 1) step.rightPremise) hts
            have hheq' : HEq (chooseStep G enumTask henum (p.length + 1) step.rightPremise)
                (chooseStep G enumTask henum (p ++ [true]).length (seq (p ++ [true]))) := by
              rw [List.length_append, List.length_singleton]
              generalize seq (p ++ [true]) = τ₁ at hseq ⊢
              subst hseq
              exact HEq.rfl
            exact eq_of_heq (hheq.trans hheq')
          · simp [inTree, hts] at hp
  have hleaf_iff : ∀ (p : List Bool) (hp : p ∈ inTree),
      nodeStep p hp = none ↔ IsInitial (seq p) ∨ IsSaturated G (seq p) := by
    intro p hp
    rw [hnodeStep_eq_chooseStep p hp]
    exact chooseStep_eq_none_iff G enumTask henum p.length (seq p)
  have hchild_mem_false : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
      nodeStep p hp = some step → p ++ [false] ∈ inTree := by
    intro p hp step hstep
    have hts := hts_step p false
    rw [htreeState_eq p hp, hstep, evalPath, evalPath] at hts
    simp [inTree, hts]
  have hchild_seq_false : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
      nodeStep p hp = some step → seq (p ++ [false]) = step.leftPremise := by
    intro p hp step hstep
    have hts := hts_step p false
    rw [htreeState_eq p hp, hstep, evalPath, evalPath] at hts
    simp [seq, hts]
  have hchild_mem_true_iff : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
      nodeStep p hp = some step → (p ++ [true] ∈ inTree ↔ step.hasRightChild = true) := by
    intro p hp step hstep
    have hts := hts_step p true
    rw [htreeState_eq p hp, hstep, evalPath] at hts
    split_ifs at hts with hrc
    · rw [evalPath] at hts
      simp [inTree, hts, hrc]
    · simp [inTree, hts, hrc]
  have hchild_seq_true : ∀ (p : List Bool) (hp : p ∈ inTree) (step : RuleStep G (seq p)),
      nodeStep p hp = some step → step.hasRightChild = true →
        seq (p ++ [true]) = step.rightPremise := by
    intro p hp step hstep hrc
    have hts := hts_step p true
    rw [htreeState_eq p hp, hstep, evalPath] at hts
    simp only [hrc, ↓reduceIte] at hts
    rw [evalPath] at hts
    simp [seq, hts]
  have hleaf_no_child : ∀ (p : List Bool) (hp : p ∈ inTree),
      nodeStep p hp = none → ∀ b : Bool, p ++ [b] ∉ inTree := by
    intro p hp hstep b hchild
    have hts := hts_step p b
    rw [htreeState_eq p hp, hstep, evalPath] at hts
    simp [inTree, hts] at hchild
  refine ⟨⟨inTree, seq, rfl, rfl, hprefix_mem, nodeStep, hleaf_iff, hchild_mem_false,
    hchild_seq_false, hchild_mem_true_iff, hchild_seq_true, hleaf_no_child, ?_⟩⟩
  intro branch hroot hstep hmem
  have hlen : ∀ n : ℕ, (branch n).length = n := infinite_branch_length hroot hstep
  have hnotLeaf : ∀ n : ℕ, ¬ (IsInitial (seq (branch n)) ∨ IsSaturated G (seq (branch n))) := by
    intro n hstop
    have hnone := (hleaf_iff (branch n) (hmem n)).mpr hstop
    obtain ⟨b, hb⟩ := hstep n
    exact hleaf_no_child (branch n) (hmem n) hnone b (hb ▸ hmem (n + 1))
  have hmono : ∀ {m n : ℕ}, m ≤ n → (seq (branch m)).Preserves (seq (branch n)) := by
    intro m n hmn
    exact preserves_of_prefix_aux inTree seq hprefix_mem nodeStep hchild_seq_false
      hchild_mem_true_iff hchild_seq_true hleaf_no_child
      (infinite_branch_prefix hstep hmn) (hmem n)
  refine ⟨?_, ?_, ?_⟩
  · intro m hnsat
    obtain ⟨k, hk⟩ := henum none
    let d := Nat.pair k m
    have hmd : m ≤ d := Nat.right_le_pair k m
    by_cases hsat : ControlSaturated G (seq (branch d))
    · exact ⟨d, hmd, Or.inl hsat⟩
    · refine ⟨d, hmd, Or.inr ⟨hmem d, ?_⟩⟩
      have hidx : enumTask (Nat.unpair (branch d).length).1 = none := by
        rw [hlen d, Nat.unpair_pair, hk]
      have hact : TaskActive G (seq (branch d)) (enumTask (Nat.unpair (branch d).length).1) := by
        rw [hidx]
        exact hsat
      have hstep_d := (hnodeStep_eq_chooseStep (branch d) (hmem d)).trans
        (chooseStep_of_taskActive G enumTask henum (branch d).length (seq (branch d))
          (hnotLeaf d) hact)
      exact ⟨_, hstep_d, stepOfTask_isGpc_of_eq G (seq (branch d)) hact hidx⟩
  · intro m f hf hnsat
    obtain ⟨k, hk⟩ := henum (some (true, f))
    let d := Nat.pair k m
    have hmd : m ≤ d := Nat.right_le_pair k m
    have hfd : f ∈ (seq (branch d)).ant :=
      (Sequent.preserves_iff.mp (hmono hmd)).2.1 hf
    by_cases hsat : LeftFormulaSaturated (seq (branch d)) f
    · exact ⟨d, hmd, Or.inl hsat⟩
    · refine ⟨d, hmd, Or.inr ⟨hmem d, ?_⟩⟩
      have hidx : enumTask (Nat.unpair (branch d).length).1 = some (true, f) := by
        rw [hlen d, Nat.unpair_pair, hk]
      have hact : TaskActive G (seq (branch d)) (enumTask (Nat.unpair (branch d).length).1) := by
        rw [hidx]
        exact ⟨hfd, hsat⟩
      have hstep_d := (hnodeStep_eq_chooseStep (branch d) (hmem d)).trans
        (chooseStep_of_taskActive G enumTask henum (branch d).length (seq (branch d))
          (hnotLeaf d) hact)
      exact ⟨_, hstep_d, stepOfTask_principalLeft_of_eq G (seq (branch d)) f hact hidx⟩
  · intro m f hf hnsat
    obtain ⟨k, hk⟩ := henum (some (false, f))
    let d := Nat.pair k m
    have hmd : m ≤ d := Nat.right_le_pair k m
    have hfd : f ∈ (seq (branch d)).succ :=
      (Sequent.preserves_iff.mp (hmono hmd)).2.2 hf
    by_cases hsat : RightFormulaSaturated (seq (branch d)) f
    · exact ⟨d, hmd, Or.inl hsat⟩
    · refine ⟨d, hmd, Or.inr ⟨hmem d, ?_⟩⟩
      have hidx : enumTask (Nat.unpair (branch d).length).1 = some (false, f) := by
        rw [hlen d, Nat.unpair_pair, hk]
      have hact : TaskActive G (seq (branch d)) (enumTask (Nat.unpair (branch d).length).1) := by
        rw [hidx]
        exact ⟨hfd, hsat⟩
      have hstep_d := (hnodeStep_eq_chooseStep (branch d) (hmem d)).trans
        (chooseStep_of_taskActive G enumTask henum (branch d).length (seq (branch d))
          (hnotLeaf d) hact)
      exact ⟨_, hstep_d, stepOfTask_principalRight_of_eq G (seq (branch d)) f hact hidx⟩

end ExistenceOfProofSearchTrees

end Papers.arxiv_2609_38975
