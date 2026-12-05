module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathys Rennela, "Quasilinear Equivalence Checking for Detector Error Models", arXiv:2606.14677 (v1),
https://arxiv.org/abs/2606.14677. Original paper copyright (c) 2026 Mathys Rennela, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_14677.Defs
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Logic.Relation

/-!
# Detector Error Model Skeletons, Scope-Local Equivalence, and Rewriting

Formalization of scope positions, term skeletons, scope-local equivalence, structural congruence,
and the sound and terminating rewriting system $\mathcal{R}$ for detector error models (DEMs)
from Sections 2–4 of Mathys Rennela, *Quasilinear Equivalence Checking for Detector Error Models*
(`arXiv:2606.14677v1`).

## Main declarations

- **Term skeletons, scope paths, and scope-local equivalence**:
  - `Papers.arxiv_2606_14677.SkeletonNode`, `Papers.arxiv_2606_14677.Skeleton`,
    `Papers.arxiv_2606_14677.DemTerm.skeleton`,
    `Papers.arxiv_2606_14677.isFlat_iff_skeleton_eq_nil`.
  - `Papers.arxiv_2606_14677.ScopePath`, `Papers.arxiv_2606_14677.DemTerm.topRepeatBodies`,
    `Papers.arxiv_2606_14677.topRepeatBodies_length`,
    `Papers.arxiv_2606_14677.DemTerm.subtermAtScope`,
    `Papers.arxiv_2606_14677.Skeleton.hasPath`,
    `Papers.arxiv_2606_14677.subtermAtScope_isSome_iff_hasPath`,
    `Papers.arxiv_2606_14677.Skeleton.scopeMultiplier`,
    `Papers.arxiv_2606_14677.Skeleton.scopeMultiplier_pos`.
  - `Papers.arxiv_2606_14677.ScopeEquiv`, `Papers.arxiv_2606_14677.scopeEquiv_def`,
    `Papers.arxiv_2606_14677.scopeEquiv_iff`, `Papers.arxiv_2606_14677.scopeEquiv_refl`,
    `Papers.arxiv_2606_14677.scopeEquiv_symm`, `Papers.arxiv_2606_14677.scopeEquiv_trans`,
    `Papers.arxiv_2606_14677.scopeEquiv_congr_seq`,
    `Papers.arxiv_2606_14677.scopeEquiv_congr_repeat`,
    `Papers.arxiv_2606_14677.scopeEquiv_flat_iff`.
- **Structural congruence and rewriting system $\mathcal{R}$**:
  - `Papers.arxiv_2606_14677.StructCong`, `Papers.arxiv_2606_14677.StrictStructCong`,
    `Papers.arxiv_2606_14677.StrictStructCong.toStructCong`,
    `Papers.arxiv_2606_14677.StructCong.equivalence`,
    `Papers.arxiv_2606_14677.StructCong.skeleton_eq`,
    `Papers.arxiv_2606_14677.StructCong.topRepeatBodies_perm_or_eq`,
    `Papers.arxiv_2606_14677.StructCong.scopeEquiv`,
    `Papers.arxiv_2606_14677.StructCong.nodeCount_eq`,
    `Papers.arxiv_2606_14677.StructCong.targetCount_eq`,
    `Papers.arxiv_2606_14677.StructCong.isFlat_iff`.
  - `Papers.arxiv_2606_14677.Step`, `Papers.arxiv_2606_14677.StrictStep`,
    `Papers.arxiv_2606_14677.StrictStep.toStep`,
    `Papers.arxiv_2606_14677.Step.toStrictStep_of_isFlat`,
    `Papers.arxiv_2606_14677.IsNormalForm`, `Papers.arxiv_2606_14677.IsStrictNormalForm`.
- **Soundness and termination**:
  - `Papers.arxiv_2606_14677.soundness_of_step`, `Papers.arxiv_2606_14677.soundness`.
  - `Papers.arxiv_2606_14677.termWeight`, `Papers.arxiv_2606_14677.termWeight_lt_of_step`,
    `Papers.arxiv_2606_14677.wellFounded_step`,
    `Papers.arxiv_2606_14677.no_infinite_reduction`.
- **Worked Section 3 example**:
  - `Papers.arxiv_2606_14677.exampleTermTwoA`, `Papers.arxiv_2606_14677.exampleTermTwoB`,
    `Papers.arxiv_2606_14677.exampleTermTwoNF`,
    `Papers.arxiv_2606_14677.exampleTermTwoA_steps`,
    `Papers.arxiv_2606_14677.exampleTermTwoB_struct`,
    `Papers.arxiv_2606_14677.exampleTermTwo_equiv`.

## Source correspondence

`arXiv:2606.14677v1`:

- Section 2: `ScopePath`, `DemTerm.topRepeatBodies`,
  `DemTerm.subtermAtScope`, `Skeleton.hasPath`.
- Section 3: `StructCong`, `StrictStructCong`, `Step`, `StrictStep`,
  `IsNormalForm`, `IsStrictNormalForm`.
- Section 3: `SkeletonNode`, `Skeleton`, `DemTerm.skeleton`,
  `isFlat_iff_skeleton_eq_nil`.
- Section 3: `ScopeEquiv`, `scopeEquiv_refl`, `scopeEquiv_symm`,
  `scopeEquiv_trans`, `scopeEquiv_congr_seq`, `scopeEquiv_congr_repeat`, `scopeEquiv_flat_iff`.
- Section 3: `exampleTermTwoA`, `exampleTermTwoB`, `exampleTermTwoNF`,
  `exampleTermTwoA_steps`, `exampleTermTwoB_struct`, `exampleTermTwo_equiv`.
- Section 4: `soundness_of_step`, `soundness`.
- Section 4: `termWeight`, `termWeight_lt_of_step`,
  `wellFounded_step`, `no_infinite_reduction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14677

/-! ### 1. Term Skeletons, Scope Positions, and Scope-Local Equivalence -/

section SkeletonAndScope

/-- Node in a DEM term's `REPEAT` skeleton forest, carrying a positive repetition count $N \ge 1$
and the ordered forest of nested `REPEAT` nodes inside its body. -/
inductive SkeletonNode where
  /-- A `REPEAT` block node with repetition count `count` and child skeleton `children`. -/
  | node (count : ℕ+) (children : List SkeletonNode)

/-- Skeleton $\rho(t)$ of a DEM term, represented as a finite ordered forest of `SkeletonNode`s. -/
abbrev Skeleton := List SkeletonNode

/-- Repetition count $N \ge 1$ of a `SkeletonNode`. -/
def SkeletonNode.count : SkeletonNode → ℕ+
  | .node count _ => count

/-- Child skeleton forest of a `SkeletonNode`. -/
def SkeletonNode.children : SkeletonNode → Skeleton
  | .node _ children => children

/-- Repetition count of `SkeletonNode.node count children`. -/
@[simp]
theorem SkeletonNode.count_node (count : ℕ+) (children : List SkeletonNode) :
    (SkeletonNode.node count children).count = count :=
  rfl

/-- Child skeleton of `SkeletonNode.node count children`. -/
@[simp]
theorem SkeletonNode.children_node (count : ℕ+) (children : List SkeletonNode) :
    (SkeletonNode.node count children).children = children :=
  rfl

/-- Structural equality decision procedure for lists of `SkeletonNode`s. -/
def SkeletonNode.decEqList : (l₁ l₂ : List SkeletonNode) → Decidable (l₁ = l₂)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h ↦ by cases h)
  | _ :: _, [] => isFalse (fun h ↦ by cases h)
  | a :: l₁, b :: l₂ =>
    match a, b with
    | .node c₁ ch₁, .node c₂ ch₂ =>
      match decEq c₁ c₂, SkeletonNode.decEqList ch₁ ch₂, SkeletonNode.decEqList l₁ l₂ with
      | isTrue hc, isTrue hch, isTrue hl => isTrue (by subst hc hch hl; rfl)
      | isFalse hc, _, _ => isFalse (fun h ↦ by cases h; exact hc rfl)
      | _, isFalse hch, _ => isFalse (fun h ↦ by cases h; exact hch rfl)
      | _, _, isFalse hl => isFalse (fun h ↦ by cases h; exact hl rfl)

/-- Structural equality decision procedure for `SkeletonNode`. -/
def SkeletonNode.decEq : (a b : SkeletonNode) → Decidable (a = b)
  | .node c₁ ch₁, .node c₂ ch₂ =>
    match _root_.decEq c₁ c₂, SkeletonNode.decEqList ch₁ ch₂ with
    | isTrue hc, isTrue hch => isTrue (by subst hc hch; rfl)
    | isFalse hc, _ => isFalse (fun h ↦ by cases h; exact hc rfl)
    | _, isFalse hch => isFalse (fun h ↦ by cases h; exact hch rfl)

instance : DecidableEq SkeletonNode :=
  SkeletonNode.decEq

/-- Term skeleton $\rho(t)$: the abstract syntax tree of $t$ restricted to `REPEAT` blocks. -/
def DemTerm.skeleton {D O : Type*} : DemTerm D O → Skeleton
  | .empty => []
  | .error _ _ => []
  | .seq t₁ t₂ => t₁.skeleton ++ t₂.skeleton
  | .repeat n body => [SkeletonNode.node n body.skeleton]

/-- Skeleton of the empty DEM term is empty. -/
@[simp]
theorem DemTerm.skeleton_empty {D O : Type*} :
    (DemTerm.empty : DemTerm D O).skeleton = [] :=
  rfl

/-- Skeleton of a single `error` instruction is empty. -/
@[simp]
theorem DemTerm.skeleton_error {D O : Type*} (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).skeleton = [] :=
  rfl

/-- Skeleton of a sequential composition is the concatenation of the component skeletons. -/
@[simp]
theorem DemTerm.skeleton_seq {D O : Type*} (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).skeleton = t₁.skeleton ++ t₂.skeleton :=
  rfl

/-- Skeleton of a `REPEAT` block is a singleton node carrying its count and body skeleton. -/
@[simp]
theorem DemTerm.skeleton_repeat {D O : Type*} (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).skeleton = [SkeletonNode.node n body.skeleton] :=
  rfl

/-- A DEM term is flat ($d(t) = 0$) if and only if its skeleton is empty. -/
theorem isFlat_iff_skeleton_eq_nil {D O : Type*} (t : DemTerm D O) :
    t.IsFlat ↔ t.skeleton = [] := by
  induction t with
  | empty => simp
  | error _ _ => simp
  | seq t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | «repeat» _ _ _ => simp

/-- Scope position path $\mathcal{S}$ in a DEM term, indexing nested `REPEAT` blocks from the
top-level scope (`[]` denotes the top-level scope). -/
abbrev ScopePath := List ℕ

/-- Ordered list of bodies of the top-level `REPEAT` blocks occurring in a DEM term $t$. -/
def DemTerm.topRepeatBodies {D O : Type*} : DemTerm D O → List (DemTerm D O)
  | .empty => []
  | .error _ _ => []
  | .seq t₁ t₂ => t₁.topRepeatBodies ++ t₂.topRepeatBodies
  | .repeat _ body => [body]

/-- Top-level `REPEAT` bodies of the empty term. -/
@[simp]
theorem DemTerm.topRepeatBodies_empty {D O : Type*} :
    (DemTerm.empty : DemTerm D O).topRepeatBodies = [] :=
  rfl

/-- Top-level `REPEAT` bodies of a single `error` instruction. -/
@[simp]
theorem DemTerm.topRepeatBodies_error {D O : Type*} (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).topRepeatBodies = [] :=
  rfl

/-- Top-level `REPEAT` bodies of a sequential composition. -/
@[simp]
theorem DemTerm.topRepeatBodies_seq {D O : Type*} (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).topRepeatBodies = t₁.topRepeatBodies ++ t₂.topRepeatBodies :=
  rfl

/-- Top-level `REPEAT` bodies of a `REPEAT` block. -/
@[simp]
theorem DemTerm.topRepeatBodies_repeat {D O : Type*} (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).topRepeatBodies = [body] :=
  rfl

/-- The number of top-level `REPEAT` bodies of $t$ equals the length of `t.skeleton`. -/
theorem topRepeatBodies_length {D O : Type*} (t : DemTerm D O) :
    t.topRepeatBodies.length = t.skeleton.length := by
  induction t with
  | empty => simp
  | error _ _ => simp
  | seq t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | «repeat» _ _ _ => simp

private lemma topRepeatBodies_getElem?_spec {D O : Type*} (t : DemTerm D O) (i : ℕ) :
    (∀ body, t.topRepeatBodies[i]? = some body →
      ∃ n, t.skeleton[i]? = some (SkeletonNode.node n body.skeleton)) ∧
    (∀ node, t.skeleton[i]? = some node →
      ∃ body, t.topRepeatBodies[i]? = some body ∧ node.children = body.skeleton) := by
  induction t generalizing i with
  | empty => simp
  | error _ _ => simp
  | seq t₁ t₂ ih₁ ih₂ =>
    simp only [DemTerm.topRepeatBodies_seq, DemTerm.skeleton_seq, List.getElem?_append]
    by_cases h : i < t₁.topRepeatBodies.length
    · have hsk : i < t₁.skeleton.length := (topRepeatBodies_length t₁) ▸ h
      simp only [h, hsk]
      exact ih₁ i
    · have hsk : ¬ i < t₁.skeleton.length := (topRepeatBodies_length t₁) ▸ h
      simp only [hsk, topRepeatBodies_length t₁]
      exact ih₂ (i - t₁.skeleton.length)
  | «repeat» n body _ =>
    cases i with
    | zero => simp
    | succ k => simp

/-- Subterm $t|_{\mathcal{S}}$ at scope path `path`: `[]` yields `some t`, and `i :: rest`
descends into the body of the `i`-th top-level `REPEAT` block along `rest`. -/
def DemTerm.subtermAtScope {D O : Type*} (t : DemTerm D O) : ScopePath → Option (DemTerm D O)
  | [] => some t
  | i :: rest => (t.topRepeatBodies[i]?).bind (fun body ↦ body.subtermAtScope rest)

/-- Subterm at the top-level scope path `[]` is `some t`. -/
@[simp]
theorem subtermAtScope_nil {D O : Type*} (t : DemTerm D O) :
    t.subtermAtScope [] = some t :=
  rfl

/-- Subterm at a nonempty scope path `i :: rest` descends through `t.topRepeatBodies[i]?`. -/
@[simp]
theorem subtermAtScope_cons {D O : Type*} (t : DemTerm D O) (i : ℕ) (rest : ScopePath) :
    t.subtermAtScope (i :: rest) =
      (t.topRepeatBodies[i]?).bind (fun body ↦ body.subtermAtScope rest) :=
  rfl

/-- Predicate asserting that `path` is a valid scope position in skeleton `sk`. -/
def Skeleton.hasPath : Skeleton → ScopePath → Prop
  | _, [] => True
  | sk, i :: rest => ∃ node, sk[i]? = some node ∧ node.children.hasPath rest

/-- The empty scope path `[]` is valid in every skeleton. -/
@[simp]
theorem Skeleton.hasPath_nil (sk : Skeleton) : sk.hasPath [] :=
  trivial

/-- A nonempty scope path `i :: rest` is valid in `sk` iff `sk[i]?` holds a node whose children
admit `rest`. -/
@[simp]
theorem Skeleton.hasPath_cons (sk : Skeleton) (i : ℕ) (rest : ScopePath) :
    sk.hasPath (i :: rest) ↔ ∃ node, sk[i]? = some node ∧ node.children.hasPath rest :=
  Iff.rfl

/-- A scope path `path` addresses a subterm of $t$ if and only if `path` is a valid path in
`t.skeleton`. -/
theorem subtermAtScope_isSome_iff_hasPath {D O : Type*} (t : DemTerm D O) (path : ScopePath) :
    (t.subtermAtScope path).isSome ↔ t.skeleton.hasPath path := by
  induction path generalizing t with
  | nil => simp
  | cons i rest ih =>
    simp only [subtermAtScope_cons, Skeleton.hasPath_cons]
    cases hopt : t.topRepeatBodies[i]? with
    | none =>
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨node, hnode, _⟩
      obtain ⟨body, hbody, _⟩ := (topRepeatBodies_getElem?_spec t i).2 node hnode
      rw [hopt] at hbody
      cases hbody
    | some body =>
      simp only [Option.bind_some]
      constructor
      · intro hrest
        obtain ⟨n, hnode⟩ := (topRepeatBodies_getElem?_spec t i).1 body hopt
        exact ⟨SkeletonNode.node n body.skeleton, hnode, (ih body).mp hrest⟩
      · rintro ⟨node, hnode, hrest⟩
        obtain ⟨body', hbody', hchildren⟩ := (topRepeatBodies_getElem?_spec t i).2 node hnode
        rw [hopt] at hbody'
        cases hbody'
        refine (ih body).mpr ?_
        simpa [hchildren] using hrest

/-- Product of `REPEAT` repetition counts along `path` in skeleton `sk` (returning `1` on `[]` or
off-path indices). -/
def Skeleton.scopeMultiplier : Skeleton → ScopePath → ℕ
  | _, [] => 1
  | sk, i :: rest =>
    match sk[i]? with
    | some node => (node.count : ℕ) * node.children.scopeMultiplier rest
    | none => 1

/-- The scope multiplier at the top-level path `[]` is `1`. -/
@[simp]
theorem Skeleton.scopeMultiplier_nil (sk : Skeleton) : sk.scopeMultiplier [] = 1 :=
  rfl

/-- Every scope multiplier is strictly positive. -/
theorem Skeleton.scopeMultiplier_pos (sk : Skeleton) (path : ScopePath) :
    0 < sk.scopeMultiplier path := by
  induction path generalizing sk with
  | nil => simp
  | cons i rest ih =>
    simp only [Skeleton.scopeMultiplier]
    cases sk[i]? with
    | none => simp
    | some node => exact Nat.mul_pos node.count.pos (ih node.children)

/-- Scope-local equivalence $t_1 \sim t_2$: `t₁` and `t₂` are skeleton-compatible and induce the
same scope distribution $\mu_{t_1|_{\mathcal{S}}} = \mu_{t_2|_{\mathcal{S}}}$ at every scope
position $\mathcal{S}$. -/
def ScopeEquiv {D O : Type*} [DecidableEq D] [DecidableEq O] (t₁ t₂ : DemTerm D O) : Prop :=
  t₁.skeleton = t₂.skeleton ∧
    ∀ path : ScopePath,
      (t₁.subtermAtScope path).map scopeDist = (t₂.subtermAtScope path).map scopeDist

/-- Definitional unfolding lemma for `ScopeEquiv`. -/
theorem scopeEquiv_def {D O : Type*} [DecidableEq D] [DecidableEq O] (t₁ t₂ : DemTerm D O) :
    ScopeEquiv t₁ t₂ =
      (t₁.skeleton = t₂.skeleton ∧
        ∀ path : ScopePath,
          (t₁.subtermAtScope path).map scopeDist = (t₂.subtermAtScope path).map scopeDist) :=
  rfl

/-- Characterization of `ScopeEquiv` as skeleton equality and per-scope distribution equality. -/
theorem scopeEquiv_iff {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} :
    ScopeEquiv t₁ t₂ ↔
      t₁.skeleton = t₂.skeleton ∧
        ∀ path : ScopePath,
          (t₁.subtermAtScope path).map scopeDist = (t₂.subtermAtScope path).map scopeDist :=
  Iff.rfl

/-- Reflexivity of scope-local equivalence. -/
theorem scopeEquiv_refl {D O : Type*} [DecidableEq D] [DecidableEq O] (t : DemTerm D O) :
    ScopeEquiv t t :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Symmetry of scope-local equivalence. -/
theorem scopeEquiv_symm {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (h : ScopeEquiv t₁ t₂) : ScopeEquiv t₂ t₁ :=
  ⟨h.1.symm, fun path ↦ (h.2 path).symm⟩

/-- Transitivity of scope-local equivalence. -/
theorem scopeEquiv_trans {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ t₃ : DemTerm D O} (h₁ : ScopeEquiv t₁ t₂) (h₂ : ScopeEquiv t₂ t₃) :
    ScopeEquiv t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, fun path ↦ (h₁.2 path).trans (h₂.2 path)⟩

/-- Congruence of scope-local equivalence with respect to sequential composition. -/
theorem scopeEquiv_congr_seq {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ s₁ s₂ : DemTerm D O} (ht : ScopeEquiv t₁ t₂) (hs : ScopeEquiv s₁ s₂) :
    ScopeEquiv (.seq t₁ s₁) (.seq t₂ s₂) := by
  refine ⟨by simp [ht.1, hs.1], fun path ↦ ?_⟩
  cases path with
  | nil =>
    have ht0 : scopeDist t₁ = scopeDist t₂ := by
      simpa using ht.2 []
    have hs0 : scopeDist s₁ = scopeDist s₂ := by
      simpa using hs.2 []
    simp [ht0, hs0]
  | cons i rest =>
    have hlen : t₁.topRepeatBodies.length = t₂.topRepeatBodies.length := by
      rw [topRepeatBodies_length, ht.1, ← topRepeatBodies_length]
    simp only [subtermAtScope_cons, DemTerm.topRepeatBodies_seq, List.getElem?_append]
    by_cases h1 : i < t₁.topRepeatBodies.length
    · have h2 : i < t₂.topRepeatBodies.length := hlen ▸ h1
      simp only [h1, h2]
      simpa using ht.2 (i :: rest)
    · have h2 : ¬ i < t₂.topRepeatBodies.length := hlen ▸ h1
      simp only [h2, hlen]
      simpa using hs.2 ((i - t₂.topRepeatBodies.length) :: rest)

/-- Congruence of scope-local equivalence with respect to `REPEAT` block bodies. -/
theorem scopeEquiv_congr_repeat {D O : Type*} [DecidableEq D] [DecidableEq O]
    (n : ℕ+) {t₁ t₂ : DemTerm D O} (ht : ScopeEquiv t₁ t₂) :
    ScopeEquiv (.repeat n t₁) (.repeat n t₂) := by
  refine ⟨by simp [ht.1], fun path ↦ ?_⟩
  cases path with
  | nil => simp
  | cons i rest =>
    cases i with
    | zero => simpa using ht.2 rest
    | succ k => simp

/-- On flat DEM terms, scope-local equivalence reduces to equality of top-level scope
distributions. -/
theorem scopeEquiv_flat_iff {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (h₁ : t₁.IsFlat) (h₂ : t₂.IsFlat) :
    ScopeEquiv t₁ t₂ ↔ scopeDist t₁ = scopeDist t₂ := by
  have hsk₁ : t₁.skeleton = [] := (isFlat_iff_skeleton_eq_nil t₁).mp h₁
  have hsk₂ : t₂.skeleton = [] := (isFlat_iff_skeleton_eq_nil t₂).mp h₂
  have hb₁ : t₁.topRepeatBodies = [] :=
    List.eq_nil_of_length_eq_zero (by rw [topRepeatBodies_length, hsk₁, List.length_nil])
  have hb₂ : t₂.topRepeatBodies = [] :=
    List.eq_nil_of_length_eq_zero (by rw [topRepeatBodies_length, hsk₂, List.length_nil])
  constructor
  · intro h
    simpa using h.2 []
  · intro hdist
    refine ⟨hsk₁.trans hsk₂.symm, fun path ↦ ?_⟩
    cases path with
    | nil => simp [hdist]
    | cons i rest => simp [hb₁, hb₂]

end SkeletonAndScope

/-! ### 2. Structural Congruence and Rewriting System $\mathcal{R}$ -/

section RewritingSystem

/-- Structural congruence $t_1 \equiv t_2$ on DEM terms: the congruence relation generated by
associativity of sequential composition, commutativity of adjacent `error` instructions (Rule R4),
and commutativity of an `error` instruction with a `REPEAT` block within the same scope. -/
inductive StructCong {D O : Type*} : DemTerm D O → DemTerm D O → Prop where
  /-- Reflexivity of structural congruence. -/
  | refl (t : DemTerm D O) : StructCong t t
  /-- Symmetry of structural congruence. -/
  | symm {t₁ t₂ : DemTerm D O} : StructCong t₁ t₂ → StructCong t₂ t₁
  /-- Transitivity of structural congruence. -/
  | trans {t₁ t₂ t₃ : DemTerm D O} : StructCong t₁ t₂ → StructCong t₂ t₃ → StructCong t₁ t₃
  /-- Left congruence for sequential composition. -/
  | seq_left {t₁ t₁' t₂ : DemTerm D O} :
      StructCong t₁ t₁' → StructCong (.seq t₁ t₂) (.seq t₁' t₂)
  /-- Right congruence for sequential composition. -/
  | seq_right {t₁ t₂ t₂' : DemTerm D O} :
      StructCong t₂ t₂' → StructCong (.seq t₁ t₂) (.seq t₁ t₂')
  /-- Congruence for `REPEAT` block bodies. -/
  | repeat_body (n : ℕ+) {t t' : DemTerm D O} :
      StructCong t t' → StructCong (.repeat n t) (.repeat n t')
  /-- Associativity of sequential composition. -/
  | seq_assoc (t₁ t₂ t₃ : DemTerm D O) :
      StructCong (.seq (.seq t₁ t₂) t₃) (.seq t₁ (.seq t₂ t₃))
  /-- Rule R4: commutativity of adjacent `error` instructions. -/
  | error_comm (p₁ p₂ : Prob) (S₁ S₂ : Multiset (D ⊕ O)) :
      StructCong (.seq (.error p₁ S₁) (.error p₂ S₂)) (.seq (.error p₂ S₂) (.error p₁ S₁))
  /-- Commutativity of an `error` instruction with a `REPEAT` block in the same scope. -/
  | error_repeat_comm (p : Prob) (S : Multiset (D ⊕ O)) (n : ℕ+) (body : DemTerm D O) :
      StructCong (.seq (.error p S) (.repeat n body)) (.seq (.repeat n body) (.error p S))

/-- Strict structural congruence on DEM terms without instruction-repeat commutation
(`error_repeat_comm`), capturing literal Rule R4 on adjacent `error` instructions. -/
inductive StrictStructCong {D O : Type*} : DemTerm D O → DemTerm D O → Prop where
  /-- Reflexivity of strict structural congruence. -/
  | refl (t : DemTerm D O) : StrictStructCong t t
  /-- Symmetry of strict structural congruence. -/
  | symm {t₁ t₂ : DemTerm D O} : StrictStructCong t₁ t₂ → StrictStructCong t₂ t₁
  /-- Transitivity of strict structural congruence. -/
  | trans {t₁ t₂ t₃ : DemTerm D O} :
      StrictStructCong t₁ t₂ → StrictStructCong t₂ t₃ → StrictStructCong t₁ t₃
  /-- Left congruence for sequential composition. -/
  | seq_left {t₁ t₁' t₂ : DemTerm D O} :
      StrictStructCong t₁ t₁' → StrictStructCong (.seq t₁ t₂) (.seq t₁' t₂)
  /-- Right congruence for sequential composition. -/
  | seq_right {t₁ t₂ t₂' : DemTerm D O} :
      StrictStructCong t₂ t₂' → StrictStructCong (.seq t₁ t₂) (.seq t₁ t₂')
  /-- Congruence for `REPEAT` block bodies. -/
  | repeat_body (n : ℕ+) {t t' : DemTerm D O} :
      StrictStructCong t t' → StrictStructCong (.repeat n t) (.repeat n t')
  /-- Associativity of sequential composition. -/
  | seq_assoc (t₁ t₂ t₃ : DemTerm D O) :
      StrictStructCong (.seq (.seq t₁ t₂) t₃) (.seq t₁ (.seq t₂ t₃))
  /-- Rule R4: commutativity of adjacent `error` instructions. -/
  | error_comm (p₁ p₂ : Prob) (S₁ S₂ : Multiset (D ⊕ O)) :
      StrictStructCong
        (.seq (.error p₁ S₁) (.error p₂ S₂))
        (.seq (.error p₂ S₂) (.error p₁ S₁))

/-- Every strict structural congruence is also a structural congruence. -/
theorem StrictStructCong.toStructCong {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : StrictStructCong t₁ t₂) : StructCong t₁ t₂ := by
  induction h with
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | seq_left _ ih => exact .seq_left ih
  | seq_right _ ih => exact .seq_right ih
  | repeat_body n _ ih => exact .repeat_body n ih
  | seq_assoc t₁ t₂ t₃ => exact .seq_assoc t₁ t₂ t₃
  | error_comm p₁ p₂ S₁ S₂ => exact .error_comm p₁ p₂ S₁ S₂

/-- Structural congruence is an equivalence relation on `DemTerm D O`. -/
theorem StructCong.equivalence (D O : Type*) :
    Equivalence (StructCong (D := D) (O := O)) where
  refl := StructCong.refl
  symm := StructCong.symm
  trans := StructCong.trans

/-- Structurally congruent DEM terms have identical skeletons. -/
theorem StructCong.skeleton_eq {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : StructCong t₁ t₂) : t₁.skeleton = t₂.skeleton := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_left _ ih => simp [ih]
  | seq_right _ ih => simp [ih]
  | repeat_body n _ ih => simp [ih]
  | seq_assoc t₁ t₂ t₃ => simp [List.append_assoc]
  | error_comm _ _ _ _ => simp
  | error_repeat_comm _ _ _ _ => simp

private lemma forall₂_refl {α : Type*} {R : α → α → Prop} (hrefl : ∀ x, R x x) :
    ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | x :: xs => .cons (hrefl x) (forall₂_refl hrefl xs)

private lemma forall₂_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ {x y}, R x y → R y x) {l₁ l₂ : List α} (h : List.Forall₂ R l₁ l₂) :
    List.Forall₂ R l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons (hsymm hxy) ih

private lemma forall₂_trans {α : Type*} {R : α → α → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z) {l₁ l₂ l₃ : List α}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R l₂ l₃) :
    List.Forall₂ R l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil =>
    cases h₂
    exact .nil
  | cons hxy _ ih =>
    cases h₂ with
    | cons hyz h₂' => exact .cons (htrans hxy hyz) (ih h₂')

private lemma forall₂_append {α : Type*} {R : α → α → Prop} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R r₁ r₂) :
    List.Forall₂ R (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hxy _ ih => exact .cons hxy ih

/-- Structurally congruent DEM terms have pairwise structurally congruent top-level `REPEAT`
bodies. -/
theorem StructCong.topRepeatBodies_perm_or_eq {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : StructCong t₁ t₂) : List.Forall₂ StructCong t₁.topRepeatBodies t₂.topRepeatBodies := by
  induction h with
  | refl _ => exact forall₂_refl StructCong.refl _
  | symm _ ih => exact forall₂_symm (fun h' ↦ h'.symm) ih
  | trans _ _ ih₁ ih₂ => exact forall₂_trans (fun h₁ h₂ ↦ h₁.trans h₂) ih₁ ih₂
  | seq_left _ ih => exact forall₂_append ih (forall₂_refl StructCong.refl _)
  | seq_right _ ih => exact forall₂_append (forall₂_refl StructCong.refl _) ih
  | repeat_body _ hbody _ => exact .cons hbody .nil
  | seq_assoc _ _ _ =>
    simp only [DemTerm.topRepeatBodies_seq, List.append_assoc]
    exact forall₂_refl StructCong.refl _
  | error_comm _ _ _ _ =>
    simp only [DemTerm.topRepeatBodies_seq, DemTerm.topRepeatBodies_error, List.append_nil]
    exact .nil
  | error_repeat_comm _ _ _ _ =>
    simp only [DemTerm.topRepeatBodies_seq, DemTerm.topRepeatBodies_error,
      DemTerm.topRepeatBodies_repeat, List.nil_append, List.append_nil]
    exact forall₂_refl StructCong.refl _

/-- Structurally congruent DEM terms are scope-locally equivalent. -/
theorem StructCong.scopeEquiv {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (h : StructCong t₁ t₂) : ScopeEquiv t₁ t₂ := by
  induction h with
  | refl t => exact scopeEquiv_refl t
  | symm _ ih => exact scopeEquiv_symm ih
  | trans _ _ ih₁ ih₂ => exact scopeEquiv_trans ih₁ ih₂
  | seq_left _ ih => exact scopeEquiv_congr_seq ih (scopeEquiv_refl _)
  | seq_right _ ih => exact scopeEquiv_congr_seq (scopeEquiv_refl _) ih
  | repeat_body n _ ih => exact scopeEquiv_congr_repeat n ih
  | seq_assoc t₁ t₂ t₃ =>
    refine ⟨by simp [List.append_assoc], fun path ↦ ?_⟩
    cases path with
    | nil =>
      simp only [subtermAtScope_nil, Option.map_some, scopeDist_seq, xorConv_assoc]
    | cons i rest =>
      simp only [subtermAtScope_cons, DemTerm.topRepeatBodies_seq, List.getElem?_append]
      by_cases h1 : i < t₁.topRepeatBodies.length
      · have h12 : i < t₁.topRepeatBodies.length + t₂.topRepeatBodies.length := by omega
        simp [h1, h12]
      · by_cases h2 : i < t₁.topRepeatBodies.length + t₂.topRepeatBodies.length
        · have h2' : i - t₁.topRepeatBodies.length < t₂.topRepeatBodies.length := by omega
          simp [h1, h2, h2']
        · have h2' : ¬ (i - t₁.topRepeatBodies.length < t₂.topRepeatBodies.length) := by omega
          have heq : i - (t₁.topRepeatBodies.length + t₂.topRepeatBodies.length) =
              i - t₁.topRepeatBodies.length - t₂.topRepeatBodies.length := by omega
          simp [h1, h2, h2', heq]
  | error_comm _ _ _ _ =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil =>
      simp only [subtermAtScope_nil, Option.map_some, scopeDist_seq, xorConv_comm]
    | cons _ _ => simp
  | error_repeat_comm _ _ _ _ =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil =>
      simp only [subtermAtScope_nil, Option.map_some, scopeDist_seq, xorConv_comm]
    | cons _ _ => simp

/-- Structural congruence preserves AST node weight $C(t)$. -/
theorem StructCong.nodeCount_eq {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : StructCong t₁ t₂) : t₁.nodeCount = t₂.nodeCount := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_left _ ih => simp [ih]
  | seq_right _ ih => simp [ih]
  | repeat_body _ _ ih => simp [ih]
  | seq_assoc _ _ _ =>
    simp only [DemTerm.nodeCount_seq]
    omega
  | error_comm _ _ _ _ => simp
  | error_repeat_comm _ _ _ _ =>
    simp only [DemTerm.nodeCount_seq, DemTerm.nodeCount_error, DemTerm.nodeCount_repeat]
    omega

/-- Structural congruence preserves total target multiplicity $T(t)$. -/
theorem StructCong.targetCount_eq {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : StructCong t₁ t₂) : t₁.targetCount = t₂.targetCount := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | seq_left _ ih => simp [ih]
  | seq_right _ ih => simp [ih]
  | repeat_body _ _ ih => simp [ih]
  | seq_assoc _ _ _ =>
    simp only [DemTerm.targetCount_seq]
    omega
  | error_comm _ _ _ _ =>
    simp only [DemTerm.targetCount_seq, DemTerm.targetCount_error]
    omega
  | error_repeat_comm _ _ _ _ =>
    simp only [DemTerm.targetCount_seq, DemTerm.targetCount_error, DemTerm.targetCount_repeat]
    omega

/-- Structural congruence preserves flatness ($d(t) = 0$). -/
theorem StructCong.isFlat_iff {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : StructCong t₁ t₂) : t₁.IsFlat ↔ t₂.IsFlat := by
  rw [isFlat_iff_skeleton_eq_nil, isFlat_iff_skeleton_eq_nil, h.skeleton_eq]

/-- One-step reduction relation $t_1 \to t_2$ of the DEM rewriting system $\mathcal{R}$
modulo structural congruence. -/
inductive Step {D O : Type*} : DemTerm D O → DemTerm D O → Prop where
  /-- Rule R1 (XOR fusion): fuse two instructions with identical target multisets via `xorFold`. -/
  | r1 (p₁ p₂ : Prob) (S : Multiset (D ⊕ O)) :
      Step (.seq (.error p₁ S) (.error p₂ S)) (.error (p₁.xorFold p₂) S)
  /-- Rule R2a (zero probability): eliminate an instruction of probability `0`. -/
  | r2a (S : Multiset (D ⊕ O)) :
      Step (.error 0 S) .empty
  /-- Rule R2b (empty targets): eliminate an instruction with empty target multiset. -/
  | r2b (p : Prob) :
      Step (.error p 0) .empty
  /-- Rule R2c (left unit): eliminate a leading empty term. -/
  | r2c (t : DemTerm D O) :
      Step (.seq .empty t) t
  /-- Rule R2d (right unit): eliminate a trailing empty term. -/
  | r2d (t : DemTerm D O) :
      Step (.seq t .empty) t
  /-- Rule R3a (observable cancellation): cancel a pair of identical observable targets. -/
  | r3a (p : Prob) (S : Multiset (D ⊕ O)) (j : O) :
      Step (.error p (S + {Sum.inr j, Sum.inr j})) (.error p S)
  /-- Rule R3b (detector cancellation): cancel a pair of identical detector targets. -/
  | r3b (p : Prob) (S : Multiset (D ⊕ O)) (i : D) :
      Step (.error p (S + {Sum.inl i, Sum.inl i})) (.error p S)
  /-- Left congruence for sequential composition. -/
  | seq_left {t₁ t₁' t₂ : DemTerm D O} :
      Step t₁ t₁' → Step (.seq t₁ t₂) (.seq t₁' t₂)
  /-- Right congruence for sequential composition. -/
  | seq_right {t₁ t₂ t₂' : DemTerm D O} :
      Step t₂ t₂' → Step (.seq t₁ t₂) (.seq t₁ t₂')
  /-- Rule R5 (repeat body normalisation): reduce inside the body of a `REPEAT` block. -/
  | repeat_body (n : ℕ+) {t t' : DemTerm D O} :
      Step t t' → Step (.repeat n t) (.repeat n t')
  /-- Reduction modulo structural congruence. -/
  | struct_congr {t₁ t₁' t₂' t₂ : DemTerm D O} :
      StructCong t₁ t₁' → Step t₁' t₂' → StructCong t₂' t₂ → Step t₁ t₂

/-- One-step reduction relation modulo strict structural congruence (`StrictStructCong`). -/
inductive StrictStep {D O : Type*} : DemTerm D O → DemTerm D O → Prop where
  /-- Rule R1 (XOR fusion). -/
  | r1 (p₁ p₂ : Prob) (S : Multiset (D ⊕ O)) :
      StrictStep (.seq (.error p₁ S) (.error p₂ S)) (.error (p₁.xorFold p₂) S)
  /-- Rule R2a (zero probability). -/
  | r2a (S : Multiset (D ⊕ O)) :
      StrictStep (.error 0 S) .empty
  /-- Rule R2b (empty targets). -/
  | r2b (p : Prob) :
      StrictStep (.error p 0) .empty
  /-- Rule R2c (left unit). -/
  | r2c (t : DemTerm D O) :
      StrictStep (.seq .empty t) t
  /-- Rule R2d (right unit). -/
  | r2d (t : DemTerm D O) :
      StrictStep (.seq t .empty) t
  /-- Rule R3a (observable cancellation). -/
  | r3a (p : Prob) (S : Multiset (D ⊕ O)) (j : O) :
      StrictStep (.error p (S + {Sum.inr j, Sum.inr j})) (.error p S)
  /-- Rule R3b (detector cancellation). -/
  | r3b (p : Prob) (S : Multiset (D ⊕ O)) (i : D) :
      StrictStep (.error p (S + {Sum.inl i, Sum.inl i})) (.error p S)
  /-- Left congruence for sequential composition. -/
  | seq_left {t₁ t₁' t₂ : DemTerm D O} :
      StrictStep t₁ t₁' → StrictStep (.seq t₁ t₂) (.seq t₁' t₂)
  /-- Right congruence for sequential composition. -/
  | seq_right {t₁ t₂ t₂' : DemTerm D O} :
      StrictStep t₂ t₂' → StrictStep (.seq t₁ t₂) (.seq t₁ t₂')
  /-- Rule R5 (repeat body normalisation). -/
  | repeat_body (n : ℕ+) {t t' : DemTerm D O} :
      StrictStep t t' → StrictStep (.repeat n t) (.repeat n t')
  /-- Reduction modulo strict structural congruence. -/
  | struct_congr {t₁ t₁' t₂' t₂ : DemTerm D O} :
      StrictStructCong t₁ t₁' → StrictStep t₁' t₂' → StrictStructCong t₂' t₂ → StrictStep t₁ t₂

/-- Every strict rewriting step is a rewriting step in $\mathcal{R}$. -/
theorem StrictStep.toStep {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : StrictStep t₁ t₂) : Step t₁ t₂ := by
  induction h with
  | r1 p₁ p₂ S => exact .r1 p₁ p₂ S
  | r2a S => exact .r2a S
  | r2b p => exact .r2b p
  | r2c t => exact .r2c t
  | r2d t => exact .r2d t
  | r3a p S j => exact .r3a p S j
  | r3b p S i => exact .r3b p S i
  | seq_left _ ih => exact .seq_left ih
  | seq_right _ ih => exact .seq_right ih
  | repeat_body n _ ih => exact .repeat_body n ih
  | struct_congr h₁ _ h₂ ih => exact .struct_congr h₁.toStructCong ih h₂.toStructCong

private lemma structCong_to_strict_of_isFlat {D O : Type*} {u v : DemTerm D O}
    (hu : u.IsFlat) (h : StructCong u v) : StrictStructCong u v := by
  induction h with
  | refl t => exact .refl t
  | symm h' ih => exact .symm (ih ((h'.isFlat_iff).mpr hu))
  | trans h₁ _ ih₁ ih₂ => exact .trans (ih₁ hu) (ih₂ ((h₁.isFlat_iff).mp hu))
  | seq_left _ ih =>
    rw [DemTerm.isFlat_seq] at hu
    exact .seq_left (ih hu.1)
  | seq_right _ ih =>
    rw [DemTerm.isFlat_seq] at hu
    exact .seq_right (ih hu.2)
  | repeat_body _ _ _ => simp at hu
  | seq_assoc a b c => exact .seq_assoc a b c
  | error_comm p₁ p₂ S₁ S₂ => exact .error_comm p₁ p₂ S₁ S₂
  | error_repeat_comm _ _ _ _ => simp at hu

private lemma step_isFlat_iff {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : Step t₁ t₂) : t₁.IsFlat ↔ t₂.IsFlat := by
  induction h with
  | r1 _ _ _ => simp
  | r2a _ => simp
  | r2b _ => simp
  | r2c _ => simp
  | r2d _ => simp
  | r3a _ _ _ => simp
  | r3b _ _ _ => simp
  | seq_left _ ih => simp [ih]
  | seq_right _ ih => simp [ih]
  | repeat_body _ _ _ => simp
  | struct_congr h₁ _ h₂ ih => exact h₁.isFlat_iff.trans (ih.trans h₂.isFlat_iff)

/-- On flat DEM terms, every rewriting step in $\mathcal{R}$ is already a strict rewriting
step. -/
theorem Step.toStrictStep_of_isFlat {D O : Type*} {t₁ t₂ : DemTerm D O}
    (ht₁ : t₁.IsFlat) (h : Step t₁ t₂) : StrictStep t₁ t₂ := by
  induction h with
  | r1 p₁ p₂ S => exact .r1 p₁ p₂ S
  | r2a S => exact .r2a S
  | r2b p => exact .r2b p
  | r2c t => exact .r2c t
  | r2d t => exact .r2d t
  | r3a p S j => exact .r3a p S j
  | r3b p S i => exact .r3b p S i
  | seq_left _ ih =>
    rw [DemTerm.isFlat_seq] at ht₁
    exact .seq_left (ih ht₁.1)
  | seq_right _ ih =>
    rw [DemTerm.isFlat_seq] at ht₁
    exact .seq_right (ih ht₁.2)
  | repeat_body _ _ _ => simp at ht₁
  | struct_congr h₁ hstep h₂ ih =>
    have ht₁' := (h₁.isFlat_iff).mp ht₁
    have ht₂' := (step_isFlat_iff hstep).mp ht₁'
    exact .struct_congr
      (structCong_to_strict_of_isFlat ht₁ h₁)
      (ih ht₁')
      (structCong_to_strict_of_isFlat ht₂' h₂)

/-- Predicate asserting that a DEM term is in normal form under $\mathcal{R}$. -/
def IsNormalForm {D O : Type*} (t : DemTerm D O) : Prop :=
  ¬ ∃ t', Step t t'

/-- Predicate asserting that a DEM term is in strict normal form. -/
def IsStrictNormalForm {D O : Type*} (t : DemTerm D O) : Prop :=
  ¬ ∃ t', StrictStep t t'

end RewritingSystem

/-! ### 3. Soundness and Termination of $\mathcal{R}$ -/

section SoundnessAndTermination

private lemma targetVec_add_singleton_pair {D O : Type*} [DecidableEq D] [DecidableEq O]
    (S : Multiset (D ⊕ O)) (x : D ⊕ O) :
    targetVec (S + {x, x}) = targetVec S := by
  have h : S + ({x, x} : Multiset (D ⊕ O)) = x ::ₘ x ::ₘ S := by
    rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  rw [h, targetVec_add_pair]

/-- Single-step soundness of $\mathcal{R}$: every rewriting step preserves scope-local
equivalence. -/
theorem soundness_of_step {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (h : Step t₁ t₂) : ScopeEquiv t₁ t₂ := by
  induction h with
  | r1 p₁ p₂ S =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil =>
      simp only [subtermAtScope_nil, Option.map_some, scopeDist_seq, scopeDist_error,
        xorConv_bernoulliConfigPMF_same p₁ p₂ (demConfig_add_self (targetVec S))]
    | cons _ _ => simp
  | r2a S =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil => simp
    | cons _ _ => simp
  | r2b p =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil => simp
    | cons _ _ => simp
  | r2c t =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil => simp
    | cons _ _ => simp
  | r2d t =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil => simp
    | cons _ _ => simp
  | r3a p S j =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil =>
      simp only [subtermAtScope_nil, Option.map_some, scopeDist_error]
      rw [targetVec_add_singleton_pair]
    | cons _ _ => simp
  | r3b p S i =>
    refine ⟨by simp, fun path ↦ ?_⟩
    cases path with
    | nil =>
      simp only [subtermAtScope_nil, Option.map_some, scopeDist_error]
      rw [targetVec_add_singleton_pair]
    | cons _ _ => simp
  | seq_left _ ih => exact scopeEquiv_congr_seq ih (scopeEquiv_refl _)
  | seq_right _ ih => exact scopeEquiv_congr_seq (scopeEquiv_refl _) ih
  | repeat_body n _ ih => exact scopeEquiv_congr_repeat n ih
  | struct_congr h₁ _ h₂ ih =>
    exact scopeEquiv_trans h₁.scopeEquiv (scopeEquiv_trans ih h₂.scopeEquiv)

/-- Multi-step soundness of $\mathcal{R}$: reflexive-transitive reduction preserves scope-local
equivalence. -/
theorem soundness {D O : Type*} [DecidableEq D] [DecidableEq O]
    {t₁ t₂ : DemTerm D O} (h : Relation.ReflTransGen Step t₁ t₂) :
    ScopeEquiv t₁ t₂ := by
  induction h with
  | refl => exact scopeEquiv_refl _
  | tail _ hstep ih => exact scopeEquiv_trans ih (soundness_of_step hstep)

/-- Lexicographic termination measure $w(t) = (C(t), T(t))$ on DEM terms, pairing AST node
count $C(t)$ and total target multiplicity $T(t)$. -/
def termWeight {D O : Type*} (t : DemTerm D O) : ℕ ×ₗ ℕ :=
  toLex (t.nodeCount, t.targetCount)

private lemma termWeight_lt_iff {D O : Type*} (t₁ t₂ : DemTerm D O) :
    termWeight t₂ < termWeight t₁ ↔
      t₂.nodeCount < t₁.nodeCount ∨
        (t₂.nodeCount = t₁.nodeCount ∧ t₂.targetCount < t₁.targetCount) :=
  Prod.Lex.lt_iff

private lemma card_add_singleton_pair {α : Type*} (S : Multiset α) (x : α) :
    Multiset.card (S + {x, x}) = Multiset.card S + 2 := by
  rw [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]

/-- Every rewriting step in $\mathcal{R}$ strictly decreases `termWeight`. -/
theorem termWeight_lt_of_step {D O : Type*} {t₁ t₂ : DemTerm D O}
    (h : Step t₁ t₂) : termWeight t₂ < termWeight t₁ := by
  induction h with
  | r1 _ _ _ =>
    rw [termWeight_lt_iff]
    left
    simp
  | r2a _ =>
    rw [termWeight_lt_iff]
    left
    simp
  | r2b _ =>
    rw [termWeight_lt_iff]
    left
    simp
  | r2c t =>
    rw [termWeight_lt_iff]
    left
    simp only [DemTerm.nodeCount_seq, DemTerm.nodeCount_empty]
    omega
  | r2d t =>
    rw [termWeight_lt_iff]
    left
    simp only [DemTerm.nodeCount_seq, DemTerm.nodeCount_empty]
    omega
  | r3a p S j =>
    rw [termWeight_lt_iff]
    right
    refine ⟨by simp, ?_⟩
    simp only [DemTerm.targetCount_error, card_add_singleton_pair]
    omega
  | r3b p S i =>
    rw [termWeight_lt_iff]
    right
    refine ⟨by simp, ?_⟩
    simp only [DemTerm.targetCount_error, card_add_singleton_pair]
    omega
  | seq_left _ ih =>
    rw [termWeight_lt_iff] at ih ⊢
    rcases ih with h | ⟨h1, h2⟩
    · left
      simp only [DemTerm.nodeCount_seq]
      omega
    · right
      simp only [DemTerm.nodeCount_seq, DemTerm.targetCount_seq]
      exact ⟨by omega, by omega⟩
  | seq_right _ ih =>
    rw [termWeight_lt_iff] at ih ⊢
    rcases ih with h | ⟨h1, h2⟩
    · left
      simp only [DemTerm.nodeCount_seq]
      omega
    · right
      simp only [DemTerm.nodeCount_seq, DemTerm.targetCount_seq]
      exact ⟨by omega, by omega⟩
  | repeat_body _ _ ih =>
    rw [termWeight_lt_iff] at ih ⊢
    rcases ih with h | ⟨h1, h2⟩
    · left
      simp only [DemTerm.nodeCount_repeat]
      omega
    · right
      simp only [DemTerm.nodeCount_repeat, DemTerm.targetCount_repeat]
      exact ⟨by omega, h2⟩
  | struct_congr h₁ _ h₂ ih =>
    rw [termWeight_lt_iff] at ih ⊢
    rw [← h₂.nodeCount_eq, ← h₂.targetCount_eq, h₁.nodeCount_eq, h₁.targetCount_eq]
    exact ih

/-- Reverse one-step reduction `fun t' t ↦ Step t t'` is well-founded. -/
theorem wellFounded_step (D O : Type*) :
    WellFounded (fun t' t : DemTerm D O ↦ Step t t') :=
  Subrelation.wf termWeight_lt_of_step (InvImage.wf termWeight wellFounded_lt)

/-- Termination of $\mathcal{R}$: there exists no infinite reduction sequence
$t_0 \to t_1 \to t_2 \to \cdots$. -/
theorem no_infinite_reduction {D O : Type*} :
    ¬ ∃ f : ℕ → DemTerm D O, ∀ n, Step (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have hacc : ∀ t : DemTerm D O, ∀ g : ℕ → DemTerm D O,
      g 0 = t → (∀ n, Step (g n) (g (n + 1))) → False := by
    intro t
    induction t using (wellFounded_step D O).induction with
    | h t ih =>
      intro g hg0 hg
      exact ih (g 1) (hg0 ▸ hg 0) (fun n ↦ g (n + 1)) rfl (fun n ↦ hg (n + 1))
  exact hacc (f 0) f rfl hf

end SoundnessAndTermination

/-! ### 4. Worked Section 3 Example (`Example 2`) -/

section ExampleTwo

/-- First term $t_1$ from the worked Section 3 normalisation example:
`error(0.1) D0 D1 ; error(0.2) D0 D1 ; error(0.3) D2 L0` followed by
`repeat 5 { error(0.05) D3 D3 D4 ; error(0.1) D5 L1 }`. -/
def exampleTermTwoA : DemTerm ℕ ℕ :=
  .seq
    (.error (Prob.ofRat (1 / 10) (by norm_num) (by norm_num)) {Sum.inl 0, Sum.inl 1})
    (.seq
      (.error (Prob.ofRat (1 / 5) (by norm_num) (by norm_num)) {Sum.inl 0, Sum.inl 1})
      (.seq
        (.error (Prob.ofRat (3 / 10) (by norm_num) (by norm_num)) {Sum.inl 2, Sum.inr 0})
        (.repeat 5
          (.seq
            (.error (Prob.ofRat (1 / 20) (by norm_num) (by norm_num))
              {Sum.inl 3, Sum.inl 3, Sum.inl 4})
            (.error (Prob.ofRat (1 / 10) (by norm_num) (by norm_num))
              {Sum.inl 5, Sum.inr 1})))))

/-- Skeleton of `exampleTermTwoA`. -/
@[simp]
theorem skeleton_exampleTermTwoA : exampleTermTwoA.skeleton = [SkeletonNode.node 5 []] :=
  rfl

/-- Second term $t_2$ from the worked Section 3 normalisation example (already in normal form up to
same-scope permutation):
`error(0.3) D2 L0 ; error(0.26) D0 D1 ; repeat 5 { error(0.1) D5 L1 ; error(0.05) D4 }`. -/
def exampleTermTwoB : DemTerm ℕ ℕ :=
  .seq
    (.error (Prob.ofRat (3 / 10) (by norm_num) (by norm_num)) {Sum.inl 2, Sum.inr 0})
    (.seq
      (.error (Prob.ofRat (13 / 50) (by norm_num) (by norm_num)) {Sum.inl 0, Sum.inl 1})
      (.repeat 5
        (.seq
          (.error (Prob.ofRat (1 / 10) (by norm_num) (by norm_num))
            {Sum.inl 5, Sum.inr 1})
          (.error (Prob.ofRat (1 / 20) (by norm_num) (by norm_num))
            {Sum.inl 4}))))

/-- Common canonical normal form $\mathrm{nf}(t_1) = \mathrm{nf}(t_2)$ of `exampleTermTwoA` and
`exampleTermTwoB`:
`error(0.26) D0 D1 ; error(0.3) D2 L0 ; repeat 5 { error(0.05) D4 ; error(0.1) D5 L1 }`. -/
def exampleTermTwoNF : DemTerm ℕ ℕ :=
  .seq
    (.error (Prob.ofRat (13 / 50) (by norm_num) (by norm_num)) {Sum.inl 0, Sum.inl 1})
    (.seq
      (.error (Prob.ofRat (3 / 10) (by norm_num) (by norm_num)) {Sum.inl 2, Sum.inr 0})
      (.repeat 5
        (.seq
          (.error (Prob.ofRat (1 / 20) (by norm_num) (by norm_num))
            {Sum.inl 4})
          (.error (Prob.ofRat (1 / 10) (by norm_num) (by norm_num))
            {Sum.inl 5, Sum.inr 1}))))

/-- Multi-step reduction of `exampleTermTwoA` to `exampleTermTwoNF` via Rule R1 (fusing
`0.1 ⊕ 0.2 = 0.26` on `{D0, D1}`) and Rule R3b (cancelling duplicate `D3` inside the `REPEAT`
body). -/
theorem exampleTermTwoA_steps :
    Relation.ReflTransGen Step exampleTermTwoA exampleTermTwoNF := by
  let p10 : Prob := Prob.ofRat (1 / 10) (by norm_num) (by norm_num)
  let p20 : Prob := Prob.ofRat (1 / 5) (by norm_num) (by norm_num)
  let p26 : Prob := Prob.ofRat (13 / 50) (by norm_num) (by norm_num)
  let p30 : Prob := Prob.ofRat (3 / 10) (by norm_num) (by norm_num)
  let p05 : Prob := Prob.ofRat (1 / 20) (by norm_num) (by norm_num)
  let S01 : Multiset (ℕ ⊕ ℕ) := {Sum.inl 0, Sum.inl 1}
  let S20 : Multiset (ℕ ⊕ ℕ) := {Sum.inl 2, Sum.inr 0}
  let S4 : Multiset (ℕ ⊕ ℕ) := {Sum.inl 4}
  let S51 : Multiset (ℕ ⊕ ℕ) := {Sum.inl 5, Sum.inr 1}
  have hfold : p10.xorFold p20 = p26 := by
    ext
    simp only [p10, p20, p26, Prob.coe_xorFold, Prob.coe_ofRat, xorFoldReal_def]
    norm_num
  have hS334 : ({Sum.inl 3, Sum.inl 3, Sum.inl 4} : Multiset (ℕ ⊕ ℕ)) =
      S4 + {Sum.inl 3, Sum.inl 3} := by
    symm
    rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rfl
  have hstep1 : Step exampleTermTwoA
      (.seq (.error p26 S01)
        (.seq (.error p30 S20)
          (.repeat 5 (.seq (.error p05 (S4 + {Sum.inl 3, Sum.inl 3})) (.error p10 S51))))) := by
    refine .struct_congr (.symm (.seq_assoc _ _ _)) ?_ (.refl _)
    rw [← hfold, ← hS334]
    exact .seq_left (.r1 p10 p20 S01)
  have hstep2 : Step
      (.seq (.error p26 S01)
        (.seq (.error p30 S20)
          (.repeat 5 (.seq (.error p05 (S4 + {Sum.inl 3, Sum.inl 3})) (.error p10 S51)))))
      exampleTermTwoNF :=
    .seq_right (.seq_right (.repeat_body 5 (.seq_left (.r3b p05 S4 3))))
  exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)

/-- `exampleTermTwoB` is structurally congruent to `exampleTermTwoNF` via Rule R4 commutativity
in both the top-level scope and the `REPEAT` body. -/
theorem exampleTermTwoB_struct : StructCong exampleTermTwoB exampleTermTwoNF := by
  refine .trans ?_ (.seq_right (.seq_right (.repeat_body 5 (.error_comm _ _ _ _))))
  exact .trans (.symm (.seq_assoc _ _ _))
    (.trans (.seq_left (.error_comm _ _ _ _)) (.seq_assoc _ _ _))

/-- Scope-local equivalence of `exampleTermTwoA` and `exampleTermTwoB`. -/
theorem exampleTermTwo_equiv : ScopeEquiv exampleTermTwoA exampleTermTwoB :=
  scopeEquiv_trans (soundness exampleTermTwoA_steps)
    (scopeEquiv_symm exampleTermTwoB_struct.scopeEquiv)

end ExampleTwo

end Papers.arxiv_2606_14677

end
