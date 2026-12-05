module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bluebirds and mockingbirds
   cannot produce a fixed-point combinator", arXiv:2609.21765, https://arxiv.org/abs/2609.21765.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Cases

/-!
# Combinatory Terms, Weak Reduction, and Leftmost-Innermost Reduction

Formalizes Section 1 (Preliminaries, up to the syntactic definition and determinism of
leftmost-innermost reduction) of Takuma Imamura, *Bluebirds and mockingbirds cannot produce a
fixed-point combinator* (`arXiv:2609.21765`).

## Main declarations

- `CombConst`, `bmiBasis`, `bmBasis`, `bwiBasis`: the combinator constant alphabet
  $\mathcal{C} = \{B, C, I, M, W\}$ and bases $BMI$, $BM$, $BWI$.
- `CombTerm`, `CombTerm.iterApp`, `CombTerm.varCount`, `CombTerm.leafCount`, `CombTerm.XFree`,
  `CombTerm.Closed`, `CombTerm.RightmostIsVar`: binary applicative combinatory terms over a
  constant alphabet and variable type, iterated left application $x^r u$, variable occurrence
  counts $|u|_x$, leaf counts, $x$-freeness, closedness, and rightmost-leaf predicates.
- `Contraction`, `WeakRed`, `WeakEq`: one-step head contraction ($\Rightarrow$), weak reduction
  ($\to_w$), and weak equivalence ($=_w$) over any basis $\mathcal{B} \subseteq \mathcal{C}$,
  reusing `Relation.IsNormalForm` and `Relation.EqvGen`.
- `IsFixedPointCombinator`: fixed-point combinators under weak equivalence.

## Source correspondence

- `main.tex` (Section 1,
  lines 162--225):
  `CombConst`, `bmiBasis`, `bmBasis`, `bwiBasis`, `CombTerm`, `CombTerm.XFree`, `CombTerm.Closed`,
  `CombTerm.iterApp`, `CombTerm.varCount`, `Contraction`, `WeakRed`, `WeakEq`,
  `IsFixedPointCombinator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21765

universe u v w

section ConstantsAndBases

/-- The five primitive combinator constants $\mathcal{C} = \{B, C, I, M, W\}$. -/
inductive CombConst : Type
  /-- The bluebird combinator $Bxyz \Rightarrow x(yz)$. -/
  | B : CombConst
  /-- The cardinal combinator $Cxyz \Rightarrow xzy$. -/
  | C : CombConst
  /-- The identity bird combinator $Ix \Rightarrow x$. -/
  | I : CombConst
  /-- The mockingbird combinator $Mx \Rightarrow xx$. -/
  | M : CombConst
  /-- The warbler combinator $Wxy \Rightarrow xyy$. -/
  | W : CombConst
  deriving DecidableEq, Repr

/-- The basis $BMI = \{B, M, I\} \subseteq \mathcal{C}$. -/
def bmiBasis : Set CombConst := {.B, .M, .I}

/-- Definitional expansion of `bmiBasis`. -/
lemma bmiBasis_def : bmiBasis = ({.B, .M, .I} : Set CombConst) := (rfl)

/-- Membership characterization for `bmiBasis`. -/
@[simp, grind =]
lemma mem_bmiBasis_iff {c : CombConst} :
    c ∈ bmiBasis ↔ c = .B ∨ c = .M ∨ c = .I := by
  rw [bmiBasis_def]; rfl

/-- The constant $B$ belongs to `bmiBasis`. -/
lemma b_mem_bmiBasis : CombConst.B ∈ bmiBasis := by simp

/-- The constant $M$ belongs to `bmiBasis`. -/
lemma m_mem_bmiBasis : CombConst.M ∈ bmiBasis := by simp

/-- The constant $I$ belongs to `bmiBasis`. -/
lemma i_mem_bmiBasis : CombConst.I ∈ bmiBasis := by simp

/-- The basis $BM = \{B, M\} \subseteq \mathcal{C}$. -/
def bmBasis : Set CombConst := {.B, .M}

/-- Definitional expansion of `bmBasis`. -/
lemma bmBasis_def : bmBasis = ({.B, .M} : Set CombConst) := (rfl)

/-- Membership characterization for `bmBasis`. -/
@[simp, grind =]
lemma mem_bmBasis_iff {c : CombConst} :
    c ∈ bmBasis ↔ c = .B ∨ c = .M := by
  rw [bmBasis_def]; rfl

/-- The constant $B$ belongs to `bmBasis`. -/
lemma b_mem_bmBasis : CombConst.B ∈ bmBasis := by simp

/-- The constant $M$ belongs to `bmBasis`. -/
lemma m_mem_bmBasis : CombConst.M ∈ bmBasis := by simp

/-- Inclusion $BM \subseteq BMI$. -/
lemma bmBasis_subset_bmiBasis : bmBasis ⊆ bmiBasis := by
  intro c hc
  simp only [mem_bmBasis_iff] at hc
  simp only [mem_bmiBasis_iff]
  rcases hc with rfl | rfl <;> simp

/-- The basis $BWI = \{B, W, I\} \subseteq \mathcal{C}$. -/
def bwiBasis : Set CombConst := {.B, .W, .I}

/-- Definitional expansion of `bwiBasis`. -/
lemma bwiBasis_def : bwiBasis = ({.B, .W, .I} : Set CombConst) := (rfl)

/-- Membership characterization for `bwiBasis`. -/
@[simp, grind =]
lemma mem_bwiBasis_iff {c : CombConst} :
    c ∈ bwiBasis ↔ c = .B ∨ c = .W ∨ c = .I := by
  rw [bwiBasis_def]; rfl

/-- The constant $B$ belongs to `bwiBasis`. -/
lemma b_mem_bwiBasis : CombConst.B ∈ bwiBasis := by simp

/-- The constant $W$ belongs to `bwiBasis`. -/
lemma w_mem_bwiBasis : CombConst.W ∈ bwiBasis := by simp

/-- The constant $I$ belongs to `bwiBasis`. -/
lemma i_mem_bwiBasis : CombConst.I ∈ bwiBasis := by simp

end ConstantsAndBases

section TermSyntax

/-- Combinatory terms over constant alphabet `C` and variable type `V`, built from constants,
variables, and left-associative binary applications. -/
inductive CombTerm (C : Type u) (V : Type v) : Type (max u v)
  /-- A combinator constant $c \in C$. -/
  | const : C → CombTerm C V
  /-- A variable $x \in V$. -/
  | var : V → CombTerm C V
  /-- Binary application $(u\,v)$. -/
  | app : CombTerm C V → CombTerm C V → CombTerm C V
  deriving DecidableEq, Repr

namespace CombTerm

/-- Smart constructor for a basis constant $c \in \mathcal{B}$ in `CombTerm ↥ℬ V`. -/
def bconst {ℬ : Set CombConst} {V : Type v} (c : CombConst) (hc : c ∈ ℬ) :
    CombTerm ↥ℬ V :=
  .const ⟨c, hc⟩

/-- Definitional expansion of `CombTerm.bconst`. -/
lemma bconst_def {ℬ : Set CombConst} {V : Type v} (c : CombConst) (hc : c ∈ ℬ) :
    (bconst c hc : CombTerm ↥ℬ V) = .const ⟨c, hc⟩ := (rfl)

/-- Relabels constants along `f : C₁ → C₂`. -/
def mapConst {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂) :
    CombTerm C₁ V → CombTerm C₂ V
  | .const c => .const (f c)
  | .var x => .var x
  | .app t₁ t₂ => .app (t₁.mapConst f) (t₂.mapConst f)

/-- Definitional expansion of `CombTerm.mapConst`. -/
lemma mapConst_def {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂)
    (t : CombTerm C₁ V) :
    t.mapConst f = match t with
      | .const c => .const (f c)
      | .var x => .var x
      | .app t₁ t₂ => .app (t₁.mapConst f) (t₂.mapConst f) := by
  cases t <;> rfl

@[simp, grind =]
lemma mapConst_const {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂) (c : C₁) :
    (CombTerm.const c : CombTerm C₁ V).mapConst f = .const (f c) := by
  rw [mapConst_def]

@[simp, grind =]
lemma mapConst_var {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂) (x : V) :
    (CombTerm.var x : CombTerm C₁ V).mapConst f = .var x := by
  rw [mapConst_def]

@[simp, grind =]
lemma mapConst_app {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂)
    (t₁ t₂ : CombTerm C₁ V) :
    (CombTerm.app t₁ t₂).mapConst f = .app (t₁.mapConst f) (t₂.mapConst f) := by
  rw [mapConst_def]

@[simp]
lemma mapConst_bconst {ℬ : Set CombConst} {V : Type v} (c : CombConst) (hc : c ∈ ℬ) :
    (bconst c hc : CombTerm ↥ℬ V).mapConst Subtype.val = .const c := by
  rw [bconst_def, mapConst_const]

/-- Injectivity of `mapConst f` whenever `f` is injective. -/
theorem mapConst_injective {C₁ : Type u} {C₂ : Type w} {V : Type v} {f : C₁ → C₂}
    (hf : Function.Injective f) : Function.Injective (mapConst (V := V) f) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | const c₁ =>
    cases t₂ with
    | const c₂ => simp only [mapConst_const, const.injEq] at h; exact congrArg const (hf h)
    | var _ | app _ _ => simp only [mapConst_const, mapConst_var, mapConst_app, reduceCtorEq] at h
  | var x₁ =>
    cases t₂ with
    | var x₂ => simp only [mapConst_var, var.injEq] at h; exact congrArg var h
    | const _ | app _ _ => simp only [mapConst_const, mapConst_var, mapConst_app, reduceCtorEq] at h
  | app a₁ b₁ iha ihb =>
    cases t₂ with
    | app a₂ b₂ =>
      simp only [mapConst_app, app.injEq] at h
      exact congrArg₂ app (iha h.1) (ihb h.2)
    | const _ | var _ => simp only [mapConst_const, mapConst_var, mapConst_app, reduceCtorEq] at h

/-- Embeds a `ℬ₁`-term into `CombTerm ↥ℬ₂ V` along an inclusion `ℬ₁ ⊆ ℬ₂`. -/
def liftBasis {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂) :
    CombTerm ↥ℬ₁ V → CombTerm ↥ℬ₂ V :=
  mapConst (Set.inclusion h)

/-- Definitional expansion of `CombTerm.liftBasis`. -/
lemma liftBasis_def {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂)
    (t : CombTerm ↥ℬ₁ V) : t.liftBasis h = t.mapConst (Set.inclusion h) := (rfl)

@[simp, grind =]
lemma liftBasis_const {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂) (c : ↥ℬ₁) :
    (CombTerm.const c : CombTerm ↥ℬ₁ V).liftBasis h = .const (Set.inclusion h c) := by
  rw [liftBasis_def, mapConst_const]

@[simp, grind =]
lemma liftBasis_var {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂) (x : V) :
    (CombTerm.var x : CombTerm ↥ℬ₁ V).liftBasis h = .var x := by
  rw [liftBasis_def, mapConst_var]

@[simp, grind =]
lemma liftBasis_app {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂)
    (t₁ t₂ : CombTerm ↥ℬ₁ V) :
    (CombTerm.app t₁ t₂).liftBasis h = .app (t₁.liftBasis h) (t₂.liftBasis h) := by
  rw [liftBasis_def, mapConst_app, ← liftBasis_def, ← liftBasis_def]

@[simp]
lemma mapConst_val_liftBasis {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂)
    (t : CombTerm ↥ℬ₁ V) :
    (t.liftBasis h).mapConst Subtype.val = t.mapConst Subtype.val := by
  induction t with
  | const c => rfl
  | var x => rfl
  | app t₁ t₂ ih₁ ih₂ => simp only [liftBasis_app, mapConst_app, ih₁, ih₂]

/-- Iterated left application $x^r u$, defined by $x^0 u = u$ and $x^{r+1} u = x(x^r u)$. -/
def iterApp {C : Type u} {V : Type v} (a : CombTerm C V) : ℕ → CombTerm C V → CombTerm C V
  | 0, t => t
  | r + 1, t => .app a (a.iterApp r t)

/-- Definitional expansion of `CombTerm.iterApp`. -/
lemma iterApp_def {C : Type u} {V : Type v} (a : CombTerm C V) (r : ℕ) (t : CombTerm C V) :
    a.iterApp r t = match r with
      | 0 => t
      | r' + 1 => .app a (a.iterApp r' t) := by
  cases r <;> rfl

@[simp, grind =]
lemma iterApp_zero {C : Type u} {V : Type v} (a t : CombTerm C V) :
    a.iterApp 0 t = t := by
  rw [iterApp_def]

@[simp, grind =]
lemma iterApp_succ {C : Type u} {V : Type v} (a : CombTerm C V) (r : ℕ) (t : CombTerm C V) :
    a.iterApp (r + 1) t = .app a (a.iterApp r t) := by
  rw [iterApp_def]

/-- Composition law $a^r (a^s t) = a^{r+s} t$ for iterated application. -/
lemma iterApp_add {C : Type u} {V : Type v} (a : CombTerm C V) (r s : ℕ) (t : CombTerm C V) :
    a.iterApp r (a.iterApp s t) = a.iterApp (r + s) t := by
  induction r with
  | zero => simp
  | succ r ih => simp only [iterApp_succ, ih, Nat.succ_add]

@[simp]
lemma mapConst_iterApp {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂)
    (a : CombTerm C₁ V) (r : ℕ) (t : CombTerm C₁ V) :
    (a.iterApp r t).mapConst f = (a.mapConst f).iterApp r (t.mapConst f) := by
  induction r with
  | zero => simp
  | succ r ih => simp only [iterApp_succ, mapConst_app, ih]

@[simp]
lemma liftBasis_iterApp {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (h : ℬ₁ ⊆ ℬ₂)
    (a : CombTerm ↥ℬ₁ V) (r : ℕ) (t : CombTerm ↥ℬ₁ V) :
    (a.iterApp r t).liftBasis h = (a.liftBasis h).iterApp r (t.liftBasis h) :=
  mapConst_iterApp _ a r t

/-- Number of occurrences $|u|_x$ of variable `x` in `u`. -/
noncomputable def varCount {C : Type u} {V : Type v} (x : V) : CombTerm C V → ℕ
  | .const _ => 0
  | .var y => by classical exact if y = x then 1 else 0
  | .app t₁ t₂ => t₁.varCount x + t₂.varCount x

/-- Definitional expansion of `CombTerm.varCount`. -/
lemma varCount_def {C : Type u} {V : Type v} (x : V) (t : CombTerm C V) :
    t.varCount x = match t with
      | .const _ => 0
      | .var y => @ite _ (y = x) (Classical.propDecidable _) 1 0
      | .app t₁ t₂ => t₁.varCount x + t₂.varCount x := by
  cases t <;> rfl

@[simp, grind =]
lemma varCount_const {C : Type u} {V : Type v} (x : V) (c : C) :
    (CombTerm.const c : CombTerm C V).varCount x = 0 := by
  rw [varCount_def]

@[simp, grind =]
lemma varCount_var_self {C : Type u} {V : Type v} (x : V) :
    (CombTerm.var x : CombTerm C V).varCount x = 1 := by
  classical simp [varCount_def]

@[simp]
lemma varCount_var_ne {C : Type u} {V : Type v} {x y : V} (h : y ≠ x) :
    (CombTerm.var y : CombTerm C V).varCount x = 0 := by
  classical simp [varCount_def, h]

@[simp, grind =]
lemma varCount_app {C : Type u} {V : Type v} (x : V) (t₁ t₂ : CombTerm C V) :
    (CombTerm.app t₁ t₂).varCount x = t₁.varCount x + t₂.varCount x := by
  rw [varCount_def]

@[simp]
lemma varCount_mapConst {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂)
    (x : V) (t : CombTerm C₁ V) :
    (t.mapConst f).varCount x = t.varCount x := by
  induction t with
  | const c => simp
  | var y => simp [varCount_def]
  | app t₁ t₂ ih₁ ih₂ => simp only [mapConst_app, varCount_app, ih₁, ih₂]

@[simp]
lemma varCount_iterApp_var {C : Type u} {V : Type v} (x : V) (r : ℕ) (t : CombTerm C V) :
    ((CombTerm.var x).iterApp r t).varCount x = r + t.varCount x := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [iterApp_succ, varCount_app, varCount_var_self, ih]
    omega

/-- Total number of leaf (constant and variable) occurrences in a term. -/
def leafCount {C : Type u} {V : Type v} : CombTerm C V → ℕ
  | .const _ => 1
  | .var _ => 1
  | .app t₁ t₂ => t₁.leafCount + t₂.leafCount

/-- Definitional expansion of `CombTerm.leafCount`. -/
lemma leafCount_def {C : Type u} {V : Type v} (t : CombTerm C V) :
    t.leafCount = match t with
      | .const _ => 1
      | .var _ => 1
      | .app t₁ t₂ => t₁.leafCount + t₂.leafCount := by
  cases t <;> rfl

@[simp, grind =]
lemma leafCount_const {C : Type u} {V : Type v} (c : C) :
    (CombTerm.const c : CombTerm C V).leafCount = 1 := by
  rw [leafCount_def]

@[simp, grind =]
lemma leafCount_var {C : Type u} {V : Type v} (x : V) :
    (CombTerm.var x : CombTerm C V).leafCount = 1 := by
  rw [leafCount_def]

@[simp, grind =]
lemma leafCount_app {C : Type u} {V : Type v} (t₁ t₂ : CombTerm C V) :
    (CombTerm.app t₁ t₂).leafCount = t₁.leafCount + t₂.leafCount := by
  rw [leafCount_def]

/-- Every combinatory term has strictly positive leaf count. -/
lemma leafCount_pos {C : Type u} {V : Type v} (t : CombTerm C V) : 0 < t.leafCount := by
  induction t with
  | const _ | var _ => simp
  | app _ _ ih₁ ih₂ => simp only [leafCount_app]; omega

@[simp]
lemma leafCount_mapConst {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂)
    (t : CombTerm C₁ V) :
    (t.mapConst f).leafCount = t.leafCount := by
  induction t with
  | const _ | var _ => simp
  | app _ _ ih₁ ih₂ => simp only [mapConst_app, leafCount_app, ih₁, ih₂]

/-- A term `t` is $x$-free if the variable `x` has zero occurrences in `t`. -/
def XFree {C : Type u} {V : Type v} (x : V) (t : CombTerm C V) : Prop :=
  t.varCount x = 0

/-- Definitional expansion of `CombTerm.XFree`. -/
lemma xFree_def {C : Type u} {V : Type v} (x : V) (t : CombTerm C V) :
    t.XFree x = (t.varCount x = 0) := (rfl)

/-- Characterization of `CombTerm.XFree` as vanishing `varCount`. -/
@[grind =]
lemma xFree_iff {C : Type u} {V : Type v} {x : V} {t : CombTerm C V} :
    t.XFree x ↔ t.varCount x = 0 := (Iff.rfl)

@[simp]
lemma xFree_const {C : Type u} {V : Type v} (x : V) (c : C) :
    (CombTerm.const c : CombTerm C V).XFree x := by
  rw [xFree_iff, varCount_const]

@[simp]
lemma xFree_var_iff {C : Type u} {V : Type v} (x y : V) :
    (CombTerm.var y : CombTerm C V).XFree x ↔ y ≠ x := by
  classical
  simp only [xFree_iff, varCount_def]
  split_ifs with h <;> simp [h]

@[simp]
lemma xFree_app_iff {C : Type u} {V : Type v} (x : V) (t₁ t₂ : CombTerm C V) :
    (CombTerm.app t₁ t₂).XFree x ↔ t₁.XFree x ∧ t₂.XFree x := by
  simp only [xFree_iff, varCount_app, Nat.add_eq_zero_iff]

@[simp]
lemma xFree_mapConst_iff {C₁ : Type u} {C₂ : Type w} {V : Type v} (f : C₁ → C₂)
    (x : V) (t : CombTerm C₁ V) :
    (t.mapConst f).XFree x ↔ t.XFree x := by
  simp only [xFree_iff, varCount_mapConst]

/-- A term is closed if it contains no variable occurrences. -/
def Closed {C : Type u} {V : Type v} (t : CombTerm C V) : Prop :=
  ∀ x : V, t.XFree x

/-- Definitional expansion of `CombTerm.Closed`. -/
lemma closed_def {C : Type u} {V : Type v} (t : CombTerm C V) :
    t.Closed = ∀ x : V, t.XFree x := (rfl)

@[grind =]
lemma closed_iff {C : Type u} {V : Type v} {t : CombTerm C V} :
    t.Closed ↔ ∀ x : V, t.XFree x := (Iff.rfl)

@[simp]
lemma closed_const {C : Type u} {V : Type v} (c : C) :
    (CombTerm.const c : CombTerm C V).Closed := fun _ ↦ xFree_const _ c

@[simp]
lemma not_closed_var {C : Type u} {V : Type v} (x : V) :
    ¬ (CombTerm.var x : CombTerm C V).Closed := by
  intro h
  exact (xFree_var_iff x x).mp (h x) rfl

@[simp]
lemma closed_app_iff {C : Type u} {V : Type v} (t₁ t₂ : CombTerm C V) :
    (CombTerm.app t₁ t₂).Closed ↔ t₁.Closed ∧ t₂.Closed := by
  simp only [closed_iff, xFree_app_iff, forall_and]

/-- Predicate asserting that the rightmost leaf of a term is the variable `x`. -/
def RightmostIsVar {C : Type u} {V : Type v} (x : V) : CombTerm C V → Prop
  | .const _ => False
  | .var y => y = x
  | .app _ r => r.RightmostIsVar x

/-- Definitional expansion of `CombTerm.RightmostIsVar`. -/
lemma rightmostIsVar_def {C : Type u} {V : Type v} (x : V) (t : CombTerm C V) :
    t.RightmostIsVar x = match t with
      | .const _ => False
      | .var y => y = x
      | .app _ r => r.RightmostIsVar x := by
  cases t <;> rfl

@[simp, grind =]
lemma rightmostIsVar_const {C : Type u} {V : Type v} (x : V) (c : C) :
    (CombTerm.const c : CombTerm C V).RightmostIsVar x ↔ False := by
  rw [rightmostIsVar_def]

@[simp, grind =]
lemma rightmostIsVar_var_iff {C : Type u} {V : Type v} (x y : V) :
    (CombTerm.var y : CombTerm C V).RightmostIsVar x ↔ y = x := by
  rw [rightmostIsVar_def]

@[simp, grind =]
lemma rightmostIsVar_app_iff {C : Type u} {V : Type v} (x : V) (l r : CombTerm C V) :
    (CombTerm.app l r).RightmostIsVar x ↔ r.RightmostIsVar x := by
  rw [rightmostIsVar_def]

/-- If the rightmost leaf of `t` is `x`, then `x` occurs at least once in `t`. -/
lemma RightmostIsVar.varCount_pos {C : Type u} {V : Type v} {x : V} {t : CombTerm C V}
    (h : t.RightmostIsVar x) : 0 < t.varCount x := by
  induction t with
  | const _ => simp at h
  | var y =>
    simp only [rightmostIsVar_var_iff] at h
    subst h
    simp
  | app l r _ ihr =>
    simp only [rightmostIsVar_app_iff] at h
    simp only [varCount_app]
    exact Nat.add_pos_right _ (ihr h)

/-- An $x$-free term cannot have `x` as its rightmost leaf. -/
lemma RightmostIsVar.not_xFree {C : Type u} {V : Type v} {x : V} {t : CombTerm C V}
    (h : t.RightmostIsVar x) : ¬ t.XFree x := by
  have hp := h.varCount_pos
  simp only [xFree_iff]
  omega

end CombTerm

end TermSyntax

section ReductionRelations

/-- Head contraction relation $\Rightarrow$ on combinatory terms over $\mathcal{C}$. -/
inductive Contraction {V : Type v} :
    CombTerm CombConst V → CombTerm CombConst V → Prop
  /-- Bluebird contraction $Buvw \Rightarrow u(vw)$. -/
  | b (u v w : CombTerm CombConst V) :
      Contraction
        ((((CombTerm.const CombConst.B).app u).app v).app w) (u.app (v.app w))
  /-- Cardinal contraction $Cuvw \Rightarrow uwv$. -/
  | c (u v w : CombTerm CombConst V) :
      Contraction
        ((((CombTerm.const CombConst.C).app u).app v).app w) ((u.app w).app v)
  /-- Identity contraction $Ix \Rightarrow x$. -/
  | i (u : CombTerm CombConst V) :
      Contraction ((CombTerm.const CombConst.I).app u) u
  /-- Mockingbird contraction $Mu \Rightarrow uu$. -/
  | m (u : CombTerm CombConst V) :
      Contraction ((CombTerm.const CombConst.M).app u) (u.app u)
  /-- Warbler contraction $Wxy \Rightarrow xyy$. -/
  | w (u v : CombTerm CombConst V) :
      Contraction (((CombTerm.const CombConst.W).app u).app v) ((u.app v).app v)

/-- Head contraction preserves $x$-freeness. -/
theorem Contraction.xFree {V : Type v} {x : V} {u v : CombTerm CombConst V}
    (h : Contraction u v) (hx : u.XFree x) : v.XFree x := by
  cases h <;> simp_all

/-- Every `B` contraction strictly reduces the leaf count. -/
theorem Contraction.leafCount_lt_of_b {V : Type v} (u v w : CombTerm CombConst V) :
    (u.app (v.app w)).leafCount <
      ((((CombTerm.const CombConst.B).app u).app v).app w).leafCount := by
  simp only [CombTerm.leafCount_app, CombTerm.leafCount_const]
  omega

/-- Every `I` contraction strictly reduces the leaf count. -/
theorem Contraction.leafCount_lt_of_i {V : Type v} (u : CombTerm CombConst V) :
    u.leafCount < ((CombTerm.const CombConst.I).app u).leafCount := by
  simp only [CombTerm.leafCount_app, CombTerm.leafCount_const]
  omega

/-- Every `C` contraction strictly reduces the leaf count. -/
theorem Contraction.leafCount_lt_of_c {V : Type v} (u v w : CombTerm CombConst V) :
    ((u.app w).app v).leafCount <
      ((((CombTerm.const CombConst.C).app u).app v).app w).leafCount := by
  simp only [CombTerm.leafCount_app, CombTerm.leafCount_const]
  omega

/-- One-step weak reduction $\to_w$ on `CombTerm ↥ℬ V`. -/
inductive WeakRed (ℬ : Set CombConst) {V : Type v} :
    CombTerm ↥ℬ V → CombTerm ↥ℬ V → Prop
  /-- Root contraction of a redex in $\mathcal{B}$. -/
  | root {u v : CombTerm ↥ℬ V} :
      Contraction (u.mapConst Subtype.val) (v.mapConst Subtype.val) → WeakRed ℬ u v
  /-- Weak reduction inside the left subterm. -/
  | appLeft {u u' v : CombTerm ↥ℬ V} :
      WeakRed ℬ u u' → WeakRed ℬ (.app u v) (.app u' v)
  /-- Weak reduction inside the right subterm. -/
  | appRight {u v v' : CombTerm ↥ℬ V} :
      WeakRed ℬ v v' → WeakRed ℬ (.app u v) (.app u v')

namespace WeakRed

/-- Root $B$-reduction in basis $\mathcal{B}$ when $B \in \mathcal{B}$. -/
lemma b {ℬ : Set CombConst} {V : Type v} (hB : CombConst.B ∈ ℬ)
    (u v w : CombTerm ↥ℬ V) :
    WeakRed ℬ (((CombTerm.bconst .B hB).app u |>.app v).app w) (u.app (v.app w)) :=
  .root (by simpa [CombTerm.bconst_def] using Contraction.b _ _ _)

/-- Root $C$-reduction in basis $\mathcal{B}$ when $C \in \mathcal{B}$. -/
lemma c {ℬ : Set CombConst} {V : Type v} (hC : CombConst.C ∈ ℬ)
    (u v w : CombTerm ↥ℬ V) :
    WeakRed ℬ (((CombTerm.bconst .C hC).app u |>.app v).app w) ((u.app w).app v) :=
  .root (by simpa [CombTerm.bconst_def] using Contraction.c _ _ _)

/-- Root $I$-reduction in basis $\mathcal{B}$ when $I \in \mathcal{B}$. -/
lemma i {ℬ : Set CombConst} {V : Type v} (hI : CombConst.I ∈ ℬ)
    (u : CombTerm ↥ℬ V) :
    WeakRed ℬ ((CombTerm.bconst .I hI).app u) u :=
  .root (by simpa [CombTerm.bconst_def] using Contraction.i _)

/-- Root $M$-reduction in basis $\mathcal{B}$ when $M \in \mathcal{B}$. -/
lemma m {ℬ : Set CombConst} {V : Type v} (hM : CombConst.M ∈ ℬ)
    (u : CombTerm ↥ℬ V) :
    WeakRed ℬ ((CombTerm.bconst .M hM).app u) (u.app u) :=
  .root (by simpa [CombTerm.bconst_def] using Contraction.m _)

/-- Root $W$-reduction in basis $\mathcal{B}$ when $W \in \mathcal{B}$. -/
lemma w {ℬ : Set CombConst} {V : Type v} (hW : CombConst.W ∈ ℬ)
    (u v : CombTerm ↥ℬ V) :
    WeakRed ℬ (((CombTerm.bconst .W hW).app u).app v) ((u.app v).app v) :=
  .root (by simpa [CombTerm.bconst_def] using Contraction.w _ _)

/-- Weak reduction preserves $x$-freeness. -/
theorem xFree {ℬ : Set CombConst} {V : Type v} {x : V} {u v : CombTerm ↥ℬ V}
    (h : WeakRed ℬ u v) (hx : u.XFree x) : v.XFree x := by
  induction h with
  | root hc =>
    rw [← CombTerm.xFree_mapConst_iff Subtype.val] at hx ⊢
    exact hc.xFree hx
  | appLeft _ ih =>
    simp only [CombTerm.xFree_app_iff] at hx ⊢
    exact ⟨ih hx.1, hx.2⟩
  | appRight _ ih =>
    simp only [CombTerm.xFree_app_iff] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

/-- Multi-step weak reduction preserves $x$-freeness. -/
theorem reflTransGen_xFree {ℬ : Set CombConst} {V : Type v} {x : V} {u v : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (WeakRed ℬ) u v) (hx : u.XFree x) : v.XFree x := by
  induction h with
  | refl => exact hx
  | tail _ hstep ih => exact hstep.xFree ih

/-- Weak reduction is monotone with respect to basis inclusion $\mathcal{B}_1 \subseteq
\mathcal{B}_2$. -/
theorem liftBasis {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (hsub : ℬ₁ ⊆ ℬ₂)
    {u v : CombTerm ↥ℬ₁ V} (h : WeakRed ℬ₁ u v) :
    WeakRed ℬ₂ (u.liftBasis hsub) (v.liftBasis hsub) := by
  induction h with
  | root hc =>
    apply WeakRed.root
    simpa only [CombTerm.mapConst_val_liftBasis] using hc
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih

/-- Multi-step weak reduction in the left subterm. -/
theorem reflTransGen_appLeft {ℬ : Set CombConst} {V : Type v} {u u' v : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (WeakRed ℬ) u u') :
    Relation.ReflTransGen (WeakRed ℬ) (.app u v) (.app u' v) :=
  h.lift (fun t ↦ CombTerm.app t v) fun _ _ hr ↦ WeakRed.appLeft hr

/-- Multi-step weak reduction in the right subterm. -/
theorem reflTransGen_appRight {ℬ : Set CombConst} {V : Type v} {u v v' : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (WeakRed ℬ) v v') :
    Relation.ReflTransGen (WeakRed ℬ) (.app u v) (.app u v') :=
  h.lift (fun t ↦ CombTerm.app u t) fun _ _ hr ↦ WeakRed.appRight hr

/-- Weak reduction inside iterated application $a^r (-)$. -/
theorem iterApp {ℬ : Set CombConst} {V : Type v} (a : CombTerm ↥ℬ V) (r : ℕ)
    {u v : CombTerm ↥ℬ V} (h : WeakRed ℬ u v) :
    WeakRed ℬ (a.iterApp r u) (a.iterApp r v) := by
  induction r with
  | zero => exact h
  | succ r ih => exact .appRight ih

/-- Multi-step weak reduction inside iterated application $a^r (-)$. -/
theorem reflTransGen_iterApp {ℬ : Set CombConst} {V : Type v} (a : CombTerm ↥ℬ V) (r : ℕ)
    {u v : CombTerm ↥ℬ V} (h : Relation.ReflTransGen (WeakRed ℬ) u v) :
    Relation.ReflTransGen (WeakRed ℬ) (a.iterApp r u) (a.iterApp r v) :=
  h.lift (a.iterApp r) fun _ _ hr ↦ iterApp a r hr

end WeakRed

/-- Weak equivalence $=_w$ on `CombTerm ↥ℬ V`, defined as the equivalence closure of `WeakRed ℬ`.
-/
def WeakEq (ℬ : Set CombConst) {V : Type v} (u v : CombTerm ↥ℬ V) : Prop :=
  Relation.EqvGen (WeakRed ℬ) u v

/-- Definitional expansion of `WeakEq`. -/
lemma weakEq_def (ℬ : Set CombConst) {V : Type v} :
    (WeakEq ℬ : CombTerm ↥ℬ V → CombTerm ↥ℬ V → Prop) = Relation.EqvGen (WeakRed ℬ) := (rfl)

/-- Characterization of `WeakEq` via `Relation.EqvGen`. -/
@[simp, grind =]
lemma weakEq_iff {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V} :
    WeakEq ℬ u v ↔ Relation.EqvGen (WeakRed ℬ) u v := (Iff.rfl)

namespace WeakEq

@[refl]
lemma refl {ℬ : Set CombConst} {V : Type v} (u : CombTerm ↥ℬ V) : WeakEq ℬ u u :=
  Relation.EqvGen.refl u

@[symm]
lemma symm {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V} (h : WeakEq ℬ u v) :
    WeakEq ℬ v u :=
  Relation.EqvGen.symm u v h

@[trans]
lemma trans {ℬ : Set CombConst} {V : Type v} {u v w : CombTerm ↥ℬ V}
    (h₁ : WeakEq ℬ u v) (h₂ : WeakEq ℬ v w) : WeakEq ℬ u w :=
  Relation.EqvGen.trans u v w h₁ h₂

lemma of_weakRed {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (h : WeakRed ℬ u v) : WeakEq ℬ u v :=
  Relation.EqvGen.rel u v h

lemma of_reflTransGen {ℬ : Set CombConst} {V : Type v} {u v : CombTerm ↥ℬ V}
    (h : Relation.ReflTransGen (WeakRed ℬ) u v) : WeakEq ℬ u v :=
  Relation.EqvGen.reflTransGen_le_eqvGen (WeakRed ℬ) u v h

lemma appLeft {ℬ : Set CombConst} {V : Type v} {u u' v : CombTerm ↥ℬ V}
    (h : WeakEq ℬ u u') : WeakEq ℬ (.app u v) (.app u' v) := by
  induction h with
  | rel _ _ hr => exact of_weakRed (.appLeft hr)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma appRight {ℬ : Set CombConst} {V : Type v} {u v v' : CombTerm ↥ℬ V}
    (h : WeakEq ℬ v v') : WeakEq ℬ (.app u v) (.app u v') := by
  induction h with
  | rel _ _ hr => exact of_weakRed (.appRight hr)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma app {ℬ : Set CombConst} {V : Type v} {u u' v v' : CombTerm ↥ℬ V}
    (hu : WeakEq ℬ u u') (hv : WeakEq ℬ v v') :
    WeakEq ℬ (.app u v) (.app u' v') :=
  (appLeft hu).trans (appRight hv)

/-- Weak equivalence lifts along basis inclusion $\mathcal{B}_1 \subseteq \mathcal{B}_2$. -/
theorem liftBasis {ℬ₁ ℬ₂ : Set CombConst} {V : Type v} (hsub : ℬ₁ ⊆ ℬ₂)
    {u v : CombTerm ↥ℬ₁ V} (h : WeakEq ℬ₁ u v) :
    WeakEq ℬ₂ (u.liftBasis hsub) (v.liftBasis hsub) := by
  induction h with
  | rel _ _ hr => exact of_weakRed (hr.liftBasis hsub)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end WeakEq

end ReductionRelations

section FixedPointCombinator

/-- A term `Y` in basis `ℬ` is a fixed-point combinator under weak equivalence if `Y` is closed
and `Yx =_w x(Yx)` for every variable `x`. -/
def IsFixedPointCombinator (ℬ : Set CombConst) {V : Type v} (Y : CombTerm ↥ℬ V) : Prop :=
  Y.Closed ∧ ∀ x : V, WeakEq ℬ (Y.app (.var x)) (.app (.var x) (Y.app (.var x)))

/-- Definitional expansion of `IsFixedPointCombinator`. -/
lemma isFixedPointCombinator_def (ℬ : Set CombConst) {V : Type v} (Y : CombTerm ↥ℬ V) :
    IsFixedPointCombinator ℬ Y =
      (Y.Closed ∧ ∀ x : V, WeakEq ℬ (Y.app (.var x)) (.app (.var x) (Y.app (.var x)))) := (rfl)

/-- Characterization of `IsFixedPointCombinator`. -/
@[simp, grind =]
lemma isFixedPointCombinator_iff {ℬ : Set CombConst} {V : Type v} {Y : CombTerm ↥ℬ V} :
    IsFixedPointCombinator ℬ Y ↔
      Y.Closed ∧ ∀ x : V, WeakEq ℬ (Y.app (.var x)) (.app (.var x) (Y.app (.var x))) :=
  (Iff.rfl)

end FixedPointCombinator

end Papers.arxiv_2609_21765
