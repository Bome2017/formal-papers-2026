module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Balbiani, Çigdem Gencer, "Four
   intuitionistic modal connectives", arXiv:2606.07348 (v1), https://arxiv.org/abs/2606.07348.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2606_07348.CanonicalModel
import Mathlib.Tactic

/-!
# Guarded First-Order Translations, Filtration, and Decidability of Intuitionistic Modal Logics

This module formalizes Section 11 (`\label{section:decidability}`) of Balbiani and Gencer,
"Four intuitionistic modal connectives" (`arXiv:2606.07348v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.07348».GFVar`, `GuardedFormula`, `GuardedXFormula`, `GuardedYFormula`,
  `GuardedFormula.length`: The syntax of guarded $x$-formulas $\mathbf{GFo}_x$ and guarded
  $y$-formulas $\mathbf{GFo}_y$ and their symbol-count length $\|A\|$.
* `Papers.«arxiv-2606.07348».TwoVarGuard`, `TwoVarFOFormula`,
  `TwoVarFOFormula.IsMonadicTwoVarGuarded`, `GuardedFormula.toTwoVarFO`,
  `isMonadicTwoVarGuarded_toTwoVarFO`: Syntax of the monadic two-variable guarded first-order
  fragment and proof that all guarded $x$- and $y$-formulas belong to it.
* `Papers.«arxiv-2606.07348».SatisfiesGuarded`, `SatisfiesGuardedX`, `SatisfiesGuardedY`,
  `FrameValidGuardedX`, `FrameValidGuardedY`, `ClassValidGuardedX`, `ClassValidGuardedY`:
  Pair-based relational semantics $\models_x A_x [s, t]$ and $\models_y A_y [s, t]$, frame
  validity, and class validity.
* `Papers.«arxiv-2606.07348».translateX`, `translateY`, `length_translateX_le`,
  `length_translateY_le`, `satisfiesGuardedX_translateX_iff`, `satisfiesGuardedY_translateY_iff`,
  `satisfies_translateX_tfae`, `satisfies_translateY_tfae`: The guarded translations
  $f_x : \mathbf{Fo} \to \mathbf{GFo}_x$ and $f_y : \mathbf{Fo} \to \mathbf{GFo}_y$, their linear
  size bound $\|f_x(A)\| \le 19 \|A\|$ and $\|f_y(A)\| \le 19 \|A\|$, and their semantic soundness
  and correctness.
* `Papers.«arxiv-2606.07348».Formula.subformulas`, `IsSubformulaClosed`, `FiltrationWorld`,
  `filtrationFrame`, `filtrationValuation`, `filtrationModel`, `satisfies_filtrationModel_iff`:
  Enhanced subformula filtration preserving both $\Sigma$-types and $R$-successor type profiles,
  with finite world cardinality bounded by $2^{|\Sigma| + 2^{|\Sigma|}}$ and preservation of
  seriality ($\mathcal{C}_{\mathbf{ser}}$) and reflexivity ($\mathcal{C}_{\mathbf{ref}}$).
* `Papers.«arxiv-2606.07348».FiniteModelValidAll`, `FiniteModelValidSer`, `FiniteModelValidRef`,
  `classValid_C_all_iff_finiteModelValidAll`, `classValid_C_ser_iff_finiteModelValidSer`,
  `classValid_C_ref_iff_finiteModelValidRef`, `decidablePred_classValid_C_all`,
  `decidablePred_classValid_C_ser`, `decidablePred_classValid_C_ref`: Constructive finite model
  property and computable decision procedures (`DecidablePred`) for validity and membership in the
  corresponding intuitionistic modal logics.

## Source correspondence

* Section 11 (`\label{section:decidability}`, lines 6495–6935):
  Proposition 73 (`\label{Proposition:two:variable:fragment:only}`),
  Proposition 74 (`\label{Proposition:about:translations:tau:x:tau:y:linear:size}`),
  Proposition 75 (`\label{Proposition:about:translations:tau:x:tau:y:soundness:correctness}`),
  Proposition 76 (`\label{proposition:two:variable:guarded:fragment:is:decidable}`),
  Proposition 77 (`\label{proposition:two:variable:guarded:fragment:is:decidable:ser}`), and
  Proposition 78 (`\label{proposition:two:variable:guarded:fragment:is:decidable:ref}`).
-/

@[expose] public section

namespace Papers.arxiv_2606_07348

/-! ### Section 11.1: Guarded First-Order Formulas $\mathbf{GFo}_x$ and $\mathbf{GFo}_y$ -/

/-- The two distinct individual variables $x$ and $y$ of the guarded first-order fragment. -/
inductive GFVar : Type where
  /-- First individual variable $x$. -/
  | x : GFVar
  /-- Second individual variable $y$. -/
  | y : GFVar
  deriving DecidableEq, Repr

instance : Fintype GFVar where
  elems := {.x, .y}
  complete := by rintro (_ | _) <;> simp

/-- Swaps the two individual variables $x$ and $y$. -/
def GFVar.swap : GFVar → GFVar
  | .x => .y
  | .y => .x

@[simp] theorem GFVar.swap_x : GFVar.x.swap = .y := rfl
@[simp] theorem GFVar.swap_y : GFVar.y.swap = .x := rfl

@[simp] theorem GFVar.swap_swap (v : GFVar) : v.swap.swap = v := by
  cases v <;> rfl

theorem GFVar.ne_swap (v : GFVar) : v ≠ v.swap := by
  cases v <;> decide

theorem GFVar.swap_ne (v : GFVar) : v.swap ≠ v :=
  (v.ne_swap).symm

/-- Guarded first-order formulas indexed by their free variable $v \in \{x, y\}$, unifying
$\mathbf{GFo}_x$ (`GuardedFormula .x`) and $\mathbf{GFo}_y$ (`GuardedFormula .y`). -/
inductive GuardedFormula : GFVar → Type where
  /-- Atomic guarded formula $P_i(v)$. -/
  | var (v : GFVar) (i : ℕ) : GuardedFormula v
  /-- Verum constant $\top$. -/
  | top (v : GFVar) : GuardedFormula v
  /-- Falsum constant $\bot$. -/
  | bot (v : GFVar) : GuardedFormula v
  /-- Classical negation $\neg A_v$. -/
  | neg {v : GFVar} (A : GuardedFormula v) : GuardedFormula v
  /-- Disjunction $(A_v \vee B_v)$. -/
  | or {v : GFVar} (A B : GuardedFormula v) : GuardedFormula v
  /-- Conjunction $(A_v \wedge B_v)$. -/
  | and {v : GFVar} (A B : GuardedFormula v) : GuardedFormula v
  /-- Universal $\le$-guarded quantification:
  $\forall y(x \le y \to A_y)$ when $v = x$, and $\forall x(y \le x \to A_x)$ when $v = y$. -/
  | allLe {v : GFVar} (A : GuardedFormula v.swap) : GuardedFormula v
  /-- Existential $\le$-guarded quantification:
  $\exists y(y \le x \wedge A_y)$ when $v = x$, and $\exists x(x \le y \wedge A_x)$ when $v = y$. -/
  | exLe {v : GFVar} (A : GuardedFormula v.swap) : GuardedFormula v
  /-- Existential $R$-guarded quantification:
  $\exists y(R(x, y) \wedge A_y)$ when $v = x$, and $\exists x(R(y, x) \wedge A_x)$ when $v = y$. -/
  | exRel {v : GFVar} (A : GuardedFormula v.swap) : GuardedFormula v
  /-- Universal $R$-guarded quantification:
  $\forall y(R(x, y) \to A_y)$ when $v = x$, and $\forall x(R(y, x) \to A_x)$ when $v = y$. -/
  | allRel {v : GFVar} (A : GuardedFormula v.swap) : GuardedFormula v
  deriving Repr

/-- Guarded $x$-formulas $\mathbf{GFo}_x$. -/
abbrev GuardedXFormula : Type := GuardedFormula .x
/-- Guarded $y$-formulas $\mathbf{GFo}_y$. -/
abbrev GuardedYFormula : Type := GuardedFormula .y

/-- Predicate characterizing atomic guarded formulas $P_i(x)$ and $P_i(y)$. -/
@[simp] def GuardedFormula.IsAtomic : {v : GFVar} → GuardedFormula v → Prop
  | _, .var _ _ => True
  | _, _ => False

/-- Symbol-count length $\|A\|$ of a guarded first-order formula $A \in \mathbf{GFo}_v$:
$\|P_i(v)\| = 4$, $\|\top\| = \|\bot\| = 1$, $\|\neg A\| = \|A\| + 1$,
$\|(A \circ B)\| = \|A\| + \|B\| + 3$, $\|Q \bar{v}(v \le \bar{v} \circ A)\| = \|A\| + 8$, and
$\|Q \bar{v}(R(v, \bar{v}) \circ A)\| = \|A\| + 11$. -/
@[simp] def GuardedFormula.length : {v : GFVar} → GuardedFormula v → ℕ
  | _, .var _ _ => 4
  | _, .top _ | _, .bot _ => 1
  | _, .neg A => A.length + 1
  | _, .or A B | _, .and A B => A.length + B.length + 3
  | _, .allLe A | _, .exLe A => A.length + 8
  | _, .exRel A | _, .allRel A => A.length + 11

/-- Symbol-count length $\|A_x\|$ of a guarded $x$-formula $A_x \in \mathbf{GFo}_x$. -/
abbrev GuardedXFormula.length (A : GuardedXFormula) : ℕ := GuardedFormula.length A
/-- Symbol-count length $\|A_y\|$ of a guarded $y$-formula $A_y \in \mathbf{GFo}_y$. -/
abbrev GuardedYFormula.length (A : GuardedYFormula) : ℕ := GuardedFormula.length A

theorem GuardedFormula.length_pos {v : GFVar} (A : GuardedFormula v) : 0 < A.length := by
  cases A <;> simp

/-- Binary guard atoms $v_1 \le v_2$ and $R(v_1, v_2)$ over the two variables $\{x, y\}$. -/
inductive TwoVarGuard : Type where
  /-- Order guard atom $v_1 \le v_2$. -/
  | le (v₁ v₂ : GFVar) : TwoVarGuard
  /-- Accessibility guard atom $R(v_1, v_2)$. -/
  | rel (v₁ v₂ : GFVar) : TwoVarGuard
  deriving DecidableEq, Repr

/-- A binary guard atom links both variables $\{x, y\}$ if its two arguments are distinct. -/
@[simp] def TwoVarGuard.LinksBothVars : TwoVarGuard → Prop
  | .le v₁ v₂ | .rel v₁ v₂ => v₁ ≠ v₂

/-- First-order formulas over the two variables $\{x, y\}$ built from monadic predicates $P_i(v)$
and binary guards $v_1 \le v_2$ and $R(v_1, v_2)$. -/
inductive TwoVarFOFormula : Type where
  /-- Monadic predicate atom $P_i(v)$. -/
  | monadic (i : ℕ) (v : GFVar) : TwoVarFOFormula
  /-- Binary guard atom. -/
  | guard (g : TwoVarGuard) : TwoVarFOFormula
  /-- Verum $\top$. -/
  | top : TwoVarFOFormula
  /-- Falsum $\bot$. -/
  | bot : TwoVarFOFormula
  /-- Negation $\neg A$. -/
  | neg (A : TwoVarFOFormula) : TwoVarFOFormula
  /-- Disjunction $A \vee B$. -/
  | or (A B : TwoVarFOFormula) : TwoVarFOFormula
  /-- Conjunction $A \wedge B$. -/
  | and (A B : TwoVarFOFormula) : TwoVarFOFormula
  /-- Material implication $A \to B$. -/
  | imp (A B : TwoVarFOFormula) : TwoVarFOFormula
  /-- Universal quantification $\forall v\, A$. -/
  | all (v : GFVar) (A : TwoVarFOFormula) : TwoVarFOFormula
  /-- Existential quantification $\exists v\, A$. -/
  | ex (v : GFVar) (A : TwoVarFOFormula) : TwoVarFOFormula
  deriving DecidableEq, Repr

/-- Syntactic predicate characterizing the monadic two-variable guarded fragment of Ganzinger
et al.: all non-guard atomic formulas are monadic $P_i(v)$ (or $\top, \bot$), Boolean connectives
preserve the fragment, and every quantifier is guarded by a binary guard atom linking $x, y$. -/
@[simp] def TwoVarFOFormula.IsMonadicTwoVarGuarded : TwoVarFOFormula → Prop
  | .monadic _ _ | .top | .bot => True
  | .neg A => A.IsMonadicTwoVarGuarded
  | .or A B | .and A B | .imp A B =>
    A.IsMonadicTwoVarGuarded ∧ B.IsMonadicTwoVarGuarded
  | .all _ (.imp (.guard g) A) => g.LinksBothVars ∧ A.IsMonadicTwoVarGuarded
  | .ex _ (.and (.guard g) A) => g.LinksBothVars ∧ A.IsMonadicTwoVarGuarded
  | _ => False

/-- Canonical syntactic embedding of $\mathbf{GFo}_v$ into `TwoVarFOFormula`. -/
@[simp] def GuardedFormula.toTwoVarFO : {v : GFVar} → GuardedFormula v → TwoVarFOFormula
  | _, .var v i => .monadic i v
  | _, .top _ => .top
  | _, .bot _ => .bot
  | _, .neg A => .neg A.toTwoVarFO
  | _, .or A B => .or A.toTwoVarFO B.toTwoVarFO
  | _, .and A B => .and A.toTwoVarFO B.toTwoVarFO
  | v, .allLe A => .all v.swap (.imp (.guard (.le v v.swap)) A.toTwoVarFO)
  | v, .exLe A => .ex v.swap (.and (.guard (.le v.swap v)) A.toTwoVarFO)
  | v, .exRel A => .ex v.swap (.and (.guard (.rel v v.swap)) A.toTwoVarFO)
  | v, .allRel A => .all v.swap (.imp (.guard (.rel v v.swap)) A.toTwoVarFO)

/-- Guarded formulas belong to the monadic two-variable guarded fragment. -/
theorem isMonadicTwoVarGuarded_toTwoVarFO {v : GFVar} (A : GuardedFormula v) :
    A.toTwoVarFO.IsMonadicTwoVarGuarded := by
  induction A with
  | @allLe w _ ih | @exRel w _ ih | @allRel w _ ih => exact ⟨w.ne_swap, ih⟩
  | @exLe w _ ih => exact ⟨w.swap_ne, ih⟩
  | _ => simp_all

/-- Every guarded $x$-formula $A_x \in \mathbf{GFo}_x$ belongs to the monadic two-variable guarded
fragment. -/
theorem isMonadicTwoVarGuarded_of_guardedXFormula (A : GuardedXFormula) :
    A.toTwoVarFO.IsMonadicTwoVarGuarded :=
  isMonadicTwoVarGuarded_toTwoVarFO A

/-- Every guarded $y$-formula $A_y \in \mathbf{GFo}_y$ belongs to the monadic two-variable guarded
fragment. -/
theorem isMonadicTwoVarGuarded_of_guardedYFormula (A : GuardedYFormula) :
    A.toTwoVarFO.IsMonadicTwoVarGuarded :=
  isMonadicTwoVarGuarded_toTwoVarFO A

/-! ### Section 11.2: Guarded Semantics, Translations $f_x, f_y$, Linear Size, and Correctness -/

/-- Satisfaction of a guarded formula $A \in \mathbf{GFo}_v$ in a model $M = (W, \le, R, V)$ with
respect to a pair $(s, t) \in W^2$, written $(W, \le, R, V) \models_v A [s, t]$. -/
@[simp] def SatisfiesGuarded (M : Model) (s t : M.toFrame.World) :
    {v : GFVar} → GuardedFormula v → Prop
  | .x, .var _ i => s ∈ M.valuation.val i
  | .y, .var _ i => t ∈ M.valuation.val i
  | _, .top _ => True
  | _, .bot _ => False
  | _, .neg A => ¬ SatisfiesGuarded M s t A
  | _, .or A B => SatisfiesGuarded M s t A ∨ SatisfiesGuarded M s t B
  | _, .and A B => SatisfiesGuarded M s t A ∧ SatisfiesGuarded M s t B
  | .x, .allLe A => ∀ u, M.toFrame.le s u → SatisfiesGuarded M s u A
  | .y, .allLe A => ∀ u, M.toFrame.le t u → SatisfiesGuarded M u t A
  | .x, .exLe A => ∃ u, M.toFrame.le u s ∧ SatisfiesGuarded M s u A
  | .y, .exLe A => ∃ u, M.toFrame.le u t ∧ SatisfiesGuarded M u t A
  | .x, .exRel A => ∃ u, M.toFrame.rel s u ∧ SatisfiesGuarded M s u A
  | .y, .exRel A => ∃ u, M.toFrame.rel t u ∧ SatisfiesGuarded M u t A
  | .x, .allRel A => ∀ u, M.toFrame.rel s u → SatisfiesGuarded M s u A
  | .y, .allRel A => ∀ u, M.toFrame.rel t u → SatisfiesGuarded M u t A

/-- Satisfaction $(W, \le, R, V) \models_x A_x [s, t]$ of a guarded $x$-formula $A_x$. -/
abbrev SatisfiesGuardedX (M : Model) (s t : M.toFrame.World) (A : GuardedXFormula) : Prop :=
  SatisfiesGuarded M s t A
/-- Satisfaction $(W, \le, R, V) \models_y A_y [s, t]$ of a guarded $y$-formula $A_y$. -/
abbrev SatisfiesGuardedY (M : Model) (s t : M.toFrame.World) (A : GuardedYFormula) : Prop :=
  SatisfiesGuarded M s t A

/-- Frame validity $(W, \le, R) \models_v A$ of a guarded formula $A \in \mathbf{GFo}_v$. -/
def FrameValidGuarded (F : Frame) {v : GFVar} (A : GuardedFormula v) : Prop :=
  ∀ (V : Valuation F) (s t : F.World), SatisfiesGuarded ⟨F, V⟩ s t A

/-- Frame validity $(W, \le, R) \models_x A_x$ of a guarded $x$-formula $A_x$. -/
abbrev FrameValidGuardedX (F : Frame) (A : GuardedXFormula) : Prop := FrameValidGuarded F A
/-- Frame validity $(W, \le, R) \models_y A_y$ of a guarded $y$-formula $A_y$. -/
abbrev FrameValidGuardedY (F : Frame) (A : GuardedYFormula) : Prop := FrameValidGuarded F A

/-- Class validity $\mathcal{C} \models_v A$ of a guarded formula $A \in \mathbf{GFo}_v$ on a
class $\mathcal{C}$ of frames. -/
def ClassValidGuarded (C : Set Frame) {v : GFVar} (A : GuardedFormula v) : Prop :=
  ∀ F ∈ C, FrameValidGuarded F A

/-- Class validity $\mathcal{C} \models_x A_x$ of a guarded $x$-formula $A_x$. -/
abbrev ClassValidGuardedX (C : Set Frame) (A : GuardedXFormula) : Prop := ClassValidGuarded C A
/-- Class validity $\mathcal{C} \models_y A_y$ of a guarded $y$-formula $A_y$. -/
abbrev ClassValidGuardedY (C : Set Frame) (A : GuardedYFormula) : Prop := ClassValidGuarded C A

mutual

/-- Translation $f_x : \mathbf{Fo} \to \mathbf{GFo}_x$ from modal formulas to guarded
$x$-formulas. -/
@[simp] def translateX : Formula → GuardedXFormula
  | .var i => .var .x i
  | .imp A B => .allLe (.or (.neg (translateY A)) (translateY B))
  | .coimp A B => .exLe (.and (.neg (translateY A)) (translateY B))
  | .top => .top .x
  | .bot => .bot .x
  | .or A B => .or (translateX A) (translateX B)
  | .and A B => .and (translateX A) (translateX B)
  | .dia A => .exLe (.exRel (translateX A))
  | .box A => .allLe (.allRel (translateX A))
  | .bdia A => .allLe (.exRel (translateX A))
  | .bbox A => .exLe (.allRel (translateX A))

/-- Translation $f_y : \mathbf{Fo} \to \mathbf{GFo}_y$ from modal formulas to guarded
$y$-formulas. -/
@[simp] def translateY : Formula → GuardedYFormula
  | .var i => .var .y i
  | .imp A B => .allLe (.or (.neg (translateX A)) (translateX B))
  | .coimp A B => .exLe (.and (.neg (translateX A)) (translateX B))
  | .top => .top .y
  | .bot => .bot .y
  | .or A B => .or (translateY A) (translateY B)
  | .and A B => .and (translateY A) (translateY B)
  | .dia A => .exLe (.exRel (translateY A))
  | .box A => .allLe (.allRel (translateY A))
  | .bdia A => .allLe (.exRel (translateY A))
  | .bbox A => .exLe (.allRel (translateY A))

end

/-- Joint linear size bound $\|f_x(A)\| \le 19 \|A\|$ and $\|f_y(A)\| \le 19 \|A\|$. -/
theorem length_translateX_and_translateY_le (A : Formula) :
    (translateX A).length ≤ 19 * A.length ∧ (translateY A).length ≤ 19 * A.length := by
  induction A with
  | var _ => change 4 ≤ 19 * 1 ∧ 4 ≤ 19 * 1; omega
  | top | bot => change 1 ≤ 19 * 1 ∧ 1 ≤ 19 * 1; omega
  | imp A B ihA ihB | coimp A B ihA ihB =>
    change (translateY A).length + 1 + (translateY B).length + 3 + 8 ≤
        19 * (A.length + B.length + 3) ∧
      (translateX A).length + 1 + (translateX B).length + 3 + 8 ≤
        19 * (A.length + B.length + 3)
    omega
  | or A B ihA ihB | and A B ihA ihB =>
    change (translateX A).length + (translateX B).length + 3 ≤
        19 * (A.length + B.length + 3) ∧
      (translateY A).length + (translateY B).length + 3 ≤
        19 * (A.length + B.length + 3)
    omega
  | dia A ihA | box A ihA | bdia A ihA | bbox A ihA =>
    change (translateX A).length + 11 + 8 ≤ 19 * (A.length + 1) ∧
      (translateY A).length + 11 + 8 ≤ 19 * (A.length + 1)
    omega

/-- For all $A \in \mathbf{Fo}$, $\|f_x(A)\| \le 19 \times \|A\|$. -/
theorem length_translateX_le (A : Formula) : (translateX A).length ≤ 19 * A.length :=
  (length_translateX_and_translateY_le A).1

/-- For all $A \in \mathbf{Fo}$, $\|f_y(A)\| \le 19 \times \|A\|$. -/
theorem length_translateY_le (A : Formula) : (translateY A).length ≤ 19 * A.length :=
  (length_translateX_and_translateY_le A).2

/-- Joint semantic correctness of $f_x$ and $f_y$: for every model $M$ and pair $(s, t) \in W^2$,
$M \models_x f_x(A) [s, t] \iff M, s \models A$ and
$M \models_y f_y(A) [s, t] \iff M, t \models A$. -/
theorem satisfiesGuarded_translateX_and_translateY_iff (M : Model) (A : Formula) :
    (∀ s t : M.toFrame.World, SatisfiesGuardedX M s t (translateX A) ↔ Satisfies M s A) ∧
    (∀ s t : M.toFrame.World, SatisfiesGuardedY M s t (translateY A) ↔ Satisfies M t A) := by
  induction A with
  | var _ | top | bot => exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  | imp B C ihB ihC =>
    refine ⟨fun s t ↦ ?_, fun s t ↦ ?_⟩
    · change (∀ u, M.toFrame.le s u →
          ¬ SatisfiesGuardedY M s u (translateY B) ∨ SatisfiesGuardedY M s u (translateY C)) ↔
        ∀ u, M.toFrame.le s u → ¬ Satisfies M u B ∨ Satisfies M u C
      simp only [ihB.2, ihC.2]
    · change (∀ u, M.toFrame.le t u →
          ¬ SatisfiesGuardedX M u t (translateX B) ∨ SatisfiesGuardedX M u t (translateX C)) ↔
        ∀ u, M.toFrame.le t u → ¬ Satisfies M u B ∨ Satisfies M u C
      simp only [ihB.1, ihC.1]
  | coimp B C ihB ihC =>
    refine ⟨fun s t ↦ ?_, fun s t ↦ ?_⟩
    · change (∃ u, M.toFrame.le u s ∧
          ¬ SatisfiesGuardedY M s u (translateY B) ∧ SatisfiesGuardedY M s u (translateY C)) ↔
        ∃ u, M.toFrame.le u s ∧ ¬ Satisfies M u B ∧ Satisfies M u C
      simp only [ihB.2, ihC.2]
    · change (∃ u, M.toFrame.le u t ∧
          ¬ SatisfiesGuardedX M u t (translateX B) ∧ SatisfiesGuardedX M u t (translateX C)) ↔
        ∃ u, M.toFrame.le u t ∧ ¬ Satisfies M u B ∧ Satisfies M u C
      simp only [ihB.1, ihC.1]
  | or B C ihB ihC =>
    exact ⟨fun s t ↦ by
        change SatisfiesGuardedX M s t (translateX B) ∨ SatisfiesGuardedX M s t (translateX C) ↔
          Satisfies M s B ∨ Satisfies M s C
        simp only [ihB.1, ihC.1],
      fun s t ↦ by
        change SatisfiesGuardedY M s t (translateY B) ∨ SatisfiesGuardedY M s t (translateY C) ↔
          Satisfies M t B ∨ Satisfies M t C
        simp only [ihB.2, ihC.2]⟩
  | and B C ihB ihC =>
    exact ⟨fun s t ↦ by
        change SatisfiesGuardedX M s t (translateX B) ∧ SatisfiesGuardedX M s t (translateX C) ↔
          Satisfies M s B ∧ Satisfies M s C
        simp only [ihB.1, ihC.1],
      fun s t ↦ by
        change SatisfiesGuardedY M s t (translateY B) ∧ SatisfiesGuardedY M s t (translateY C) ↔
          Satisfies M t B ∧ Satisfies M t C
        simp only [ihB.2, ihC.2]⟩
  | dia B ihB =>
    refine ⟨fun s t ↦ ?_, fun s t ↦ ?_⟩
    · change (∃ u, M.toFrame.le u s ∧ ∃ v, M.toFrame.rel u v ∧
          SatisfiesGuardedX M v u (translateX B)) ↔
        ∃ u, M.toFrame.le u s ∧ ∃ v, M.toFrame.rel u v ∧ Satisfies M v B
      simp only [ihB.1]
    · change (∃ u, M.toFrame.le u t ∧ ∃ v, M.toFrame.rel u v ∧
          SatisfiesGuardedY M u v (translateY B)) ↔
        ∃ u, M.toFrame.le u t ∧ ∃ v, M.toFrame.rel u v ∧ Satisfies M v B
      simp only [ihB.2]
  | box B ihB =>
    refine ⟨fun s t ↦ ?_, fun s t ↦ ?_⟩
    · change (∀ u, M.toFrame.le s u → ∀ v, M.toFrame.rel u v →
          SatisfiesGuardedX M v u (translateX B)) ↔
        ∀ u, M.toFrame.le s u → ∀ v, M.toFrame.rel u v → Satisfies M v B
      simp only [ihB.1]
    · change (∀ u, M.toFrame.le t u → ∀ v, M.toFrame.rel u v →
          SatisfiesGuardedY M u v (translateY B)) ↔
        ∀ u, M.toFrame.le t u → ∀ v, M.toFrame.rel u v → Satisfies M v B
      simp only [ihB.2]
  | bdia B ihB =>
    refine ⟨fun s t ↦ ?_, fun s t ↦ ?_⟩
    · change (∀ u, M.toFrame.le s u → ∃ v, M.toFrame.rel u v ∧
          SatisfiesGuardedX M v u (translateX B)) ↔
        ∀ u, M.toFrame.le s u → ∃ v, M.toFrame.rel u v ∧ Satisfies M v B
      simp only [ihB.1]
    · change (∀ u, M.toFrame.le t u → ∃ v, M.toFrame.rel u v ∧
          SatisfiesGuardedY M u v (translateY B)) ↔
        ∀ u, M.toFrame.le t u → ∃ v, M.toFrame.rel u v ∧ Satisfies M v B
      simp only [ihB.2]
  | bbox B ihB =>
    refine ⟨fun s t ↦ ?_, fun s t ↦ ?_⟩
    · change (∃ u, M.toFrame.le u s ∧ ∀ v, M.toFrame.rel u v →
          SatisfiesGuardedX M v u (translateX B)) ↔
        ∃ u, M.toFrame.le u s ∧ ∀ v, M.toFrame.rel u v → Satisfies M v B
      simp only [ihB.1]
    · change (∃ u, M.toFrame.le u t ∧ ∀ v, M.toFrame.rel u v →
          SatisfiesGuardedY M u v (translateY B)) ↔
        ∃ u, M.toFrame.le u t ∧ ∀ v, M.toFrame.rel u v → Satisfies M v B
      simp only [ihB.2]

/-- For every model $M$, formula $A \in \mathbf{Fo}$, and pair $(s, t) \in W^2$,
$M \models_x f_x(A) [s, t] \iff M, s \models A$. -/
@[simp] theorem satisfiesGuardedX_translateX_iff (M : Model) (A : Formula)
    (s t : M.toFrame.World) :
    SatisfiesGuardedX M s t (translateX A) ↔ Satisfies M s A :=
  (satisfiesGuarded_translateX_and_translateY_iff M A).1 s t

/-- For every model $M$, formula $A \in \mathbf{Fo}$, and pair $(s, t) \in W^2$,
$M \models_y f_y(A) [s, t] \iff M, t \models A$. -/
@[simp] theorem satisfiesGuardedY_translateY_iff (M : Model) (A : Formula)
    (s t : M.toFrame.World) :
    SatisfiesGuardedY M s t (translateY A) ↔ Satisfies M t A :=
  (satisfiesGuarded_translateX_and_translateY_iff M A).2 s t

/-- For every model $M$, formula $A \in \mathbf{Fo}$, and world $s \in W$, the following are
equivalent:
1) $(W, \le, R, V), s \models A$;
2) $\exists t \in W, (W, \le, R, V) \models_x f_x(A) [s, t]$;
3) $\forall t \in W, (W, \le, R, V) \models_x f_x(A) [s, t]$. -/
theorem satisfies_translateX_tfae (M : Model) (A : Formula) (s : M.toFrame.World) :
    [Satisfies M s A,
     ∃ t : M.toFrame.World, SatisfiesGuardedX M s t (translateX A),
     ∀ t : M.toFrame.World, SatisfiesGuardedX M s t (translateX A)].TFAE := by
  tfae_have 1 → 3 := fun hs t ↦ (satisfiesGuardedX_translateX_iff M A s t).mpr hs
  tfae_have 3 → 2 := fun hall ↦ let ⟨t₀⟩ := M.toFrame.nonempty; ⟨t₀, hall t₀⟩
  tfae_have 2 → 1 := fun ⟨t, ht⟩ ↦ (satisfiesGuardedX_translateX_iff M A s t).mp ht
  tfae_finish

/-- For every model $M$, formula $A \in \mathbf{Fo}$, and world $t \in W$, the following are
equivalent:
1) $(W, \le, R, V), t \models A$;
2) $\exists s \in W, (W, \le, R, V) \models_y f_y(A) [s, t]$;
3) $\forall s \in W, (W, \le, R, V) \models_y f_y(A) [s, t]$. -/
theorem satisfies_translateY_tfae (M : Model) (A : Formula) (t : M.toFrame.World) :
    [Satisfies M t A,
     ∃ s : M.toFrame.World, SatisfiesGuardedY M s t (translateY A),
     ∀ s : M.toFrame.World, SatisfiesGuardedY M s t (translateY A)].TFAE := by
  tfae_have 1 → 3 := fun ht s ↦ (satisfiesGuardedY_translateY_iff M A s t).mpr ht
  tfae_have 3 → 2 := fun hall ↦ let ⟨s₀⟩ := M.toFrame.nonempty; ⟨s₀, hall s₀⟩
  tfae_have 2 → 1 := fun ⟨s, hs⟩ ↦ (satisfiesGuardedY_translateY_iff M A s t).mp hs
  tfae_finish

/-- Positive frame validity of $(+, A)$ in $F$ is equivalent to guarded frame validity of
$f_x(A)$. -/
theorem frameValid_pos_iff_frameValidGuardedX (F : Frame) (A : Formula) :
    FrameValid F (.pos, A) ↔ FrameValidGuardedX F (translateX A) := by
  refine ⟨fun h V s t ↦ (satisfiesGuardedX_translateX_iff ⟨F, V⟩ A s t).mpr (h V s),
    fun h V s ↦ (satisfiesGuardedX_translateX_iff ⟨F, V⟩ A s s).mp (h V s s)⟩

/-- Negative frame validity of $(-, A)$ in $F$ is equivalent to guarded frame validity of
$\neg f_x(A)$. -/
theorem frameValid_neg_iff_frameValidGuardedX (F : Frame) (A : Formula) :
    FrameValid F (.neg, A) ↔ FrameValidGuardedX F (.neg (translateX A)) := by
  refine ⟨fun h V s t hs ↦ h V s ((satisfiesGuardedX_translateX_iff ⟨F, V⟩ A s t).mp hs),
    fun h V s hs ↦ h V s s ((satisfiesGuardedX_translateX_iff ⟨F, V⟩ A s s).mpr hs)⟩

/-! ### Section 11.3: Enhanced Subformula Filtration and Finite Model Property -/

/-- The finite set of subformulas of a formula $A \in \mathbf{Fo}$. -/
@[simp] def Formula.subformulas : Formula → Finset Formula
  | .var p => {.var p}
  | .top => {.top}
  | .bot => {.bot}
  | .imp A B => insert (.imp A B) (A.subformulas ∪ B.subformulas)
  | .coimp A B => insert (.coimp A B) (A.subformulas ∪ B.subformulas)
  | .or A B => insert (.or A B) (A.subformulas ∪ B.subformulas)
  | .and A B => insert (.and A B) (A.subformulas ∪ B.subformulas)
  | .dia A => insert (.dia A) A.subformulas
  | .box A => insert (.box A) A.subformulas
  | .bdia A => insert (.bdia A) A.subformulas
  | .bbox A => insert (.bbox A) A.subformulas

theorem Formula.self_mem_subformulas (A : Formula) : A ∈ A.subformulas := by
  cases A <;> simp

theorem Formula.subformulas_subset_of_mem {A B : Formula} (h : B ∈ A.subformulas) :
    B.subformulas ⊆ A.subformulas := by
  induction A with
  | var _ | top | bot =>
    simp only [Formula.subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | imp C D ihC ihD | coimp C D ihC ihD | or C D ihC ihD | and C D ihC ihD =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hC | hD
    · exact Finset.Subset.refl _
    · exact (ihC hC).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihD hD).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | dia C ihC | box C ihC | bdia C ihC | bbox C ihC =>
    simp only [Formula.subformulas, Finset.mem_insert] at h
    rcases h with rfl | hC
    · exact Finset.Subset.refl _
    · exact (ihC hC).trans (Finset.subset_insert _ _)

/-- A finite set $\Sigma$ of formulas is closed under subformulas if $A \in \Sigma$ implies
$A.\mathtt{subformulas} \subseteq \Sigma$. -/
def IsSubformulaClosed (S : Finset Formula) : Prop :=
  ∀ A ∈ S, A.subformulas ⊆ S

theorem Formula.isSubformulaClosed_subformulas (A : Formula) :
    IsSubformulaClosed A.subformulas :=
  fun _ hB ↦ Formula.subformulas_subset_of_mem hB

theorem IsSubformulaClosed.imp_left {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.imp B ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_left _ A.self_mem_subformulas))
theorem IsSubformulaClosed.imp_right {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.imp B ∈ S) : B ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_right _ B.self_mem_subformulas))
theorem IsSubformulaClosed.coimp_left {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.coimp B ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_left _ A.self_mem_subformulas))
theorem IsSubformulaClosed.coimp_right {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.coimp B ∈ S) : B ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_right _ B.self_mem_subformulas))
theorem IsSubformulaClosed.or_left {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.or B ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_left _ A.self_mem_subformulas))
theorem IsSubformulaClosed.or_right {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.or B ∈ S) : B ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_right _ B.self_mem_subformulas))
theorem IsSubformulaClosed.and_left {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.and B ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_left _ A.self_mem_subformulas))
theorem IsSubformulaClosed.and_right {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A B : Formula} (h : A.and B ∈ S) : B ∈ S :=
  hS _ h (Finset.mem_insert_of_mem (Finset.mem_union_right _ B.self_mem_subformulas))
theorem IsSubformulaClosed.dia {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A : Formula} (h : A.dia ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem A.self_mem_subformulas)
theorem IsSubformulaClosed.box {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A : Formula} (h : A.box ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem A.self_mem_subformulas)
theorem IsSubformulaClosed.bdia {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A : Formula} (h : A.bdia ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem A.self_mem_subformulas)
theorem IsSubformulaClosed.bbox {S : Finset Formula} (hS : IsSubformulaClosed S)
    {A : Formula} (h : A.bbox ∈ S) : A ∈ S :=
  hS _ h (Finset.mem_insert_of_mem A.self_mem_subformulas)

/-- The $\Sigma$-type $\tau_\Sigma(s) = \{B \in \Sigma \mid M, s \models B\}$ of a world $s$ in
model $M$. -/
noncomputable def sigmaType (M : Model) (S : Finset Formula) (s : M.toFrame.World) :
    Finset Formula :=
  have := Classical.propDecidable
  S.filter fun B ↦ Satisfies M s B

@[simp] theorem mem_sigmaType_iff (M : Model) (S : Finset Formula) (s : M.toFrame.World)
    (B : Formula) :
    B ∈ sigmaType M S s ↔ B ∈ S ∧ Satisfies M s B := by
  classical simp [sigmaType]

theorem sigmaType_mem_powerset (M : Model) (S : Finset Formula) (s : M.toFrame.World) :
    sigmaType M S s ∈ S.powerset := by
  classical simp [sigmaType, Finset.filter_subset]

theorem sigmaType_mono (M : Model) (S : Finset Formula) {s t : M.toFrame.World}
    (hst : M.toFrame.le s t) : sigmaType M S s ⊆ sigmaType M S t := by
  intro B hB
  rw [mem_sigmaType_iff] at hB ⊢
  exact ⟨hB.1, hB.2.mono hst⟩

theorem satisfies_of_sigmaType_subset {M : Model} {S : Finset Formula}
    {s t : M.toFrame.World} (hsub : sigmaType M S s ⊆ sigmaType M S t)
    {B : Formula} (hB : B ∈ S) (hs : Satisfies M s B) : Satisfies M t B :=
  ((mem_sigmaType_iff M S t B).mp (hsub ((mem_sigmaType_iff M S s B).mpr ⟨hB, hs⟩))).2

theorem satisfies_iff_of_sigmaType_eq {M : Model} {S : Finset Formula}
    {s t : M.toFrame.World} (heq : sigmaType M S s = sigmaType M S t)
    {B : Formula} (hB : B ∈ S) : Satisfies M s B ↔ Satisfies M t B :=
  ⟨satisfies_of_sigmaType_subset heq.subset hB,
   satisfies_of_sigmaType_subset heq.symm.subset hB⟩

/-- The $R$-successor $\Sigma$-type profile
$\rho_\Sigma(s) = \{\tau_\Sigma(u) \mid u \in W, s R u\}$ of a world $s$ in model $M$. -/
noncomputable def relTypeProfile (M : Model) (S : Finset Formula) (s : M.toFrame.World) :
    Finset (Finset Formula) :=
  have := Classical.propDecidable
  S.powerset.filter fun T ↦ ∃ u : M.toFrame.World, M.toFrame.rel s u ∧ sigmaType M S u = T

@[simp] theorem mem_relTypeProfile_iff (M : Model) (S : Finset Formula)
    (s u : M.toFrame.World) :
    sigmaType M S u ∈ relTypeProfile M S s ↔
      ∃ u' : M.toFrame.World, M.toFrame.rel s u' ∧ sigmaType M S u' = sigmaType M S u := by
  classical
  simp only [relTypeProfile, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro _
  exact Finset.filter_subset _ _

theorem relTypeProfile_mem_powerset (M : Model) (S : Finset Formula) (s : M.toFrame.World) :
    relTypeProfile M S s ∈ S.powerset.powerset := by
  classical simp [relTypeProfile, Finset.filter_subset]

/-- The enhanced profile $(\tau_\Sigma(s), \rho_\Sigma(s))$ of a world $s$ in $M$. -/
noncomputable def worldProfile (M : Model) (S : Finset Formula) (s : M.toFrame.World) :
    Finset Formula × Finset (Finset Formula) :=
  (sigmaType M S s, relTypeProfile M S s)

/-- The finite ambient space $\mathcal{P}(\Sigma) \times \mathcal{P}(\mathcal{P}(\Sigma))$ of
candidate world profiles. -/
def profileAmbientFinset (S : Finset Formula) :
    Finset (Finset Formula × Finset (Finset Formula)) :=
  S.powerset ×ˢ S.powerset.powerset

/-- The finite set of profiles realized by worlds of $M$. -/
noncomputable def realizedProfileFinset (M : Model) (S : Finset Formula) :
    Finset (Finset Formula × Finset (Finset Formula)) :=
  have := Classical.propDecidable
  (profileAmbientFinset S).filter fun P ↦ ∃ s : M.toFrame.World, worldProfile M S s = P

@[simp] theorem mem_realizedProfileFinset_iff (M : Model) (S : Finset Formula)
    (P : Finset Formula × Finset (Finset Formula)) :
    P ∈ realizedProfileFinset M S ↔ ∃ s : M.toFrame.World, worldProfile M S s = P := by
  classical
  simp only [realizedProfileFinset, profileAmbientFinset, Finset.mem_filter, Finset.mem_product,
    and_iff_right_iff_imp]
  rintro ⟨s, rfl⟩
  exact ⟨sigmaType_mem_powerset M S s, relTypeProfile_mem_powerset M S s⟩

/-- The finite world carrier $W_\Sigma$ of the enhanced filtration of $M$ through $\Sigma$. -/
abbrev FiltrationWorld (M : Model) (S : Finset Formula) : Type :=
  {P // P ∈ realizedProfileFinset M S}

/-- Quotient projection $\pi_\Sigma : W \to W_\Sigma$ sending $s$ to its realized profile. -/
noncomputable def toFiltrationWorld (M : Model) (S : Finset Formula) (s : M.toFrame.World) :
    FiltrationWorld M S :=
  ⟨worldProfile M S s, (mem_realizedProfileFinset_iff M S _).mpr ⟨s, rfl⟩⟩

noncomputable instance (M : Model) (S : Finset Formula) : Nonempty (FiltrationWorld M S) :=
  let ⟨s⟩ := M.toFrame.nonempty; ⟨toFiltrationWorld M S s⟩

/-- Upper bound $2^{|\Sigma| + 2^{|\Sigma|}}$ on the number of worlds in the enhanced filtration
through $\Sigma$. -/
def filtrationCardBound (S : Finset Formula) : ℕ :=
  2 ^ (S.card + 2 ^ S.card)

theorem filtrationCardBound_pos (S : Finset Formula) : 0 < filtrationCardBound S :=
  Nat.two_pow_pos _

theorem card_filtrationWorld_le (M : Model) (S : Finset Formula) :
    Fintype.card (FiltrationWorld M S) ≤ filtrationCardBound S := by
  classical
  rw [Fintype.card_coe]
  calc (realizedProfileFinset M S).card
      ≤ (profileAmbientFinset S).card := Finset.card_filter_le _ _
    _ = 2 ^ S.card * 2 ^ (2 ^ S.card) := by
        simp [profileAmbientFinset, Finset.card_product, Finset.card_powerset]
    _ = filtrationCardBound S := by rw [← Nat.pow_add, filtrationCardBound]

/-- The enhanced filtration frame $(W_\Sigma, \le_\Sigma, R_\Sigma)$ of $M$ through $\Sigma$. -/
noncomputable def filtrationFrame (M : Model) (S : Finset Formula) : Frame where
  World := FiltrationWorld M S
  nonempty := inferInstance
  le w₁ w₂ := w₁.1.1 ⊆ w₂.1.1
  rel w₁ w₂ := w₂.1.1 ∈ w₁.1.2
  le_refl _ := Finset.Subset.refl _
  le_trans h1 h2 := Finset.Subset.trans h1 h2

/-- The enhanced filtration valuation $V_\Sigma(p) = \{w \in W_\Sigma \mid p \in w.1.1\}$. -/
noncomputable def filtrationValuation (M : Model) (S : Finset Formula) :
    Valuation (filtrationFrame M S) where
  val p := {w | Formula.var p ∈ w.1.1}
  isLeClosed _ _ _ hw hle := hle hw

/-- The enhanced filtration model $M_\Sigma = (W_\Sigma, \le_\Sigma, R_\Sigma, V_\Sigma)$. -/
noncomputable def filtrationModel (M : Model) (S : Finset Formula) : Model :=
  ⟨filtrationFrame M S, filtrationValuation M S⟩

theorem toFiltrationWorld_le {M : Model} {S : Finset Formula} {s t : M.toFrame.World}
    (hst : M.toFrame.le s t) :
    (filtrationFrame M S).le (toFiltrationWorld M S s) (toFiltrationWorld M S t) :=
  sigmaType_mono M S hst

theorem toFiltrationWorld_rel {M : Model} {S : Finset Formula} {s u : M.toFrame.World}
    (hsu : M.toFrame.rel s u) :
    (filtrationFrame M S).rel (toFiltrationWorld M S s) (toFiltrationWorld M S u) :=
  (mem_relTypeProfile_iff M S s u).mpr ⟨u, hsu, rfl⟩

/-- Filtration Truth Lemma: for every subformula-closed finite set $\Sigma$, every formula
$B \in \Sigma$, and every world $s \in W$,
$M_\Sigma, \pi_\Sigma(s) \models B \iff M, s \models B$. -/
theorem satisfies_filtrationModel_iff (M : Model) {S : Finset Formula}
    (hS : IsSubformulaClosed S) {B : Formula} (hB : B ∈ S) (s : M.toFrame.World) :
    Satisfies (filtrationModel M S) (toFiltrationWorld M S s) B ↔ Satisfies M s B := by
  induction B generalizing s with
  | var p =>
    change Formula.var p ∈ sigmaType M S s ↔ Satisfies M s (.var p)
    rw [mem_sigmaType_iff]
    exact and_iff_right hB
  | top | bot => rfl
  | or C D ihC ihD =>
    exact or_congr (ihC (hS.or_left hB) s) (ihD (hS.or_right hB) s)
  | and C D ihC ihD =>
    exact and_congr (ihC (hS.and_left hB) s) (ihD (hS.and_right hB) s)
  | imp C D ihC ihD =>
    have hC := hS.imp_left hB; have hD := hS.imp_right hB
    refine ⟨fun h t hst ↦ ?_, fun h w hsw ↦ ?_⟩
    · rcases h (toFiltrationWorld M S t) (toFiltrationWorld_le hst) with hnC | hD'
      · exact Or.inl ((ihC hC t).not.mp hnC)
      · exact Or.inr ((ihD hD t).mp hD')
    · rcases w with ⟨_, hmem⟩
      rcases (mem_realizedProfileFinset_iff M S _).mp hmem with ⟨t, rfl⟩
      have ht : Satisfies M t (C.imp D) := satisfies_of_sigmaType_subset hsw hB h
      rcases ht t (M.toFrame.le_refl t) with hnC | hD'
      · exact Or.inl ((ihC hC t).not.mpr hnC)
      · exact Or.inr ((ihD hD t).mpr hD')
  | coimp C D ihC ihD =>
    have hC := hS.coimp_left hB; have hD := hS.coimp_right hB
    refine ⟨fun ⟨w, hws, hnC, hD'⟩ ↦ ?_, fun ⟨t, hts, hnC, hD'⟩ ↦
      ⟨toFiltrationWorld M S t, toFiltrationWorld_le hts,
        (ihC hC t).not.mpr hnC, (ihD hD t).mpr hD'⟩⟩
    rcases w with ⟨_, hmem⟩
    rcases (mem_realizedProfileFinset_iff M S _).mp hmem with ⟨t, rfl⟩
    have ht : Satisfies M t (C.coimp D) :=
      ⟨t, M.toFrame.le_refl t, (ihC hC t).not.mp hnC, (ihD hD t).mp hD'⟩
    exact satisfies_of_sigmaType_subset hws hB ht
  | dia C ihC =>
    have hC := hS.dia hB
    refine ⟨fun ⟨w₁, hw₁s, w₂, hw₁w₂, hw₂⟩ ↦ ?_, fun ⟨t, hts, u, htu, hu⟩ ↦
      ⟨toFiltrationWorld M S t, toFiltrationWorld_le hts,
        toFiltrationWorld M S u, toFiltrationWorld_rel htu, (ihC hC u).mpr hu⟩⟩
    rcases w₁ with ⟨_, hmem₁⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₁ with ⟨t, rfl⟩
    rcases w₂ with ⟨_, hmem₂⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₂ with ⟨u, rfl⟩
    rcases (mem_relTypeProfile_iff M S t u).mp hw₁w₂ with ⟨u', htu', heq⟩
    have hu' : Satisfies M u' C :=
      (satisfies_iff_of_sigmaType_eq heq hC).mpr ((ihC hC u).mp hw₂)
    have ht : Satisfies M t C.dia := ⟨t, M.toFrame.le_refl t, u', htu', hu'⟩
    exact satisfies_of_sigmaType_subset hw₁s hB ht
  | box C ihC =>
    have hC := hS.box hB
    refine ⟨fun h t hst u htu ↦ (ihC hC u).mp
      (h (toFiltrationWorld M S t) (toFiltrationWorld_le hst)
        (toFiltrationWorld M S u) (toFiltrationWorld_rel htu)),
      fun h w₁ hsw₁ w₂ hw₁w₂ ↦ ?_⟩
    rcases w₁ with ⟨_, hmem₁⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₁ with ⟨t, rfl⟩
    rcases w₂ with ⟨_, hmem₂⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₂ with ⟨u, rfl⟩
    have ht : Satisfies M t C.box := satisfies_of_sigmaType_subset hsw₁ hB h
    rcases (mem_relTypeProfile_iff M S t u).mp hw₁w₂ with ⟨u', htu', heq⟩
    have hu' : Satisfies M u' C := ht t (M.toFrame.le_refl t) u' htu'
    exact (ihC hC u).mpr ((satisfies_iff_of_sigmaType_eq heq hC).mp hu')
  | bdia C ihC =>
    have hC := hS.bdia hB
    refine ⟨fun h t hst ↦ ?_, fun h w₁ hsw₁ ↦ ?_⟩
    · rcases h (toFiltrationWorld M S t) (toFiltrationWorld_le hst) with ⟨w₂, htw₂, hw₂⟩
      rcases w₂ with ⟨_, hmem₂⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₂ with ⟨u, rfl⟩
      rcases (mem_relTypeProfile_iff M S t u).mp htw₂ with ⟨u', htu', heq⟩
      exact ⟨u', htu', (satisfies_iff_of_sigmaType_eq heq hC).mpr ((ihC hC u).mp hw₂)⟩
    · rcases w₁ with ⟨_, hmem₁⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₁ with ⟨t, rfl⟩
      have ht : Satisfies M t C.bdia := satisfies_of_sigmaType_subset hsw₁ hB h
      rcases ht t (M.toFrame.le_refl t) with ⟨u, htu, hu⟩
      exact ⟨toFiltrationWorld M S u, toFiltrationWorld_rel htu, (ihC hC u).mpr hu⟩
  | bbox C ihC =>
    have hC := hS.bbox hB
    refine ⟨fun ⟨w₁, hw₁s, hw₁⟩ ↦ ?_, fun ⟨t, hts, ht⟩ ↦
      ⟨toFiltrationWorld M S t, toFiltrationWorld_le hts, fun w₂ htw₂ ↦ ?_⟩⟩
    · rcases w₁ with ⟨_, hmem₁⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₁ with ⟨t, rfl⟩
      have ht : Satisfies M t C.bbox := ⟨t, M.toFrame.le_refl t, fun u htu ↦
        (ihC hC u).mp (hw₁ (toFiltrationWorld M S u) (toFiltrationWorld_rel htu))⟩
      exact satisfies_of_sigmaType_subset hw₁s hB ht
    · rcases w₂ with ⟨_, hmem₂⟩; rcases (mem_realizedProfileFinset_iff M S _).mp hmem₂ with ⟨u, rfl⟩
      rcases (mem_relTypeProfile_iff M S t u).mp htw₂ with ⟨u', htu', heq⟩
      exact (ihC hC u).mpr ((satisfies_iff_of_sigmaType_eq heq hC).mp (ht u' htu'))

/-- The enhanced filtration preserves seriality ($\mathcal{C}_{\mathbf{ser}}$). -/
theorem filtrationFrame_mem_C_ser {M : Model} (hser : M.toFrame ∈ C_ser) (S : Finset Formula) :
    filtrationFrame M S ∈ C_ser := by
  rintro ⟨_, hmem⟩
  rcases (mem_realizedProfileFinset_iff M S _).mp hmem with ⟨s, rfl⟩
  rcases hser s with ⟨u, hsu⟩
  exact ⟨toFiltrationWorld M S u, toFiltrationWorld_rel hsu⟩

/-- The enhanced filtration preserves reflexivity ($\mathcal{C}_{\mathbf{ref}}$). -/
theorem filtrationFrame_mem_C_ref {M : Model} (href : M.toFrame ∈ C_ref) (S : Finset Formula) :
    filtrationFrame M S ∈ C_ref := by
  rintro ⟨_, hmem⟩
  rcases (mem_realizedProfileFinset_iff M S _).mp hmem with ⟨s, rfl⟩
  exact toFiltrationWorld_rel (href s)

/-! ### Section 11.4: Finite Model Property on `Fin k` and Computable Decision Procedures -/

/-- Maximum propositional atom index occurring in a formula $A \in \mathbf{Fo}$ (or $0$ if none). -/
@[simp] def Formula.maxAtom : Formula → ℕ
  | .var p => p
  | .top | .bot => 0
  | .imp A B | .coimp A B | .or A B | .and A B => max A.maxAtom B.maxAtom
  | .dia A | .box A | .bdia A | .bbox A => A.maxAtom

/-- Two valuations that agree on all atoms $p \le N$ assign the same truth value to every formula
$A$ with $A.\mathtt{maxAtom} \le N$. -/
theorem satisfies_congr_valuation {F : Frame} {V₁ V₂ : Valuation F} {N : ℕ}
    (hV : ∀ p ≤ N, V₁.val p = V₂.val p) {A : Formula} (hA : A.maxAtom ≤ N)
    (s : F.World) :
    Satisfies ⟨F, V₁⟩ s A ↔ Satisfies ⟨F, V₂⟩ s A := by
  induction A generalizing s with
  | var p =>
    change s ∈ V₁.val p ↔ s ∈ V₂.val p
    rw [hV p hA]
  | top | bot => rfl
  | imp B C ihB ihC =>
    have hB : B.maxAtom ≤ N := le_trans (le_max_left _ _) hA
    have hC : C.maxAtom ≤ N := le_trans (le_max_right _ _) hA
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      or_congr (not_congr (ihB hB t)) (ihC hC t)
  | coimp B C ihB ihC =>
    have hB : B.maxAtom ≤ N := le_trans (le_max_left _ _) hA
    have hC : C.maxAtom ≤ N := le_trans (le_max_right _ _) hA
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      and_congr (not_congr (ihB hB t)) (ihC hC t)
  | or B C ihB ihC =>
    exact or_congr (ihB (le_trans (le_max_left _ _) hA) s)
      (ihC (le_trans (le_max_right _ _) hA) s)
  | and B C ihB ihC =>
    exact and_congr (ihB (le_trans (le_max_left _ _) hA) s)
      (ihC (le_trans (le_max_right _ _) hA) s)
  | dia B ihB =>
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      exists_congr fun u ↦ and_congr_right fun _ ↦ ihB hA u
  | box B ihB =>
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      forall_congr' fun u ↦ imp_congr_right fun _ ↦ ihB hA u
  | bdia B ihB =>
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      exists_congr fun u ↦ and_congr_right fun _ ↦ ihB hA u
  | bbox B ihB =>
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      forall_congr' fun u ↦ imp_congr_right fun _ ↦ ihB hA u

/-- On any finite model with decidable relations and valuation, formula satisfaction is
computably decidable. -/
def decidableSatisfies (M : Model) [Fintype M.toFrame.World]
    [DecidableRel M.toFrame.le] [DecidableRel M.toFrame.rel]
    [∀ p, DecidablePred (· ∈ M.valuation.val p)]
    (s : M.toFrame.World) (A : Formula) : Decidable (Satisfies M s A) :=
  match A with
  | .var p => inferInstanceAs (Decidable (s ∈ M.valuation.val p))
  | .top => isTrue trivial
  | .bot => isFalse id
  | .imp B C => by
    have := fun t ↦ decidableSatisfies M t B; have := fun t ↦ decidableSatisfies M t C
    exact inferInstanceAs (Decidable (∀ t, M.toFrame.le s t → ¬ Satisfies M t B ∨ Satisfies M t C))
  | .coimp B C => by
    have := fun t ↦ decidableSatisfies M t B; have := fun t ↦ decidableSatisfies M t C
    exact inferInstanceAs
      (Decidable (∃ t, M.toFrame.le t s ∧ ¬ Satisfies M t B ∧ Satisfies M t C))
  | .or B C => by
    have := decidableSatisfies M s B; have := decidableSatisfies M s C
    exact inferInstanceAs (Decidable (Satisfies M s B ∨ Satisfies M s C))
  | .and B C => by
    have := decidableSatisfies M s B; have := decidableSatisfies M s C
    exact inferInstanceAs (Decidable (Satisfies M s B ∧ Satisfies M s C))
  | .dia B => by
    have := fun u ↦ decidableSatisfies M u B
    exact inferInstanceAs
      (Decidable (∃ t, M.toFrame.le t s ∧ ∃ u, M.toFrame.rel t u ∧ Satisfies M u B))
  | .box B => by
    have := fun u ↦ decidableSatisfies M u B
    exact inferInstanceAs
      (Decidable (∀ t, M.toFrame.le s t → ∀ u, M.toFrame.rel t u → Satisfies M u B))
  | .bdia B => by
    have := fun u ↦ decidableSatisfies M u B
    exact inferInstanceAs
      (Decidable (∀ t, M.toFrame.le s t → ∃ u, M.toFrame.rel t u ∧ Satisfies M u B))
  | .bbox B => by
    have := fun u ↦ decidableSatisfies M u B
    exact inferInstanceAs
      (Decidable (∃ t, M.toFrame.le t s ∧ ∀ u, M.toFrame.rel t u → Satisfies M u B))

/-- On any finite model with decidable relations and valuation, signed formula validity at a world
is computably decidable. -/
def decidableSatisfiesSigned (M : Model) [Fintype M.toFrame.World]
    [DecidableRel M.toFrame.le] [DecidableRel M.toFrame.rel]
    [∀ p, DecidablePred (· ∈ M.valuation.val p)]
    (s : M.toFrame.World) (φ : SignedFormula) : Decidable (SatisfiesSigned M s φ) :=
  match φ with
  | (.pos, A) => decidableSatisfies M s A
  | (.neg, A) => @instDecidableNot _ (decidableSatisfies M s A)

/-- On any finite model with decidable relations and valuation, model validity of a signed formula
is computably decidable. -/
def decidableModelValid (M : Model) [Fintype M.toFrame.World]
    [DecidableRel M.toFrame.le] [DecidableRel M.toFrame.rel]
    [∀ p, DecidablePred (· ∈ M.valuation.val p)]
    (φ : SignedFormula) : Decidable (ModelValid M φ) := by
  have := fun s ↦ decidableSatisfiesSigned M s φ
  exact inferInstanceAs (Decidable (∀ s : M.toFrame.World, SatisfiesSigned M s φ))

/-- Boolean preorder predicate on `Fin (k + 1)`. -/
def IsBoolPreorder {k : ℕ} (le : Fin (k + 1) → Fin (k + 1) → Bool) : Prop :=
  (∀ s, le s s = true) ∧ (∀ s t u, le s t = true → le t u = true → le s u = true)

instance {k : ℕ} (le : Fin (k + 1) → Fin (k + 1) → Bool) : Decidable (IsBoolPreorder le) :=
  inferInstanceAs
    (Decidable ((∀ s, le s s = true) ∧ (∀ s t u, le s t = true → le t u = true → le s u = true)))

/-- Boolean $\le$-closure predicate for a finite valuation on `Fin (N + 1)` over `Fin (k + 1)`. -/
def IsBoolLeClosed {k N : ℕ} (le : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool) : Prop :=
  ∀ p s t, val p s = true → le s t = true → val p t = true

instance {k N : ℕ} (le : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool) : Decidable (IsBoolLeClosed le val) :=
  inferInstanceAs (Decidable (∀ p s t, val p s = true → le s t = true → val p t = true))

/-- Boolean seriality predicate on `Fin (k + 1)`. -/
def IsBoolSerial {k : ℕ} (rel : Fin (k + 1) → Fin (k + 1) → Bool) : Prop :=
  ∀ s, ∃ t, rel s t = true

instance {k : ℕ} (rel : Fin (k + 1) → Fin (k + 1) → Bool) : Decidable (IsBoolSerial rel) :=
  inferInstanceAs (Decidable (∀ s, ∃ t, rel s t = true))

/-- Boolean reflexivity predicate on `Fin (k + 1)`. -/
def IsBoolReflexive {k : ℕ} (rel : Fin (k + 1) → Fin (k + 1) → Bool) : Prop :=
  ∀ s, rel s s = true

instance {k : ℕ} (rel : Fin (k + 1) → Fin (k + 1) → Bool) : Decidable (IsBoolReflexive rel) :=
  inferInstanceAs (Decidable (∀ s, rel s s = true))

/-- Relational frame on `Fin (k + 1)` induced by boolean matrices `(le, rel)`. -/
def boolFrame {k : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) : Frame where
  World := Fin (k + 1)
  nonempty := ⟨0⟩
  le s t := le s t = true
  rel s t := rel s t = true
  le_refl := hpre.1
  le_trans h1 h2 := hpre.2 _ _ _ h1 h2

/-- Valuation on `boolFrame le rel hpre` induced by a boolean assignment on `Fin (N + 1)`. -/
def boolValuation {k N : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val) :
    Valuation (boolFrame le rel hpre) where
  val p := {s | ∃ h : p ≤ N, val ⟨p, Nat.lt_succ_of_le h⟩ s = true}
  isLeClosed := fun _ s t ⟨h, hs⟩ hst ↦ ⟨h, hcl ⟨_, Nat.lt_succ_of_le h⟩ s t hs hst⟩

/-- Finite model on `Fin (k + 1)` induced by boolean data `(le, rel, val)`. -/
def boolModel {k N : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val) : Model :=
  ⟨boolFrame le rel hpre, boolValuation le rel val hpre hcl⟩

instance {k N : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val) :
    Fintype (boolModel le rel val hpre hcl).toFrame.World :=
  inferInstanceAs (Fintype (Fin (k + 1)))

instance {k N : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val) :
    DecidableRel (boolModel le rel val hpre hcl).toFrame.le :=
  fun s t ↦ inferInstanceAs (Decidable (le s t = true))

instance {k N : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val) :
    DecidableRel (boolModel le rel val hpre hcl).toFrame.rel :=
  fun s t ↦ inferInstanceAs (Decidable (rel s t = true))

instance {k N : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val) (p : Atom) :
    DecidablePred (· ∈ (boolModel le rel val hpre hcl).valuation.val p) :=
  fun s ↦ inferInstanceAs (Decidable (∃ h : p ≤ N, val ⟨p, Nat.lt_succ_of_le h⟩ s = true))

instance {k N : ℕ} (le rel : Fin (k + 1) → Fin (k + 1) → Bool)
    (val : Fin (N + 1) → Fin (k + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val) (φ : SignedFormula) :
    Decidable (ModelValid (boolModel le rel val hpre hcl) φ) :=
  decidableModelValid (boolModel le rel val hpre hcl) φ

theorem boolFrame_mem_C_ser {k : ℕ} {le rel : Fin (k + 1) → Fin (k + 1) → Bool}
    {hpre : IsBoolPreorder le} (hser : IsBoolSerial rel) :
    boolFrame le rel hpre ∈ C_ser :=
  hser

theorem boolFrame_mem_C_ref {k : ℕ} {le rel : Fin (k + 1) → Fin (k + 1) → Bool}
    {hpre : IsBoolPreorder le} (href : IsBoolReflexive rel) :
    boolFrame le rel hpre ∈ C_ref :=
  href

/-- If a `boolModel` is induced by a type equivalence `e : M.toFrame.World ≃ Fin (k + 1)` with atom
cutoff $N$, then it agrees with $M$ on every formula $A$ with $A.\mathtt{maxAtom} \le N$. -/
theorem satisfies_boolModel_equiv_iff {M : Model} {k N : ℕ}
    (e : M.toFrame.World ≃ Fin (k + 1))
    {le rel : Fin (k + 1) → Fin (k + 1) → Bool}
    {val : Fin (N + 1) → Fin (k + 1) → Bool}
    {hpre : IsBoolPreorder le} {hcl : IsBoolLeClosed le val}
    (hle : ∀ x y, le x y = true ↔ M.toFrame.le (e.symm x) (e.symm y))
    (hrel : ∀ x y, rel x y = true ↔ M.toFrame.rel (e.symm x) (e.symm y))
    (hval : ∀ (p : Fin (N + 1)) x, val p x = true ↔ e.symm x ∈ M.valuation.val p.1)
    {A : Formula} (hA : A.maxAtom ≤ N) (s : M.toFrame.World) :
    Satisfies (boolModel le rel val hpre hcl) (e s) A ↔ Satisfies M s A := by
  induction A generalizing s with
  | var p =>
    have hp : p ≤ N := hA
    change (∃ h : p ≤ N, val ⟨p, Nat.lt_succ_of_le h⟩ (e s) = true) ↔ s ∈ M.valuation.val p
    exact ⟨fun ⟨h, hx⟩ ↦ by simpa using (hval ⟨p, Nat.lt_succ_of_le h⟩ (e s)).mp hx,
      fun hs ↦ ⟨hp, (hval ⟨p, Nat.lt_succ_of_le hp⟩ (e s)).mpr (by simpa using hs)⟩⟩
  | top | bot => rfl
  | imp B C ihB ihC =>
    have hB : B.maxAtom ≤ N := le_trans (le_max_left _ _) hA
    have hC : C.maxAtom ≤ N := le_trans (le_max_right _ _) hA
    refine ⟨fun h t hst ↦ ?_, fun h x hsx ↦ ?_⟩
    · have hst' : le (e s) (e t) = true := (hle (e s) (e t)).mpr (by simpa using hst)
      rcases h (e t) hst' with hnB | hC'
      · exact Or.inl ((ihB hB t).not.mp hnB)
      · exact Or.inr ((ihC hC t).mp hC')
    · obtain ⟨t, rfl⟩ := e.surjective x
      have hst : M.toFrame.le s t := by simpa using (hle (e s) (e t)).mp hsx
      rcases h t hst with hnB | hC'
      · exact Or.inl ((ihB hB t).not.mpr hnB)
      · exact Or.inr ((ihC hC t).mpr hC')
  | coimp B C ihB ihC =>
    have hB : B.maxAtom ≤ N := le_trans (le_max_left _ _) hA
    have hC : C.maxAtom ≤ N := le_trans (le_max_right _ _) hA
    refine ⟨fun ⟨x, hxs, hnB, hC'⟩ ↦ ?_, fun ⟨t, hts, hnB, hC'⟩ ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := e.surjective x
      have hts : M.toFrame.le t s := by simpa using (hle (e t) (e s)).mp hxs
      exact ⟨t, hts, (ihB hB t).not.mp hnB, (ihC hC t).mp hC'⟩
    · have hts' : le (e t) (e s) = true := (hle (e t) (e s)).mpr (by simpa using hts)
      exact ⟨e t, hts', (ihB hB t).not.mpr hnB, (ihC hC t).mpr hC'⟩
  | or B C ihB ihC =>
    exact or_congr (ihB (le_trans (le_max_left _ _) hA) s)
      (ihC (le_trans (le_max_right _ _) hA) s)
  | and B C ihB ihC =>
    exact and_congr (ihB (le_trans (le_max_left _ _) hA) s)
      (ihC (le_trans (le_max_right _ _) hA) s)
  | dia B ihB =>
    refine ⟨fun ⟨x, hxs, y, hxy, hy⟩ ↦ ?_, fun ⟨t, hts, u, htu, hu⟩ ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := e.surjective x; obtain ⟨u, rfl⟩ := e.surjective y
      have hts : M.toFrame.le t s := by simpa using (hle (e t) (e s)).mp hxs
      have htu : M.toFrame.rel t u := by simpa using (hrel (e t) (e u)).mp hxy
      exact ⟨t, hts, u, htu, (ihB hA u).mp hy⟩
    · have hts' : le (e t) (e s) = true := (hle (e t) (e s)).mpr (by simpa using hts)
      have htu' : rel (e t) (e u) = true := (hrel (e t) (e u)).mpr (by simpa using htu)
      exact ⟨e t, hts', e u, htu', (ihB hA u).mpr hu⟩
  | box B ihB =>
    refine ⟨fun h t hst u htu ↦ ?_, fun h x hsx y hxy ↦ ?_⟩
    · have hst' : le (e s) (e t) = true := (hle (e s) (e t)).mpr (by simpa using hst)
      have htu' : rel (e t) (e u) = true := (hrel (e t) (e u)).mpr (by simpa using htu)
      exact (ihB hA u).mp (h (e t) hst' (e u) htu')
    · obtain ⟨t, rfl⟩ := e.surjective x; obtain ⟨u, rfl⟩ := e.surjective y
      have hst : M.toFrame.le s t := by simpa using (hle (e s) (e t)).mp hsx
      have htu : M.toFrame.rel t u := by simpa using (hrel (e t) (e u)).mp hxy
      exact (ihB hA u).mpr (h t hst u htu)
  | bdia B ihB =>
    refine ⟨fun h t hst ↦ ?_, fun h x hsx ↦ ?_⟩
    · have hst' : le (e s) (e t) = true := (hle (e s) (e t)).mpr (by simpa using hst)
      rcases h (e t) hst' with ⟨y, hty, hy⟩
      obtain ⟨u, rfl⟩ := e.surjective y
      have htu : M.toFrame.rel t u := by simpa using (hrel (e t) (e u)).mp hty
      exact ⟨u, htu, (ihB hA u).mp hy⟩
    · obtain ⟨t, rfl⟩ := e.surjective x
      have hst : M.toFrame.le s t := by simpa using (hle (e s) (e t)).mp hsx
      rcases h t hst with ⟨u, htu, hu⟩
      have htu' : rel (e t) (e u) = true := (hrel (e t) (e u)).mpr (by simpa using htu)
      exact ⟨e u, htu', (ihB hA u).mpr hu⟩
  | bbox B ihB =>
    refine ⟨fun ⟨x, hxs, hx⟩ ↦ ?_, fun ⟨t, hts, ht⟩ ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := e.surjective x
      have hts : M.toFrame.le t s := by simpa using (hle (e t) (e s)).mp hxs
      refine ⟨t, hts, fun u htu ↦ ?_⟩
      have htu' : rel (e t) (e u) = true := (hrel (e t) (e u)).mpr (by simpa using htu)
      exact (ihB hA u).mp (hx (e u) htu')
    · have hts' : le (e t) (e s) = true := (hle (e t) (e s)).mpr (by simpa using hts)
      refine ⟨e t, hts', fun y hty ↦ ?_⟩
      obtain ⟨u, rfl⟩ := e.surjective y
      have htu : M.toFrame.rel t u := by simpa using (hrel (e t) (e u)).mp hty
      exact (ihB hA u).mpr (ht u htu)

/-- Every model $M$ and signed formula $\varphi$ admits a bounded boolean model on
`Fin (m.1 + 1)` (with $m < 2^{|\Sigma| + 2^{|\Sigma|}}$ for
$\Sigma = \varphi.2.\mathtt{subformulas}$) that preserves seriality, reflexivity, and refutation of
$\varphi$. -/
theorem exists_boolModel_of_model (M : Model) (φ : SignedFormula) :
    ∃ (m : Fin (filtrationCardBound φ.2.subformulas))
      (le rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool)
      (val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool)
      (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val),
      (M.toFrame ∈ C_ser → IsBoolSerial rel) ∧
      (M.toFrame ∈ C_ref → IsBoolReflexive rel) ∧
      (ModelValid (boolModel le rel val hpre hcl) φ → ModelValid M φ) := by
  classical
  let S := φ.2.subformulas
  let MS := filtrationModel M S
  have hpos : 0 < Fintype.card (FiltrationWorld M S) := Fintype.card_pos
  have hle : Fintype.card (FiltrationWorld M S) ≤ filtrationCardBound S :=
    card_filtrationWorld_le M S
  let m : Fin (filtrationCardBound S) :=
    ⟨Fintype.card (FiltrationWorld M S) - 1, by omega⟩
  have hcard : Fintype.card (FiltrationWorld M S) = m.1 + 1 := by
    change Fintype.card (FiltrationWorld M S) = Fintype.card (FiltrationWorld M S) - 1 + 1
    omega
  let e : FiltrationWorld M S ≃ Fin (m.1 + 1) :=
    (Fintype.equivFin (FiltrationWorld M S)).trans (Equiv.cast (congrArg Fin hcard))
  let le : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool :=
    fun x y ↦ decide (MS.toFrame.le (e.symm x) (e.symm y))
  let rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool :=
    fun x y ↦ decide (MS.toFrame.rel (e.symm x) (e.symm y))
  let val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool :=
    fun p x ↦ decide (e.symm x ∈ MS.valuation.val p.1)
  have hpre : IsBoolPreorder le :=
    ⟨fun x ↦ decide_eq_true (MS.toFrame.le_refl (e.symm x)),
     fun x y z h1 h2 ↦ decide_eq_true
       (MS.toFrame.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))⟩
  have hcl : IsBoolLeClosed le val :=
    fun p x y hx hxy ↦ decide_eq_true
      (MS.valuation.isLeClosed p.1 (of_decide_eq_true hx) (of_decide_eq_true hxy))
  refine ⟨m, le, rel, val, hpre, hcl, ?_, ?_, ?_⟩
  · intro hser x
    rcases filtrationFrame_mem_C_ser hser S (e.symm x) with ⟨w, hw⟩
    have hew : e.symm (e w) = w := e.symm_apply_apply w
    exact ⟨e w, decide_eq_true (hew.symm ▸ hw)⟩
  · intro href x
    exact decide_eq_true (filtrationFrame_mem_C_ref href S (e.symm x))
  · intro hvalid s
    have hsat : Satisfies (boolModel le rel val hpre hcl) (e (toFiltrationWorld M S s)) φ.2 ↔
        Satisfies M s φ.2 := by
      have hbm := satisfies_boolModel_equiv_iff (M := MS) e (hpre := hpre) (hcl := hcl)
        (hle := fun _ _ ↦ decide_eq_true_iff) (hrel := fun _ _ ↦ decide_eq_true_iff)
        (hval := fun _ _ ↦ decide_eq_true_iff) (le_refl φ.2.maxAtom)
        (toFiltrationWorld M S s)
      have hfil := satisfies_filtrationModel_iff M φ.2.isSubformulaClosed_subformulas
        φ.2.self_mem_subformulas s
      exact hbm.trans hfil
    have h1 := hvalid (e (toFiltrationWorld M S s))
    rcases φ with ⟨pos | neg, A⟩
    · exact hsat.mp h1
    · exact hsat.not.mp h1

/-- Finite model property predicate for $\mathcal{C}_{\mathbf{all}}$: validity of $\varphi$ in all
boolean models of size at most $2^{|\Sigma| + 2^{|\Sigma|}}$. -/
def FiniteModelValidAll (φ : SignedFormula) : Prop :=
  ∀ (m : Fin (filtrationCardBound φ.2.subformulas))
    (le rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool)
    (val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val),
    ModelValid (boolModel le rel val hpre hcl) φ

instance (φ : SignedFormula) : Decidable (FiniteModelValidAll φ) :=
  inferInstanceAs (Decidable
    (∀ (m : Fin (filtrationCardBound φ.2.subformulas))
      (le rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool)
      (val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool)
      (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val),
      ModelValid (boolModel le rel val hpre hcl) φ))

/-- Finite model property predicate for $\mathcal{C}_{\mathbf{ser}}$: validity of $\varphi$ in all
serial boolean models of size at most $2^{|\Sigma| + 2^{|\Sigma|}}$. -/
def FiniteModelValidSer (φ : SignedFormula) : Prop :=
  ∀ (m : Fin (filtrationCardBound φ.2.subformulas))
    (le rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool)
    (val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val),
    IsBoolSerial rel → ModelValid (boolModel le rel val hpre hcl) φ

instance (φ : SignedFormula) : Decidable (FiniteModelValidSer φ) :=
  inferInstanceAs (Decidable
    (∀ (m : Fin (filtrationCardBound φ.2.subformulas))
      (le rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool)
      (val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool)
      (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val),
      IsBoolSerial rel → ModelValid (boolModel le rel val hpre hcl) φ))

/-- Finite model property predicate for $\mathcal{C}_{\mathbf{ref}}$: validity of $\varphi$ in all
reflexive boolean models of size at most $2^{|\Sigma| + 2^{|\Sigma|}}$. -/
def FiniteModelValidRef (φ : SignedFormula) : Prop :=
  ∀ (m : Fin (filtrationCardBound φ.2.subformulas))
    (le rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool)
    (val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool)
    (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val),
    IsBoolReflexive rel → ModelValid (boolModel le rel val hpre hcl) φ

instance (φ : SignedFormula) : Decidable (FiniteModelValidRef φ) :=
  inferInstanceAs (Decidable
    (∀ (m : Fin (filtrationCardBound φ.2.subformulas))
      (le rel : Fin (m.1 + 1) → Fin (m.1 + 1) → Bool)
      (val : Fin (φ.2.maxAtom + 1) → Fin (m.1 + 1) → Bool)
      (hpre : IsBoolPreorder le) (hcl : IsBoolLeClosed le val),
      IsBoolReflexive rel → ModelValid (boolModel le rel val hpre hcl) φ))

/-- Finite Model Property for $\mathcal{C}_{\mathbf{all}}$. -/
theorem classValid_C_all_iff_finiteModelValidAll (φ : SignedFormula) :
    ClassValid C_all φ ↔ FiniteModelValidAll φ := by
  refine ⟨fun h _ le rel val hpre hcl ↦ h (boolFrame le rel hpre) (Set.mem_univ _)
    (boolValuation le rel val hpre hcl), fun hfmp F _ V ↦ ?_⟩
  rcases exists_boolModel_of_model ⟨F, V⟩ φ with ⟨m, le, rel, val, hpre, hcl, _, _, himp⟩
  exact himp (hfmp m le rel val hpre hcl)

/-- Finite Model Property for $\mathcal{C}_{\mathbf{ser}}$. -/
theorem classValid_C_ser_iff_finiteModelValidSer (φ : SignedFormula) :
    ClassValid C_ser φ ↔ FiniteModelValidSer φ := by
  refine ⟨fun h _ le rel val hpre hcl hser ↦ h (boolFrame le rel hpre)
    (boolFrame_mem_C_ser hser) (boolValuation le rel val hpre hcl), fun hfmp F hF V ↦ ?_⟩
  rcases exists_boolModel_of_model ⟨F, V⟩ φ with ⟨m, le, rel, val, hpre, hcl, hser, _, himp⟩
  exact himp (hfmp m le rel val hpre hcl (hser hF))

/-- Finite Model Property for $\mathcal{C}_{\mathbf{ref}}$. -/
theorem classValid_C_ref_iff_finiteModelValidRef (φ : SignedFormula) :
    ClassValid C_ref φ ↔ FiniteModelValidRef φ := by
  refine ⟨fun h _ le rel val hpre hcl href ↦ h (boolFrame le rel hpre)
    (boolFrame_mem_C_ref href) (boolValuation le rel val hpre hcl), fun hfmp F hF V ↦ ?_⟩
  rcases exists_boolModel_of_model ⟨F, V⟩ φ with ⟨m, le, rel, val, hpre, hcl, _, href, himp⟩
  exact himp (hfmp m le rel val hpre hcl (href hF))

/-- Computable decision procedure for validity over $\mathcal{C}_{\mathbf{all}}$. -/
instance decidablePred_classValid_C_all : DecidablePred (ClassValid C_all) :=
  fun φ ↦ decidable_of_iff (FiniteModelValidAll φ) (classValid_C_all_iff_finiteModelValidAll φ).symm

/-- Computable decision procedure for validity over $\mathcal{C}_{\mathbf{ser}}$. -/
instance decidablePred_classValid_C_ser : DecidablePred (ClassValid C_ser) :=
  fun φ ↦ decidable_of_iff (FiniteModelValidSer φ) (classValid_C_ser_iff_finiteModelValidSer φ).symm

/-- Computable decision procedure for validity over $\mathcal{C}_{\mathbf{ref}}$. -/
instance decidablePred_classValid_C_ref : DecidablePred (ClassValid C_ref) :=
  fun φ ↦ decidable_of_iff (FiniteModelValidRef φ) (classValid_C_ref_iff_finiteModelValidRef φ).symm

/-- Computable decision procedure for membership in $\mathtt{Log}(\mathcal{C}_{\mathbf{all}})$. -/
instance decidablePred_mem_logicOfClass_C_all : DecidablePred (· ∈ logicOfClass C_all) :=
  decidablePred_classValid_C_all

/-- Computable decision procedure for membership in $\mathtt{Log}(\mathcal{C}_{\mathbf{ser}})$. -/
instance decidablePred_mem_logicOfClass_C_ser : DecidablePred (· ∈ logicOfClass C_ser) :=
  decidablePred_classValid_C_ser

/-- Computable decision procedure for membership in $\mathtt{Log}(\mathcal{C}_{\mathbf{ref}})$. -/
instance decidablePred_mem_logicOfClass_C_ref : DecidablePred (· ∈ logicOfClass C_ref) :=
  decidablePred_classValid_C_ref

/-- Any logic $L$ complete with respect to $\mathcal{C}_{\mathbf{all}}$ has a computable membership
decision procedure. -/
@[instance_reducible] def decidablePred_mem_of_eq_logicOfClass_C_all {L : Set SignedFormula}
    (hL : L = logicOfClass C_all) : DecidablePred (· ∈ L) :=
  fun φ ↦ decidable_of_iff (φ ∈ logicOfClass C_all) (by rw [hL])

/-- Any logic $L$ complete with respect to $\mathcal{C}_{\mathbf{ser}}$ has a computable membership
decision procedure. -/
@[instance_reducible] def decidablePred_mem_of_eq_logicOfClass_C_ser {L : Set SignedFormula}
    (hL : L = logicOfClass C_ser) : DecidablePred (· ∈ L) :=
  fun φ ↦ decidable_of_iff (φ ∈ logicOfClass C_ser) (by rw [hL])

/-- Any logic $L$ complete with respect to $\mathcal{C}_{\mathbf{ref}}$ has a computable membership
decision procedure. -/
@[instance_reducible] def decidablePred_mem_of_eq_logicOfClass_C_ref {L : Set SignedFormula}
    (hL : L = logicOfClass C_ref) : DecidablePred (· ∈ L) :=
  fun φ ↦ decidable_of_iff (φ ∈ logicOfClass C_ref) (by rw [hL])

/-- The membership problem in $\mathbf{L}_{\min}$ is computably decidable. -/
instance decidablePred_mem_L_min : DecidablePred (· ∈ L_min) :=
  decidablePred_mem_of_eq_logicOfClass_C_all L_min_eq_logicOfClass_C_all

/-- The membership problem in $\mathbf{L}_{\min} \odot (+, \blacklozenge \top)$ is computably
decidable. -/
instance decidablePred_mem_L_min_ser_pos :
    DecidablePred (· ∈ extendIMLSingle L_min (.pos, Formula.top.bdia)) :=
  decidablePred_mem_of_eq_logicOfClass_C_ser extendIMLSingle_pos_bdia_top_eq_logicOfClass_C_ser

/-- The membership problem in $\mathbf{L}_{\min} \odot (-, \blacksquare \bot)$ is computably
decidable. -/
instance decidablePred_mem_L_min_ser_neg :
    DecidablePred (· ∈ extendIMLSingle L_min (.neg, Formula.bot.bbox)) :=
  decidablePred_mem_of_eq_logicOfClass_C_ser extendIMLSingle_neg_bbox_bot_eq_logicOfClass_C_ser

/-- The membership problem in
$\mathbf{L}_{\min} \odot \{(+, \blacklozenge \top), (-, \blacksquare \bot)\}$ is computably
decidable. -/
instance decidablePred_mem_L_min_ser_both :
    DecidablePred (· ∈ extendIML L_min {(.pos, Formula.top.bdia), (.neg, Formula.bot.bbox)}) :=
  decidablePred_mem_of_eq_logicOfClass_C_ser extendIML_C_ser_eq_logicOfClass_C_ser

/-- The membership problem in
$\mathbf{L}_{\min} \odot \{(+, \blacksquare p \rightharpoonup p),
(-, \blacklozenge p \leftharpoondown p)\}$ is computably decidable. -/
instance decidablePred_mem_L_min_ref :
    DecidablePred (· ∈ extendIML L_min
      {(.pos, (Formula.var 0).bbox.imp (.var 0)),
       (.neg, (Formula.var 0).bdia.coimp (.var 0))}) :=
  decidablePred_mem_of_eq_logicOfClass_C_ref extendIML_C_ref_eq_logicOfClass_C_ref

/-- The membership problem in
$\mathbf{L}_{\min} \odot \{(+, \blacksquare p \rightharpoonup p),
(+, p \rightharpoonup \blacklozenge p)\}$ is computably decidable. -/
instance decidablePred_mem_L_min_ref_pos :
    DecidablePred (· ∈ extendIML L_min
      {(.pos, (Formula.var 0).bbox.imp (.var 0)),
       (.pos, (Formula.var 0).imp (Formula.var 0).bdia)}) :=
  decidablePred_mem_of_eq_logicOfClass_C_ref extendIML_C_ref_pos_eq_logicOfClass_C_ref

end Papers.arxiv_2606_07348
