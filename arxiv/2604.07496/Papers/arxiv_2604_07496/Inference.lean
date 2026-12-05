module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Huvar, Martin Jonáš, Samuel Pastva,
   "SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology",
   arXiv:2604.07496, https://arxiv.org/abs/2604.07496. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07496.Eager

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Basic

/-!
# SMT Encoding of Logic-Based Model Inference (`arXiv:2604.07496`, Section 4)

This module formalizes Section 4 (`sec:inference-encoding`) of Ondřej Huvar, Martin Jonáš, and
Samuel Pastva, *"SMT with Uninterpreted Functions and Monotonicity Constraints in Systems
Biology"* (`arXiv:2604.07496`), covering:

- Directed influence graphs `(V, E)`, update-function families, domain bounds, monotonicity,
  essentiality (`η`), and partial fixed-point observations (`τ_F`).
- First-order SMT encoding into `inferenceLang G A` with exact realization equivalences for
  `essentialitySentence` and `fixedPointSentence`.
- Both formula simplifications from Section 4 (lines 550–557):
  1. Boolean essentiality instantiation (`x = true, y = false` / `x = 1, y = 0`).
  2. Propagation of observed fixed-point values `x_i = d_i` into function applications (eliminating
     all existential quantifiers for complete fixed-point observations).
- Existential Skolemization (Footnote 2, line 528): equisatisfiability between existentially
  quantified formulas and quantifier-free formulas with fresh uninterpreted constants.

## Main definitions

- `InfluenceGraph V`: regulator arities, regulator maps, monotonicity specifications, and
  essentiality indices.
- `InferenceProblem V A`: influence graph, per-variable state domains, and partial fixed-point
  observations.
- `IsEssentialAt` / `SatisfiesFixedPointObs` / `IsInferenceSolution`: semantic specifications of
  the biological model inference problem.
- `inferenceLang` / `inferenceMonoSpec`: ordered first-order signature and monotonicity
  specification induced by an influence graph.
- `essentialitySentence` / `fixedPointSentence` / `propagatedFixedPointSentence` /
  `completeFixedPointSentence`: first-order encodings of `η` and `τ_F`.
- `skolemizeExistential`: fresh-constant quantifier elimination for prenex existential formulas.

## Main results

- `bool_essentiality_simplification` / `zeroOne_essentiality_simplification`: exact equivalence
  of instantiating `(x, y)` to `(true, false)` or `(1, 0)` for Boolean regulators.
- `fixedPoint_propagation_simplification`: semantic equivalence of propagating observed values.
- `realize_essentialitySentence_iff`, `realize_fixedPointSentence_iff`,
  `realize_propagatedFixedPointSentence_iff`, `realize_completeFixedPointSentence_iff`: exact
  semantic faithfulness of the SMT encodings and observation propagation.
- `skolemize_equisatisfiable`: equisatisfiability of replacing existential quantifiers with fresh
  uninterpreted constants modulo `(T, M)` (Footnote 2).
-/

public section

namespace Papers.arxiv_2604_07496

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Logic-Based Biological Model Inference (Section 4) -/

/-- A directed biological influence graph on a set of variables `V`, recording for each variable
`v` its regulator count `arity v`, its ordered regulators `regulators v`, its argument
monotonicity specification `monoSpec v`, and the indices of essential regulations `essential v`
(Section 4, `sec:inference-encoding`). -/
structure InfluenceGraph (V : Type*) where
  /-- Number of regulators (in-degree / update-function arity) of each variable. -/
  arity : V → ℕ
  /-- Ordered regulators `(r_1^{(v)}, ..., r_k^{(v)})` of each variable `v`. -/
  regulators : ∀ v : V, Fin (arity v) → V
  /-- Argument monotonicity specification `M(f_v)` for each variable's update function. -/
  monoSpec : ∀ v : V, ArgMonoSpec (arity v)
  /-- Regulator indices declared essential for each variable. -/
  essential : ∀ v : V, Finset (Fin (arity v))

/-- Directed regulation relation `(u, v) ∈ E`: `u` regulates `v` iff `u` appears among the
regulators of `v` (Section 4, lines 521–523). -/
def InfluenceGraph.HasEdge {V : Type*} (G : InfluenceGraph V) (u v : V) : Prop :=
  ∃ i : Fin (G.arity v), G.regulators v i = u

theorem InfluenceGraph.hasEdge_iff {V : Type*} {G : InfluenceGraph V} {u v : V} :
    G.HasEdge u v ↔ ∃ i : Fin (G.arity v), G.regulators v i = u :=
  Iff.rfl

/-- A logic-based model inference problem over variables `V` and ambient value type `A`:
an influence graph, per-variable domains `D_v ⊆ A`, and a list of partial fixed-point observations
(Section 4, `sec:inference-encoding`). -/
structure InferenceProblem (V : Type*) (A : Type*) where
  /-- Influence graph with monotonicity and essentiality annotations. -/
  graph : InfluenceGraph V
  /-- Admissible value domain `D_v ⊆ A` for each variable `v`. -/
  domain : V → Set A
  /-- Partial fixed-point observations `F` assigning observed values to subsets of variables. -/
  fixedPoints : List (V → Option A)

/-- Semantic essentiality constraint `η`: coordinate `p` of `f` is essential on domains `dom` if
there exist `x, y ∈ dom p` and background inputs `z` (with `z j ∈ dom j` for `j ≠ p`) such that
`f(z[p ← x]) ≠ f(z[p ← y])` (Section 4, line 534). -/
def IsEssentialAt {A : Type*} {k : ℕ} (f : (Fin k → A) → A) (p : Fin k)
    (dom : Fin k → Set A) : Prop :=
  ∃ (x y : A) (z : Fin k → A),
    x ∈ dom p ∧ y ∈ dom p ∧ (∀ j, j ≠ p → z j ∈ dom j) ∧
    f (Function.update z p x) ≠ f (Function.update z p y)

theorem isEssentialAt_iff {A : Type*} {k : ℕ} {f : (Fin k → A) → A} {p : Fin k}
    {dom : Fin k → Set A} :
    IsEssentialAt f p dom ↔
      ∃ (x y : A) (z : Fin k → A),
        x ∈ dom p ∧ y ∈ dom p ∧ (∀ j, j ≠ p → z j ∈ dom j) ∧
        f (Function.update z p x) ≠ f (Function.update z p y) :=
  Iff.rfl

/-- Unrestricted essentiality on the full ambient domain `A`: `∃ z y, f(z) ≠ f(z[p ← y])`. -/
theorem isEssentialAt_univ_iff {A : Type*} {k : ℕ} {f : (Fin k → A) → A} {p : Fin k} :
    IsEssentialAt f p (fun _ ↦ Set.univ) ↔
      ∃ (z : Fin k → A) (y : A), f z ≠ f (Function.update z p y) := by
  rw [isEssentialAt_iff]
  constructor
  · rintro ⟨x, y, z, _, _, _, hne⟩
    refine ⟨Function.update z p x, y, ?_⟩
    simpa [Function.update_idem] using hne
  · rintro ⟨z, y, hne⟩
    refine ⟨z p, y, z, trivial, trivial, fun _ _ ↦ trivial, ?_⟩
    simpa [Function.update_eq_self] using hne

/-- Semantic satisfaction of a partial fixed-point observation `obs : V → Option A` by an
update-function family `f` within domains `P.domain` (Section 4, line 539). -/
def SatisfiesFixedPointObs {V A : Type*} (P : InferenceProblem V A)
    (f : ∀ v : V, (Fin (P.graph.arity v) → A) → A) (obs : V → Option A) : Prop :=
  ∃ x : V → A,
    (∀ v, x v ∈ P.domain v) ∧
    (∀ v, x v = f v (fun i ↦ x (P.graph.regulators v i))) ∧
    (∀ v d, obs v = some d → x v = d)

theorem satisfiesFixedPointObs_iff {V A : Type*} {P : InferenceProblem V A}
    {f : ∀ v : V, (Fin (P.graph.arity v) → A) → A} {obs : V → Option A} :
    SatisfiesFixedPointObs P f obs ↔
      ∃ x : V → A,
        (∀ v, x v ∈ P.domain v) ∧
        (∀ v, x v = f v (fun i ↦ x (P.graph.regulators v i))) ∧
        (∀ v d, obs v = some d → x v = d) :=
  Iff.rfl

/-- An update-function family `f` is an admissible solution to an `InferenceProblem P` if it
preserves domains, satisfies all monotonicity constraints, satisfies all essentiality constraints,
and realizes every fixed-point observation (Section 4, `sec:inference-encoding`). -/
def IsInferenceSolution {V A : Type*} [LE A] (P : InferenceProblem V A)
    (f : ∀ v : V, (Fin (P.graph.arity v) → A) → A) : Prop :=
  (∀ v x, (∀ i, x i ∈ P.domain (P.graph.regulators v i)) → f v x ∈ P.domain v) ∧
  (∀ v, SatisfiesArgSpec (P.graph.monoSpec v) (f v)) ∧
  (∀ v, ∀ p ∈ P.graph.essential v,
    IsEssentialAt (f v) p (fun i ↦ P.domain (P.graph.regulators v i))) ∧
  (∀ obs ∈ P.fixedPoints, SatisfiesFixedPointObs P f obs)

theorem isInferenceSolution_iff {V A : Type*} [LE A] {P : InferenceProblem V A}
    {f : ∀ v : V, (Fin (P.graph.arity v) → A) → A} :
    IsInferenceSolution P f ↔
      (∀ v x, (∀ i, x i ∈ P.domain (P.graph.regulators v i)) → f v x ∈ P.domain v) ∧
      (∀ v, SatisfiesArgSpec (P.graph.monoSpec v) (f v)) ∧
      (∀ v, ∀ p ∈ P.graph.essential v,
        IsEssentialAt (f v) p (fun i ↦ P.domain (P.graph.regulators v i))) ∧
      (∀ obs ∈ P.fixedPoints, SatisfiesFixedPointObs P f obs) :=
  Iff.rfl

/-! ### Section 4 Formula Simplifications (Lines 550–557) -/

/-- **Simplification 1 (Boolean essentiality, Section 4, lines 550–552)**:
For a Boolean regulator (`Bool`), existential quantification over `x, y ∈ Bool` in the essentiality
constraint `η` reduces equivalently to directly instantiating `x = true` and `y = false`. -/
theorem bool_essentiality_simplification {k : ℕ} (f : (Fin k → Bool) → Bool) (p : Fin k) :
    IsEssentialAt f p (fun _ ↦ Set.univ) ↔
      ∃ z : Fin k → Bool,
        f (Function.update z p true) ≠ f (Function.update z p false) := by
  rw [isEssentialAt_iff]
  constructor
  · rintro ⟨x, y, z, _, _, _, hne⟩
    cases x <;> cases y
    · exact (hne rfl).elim
    · exact ⟨z, hne.symm⟩
    · exact ⟨z, hne⟩
    · exact (hne rfl).elim
  · rintro ⟨z, hne⟩
    exact ⟨true, false, z, trivial, trivial, fun _ _ ↦ trivial, hne⟩

/-- **Simplification 1 for integer `{0, 1}`-encoded Boolean regulators (Section 4, lines 550–552)**:
When the regulator's domain is `{0, 1} ⊆ ℤ`, existential quantification over `x, y ∈ {0, 1}`
reduces equivalently to instantiating `x = 1` and `y = 0`. -/
theorem zeroOne_essentiality_simplification {k : ℕ} (f : (Fin k → ℤ) → ℤ) (p : Fin k)
    (dom : Fin k → Set ℤ) (hBool : dom p = ({0, 1} : Set ℤ)) :
    IsEssentialAt f p dom ↔
      ∃ z : Fin k → ℤ,
        (∀ j, j ≠ p → z j ∈ dom j) ∧
        f (Function.update z p 1) ≠ f (Function.update z p 0) := by
  rw [isEssentialAt_iff]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hne⟩
    rw [hBool] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨z, hz, hne.symm⟩
    · exact ⟨z, hz, hne⟩
    · exact (hne rfl).elim
  · rintro ⟨z, hz, hne⟩
    refine ⟨1, 0, z, ?_, ?_, hz, hne⟩ <;> simp [hBool]

/-- Completion of an assignment on unobserved variables `u : {v // obs v = none} → A` with the
observed constants `obs : V → Option A`. -/
def completeObsAssignment {V A : Type*} (obs : V → Option A)
    (u : {v : V // obs v = none} → A) (v : V) : A :=
  match h : obs v with
  | some d => d
  | none => u ⟨v, h⟩

private theorem completeObsAssignment_some {V A : Type*} {obs : V → Option A}
    (u : {v : V // obs v = none} → A) {v : V} {d : A} (h : obs v = some d) :
    completeObsAssignment obs u v = d := by
  unfold completeObsAssignment
  split
  · rename_i d' h'; exact Option.some.inj (h'.symm.trans h)
  · rename_i h'; exact absurd (h'.symm.trans h) (by simp)

private theorem completeObsAssignment_none {V A : Type*} {obs : V → Option A}
    (u : {v : V // obs v = none} → A) {v : V} (h : obs v = none) :
    completeObsAssignment obs u v = u ⟨v, h⟩ := by
  unfold completeObsAssignment
  split
  · rename_i d' h'; exact absurd (h'.symm.trans h) (by simp)
  · rfl

/-- **Simplification 2 (Fixed-point observation propagation, Section 4, lines 553–555)**:
Propagating observed values `x_i = d_i` into all function applications yields an equivalent
constraint quantifying only over the unobserved variables `{v : V // obs v = none}`. -/
theorem fixedPoint_propagation_simplification {V A : Type*} (P : InferenceProblem V A)
    (f : ∀ v : V, (Fin (P.graph.arity v) → A) → A) (obs : V → Option A) :
    SatisfiesFixedPointObs P f obs ↔
      (∀ v d, obs v = some d → d ∈ P.domain v) ∧
      ∃ u : {v : V // obs v = none} → A,
        (∀ v : {v : V // obs v = none}, u v ∈ P.domain v.1) ∧
        (∀ v : V,
          completeObsAssignment obs u v =
            f v (fun i ↦ completeObsAssignment obs u (P.graph.regulators v i))) := by
  rw [satisfiesFixedPointObs_iff]
  constructor
  · rintro ⟨x, hDom, hFix, hObs⟩
    refine ⟨fun v d hd ↦ hObs v d hd ▸ hDom v, fun v ↦ x v.1, fun v ↦ hDom v.1, ?_⟩
    have hEq : completeObsAssignment obs (fun v ↦ x v.1) = x := by
      funext v
      cases h : obs v with
      | some d => rw [completeObsAssignment_some _ h, hObs v d h]
      | none => rw [completeObsAssignment_none _ h]
    rw [hEq]
    exact hFix
  · rintro ⟨hObsDom, u, huDom, hFix⟩
    refine ⟨completeObsAssignment obs u, ?_, hFix, ?_⟩
    · intro v
      cases h : obs v with
      | some d => rw [completeObsAssignment_some _ h]; exact hObsDom v d h
      | none => rw [completeObsAssignment_none _ h]; exact huDom ⟨v, h⟩
    · intro v d hd
      exact completeObsAssignment_some u hd

/-- **Complete fixed-point propagation (Section 4 & Example `ex:inference-encoding`,
lines 577–583)**: When all variable values are observed (`obs v = some (state v)`), propagation
eliminates all existential quantifiers completely. -/
theorem complete_fixedPoint_propagation {V A : Type*} (P : InferenceProblem V A)
    (f : ∀ v : V, (Fin (P.graph.arity v) → A) → A) (state : V → A) :
    SatisfiesFixedPointObs P f (fun v ↦ some (state v)) ↔
      (∀ v, state v ∈ P.domain v) ∧
      (∀ v, state v = f v (fun i ↦ state (P.graph.regulators v i))) := by
  rw [satisfiesFixedPointObs_iff]
  constructor
  · rintro ⟨x, hDom, hFix, hObs⟩
    have hx : x = state := funext fun v ↦ hObs v (state v) rfl
    subst hx
    exact ⟨hDom, hFix⟩
  · rintro ⟨hDom, hFix⟩
    exact ⟨state, hDom, hFix, fun _ _ h ↦ Option.some.inj h⟩

/-! ### First-Order SMT Signature and Encoding of `η` and `τ_F` (Section 4) -/

/-- Function symbols for the SMT encoding of an influence graph `G` over value type `A`:
a constant symbol `const a` for each value `a ∈ A` and an uninterpreted function symbol `update v`
of arity `G.arity v` for each variable `v ∈ V`. -/
inductive InferenceFunc {V : Type u} (G : InfluenceGraph V) (A : Type w) : ℕ → Type (max u w)
  | const (a : A) : InferenceFunc G A 0
  | update (v : V) : InferenceFunc G A (G.arity v)

/-- Ordered first-order language `inferenceLang G A` for encoding model inference problems. -/
abbrev inferenceLang {V : Type u} (G : InfluenceGraph V) (A : Type w) : Language.{max u w, 0} :=
  ⟨InferenceFunc G A, Language.order.Relations⟩

instance {V : Type u} (G : InfluenceGraph V) (A : Type w) :
    (inferenceLang G A).IsOrdered where
  leSymb := orderRel.le

/-- Monotonicity specification on `inferenceLang G A` assigning `G.monoSpec v` to each update
function `update v` and `(∅, ∅)` to constants (Section 4, line 530). -/
def inferenceMonoSpec {V : Type u} (G : InfluenceGraph V) (A : Type w) :
    MonoSpec (inferenceLang G A) where
  spec fn :=
    match fn with
    | InferenceFunc.const _ => ArgMonoSpec.empty 0
    | InferenceFunc.update v => G.monoSpec v

/-- Canonical `(inferenceLang G A)`-structure on an ordered type `A` induced by an update-function
family `f`. -/
@[instance_reducible]
def inferenceStructure {V : Type u} (G : InfluenceGraph V) {A : Type w} [LE A]
    (f : ∀ v : V, (Fin (G.arity v) → A) → A) : (inferenceLang G A).Structure A where
  funMap fn xs :=
    match fn with
    | InferenceFunc.const a => a
    | InferenceFunc.update v => f v xs
  RelMap R xs :=
    match R with
    | orderRel.le => xs 0 ≤ xs 1

/-- Satisfaction of `inferenceMonoSpec G A` by `inferenceStructure G f` coincides with
coordinatewise monotonicity of all update functions `f v`. -/
theorem satisfiesMonoSpec_inferenceStructure_iff {V : Type u} (G : InfluenceGraph V)
    {A : Type w} [LE A] (f : ∀ v : V, (Fin (G.arity v) → A) → A) :
    SatisfiesMonoSpec (inferenceMonoSpec G A) (inferenceStructure G f) ↔
      ∀ v : V, SatisfiesArgSpec (G.monoSpec v) (f v) := by
  let _ : (inferenceLang G A).Structure A := inferenceStructure G f
  have hOrd : @Language.OrderedStructure (inferenceLang G A) A _ _ (inferenceStructure G f) :=
    ⟨fun _ ↦ Iff.rfl⟩
  rw [@satisfiesMonoSpec_iff_of_orderedStructure (inferenceLang G A) _ (inferenceMonoSpec G A)
    A _ (inferenceStructure G f) hOrd]
  constructor
  · intro h v
    exact h (InferenceFunc.update v)
  · intro h n fn
    cases fn with
    | const a => exact satisfiesArgSpec_empty _
    | update v => exact h v

/-- First-order essentiality sentence `η_v^p`:
`∃ z_1, ..., z_k, y. f_v(z_1, ..., z_k) ≠ f_v(z[p ← y])` (Section 4, line 534). -/
def essentialitySentence {V : Type u} (G : InfluenceGraph V) (A : Type w)
    (v : V) (p : Fin (G.arity v)) : (inferenceLang G A).Sentence :=
  let k := G.arity v
  let z : Fin k → (inferenceLang G A).Term (Empty ⊕ Fin (k + 1)) :=
    fun j ↦ Term.var (Sum.inr j.castSucc)
  let y : (inferenceLang G A).Term (Empty ⊕ Fin (k + 1)) :=
    Term.var (Sum.inr (Fin.last k))
  let zUpd : Fin k → (inferenceLang G A).Term (Empty ⊕ Fin (k + 1)) := Function.update z p y
  (Term.bdEqual (Term.func (InferenceFunc.update v) z)
    (Term.func (InferenceFunc.update v) zUpd)).not.exs

private theorem realize_update_var_inf {V : Type u} {G : InfluenceGraph V} {A : Type w}
    [LE A] {f : ∀ v : V, (Fin (G.arity v) → A) → A}
    {v : V} (p : Fin (G.arity v)) (xs : Fin (G.arity v + 1) → A) :
    let _ : (inferenceLang G A).Structure A := inferenceStructure G f
    (fun j : Fin (G.arity v) ↦
      (Function.update
        (fun k : Fin (G.arity v) ↦
          (Term.var (Sum.inr k.castSucc) : (inferenceLang G A).Term (Empty ⊕ Fin (G.arity v + 1))))
        p (Term.var (Sum.inr (Fin.last (G.arity v)))) j).realize (Sum.elim Empty.elim xs)) =
      Function.update (Fin.init xs) p (xs (Fin.last (G.arity v))) := by
  funext j
  by_cases hjp : j = p
  · subst hjp; simp [Function.update_self]
  · simp [Function.update_of_ne hjp, Fin.init]

/-- Semantic faithfulness of `essentialitySentence` (Section 4, line 534):
`inferenceStructure G f ⊨ η_v^p` iff regulator `p` is essential for `f v` on `A`. -/
theorem realize_essentialitySentence_iff {V : Type u} (G : InfluenceGraph V)
    {A : Type w} [LE A] (f : ∀ v : V, (Fin (G.arity v) → A) → A)
    (v : V) (p : Fin (G.arity v)) :
    @Sentence.Realize (inferenceLang G A) A (inferenceStructure G f)
        (essentialitySentence G A v p) ↔
      IsEssentialAt (f v) p (fun _ ↦ Set.univ) := by
  let _ : (inferenceLang G A).Structure A := inferenceStructure G f
  rw [isEssentialAt_univ_iff]
  simp only [essentialitySentence, Sentence.Realize, BoundedFormula.realize_exs,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_func,
    Term.realize_var, Sum.elim_inr]
  have hSub : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
  simp only [hSub]
  constructor
  · rintro ⟨xs, hne⟩
    refine ⟨Fin.init xs, xs (Fin.last (G.arity v)), ?_⟩
    rw [realize_update_var_inf] at hne
    exact hne
  · rintro ⟨z, y, hne⟩
    refine ⟨Fin.snoc z y, ?_⟩
    rw [realize_update_var_inf, Fin.init_snoc, Fin.snoc_last]
    have hBase : (fun j : Fin (G.arity v) ↦ (Fin.snoc z y : Fin (G.arity v + 1) → A) j.castSucc) =
        z := by
      funext j; simp [Fin.snoc_castSucc]
    rw [hBase]
    exact hne

/-- First-order fixed-point observation sentence `τ_F` (Section 4, line 539):
`∃ x_1, ..., x_n. (⋀_v x_v = f_v(x_{r_1}, ..., x_{r_k})) ∧ (⋀_{obs v = some d} x_v = d)`. -/
noncomputable def fixedPointSentence {V : Type u} [Finite V] (G : InfluenceGraph V) {A : Type w}
    (obs : V → Option A) : (inferenceLang G A).Sentence :=
  let eqFix : (inferenceLang G A).Formula (Empty ⊕ V) :=
    Formula.iInf fun v : V ↦
      Term.equal (Term.var (Sum.inr v))
        (Term.func (InferenceFunc.update v) (fun i ↦ Term.var (Sum.inr (G.regulators v i))))
  let eqObs : (inferenceLang G A).Formula (Empty ⊕ V) :=
    Formula.iInf fun v : V ↦
      match obs v with
      | some d => Term.equal (Term.var (Sum.inr v)) (Term.func (InferenceFunc.const d) Fin.elim0)
      | none => ⊤
  Formula.iExs V (eqFix ⊓ eqObs)

private theorem realize_formula_iInf_inf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {α β : Type*} [Finite β] (g : β → L.Formula α) (v : α → A) :
    (Formula.iInf g).Realize v ↔ ∀ b : β, (g b).Realize v := by
  simp only [Formula.iInf, BoundedFormula.iInf, Formula.Realize, BoundedFormula.realize_foldr_inf,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Semantic faithfulness of `fixedPointSentence` (Section 4, line 539). -/
theorem realize_fixedPointSentence_iff {V : Type u} [Finite V] (G : InfluenceGraph V)
    {A : Type w} [LE A] (f : ∀ v : V, (Fin (G.arity v) → A) → A) (obs : V → Option A) :
    @Sentence.Realize (inferenceLang G A) A (inferenceStructure G f)
        (fixedPointSentence G obs) ↔
      ∃ x : V → A,
        (∀ v, x v = f v (fun i ↦ x (G.regulators v i))) ∧
        (∀ v d, obs v = some d → x v = d) := by
  let _ : (inferenceLang G A).Structure A := inferenceStructure G f
  simp only [fixedPointSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    realize_formula_iInf_inf, Formula.realize_equal, Term.realize_var, Term.realize_func,
    Sum.elim_inr]
  constructor
  · rintro ⟨x, hFix, hObs⟩
    refine ⟨x, hFix, fun v d hd ↦ ?_⟩
    have hv := hObs v
    simp only [hd, Formula.realize_equal, Term.realize_var, Term.realize_func, Sum.elim_inr] at hv
    exact hv
  · rintro ⟨x, hFix, hObs⟩
    refine ⟨x, hFix, fun v ↦ ?_⟩
    cases h : obs v with
    | none => simp
    | some d =>
      simp only [Formula.realize_equal, Term.realize_var, Term.realize_func, Sum.elim_inr]
      exact hObs v d h

/-- Propagated fixed-point term for variable `v`: constant `d` if `obs v = some d`, otherwise
the existentially bound variable for `v`. -/
def propagatedVarTerm {V : Type u} (G : InfluenceGraph V) {A : Type w} (obs : V → Option A)
    (v : V) : (inferenceLang G A).Term (Empty ⊕ {v : V // obs v = none}) :=
  match h : obs v with
  | some d => Term.func (InferenceFunc.const d) Fin.elim0
  | none => Term.var (Sum.inr ⟨v, h⟩)

/-- Propagated fixed-point sentence (Section 4 simplification 2, lines 553–555): substitutes
observed constants `d_i` directly into all function applications and quantifies only over
unobserved variables. -/
noncomputable def propagatedFixedPointSentence {V : Type u} [Finite V] (G : InfluenceGraph V)
    {A : Type w} (obs : V → Option A) : (inferenceLang G A).Sentence :=
  Formula.iExs {v : V // obs v = none} <|
    Formula.iInf fun v : V ↦
      Term.equal (propagatedVarTerm G obs v)
        (Term.func (InferenceFunc.update v) (fun i ↦ propagatedVarTerm G obs (G.regulators v i)))

/-- Equivalence of `propagatedFixedPointSentence` and `fixedPointSentence`
(Section 4, lines 553–555). -/
theorem realize_propagatedFixedPointSentence_iff {V : Type u} [Finite V] (G : InfluenceGraph V)
    {A : Type w} [LE A] (f : ∀ v : V, (Fin (G.arity v) → A) → A) (obs : V → Option A) :
    @Sentence.Realize (inferenceLang G A) A (inferenceStructure G f)
        (propagatedFixedPointSentence G obs) ↔
      @Sentence.Realize (inferenceLang G A) A (inferenceStructure G f)
        (fixedPointSentence G obs) := by
  let _ : (inferenceLang G A).Structure A := inferenceStructure G f
  rw [realize_fixedPointSentence_iff]
  simp only [propagatedFixedPointSentence, Sentence.Realize, Formula.realize_iExs,
    realize_formula_iInf_inf, Formula.realize_equal, Term.realize_func]
  have hTerm : ∀ (u : {v : V // obs v = none} → A) (v : V),
      (propagatedVarTerm G obs v).realize (Sum.elim (default : Empty → A) u) =
        completeObsAssignment obs u v := by
    intro u v
    unfold propagatedVarTerm completeObsAssignment
    split <;> rfl
  simp only [hTerm]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨completeObsAssignment obs u, hu, fun v d hd ↦ completeObsAssignment_some u hd⟩
  · rintro ⟨x, hFix, hObs⟩
    refine ⟨fun v ↦ x v.1, fun v ↦ ?_⟩
    have hEq : completeObsAssignment obs (fun v ↦ x v.1) = x := by
      funext w
      cases h : obs w with
      | some d => rw [completeObsAssignment_some _ h, hObs w d h]
      | none => rw [completeObsAssignment_none _ h]
    rw [hEq]
    exact hFix v

/-- Quantifier-free fixed-point sentence for a complete state observation `state : V → A`
(Example `ex:inference-encoding`, lines 577–583). -/
noncomputable def completeFixedPointSentence {V : Type u} [Finite V] (G : InfluenceGraph V)
    {A : Type w} (state : V → A) : (inferenceLang G A).Sentence :=
  Formula.iInf fun v : V ↦
    Term.equal (Term.func (InferenceFunc.const (state v)) Fin.elim0)
      (Term.func (InferenceFunc.update v)
        (fun i ↦ Term.func (InferenceFunc.const (state (G.regulators v i))) Fin.elim0))

/-- `completeFixedPointSentence` is quantifier-free. -/
theorem isQF_completeFixedPointSentence {V : Type u} [Finite V] (G : InfluenceGraph V)
    {A : Type w} (state : V → A) : (completeFixedPointSentence G state).IsQF := by
  have hFold : ∀ l : List (inferenceLang G A).Sentence,
      (∀ ψ ∈ l, ψ.IsQF) → (l.foldr (· ⊓ ·) ⊤).IsQF := by
    intro l
    induction l with
    | nil => intro _; exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
    | cons ψ l ih =>
      intro hl
      exact BoundedFormula.IsQF.inf (hl ψ List.mem_cons_self)
        (ih fun θ hθ ↦ hl θ (List.mem_cons_of_mem ψ hθ))
  refine hFold _ ?_
  intro ψ hψ
  rw [List.mem_map] at hψ
  rcases hψ with ⟨v, _, rfl⟩
  exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)

/-- Semantic faithfulness of `completeFixedPointSentence`: it holds iff `state` is a fixed point
of `f`. -/
theorem realize_completeFixedPointSentence_iff {V : Type u} [Finite V] (G : InfluenceGraph V)
    {A : Type w} [LE A] (f : ∀ v : V, (Fin (G.arity v) → A) → A) (state : V → A) :
    @Sentence.Realize (inferenceLang G A) A (inferenceStructure G f)
        (completeFixedPointSentence G state) ↔
      ∀ v : V, state v = f v (fun i ↦ state (G.regulators v i)) := by
  let _ : (inferenceLang G A).Structure A := inferenceStructure G f
  simp only [completeFixedPointSentence, Sentence.Realize, realize_formula_iInf_inf,
    Formula.realize_equal, Term.realize_func]
  rfl

/-! ### Existential Skolemization with Fresh Constants (Section 4, Footnote 2) -/

/-- Ordered structure on `L[[Fin m]]` inherited from `L` (adding fresh uninterpreted constants). -/
instance withConstantsIsOrdered {L : Language.{u, v}} [L.IsOrdered] (γ : Type w') :
    L[[γ]].IsOrdered where
  leSymb := Sum.inl leSymb

/-- Lifting a semantic theory `T` over `L` to `L[[γ]]` by requiring only the `L`-reduct to lie
in `T` (so the fresh constants `γ` are completely uninterpreted). -/
def SemTheory.withFreshConstants {L : Language.{u, v}} (T : SemTheory.{u, v, w} L)
    (γ : Type w') : SemTheory.{max u w', v, w} L[[γ]] where
  mem A _ S := T.mem A (@LHom.reduct L L[[γ]] (L.lhomWithConstants γ) A S)
  nonempty := by
    rcases T.nonempty with ⟨A, hne, S, hS⟩
    let S' : L[[γ]].Structure A :=
      @Language.withConstantsStructure L A S γ
        (constantsOn.structure (fun _ ↦ Classical.arbitrary A))
    have hRed : @LHom.reduct L L[[γ]] (L.lhomWithConstants γ) A S' = S := by
      cases S; rfl
    exact ⟨A, hne, S', by rw [hRed]; exact hS⟩

/-- Lifting a monotonicity specification `M` over `L` to `L[[γ]]` by assigning `(∅, ∅)` to all
fresh constants. -/
def MonoSpec.withFreshConstants {L : Language.{u, v}} (M : MonoSpec L) (γ : Type w') :
    MonoSpec L[[γ]] where
  spec {n} fn :=
    match fn with
    | Sum.inl f => M.spec f
    | Sum.inr _ => ArgMonoSpec.empty n

/-- Skolemization of a bounded formula `φ : L.BoundedFormula Empty m` into a closed formula
`L[[Fin m]].Sentence` by replacing each bound variable `i : Fin m` with the fresh constant `c_i`
(Section 4, Footnote 2). -/
def skolemizeExistential {L : Language.{u, v}} {m : ℕ} (φ : L.BoundedFormula Empty m) :
    L[[Fin m]].Sentence :=
  Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim id))

private theorem isQF_relabel {L : Language.{u, v}} {α β : Type*} {n k : ℕ}
    (g : α → β ⊕ Fin k) {φ : L.BoundedFormula α n} (hQF : φ.IsQF) :
    (φ.relabel g).IsQF := by
  induction hQF with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hAt =>
    cases hAt with
    | equal t₁ t₂ => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
    | rel R ts => exact Relations.isQF R _
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

private theorem isQF_toFormula {L : Language.{u, v}} {α : Type*} {m : ℕ}
    {φ : L.BoundedFormula α m} (hQF : φ.IsQF) : φ.toFormula.IsQF := by
  induction hQF with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hAt =>
    cases hAt with
    | equal t₁ t₂ => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
    | rel R ts => exact Relations.isQF R _
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

private theorem isQF_mapTermRelEquiv_symm {L L' : Language} {α β : Type*} {n : ℕ}
    (ft : ∀ k, L.Term (α ⊕ Fin k) ≃ L'.Term (β ⊕ Fin k))
    (fr : ∀ k, L.Relations k ≃ L'.Relations k)
    {φ : L'.BoundedFormula β n} (hQF : φ.IsQF) :
    ((BoundedFormula.mapTermRelEquiv ft fr).symm φ).IsQF := by
  induction hQF with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hAt =>
    cases hAt with
    | equal t₁ t₂ => exact BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)
    | rel R ts => exact Relations.isQF _ _
  | imp _ _ ih1 ih2 => exact BoundedFormula.IsQF.imp ih1 ih2

/-- Skolemizing a quantifier-free body `φ : L.BoundedFormula Empty m` produces a quantifier-free
sentence `skolemizeExistential φ : L[[Fin m]].Sentence`. -/
theorem isQF_skolemizeExistential {L : Language.{u, v}} {m : ℕ}
    {φ : L.BoundedFormula Empty m} (hQF : φ.IsQF) :
    (skolemizeExistential φ).IsQF := by
  unfold skolemizeExistential Formula.equivSentence
  simp only [Equiv.symm_trans_apply]
  refine isQF_mapTermRelEquiv_symm _ _ ?_
  refine isQF_mapTermRelEquiv_symm _ _ ?_
  exact isQF_relabel _ (isQF_toFormula hQF)

/-- **Footnote 2 (Existential Skolemization, Section 4, line 528)**:
For any quantifier-free body `φ : L.BoundedFormula Empty m`, the existentially quantified sentence
`φ.exs` is `(T, M)`-satisfiable if and only if its quantifier-free fresh-constant Skolemization
`skolemizeExistential φ` is
`(T.withFreshConstants (Fin m), M.withFreshConstants (Fin m))`-satisfiable. -/
theorem skolemize_equisatisfiable {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {M : MonoSpec L} {m : ℕ}
    (φ : L.BoundedFormula Empty m) :
    IsTMSatisfiable T M φ.exs ↔
      IsTMSatisfiable (T.withFreshConstants (Fin m)) (M.withFreshConstants (Fin m))
        (skolemizeExistential φ) := by
  rw [isTMSatisfiable_iff, isTMSatisfiable_iff]
  constructor
  · rintro ⟨A, hne, S, v, hT, hM, hEx⟩
    let _ : L.Structure A := S
    have hEx' : ∃ xs : Fin m → A, φ.Realize Empty.elim xs := by
      have hSub : v = Empty.elim := Subsingleton.elim _ _
      rw [hSub, BoundedFormula.realize_exs] at hEx
      exact hEx
    rcases hEx' with ⟨xs, hxs⟩
    let _ : (constantsOn (Fin m)).Structure A := constantsOn.structure xs
    let S' : L[[Fin m]].Structure A :=
      @Language.withConstantsStructure L A S (Fin m) (constantsOn.structure xs)
    have hRed : @LHom.reduct L L[[Fin m]] (L.lhomWithConstants (Fin m)) A S' = S := by
      cases S; rfl
    refine ⟨A, hne, S', Empty.elim, ?_, ?_, ?_⟩
    · change T.mem A (@LHom.reduct L L[[Fin m]] (L.lhomWithConstants (Fin m)) A S')
      rw [hRed]; exact hT
    · rw [satisfiesMonoSpec_iff] at hM ⊢
      dsimp only at hM ⊢
      intro n fn
      cases fn with
      | inl f => exact hM f
      | inr _ =>
        let _ : LE A := @Language.leOfStructure L[[Fin m]] A _ S'
        exact satisfiesArgSpec_empty _
    · have hReal : @Sentence.Realize L[[Fin m]] A S' (skolemizeExistential φ) := by
        let _ : L[[Fin m]].Structure A := S'
        have : (L.lhomWithConstants (Fin m)).IsExpansionOn A :=
          ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
        unfold skolemizeExistential
        rw [Formula.realize_equivSentence, Formula.realize_relabel,
          BoundedFormula.realize_toFormula]
        have hArg : ((fun i : Fin m ↦ (L.con i : A)) ∘ Sum.elim Empty.elim id) =
            Sum.elim Empty.elim xs := by
          funext x; rcases x with e | i
          · exact Empty.elim e
          · rfl
        simpa [hArg] using hxs
      have hSub : Empty.elim = (default : Empty → A) := Subsingleton.elim _ _
      rw [hSub]
      exact hReal
  · rintro ⟨A, hne, S', v', hT', hM', hSk⟩
    let S : L.Structure A := @LHom.reduct L L[[Fin m]] (L.lhomWithConstants (Fin m)) A S'
    let _ : L[[Fin m]].Structure A := S'
    let _ : L.Structure A := S
    have : (L.lhomWithConstants (Fin m)).IsExpansionOn A := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    let xs : Fin m → A := fun i ↦ @Structure.funMap L[[Fin m]] A S' 0 (L.con i) Fin.elim0
    refine ⟨A, hne, S, Empty.elim, hT', ?_, ?_⟩
    · rw [satisfiesMonoSpec_iff] at hM' ⊢
      dsimp only at hM' ⊢
      intro n f
      exact hM' (Sum.inl f)
    · rw [BoundedFormula.realize_exs]
      refine ⟨xs, ?_⟩
      have hSub : v' = (default : Empty → A) := Subsingleton.elim _ _
      rw [hSub] at hSk
      change @Sentence.Realize L[[Fin m]] A S' (skolemizeExistential φ) at hSk
      unfold skolemizeExistential at hSk
      rw [Formula.realize_equivSentence, Formula.realize_relabel,
        BoundedFormula.realize_toFormula] at hSk
      have hArg : ((fun i : Fin m ↦ (L.con i : A)) ∘ Sum.elim Empty.elim id) =
          Sum.elim Empty.elim xs := by
        funext x; rcases x with e | i
        · exact Empty.elim e
        · rfl
      rw [hArg] at hSk
      exact hSk

end Papers.arxiv_2604_07496

end
