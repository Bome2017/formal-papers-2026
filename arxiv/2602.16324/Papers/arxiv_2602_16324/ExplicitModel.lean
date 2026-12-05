module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Michael Rawson, Stephan
   Schulz, "Case Study: Saturations as Explicit Models in Equational Theories",
   arXiv:2602.16324, https://arxiv.org/abs/2602.16324. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Mathlib.ModelTheory.Quotients
public import Papers.arxiv_2602_16324.TermRewriting

import Cslib.Foundations.Relation.Basic

/-!
# Normalisation and Explicit Equality Herbrand Models

This module formalizes Definition `normalisation` and the explicit equality Herbrand model
construction from Section 3 (`main.tex:240-280`) of Mikoláš Janota, Michael Rawson, and
Stephan Schulz, *Case Study: Saturations as Explicit Models in Equational Theories*
(`arXiv:2602.16324`).

## Main definitions

- `normalise`: the unique normal form `⟦t⟧` of a ground term `t` under a convergent ground rewrite
  relation (Definition `normalisation`, `main.tex:240-243`), constructed via
  `Relation.Convergent.unique_normal` from `Cslib.Foundations.Relation.Confluence`.
- `computeNormalForm`: a computable well-founded normalisation procedure iterating any sound and
  complete one-step rewrite finder until a fixed point.
- `normalFormSetoid`, `normalFormPrestructure`, and `HerbrandModel`: the quotient equality Herbrand
  model `{(s, t) | ⟦s⟧ = ⟦t⟧}` constructed via `FirstOrder.Language.Prestructure` and
  `FirstOrder.Language.quotientStructure` (`Mathlib.ModelTheory.Quotients`).
- `NormalFormModel`: the concrete normal-form carrier `{t : GroundTerm L // Relation.Normal rw t}`
  with explicit `L`-structure isomorphism `herbrandModelEquivNormalFormModel`.

## Main results

- `normalise_eq_iff_eqvGen`: Church–Rosser equivalence `⟦s⟧ = ⟦t⟧ ↔ EqvGen rw s t`.
- `computeNormalForm_eq_normalise`: order-independence of computable normalisation.
- `explicit_countermodel_of_ordered_saturation`: a ground-confluent ordered rewrite system for `E`
  yields a first-order model satisfying every equation derivable from `E` and every ground
  disequation whose sides have distinct normal forms.
- `explicit_countermodel_of_directed_saturation`: analogous soundness theorem for ground-convergent
  directed term rewrite systems (Sections 4–5).
- `herbrandModel_unique_of_ordered`: uniqueness of the induced Herbrand model up to canonical
  `L`-isomorphism (`main.tex:277`).
-/

public section

namespace Papers.arxiv_2602_16324

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Normalisation (Definition `normalisation`, `main.tex:240-248`) -/

section Normalisation

variable {L : Language.{u, v}} {rw : GroundTerm L → GroundTerm L → Prop}

/-- The unique normal form `⟦t⟧` of a ground term `t` under a convergent ground rewrite relation
`rw` (Definition `normalisation`, `main.tex:240-243`). -/
public noncomputable def normalise (hconv : Relation.Convergent rw) (t : GroundTerm L) :
    GroundTerm L :=
  Classical.choose (hconv.unique_normal t).exists

/-- Every ground term rewrites in finitely many steps to its normal form `normalise hconv t`. -/
theorem reflTransGen_normalise (hconv : Relation.Convergent rw) (t : GroundTerm L) :
    Relation.ReflTransGen rw t (normalise hconv t) :=
  (Classical.choose_spec (hconv.unique_normal t).exists).1

/-- The normal form `normalise hconv t` is irreducible (a fixed point of rewriting). -/
theorem normal_normalise (hconv : Relation.Convergent rw) (t : GroundTerm L) :
    Relation.Normal rw (normalise hconv t) :=
  (Classical.choose_spec (hconv.unique_normal t).exists).2

/-- Uniqueness / order-independence (`main.tex:245-248`): any rewrite sequence from `t` ending at
a normal form `n` produces `normalise hconv t`. -/
theorem normalise_eq_of_reflTransGen_normal (hconv : Relation.Convergent rw)
    {t n : GroundTerm L} (hred : Relation.ReflTransGen rw t n) (hn : Relation.Normal rw n) :
    normalise hconv t = n :=
  (hconv.unique_normal t).unique
    ⟨reflTransGen_normalise hconv t, normal_normalise hconv t⟩ ⟨hred, hn⟩

/-- If `s` rewrites to `t` in zero or more steps, then `s` and `t` have the same normal form. -/
theorem normalise_eq_of_reflTransGen (hconv : Relation.Convergent rw) {s t : GroundTerm L}
    (h : Relation.ReflTransGen rw s t) :
    normalise hconv s = normalise hconv t :=
  normalise_eq_of_reflTransGen_normal hconv
    (h.trans (reflTransGen_normalise hconv t)) (normal_normalise hconv t)

/-- If `s` rewrites to `t` in one step, then `normalise hconv s = normalise hconv t`. -/
theorem normalise_eq_of_step (hconv : Relation.Convergent rw) {s t : GroundTerm L} (h : rw s t) :
    normalise hconv s = normalise hconv t :=
  normalise_eq_of_reflTransGen hconv (.single h)

/-- Normal terms are fixed points of `normalise`. -/
theorem normalise_eq_self_of_normal (hconv : Relation.Convergent rw) {t : GroundTerm L}
    (ht : Relation.Normal rw t) :
    normalise hconv t = t :=
  normalise_eq_of_reflTransGen_normal hconv .refl ht

/-- Normalisation is idempotent: `⟦⟦t⟧⟧ = ⟦t⟧`. -/
@[simp]
theorem normalise_normalise (hconv : Relation.Convergent rw) (t : GroundTerm L) :
    normalise hconv (normalise hconv t) = normalise hconv t :=
  normalise_eq_self_of_normal hconv (normal_normalise hconv t)

/-- Two ground terms have the same normal form iff they are multi-step joinable. -/
theorem normalise_eq_iff_join (hconv : Relation.Convergent rw) (s t : GroundTerm L) :
    normalise hconv s = normalise hconv t ↔ Relation.Join (Relation.ReflTransGen rw) s t := by
  constructor
  · intro h
    refine ⟨normalise hconv s, reflTransGen_normalise hconv s, ?_⟩
    rw [h]
    exact reflTransGen_normalise hconv t
  · rintro ⟨u, hsu, htu⟩
    rw [normalise_eq_of_reflTransGen hconv hsu, normalise_eq_of_reflTransGen hconv htu]

/-- Church–Rosser equivalence (`main.tex:270-272`): two ground terms have the same normal form iff
they lie in the equivalence closure `Relation.EqvGen rw` (via `Relation.confluent_iff_churchRosser`
from `Cslib`). -/
theorem normalise_eq_iff_eqvGen (hconv : Relation.Convergent rw) (s t : GroundTerm L) :
    normalise hconv s = normalise hconv t ↔ Relation.EqvGen rw s t := by
  rw [normalise_eq_iff_join hconv s t]
  constructor
  · exact fun h ↦ Relation.join_reflTransGen_le_eqvGen _ _ h
  · exact Relation.confluent_iff_churchRosser.mp hconv.to_confluent

/-- Computable normalisation via well-founded recursion (`main.tex:224-225, 240-243`): given a
terminating rewrite relation `rw` and a computable one-step finder `step` returning `some u` for a
valid step `rw t u` and `none` only at normal forms, iterate `step` until a fixed point. -/
public def computeNormalForm (ht : Relation.Terminating rw)
    (step : GroundTerm L → Option (GroundTerm L))
    (hstep : ∀ t u, step t = some u → rw t u) :
    GroundTerm L → GroundTerm L :=
  ht.fix fun t rec ↦
    match h : step t with
    | none => t
    | some u => rec u (hstep t u h)

/-- Every ground term rewrites in finitely many steps to `computeNormalForm ht step hstep t`. -/
theorem reflTransGen_computeNormalForm (ht : Relation.Terminating rw)
    (step : GroundTerm L → Option (GroundTerm L))
    (hstep : ∀ t u, step t = some u → rw t u) (t : GroundTerm L) :
    Relation.ReflTransGen rw t (computeNormalForm ht step hstep t) := by
  induction t using ht.induction with
  | h t ih =>
    rw [computeNormalForm, WellFounded.fix_eq]
    split
    · exact .refl
    · rename_i u h
      exact Relation.ReflTransGen.head (hstep t u h) (ih u (hstep t u h))

/-- When `step` returns `none` only on normal forms, `computeNormalForm` produces a normal form. -/
theorem normal_computeNormalForm (ht : Relation.Terminating rw)
    (step : GroundTerm L → Option (GroundTerm L))
    (hstep : ∀ t u, step t = some u → rw t u)
    (hcomplete : ∀ t, step t = none → Relation.Normal rw t) (t : GroundTerm L) :
    Relation.Normal rw (computeNormalForm ht step hstep t) := by
  induction t using ht.induction with
  | h t ih =>
    rw [computeNormalForm, WellFounded.fix_eq]
    split
    · rename_i h
      exact hcomplete t h
    · rename_i u h
      exact ih u (hstep t u h)

/-- Under convergence, any sound and complete computable normalisation strategy computes the exact
unique normal form `normalise hconv t` (`main.tex:245-248`). -/
theorem computeNormalForm_eq_normalise (hconv : Relation.Convergent rw)
    (step : GroundTerm L → Option (GroundTerm L))
    (hstep : ∀ t u, step t = some u → rw t u)
    (hcomplete : ∀ t, step t = none → Relation.Normal rw t) (t : GroundTerm L) :
    computeNormalForm hconv.to_terminating step hstep t = normalise hconv t :=
  (normalise_eq_of_reflTransGen_normal hconv
    (reflTransGen_computeNormalForm hconv.to_terminating step hstep t)
    (normal_computeNormalForm hconv.to_terminating step hstep hcomplete t)).symm

end Normalisation

/-! ### Explicit Equality Herbrand Model (`main.tex:262-280`) -/

section HerbrandModel

variable {L : Language.{u, v}} {rw : GroundTerm L → GroundTerm L → Prop}

/-- The normal-form equivalence relation `{(s, t) | ⟦s⟧ = ⟦t⟧}` on the Herbrand universe
(`main.tex:262-263`). -/
@[expose] public def normalFormSetoid (hconv : Relation.Convergent rw) :
    Setoid (GroundTerm L) where
  r s t := normalise hconv s = normalise hconv t
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Normal-form equivalence is a congruence on the Herbrand term structure whenever `rw` is
context-closed, yielding a `FirstOrder.Language.Prestructure` (`Mathlib.ModelTheory.Quotients`). -/
@[expose, instance_reducible]
public def normalFormPrestructure (hconv : Relation.Convergent rw) (hctx : ContextClosed rw) :
    L.Prestructure (normalFormSetoid hconv) where
  toStructure := herbrandStructure L
  fun_equiv {n} f x y hxy := by
    change normalise hconv (Term.func f x) = normalise hconv (Term.func f y)
    have hx : Relation.ReflTransGen rw (Term.func f x)
        (Term.func f (fun i ↦ normalise hconv (x i))) :=
      ContextClosed.reflTransGen_func hctx f (fun i ↦ reflTransGen_normalise hconv (x i))
    have hy : Relation.ReflTransGen rw (Term.func f y)
        (Term.func f (fun i ↦ normalise hconv (y i))) :=
      ContextClosed.reflTransGen_func hctx f (fun i ↦ reflTransGen_normalise hconv (y i))
    have hfun : (fun i ↦ normalise hconv (x i)) = (fun i ↦ normalise hconv (y i)) :=
      funext fun i ↦ hxy i
    rw [normalise_eq_of_reflTransGen hconv hx, normalise_eq_of_reflTransGen hconv hy, hfun]
  rel_equiv _ _ _ := rfl

/-- The explicit equality Herbrand model `D / ≈` induced by a convergent ground rewrite relation
(`main.tex:262-264`). -/
public abbrev HerbrandModel (hconv : Relation.Convergent rw) : Type u :=
  Quotient (normalFormSetoid hconv)

/-- Canonical projection from the Herbrand universe into `HerbrandModel hconv`. -/
@[expose] public def HerbrandModel.mk (hconv : Relation.Convergent rw) (t : GroundTerm L) :
    HerbrandModel hconv :=
  Quotient.mk (normalFormSetoid hconv) t

/-- Two ground terms denote the same element of `HerbrandModel hconv` iff they have the same normal
form. -/
theorem HerbrandModel.mk_eq_iff (hconv : Relation.Convergent rw) (s t : GroundTerm L) :
    HerbrandModel.mk hconv s = HerbrandModel.mk hconv t ↔
      normalise hconv s = normalise hconv t :=
  Quotient.eq (r := normalFormSetoid hconv)

/-- Every element of `HerbrandModel hconv` is represented by some ground term. -/
theorem HerbrandModel.exists_rep (hconv : Relation.Convergent rw) (x : HerbrandModel hconv) :
    ∃ t : GroundTerm L, HerbrandModel.mk hconv t = x :=
  Quotient.exists_rep x

/-- The canonical `L.Structure` on `HerbrandModel hconv`, built via
`FirstOrder.Language.quotientStructure` (`Mathlib.ModelTheory.Quotients`). -/
@[instance_reducible]
public def herbrandModelStructure (hconv : Relation.Convergent rw) (hctx : ContextClosed rw) :
    L.Structure (HerbrandModel hconv) :=
  @FirstOrder.Language.quotientStructure L (GroundTerm L) (normalFormSetoid hconv)
    (normalFormPrestructure hconv hctx)

/-- Function symbols in `HerbrandModel hconv` act on quotient representatives by syntactic term
formation. -/
theorem HerbrandModel.funMap_mk (hconv : Relation.Convergent rw) (hctx : ContextClosed rw)
    {n : ℕ} (f : L.Functions n) (ts : Fin n → GroundTerm L) :
    @Structure.funMap L (HerbrandModel hconv) (herbrandModelStructure hconv hctx) n f
      (fun i ↦ HerbrandModel.mk hconv (ts i)) =
    HerbrandModel.mk hconv (Term.func f ts) := by
  let _ := normalFormPrestructure hconv hctx
  exact FirstOrder.Language.funMap_quotient_mk' (normalFormSetoid hconv) f ts

/-- Evaluating any open term `t` under an assignment `i ↦ mk (σ i)` yields `mk (t.subst σ)`. -/
theorem HerbrandModel.realize_mk (hconv : Relation.Convergent rw) (hctx : ContextClosed rw)
    {V : Type w} (t : L.Term V) (σ : V → GroundTerm L) :
    @Term.realize L (HerbrandModel hconv) (herbrandModelStructure hconv hctx) V
      (fun i ↦ HerbrandModel.mk hconv (σ i)) t =
    HerbrandModel.mk hconv (t.subst σ) := by
  let _ := normalFormPrestructure hconv hctx
  have h := FirstOrder.Language.Term.realize_quotient_mk' (normalFormSetoid hconv) t σ
  simpa [normalFormPrestructure, HerbrandModel.mk] using h

/-- Every relation symbol is interpreted as `False` in `HerbrandModel hconv`. -/
theorem HerbrandModel.relMap_iff_false (hconv : Relation.Convergent rw) (hctx : ContextClosed rw)
    {n : ℕ} (r : L.Relations n) (xs : Fin n → HerbrandModel hconv) :
    @Structure.RelMap L (HerbrandModel hconv) (herbrandModelStructure hconv hctx) n r xs ↔ False :=
  by
  let _ := normalFormPrestructure hconv hctx
  choose ts hts using fun i ↦ HerbrandModel.exists_rep hconv (xs i)
  have hxs : xs = fun i ↦ HerbrandModel.mk hconv (ts i) := funext fun i ↦ (hts i).symm
  rw [hxs]
  exact FirstOrder.Language.relMap_quotient_mk' (normalFormSetoid hconv) r ts

/-- Ground term evaluation (`main.tex:275-276`): any ground term `t` evaluates in
`HerbrandModel hconv` to its own equivalence class `mk t` (equivalently `mk ⟦t⟧`). -/
theorem HerbrandModel.realize_ground (hconv : Relation.Convergent rw) (hctx : ContextClosed rw)
    (t : GroundTerm L) :
    @Term.realize L (HerbrandModel hconv) (herbrandModelStructure hconv hctx) Empty Empty.elim t =
      HerbrandModel.mk hconv t := by
  have hempty : (Empty.elim : Empty → HerbrandModel hconv) =
      fun i ↦ HerbrandModel.mk hconv (Empty.elim i) := funext fun e ↦ Empty.elim e
  have hsubst : t.subst (Empty.elim : Empty → GroundTerm L) = t := by
    induction t with
    | var e => exact Empty.elim e
    | func f ts ih =>
      simp only [Term.subst]
      congr 1
      funext i
      exact ih i
  rw [hempty, HerbrandModel.realize_mk hconv hctx t Empty.elim, hsubst]

/-- Ground equations are decided by normalisation (`main.tex:275-276`): `s` and `t` denote the
same element of `HerbrandModel hconv` iff `normalise hconv s = normalise hconv t`. -/
theorem HerbrandModel.realize_ground_eq_iff (hconv : Relation.Convergent rw)
    (hctx : ContextClosed rw) (s t : GroundTerm L) :
    (@Term.realize L (HerbrandModel hconv) (herbrandModelStructure hconv hctx) Empty Empty.elim s =
      @Term.realize L (HerbrandModel hconv) (herbrandModelStructure hconv hctx) Empty
        Empty.elim t) ↔
    normalise hconv s = normalise hconv t := by
  rw [HerbrandModel.realize_ground, HerbrandModel.realize_ground, HerbrandModel.mk_eq_iff]

/-- A universally quantified equation holds in `HerbrandModel hconv` iff every ground instance
normalises both sides to the same normal form. -/
theorem HerbrandModel.satisfies_equation_iff (hconv : Relation.Convergent rw)
    (hctx : ContextClosed rw) {V : Type w} (eq : Equation L V) :
    @Equation.Satisfied L V eq (HerbrandModel hconv) (herbrandModelStructure hconv hctx) ↔
      ∀ σ : V → GroundTerm L, normalise hconv (eq.lhs.subst σ) = normalise hconv (eq.rhs.subst σ) :=
  by
  let _ := herbrandModelStructure hconv hctx
  constructor
  · intro h σ
    have hinst := h (fun x ↦ HerbrandModel.mk hconv (σ x))
    rw [HerbrandModel.realize_mk, HerbrandModel.realize_mk, HerbrandModel.mk_eq_iff] at hinst
    exact hinst
  · intro h ρ
    choose σ hσ using fun x ↦ HerbrandModel.exists_rep hconv (ρ x)
    have hρ : ρ = fun x ↦ HerbrandModel.mk hconv (σ x) := funext fun x ↦ (hσ x).symm
    rw [hρ, HerbrandModel.realize_mk, HerbrandModel.realize_mk, HerbrandModel.mk_eq_iff]
    exact h σ

/-- A ground disequation holds in `HerbrandModel hconv` iff its two sides have distinct normal
forms (`main.tex:264-266`). -/
theorem HerbrandModel.satisfies_disequation_iff (hconv : Relation.Convergent rw)
    (hctx : ContextClosed rw) (d : GroundDisequation L) :
    @GroundDisequation.Satisfied L d (HerbrandModel hconv) (herbrandModelStructure hconv hctx) ↔
      normalise hconv d.lhs ≠ normalise hconv d.rhs :=
  not_congr (HerbrandModel.realize_ground_eq_iff hconv hctx d.lhs d.rhs)

/-! ### Equivalent concrete normal-form carrier model -/

/-- The explicit carrier of irreducible (normal-form) ground terms `{t // Relation.Normal rw t}`. -/
public abbrev NormalFormModel (rw : GroundTerm L → GroundTerm L → Prop) : Type u :=
  { t : GroundTerm L // Relation.Normal rw t }

/-- Explicit `L.Structure` on normal forms where each function symbol evaluates by applying the
constructor and normalising (`main.tex:275-276`). -/
@[instance_reducible]
public noncomputable def normalFormModelStructure (hconv : Relation.Convergent rw) :
    L.Structure (NormalFormModel rw) where
  funMap f xs := ⟨normalise hconv (Term.func f (fun i ↦ (xs i).val)), normal_normalise hconv _⟩
  RelMap _ _ := False

/-- Canonical `L`-structure isomorphism between the quotient Herbrand model `HerbrandModel hconv`
and the concrete normal-form model `NormalFormModel rw`. -/
public noncomputable def herbrandModelEquivNormalFormModel (hconv : Relation.Convergent rw)
    (hctx : ContextClosed rw) :
    @FirstOrder.Language.Equiv L (HerbrandModel hconv) (NormalFormModel rw)
      (herbrandModelStructure hconv hctx) (normalFormModelStructure hconv) :=
  let _ : L.Structure (HerbrandModel hconv) := herbrandModelStructure hconv hctx
  let _ : L.Structure (NormalFormModel rw) := normalFormModelStructure hconv
  { toFun := Quotient.lift (fun t ↦ ⟨normalise hconv t, normal_normalise hconv t⟩)
      (fun _ _ h ↦ Subtype.ext h)
    invFun := fun n ↦ HerbrandModel.mk hconv n.val
    left_inv := fun x ↦ by
      rcases HerbrandModel.exists_rep hconv x with ⟨t, rfl⟩
      change HerbrandModel.mk hconv (normalise hconv t) = HerbrandModel.mk hconv t
      rw [HerbrandModel.mk_eq_iff, normalise_normalise]
    right_inv := fun n ↦ by
      apply Subtype.ext
      exact normalise_eq_self_of_normal hconv n.property
    map_fun' := fun {n} f xs ↦ by
      choose ts hts using fun i ↦ HerbrandModel.exists_rep hconv (xs i)
      have hxs : xs = fun i ↦ HerbrandModel.mk hconv (ts i) := funext fun i ↦ (hts i).symm
      rw [hxs, HerbrandModel.funMap_mk hconv hctx f ts]
      apply Subtype.ext
      change normalise hconv (Term.func f ts) =
        normalise hconv (Term.func f (fun i ↦ normalise hconv (ts i)))
      have hred : Relation.ReflTransGen rw (Term.func f ts)
          (Term.func f (fun i ↦ normalise hconv (ts i))) :=
        ContextClosed.reflTransGen_func hctx f (fun i ↦ reflTransGen_normalise hconv (ts i))
      exact normalise_eq_of_reflTransGen hconv hred
    map_rel' := fun r xs ↦ by
      rw [HerbrandModel.relMap_iff_false hconv hctx r xs]
      exact Iff.rfl }

end HerbrandModel

/-! ### Main Model-Soundness and Uniqueness Theorems (Section 3, `main.tex:264-277`) -/

section Soundness

variable {L : Language.{u, v}} {V : Type w}

/-- Every equation derivable in Birkhoff equational logic from `E` holds in the Herbrand model
induced by a ground-confluent ordered rewrite system `(E, ord)` (`main.tex:267-273`). -/
theorem herbrandModel_satisfies_derivable_of_ordered {E : Set (Equation L V)}
    {ord : GroundTermOrdering L}
    (hconf : Relation.Confluent (OrderedRewrite E ord.lt))
    {eq : Equation L V} (hderiv : EqDerivable E eq.lhs eq.rhs) :
    let hconv : Relation.Convergent (OrderedRewrite E ord.lt) :=
      ⟨hconf, orderedRewrite_terminating E ord⟩
    @Equation.Satisfied L V eq (HerbrandModel hconv)
      (herbrandModelStructure hconv (orderedRewrite_contextClosed E ord.lt)) := by
  intro hconv
  rw [HerbrandModel.satisfies_equation_iff]
  intro σ
  rw [normalise_eq_iff_eqvGen, eqvGen_orderedRewrite_eq_groundEqStep E ord]
  exact hderiv.sound_groundEqStep σ

/-- Main Explicit Model Theorem for unfailing completion / ordered saturation (Section 3,
`main.tex:211-277`): given input axioms `Γ`, a ground disequation `d`, a saturated equation set `E`
preserving the equational theory of `Γ`, and a ground term ordering `ord` such that
`OrderedRewrite E ord.lt` is ground-confluent and `⟦d.lhs⟧ ≠ ⟦d.rhs⟧`, the explicit Herbrand model
satisfies every equation in `Γ` and every equation in `E`, while also satisfying `d`. -/
theorem explicit_countermodel_of_ordered_saturation {Γ E : Set (Equation L V)}
    {ord : GroundTermOrdering L} {d : GroundDisequation L}
    (hconf : Relation.Confluent (OrderedRewrite E ord.lt))
    (hΓ : ∀ eq ∈ Γ, EqDerivable E eq.lhs eq.rhs)
    (hd : normalise ⟨hconf, orderedRewrite_terminating E ord⟩ d.lhs ≠
      normalise ⟨hconf, orderedRewrite_terminating E ord⟩ d.rhs) :
    let hconv : Relation.Convergent (OrderedRewrite E ord.lt) :=
      ⟨hconf, orderedRewrite_terminating E ord⟩
    let _ : L.Structure (HerbrandModel hconv) :=
      herbrandModelStructure hconv (orderedRewrite_contextClosed E ord.lt)
    EquationSetSatisfied Γ (HerbrandModel hconv) ∧
      EquationSetSatisfied E (HerbrandModel hconv) ∧
      d.Satisfied (HerbrandModel hconv) := by
  intro hconv
  let _ : L.Structure (HerbrandModel hconv) :=
    herbrandModelStructure hconv (orderedRewrite_contextClosed E ord.lt)
  refine ⟨?_, ?_, ?_⟩
  · intro eq heq
    exact herbrandModel_satisfies_derivable_of_ordered hconf (hΓ eq heq)
  · intro eq heq
    exact herbrandModel_satisfies_derivable_of_ordered hconf (EqDerivable.ax heq)
  · exact (HerbrandModel.satisfies_disequation_iff hconv
      (orderedRewrite_contextClosed E ord.lt) d).mpr hd

/-- Every equation derivable from a ground-convergent directed rewrite system `R` holds in its
explicit Herbrand model (Sections 4–5). -/
theorem herbrandModel_satisfies_derivable_of_directed {R : Set (Equation L V)}
    (hconv : Relation.Convergent (DirectedRewrite R))
    {eq : Equation L V} (hderiv : EqDerivable R eq.lhs eq.rhs) :
    @Equation.Satisfied L V eq (HerbrandModel hconv)
      (herbrandModelStructure hconv (directedRewrite_contextClosed R)) := by
  rw [HerbrandModel.satisfies_equation_iff]
  intro σ
  rw [normalise_eq_iff_eqvGen, eqvGen_directedRewrite_eq_groundEqStep R]
  exact hderiv.sound_groundEqStep σ

/-- Main Explicit Model Theorem for ground-convergent directed rewrite systems (Sections 4–5):
given input axioms `Γ`, ground disequation `d`, and a ground-convergent directed rewrite system `R`
deriving `Γ` with `⟦d.lhs⟧ ≠ ⟦d.rhs⟧`, the explicit Herbrand model satisfies `Γ`, `R`, and `d`. -/
theorem explicit_countermodel_of_directed_saturation {Γ R : Set (Equation L V)}
    {d : GroundDisequation L}
    (hconv : Relation.Convergent (DirectedRewrite R))
    (hΓ : ∀ eq ∈ Γ, EqDerivable R eq.lhs eq.rhs)
    (hd : normalise hconv d.lhs ≠ normalise hconv d.rhs) :
    let _ : L.Structure (HerbrandModel hconv) :=
      herbrandModelStructure hconv (directedRewrite_contextClosed R)
    EquationSetSatisfied Γ (HerbrandModel hconv) ∧
      EquationSetSatisfied R (HerbrandModel hconv) ∧
      d.Satisfied (HerbrandModel hconv) := by
  let _ : L.Structure (HerbrandModel hconv) :=
    herbrandModelStructure hconv (directedRewrite_contextClosed R)
  refine ⟨?_, ?_, ?_⟩
  · intro eq heq
    exact herbrandModel_satisfies_derivable_of_directed hconv (hΓ eq heq)
  · intro eq heq
    exact herbrandModel_satisfies_derivable_of_directed hconv (EqDerivable.ax heq)
  · exact (HerbrandModel.satisfies_disequation_iff hconv
      (directedRewrite_contextClosed R) d).mpr hd

/-- Uniqueness of the induced Herbrand model (`main.tex:277`): any two context-closed convergent
ground rewrite relations with the same equivalence closure induce canonically `L`-isomorphic
Herbrand models. -/
public def herbrandModelEquivOfEqvGenEq {rw₁ rw₂ : GroundTerm L → GroundTerm L → Prop}
    (hconv₁ : Relation.Convergent rw₁) (hconv₂ : Relation.Convergent rw₂)
    (hctx₁ : ContextClosed rw₁) (hctx₂ : ContextClosed rw₂)
    (heqv : Relation.EqvGen rw₁ = Relation.EqvGen rw₂) :
    @FirstOrder.Language.Equiv L (HerbrandModel hconv₁) (HerbrandModel hconv₂)
      (herbrandModelStructure hconv₁ hctx₁) (herbrandModelStructure hconv₂ hctx₂) :=
  let _ : L.Structure (HerbrandModel hconv₁) := herbrandModelStructure hconv₁ hctx₁
  let _ : L.Structure (HerbrandModel hconv₂) := herbrandModelStructure hconv₂ hctx₂
  { toFun := Quotient.lift (HerbrandModel.mk hconv₂) fun s t hst ↦ by
      change normalise hconv₁ s = normalise hconv₁ t at hst
      rw [HerbrandModel.mk_eq_iff, normalise_eq_iff_eqvGen, ← heqv, ← normalise_eq_iff_eqvGen]
      exact hst
    invFun := Quotient.lift (HerbrandModel.mk hconv₁) fun s t hst ↦ by
      change normalise hconv₂ s = normalise hconv₂ t at hst
      rw [HerbrandModel.mk_eq_iff, normalise_eq_iff_eqvGen, heqv, ← normalise_eq_iff_eqvGen]
      exact hst
    left_inv := fun x ↦ by
      rcases HerbrandModel.exists_rep hconv₁ x with ⟨t, rfl⟩
      rfl
    right_inv := fun x ↦ by
      rcases HerbrandModel.exists_rep hconv₂ x with ⟨t, rfl⟩
      rfl
    map_fun' := fun {n} f xs ↦ by
      choose ts hts using fun i ↦ HerbrandModel.exists_rep hconv₁ (xs i)
      have hxs : xs = fun i ↦ HerbrandModel.mk hconv₁ (ts i) := funext fun i ↦ (hts i).symm
      rw [hxs, HerbrandModel.funMap_mk hconv₁ hctx₁ f ts]
      change HerbrandModel.mk hconv₂ (Term.func f ts) = _
      rw [← HerbrandModel.funMap_mk hconv₂ hctx₂ f ts]
      rfl
    map_rel' := fun r xs ↦ by
      rw [HerbrandModel.relMap_iff_false hconv₁ hctx₁ r xs,
        HerbrandModel.relMap_iff_false hconv₂ hctx₂ r _] }

/-- Uniqueness for ordered saturations (`main.tex:277`): a saturated equation set `E` induces a
unique equality Herbrand model up to canonical `L`-isomorphism, even across distinct ground term
orderings `ord₁, ord₂` under which `E` is ground-confluent. -/
public def herbrandModelUniqueOfOrdered {E : Set (Equation L V)}
    {ord₁ ord₂ : GroundTermOrdering L}
    (hconf₁ : Relation.Confluent (OrderedRewrite E ord₁.lt))
    (hconf₂ : Relation.Confluent (OrderedRewrite E ord₂.lt)) :
    let hconv₁ : Relation.Convergent (OrderedRewrite E ord₁.lt) :=
      ⟨hconf₁, orderedRewrite_terminating E ord₁⟩
    let hconv₂ : Relation.Convergent (OrderedRewrite E ord₂.lt) :=
      ⟨hconf₂, orderedRewrite_terminating E ord₂⟩
    @FirstOrder.Language.Equiv L (HerbrandModel hconv₁) (HerbrandModel hconv₂)
      (herbrandModelStructure hconv₁ (orderedRewrite_contextClosed E ord₁.lt))
      (herbrandModelStructure hconv₂ (orderedRewrite_contextClosed E ord₂.lt)) :=
  herbrandModelEquivOfEqvGenEq
    ⟨hconf₁, orderedRewrite_terminating E ord₁⟩
    ⟨hconf₂, orderedRewrite_terminating E ord₂⟩
    (orderedRewrite_contextClosed E ord₁.lt)
    (orderedRewrite_contextClosed E ord₂.lt)
    ((eqvGen_orderedRewrite_eq_groundEqStep E ord₁).trans
      (eqvGen_orderedRewrite_eq_groundEqStep E ord₂).symm)

end Soundness

end Papers.arxiv_2602_16324
