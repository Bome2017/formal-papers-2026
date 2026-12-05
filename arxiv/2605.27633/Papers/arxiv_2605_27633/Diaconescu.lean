module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernardo Alonso, "Four Paradoxes and a
   Proof Assistant: Burali-Forti, Diaconescu, Reynolds, and Hurkens in the coq-paradoxes
   library", arXiv:2605.27633, https://arxiv.org/abs/2605.27633. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Diaconescu's Theorem: Choice Implies Excluded Middle (`diaconescu.v`)

This module formalizes Section 4 (`sec:diaconescu`, `main.tex:154–195`) of `arXiv:2605.27633`,
corresponding to `diaconescu.v` in `coq-paradoxes` (Werner's 1997 CIC formulation of Diaconescu's
1975 theorem).

All derivations of excluded middle (`em_of_tChoice`, `em_of_tChoice_univ`, `em_of_tChoiceRep`,
`em_of_tChoiceRep_univ`, and the computational `Set`-level `em_set_of_tChoiceSet`) are proved
constructively with zero axioms. In addition, we prove classical inhabitation witnesses
(`tChoice_classical`, `tChoiceRep_classical`, `tChoiceSet_classical`) under standard Lean axioms
(`Classical.choice`, `Quot.sound`), confirming joint non-vacuity of the choice hypotheses in
classical Lean 4.

## Main definitions

- `Papers.arxiv_2605_27633.EquivRel`: Equivalence relation predicate (`EquivRel`,
  `main.tex:161–164`), realized directly via Lean's canonical `Equivalence`.
- `Papers.arxiv_2605_27633.TChoice`: Typed choice of representatives for equivalence relations
  (`Tchoice`, `main.tex:169–175`), generalized universe-polymorphically to `Type u` (`u = 0` is
  Coq's `Set`).
- `Papers.arxiv_2605_27633.DiaconescuRel`: The inductive relation on `Bool` collapsing `true`
  and `false` iff `P` holds (`rel`, `main.tex:181–184`).
- `Papers.arxiv_2605_27633.ExcludedMiddle`: The law of excluded middle `∀ P : Prop, P ∨ ¬ P`.
- `Papers.arxiv_2605_27633.TChoiceRep`: Existential system-of-representatives choice variant
  (`TTDiaconescu2`, `main.tex:194`).
- `Papers.arxiv_2605_27633.TChoiceSet`: Computational `Set`-level choice variant returning a
  sigma-bundled function (`main.tex:192, 323`).

## Main results

- `Papers.arxiv_2605_27633.diaconescuRel_symm`, `diaconescuRel_trans`,
  `diaconescuRel_equivalence`: `DiaconescuRel P` is an equivalence relation (`rel_sym`,
  `rel_trans`, `rel_equiv`, `main.tex:186`).
- `Papers.arxiv_2605_27633.em_of_tChoice`: `TChoice.{0}` implies excluded middle (`EM`,
  `main.tex:188`), and `em_of_tChoice_univ` generalizes to arbitrary `Type u`.
- `Papers.arxiv_2605_27633.tChoice_implies_tChoiceRep`: A choice function yields a system of
  representatives (`main.tex:194`).
- `Papers.arxiv_2605_27633.em_of_tChoiceRep`: Existential choice `TChoiceRep.{0}` implies
  excluded middle (`TTDiaconescu2`, `main.tex:194`).
- `Papers.arxiv_2605_27633.em_set_of_tChoiceSet`: Computational `Set`-level choice implies
  `Set`-level excluded middle `∀ P : Prop, PSum P (¬ P)` (`main.tex:192, 323`).
-/

public section

namespace Papers.arxiv_2605_27633

universe u

/-- Equivalence relation on `A` (`EquivRel` in `diaconescu.v`, `main.tex:161–164`), realized
directly by Lean's canonical `Equivalence`. -/
public abbrev EquivRel {A : Type u} (R : A → A → Prop) : Prop := Equivalence R

/-- Typed axiom of choice on equivalence relations (`Tchoice` in `diaconescu.v`,
`main.tex:169–175`), stated universe-polymorphically over `Type u` (with `u = 0` matching Coq's
`Set`). -/
public def TChoice : Prop :=
  ∀ (A : Type u) (R : A → A → Prop),
    Equivalence R →
    ∃ f : A → A, (∀ x : A, R x (f x)) ∧ (∀ x y : A, R x y → f x = f y)

/-- The inductive equivalence relation on `Bool` parameterized by a proposition `P : Prop`
(`Inductive rel : bool -> bool -> Prop` in `diaconescu.v`, `main.tex:181–184`). Two booleans are
related either by reflexivity (`rrefl`) or whenever `P` holds (`rel2`). -/
public inductive DiaconescuRel (P : Prop) : Bool → Bool → Prop where
  | rrefl (b : Bool) : DiaconescuRel P b b
  | rel2 (b c : Bool) : P → DiaconescuRel P b c

/-- Reflexivity of `DiaconescuRel P`. -/
public theorem diaconescuRel_refl (P : Prop) (b : Bool) : DiaconescuRel P b b :=
  DiaconescuRel.rrefl b

/-- Symmetry of `DiaconescuRel P` (`rel_sym` in `diaconescu.v`, `main.tex:186`). -/
public theorem diaconescuRel_symm {P : Prop} {b c : Bool}
    (h : DiaconescuRel P b c) : DiaconescuRel P c b := by
  cases h with
  | rrefl => exact DiaconescuRel.rrefl _
  | rel2 _ hp => exact DiaconescuRel.rel2 c b hp

/-- Transitivity of `DiaconescuRel P` (`rel_trans` in `diaconescu.v`, `main.tex:186`). -/
public theorem diaconescuRel_trans {P : Prop} {a b c : Bool}
    (hab : DiaconescuRel P a b) (hbc : DiaconescuRel P b c) : DiaconescuRel P a c := by
  cases hab with
  | rrefl => exact hbc
  | rel2 _ hp => exact DiaconescuRel.rel2 a c hp

/-- `DiaconescuRel P` is an equivalence relation on `Bool` (`rel_equiv` in `diaconescu.v`,
`main.tex:186`). -/
public theorem diaconescuRel_equivalence (P : Prop) : Equivalence (DiaconescuRel P) :=
  ⟨diaconescuRel_refl P, diaconescuRel_symm, diaconescuRel_trans⟩

/-- Semantic characterization: `true` and `false` are related by `DiaconescuRel P` iff `P`
holds. -/
public theorem diaconescuRel_true_false_iff (P : Prop) :
    DiaconescuRel P true false ↔ P := by
  constructor
  · intro h
    cases h with
    | rel2 _ hp => exact hp
  · intro hp
    exact DiaconescuRel.rel2 true false hp

/-- The law of excluded middle (`∀ P : Prop, P ∨ ¬ P`, `main.tex:188`). -/
public def ExcludedMiddle : Prop := ∀ P : Prop, P ∨ ¬ P

/-- Diaconescu's theorem (`EM` in `diaconescu.v`, `main.tex:188`): typed choice `TChoice.{0}` on
`Type` (`Set`) entails the law of excluded middle `ExcludedMiddle` (`∀ P : Prop, P ∨ ¬ P`)
constructively with zero axioms. -/
public theorem em_of_tChoice (hc : TChoice.{0}) : ExcludedMiddle := by
  intro P
  rcases hc Bool (DiaconescuRel P) (diaconescuRel_equivalence P) with ⟨f, hrep, hext⟩
  by_cases heq : f true = f false
  · refine Or.inl ?_
    have htf : DiaconescuRel P true false :=
      diaconescuRel_trans (hrep true) (heq ▸ diaconescuRel_symm (hrep false))
    exact (diaconescuRel_true_false_iff P).mp htf
  · refine Or.inr fun hp ↦ heq (hext true false (DiaconescuRel.rel2 true false hp))

/-- Universe-polymorphic Diaconescu theorem: `TChoice.{u}` at any universe level `u` entails the
law of excluded middle constructively with zero axioms. -/
public theorem em_of_tChoice_univ (hc : TChoice.{u}) : ExcludedMiddle := by
  intro P
  let R : ULift.{u} Bool → ULift.{u} Bool → Prop := InvImage (DiaconescuRel P) ULift.down
  have hR : Equivalence R :=
    ⟨fun x ↦ diaconescuRel_refl P x.down,
     fun h ↦ diaconescuRel_symm h,
     fun h1 h2 ↦ diaconescuRel_trans h1 h2⟩
  rcases hc (ULift.{u} Bool) R hR with ⟨f, hrep, hext⟩
  by_cases heq : (f (ULift.up true)).down = (f (ULift.up false)).down
  · refine Or.inl ?_
    have htf : DiaconescuRel P true false :=
      diaconescuRel_trans (hrep (ULift.up true))
        (heq ▸ diaconescuRel_symm (hrep (ULift.up false)))
    exact (diaconescuRel_true_false_iff P).mp htf
  · refine Or.inr fun hp ↦ ?_
    have hf : f (ULift.up true) = f (ULift.up false) :=
      hext (ULift.up true) (ULift.up false) (DiaconescuRel.rel2 true false hp)
    exact heq (congrArg ULift.down hf)

/-- Existential system-of-representatives choice principle (`TTDiaconescu2` in `diaconescu.v`,
`main.tex:194`): every equivalence relation admits a predicate `S : A → Prop` picking a unique
representative in each equivalence class. -/
public def TChoiceRep : Prop :=
  ∀ (A : Type u) (R : A → A → Prop),
    Equivalence R →
    ∃ S : A → Prop,
      (∀ x : A, ∃ y : A, R x y ∧ S y) ∧
      (∀ x y : A, S x → S y → R x y → x = y)

/-- A choice function on equivalence classes induces a system of representatives (`main.tex:194`),
proved constructively with zero axioms. -/
public theorem tChoice_implies_tChoiceRep (hc : TChoice.{u}) : TChoiceRep.{u} := by
  intro A R hR
  rcases hc A R hR with ⟨f, hrep, hext⟩
  refine ⟨fun y ↦ ∃ x : A, f x = y, ?_, ?_⟩
  · intro x
    exact ⟨f x, hrep x, x, rfl⟩
  · intro y1 y2 hy1 hy2 hrel
    rcases hy1 with ⟨x1, rfl⟩
    rcases hy2 with ⟨x2, rfl⟩
    exact hext x1 x2 (hR.trans (hrep x1) (hR.trans hrel (hR.symm (hrep x2))))

/-- Second Diaconescu variant (`TTDiaconescu2` in `diaconescu.v`, `main.tex:194`): existential
system-of-representatives choice `TChoiceRep.{0}` directly entails `ExcludedMiddle`
(`∀ P : Prop, P ∨ ¬ P`) constructively with zero axioms. -/
public theorem em_of_tChoiceRep (hc : TChoiceRep.{0}) : ExcludedMiddle := by
  intro P
  rcases hc Bool (DiaconescuRel P) (diaconescuRel_equivalence P) with ⟨S, hex, huniq⟩
  rcases hex true with ⟨y1, h1, hS1⟩
  rcases hex false with ⟨y2, h2, hS2⟩
  by_cases heq : y1 = y2
  · refine Or.inl ?_
    have htf : DiaconescuRel P true false :=
      diaconescuRel_trans h1 (heq ▸ diaconescuRel_symm h2)
    exact (diaconescuRel_true_false_iff P).mp htf
  · refine Or.inr fun hp ↦ heq (huniq y1 y2 hS1 hS2 (DiaconescuRel.rel2 y1 y2 hp))

/-- Universe-polymorphic second Diaconescu variant: `TChoiceRep.{u}` at any universe `u` entails
excluded middle constructively with zero axioms. -/
public theorem em_of_tChoiceRep_univ (hc : TChoiceRep.{u}) : ExcludedMiddle := by
  intro P
  let R : ULift.{u} Bool → ULift.{u} Bool → Prop := InvImage (DiaconescuRel P) ULift.down
  have hR : Equivalence R :=
    ⟨fun x ↦ diaconescuRel_refl P x.down,
     fun h ↦ diaconescuRel_symm h,
     fun h1 h2 ↦ diaconescuRel_trans h1 h2⟩
  rcases hc (ULift.{u} Bool) R hR with ⟨S, hex, huniq⟩
  rcases hex (ULift.up true) with ⟨y1, h1, hS1⟩
  rcases hex (ULift.up false) with ⟨y2, h2, hS2⟩
  by_cases heq : y1.down = y2.down
  · refine Or.inl ?_
    have htf : DiaconescuRel P true false :=
      diaconescuRel_trans h1 (heq ▸ diaconescuRel_symm h2)
    exact (diaconescuRel_true_false_iff P).mp htf
  · refine Or.inr fun hp ↦ ?_
    have hy : y1 = y2 := huniq y1 y2 hS1 hS2 (DiaconescuRel.rel2 y1.down y2.down hp)
    exact heq (congrArg ULift.down hy)

/-- Computational `Set`-level choice returning a choice function directly in `Type u`
(`main.tex:192, 323`), modeling `Tchoice` equipped with large elimination out of existence. -/
@[expose]
public def TChoiceSet : Type (u + 1) :=
  ∀ (A : Type u) (R : A → A → Prop),
    Equivalence R →
    {f : A → A // (∀ x : A, R x (f x)) ∧ (∀ x y : A, R x y → f x = f y)}

/-- Computational Diaconescu theorem (`main.tex:192, 323`): `TChoiceSet.{0}` yields `Set`-level
excluded middle `PSum P (¬ P)` (`{P} + {~ P}`) constructively with zero axioms. -/
public def em_set_of_tChoiceSet (hc : TChoiceSet.{0}) (P : Prop) : PSum P (¬ P) :=
  match hc Bool (DiaconescuRel P) (diaconescuRel_equivalence P) with
  | ⟨f, hrep, hext⟩ =>
    if heq : f true = f false then
      PSum.inl <|
        (diaconescuRel_true_false_iff P).mp
          (diaconescuRel_trans (hrep true) (heq ▸ diaconescuRel_symm (hrep false)))
    else
      PSum.inr fun hp ↦ heq (hext true false (DiaconescuRel.rel2 true false hp))

/-- Universe-polymorphic computational Diaconescu theorem: `TChoiceSet.{u}` yields `PSum P (¬ P)`
constructively with zero axioms. -/
public def em_set_of_tChoiceSet_univ (hc : TChoiceSet.{u}) (P : Prop) : PSum P (¬ P) :=
  let R : ULift.{u} Bool → ULift.{u} Bool → Prop := InvImage (DiaconescuRel P) ULift.down
  have hR : Equivalence R :=
    ⟨fun x ↦ diaconescuRel_refl P x.down,
     fun h ↦ diaconescuRel_symm h,
     fun h1 h2 ↦ diaconescuRel_trans h1 h2⟩
  match hc (ULift.{u} Bool) R hR with
  | ⟨f, hrep, hext⟩ =>
    if heq : (f (ULift.up true)).down = (f (ULift.up false)).down then
      PSum.inl <|
        (diaconescuRel_true_false_iff P).mp
          (diaconescuRel_trans (hrep (ULift.up true))
            (heq ▸ diaconescuRel_symm (hrep (ULift.up false))))
    else
      PSum.inr fun hp ↦
        heq (congrArg ULift.down
          (hext (ULift.up true) (ULift.up false) (DiaconescuRel.rel2 true false hp)))

/-- Non-vacuity witness under standard Lean axioms (`Classical.choice`, `Quot.sound`):
`TChoiceSet.{u}` is inhabited at every universe level via `Classical.choose` on quotient classes. -/
public noncomputable def tChoiceSet_classical : TChoiceSet.{u} := fun A R hR ↦
  let s : Setoid A := ⟨R, hR⟩
  let pick : @Quotient A s → A := fun q ↦ Classical.choose (@Quotient.exists_rep A s q)
  have hpick : ∀ x : A, R x (pick (@Quotient.mk A s x)) := fun x ↦ by
    have hq : @Quotient.mk A s (pick (@Quotient.mk A s x)) = @Quotient.mk A s x :=
      Classical.choose_spec (@Quotient.exists_rep A s (@Quotient.mk A s x))
    exact hR.symm (@Quotient.exact A s _ _ hq)
  ⟨fun x ↦ pick (@Quotient.mk A s x),
   hpick,
   fun x y hxy ↦ congrArg pick (@Quotient.sound A s x y hxy)⟩

/-- Non-vacuity witness under standard Lean axioms (`Classical.choice`, `Quot.sound`):
`TChoice.{u}` is inhabited at every universe level. -/
public theorem tChoice_classical : TChoice.{u} := fun A R hR ↦
  let res := tChoiceSet_classical A R hR
  ⟨res.val, res.property⟩

/-- Non-vacuity witness under standard Lean axioms (`Classical.choice`, `Quot.sound`):
`TChoiceRep.{u}` is inhabited at every universe level. -/
public theorem tChoiceRep_classical : TChoiceRep.{u} :=
  tChoice_implies_tChoiceRep tChoice_classical

end Papers.arxiv_2605_27633

end
