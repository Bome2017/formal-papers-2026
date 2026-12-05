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

public import Papers.arxiv_2605_27633.WellFounded

/-!
# Burali-Forti Paradox in System U (`BuraliForti.v`)

This module formalizes Section 3 (`sec:burali`, `main.tex:113–152`) of `arXiv:2605.27633`,
corresponding to `BuraliForti.v` in `coq-paradoxes` (Coquand's 1986 analysis of Girard's
paradox).

Given a type `A0 : Type u`, an encoding `i0 : ∀ X : Type u, (X → X → Prop) → A0`, and
morphism-level injectivity `inj`, we define the ordinal-embedding relation `Emb i0` on `A0`,
prove it is transitive and well-founded (`acc_emb`, `wf_emb`), construct the ordinal of all
ordinals `omega i0 := i0 A0 (Emb i0)` together with the initial-segment embedding `subEmbMap`,
prove `omega_refl : Emb i0 (omega i0) (omega i0)`, and deduce `burali_forti : False`
constructively with zero axioms.

We also formalize the closing record encoding `RelType : Type (u + 1)` (`main.tex:142–150`)
and prove that its constructor satisfies morphism-level injectivity across `Type u`
(`relType_inj`), exhibiting explicitly how universe stratification (`u < u + 1`) prevents
instantiating `burali_forti`.

## Main definitions

- `Papers.arxiv_2605_27633.RelMorphism`: Order-preserving map between relational structures
  (`morphism`, `main.tex:131`).
- `Papers.arxiv_2605_27633.Emb`: Strict initial-segment embedding relation (`emb`,
  `main.tex:133`).
- `Papers.arxiv_2605_27633.omega`: Universal code `i0 A0 (Emb i0)` (`Omega`, `main.tex:137`).
- `Papers.arxiv_2605_27633.SubEmb`: Strict initial segment `{x : A0 // Emb i0 x a}` (`sub a`,
  `main.tex:137`).
- `Papers.arxiv_2605_27633.subEmbMap`: Map sending `a` to the code of `SubEmb a` (`F`,
  `main.tex:137`).
- `Papers.arxiv_2605_27633.RelType`: Stratified record of a type and a binary relation
  (`Record A0`, `main.tex:143–144`).

## Main results

- `Papers.arxiv_2605_27633.acc_emb`: Accessibility transport into `Emb i0` (`ACC_emb`,
  `main.tex:135`).
- `Papers.arxiv_2605_27633.wf_emb`: Well-foundedness of `Emb i0` (`WF_emb`, `main.tex:135`).
- `Papers.arxiv_2605_27633.subEmbMap_emb_omega`: `Emb i0 (subEmbMap i0 a) (omega i0)`
  (`F_emb_Omega`, `main.tex:137`).
- `Papers.arxiv_2605_27633.subEmbMap_morphism`: `subEmbMap i0` is an order morphism
  (`F_morphism`, `main.tex:137`).
- `Papers.arxiv_2605_27633.omega_refl`: `Emb i0 (omega i0) (omega i0)` (`Omega_refl`,
  `main.tex:137`).
- `Papers.arxiv_2605_27633.burali_forti`: Burali-Forti contradiction (`Burali_Forti`,
  `main.tex:139`).
- `Papers.arxiv_2605_27633.relType_inj`: Morphism-level injectivity of `RelType.mk` across
  `Type u` (`main.tex:147`).
-/

public section

namespace Papers.arxiv_2605_27633

universe u v

/-- A relation-preserving map (`morphism` in `BuraliForti.v`, `main.tex:131`). -/
public def RelMorphism {X1 : Type u} (R1 : X1 → X1 → Prop)
    {X2 : Type v} (R2 : X2 → X2 → Prop) (f : X1 → X2) : Prop :=
  ∀ x y : X1, R1 x y → R2 (f x) (f y)

/-- Identity map is a relation morphism. -/
public theorem relMorphism_id {X : Type u} (R : X → X → Prop) : RelMorphism R R id :=
  fun _ _ h ↦ h

/-- Composition of relation morphisms is a relation morphism. -/
public theorem relMorphism_comp {X1 : Type u} {R1 : X1 → X1 → Prop}
    {X2 : Type u} {R2 : X2 → X2 → Prop} {X3 : Type u} {R3 : X3 → X3 → Prop}
    {f : X1 → X2} {g : X2 → X3}
    (hf : RelMorphism R1 R2 f) (hg : RelMorphism R2 R3 g) :
    RelMorphism R1 R3 (fun x ↦ g (f x)) :=
  fun _ _ h ↦ hg _ _ (hf _ _ h)

/-- Morphism-level injectivity hypothesis for an encoding `i0` of all binary relations on types
in `Type u` into a single type `A0 : Type u` (`inj` in `BuraliForti.v`, `main.tex:124–128`). -/
public def RelEncodingInj {A0 : Type u} (i0 : ∀ X : Type u, (X → X → Prop) → A0) : Prop :=
  ∀ (X1 : Type u) (R1 : X1 → X1 → Prop) (X2 : Type u) (R2 : X2 → X2 → Prop),
    i0 X1 R1 = i0 X2 R2 → ∃ f : X1 → X2, RelMorphism R1 R2 f

/-- Strict initial-segment embedding relation on `A0` (`emb` in `BuraliForti.v`,
`main.tex:133`). Two elements `x, y : A0` satisfy `Emb i0 x y` when `x = i0 X1 R1` for a
well-founded `(X1, R1)`, `y = i0 X2 R2`, and there exists an order morphism `f : X1 → X2`
strictly bounded above by some `maj : X2`. -/
public inductive Emb {A0 : Type u} (i0 : ∀ X : Type u, (X → X → Prop) → A0) :
    A0 → A0 → Prop where
  | mk {X1 : Type u} {R1 : X1 → X1 → Prop} (hwf1 : WellFounded R1)
      {X2 : Type u} {R2 : X2 → X2 → Prop} {x y : A0}
      (hx : x = i0 X1 R1) (hy : y = i0 X2 R2)
      (f : X1 → X2) (hmorph : RelMorphism R1 R2 f)
      (maj : X2) (hmaj : ∀ z : X1, R2 (f z) maj) :
      Emb i0 x y

section BuraliFortiParadox

variable {A0 : Type u} (i0 : ∀ X : Type u, (X → X → Prop) → A0)

/-- Transitivity of the embedding relation `Emb i0` under `RelEncodingInj i0`. -/
public theorem emb_trans (hinj : RelEncodingInj i0) {x y z : A0}
    (hxy : Emb i0 x y) (hyz : Emb i0 y z) : Emb i0 x z := by
  cases hxy with
  | mk hwf1 hx hy1 f1 hmorph1 _ _ =>
    cases hyz with
    | mk _ hy2 hz f2 hmorph2 maj2 hmaj2 =>
      have hyeq : i0 _ _ = i0 _ _ := hy1.symm.trans hy2
      rcases hinj _ _ _ _ hyeq with ⟨g, hmg⟩
      exact Emb.mk hwf1 hx hz (fun w ↦ f2 (g (f1 w)))
        (relMorphism_comp (relMorphism_comp hmorph1 hmg) hmorph2)
        maj2 (fun w ↦ hmaj2 (g (f1 w)))

/-- Accessibility transport into `Emb i0` (`ACC_emb` in `BuraliForti.v`, `main.tex:135`): if
`x : X` is accessible under `R` and `f : Y → X` is an order morphism strictly bounded by `x`,
then `i0 Y S` is accessible under `Emb i0`. -/
public theorem acc_emb (hinj : RelEncodingInj i0)
    {X : Type u} {R : X → X → Prop} {x : X} (hacc : Acc R x) :
    ∀ {Y : Type u} {S : Y → Y → Prop} (f : Y → X),
      RelMorphism S R f → (∀ y : Y, R (f y) x) → Acc (Emb i0) (i0 Y S) := by
  induction hacc with
  | intro x _ ih =>
    intro Y S f hmf hbound
    refine Acc.intro (i0 Y S) fun z hze ↦ ?_
    cases hze with
    | mk _ hz hy g hmg maj hmaj =>
      subst hz
      rcases hinj _ _ _ _ hy.symm with ⟨h, hmh⟩
      exact ih (f (h maj)) (hbound (h maj))
        (fun w ↦ f (h (g w)))
        (relMorphism_comp (relMorphism_comp hmg hmh) hmf)
        (fun w ↦ hmf _ _ (hmh _ _ (hmaj w)))

/-- Every code of a well-founded relation is accessible under `Emb i0`. -/
public theorem acc_emb_of_wf (hinj : RelEncodingInj i0)
    {X : Type u} {R : X → X → Prop} (hwf : WellFounded R) :
    Acc (Emb i0) (i0 X R) := by
  refine Acc.intro (i0 X R) fun z hze ↦ ?_
  cases hze with
  | mk _ hz hy g hmg maj hmaj =>
    subst hz
    rcases hinj _ _ _ _ hy.symm with ⟨h, hmh⟩
    exact acc_emb i0 hinj (hwf.apply (h maj))
      (fun w ↦ h (g w))
      (relMorphism_comp hmg hmh)
      (fun w ↦ hmh _ _ (hmaj w))

/-- The embedding relation `Emb i0` is well-founded on `A0` (`WF_emb` in `BuraliForti.v`,
`main.tex:135`). -/
public theorem wf_emb (hinj : RelEncodingInj i0) : WellFounded (Emb i0) := by
  refine WellFounded.intro fun a ↦ Acc.intro a fun z hze ↦ ?_
  cases hze with
  | mk hwf1 hz _ _ _ _ _ =>
    subst hz
    exact acc_emb_of_wf i0 hinj hwf1

/-- The code of `(A0, Emb i0)` inside `A0` (`Omega := i0 A0 emb` in `BuraliForti.v`,
`main.tex:137`). -/
public def omega : A0 := i0 A0 (Emb i0)

/-- The type of strict `Emb i0`-predecessors of `a : A0` (`sub a` in `BuraliForti.v`,
`main.tex:137`). -/
public abbrev SubEmb (a : A0) : Type u := {x : A0 // Emb i0 x a}

/-- The restricted embedding relation on `SubEmb a` (`Rof _ _ emb witness` in `BuraliForti.v`,
`main.tex:137`). -/
public abbrev subRel (a : A0) : SubEmb i0 a → SubEmb i0 a → Prop :=
  InvImage (Emb i0) Subtype.val

/-- The restricted relation `subRel i0 a` on `SubEmb i0 a` is well-founded. -/
public theorem wf_subRel (hinj : RelEncodingInj i0) (a : A0) :
    WellFounded (subRel i0 a) :=
  wf_invImage Subtype.val (wf_emb i0 hinj)

/-- The initial-segment map sending `a : A0` to the code of `(SubEmb i0 a, subRel i0 a)`
(`F : A0 → A0` in `BuraliForti.v`, `main.tex:137`). -/
public def subEmbMap (a : A0) : A0 := i0 (SubEmb i0 a) (subRel i0 a)

/-- Every image `subEmbMap i0 a` strictly embeds into `omega i0` (`F_emb_Omega` in
`BuraliForti.v`, `main.tex:137`). -/
public theorem subEmbMap_emb_omega (hinj : RelEncodingInj i0) (a : A0) :
    Emb i0 (subEmbMap i0 a) (omega i0) :=
  Emb.mk (wf_subRel i0 hinj a) rfl rfl Subtype.val (fun _ _ h ↦ h) a (fun z ↦ z.property)

/-- The initial-segment map `subEmbMap i0` is an order morphism for `Emb i0` (`F_morphism` in
`BuraliForti.v`, `main.tex:137`). -/
public theorem subEmbMap_morphism (hinj : RelEncodingInj i0) :
    RelMorphism (Emb i0) (Emb i0) (subEmbMap i0) := by
  intro a b hab
  exact Emb.mk (wf_subRel i0 hinj a) rfl rfl
    (fun z ↦ ⟨z.val, emb_trans i0 hinj z.property hab⟩)
    (fun _ _ h ↦ h)
    ⟨a, hab⟩
    (fun z ↦ z.property)

/-- `omega i0` strictly embeds into itself (`Omega_refl` in `BuraliForti.v`,
`main.tex:137`). -/
public theorem omega_refl (hinj : RelEncodingInj i0) : Emb i0 (omega i0) (omega i0) :=
  Emb.mk (wf_emb i0 hinj) rfl rfl (subEmbMap i0)
    (subEmbMap_morphism i0 hinj) (omega i0) (subEmbMap_emb_omega i0 hinj)

/-- The Burali-Forti paradox (`Burali_Forti` in `BuraliForti.v`, `main.tex:139`): no type
`A0 : Type u` admits a morphism-level injective encoding `i0 : ∀ X : Type u, (X → X → Prop) → A0`.
Proved constructively with zero axioms. -/
public theorem burali_forti (hinj : RelEncodingInj i0) : False :=
  acc_nonreflexive ((wf_emb i0 hinj).apply (omega i0)) (omega_refl i0 hinj)

end BuraliFortiParadox

/-- The stratified record encoding a type in `Type u` together with a binary relation on it
(`Record A0 : Type := i0 { X0 : Type; R0 : X0 -> X0 -> Prop }` in `BuraliForti.v`,
`main.tex:143–144`). Because `carrier : Type u`, `RelType.{u}` necessarily lives in
`Type (u + 1)`, illustrating why universe stratification blocks instantiating `burali_forti`. -/
public structure RelType : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The binary relation on `carrier`. -/
  rel : carrier → carrier → Prop

/-- The constructor `RelType.mk` satisfies morphism-level injectivity across `Type u`
(`main.tex:147`), while landing in `Type (u + 1)` rather than `Type u`. -/
public theorem relType_inj (X1 : Type u) (R1 : X1 → X1 → Prop)
    (X2 : Type u) (R2 : X2 → X2 → Prop)
    (heq : RelType.mk X1 R1 = RelType.mk X2 R2) :
    ∃ f : X1 → X2, RelMorphism R1 R2 f := by
  cases heq
  exact ⟨id, relMorphism_id R1⟩

/-- Non-degenerate inhabitant of `RelType.{0}` witnessing `(Nat, <)` and morphism-level
injectivity on genuine types. -/
public def relTypeNatLt : RelType.{0} := ⟨Nat, (· < ·)⟩

/-- Ground witness confirming `RelMorphism` is inhabited by a non-trivial strictly monotone map
on `Nat`. -/
public theorem relMorphism_nat_succ_witness :
    RelMorphism (· < · : Nat → Nat → Prop) (· < · : Nat → Nat → Prop) Nat.succ :=
  fun _ _ h ↦ Nat.succ_lt_succ h

end Papers.arxiv_2605_27633

end
