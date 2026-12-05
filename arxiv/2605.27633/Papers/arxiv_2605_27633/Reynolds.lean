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

public import Mathlib.Logic.Function.Basic

/-!
# Reynolds's Paradox: Polymorphism Is Not Set-Theoretic (`Reynolds.v`)

This module formalizes Section 5 (`sec:reynolds`, `main.tex:197–268`) of `arXiv:2605.27633`,
corresponding to `Reynolds.v` (and the partial-equivalence-relation infrastructure of
`Log_Rel.v`, `main.tex:317`) in `coq-paradoxes` (Barras–Werner reformulation of Reynolds 1984).

We develop the complete partial-equivalence-relation (PER) machinery (`IsPer`, `FunPer`), the
abstract setoid Lawvere fixed-point theorem (`lawvere_fixpoint_per`, connected to Mathlib's
`Function.exists_fixed_point_of_surjective`), and the complete Barras–Werner preinitial
`PHI`-algebra construction (`reynoldsT`, `HeytEq`, `PHI`, `phi`, `A0`, `a0Ind`, `a0Cons`,
`a0Match`, `phi2`, `E0`, `F0`, `intersect`, `singleton`, `khi`, `psi`, `lawvere_fixpoint`,
`negnofix`, `reynolds`, `em_pi`). Every theorem in this module is proved constructively with zero
axioms, faithfully following the Barras–Werner proof chain rather than short-circuiting through
Lean 4's built-in definitional proof irrelevance on `Prop`.

A proof-relevant impredicative-`Type` counterpart of the identical Reynolds construction (where
`Heyt : Type u` is not proof-irrelevant) and a sharpness witness on `Bool` appear in
`Papers.arxiv_2605_27633.Hurkens`.

## Main definitions

- `Papers.arxiv_2605_27633.IsPer`, `FunPer`: Partial equivalence relations and their
  function-space lifting (`per`, `Log_Rel.v`, `main.tex:210, 240, 317`).
- `Papers.arxiv_2605_27633.ReynoldsInjective`: Injectivity-up-to-iff hypothesis
  `∀ P Q : Prop, I P = I Q → (P ↔ Q)` (`Iinject`, `main.tex:204–205`).
- `Papers.arxiv_2605_27633.reynoldsT`, `HeytEq`: Partial inverse `T` and setoid equivalence
  `Heyt_Eq` (`main.tex:210`).
- `Papers.arxiv_2605_27633.PHI`, `phi`, `A0`, `a0Ind`, `a0Cons`, `a0Match`: The Reynolds
  double-powerset functor and its Church-encoded preinitial algebra (`main.tex:214–234`).
- `Papers.arxiv_2605_27633.phi2`, `E0`, `F0`: The smallest closed PER `E0` making the quotient
  an initial `PHI`-algebra (`main.tex:238–251`).
- `Papers.arxiv_2605_27633.intersect`, `singleton`, `khi`, `psi`: Retraction between subsets
  and families yielding a surjection `khi : A0 → (A0 → Heyt)` (`main.tex:248–261`).

## Main results

- `Papers.arxiv_2605_27633.lawvere_fixpoint_per`: Setoid Lawvere fixed-point theorem.
- `Papers.arxiv_2605_27633.lawvere_fixpoint_function`: Direct recall of Mathlib's
  `Function.exists_fixed_point_of_surjective`.
- `Papers.arxiv_2605_27633.reynolds_e1`, `reynolds_e2`, `heytEq_equivalence`: Retract and
  equivalence-relation lemmas (`E1`, `E2`, `main.tex:210`).
- `Papers.arxiv_2605_27633.isPer_e0`, `a0Cons_set_func`, `id_a0Cons_match`,
  `a0Match_set_func`, `id_a0Match_cons`: Lambek initial-algebra isomorphism modulo `E0`
  (`per_E0`, `A0_cons_set_func`, `id_A0_cons_match`, `A0_match_set_func`, `main.tex:246`).
- `Papers.arxiv_2605_27633.id_intersect_singleton`: Retraction of `singleton` by `intersect`
  (`main.tex:254`).
- `Papers.arxiv_2605_27633.lawvere_fixpoint`, `negnofix`, `reynolds`: Lawvere fixed point,
  non-existence of fixed points of negation, and Reynolds's contradiction (`main.tex:258–265`).
- `Papers.arxiv_2605_27633.em_pi`: Excluded middle implies proof irrelevance via `reynolds`
  (`EM_PI`, `main.tex:267`).
-/

public section

namespace Papers.arxiv_2605_27633

universe u v

/-- A partial equivalence relation (symmetric and transitive binary relation; `per` in
`Log_Rel.v` / `Reynolds.v`, `main.tex:240, 317`). -/
public structure IsPer {A : Sort u} (E : A → A → Prop) : Prop where
  /-- Symmetry of the partial equivalence relation. -/
  symm : ∀ {x y : A}, E x y → E y x
  /-- Transitivity of the partial equivalence relation. -/
  trans : ∀ {x y z : A}, E x y → E y z → E x z

/-- Left reflexivity in the domain of a PER. -/
public theorem IsPer.refl_left {A : Sort u} {E : A → A → Prop} (hE : IsPer E)
    {x y : A} (h : E x y) : E x x :=
  hE.trans h (hE.symm h)

/-- Right reflexivity in the domain of a PER. -/
public theorem IsPer.refl_right {A : Sort u} {E : A → A → Prop} (hE : IsPer E)
    {x y : A} (h : E x y) : E y y :=
  hE.trans (hE.symm h) h

/-- Function-space lifting of two relations: `f` and `g` are related iff they map `R`-related
arguments to `S`-related results. -/
public def FunPer {A : Sort u} {B : Sort v} (R : A → A → Prop) (S : B → B → Prop)
    (f g : A → B) : Prop :=
  ∀ x y : A, R x y → S (f x) (g y)

/-- Application lemma for `FunPer`. -/
public theorem FunPer.apply {A : Sort u} {B : Sort v} {R : A → A → Prop} {S : B → B → Prop}
    {f g : A → B} (h : FunPer R S f g) {x y : A} (hxy : R x y) : S (f x) (g y) :=
  h x y hxy

/-- Introduction lemma for `FunPer`. -/
public theorem funPer_intro {A : Sort u} {B : Sort v} {R : A → A → Prop} {S : B → B → Prop}
    {f g : A → B} (h : ∀ x y : A, R x y → S (f x) (g y)) : FunPer R S f g :=
  h

/-- The function-space lifting `FunPer R S` of two PERs is again a PER. -/
public theorem isPer_funPer {A : Sort u} {B : Sort v} {R : A → A → Prop} {S : B → B → Prop}
    (hR : IsPer R) (hS : IsPer S) : IsPer (FunPer R S) where
  symm hfg x y hxy := hS.symm (hfg y x (hR.symm hxy))
  trans hfg hgh x y hxy := hS.trans (hfg x x (hR.refl_left hxy)) (hgh x y hxy)

/-- Setoid / PER form of Lawvere's fixed-point theorem (`main.tex:256–263`): given a PER-level
surjection `khi : A → A → B` with section `psi : (A → B) → A`, any endomap `f : B → B` whose
diagonal `q a := f (khi a a)` is self-related under `FunPer EA EB` has a fixed point modulo `EB`
at `khi (psi q) (psi q)`. -/
public theorem lawvere_fixpoint_per {A : Sort u} {B : Sort v}
    {EA : A → A → Prop} {EB : B → B → Prop} (hEB : IsPer EB)
    (khi : A → A → B) (psi : (A → B) → A)
    (hpsi_dom : ∀ q : A → B, FunPer EA EB q q → EA (psi q) (psi q))
    (hpsi_sec : ∀ q : A → B, FunPer EA EB q q → FunPer EA EB (khi (psi q)) q)
    (f : B → B)
    (hq : FunPer EA EB (fun a ↦ f (khi a a)) (fun a ↦ f (khi a a))) :
    let q := fun a : A ↦ f (khi a a)
    let p := psi q
    EB (f (khi p p)) (khi p p) := by
  intro q p
  have hp : EA p p := hpsi_dom q hq
  have hkp : FunPer EA EB (khi p) q := hpsi_sec q hq
  exact hEB.symm (hkp p p hp)

/-- Standard set-level Lawvere fixed-point theorem (`main.tex:256, 265`), recalled directly from
Mathlib's `Function.exists_fixed_point_of_surjective`. -/
public theorem lawvere_fixpoint_function {A : Type u} {B : Type v}
    (f : A → A → B) (hf : Function.Surjective f) (g : B → B) :
    ∃ x : B, g x = x :=
  Function.exists_fixed_point_of_surjective f hf g

/-- Non-degenerate ground witness for `IsPer`, `FunPer`, and `lawvere_fixpoint_per` on `Bool`. -/
public theorem lawvere_fixpoint_per_bool_witness :
    let E : Bool → Bool → Prop := fun _ _ ↦ True
    let khiB : Bool → Bool → Bool := fun _ _ ↦ true
    let psiB : (Bool → Bool) → Bool := fun _ ↦ false
    let q : Bool → Bool := fun a ↦ Bool.not (khiB a a)
    let p : Bool := psiB q
    E (Bool.not (khiB p p)) (khiB p p) :=
  lawvere_fixpoint_per
    (EA := fun _ _ ↦ True) (EB := fun _ _ ↦ True)
    ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩
    (fun _ _ ↦ true) (fun _ ↦ false)
    (fun _ _ ↦ trivial)
    (fun _ _ _ _ _ ↦ trivial)
    Bool.not
    (fun _ _ _ ↦ trivial)

/-- Injectivity-up-to-logical-equivalence hypothesis (`Iinject` in `Reynolds.v`,
`main.tex:204–205`). -/
public def ReynoldsInjective {Heyt : Prop} (I : Prop → Heyt) : Prop :=
  ∀ P Q : Prop, I P = I Q → (P ↔ Q)

section ReynoldsParadox

variable {Heyt : Prop} (I : Prop → Heyt)

/-- Partial inverse of `I : Prop → Heyt` (`T` in `Reynolds.v`, `main.tex:210`). -/
public def reynoldsT (b : Heyt) : Prop :=
  ∃ P : Prop, P ∧ b = I P

/-- First retract lemma (`E1` in `Reynolds.v`, `main.tex:210`): `x → T (I x)`. -/
public theorem reynolds_e1 (x : Prop) (hx : x) : reynoldsT I (I x) :=
  ⟨x, hx, rfl⟩

/-- Second retract lemma (`E2` in `Reynolds.v`, `main.tex:210`): `T (I x) → x`. -/
public theorem reynolds_e2 (hinj : ReynoldsInjective I) (x : Prop)
    (ht : reynoldsT I (I x)) : x := by
  rcases ht with ⟨P, hP, heq⟩
  exact (hinj x P heq).mpr hP

/-- Setoid equivalence on `Heyt` induced by `reynoldsT I` (`Heyt_Eq` in `Reynolds.v`,
`main.tex:210`). -/
public def HeytEq (x y : Heyt) : Prop :=
  reynoldsT I x ↔ reynoldsT I y

/-- `HeytEq I` is a full equivalence relation (`main.tex:210`). -/
public theorem heytEq_equivalence : Equivalence (HeytEq I) :=
  ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- `HeytEq I` is a partial equivalence relation (`main.tex:210`). -/
public theorem isPer_heytEq : IsPer (HeytEq I) :=
  ⟨fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The Reynolds double-powerset functor in `Prop` (`PHI` in `Reynolds.v`, `main.tex:214`). -/
public abbrev PHI (Heyt : Prop) (A : Prop) : Prop :=
  (A → Heyt) → Heyt

/-- Functorial action of `PHI Heyt` on functions (`phi` in `Reynolds.v`, `main.tex:219–220`). -/
public abbrev phi {Heyt A B : Prop} (f : A → B) (z : PHI Heyt A) : PHI Heyt B :=
  fun u ↦ z (fun x ↦ u (f x))

/-- Church-encoded preinitial `PHI`-algebra in `Prop` (`A0` in `Reynolds.v`, `main.tex:225`). -/
public abbrev A0 (Heyt : Prop) : Prop :=
  ∀ A : Prop, (PHI Heyt A → A) → A

/-- Induction/catamorphism principle packaged by `A0 Heyt` (`A0_ind` in `Reynolds.v`,
`main.tex:234`). -/
public abbrev a0Ind {Heyt A : Prop} (f : PHI Heyt A → A) (x : A0 Heyt) : A :=
  x A f

/-- Algebra constructor on `A0 Heyt` (`A0_cons` in `Reynolds.v`, `main.tex:230–231`). -/
public abbrev a0Cons {Heyt : Prop} (z : PHI Heyt (A0 Heyt)) : A0 Heyt :=
  fun _ f ↦ f (phi (a0Ind f) z)

/-- Partial destructor / inverse of `a0Cons` (`A0_match` in `Reynolds.v`, `main.tex:234`). -/
public abbrev a0Match {Heyt : Prop} : A0 Heyt → PHI Heyt (A0 Heyt) :=
  a0Ind (phi a0Cons)

/-- Relational lifting of `E : A0 Heyt → A0 Heyt → Prop` through `PHI Heyt` (`phi2` in
`Reynolds.v`, `main.tex:241`). -/
public def phi2 (E : A0 Heyt → A0 Heyt → Prop) :
    PHI Heyt (A0 Heyt) → PHI Heyt (A0 Heyt) → Prop :=
  FunPer (FunPer E (HeytEq I)) (HeytEq I)

/-- Covariant monotonicity of `phi2 I` with respect to relation inclusion. -/
public theorem phi2_mono {E1 E2 : A0 Heyt → A0 Heyt → Prop}
    (hsub : ∀ x y, E1 x y → E2 x y) {z1 z2 : PHI Heyt (A0 Heyt)}
    (hz : phi2 I E1 z1 z2) : phi2 I E2 z1 z2 :=
  fun P1 P2 hP ↦ hz P1 P2 (fun x1 x2 hx ↦ hP x1 x2 (hsub x1 x2 hx))

/-- The smallest PER on `A0 Heyt` respecting `a0Cons` and satisfying `u ≈ a0Cons (a0Match u)`
(`E0` in `Reynolds.v`, `main.tex:238–243`). -/
public def E0 (x1 x2 : A0 Heyt) : Prop :=
  ∀ E : A0 Heyt → A0 Heyt → Prop,
    IsPer E →
    (∀ z1 z2, phi2 I E z1 z2 → E (a0Cons z1) (a0Cons z2)) →
    (∀ u : A0 Heyt, E u u → E u (a0Cons (a0Match u))) →
    E x1 x2

/-- `E0 I` is a partial equivalence relation (`per_E0` in `Reynolds.v`, `main.tex:246`). -/
public theorem isPer_e0 : IsPer (E0 I) where
  symm h E hper hcons hmatch := hper.symm (h E hper hcons hmatch)
  trans h1 h2 E hper hcons hmatch :=
    hper.trans (h1 E hper hcons hmatch) (h2 E hper hcons hmatch)

/-- `a0Cons` respects `phi2 I (E0 I)` into `E0 I` (`A0_cons_set_func` in `Reynolds.v`,
`main.tex:246`). -/
public theorem a0Cons_set_func {z1 z2 : PHI Heyt (A0 Heyt)}
    (hz : phi2 I (E0 I) z1 z2) : E0 I (a0Cons z1) (a0Cons z2) := by
  intro E hper hcons hmatch
  have hsub : ∀ x y, E0 I x y → E x y := fun _ _ h ↦ h E hper hcons hmatch
  exact hcons z1 z2 (phi2_mono I hsub hz)

/-- Reflexive elements of `E0 I` satisfy `E0 I u (a0Cons (a0Match u))` (`id_A0_cons_match` in
`Reynolds.v`, `main.tex:246`). -/
public theorem id_a0Cons_match {u : A0 Heyt} (hu : E0 I u u) :
    E0 I u (a0Cons (a0Match u)) :=
  fun E hper hcons hmatch ↦ hmatch u (hu E hper hcons hmatch)

/-- The PER on subsets `A0 Heyt → Heyt` (`F0` in `Reynolds.v`, `main.tex:251`). -/
public def F0 : (A0 Heyt → Heyt) → (A0 Heyt → Heyt) → Prop :=
  FunPer (E0 I) (HeytEq I)

/-- `F0 I` is a partial equivalence relation. -/
public theorem isPer_f0 : IsPer (F0 I) :=
  isPer_funPer (isPer_e0 I) (isPer_heytEq I)

/-- `phi2 I (E0 I)` is a partial equivalence relation. -/
public theorem isPer_phi2_e0 : IsPer (phi2 I (E0 I)) :=
  isPer_funPer (isPer_f0 I) (isPer_heytEq I)

/-- `a0Match` respects `E0 I` into `phi2 I (E0 I)` (`A0_match_set_func` in `Reynolds.v`,
`main.tex:246`). -/
public theorem a0Match_set_func {x1 x2 : A0 Heyt} (hx : E0 I x1 x2) :
    phi2 I (E0 I) (a0Match x1) (a0Match x2) := by
  let E' : A0 Heyt → A0 Heyt → Prop :=
    fun a b ↦ E0 I a b ∧ phi2 I (E0 I) (a0Match a) (a0Match b)
  have hper' : IsPer E' :=
    ⟨fun h ↦ ⟨(isPer_e0 I).symm h.1, (isPer_phi2_e0 I).symm h.2⟩,
     fun h1 h2 ↦ ⟨(isPer_e0 I).trans h1.1 h2.1, (isPer_phi2_e0 I).trans h1.2 h2.2⟩⟩
  have hcons' : ∀ z1 z2, phi2 I E' z1 z2 → E' (a0Cons z1) (a0Cons z2) := by
    intro z1 z2 hz
    refine ⟨a0Cons_set_func I (phi2_mono I (fun _ _ h ↦ h.1) hz), ?_⟩
    intro P1 P2 hP
    exact hz (fun x ↦ P1 (a0Cons (a0Match x))) (fun x ↦ P2 (a0Cons (a0Match x)))
      (fun a1 a2 ha ↦ hP _ _ (a0Cons_set_func I ha.2))
  have hmatch' : ∀ u : A0 Heyt, E' u u → E' u (a0Cons (a0Match u)) := by
    intro u hu
    refine ⟨id_a0Cons_match I hu.1, ?_⟩
    intro P1 P2 hP
    exact hu.2 P1 (fun x ↦ P2 (a0Cons (a0Match x))) fun a1 a2 ha ↦
      hP a1 (a0Cons (a0Match a2))
        ((isPer_e0 I).trans ha (id_a0Cons_match I ((isPer_e0 I).refl_right ha)))
  exact (hx E' hper' hcons' hmatch').2

/-- Lambek's reverse equation modulo `phi2 I (E0 I)`: for every reflexive `z : PHI Heyt (A0 Heyt)`,
`a0Match (a0Cons z)` is `phi2 I (E0 I)`-equivalent to `z`. -/
public theorem id_a0Match_cons {z : PHI Heyt (A0 Heyt)} (hz : phi2 I (E0 I) z z) :
    phi2 I (E0 I) (a0Match (a0Cons z)) z := by
  intro P1 P2 hP
  exact hz (fun x ↦ P1 (a0Cons (a0Match x))) P2 fun a1 a2 ha ↦
    hP (a0Cons (a0Match a1)) a2
      ((isPer_e0 I).trans
        ((isPer_e0 I).symm (id_a0Cons_match I ((isPer_e0 I).refl_left ha))) ha)

/-- Intersection operation sending a family `C : PHI Heyt (A0 Heyt)` to a subset `A0 Heyt → Heyt`
(`intersect` in `Reynolds.v`, `main.tex:250–251`). -/
public abbrev intersect (C : PHI Heyt (A0 Heyt)) (x : A0 Heyt) : Heyt :=
  I (∀ P : A0 Heyt → Heyt, F0 I P P → reynoldsT I (C P) → reynoldsT I (P x))

/-- `intersect I` respects `phi2 I (E0 I)` into `F0 I`. -/
public theorem intersect_set_func (hinj : ReynoldsInjective I)
    {C1 C2 : PHI Heyt (A0 Heyt)} (hC : phi2 I (E0 I) C1 C2) :
    F0 I (intersect I C1) (intersect I C2) := by
  intro x1 x2 hx
  constructor
  · intro h1
    refine reynolds_e1 I
      (∀ P : A0 Heyt → Heyt, F0 I P P → reynoldsT I (C2 P) → reynoldsT I (P x2)) ?_
    intro P hP hC2P
    have h1' : ∀ Q : A0 Heyt → Heyt, F0 I Q Q → reynoldsT I (C1 Q) → reynoldsT I (Q x1) :=
      reynolds_e2 I hinj _ h1
    have hC1P : reynoldsT I (C1 P) := (hC P P hP).mpr hC2P
    exact (hP x1 x2 hx).mp (h1' P hP hC1P)
  · intro h2
    refine reynolds_e1 I
      (∀ P : A0 Heyt → Heyt, F0 I P P → reynoldsT I (C1 P) → reynoldsT I (P x1)) ?_
    intro P hP hC1P
    have h2' : ∀ Q : A0 Heyt → Heyt, F0 I Q Q → reynoldsT I (C2 Q) → reynoldsT I (Q x2) :=
      reynolds_e2 I hinj _ h2
    have hC2P : reynoldsT I (C2 P) := (hC P P hP).mp hC1P
    exact (hP x1 x2 hx).mpr (h2' P hP hC2P)

/-- Singleton family operation (`singleton` in `Reynolds.v`, `main.tex:254`): maps a subset `P` to
the characteristic predicate of the `F0 I`-equivalence class of `P`. -/
public abbrev singleton (P : A0 Heyt → Heyt) : PHI Heyt (A0 Heyt) :=
  fun Q ↦ I (F0 I P Q)

/-- `singleton I` sends any subset to a reflexive family under `phi2 I (E0 I)`. -/
public theorem singleton_set_func (hinj : ReynoldsInjective I)
    (P : A0 Heyt → Heyt) :
    phi2 I (E0 I) (singleton I P) (singleton I P) := by
  intro Q1 Q2 hQ
  constructor
  · intro h1
    have hPQ1 : F0 I P Q1 := reynolds_e2 I hinj _ h1
    exact reynolds_e1 I _ ((isPer_f0 I).trans hPQ1 hQ)
  · intro h2
    have hPQ2 : F0 I P Q2 := reynolds_e2 I hinj _ h2
    exact reynolds_e1 I _ ((isPer_f0 I).trans hPQ2 ((isPer_f0 I).symm hQ))

/-- `intersect I` is a left inverse of `singleton I` on reflexive subsets modulo `F0 I`
(`id_intersect_singleton` in `Reynolds.v`, `main.tex:254`). -/
public theorem id_intersect_singleton (hinj : ReynoldsInjective I)
    {P : A0 Heyt → Heyt} (hP : F0 I P P) :
    F0 I (intersect I (singleton I P)) P := by
  intro x1 x2 hx
  constructor
  · intro h1
    have h1' : ∀ Q : A0 Heyt → Heyt,
        F0 I Q Q → reynoldsT I (singleton I P Q) → reynoldsT I (Q x1) :=
      reynolds_e2 I hinj _ h1
    have hPx1 : reynoldsT I (P x1) := h1' P hP (reynolds_e1 I _ hP)
    exact (hP x1 x2 hx).mp hPx1
  · intro h2
    refine reynolds_e1 I
      (∀ Q : A0 Heyt → Heyt, F0 I Q Q → reynoldsT I (singleton I P Q) → reynoldsT I (Q x1)) ?_
    intro Q _ hPQ_t
    have hPQ : F0 I P Q := reynolds_e2 I hinj _ hPQ_t
    exact (hPQ x2 x1 ((isPer_e0 I).symm hx)).mp h2

/-- Surjection `A0 Heyt → (A0 Heyt → Heyt)` (`khi` in `Reynolds.v`, `main.tex:248`). -/
public abbrev khi (x : A0 Heyt) : A0 Heyt → Heyt :=
  intersect I (a0Match x)

/-- Right inverse `psi : (A0 Heyt → Heyt) → A0 Heyt` of `khi` on reflexive subsets (`psi` in
`Reynolds.v`, `main.tex:261`). -/
public abbrev psi (P : A0 Heyt → Heyt) : A0 Heyt :=
  a0Cons (singleton I P)

/-- `psi I` maps every subset into the domain of `E0 I`. -/
public theorem psi_dom (hinj : ReynoldsInjective I) (P : A0 Heyt → Heyt) :
    E0 I (psi I P) (psi I P) :=
  a0Cons_set_func I (singleton_set_func I hinj P)

/-- `khi I (psi I P)` is `F0 I`-equivalent to `P` for every reflexive subset `P`. -/
public theorem khi_psi (hinj : ReynoldsInjective I) {P : A0 Heyt → Heyt} (hP : F0 I P P) :
    F0 I (khi I (psi I P)) P := by
  have hsing : phi2 I (E0 I) (singleton I P) (singleton I P) :=
    singleton_set_func I hinj P
  have hmc : phi2 I (E0 I) (a0Match (psi I P)) (singleton I P) :=
    id_a0Match_cons I hsing
  exact (isPer_f0 I).trans (intersect_set_func I hinj hmc) (id_intersect_singleton I hinj hP)

/-- Lawvere's fixed-point lemma in `Reynolds.v` (`Lawvere_fixpoint`, `main.tex:258–262`). -/
public theorem lawvere_fixpoint (hinj : ReynoldsInjective I) (f : Heyt → Heyt)
    (hq : F0 I (fun a ↦ f (khi I a a)) (fun a ↦ f (khi I a a))) :
    let q := fun a : A0 Heyt ↦ f (khi I a a)
    let p := psi I q
    HeytEq I (f (khi I p p)) (khi I p p) :=
  lawvere_fixpoint_per (isPer_heytEq I) (khi I) (psi I)
    (fun P _ ↦ psi_dom I hinj P)
    (fun _ hP ↦ khi_psi I hinj hP)
    f hq

/-- Negation on `Heyt` induced by `I` and `reynoldsT I` (`main.tex:265`). -/
public abbrev heytNeg (h : Heyt) : Heyt :=
  I (¬ reynoldsT I h)

/-- Negation on `Heyt` has no fixed point modulo `HeytEq I` (`negnofix` in `Reynolds.v`,
`main.tex:265`). -/
public theorem negnofix (hinj : ReynoldsInjective I) (h : Heyt) :
    ¬ HeytEq I (heytNeg I h) h := by
  intro heq
  have hnot : ¬ reynoldsT I h := fun ht ↦
    reynolds_e2 I hinj (¬ reynoldsT I h) (heq.mpr ht) ht
  exact hnot (heq.mp (reynolds_e1 I (¬ reynoldsT I h) hnot))

/-- Reynolds's paradox (`Reynolds : False` in `Reynolds.v`, `main.tex:265`): there is no
injection-up-to-iff `I : Prop → Heyt` into a proposition `Heyt : Prop`. Proved via the full
Barras–Werner preinitial `PHI`-algebra and Lawvere fixed-point argument with zero axioms. -/
public theorem reynolds (hinj : ReynoldsInjective I) : False := by
  have hq : F0 I (fun a ↦ heytNeg I (khi I a a)) (fun a ↦ heytNeg I (khi I a a)) := by
    intro x1 x2 hx
    have hkx : F0 I (khi I x1) (khi I x2) :=
      intersect_set_func I hinj (a0Match_set_func I hx)
    have hdiag : HeytEq I (khi I x1 x1) (khi I x2 x2) := hkx x1 x2 hx
    constructor
    · intro h1
      have hnt1 : ¬ reynoldsT I (khi I x1 x1) := reynolds_e2 I hinj _ h1
      exact reynolds_e1 I _ fun ht2 ↦ hnt1 (hdiag.mpr ht2)
    · intro h2
      have hnt2 : ¬ reynoldsT I (khi I x2 x2) := reynolds_e2 I hinj _ h2
      exact reynolds_e1 I _ fun ht1 ↦ hnt2 (hdiag.mp ht1)
  exact negnofix I hinj _ (lawvere_fixpoint I hinj (heytNeg I) hq)

end ReynoldsParadox

/-- Excluded middle implies proof irrelevance (`EM_PI` in `Reynolds.v`, `main.tex:267`), proved
via `reynolds` following the exact Barras–Werner argument (building `I P := if EM P then a else b`
under `a ≠ b`) rather than invoking Lean 4's definitional proof irrelevance. -/
public theorem em_pi (hEM : ∀ P : Prop, P ∨ ¬ P) (Q : Prop) (a b : Q) : a = b := by
  cases hEM (a = b) with
  | inl heq => exact heq
  | inr hne =>
    let I : Prop → Q := fun P ↦
      match hEM P with
      | Or.inl _ => a
      | Or.inr _ => b
    have hinj : ReynoldsInjective I := by
      intro P1 P2 heq
      cases h1 : hEM P1 with
      | inl hp1 =>
        cases h2 : hEM P2 with
        | inl hp2 => exact ⟨fun _ ↦ hp2, fun _ ↦ hp1⟩
        | inr hnp2 =>
          have hI1 : I P1 = a := congrArg (fun d ↦ match d with | Or.inl _ => a | Or.inr _ => b) h1
          have hI2 : I P2 = b := congrArg (fun d ↦ match d with | Or.inl _ => a | Or.inr _ => b) h2
          exact False.elim (hne (hI1.symm.trans (heq.trans hI2)))
      | inr hnp1 =>
        cases h2 : hEM P2 with
        | inl hp2 =>
          have hI1 : I P1 = b := congrArg (fun d ↦ match d with | Or.inl _ => a | Or.inr _ => b) h1
          have hI2 : I P2 = a := congrArg (fun d ↦ match d with | Or.inl _ => a | Or.inr _ => b) h2
          exact False.elim (hne (hI2.symm.trans (heq.symm.trans hI1)))
        | inr hnp2 => exact ⟨fun hp1 ↦ False.elim (hnp1 hp1), fun hp2 ↦ False.elim (hnp2 hp2)⟩
    exact False.elim (reynolds I hinj)

end Papers.arxiv_2605_27633

end
