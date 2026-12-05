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

public import Papers.arxiv_2605_27633.Diaconescu
public import Papers.arxiv_2605_27633.Reynolds

/-!
# Hurkens's Paradox in Impredicative `Set` and Boundary Syntheses (`Hurkens_Set.v`)

This module formalizes Section 6 (`sec:hurkens`, `main.tex:270–311`, corresponding to
`Hurkens_Set.v` in `coq-paradoxes`, Geuvers 2001 / Hurkens 1995) and the boundary-condition
syntheses of Section 7 (`sec:boundary`, `main.tex:314–330`) of `arXiv:2605.27633`.

Because Lean 4's `Type 0` (`Set`) is predicative (unlike Rocq under `-impredicative-set`), we
make impredicativity of `Type u` explicit via `ImpredicativeUniverse.{u}` (specializing to
`ImpredicativeSet := ImpredicativeUniverse.{0}`), directly paralleling how `BuraliForti.v` makes
System U explicit via `A0`, `i0`, `inj`. Under `ImpredicativeUniverse.{u}`, we formalize the
entire Geuvers–Hurkens retract construction (`HurkensV`, `HurkensU`, `hurkensSb`, `hurkensLe`,
`hurkensInduct`, `hurkensWF`, `hurkens_omega`, `hurkens_induct_I`, `hurkens_lemma2`,
`hurkens_set_neg`) and its corollaries `not_em_set_neg` and `not_em_set` constructively with
zero axioms.

We also establish:
- `reynolds_impredicative`: the identical Barras–Werner preinitial `PHI`-algebra Reynolds paradox
  for a genuinely proof-relevant carrier `Heyt : Type u` under `ImpredicativeUniverse.{u}` (zero
  axioms, zero proof irrelevance).
- `exists_reynolds_injection_bool_classical`: sharpness witness showing `Bool : Type 0` admits
  a Reynolds injection in classical predicative Lean 4.
- `not_tChoiceSet_impredicative`: direct composition of Diaconescu in `Set` and Hurkens in
  impredicative `Set` (`main.tex:192, 323`, zero axioms).
- `not_impredicativeUniverse_classical`: unconditional classical Lean 4 refutation of
  `Nonempty ImpredicativeUniverse.{u}`.

## Main definitions

- `Papers.arxiv_2605_27633.ImpredicativeUniverse`, `ImpredicativeSet`: Explicit impredicative
  product internalization on `Type u` (`-impredicative-set` at `u = 0`).
- `Papers.arxiv_2605_27633.DoubleNeg`: Double-negation modality `dn A := (A → False) → False`
  (`main.tex:280`).
- `Papers.arxiv_2605_27633.HurkensV`, `HurkensU`, `hurkensSb`, `hurkensLe`, `hurkensInduct`,
  `hurkensWF`: Geuvers–Hurkens universe-retract construction (`V`, `U`, `sb`, `le`, `induct`,
  `WF`, `main.tex:287–294`).

## Main results

- `Papers.arxiv_2605_27633.hurkens_omega`: `Omega` (`main.tex:299`).
- `Papers.arxiv_2605_27633.hurkens_induct_I`: `lemma` (`main.tex:299`).
- `Papers.arxiv_2605_27633.hurkens_lemma2`: `lemma2` (`main.tex:299`).
- `Papers.arxiv_2605_27633.hurkens_set_neg`: `Hurkens_set_neg` (`main.tex:299`).
- `Papers.arxiv_2605_27633.not_em_set_neg`: `not_EM_set_neg` (`main.tex:301`).
- `Papers.arxiv_2605_27633.not_em_set`: `not_EM_set` (`main.tex:303–306`).
- `Papers.arxiv_2605_27633.reynolds_impredicative`: Proof-relevant impredicative Reynolds
  paradox (`Heyt : Type u`).
- `Papers.arxiv_2605_27633.not_tChoiceSet_impredicative`: `Set`-level choice + impredicative
  `Set` yields `False` (`main.tex:192, 323`).
- `Papers.arxiv_2605_27633.not_impredicativeUniverse_classical`: Classical Lean 4 refutes
  `ImpredicativeUniverse.{u}`.
-/

public section

namespace Papers.arxiv_2605_27633

universe u

/-- Explicit impredicativity hypothesis for `Type u`: dependent products `∀ A : Type u, F A`
are internalized into `Type u` with introduction `lam`, elimination `app`, and beta rule `beta`.
At `u = 0` (`ImpredicativeSet`), this captures Rocq's `-impredicative-set` option (`main.tex:287,
311, 321`). -/
public structure ImpredicativeUniverse : Type (u + 2) where
  /-- Code in `Type u` for the impredicative dependent product `∀ A : Type u, F A`. -/
  pi : (Type u → Type u) → Type u
  /-- Abstraction into `pi F`. -/
  lam : ∀ {F : Type u → Type u}, (∀ A : Type u, F A) → pi F
  /-- Application out of `pi F`. -/
  app : ∀ {F : Type u → Type u}, pi F → ∀ A : Type u, F A
  /-- Beta-reduction rule. -/
  beta : ∀ {F : Type u → Type u} (f : ∀ A : Type u, F A) (A : Type u), app (lam f) A = f A

/-- Impredicative `Set` (`Type 0`) hypothesis (`main.tex:273, 311, 321`). -/
public abbrev ImpredicativeSet : Type 2 := ImpredicativeUniverse.{0}

/-- Double-negation modality (`dn A := (A -> False) -> False` in `Hurkens_Set.v`,
`main.tex:280`). -/
public def DoubleNeg (A : Prop) : Prop := (A → False) → False

/-- Monadic bind for `DoubleNeg`. -/
public theorem doubleNeg_bind {A C : Prop} (ha : DoubleNeg A) (f : A → DoubleNeg C) :
    DoubleNeg C :=
  fun hnc ↦ ha fun a ↦ f a hnc

/-- Monadic return for `DoubleNeg`. -/
public theorem doubleNeg_pure {A : Prop} (ha : A) : DoubleNeg A :=
  fun hna ↦ hna ha

section HurkensParadox

variable (imp : ImpredicativeUniverse.{u}) (B : Type u)

/-- Polymorphic type `V := ∀ A : Type u, ((A → B) → A → B) → A → B` internalized in `Type u`
(`V` in `Hurkens_Set.v`, `main.tex:287`). -/
public abbrev HurkensV : Type u :=
  imp.pi (fun A : Type u ↦ ((A → B) → A → B) → A → B)

/-- Function space `U := V → B` in `Type u` (`U` in `Hurkens_Set.v`, `main.tex:288`). -/
public abbrev HurkensU : Type u := HurkensV imp B → B

/-- Substitution operator on `HurkensV` (`sb` in `Hurkens_Set.v`, `main.tex:289`). -/
public def hurkensSb (z : HurkensV imp B) : HurkensV imp B :=
  imp.lam (fun A r a ↦ r (imp.app z A r) a)

/-- Boolean/small-valued order encoding on `HurkensU` (`le` in `Hurkens_Set.v`,
`main.tex:290–291`). -/
public def hurkensLe (i : HurkensU imp B → B) (x : HurkensU imp B) : B :=
  x (imp.lam (fun A r a ↦ i (fun v ↦ imp.app (hurkensSb imp B v) A r a)))

/-- Inductiveness / well-foundedness predicate for `hurkensLe` (`induct` in `Hurkens_Set.v`,
`main.tex:292–293`). -/
public def hurkensInduct (b2p : B → Prop) (i : HurkensU imp B → B) : Prop :=
  ∀ x : HurkensU imp B, b2p (hurkensLe imp B i x) → DoubleNeg (b2p (i x))

/-- The self-referential well-founded element `WF : U` (`WF` in `Hurkens_Set.v`,
`main.tex:294`). -/
public def hurkensWF (p2b : Prop → B) (b2p : B → Prop) : HurkensU imp B :=
  fun z ↦ p2b (hurkensInduct imp B b2p (imp.app z (HurkensU imp B) (hurkensLe imp B)))

/-- Shift endomap `σ : U → U` mediating the beta-reduction of `hurkensLe` on `hurkensWF` and on
shifted elements. -/
public def hurkensSigma (a : HurkensU imp B) : HurkensU imp B :=
  fun v ↦ imp.app (hurkensSb imp B v) (HurkensU imp B) (hurkensLe imp B) a

/-- Beta-reduction identity for `hurkensLe` evaluated at `hurkensWF`. -/
public theorem hurkensLe_wf (p2b : Prop → B) (b2p : B → Prop) (i : HurkensU imp B → B) :
    hurkensLe imp B i (hurkensWF imp B p2b b2p) =
      p2b (hurkensInduct imp B b2p (fun a ↦ i (hurkensSigma imp B a))) := by
  change p2b (hurkensInduct imp B b2p
    (imp.app (imp.lam (fun A r a ↦ i (fun v ↦ imp.app (hurkensSb imp B v) A r a)))
      (HurkensU imp B) (hurkensLe imp B))) = _
  rw [imp.beta]
  rfl

/-- Beta-reduction identity commuting `hurkensLe` past `hurkensSigma`. -/
public theorem hurkensLe_sigma (i : HurkensU imp B → B) (x : HurkensU imp B) :
    hurkensLe imp B i (hurkensSigma imp B x) =
      hurkensLe imp B (fun a ↦ i (hurkensSigma imp B a)) x := by
  change imp.app (hurkensSb imp B
      (imp.lam (fun A r a ↦ i (fun v ↦ imp.app (hurkensSb imp B v) A r a))))
    (HurkensU imp B) (hurkensLe imp B) x = _
  unfold hurkensSb
  rw [imp.beta, imp.beta]
  rfl

/-- First Geuvers–Hurkens lemma (`Omega` in `Hurkens_Set.v`, `main.tex:299`): every inductive
predicate `i : U → B` holds doubly negated at `WF`. -/
public theorem hurkens_omega (p2b : Prop → B) (b2p : B → Prop)
    (hp2p2 : ∀ A : Prop, A → b2p (p2b A))
    (i : HurkensU imp B → B) (hi : hurkensInduct imp B b2p i) :
    DoubleNeg (b2p (i (hurkensWF imp B p2b b2p))) := by
  apply hi (hurkensWF imp B p2b b2p)
  rw [hurkensLe_wf]
  apply hp2p2
  intro x hx
  rw [← hurkensLe_sigma] at hx
  exact hi (hurkensSigma imp B x) hx

/-- Hurkens diagonal proposition `Δ(y)` used to build the contradicting inductive predicate `I`
(`main.tex:299`). -/
public def hurkensDelta (b2p : B → Prop) (y : HurkensU imp B) : Prop :=
  ¬ (∀ i : HurkensU imp B → B,
    b2p (hurkensLe imp B i y) → DoubleNeg (b2p (i (hurkensSigma imp B y))))

/-- The contradicting predicate `I : U → B` (`I` in `Hurkens_Set.v`, `main.tex:299`). -/
public def hurkensI (p2b : Prop → B) (b2p : B → Prop) (y : HurkensU imp B) : B :=
  p2b (hurkensDelta imp B b2p y)

/-- Second Geuvers–Hurkens lemma (`lemma` in `Hurkens_Set.v`, `main.tex:299`): `hurkensI` is
inductive. -/
public theorem hurkens_induct_I (p2b : Prop → B) (b2p : B → Prop)
    (hp2p1 : ∀ A : Prop, DoubleNeg (b2p (p2b A)) → DoubleNeg A)
    (hp2p2 : ∀ A : Prop, A → b2p (p2b A)) :
    hurkensInduct imp B b2p (hurkensI imp B p2b b2p) := by
  intro x hx
  apply doubleNeg_pure
  apply hp2p2
  intro h
  have hdn : DoubleNeg (hurkensDelta imp B b2p (hurkensSigma imp B x)) :=
    hp2p1 _ (h (hurkensI imp B p2b b2p) hx)
  exact hdn fun hnot ↦ hnot fun i hi ↦ by
    rw [hurkensLe_sigma] at hi
    exact h (fun a ↦ i (hurkensSigma imp B a)) hi

/-- Third Geuvers–Hurkens lemma (`lemma2` in `Hurkens_Set.v`, `main.tex:299`): universal
accessibility of `WF` yields `False`. -/
public theorem hurkens_lemma2 (p2b : Prop → B) (b2p : B → Prop)
    (hp2p1 : ∀ A : Prop, DoubleNeg (b2p (p2b A)) → DoubleNeg A)
    (hp2p2 : ∀ A : Prop, A → b2p (p2b A))
    (hOmega : ∀ i : HurkensU imp B → B,
      hurkensInduct imp B b2p i → DoubleNeg (b2p (i (hurkensWF imp B p2b b2p)))) :
    False := by
  have hdn : DoubleNeg (hurkensDelta imp B b2p (hurkensWF imp B p2b b2p)) :=
    hp2p1 _ (hOmega (hurkensI imp B p2b b2p) (hurkens_induct_I imp B p2b b2p hp2p1 hp2p2))
  exact hdn fun hnot ↦ hnot fun i hi ↦ by
    rw [hurkensLe_wf] at hi
    have hind : DoubleNeg (hurkensInduct imp B b2p (fun a ↦ i (hurkensSigma imp B a))) :=
      hp2p1 _ (doubleNeg_pure hi)
    exact doubleNeg_bind hind fun h ↦ hOmega (fun a ↦ i (hurkensSigma imp B a)) h

include imp in
/-- Geuvers–Hurkens retract paradox (`Hurkens_set_neg : False` in `Hurkens_Set.v`,
`main.tex:299`): an impredicative universe `Type u` cannot admit a double-negation retract
between `Prop` and any `B : Type u`. Proved constructively with zero axioms. -/
public theorem hurkens_set_neg (p2b : Prop → B) (b2p : B → Prop)
    (hp2p1 : ∀ A : Prop, DoubleNeg (b2p (p2b A)) → DoubleNeg A)
    (hp2p2 : ∀ A : Prop, A → b2p (p2b A)) : False :=
  hurkens_lemma2 imp B p2b b2p hp2p1 hp2p2 (hurkens_omega imp B p2b b2p hp2p2)

end HurkensParadox

/-- Specialization of `hurkens_set_neg` to `ImpredicativeSet` and `Bool` (`main.tex:275–299`). -/
public theorem hurkens_set_neg_bool (imp : ImpredicativeSet)
    (p2b : Prop → Bool) (b2p : Bool → Prop)
    (hp2p1 : ∀ A : Prop, DoubleNeg (b2p (p2b A)) → DoubleNeg A)
    (hp2p2 : ∀ A : Prop, A → b2p (p2b A)) : False :=
  hurkens_set_neg imp Bool p2b b2p hp2p1 hp2p2

/-- Inconsistency of weak `Set`-level excluded middle in impredicative `Set`
(`not_EM_set_neg` in `Hurkens_Set.v`, `main.tex:301`): `∀ A : Prop, PSum (¬ A) (¬¬ A)` is
inconsistent with `ImpredicativeSet`. Proved constructively with zero axioms. -/
public theorem not_em_set_neg (imp : ImpredicativeSet)
    (hEM : ∀ A : Prop, PSum (¬ A) (¬¬ A)) : False := by
  let p2b : Prop → Bool := fun A ↦
    match hEM A with
    | PSum.inl _ => false
    | PSum.inr _ => true
  let b2p : Bool → Prop := fun b ↦ b = true
  have hp2p1 : ∀ A : Prop, DoubleNeg (b2p (p2b A)) → DoubleNeg A := by
    intro A h
    dsimp only [b2p, p2b] at h
    cases hA : hEM A with
    | inl hna =>
      rw [hA] at h
      exact False.elim (h fun hf ↦ Bool.noConfusion hf)
    | inr hnna => exact hnna
  have hp2p2 : ∀ A : Prop, A → b2p (p2b A) := by
    intro A ha
    dsimp only [b2p, p2b]
    cases hA : hEM A with
    | inl hna => exact False.elim (hna ha)
    | inr _ => rfl
  exact hurkens_set_neg_bool imp p2b b2p hp2p1 hp2p2

/-- Inconsistency of `Set`-level excluded middle in impredicative `Set` (`not_EM_set` in
`Hurkens_Set.v`, `main.tex:303–306`): `∀ A : Prop, PSum A (¬ A)` (`{A} + {~ A}`) is inconsistent
with `ImpredicativeSet`. Proved constructively with zero axioms. -/
public theorem not_em_set (imp : ImpredicativeSet)
    (hEM : ∀ A : Prop, PSum A (¬ A)) : False :=
  not_em_set_neg imp fun A ↦
    match hEM A with
    | PSum.inl ha => PSum.inr fun hna ↦ hna ha
    | PSum.inr hna => PSum.inl hna

/-- Universe-polymorphic Hurkens refutation of `Set`-level excluded middle under
`ImpredicativeUniverse.{u}`, using `ULift.{u} Bool` with zero axioms. -/
public theorem not_em_type_univ (imp : ImpredicativeUniverse.{u})
    (hEM : ∀ A : Prop, PSum A (¬ A)) : False := by
  let p2b : Prop → ULift.{u} Bool := fun A ↦
    match hEM A with
    | PSum.inl _ => ULift.up true
    | PSum.inr _ => ULift.up false
  let b2p : ULift.{u} Bool → Prop := fun b ↦ b.down = true
  have hp2p1 : ∀ A : Prop, DoubleNeg (b2p (p2b A)) → DoubleNeg A := by
    intro A h
    dsimp only [b2p, p2b] at h
    cases hA : hEM A with
    | inl ha => exact doubleNeg_pure ha
    | inr _ =>
      rw [hA] at h
      exact False.elim (h fun hf ↦ Bool.noConfusion hf)
  have hp2p2 : ∀ A : Prop, A → b2p (p2b A) := by
    intro A ha
    dsimp only [b2p, p2b]
    cases hA : hEM A with
    | inl _ => rfl
    | inr hna => exact False.elim (hna ha)
  exact hurkens_set_neg imp (ULift.{u} Bool) p2b b2p hp2p1 hp2p2

section ProofRelevantReynolds

variable (imp : ImpredicativeUniverse.{u}) {Heyt : Type u} (I : Prop → Heyt)

/-- Reynolds double-powerset functor on a proof-relevant `Type u` carrier. -/
public abbrev TypePHI (Heyt : Type u) (A : Type u) : Type u := (A → Heyt) → Heyt

/-- Functorial action of `TypePHI Heyt`. -/
public def typePhi {Heyt A B : Type u} (f : A → B) (z : TypePHI Heyt A) : TypePHI Heyt B :=
  fun u ↦ z (fun x ↦ u (f x))

/-- Church-encoded preinitial `TypePHI`-algebra inside `Type u` via `imp`. -/
public abbrev TypeA0 (imp : ImpredicativeUniverse.{u}) (Heyt : Type u) : Type u :=
  imp.pi (fun A : Type u ↦ (TypePHI Heyt A → A) → A)

/-- Catamorphism on `TypeA0`. -/
public def typeA0Ind {A : Type u} (f : TypePHI Heyt A → A) (x : TypeA0 imp Heyt) : A :=
  imp.app x A f

/-- Algebra constructor on `TypeA0`. -/
public def typeA0Cons (z : TypePHI Heyt (TypeA0 imp Heyt)) : TypeA0 imp Heyt :=
  imp.lam (fun _ f ↦ f (typePhi (typeA0Ind imp f) z))

/-- Algebra destructor on `TypeA0`. -/
public def typeA0Match : TypeA0 imp Heyt → TypePHI Heyt (TypeA0 imp Heyt) :=
  typeA0Ind imp (typePhi (typeA0Cons imp))

/-- Beta-reduction of `typeA0Match (typeA0Cons z)` using `imp.beta` (no proof irrelevance). -/
public theorem typeA0Match_typeA0Cons (z : TypePHI Heyt (TypeA0 imp Heyt)) :
    typeA0Match imp (typeA0Cons imp z) =
      fun u ↦ z (fun x ↦ u (typeA0Cons imp (typeA0Match imp x))) := by
  unfold typeA0Match typeA0Ind typeA0Cons
  rw [imp.beta]
  rfl

include imp in
/-- Proof-relevant Reynolds paradox (`main.tex:197–268, 321`): in an impredicative `Type u`,
no proof-relevant type `Heyt : Type u` admits an injection-up-to-iff `I : Prop → Heyt`.
Proved by the exact Barras–Werner preinitial-algebra + PER + Lawvere argument with zero axioms
and zero reliance on Lean's proof irrelevance on `Prop`. -/
public theorem reynolds_impredicative
    (hinj : ∀ P Q : Prop, I P = I Q → (P ↔ Q)) : False := by
  let T : Heyt → Prop := fun b ↦ ∃ P : Prop, P ∧ b = I P
  have hE1 : ∀ x : Prop, x → T (I x) := fun x hx ↦ ⟨x, hx, rfl⟩
  have hE2 : ∀ x : Prop, T (I x) → x := by
    intro x ⟨P, hP, heq⟩
    exact (hinj x P heq).mpr hP
  let HEq : Heyt → Heyt → Prop := fun x y ↦ T x ↔ T y
  have hHEq : IsPer HEq := ⟨fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  let phi2T : (TypeA0 imp Heyt → TypeA0 imp Heyt → Prop) →
      TypePHI Heyt (TypeA0 imp Heyt) → TypePHI Heyt (TypeA0 imp Heyt) → Prop :=
    fun E ↦ FunPer (FunPer E HEq) HEq
  have hphi2_mono : ∀ {E1 E2 : TypeA0 imp Heyt → TypeA0 imp Heyt → Prop},
      (∀ x y, E1 x y → E2 x y) →
      ∀ {z1 z2}, phi2T E1 z1 z2 → phi2T E2 z1 z2 :=
    fun hsub _ _ hz ↦ funPer_intro fun P1 P2 hP ↦
      hz.apply (funPer_intro fun x1 x2 hx ↦ hP.apply (hsub x1 x2 hx))
  let E0T : TypeA0 imp Heyt → TypeA0 imp Heyt → Prop := fun x1 x2 ↦
    ∀ E : TypeA0 imp Heyt → TypeA0 imp Heyt → Prop,
      IsPer E →
      (∀ z1 z2, phi2T E z1 z2 → E (typeA0Cons imp z1) (typeA0Cons imp z2)) →
      (∀ u, E u u → E u (typeA0Cons imp (typeA0Match imp u))) →
      E x1 x2
  have hE0T : IsPer E0T :=
    ⟨fun h E hp hc hm ↦ hp.symm (h E hp hc hm),
     fun h1 h2 E hp hc hm ↦ hp.trans (h1 E hp hc hm) (h2 E hp hc hm)⟩
  have hcons : ∀ {z1 z2}, phi2T E0T z1 z2 → E0T (typeA0Cons imp z1) (typeA0Cons imp z2) :=
    fun hz E hp hc hm ↦ hc _ _ (hphi2_mono (fun _ _ h ↦ h E hp hc hm) hz)
  have hidCM : ∀ {u}, E0T u u → E0T u (typeA0Cons imp (typeA0Match imp u)) :=
    fun hu E hp hc hm ↦ hm _ (hu E hp hc hm)
  let F0T : (TypeA0 imp Heyt → Heyt) → (TypeA0 imp Heyt → Heyt) → Prop := FunPer E0T HEq
  have hF0T : IsPer F0T := isPer_funPer hE0T hHEq
  have hphi2E0 : IsPer (phi2T E0T) := isPer_funPer hF0T hHEq
  have hmatch : ∀ {x1 x2}, E0T x1 x2 → phi2T E0T (typeA0Match imp x1) (typeA0Match imp x2) := by
    intro x1 x2 hx
    let E' : TypeA0 imp Heyt → TypeA0 imp Heyt → Prop :=
      fun a b ↦ E0T a b ∧ phi2T E0T (typeA0Match imp a) (typeA0Match imp b)
    have hp' : IsPer E' :=
      ⟨fun h ↦ ⟨hE0T.symm h.1, hphi2E0.symm h.2⟩,
       fun h1 h2 ↦ ⟨hE0T.trans h1.1 h2.1, hphi2E0.trans h1.2 h2.2⟩⟩
    have hc' : ∀ z1 z2, phi2T E' z1 z2 → E' (typeA0Cons imp z1) (typeA0Cons imp z2) := by
      intro z1 z2 hz
      refine ⟨hcons (hphi2_mono (fun _ _ h ↦ h.1) hz), funPer_intro fun P1 P2 hP ↦ ?_⟩
      rw [typeA0Match_typeA0Cons, typeA0Match_typeA0Cons]
      exact hz.apply (funPer_intro fun a1 a2 ha ↦ hP.apply (hcons ha.2))
    have hm' : ∀ u, E' u u → E' u (typeA0Cons imp (typeA0Match imp u)) := by
      intro u hu
      refine ⟨hidCM hu.1, funPer_intro fun P1 P2 hP ↦ ?_⟩
      rw [typeA0Match_typeA0Cons]
      exact hu.2.apply (funPer_intro fun a1 a2 ha ↦
        hP.apply (hE0T.trans ha (hidCM (hE0T.refl_right ha))))
    exact (hx E' hp' hc' hm').2
  have hidMC : ∀ {z}, phi2T E0T z z → phi2T E0T (typeA0Match imp (typeA0Cons imp z)) z := by
    intro z hz
    refine funPer_intro fun P1 P2 hP ↦ ?_
    rw [typeA0Match_typeA0Cons]
    exact hz.apply (funPer_intro fun a1 a2 ha ↦
      hP.apply (hE0T.trans (hE0T.symm (hidCM (hE0T.refl_left ha))) ha))
  let inter : TypePHI Heyt (TypeA0 imp Heyt) → TypeA0 imp Heyt → Heyt := fun C x ↦
    I (∀ P : TypeA0 imp Heyt → Heyt, F0T P P → T (C P) → T (P x))
  have hinter : ∀ {C1 C2}, phi2T E0T C1 C2 → F0T (inter C1) (inter C2) := by
    intro C1 C2 hC
    refine funPer_intro fun x1 x2 hx ↦ ?_
    constructor
    · intro h1
      refine hE1 _ fun P hP hC2P ↦ ?_
      have h1' : ∀ Q, F0T Q Q → T (C1 Q) → T (Q x1) := hE2 _ h1
      exact (hP.apply hx).mp (h1' P hP ((hC.apply hP).mpr hC2P))
    · intro h2
      refine hE1 _ fun P hP hC1P ↦ ?_
      have h2' : ∀ Q, F0T Q Q → T (C2 Q) → T (Q x2) := hE2 _ h2
      exact (hP.apply hx).mpr (h2' P hP ((hC.apply hP).mp hC1P))
  let sing : (TypeA0 imp Heyt → Heyt) → TypePHI Heyt (TypeA0 imp Heyt) := fun P Q ↦ I (F0T P Q)
  have hsing : ∀ P, phi2T E0T (sing P) (sing P) := by
    intro P
    refine funPer_intro fun Q1 Q2 hQ ↦ ?_
    constructor
    · intro h1
      exact hE1 _ (hF0T.trans (hE2 _ h1) hQ)
    · intro h2
      exact hE1 _ (hF0T.trans (hE2 _ h2) (hF0T.symm hQ))
  have hidIS : ∀ {P}, F0T P P → F0T (inter (sing P)) P := by
    intro P hP
    refine funPer_intro fun x1 x2 hx ↦ ?_
    constructor
    · intro h1
      have h1' : ∀ Q, F0T Q Q → T (sing P Q) → T (Q x1) := hE2 _ h1
      exact (hP.apply hx).mp (h1' P hP (hE1 _ hP))
    · intro h2
      refine hE1 _ fun Q _ hPQ_t ↦ ?_
      have hPQ : F0T P Q := hE2 _ hPQ_t
      exact (hPQ.apply (hE0T.symm hx)).mp h2
  let khiT : TypeA0 imp Heyt → TypeA0 imp Heyt → Heyt := fun x ↦ inter (typeA0Match imp x)
  let psiT : (TypeA0 imp Heyt → Heyt) → TypeA0 imp Heyt := fun P ↦ typeA0Cons imp (sing P)
  let negH : Heyt → Heyt := fun h ↦ I (¬ T h)
  have hq : F0T (fun a ↦ negH (khiT a a)) (fun a ↦ negH (khiT a a)) := by
    refine funPer_intro fun x1 x2 hx ↦ ?_
    have hdiag : HEq (khiT x1 x1) (khiT x2 x2) := (hinter (hmatch hx)).apply hx
    constructor
    · intro h1
      have hnt1 : ¬ T (khiT x1 x1) := hE2 _ h1
      exact hE1 _ fun ht2 ↦ hnt1 (hdiag.mpr ht2)
    · intro h2
      have hnt2 : ¬ T (khiT x2 x2) := hE2 _ h2
      exact hE1 _ fun ht1 ↦ hnt2 (hdiag.mp ht1)
  have hfix : HEq (negH (khiT (psiT (fun a ↦ negH (khiT a a))) (psiT (fun a ↦ negH (khiT a a)))))
      (khiT (psiT (fun a ↦ negH (khiT a a))) (psiT (fun a ↦ negH (khiT a a)))) :=
    lawvere_fixpoint_per hHEq khiT psiT
      (fun P _ ↦ hcons (hsing P))
      (fun _ hP ↦ hF0T.trans (hinter (hidMC (hsing _))) (hidIS hP))
      negH hq
  have hnot : ¬ T (khiT (psiT (fun a ↦ negH (khiT a a))) (psiT (fun a ↦ negH (khiT a a)))) :=
    fun ht ↦ hE2 _ (hfix.mpr ht) ht
  exact hnot (hfix.mp (hE1 _ hnot))

end ProofRelevantReynolds

section BoundaryConditions

/-- Sharpness of impredicativity in Reynolds's paradox (`main.tex:321`): in predicative
classical Lean 4, the proof-relevant type `Bool : Type 0` *does* admit a Reynolds injection
`I : Prop → Bool` satisfying `I P = I Q → (P ↔ Q)`. -/
public theorem exists_reynolds_injection_bool_classical :
    ∃ I : Prop → Bool, ∀ P Q : Prop, I P = I Q → (P ↔ Q) := by
  classical
  refine ⟨fun P ↦ if P then true else false, fun P Q heq ↦ ?_⟩
  by_cases hP : P <;> by_cases hQ : Q
  · exact ⟨fun _ ↦ hQ, fun _ ↦ hP⟩
  · simp [hP, hQ] at heq
  · simp [hP, hQ] at heq
  · exact ⟨fun hp ↦ False.elim (hP hp), fun hq ↦ False.elim (hQ hq)⟩

/-- Combined Diaconescu + Hurkens boundary theorem (`main.tex:192, 323`): computational
`Set`-level choice `TChoiceSet.{0}` together with `ImpredicativeSet` yields `False`
constructively with zero axioms. -/
public theorem not_tChoiceSet_impredicative (imp : ImpredicativeSet) (hc : TChoiceSet.{0}) :
    False :=
  not_em_set imp (em_set_of_tChoiceSet hc)

/-- Unconditional classical Lean 4 boundary theorem (`main.tex:309–311, 321`): under standard
Lean axioms (`Classical.choice`), `ImpredicativeUniverse.{u}` is uninhabited at every universe
level `u`. -/
public theorem not_impredicativeUniverse_classical : ¬ Nonempty ImpredicativeUniverse.{u} := by
  classical
  rintro ⟨imp⟩
  exact not_em_type_univ imp fun A ↦
    if h : A then PSum.inl h else PSum.inr h

end BoundaryConditions

end Papers.arxiv_2605_27633

end
