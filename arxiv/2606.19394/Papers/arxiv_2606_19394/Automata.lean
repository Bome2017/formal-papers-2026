module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "On Epimorphisms of
   Hypergraphic Automata and Input Symbol Semigroups", arXiv:2606.19394,
   https://arxiv.org/abs/2606.19394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Hom.Defs
public import Papers.arxiv_2606_19394.Defs

/-!
# Hypergraphic Automata, Input Symbol Semigroups, and Lemma 2.1

This module formalizes Plotkin automata, hypergraphic automata, universal hypergraphic automata
`Atm(H_X, H_Y)`, their input symbol semigroups `S(H_X, H_Y)`, morphisms, epimorphisms, strong
epimorphisms, monomorphisms, induced mappings `f²` and `f × g`, recognisable languages, and
Lemma 2.1 from Section 2 of Jasem Hamoud,
"On Epimorphisms of Hypergraphic Automata and Input Symbol Semigroups" (`arXiv:2606.19394`).

## Main definitions

- `PlotkinAutomaton`, `HypergraphicAutomaton`: algebraic automata `(X, S, Y, δ, λ)` and
  hypergraphic automata structured over hypergraphs (`main.tex:314-330`).
- `InputSemigroup`: the semigroup `S(H_X, H_Y) = End H_X × Hom(H_X, H_Y)` with Plotkin's
  multiplication `(φ, ψ) * (φ₁, ψ₁) = (φ₁ ∘ φ, ψ₁ ∘ φ)` (`main.tex:331-334`).
- `universalAutomaton`: the universal hypergraphic automaton `Atm(H_X, H_Y)` (`main.tex:336-346`).
- `AutomatonHom`, `AutomatonHom.IsEpi`, `AutomatonHom.IsStrongEpi`, `AutomatonHom.IsMono`:
  homomorphisms, epimorphisms, strong epimorphisms, and monomorphisms of universal hypergraphic
  automata.
- `inducedEnd`, `inducedHom`, `inducedSemigroupMap`, `inducedAutomatonHom`: the induced maps
  `f²`, `f × g`, `P_s = (f², f × g)`, and `γ = (f, P_s, g)` (`main.tex:374-382`).
- `recognisedLanguage`: the language `L(x₀, F) ⊆ S(H_X, H_Y)` (`main.tex:382-396`).

## Main results

- `universalAutomaton_universal`: universal property of `Atm(H_X, H_Y)` (`main.tex:342-346`).
- `isRightZero_inputSemigroup_iff` and `isLeftIdentity_inputSemigroup_iff`: Lemma 2.1
  (`\label{lemzerosidentities}`, `main.tex:398-409`, citing Molchanov & Khvorostukhina 2019),
  proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_19394

open Set

universe u v w u₁ v₁ u₂ v₂

section AutomataStructures

/-- A Plotkin automaton `A = (X, S, Y, δ, λ)` (`main.tex:314-324`): a state set `X`, a semigroup
`S` of input symbols, an output set `Y`, and transition/output maps satisfying the right-action
laws `δ(x, a * b) = δ(δ(x, a), b)` and `λ(x, a * b) = λ(δ(x, a), b)`. -/
@[ext]
structure PlotkinAutomaton (X : Type u) (S : Type w) (Y : Type v) [Semigroup S] where
  /-- Transition function `δ : X × S → X`. -/
  delta : X → S → X
  /-- Output function `λ : X × S → Y`. -/
  out : X → S → Y
  /-- Transition action law `δ(x, a * b) = δ(δ(x, a), b)`. -/
  delta_mul : ∀ (x : X) (a b : S), delta x (a * b) = delta (delta x a) b
  /-- Output action law `λ(x, a * b) = λ(δ(x, a), b)`. -/
  out_mul : ∀ (x : X) (a b : S), out x (a * b) = out (delta x a) b

/-- A *hypergraphic automaton* `(H_X, S, H_Y, δ, λ)` (`main.tex:326-330`) is a Plotkin automaton
whose state and output sets carry hypergraph structures `H_X`, `H_Y` preserved by every input
symbol action `δ_s` and `λ_s`. -/
@[ext]
structure HypergraphicAutomaton {X : Type u} {Y : Type v}
    (H_X : Hypergraph X) (S : Type w) (H_Y : Hypergraph Y) [Semigroup S]
    extends PlotkinAutomaton X S Y where
  /-- Each input symbol acts as an endomorphism of `H_X`. -/
  delta_hom : ∀ (s : S) (e : Set X), e ∈ H_X.edgeSet → IsBounded H_X ((fun x ↦ delta x s) '' e)
  /-- Each input symbol outputs a homomorphism `H_X → H_Y`. -/
  out_hom : ∀ (s : S) (e : Set X), e ∈ H_X.edgeSet → IsBounded H_Y ((fun x ↦ out x s) '' e)

/-- The input symbol semigroup `S(H_X, H_Y) = End H_X × Hom(H_X, H_Y)` (`main.tex:331-334`) with
Plotkin's multiplication `(φ, ψ) * (φ₁, ψ₁) = (φ₁ ∘ φ, ψ₁ ∘ φ)`. -/
@[ext]
structure InputSemigroup {X : Type u} {Y : Type v}
    (H_X : Hypergraph X) (H_Y : Hypergraph Y) where
  /-- State endomorphism component `φ ∈ End H_X`. -/
  endo : HypergraphEnd H_X
  /-- Output homomorphism component `ψ ∈ Hom(H_X, H_Y)`. -/
  hom : HypergraphHom H_X H_Y

namespace InputSemigroup

variable {X : Type u} {Y : Type v} {H_X : Hypergraph X} {H_Y : Hypergraph Y}

instance : Semigroup (InputSemigroup H_X H_Y) where
  mul s₁ s₂ := ⟨s₁.endo * s₂.endo, s₂.hom.comp s₁.endo.toHom⟩
  mul_assoc s₁ s₂ s₃ := by
    ext x
    · exact congrFun (congrArg DFunLike.coe (mul_assoc s₁.endo s₂.endo s₃.endo)) x
    · change (s₃.hom.comp (s₁.endo * s₂.endo).toHom) x =
        ((s₃.hom.comp s₂.endo.toHom).comp s₁.endo.toHom) x
      simp only [HypergraphHom.comp_apply, HypergraphEnd.coe_toHom, HypergraphEnd.mul_apply]

/-- First component of multiplication in `S(H_X, H_Y)`. -/
@[simp]
theorem mul_endo (s₁ s₂ : InputSemigroup H_X H_Y) :
    (s₁ * s₂).endo = s₁.endo * s₂.endo := by rfl

/-- Second component of multiplication in `S(H_X, H_Y)`. -/
@[simp]
theorem mul_hom (s₁ s₂ : InputSemigroup H_X H_Y) :
    (s₁ * s₂).hom = s₂.hom.comp s₁.endo.toHom := by rfl

/-- Evaluation of the state component of a product. -/
theorem mul_endo_apply (s₁ s₂ : InputSemigroup H_X H_Y) (x : X) :
    (s₁ * s₂).endo x = s₂.endo (s₁.endo x) := by
  simp only [mul_endo, HypergraphEnd.mul_apply]

/-- Evaluation of the output component of a product. -/
theorem mul_hom_apply (s₁ s₂ : InputSemigroup H_X H_Y) (x : X) :
    (s₁ * s₂).hom x = s₂.hom (s₁.endo x) := by
  simp only [mul_hom, HypergraphHom.comp_apply, HypergraphEnd.coe_toHom]

end InputSemigroup

/-- The *universal hypergraphic automaton* `Atm(H_X, H_Y)` (`main.tex:336-341`), with transition
`δ'(x, (φ, ψ)) = φ(x)` and output `λ'(x, (φ, ψ)) = ψ(x)`. -/
def universalAutomaton {X : Type u} {Y : Type v}
    (H_X : Hypergraph X) (H_Y : Hypergraph Y) :
    HypergraphicAutomaton H_X (InputSemigroup H_X H_Y) H_Y where
  delta x s := s.endo x
  out x s := s.hom x
  delta_mul _ _ _ := InputSemigroup.mul_endo_apply _ _ _
  out_mul _ _ _ := InputSemigroup.mul_hom_apply _ _ _
  delta_hom s _ he := s.endo.toHom.map_edge he
  out_hom s _ he := s.hom.map_edge he

@[simp]
theorem universalAutomaton_delta {X : Type u} {Y : Type v}
    {H_X : Hypergraph X} {H_Y : Hypergraph Y} (x : X) (s : InputSemigroup H_X H_Y) :
    (universalAutomaton H_X H_Y).delta x s = s.endo x := by rfl

@[simp]
theorem universalAutomaton_out {X : Type u} {Y : Type v}
    {H_X : Hypergraph X} {H_Y : Hypergraph Y} (x : X) (s : InputSemigroup H_X H_Y) :
    (universalAutomaton H_X H_Y).out x s = s.hom x := by rfl

/-- Universal property of `Atm(H_X, H_Y)` (`main.tex:342-346`): for every hypergraphic automaton
`A = (H_X, S, H_Y, δ, λ)`, there exists a unique semigroup homomorphism `P_s : S →ₙ* S(H_X, H_Y)`
making `(id_X, P_s, id_Y)` an automaton homomorphism `A → Atm(H_X, H_Y)`. -/
theorem universalAutomaton_universal {X : Type u} {Y : Type v} {S : Type w} [Semigroup S]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (A : HypergraphicAutomaton H_X S H_Y) :
    ∃! (P_s : S →ₙ* InputSemigroup H_X H_Y),
      (∀ (x : X) (s : S), A.delta x s = (P_s s).endo x) ∧
      (∀ (x : X) (s : S), A.out x s = (P_s s).hom x) := by
  let P_s : S →ₙ* InputSemigroup H_X H_Y :=
    { toFun := fun s ↦
        ⟨⟨⟨fun x ↦ A.delta x s, A.delta_hom s⟩⟩, ⟨fun x ↦ A.out x s, A.out_hom s⟩⟩
      map_mul' := fun a b ↦ by
        ext x
        · simp only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply,
            HypergraphEnd.coe_mk, HypergraphHom.coe_mk]
          exact A.delta_mul x a b
        · simp only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, HypergraphHom.coe_mk]
          exact A.out_mul x a b }
  refine ⟨P_s, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro Q ⟨hδ, hout⟩
  ext s x
  · exact (hδ x s).symm
  · exact (hout x s).symm

end AutomataStructures

section AutomatonMorphisms

variable {X : Type u} {Y : Type v} {X₁ : Type u₁} {Y₁ : Type v₁} {X₂ : Type u₂} {Y₂ : Type v₂}

/-- A homomorphism `γ = (f, P_s, g)` from `Atm(H_X, H_Y)` to `Atm(H_X₁, H_Y₁)`
(`main.tex:349-357`). -/
@[ext]
structure AutomatonHom (H_X : Hypergraph X) (H_Y : Hypergraph Y)
    (H_X₁ : Hypergraph X₁) (H_Y₁ : Hypergraph Y₁) where
  /-- State hypergraph homomorphism `f : H_X → H_X₁`. -/
  stateMap : HypergraphHom H_X H_X₁
  /-- Input symbol semigroup homomorphism `P_s : S(H_X, H_Y) → S(H_X₁, H_Y₁)`. -/
  semigroupMap : InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁
  /-- Output hypergraph homomorphism `g : H_Y → H_Y₁`. -/
  outputMap : HypergraphHom H_Y H_Y₁
  /-- Compatibility with transitions: `f(φ(x)) = (P_s(φ, ψ)).1(f(x))`. -/
  comm_delta : ∀ (x : X) (s : InputSemigroup H_X H_Y),
    stateMap (s.endo x) = (semigroupMap s).endo (stateMap x)
  /-- Compatibility with outputs: `g(ψ(x)) = (P_s(φ, ψ)).2(f(x))`. -/
  comm_lambda : ∀ (x : X) (s : InputSemigroup H_X H_Y),
    outputMap (s.hom x) = (semigroupMap s).hom (stateMap x)

namespace AutomatonHom

/-- Identity morphism on `Atm(H_X, H_Y)`. -/
def id (H_X : Hypergraph X) (H_Y : Hypergraph Y) : AutomatonHom H_X H_Y H_X H_Y where
  stateMap := HypergraphHom.id H_X
  semigroupMap := MulHom.id (InputSemigroup H_X H_Y)
  outputMap := HypergraphHom.id H_Y
  comm_delta _ _ := by simp
  comm_lambda _ _ := by simp

@[simp]
theorem id_stateMap (H_X : Hypergraph X) (H_Y : Hypergraph Y) :
    (id H_X H_Y).stateMap = HypergraphHom.id H_X := by rfl

@[simp]
theorem id_semigroupMap (H_X : Hypergraph X) (H_Y : Hypergraph Y) :
    (id H_X H_Y).semigroupMap = MulHom.id (InputSemigroup H_X H_Y) := by rfl

@[simp]
theorem id_outputMap (H_X : Hypergraph X) (H_Y : Hypergraph Y) :
    (id H_X H_Y).outputMap = HypergraphHom.id H_Y := by rfl

/-- Composition of automaton homomorphisms `(γ₂.comp γ₁)`. -/
def comp {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {H_X₂ : Hypergraph X₂} {H_Y₂ : Hypergraph Y₂}
    (γ₂ : AutomatonHom H_X₁ H_Y₁ H_X₂ H_Y₂)
    (γ₁ : AutomatonHom H_X H_Y H_X₁ H_Y₁) :
    AutomatonHom H_X H_Y H_X₂ H_Y₂ where
  stateMap := γ₂.stateMap.comp γ₁.stateMap
  semigroupMap := γ₂.semigroupMap.comp γ₁.semigroupMap
  outputMap := γ₂.outputMap.comp γ₁.outputMap
  comm_delta x s := by
    simp only [HypergraphHom.comp_apply, MulHom.comp_apply, γ₁.comm_delta, γ₂.comm_delta]
  comm_lambda x s := by
    simp only [HypergraphHom.comp_apply, MulHom.comp_apply, γ₁.comm_lambda, γ₂.comm_lambda]

@[simp]
theorem comp_stateMap {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {H_X₂ : Hypergraph X₂} {H_Y₂ : Hypergraph Y₂}
    (γ₂ : AutomatonHom H_X₁ H_Y₁ H_X₂ H_Y₂)
    (γ₁ : AutomatonHom H_X H_Y H_X₁ H_Y₁) :
    (γ₂.comp γ₁).stateMap = γ₂.stateMap.comp γ₁.stateMap := by rfl

@[simp]
theorem comp_semigroupMap {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {H_X₂ : Hypergraph X₂} {H_Y₂ : Hypergraph Y₂}
    (γ₂ : AutomatonHom H_X₁ H_Y₁ H_X₂ H_Y₂)
    (γ₁ : AutomatonHom H_X H_Y H_X₁ H_Y₁) :
    (γ₂.comp γ₁).semigroupMap = γ₂.semigroupMap.comp γ₁.semigroupMap := by rfl

@[simp]
theorem comp_outputMap {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {H_X₂ : Hypergraph X₂} {H_Y₂ : Hypergraph Y₂}
    (γ₂ : AutomatonHom H_X₁ H_Y₁ H_X₂ H_Y₂)
    (γ₁ : AutomatonHom H_X H_Y H_X₁ H_Y₁) :
    (γ₂.comp γ₁).outputMap = γ₂.outputMap.comp γ₁.outputMap := by rfl

/-- An *epimorphism of automata* (`\label{def:epi-automaton}`, `main.tex:359-365`): all three
components `(f, P_s, g)` are surjective. -/
def IsEpi {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (γ : AutomatonHom H_X H_Y H_X₁ H_Y₁) : Prop :=
  Function.Surjective γ.stateMap ∧
  Function.Surjective γ.semigroupMap ∧
  Function.Surjective γ.outputMap

/-- Characterization of `AutomatonHom.IsEpi`. -/
theorem isEpi_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {γ : AutomatonHom H_X H_Y H_X₁ H_Y₁} :
    γ.IsEpi ↔
      Function.Surjective γ.stateMap ∧
      Function.Surjective γ.semigroupMap ∧
      Function.Surjective γ.outputMap := by rfl

/-- A *strong epimorphism of automata* (`\label{def:strong-epi-automaton}`, `main.tex:367-372`):
`f` and `P_s` are surjective and `g` is a strong epimorphism of hypergraphs. -/
def IsStrongEpi {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (γ : AutomatonHom H_X H_Y H_X₁ H_Y₁) : Prop :=
  Function.Surjective γ.stateMap ∧
  Function.Surjective γ.semigroupMap ∧
  γ.outputMap.IsStrongEpi

/-- Characterization of `AutomatonHom.IsStrongEpi`. -/
theorem isStrongEpi_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {γ : AutomatonHom H_X H_Y H_X₁ H_Y₁} :
    γ.IsStrongEpi ↔
      Function.Surjective γ.stateMap ∧
      Function.Surjective γ.semigroupMap ∧
      γ.outputMap.IsStrongEpi := by rfl

/-- Every strong epimorphism of automata is an epimorphism of automata. -/
theorem IsStrongEpi.isEpi {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {γ : AutomatonHom H_X H_Y H_X₁ H_Y₁} (hγ : γ.IsStrongEpi) : γ.IsEpi :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.surjective⟩

/-- A *monomorphism of automata* (`main.tex:1024, 1041-1043`): all three components `(f, P_s, g)`
are injective. -/
def IsMono {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (γ : AutomatonHom H_X H_Y H_X₁ H_Y₁) : Prop :=
  Function.Injective γ.stateMap ∧
  Function.Injective γ.semigroupMap ∧
  Function.Injective γ.outputMap

/-- Characterization of `AutomatonHom.IsMono`. -/
theorem isMono_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    {γ : AutomatonHom H_X H_Y H_X₁ H_Y₁} :
    γ.IsMono ↔
      Function.Injective γ.stateMap ∧
      Function.Injective γ.semigroupMap ∧
      Function.Injective γ.outputMap := by rfl

end AutomatonHom

end AutomatonMorphisms

section InducedMaps

variable {X : Type u} {Y : Type v} {X₁ : Type u₁} {Y₁ : Type v₁}

/-- The raw conjugated map `f²(φ) = f ∘ φ ∘ f⁻¹` (`main.tex:377`) for a bijection `f : X ≃ X₁`. -/
def conjMap (f : X ≃ X₁) (φ : X → X) : X₁ → X₁ :=
  f ∘ φ ∘ f.symm

@[simp]
theorem conjMap_apply (f : X ≃ X₁) (φ : X → X) (x₁ : X₁) :
    conjMap f φ x₁ = f (φ (f.symm x₁)) := by rfl

/-- The raw pushed map `(f × g)(ψ) = g ∘ ψ ∘ f⁻¹` (`main.tex:378`) for a bijection `f : X ≃ X₁`
and a map `g : Y → Y₁`. -/
def pushMap (f : X ≃ X₁) (g : Y → Y₁) (ψ : X → Y) : X₁ → Y₁ :=
  g ∘ ψ ∘ f.symm

@[simp]
theorem pushMap_apply (f : X ≃ X₁) (g : Y → Y₁) (ψ : X → Y) (x₁ : X₁) :
    pushMap f g ψ x₁ = g (ψ (f.symm x₁)) := by rfl

/-- Induced endomorphism `f²(φ) = f ∘ φ ∘ f⁻¹ ∈ End H_X₁` (`main.tex:377, 458-459`) when `f` is a
hypergraph isomorphism. -/
def inducedEnd {H_X : Hypergraph X} {H_X₁ : Hypergraph X₁}
    (f : HypergraphIso H_X H_X₁) (φ : HypergraphEnd H_X) : HypergraphEnd H_X₁ :=
  ⟨(f.toHom.comp φ.toHom).comp f.symm.toHom⟩

@[simp]
theorem inducedEnd_apply {H_X : Hypergraph X} {H_X₁ : Hypergraph X₁}
    (f : HypergraphIso H_X H_X₁) (φ : HypergraphEnd H_X) (x₁ : X₁) :
    inducedEnd f φ x₁ = f (φ (f.symm x₁)) := by
  simp only [inducedEnd, HypergraphEnd.coe_mk, HypergraphHom.comp_apply,
    HypergraphIso.toHom_apply, HypergraphEnd.coe_toHom]

/-- Induced homomorphism `(f × g)(ψ) = g ∘ ψ ∘ f⁻¹ ∈ Hom(H_X₁, H_Y₁)` (`main.tex:378, 460-467`)
when `f` is a hypergraph isomorphism and `g` is a hypergraph homomorphism. -/
def inducedHom {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁)
    (ψ : HypergraphHom H_X H_Y) : HypergraphHom H_X₁ H_Y₁ :=
  (g.comp ψ).comp f.symm.toHom

@[simp]
theorem inducedHom_apply {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁)
    (ψ : HypergraphHom H_X H_Y) (x₁ : X₁) :
    inducedHom f g ψ x₁ = g (ψ (f.symm x₁)) := by
  simp only [inducedHom, HypergraphHom.comp_apply, HypergraphIso.toHom_apply]

/-- `inducedEnd f` is a monoid isomorphism `End H_X ≃* End H_X₁`. -/
def inducedEndEquiv {H_X : Hypergraph X} {H_X₁ : Hypergraph X₁}
    (f : HypergraphIso H_X H_X₁) : HypergraphEnd H_X ≃* HypergraphEnd H_X₁ where
  toFun := inducedEnd f
  invFun := inducedEnd f.symm
  left_inv φ := by
    ext x
    simp
  right_inv φ₁ := by
    ext x₁
    simp
  map_mul' φ φ' := by
    ext x₁
    simp

@[simp]
theorem inducedEndEquiv_apply {H_X : Hypergraph X} {H_X₁ : Hypergraph X₁}
    (f : HypergraphIso H_X H_X₁) (φ : HypergraphEnd H_X) :
    inducedEndEquiv f φ = inducedEnd f φ := by rfl

/-- The induced semigroup homomorphism `P_s = (f², f × g) : S(H_X, H_Y) →ₙ* S(H_X₁, H_Y₁)`
(`main.tex:381-382, 468-478`) whenever `f` is a hypergraph isomorphism and `g` is a hypergraph
homomorphism. -/
def inducedSemigroupMap {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) :
    InputSemigroup H_X H_Y →ₙ* InputSemigroup H_X₁ H_Y₁ where
  toFun s := ⟨inducedEnd f s.endo, inducedHom f g s.hom⟩
  map_mul' s₁ s₂ := by
    ext x₁
    · simp only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply, inducedEnd_apply,
        HypergraphIso.symm_apply_apply]
    · simp only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, HypergraphEnd.coe_toHom,
        inducedHom_apply, inducedEnd_apply, HypergraphIso.symm_apply_apply]

@[simp]
theorem inducedSemigroupMap_endo {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) (s : InputSemigroup H_X H_Y) :
    (inducedSemigroupMap f g s).endo = inducedEnd f s.endo := by rfl

@[simp]
theorem inducedSemigroupMap_hom {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) (s : InputSemigroup H_X H_Y) :
    (inducedSemigroupMap f g s).hom = inducedHom f g s.hom := by rfl

/-- The induced automaton homomorphism `γ = (f, (f², f × g), g)` (`main.tex:487-493`) whenever
`f` is a hypergraph isomorphism and `g` is a hypergraph homomorphism. -/
def inducedAutomatonHom {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) :
    AutomatonHom H_X H_Y H_X₁ H_Y₁ where
  stateMap := f.toHom
  semigroupMap := inducedSemigroupMap f g
  outputMap := g
  comm_delta x s := by
    simp only [HypergraphIso.toHom_apply, inducedSemigroupMap_endo, inducedEnd_apply,
      HypergraphIso.symm_apply_apply]
  comm_lambda x s := by
    simp only [HypergraphIso.toHom_apply, inducedSemigroupMap_hom, inducedHom_apply,
      HypergraphIso.symm_apply_apply]

@[simp]
theorem inducedAutomatonHom_stateMap {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) :
    (inducedAutomatonHom f g).stateMap = f.toHom := by rfl

@[simp]
theorem inducedAutomatonHom_semigroupMap {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) :
    (inducedAutomatonHom f g).semigroupMap = inducedSemigroupMap f g := by rfl

@[simp]
theorem inducedAutomatonHom_outputMap {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) :
    (inducedAutomatonHom f g).outputMap = g := by rfl

/-- `inducedSemigroupMap f g` is surjective if and only if `inducedHom f g` is surjective. -/
theorem surjective_inducedSemigroupMap_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {H_X₁ : Hypergraph X₁} {H_Y₁ : Hypergraph Y₁}
    (f : HypergraphIso H_X H_X₁) (g : HypergraphHom H_Y H_Y₁) :
    Function.Surjective (inducedSemigroupMap f g) ↔ Function.Surjective (inducedHom f g) := by
  constructor
  · intro hsurj ψ₁
    obtain ⟨⟨φ, ψ⟩, h⟩ := hsurj ⟨1, ψ₁⟩
    exact ⟨ψ, congrArg InputSemigroup.hom h⟩
  · intro hsurj ⟨φ₁, ψ₁⟩
    obtain ⟨ψ, hψ⟩ := hsurj ψ₁
    refine ⟨⟨inducedEnd f.symm φ₁, ψ⟩, ?_⟩
    ext x₁
    · simp
    · exact congrFun (congrArg DFunLike.coe hψ) x₁

end InducedMaps

section RecognisableLanguages

variable {X : Type u} {Y : Type v}

/-- The *language recognised* by `Atm(H_X, H_Y)` with respect to `(x₀, F)` (`main.tex:382-391`). -/
def recognisedLanguage (H_X : Hypergraph X) (H_Y : Hypergraph Y) (x₀ : X) (F : Set Y) :
    Set (InputSemigroup H_X H_Y) :=
  {s : InputSemigroup H_X H_Y | s.hom x₀ ∈ F}

@[simp]
theorem mem_recognisedLanguage_iff {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    {x₀ : X} {F : Set Y} {s : InputSemigroup H_X H_Y} :
    s ∈ recognisedLanguage H_X H_Y x₀ F ↔ s.hom x₀ ∈ F := by
  rfl

/-- For fixed initial state `x₀`, recognisable languages are closed under binary union. -/
theorem recognisedLanguage_union (H_X : Hypergraph X) (H_Y : Hypergraph Y)
    (x₀ : X) (F₁ F₂ : Set Y) :
    recognisedLanguage H_X H_Y x₀ F₁ ∪ recognisedLanguage H_X H_Y x₀ F₂ =
      recognisedLanguage H_X H_Y x₀ (F₁ ∪ F₂) := by
  rfl

/-- For fixed initial state `x₀`, recognisable languages are closed under binary intersection. -/
theorem recognisedLanguage_inter (H_X : Hypergraph X) (H_Y : Hypergraph Y)
    (x₀ : X) (F₁ F₂ : Set Y) :
    recognisedLanguage H_X H_Y x₀ F₁ ∩ recognisedLanguage H_X H_Y x₀ F₂ =
      recognisedLanguage H_X H_Y x₀ (F₁ ∩ F₂) := by
  rfl

/-- For fixed initial state `x₀`, recognisable languages are closed under complementation. -/
theorem recognisedLanguage_compl (H_X : Hypergraph X) (H_Y : Hypergraph Y)
    (x₀ : X) (F : Set Y) :
    (recognisedLanguage H_X H_Y x₀ F)ᶜ = recognisedLanguage H_X H_Y x₀ Fᶜ := by
  rfl

end RecognisableLanguages

section Lemma2_1

variable {X : Type u} {Y : Type v}

/-- An element `z` of a semigroup `S` is a *right zero* if `s * z = z` for all `s ∈ S`. -/
def IsRightZero {S : Type*} [Semigroup S] (z : S) : Prop :=
  ∀ s : S, s * z = z

/-- An element `i` of a semigroup `S` is a *left identity* if `i * s = s` for all `s ∈ S`. -/
def IsLeftIdentity {S : Type*} [Semigroup S] (i : S) : Prop :=
  ∀ s : S, i * s = s

/-- **Lemma 2.1, Part 1** (`\label{lemzerosidentities}`, `main.tex:398-404`, citing
Molchanov & Khvorostukhina 2019): an element `z ∈ S(H_X, H_Y)` is a right zero if and only if
`z = (C_a, C_b)` for some `a ∈ X` and `b ∈ Y`. (Proved unconditionally under standard Lean axioms;
effectiveness of `H_X` and `H_Y` suffices without needing `p`-definability.) -/
theorem isRightZero_inputSemigroup_iff [Nonempty X] [Nonempty Y]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (hX : IsEffective H_X) (hY : IsEffective H_Y)
    (z : InputSemigroup H_X H_Y) :
    IsRightZero z ↔
      ∃ (a : X) (b : Y), z = ⟨HypergraphEnd.const hX a, HypergraphHom.const H_X hY b⟩ := by
  constructor
  · intro hz
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨b₀⟩ := ‹Nonempty Y›
    refine ⟨z.endo x₀, z.hom x₀, ?_⟩
    ext x
    · have h := congrFun (congrArg (fun u : InputSemigroup H_X H_Y ↦ (u.endo : X → X))
        (hz ⟨HypergraphEnd.const hX x, HypergraphHom.const H_X hY b₀⟩)) x₀
      simpa only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply, HypergraphEnd.const_apply]
        using h
    · have h := congrFun (congrArg (fun u : InputSemigroup H_X H_Y ↦ (u.hom : X → Y))
        (hz ⟨HypergraphEnd.const hX x, HypergraphHom.const H_X hY b₀⟩)) x₀
      simpa only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, HypergraphEnd.coe_toHom,
        HypergraphEnd.const_apply, HypergraphHom.const_apply] using h
  · rintro ⟨a, b, rfl⟩ s
    ext x
    · simp only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply, HypergraphEnd.const_apply]
    · simp only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, HypergraphHom.const_apply]

/-- **Lemma 2.1, Part 2** (`\label{lemzerosidentities}`, `main.tex:405-408`, citing
Molchanov & Khvorostukhina 2019): an element `i ∈ S(H_X, H_Y)` is a left identity if and only if
`i = (Δ_X, ψ)` for some `ψ ∈ Hom(H_X, H_Y)`. -/
theorem isLeftIdentity_inputSemigroup_iff [Nonempty Y]
    {H_X : Hypergraph X} {H_Y : Hypergraph Y}
    (hY : IsEffective H_Y) (i : InputSemigroup H_X H_Y) :
    IsLeftIdentity i ↔ ∃ ψ : HypergraphHom H_X H_Y, i = ⟨1, ψ⟩ := by
  constructor
  · intro hi
    obtain ⟨b₀⟩ := ‹Nonempty Y›
    refine ⟨i.hom, ?_⟩
    ext x
    · have h := congrFun (congrArg (fun u : InputSemigroup H_X H_Y ↦ (u.endo : X → X))
        (hi ⟨1, HypergraphHom.const H_X hY b₀⟩)) x
      simpa only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply, HypergraphEnd.one_apply]
        using h
    · rfl
  · rintro ⟨ψ, rfl⟩ s
    ext x
    · simp only [InputSemigroup.mul_endo, HypergraphEnd.mul_apply, HypergraphEnd.one_apply]
    · simp only [InputSemigroup.mul_hom, HypergraphHom.comp_apply, HypergraphEnd.coe_toHom,
        HypergraphEnd.one_apply]

/-- Surjective semigroup homomorphisms preserve right zeros. -/
theorem IsRightZero.map {S T : Type*} [Semigroup S] [Semigroup T]
    (P : S →ₙ* T) (hP : Function.Surjective P) {z : S} (hz : IsRightZero z) :
    IsRightZero (P z) := by
  intro t
  obtain ⟨s, rfl⟩ := hP t
  rw [← map_mul, hz s]

/-- Surjective semigroup homomorphisms preserve left identities. -/
theorem IsLeftIdentity.map {S T : Type*} [Semigroup S] [Semigroup T]
    (P : S →ₙ* T) (hP : Function.Surjective P) {i : S} (hi : IsLeftIdentity i) :
    IsLeftIdentity (P i) := by
  intro t
  obtain ⟨s, rfl⟩ := hP t
  rw [← map_mul, hi s]

end Lemma2_1

end Papers.arxiv_2606_19394
