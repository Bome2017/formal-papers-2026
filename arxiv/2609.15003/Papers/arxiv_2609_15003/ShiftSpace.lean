module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Chen, Jie Zou, "The Borel
   Distinguishing Number of Schreier Graphs", arXiv:2609.15003,
   https://arxiv.org/abs/2609.15003. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.SetTheory.Descriptive.BorelDistinguishing

import Mathlib.Probability.Independence.InfinitePi

/-!
# Right Shift Spaces and Origin-Fixing Cayley Automorphisms

Right-shift configuration spaces, uniform product measures, conullity of the free part, and
origin-fixing Cayley graph automorphisms inside `Papers.«arxiv-2609.15003»` for
`arXiv:2609.15003v1`.

## Main declarations

* `Papers.«arxiv-2609.15003».ShiftSpace`: configuration space `Γ → Y` equipped with the right shift
  action `(g • x) h = x (h * g)` and product topological / Borel / standard Borel instances.
* `Papers.«arxiv-2609.15003».ShiftSpace.uniformMeasure`: uniform product measure
  `(uniformOn Set.univ)^{⊗ Γ}` on `ShiftSpace Γ Y`, with `IsProbabilityMeasure` and
  `SMulInvariantMeasure` instances.
* `Papers.«arxiv-2609.15003».ShiftSpace.rightToLeftShiftEquiv`: `Γ`-equivariant measurable
  equivalence onto `MulAction.BernoulliShift Γ Y` via `h ↦ h⁻¹`
  (`measurePreserving_rightToLeftShiftEquiv`).
* `Papers.«arxiv-2609.15003».ShiftSpace.freePart_uniformMeasure_eq_one`: conullity of
  `MulAction.freePart Γ (ShiftSpace Γ Y)` under `uniformMeasure Γ Y` for countably infinite `Γ` and
  finite nontrivial `Y`.
* `Papers.«arxiv-2609.15003».cayleyAutOriginSubgroup`,
  `Papers.«arxiv-2609.15003».CayleyAutOrigin`: subgroup and carrier type of graph automorphisms of
  `SimpleGraph.rightCayley S` fixing `1 : Γ`, with coordinate-permuting action on `ShiftSpace Γ Y`
  and measure preservation `CayleyAutOrigin.measurePreserving_smul`.

## Source correspondence

* Section 2.2 (`main.tex:142–157`) of `arXiv:2609.15003v1`:
  * Right shift action `(g · x)(h) = x(h g)` (`main.tex:146`): `ShiftSpace`,
    `ShiftSpace.instMulActionShiftSpace`, `ShiftSpace.rightToLeftShiftEquiv`.
  * Origin-fixing Cayley graph automorphisms $A_e(\Gamma, S)$ and their action
    $(\gamma \cdot \alpha)(g) = \alpha(\gamma^{-1}(g))$ on $Y^\Gamma$ (`main.tex:153–157`):
    `cayleyAutOriginSubgroup`, `CayleyAutOrigin`, `CayleyAutOrigin.instMulActionShiftSpace`.
* Section 4, Remark 4.2 (`main.tex:256–258`) and proof of Theorem 4.6 (`\label{lowerbound}`,
  `main.tex:314–315`): `ShiftSpace.uniformMeasure`, `ShiftSpace.freePart_uniformMeasure_eq_one`,
  `CayleyAutOrigin.measurePreserving_smul`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2609_15003

section ShiftSpace

/-- Configuration space `Γ → Y` equipped with the right shift action `(g • x) h = x (h * g)`. -/
def ShiftSpace (Γ Y : Type*) : Type _ := Γ → Y

namespace ShiftSpace

/-- Packages a configuration `Γ → Y` into `ShiftSpace Γ Y`. -/
def ofFn {Γ Y : Type*} : (Γ → Y) ≃ ShiftSpace Γ Y := Equiv.refl (Γ → Y)

/-- Coercion of a configuration in `ShiftSpace Γ Y` to its underlying function `Γ → Y`. -/
instance instCoeFunShiftSpace {Γ Y : Type*} : CoeFun (ShiftSpace Γ Y) (fun _ ↦ Γ → Y) :=
  ⟨ofFn.symm⟩

/-- Configurations in `ShiftSpace Γ Y` are determined pointwise. -/
@[ext] theorem ext {Γ Y : Type*} {x₁ x₂ : ShiftSpace Γ Y} (h : ∀ g : Γ, x₁ g = x₂ g) :
    x₁ = x₂ :=
  funext h

@[simp] lemma ofFn_apply {Γ Y : Type*} (f : Γ → Y) (g : Γ) : ofFn f g = f g := rfl
@[simp] lemma ofFn_symm_apply {Γ Y : Type*} (x : ShiftSpace Γ Y) (g : Γ) :
    ofFn.symm x g = x g := rfl
@[simp] lemma ofFn_coe {Γ Y : Type*} (x : ShiftSpace Γ Y) : ofFn (x : Γ → Y) = x := rfl

/-- `ShiftSpace Γ Y` is nonempty whenever the alphabet `Y` is nonempty. -/
instance instNonemptyShiftSpace {Γ Y : Type*} [Nonempty Y] : Nonempty (ShiftSpace Γ Y) :=
  inferInstanceAs (Nonempty (Γ → Y))

/-- Product topology on `ShiftSpace Γ Y`. -/
instance instTopologicalSpaceShiftSpace {Γ Y : Type*} [TopologicalSpace Y] :
    TopologicalSpace (ShiftSpace Γ Y) :=
  inferInstanceAs (TopologicalSpace (Γ → Y))

/-- Product `T2Space` instance on `ShiftSpace Γ Y`. -/
instance instT2SpaceShiftSpace {Γ Y : Type*} [TopologicalSpace Y] [T2Space Y] :
    T2Space (ShiftSpace Γ Y) :=
  inferInstanceAs (T2Space (Γ → Y))

/-- Tychonoff compactness of `ShiftSpace Γ Y` for compact alphabets `Y`. -/
instance instCompactSpaceShiftSpace {Γ Y : Type*} [TopologicalSpace Y] [CompactSpace Y] :
    CompactSpace (ShiftSpace Γ Y) :=
  inferInstanceAs (CompactSpace (Γ → Y))

/-- Second-countability of `ShiftSpace Γ Y` for countable `Γ` and second-countable `Y`. -/
instance instSecondCountableShiftSpace {Γ Y : Type*} [Countable Γ] [TopologicalSpace Y]
    [SecondCountableTopology Y] : SecondCountableTopology (ShiftSpace Γ Y) :=
  inferInstanceAs (SecondCountableTopology (Γ → Y))

/-- Product measurable space on `ShiftSpace Γ Y`. -/
instance instMeasurableSpaceShiftSpace {Γ Y : Type*} [MeasurableSpace Y] :
    MeasurableSpace (ShiftSpace Γ Y) :=
  inferInstanceAs (MeasurableSpace (Γ → Y))

/-- Product `BorelSpace` instance on `ShiftSpace Γ Y` for countable `Γ` and second-countable Borel
alphabets `Y`. -/
instance instBorelSpaceShiftSpace {Γ Y : Type*} [Countable Γ] [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace (ShiftSpace Γ Y) :=
  inferInstanceAs (BorelSpace (Γ → Y))

/-- Standard Borel space structure on `ShiftSpace Γ Y` for countable `Γ` and standard Borel `Y`. -/
instance instStandardBorelSpaceShiftSpace {Γ Y : Type*} [Countable Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] : StandardBorelSpace (ShiftSpace Γ Y) :=
  inferInstanceAs (StandardBorelSpace (Γ → Y))

/-- Coordinate evaluation at `g : Γ` is measurable on `ShiftSpace Γ Y`. -/
@[fun_prop] theorem measurable_eval {Γ Y : Type*} [MeasurableSpace Y] (g : Γ) :
    Measurable (fun x : ShiftSpace Γ Y ↦ x g) :=
  measurable_pi_apply g

/-- A map into `ShiftSpace Γ Y` built via `ofFn` is measurable when every coordinate is. -/
theorem measurable_ofFn_comp {α Γ Y : Type*} [MeasurableSpace α] [MeasurableSpace Y]
    {f : α → Γ → Y} (hf : ∀ g : Γ, Measurable fun a ↦ f a g) :
    Measurable (fun a ↦ ofFn (f a)) :=
  measurable_pi_iff.mpr hf

/-- Right shift `MulAction` of `Γ` on `ShiftSpace Γ Y`: `(g • x) h = x (h * g)`. -/
instance instMulActionShiftSpace {Γ Y : Type*} [Group Γ] : MulAction Γ (ShiftSpace Γ Y) where
  smul g x := ofFn fun h ↦ x (h * g)
  one_smul x := by ext h; change x (h * 1) = x h; simp
  mul_smul g₁ g₂ x := by
    ext h
    change x (h * (g₁ * g₂)) = x ((h * g₁) * g₂)
    rw [mul_assoc]

@[simp] lemma smul_apply {Γ Y : Type*} [Group Γ] (g : Γ) (x : ShiftSpace Γ Y) (h : Γ) :
    (g • x) h = x (h * g) :=
  rfl

/-- Right shift by each `g : Γ` is continuous on `ShiftSpace Γ Y`. -/
instance instContinuousConstSMulShiftSpace {Γ Y : Type*} [Group Γ] [TopologicalSpace Y] :
    ContinuousConstSMul Γ (ShiftSpace Γ Y) where
  continuous_const_smul g := continuous_pi fun h ↦ continuous_apply (h * g)

/-- Right shift by each `g : Γ` is measurable on `ShiftSpace Γ Y`. -/
instance instMeasurableConstSMulShiftSpace {Γ Y : Type*} [Group Γ] [MeasurableSpace Y] :
    MeasurableConstSMul Γ (ShiftSpace Γ Y) where
  measurable_const_smul g := measurable_ofFn_comp fun h ↦ measurable_eval (h * g)

/-- Uniform product measure `(uniformOn Set.univ)^{⊗ Γ}` on `ShiftSpace Γ Y`. -/
noncomputable def uniformMeasure (Γ Y : Type*) [MeasurableSpace Y] :
    Measure (ShiftSpace Γ Y) :=
  show Measure (Γ → Y) from Measure.infinitePi fun _ : Γ ↦ uniformOn (Set.univ : Set Y)

/-- For a finite nonempty alphabet `Y` with measurable singletons, `uniformMeasure Γ Y` is a
probability measure. -/
instance instIsProbabilityMeasureUniformMeasure {Γ Y : Type*} [Finite Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    IsProbabilityMeasure (uniformMeasure Γ Y) := by
  have : Fintype Y := Fintype.ofFinite Y
  have : DiscreteMeasurableSpace Y := ⟨DiscreteMeasurableSpace.forall_measurableSet⟩
  exact inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi fun _ : Γ ↦ uniformOn (Set.univ : Set Y)))

/-- `uniformMeasure Γ Y` is invariant under the right shift action of `Γ` on `ShiftSpace Γ Y`. -/
instance instSMulInvariantUniformMeasure {Γ Y : Type*} [Group Γ] [Finite Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    SMulInvariantMeasure Γ (ShiftSpace Γ Y) (uniformMeasure Γ Y) where
  measure_preimage_smul g s hs := by
    have : Fintype Y := Fintype.ofFinite Y
    have : DiscreteMeasurableSpace Y := ⟨DiscreteMeasurableSpace.forall_measurableSet⟩
    have hmp : MeasurePreserving (fun x : ShiftSpace Γ Y ↦ g • x)
        (uniformMeasure Γ Y) (uniformMeasure Γ Y) :=
      ⟨measurable_const_smul g,
        Measure.map_infinitePi_infinitePi_of_inj (f := fun h : Γ ↦ h * g)
          (mul_left_injective g)⟩
    exact hmp.measure_preimage hs.nullMeasurableSet

/-- Canonical `Γ`-equivariant measurable equivalence sending right shifts `ShiftSpace Γ Y` to
left shifts `MulAction.BernoulliShift Γ Y` via coordinate inversion `h ↦ h⁻¹`. -/
def rightToLeftShiftEquiv (Γ Y : Type*) [Group Γ] [MeasurableSpace Y] :
    ShiftSpace Γ Y ≃ᵐ MulAction.BernoulliShift Γ Y where
  toFun x := MulAction.BernoulliShift.ofFn fun h ↦ x h⁻¹
  invFun ω := ofFn fun h ↦ ω h⁻¹
  left_inv x := by ext h; simp
  right_inv ω := by ext h; simp
  measurable_toFun :=
    MulAction.BernoulliShift.measurable_ofFn_comp fun h ↦ measurable_eval h⁻¹
  measurable_invFun :=
    measurable_ofFn_comp fun h ↦ MulAction.BernoulliShift.measurable_eval h⁻¹

@[simp] lemma rightToLeftShiftEquiv_apply {Γ Y : Type*} [Group Γ] [MeasurableSpace Y]
    (x : ShiftSpace Γ Y) (h : Γ) :
    rightToLeftShiftEquiv Γ Y x h = x h⁻¹ :=
  rfl

@[simp] lemma rightToLeftShiftEquiv_symm_apply {Γ Y : Type*} [Group Γ] [MeasurableSpace Y]
    (ω : MulAction.BernoulliShift Γ Y) (h : Γ) :
    (rightToLeftShiftEquiv Γ Y).symm ω h = ω h⁻¹ :=
  rfl

/-- `rightToLeftShiftEquiv` intertwines the right shift on `ShiftSpace Γ Y` with the left shift
on `MulAction.BernoulliShift Γ Y`. -/
@[simp] theorem rightToLeftShiftEquiv_smul {Γ Y : Type*} [Group Γ] [MeasurableSpace Y]
    (g : Γ) (x : ShiftSpace Γ Y) :
    rightToLeftShiftEquiv Γ Y (g • x) = g • rightToLeftShiftEquiv Γ Y x := by
  ext h
  simp [rightToLeftShiftEquiv_apply, MulAction.BernoulliShift.smul_apply, mul_inv_rev]

/-- `rightToLeftShiftEquiv` pushes `uniformMeasure Γ Y` forward to the uniform Bernoulli measure
on `MulAction.BernoulliShift Γ Y`. -/
theorem measurePreserving_rightToLeftShiftEquiv {Γ Y : Type*} [Group Γ] [Finite Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    MeasurePreserving (rightToLeftShiftEquiv Γ Y) (uniformMeasure Γ Y)
      (MulAction.BernoulliShift.measure Γ (uniformOn (Set.univ : Set Y))) := by
  have : Fintype Y := Fintype.ofFinite Y
  have : DiscreteMeasurableSpace Y := ⟨DiscreteMeasurableSpace.forall_measurableSet⟩
  refine ⟨(rightToLeftShiftEquiv Γ Y).measurable, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (f := fun h : Γ ↦ h⁻¹) inv_injective

/-- Preimage of the Bernoulli free part under `rightToLeftShiftEquiv` is the free part of
`ShiftSpace Γ Y`. -/
@[simp] theorem rightToLeftShiftEquiv_preimage_freePart {Γ Y : Type*} [Group Γ]
    [MeasurableSpace Y] :
    rightToLeftShiftEquiv Γ Y ⁻¹'
        MulAction.freePart Γ (MulAction.BernoulliShift Γ Y) =
      MulAction.freePart Γ (ShiftSpace Γ Y) := by
  ext x
  simp only [Set.mem_preimage, MulAction.mem_freePart_iff]
  refine forall₂_congr fun g _ ↦ not_congr ?_
  rw [← rightToLeftShiftEquiv_smul]
  exact (rightToLeftShiftEquiv Γ Y).injective.eq_iff

/-- On a countably infinite group `Γ` and finite nontrivial alphabet `Y` with measurable
singletons, the free part of `ShiftSpace Γ Y` has uniform Bernoulli measure `1`. -/
theorem freePart_uniformMeasure_eq_one {Γ Y : Type*} [Group Γ] [Countable Γ] [Infinite Γ]
    [Finite Y] [Nontrivial Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    uniformMeasure Γ Y (MulAction.freePart Γ (ShiftSpace Γ Y)) = 1 := by
  have hmp := measurePreserving_rightToLeftShiftEquiv (Γ := Γ) (Y := Y)
  have hmeas : MeasurableSet (MulAction.freePart Γ (MulAction.BernoulliShift Γ Y)) := by
    have : MeasurableEq Y := ⟨DiscreteMeasurableSpace.forall_measurableSet _⟩
    exact MulAction.BernoulliShift.freePart_measurableSet
  rw [← rightToLeftShiftEquiv_preimage_freePart, hmp.measure_preimage hmeas.nullMeasurableSet]
  exact MulAction.BernoulliShift.freePart_measure_eq_one_of_isUniformOn

end ShiftSpace

end ShiftSpace

section CayleyAutOrigin

/-- Subgroup of graph automorphisms of `SimpleGraph.rightCayley S` fixing the identity `1 : Γ`. -/
def cayleyAutOriginSubgroup (Γ : Type*) [Group Γ] (S : Set Γ) :
    Subgroup (SimpleGraph.rightCayley S ≃g SimpleGraph.rightCayley S) where
  carrier := {γ | γ 1 = 1}
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    change γ₁ (γ₂ 1) = 1
    rw [h₂, h₁]
  one_mem' := rfl
  inv_mem' {γ} h := by
    change γ.symm 1 = 1
    apply γ.injective
    rw [γ.apply_symm_apply, h]

/-- Group of graph automorphisms of `SimpleGraph.rightCayley S` fixing `1 : Γ`. -/
abbrev CayleyAutOrigin (Γ : Type*) [Group Γ] (S : Set Γ) : Type _ :=
  cayleyAutOriginSubgroup Γ S

namespace CayleyAutOrigin

/-- Origin-fixing Cayley graph automorphisms are determined by their action on `Γ`. -/
@[ext] theorem ext {Γ : Type*} [Group Γ] {S : Set Γ}
    {γ₁ γ₂ : CayleyAutOrigin Γ S} (h : ∀ g : Γ, γ₁.1 g = γ₂.1 g) : γ₁ = γ₂ :=
  Subtype.ext (RelIso.ext h)

@[simp] lemma apply_one {Γ : Type*} [Group Γ] {S : Set Γ} (γ : CayleyAutOrigin Γ S) :
    γ.1 1 = 1 :=
  γ.2

@[simp] lemma symm_apply_one {Γ : Type*} [Group Γ] {S : Set Γ} (γ : CayleyAutOrigin Γ S) :
    γ.1.symm 1 = 1 :=
  (γ⁻¹ : CayleyAutOrigin Γ S).2

/-- Group inversion in `CayleyAutOrigin Γ S` acts on `Γ` via the inverse graph isomorphism. -/
lemma coe_inv_apply {Γ : Type*} [Group Γ] {S : Set Γ}
    (γ : CayleyAutOrigin Γ S) (g : Γ) :
    (γ⁻¹ : CayleyAutOrigin Γ S).1 g = γ.1.symm g :=
  rfl

/-- Coordinate-permuting action of `CayleyAutOrigin Γ S` on `ShiftSpace Γ Y` defined by
`(γ • α) g = α (γ.1.symm g)`. -/
instance instMulActionShiftSpace {Γ Y : Type*} [Group Γ] {S : Set Γ} :
    MulAction (CayleyAutOrigin Γ S) (ShiftSpace Γ Y) where
  smul γ α := ShiftSpace.ofFn fun g ↦ α (γ.1.symm g)
  one_smul α := by ext g; rfl
  mul_smul γ₁ γ₂ α := by
    ext g
    change α ((γ₁ * γ₂)⁻¹.1 g) = α (γ₂.1.symm (γ₁.1.symm g))
    rfl

@[simp] lemma smul_apply {Γ Y : Type*} [Group Γ] {S : Set Γ}
    (γ : CayleyAutOrigin Γ S) (α : ShiftSpace Γ Y) (g : Γ) :
    (γ • α) g = α (γ.1.symm g) :=
  rfl

/-- Coordinate permutation by each `γ : CayleyAutOrigin Γ S` is measurable on `ShiftSpace Γ Y`. -/
instance instMeasurableConstSMulShiftSpace {Γ Y : Type*} [Group Γ] {S : Set Γ}
    [MeasurableSpace Y] : MeasurableConstSMul (CayleyAutOrigin Γ S) (ShiftSpace Γ Y) where
  measurable_const_smul γ :=
    ShiftSpace.measurable_ofFn_comp fun g ↦ ShiftSpace.measurable_eval (γ.1.symm g)

/-- Coordinate permutation by any `γ : CayleyAutOrigin Γ S` preserves
`ShiftSpace.uniformMeasure Γ Y`. -/
theorem measurePreserving_smul {Γ Y : Type*} [Group Γ] {S : Set Γ}
    [Finite Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (γ : CayleyAutOrigin Γ S) :
    MeasurePreserving (fun α : ShiftSpace Γ Y ↦ γ • α)
      (ShiftSpace.uniformMeasure Γ Y) (ShiftSpace.uniformMeasure Γ Y) := by
  have : Fintype Y := Fintype.ofFinite Y
  have : DiscreteMeasurableSpace Y := ⟨DiscreteMeasurableSpace.forall_measurableSet⟩
  exact ⟨measurable_const_smul γ,
    Measure.map_infinitePi_infinitePi_of_inj (f := γ.1.symm) γ.1.symm.injective⟩

end CayleyAutOrigin

end CayleyAutOrigin

end Papers.arxiv_2609_15003
