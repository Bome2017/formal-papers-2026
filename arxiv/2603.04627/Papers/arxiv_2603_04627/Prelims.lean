module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Compactness.MooreSmithNet
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Preliminary Structures: Nets, $u$-Structures, Net-Approach Spaces, NAC Spaces, and Graded Bases

Formalization of Section 2 (`Prelims`, lines 193–324) together with Section 3 net preliminaries
(lines 334–348) of Earnest Akofor, *Completeness of topological spaces: An induction-free review*
(`arXiv:2603.04627v1`, `Completeness.tex`), verified under standard
Lean axioms.

## Main declarations

- **Nets (`DirectedNet`)**: `isDirectedRel_prod`, `isDirectedRel_ulift`, `isDirectedRel_tail`,
  `DirectedNet`, `DirectedNet.ofRel`, `DirectedNet.ofLiftRel`, `DirectedNet.ofSeq`,
  `DirectedNet.const`, `DirectedNet.comp`, `DirectedNet.biNet`, `DirectedNet.bi`,
  `DirectedNet.IsSubnetOf`, `DirectedNet.tail`, `DirectedNet.tailNet`,
  `DirectedNet.IsEventuallyConst`, `DirectedNet.IsNontrivial`, `DirectedNet.EventuallyIn`,
  `DirectedNet.FrequentlyIn`, `DirectedNet.netFilter`, `DirectedNet.derivedOpenFilter`,
  `DirectedNet.derivedFilter`, `DirectedNet.Tendsto`, `DirectedNet.tendsto_iff_netFilter_le`,
  `DirectedNet.ofFilter`.
- **$u$-structures (`BaseSpace.UStructure`)**: `BaseSpace.UStructure`, `UStructure.uBall`,
  `UStructure.IsUCauchy`, `UStructure.IsUComplete`, `UStructure.uTopology`, `UStructure.IsUSpace`,
  `UStructure.uInterior_eq`, `BaseSpace.metricUStructure`, `BaseSpace.topGroupUStructure`,
  `BaseSpace.uniformUStructure`, `BaseSpace.realUStructure`.
- **Net-approach spaces (`BaseSpace.NetApproachSpace`)**: `BaseSpace.NetApproachSpace`,
  `NetApproachSpace.IsLocallySymmetric`, `NetApproachSpace.IsCauchy`,
  `NetApproachSpace.IsCauchySymmetric`, `NetApproachSpace.IsSymmetric`,
  `NetApproachSpace.IsComplete`, `NetApproachSpace.IsContinuousMap`,
  `NetApproachSpace.IsCauchyContinuousMap`, `NetApproachSpace.IsUniformMap`,
  `NetApproachSpace.convergent_isCauchy_of_isLocallySymmetric`,
  `BaseSpace.discreteNatNetApproachSpace`.
- **Net-convergence & NAC spaces (`BaseSpace.NetConvergenceSpace`, `BaseSpace.NACSpace`)**:
  `BaseSpace.NetConvergenceSpace`, `NetConvergenceSpace.ofTopologicalSpace`,
  `NetConvergenceSpace.convergenceOpenSets`, `NetConvergenceSpace.convergenceTopology`,
  `BaseSpace.NACSpace`, `NACSpace.IsLocallySymmetric`, `NACSpace.IsCauchy`,
  `NACSpace.IsCauchySymmetric`, `NACSpace.IsSymmetric`, `NACSpace.IsComplete`,
  `NACSpace.IsContinuousMap`, `NACSpace.IsCauchyContinuousMap`, `NACSpace.IsUniformMap`,
  `BaseSpace.discreteNatNetConvergenceSpace`, `BaseSpace.discreteNatNACSpace`.
- **Graded base spaces (`BaseSpace.GradedBase`)**: `BaseSpace.GradedBase`, `GradedBase.total`,
  `GradedBase.IsBasis`, `GradedBase.ofBasis`, `BaseSpace.standardUniformGradedBase`,
  `BaseSpace.realStdGradedBase`, `BaseSpace.cantorCylinder`, `BaseSpace.cantorGradedBase`,
  `BaseSpace.onePointNatGradedBase`, `BaseSpace.natCofiniteGradedBase`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`):
  - `\label{uCmpltnDfn}` & `\label{uBallEqn}` (lines 200–232): `BaseSpace.UStructure` API and
    canonical instances.
  - `\label{NtApSumrDfn}` (lines 249–265): `BaseSpace.NetApproachSpace` and predicates.
  - `\label{NtApSumrDfn2}` (lines 271–295): `BaseSpace.NetConvergenceSpace` and
    `BaseSpace.NACSpace`.
  - `\label{LocSpDfn}` (lines 299–313): `BaseSpace.GradedBase` and instantiations.
  - `\label{SubnetDfn}` (lines 334–348): `DirectedNet` API.

## Formalization notes

- In `\label{uCmpltnDfn}` item (iii) (line 231), $Z = X \times X$ and $u = \mathrm{id}$ makes
  $u$-Cauchyness equivalent to net convergence (`BaseSpace.isUCauchy_uniformUStructure_iff`), so a
  non-convergent Cauchy sequence in $(0, 1) \subset \mathbb{R}$ is not $u$-Cauchy
  (`BaseSpace.exists_cauchy_not_isUCauchy_uniformUStructure_Ioo`); also $\mathcal{U}$ contains
  non-open entourages, though open entourages induce the same topology
  (`BaseSpace.isUSpace_uniformUStructure_open`).
-/

@[expose] public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology
open scoped NNReal Uniformity

universe u v w

/-! ### Directed relation helpers and bundled Moore--Smith nets -/

section DirectedRelationHelpers

variable {D D₁ D₂ : Type*} {r : D → D → Prop} {r₁ : D₁ → D₁ → Prop} {r₂ : D₂ → D₂ → Prop}

/-- The componentwise product of two Moore--Smith directed relations is directed. -/
theorem isDirectedRel_prod (h₁ : IsDirectedRel r₁) (h₂ : IsDirectedRel r₂) :
    IsDirectedRel (fun p q : D₁ × D₂ ↦ r₁ p.1 q.1 ∧ r₂ p.2 q.2) := by
  refine ⟨?_, fun _ _ _ h₁₂ h₂₃ ↦ ⟨h₁.trans h₁₂.1 h₂₃.1, h₂.trans h₁₂.2 h₂₃.2⟩, fun p q ↦ ?_⟩
  · let ⟨d₁⟩ := h₁.nonempty; let ⟨d₂⟩ := h₂.nonempty; exact ⟨(d₁, d₂)⟩
  · obtain ⟨a, ha₁, ha₂⟩ := h₁.directed p.1 q.1; obtain ⟨b, hb₁, hb₂⟩ := h₂.directed p.2 q.2
    exact ⟨(a, b), ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩

/-- Lifting a Moore--Smith directed relation to `ULift` preserves directedness. -/
theorem isDirectedRel_ulift (hr : IsDirectedRel r) :
    IsDirectedRel (fun a b : ULift.{w} D ↦ r a.down b.down) := by
  refine ⟨?_, fun _ _ _ h₁ h₂ ↦ hr.trans h₁ h₂, fun a b ↦ ?_⟩
  · let ⟨d⟩ := hr.nonempty; exact ⟨ULift.up d⟩
  · obtain ⟨c, hca, hcb⟩ := hr.directed a.down b.down; exact ⟨ULift.up c, hca, hcb⟩

/-- Restricting a Moore--Smith directed relation to `{j | r j i₀}` yields a directed relation. -/
theorem isDirectedRel_tail (hr : IsDirectedRel r) (i₀ : D) :
    IsDirectedRel (fun p q : {j : D // r j i₀} ↦ r p.1 q.1) := by
  refine ⟨?_, fun _ _ _ h₁ h₂ ↦ hr.trans h₁ h₂, fun p q ↦ ?_⟩
  · obtain ⟨j, hj, _⟩ := hr.directed i₀ i₀; exact ⟨⟨j, hj⟩⟩
  · obtain ⟨k, hkp, hkq⟩ := hr.directed p.1 q.1; exact ⟨⟨k, hr.trans hkp p.2⟩, hkp, hkq⟩

end DirectedRelationHelpers

/-- A bundled Moore--Smith net taking values in `X : Type u` with index type in `Type u`. -/
structure DirectedNet (X : Type u) where
  /-- The directed index type of the net. -/
  index : Type u
  /-- The directing binary relation on `index`, stored as a subset of `index × index`. -/
  relSet : Set (index × index)
  /-- Proof that `(j, i) ∈ relSet` is a Moore--Smith directed relation. -/
  directed : IsDirectedRel (fun j i ↦ (j, i) ∈ relSet)
  /-- The underlying map from indices to points of `X`. -/
  toFun : index → X

namespace DirectedNet
section Basic
variable {X : Type u}

/-- The directing binary relation on `u.index`, where `u.rel j i` means `j` succeeds `i`. -/
def rel (u : DirectedNet X) (j i : u.index) : Prop := (j, i) ∈ u.relSet

/-- Construct a `DirectedNet X` from a directed relation on an index type in `Type u`. -/
def ofRel {D : Type u} (r : D → D → Prop) (hr : IsDirectedRel r) (x : D → X) : DirectedNet X :=
  ⟨D, {p | r p.1 p.2}, hr, x⟩

@[simp, grind =] theorem ofRel_index {D : Type u} (r : D → D → Prop) (hr : IsDirectedRel r)
    (x : D → X) : (ofRel r hr x).index = D := rfl
@[simp, grind =] theorem ofRel_rel {D : Type u} (r : D → D → Prop) (hr : IsDirectedRel r)
    (x : D → X) : (ofRel r hr x).rel = r := rfl
@[simp, grind =] theorem ofRel_toFun {D : Type u} (r : D → D → Prop) (hr : IsDirectedRel r)
    (x : D → X) : (ofRel r hr x).toFun = x := rfl

/-- Construct a `DirectedNet X` from a directed relation on `D : Type` by lifting `D` to
`Type u`. -/
def ofLiftRel {D : Type} (r : D → D → Prop) (hr : IsDirectedRel r) (x : D → X) : DirectedNet X :=
  ⟨ULift.{u} D, {p | r p.1.down p.2.down}, isDirectedRel_ulift hr, fun a ↦ x a.down⟩
@[simp, grind =] theorem ofLiftRel_toFun {D : Type} (r : D → D → Prop) (hr : IsDirectedRel r)
    (x : D → X) (a : ULift.{u} D) : (ofLiftRel (X := X) r hr x).toFun a = x a.down := rfl

/-- View an infinite sequence `ℕ → X` as a `DirectedNet X` directed by `(· ≥ ·)`. -/
def ofSeq (x : ℕ → X) : DirectedNet X := ofLiftRel (· ≥ ·) isDirectedRel_nat_ge x
@[simp, grind =] theorem ofSeq_toFun (x : ℕ → X) (a : ULift.{u} ℕ) :
    (ofSeq x).toFun a = x a.down := rfl

/-- The constant net in `X` with value `x`. -/
def const (X : Type u) (x : X) : DirectedNet X where
  index := PUnit.{u + 1}; relSet := Set.univ
  directed := ⟨⟨PUnit.unit⟩, fun _ _ _ _ _ ↦ trivial, fun _ _ ↦ ⟨PUnit.unit, trivial, trivial⟩⟩
  toFun _ := x
@[simp, grind =] theorem const_toFun (x : X) (i : (const X x).index) :
    (const X x).toFun i = x := rfl

/-- Postcomposition `f ∘ u` of a net `u : DirectedNet X` with a map `f : X → Y`. -/
def comp {Y : Type u} (u : DirectedNet X) (f : X → Y) : DirectedNet Y :=
  ⟨u.index, u.relSet, u.directed, f ∘ u.toFun⟩
theorem comp_def {Y : Type u} (u : DirectedNet X) (f : X → Y) :
    u.comp f = ⟨u.index, u.relSet, u.directed, f ∘ u.toFun⟩ := rfl
@[simp, grind =] theorem comp_toFun {Y : Type u} (u : DirectedNet X) (f : X → Y)
    (i : u.index) : (u.comp f).toFun i = f (u.toFun i) := rfl
@[simp] theorem comp_const {Y : Type u} (f : X → Y) (x : X) :
    (const X x).comp f = const Y (f x) := rfl
theorem comp_comp {Y Z : Type u} (u : DirectedNet X) (f : X → Y) (g : Y → Z) :
    (u.comp f).comp g = u.comp (g ∘ f) := rfl

/-- Product bi-net formed from `u : DirectedNet X` and `v : DirectedNet Y`. -/
def biNet {X : Type u} {Y : Type v} (u : DirectedNet X) (v : DirectedNet Y) :
    DirectedNet (X × Y) :=
  ⟨u.index × v.index, {p | u.rel p.1.1 p.2.1 ∧ v.rel p.1.2 p.2.2},
    isDirectedRel_prod u.directed v.directed, fun p ↦ (u.toFun p.1, v.toFun p.2)⟩
@[simp, grind =] theorem biNet_rel_iff {X : Type u} {Y : Type v} (u : DirectedNet X)
    (v : DirectedNet Y) (p q : u.index × v.index) :
    (u.biNet v).rel p q ↔ u.rel p.1 q.1 ∧ v.rel p.2 q.2 := Iff.rfl
@[simp, grind =] theorem biNet_toFun {X : Type u} {Y : Type v} (u : DirectedNet X)
    (v : DirectedNet Y) (p : u.index × v.index) :
    (u.biNet v).toFun p = (u.toFun p.1, v.toFun p.2) := rfl

/-- Doubly indexed net `f : I → J → X` on two directed index types `(I, rI)` and `(J, rJ)`. -/
def bi {I J : Type u} {rI : I → I → Prop} {rJ : J → J → Prop}
    (hrI : IsDirectedRel rI) (hrJ : IsDirectedRel rJ) (f : I → J → X) : DirectedNet X :=
  ⟨I × J, {p | rI p.1.1 p.2.1 ∧ rJ p.1.2 p.2.2}, isDirectedRel_prod hrI hrJ, fun p ↦ f p.1 p.2⟩
@[simp, grind =] theorem bi_toFun {I J : Type u} {rI : I → I → Prop} {rJ : J → J → Prop}
    (hrI : IsDirectedRel rI) (hrJ : IsDirectedRel rJ) (f : I → J → X) (p : I × J) :
    (bi hrI hrJ f).toFun p = f p.1 p.2 := rfl

/-- `u.IsSubnetOf v` holds when `u` is a Kelley subnet of `v`. -/
def IsSubnetOf (u v : DirectedNet X) : Prop := IsKelleySubnet u.rel u.toFun v.rel v.toFun

theorem isSubnetOf_def (u v : DirectedNet X) :
    u.IsSubnetOf v ↔ IsKelleySubnet u.rel u.toFun v.rel v.toFun := Iff.rfl

@[grind =] theorem isSubnetOf_iff {u v : DirectedNet X} :
    u.IsSubnetOf v ↔
      ∃ φ : u.index → v.index,
        (∀ b : u.index, u.toFun b = v.toFun (φ b)) ∧ IsKelleySubnetMap u.rel v.rel φ := by
  rw [isSubnetOf_def, isKelleySubnet_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨u.directed, h⟩⟩

/-- Reflexivity of the Kelley subnet relation on `DirectedNet`. -/
theorem IsSubnetOf.refl (u : DirectedNet X) : u.IsSubnetOf u :=
  isSubnetOf_iff.mpr ⟨id, fun _ ↦ rfl, IsKelleySubnetMap.id u.directed⟩

/-- Transitivity of the Kelley subnet relation on `DirectedNet`. -/
theorem IsSubnetOf.trans {u v w : DirectedNet X} (huv : u.IsSubnetOf v) (hvw : v.IsSubnetOf w) :
    u.IsSubnetOf w := by
  obtain ⟨φ, hφ_eq, hφ⟩ := isSubnetOf_iff.mp huv; obtain ⟨ψ, hψ_eq, hψ⟩ := isSubnetOf_iff.mp hvw
  exact isSubnetOf_iff.mpr ⟨ψ ∘ φ, fun b ↦ by rw [hφ_eq b, hψ_eq (φ b)]; rfl, hφ.comp hψ⟩

/-- Postcomposition preserves the Kelley subnet relation. -/
theorem IsSubnetOf.comp {Y : Type u} {u v : DirectedNet X} (h : u.IsSubnetOf v) (f : X → Y) :
    (u.comp f).IsSubnetOf (v.comp f) := by
  obtain ⟨φ, hφ_eq, hφ⟩ := isSubnetOf_iff.mp h
  exact isSubnetOf_iff.mpr ⟨φ, fun b ↦ congrArg f (hφ_eq b), hφ⟩

/-- Every subnet of `u.comp f` is of the form `v.comp f` for a subnet `v` of `u`. -/
theorem exists_subnet_comp_eq_of_isSubnetOf_comp {Y : Type u} {u : DirectedNet X}
    {f : X → Y} {w : DirectedNet Y} (hw : w.IsSubnetOf (u.comp f)) :
    ∃ v : DirectedNet X, v.IsSubnetOf u ∧ v.comp f = w := by
  obtain ⟨φ, hφ_eq, hφ⟩ := isSubnetOf_iff.mp hw
  refine ⟨⟨w.index, w.relSet, w.directed, fun b ↦ u.toFun (φ b)⟩,
    isSubnetOf_iff.mpr ⟨φ, fun _ ↦ rfl, hφ⟩, ?_⟩
  cases w; simp only [comp]; congr 1; funext b; exact (hφ_eq b).symm

/-- The image of the tail of `u` starting at index `i`. -/
def tail (u : DirectedNet X) (i : u.index) : Set X := u.toFun '' {j : u.index | u.rel j i}

theorem tail_def (u : DirectedNet X) (i : u.index) :
    u.tail i = u.toFun '' {j : u.index | u.rel j i} := rfl
@[simp, grind =] theorem mem_tail_iff {u : DirectedNet X} {i : u.index} {x : X} :
    x ∈ u.tail i ↔ ∃ j : u.index, u.rel j i ∧ u.toFun j = x := Iff.rfl
/-- Every tail image of a directed net is nonempty. -/
theorem tail_nonempty (u : DirectedNet X) (i : u.index) : (u.tail i).Nonempty := by
  obtain ⟨j, hj, _⟩ := u.directed.directed i i; exact ⟨u.toFun j, j, hj, rfl⟩

/-- The restriction of `u` to the tail `{j : u.index // u.rel j i₀}` as a `DirectedNet X`. -/
def tailNet (u : DirectedNet X) (i₀ : u.index) : DirectedNet X :=
  ⟨{j : u.index // u.rel j i₀}, {p | u.rel p.1.1 p.2.1},
    isDirectedRel_tail u.directed i₀, fun p ↦ u.toFun p.1⟩
@[simp, grind =] theorem tailNet_toFun (u : DirectedNet X) (i₀ : u.index)
    (p : (u.tailNet i₀).index) : (u.tailNet i₀).toFun p = u.toFun p.1 := rfl
/-- Every tail net of `u` is a Kelley subnet of `u`. -/
theorem tailNet_isSubnetOf (u : DirectedNet X) (i₀ : u.index) : (u.tailNet i₀).IsSubnetOf u := by
  refine isSubnetOf_iff.mpr ⟨Subtype.val, fun _ ↦ rfl, isKelleySubnetMap_iff.mpr fun d ↦ ?_⟩
  obtain ⟨k, hki₀, hkd⟩ := u.directed.directed i₀ d
  exact ⟨⟨k, hki₀⟩, fun _ hb ↦ u.directed.trans hb hkd⟩

/-- A net is eventually constant if it has a tail image with at most one element. -/
def IsEventuallyConst (u : DirectedNet X) : Prop := ∃ i : u.index, (u.tail i).Subsingleton
@[grind =] theorem isEventuallyConst_iff {u : DirectedNet X} :
    u.IsEventuallyConst ↔ ∃ i : u.index, (u.tail i).Subsingleton := Iff.rfl
/-- A net is eventually constant iff its values are eventually equal to some `x : X`. -/
theorem isEventuallyConst_iff_exists_forall_eq {u : DirectedNet X} :
    u.IsEventuallyConst ↔ ∃ (i : u.index) (x : X), ∀ j : u.index, u.rel j i → u.toFun j = x := by
  constructor
  · rintro ⟨i, hi⟩; obtain ⟨x, hx⟩ := u.tail_nonempty i; exact ⟨i, x, fun j hj ↦ hi ⟨j, hj, rfl⟩ hx⟩
  · rintro ⟨i, x, hix⟩
    exact ⟨i, fun a ⟨j₁, hj₁, ha⟩ b ⟨j₂, hj₂, hb⟩ ↦ ha ▸ hb ▸ (hix j₁ hj₁).trans (hix j₂ hj₂).symm⟩
/-- Every constant net is eventually constant. -/
theorem isEventuallyConst_const (x : X) : (const X x).IsEventuallyConst :=
  isEventuallyConst_iff_exists_forall_eq.mpr ⟨PUnit.unit, x, fun _ _ ↦ rfl⟩

/-- A net is nontrivial if it is not eventually constant. -/
def IsNontrivial (u : DirectedNet X) : Prop := ¬ u.IsEventuallyConst
@[grind =] theorem isNontrivial_iff {u : DirectedNet X} :
    u.IsNontrivial ↔ ¬ u.IsEventuallyConst := Iff.rfl
theorem not_isNontrivial_const (x : X) : ¬ (const X x).IsNontrivial :=
  fun h ↦ h (isEventuallyConst_const x)

/-- `u.EventuallyIn A` holds when `A` contains some tail of `u`. -/
def EventuallyIn (u : DirectedNet X) (A : Set X) : Prop := ∃ i : u.index, u.tail i ⊆ A
theorem eventuallyIn_def (u : DirectedNet X) (A : Set X) :
    u.EventuallyIn A ↔ ∃ i : u.index, u.tail i ⊆ A := Iff.rfl
/-- `u` is eventually in `A` iff `u.toFun j ∈ A` for all `j` beyond some `i`. -/
theorem eventuallyIn_iff_forall {u : DirectedNet X} {A : Set X} :
    u.EventuallyIn A ↔ ∃ i : u.index, ∀ j : u.index, u.rel j i → u.toFun j ∈ A :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨i, fun j hj ↦ hi ⟨j, hj, rfl⟩⟩,
   fun ⟨i, hi⟩ ↦ ⟨i, by rintro x ⟨j, hj, rfl⟩; exact hi j hj⟩⟩
theorem EventuallyIn.mono {u : DirectedNet X} {A B : Set X} (h : u.EventuallyIn A)
    (hAB : A ⊆ B) : u.EventuallyIn B := let ⟨i, hi⟩ := h; ⟨i, hi.trans hAB⟩
theorem EventuallyIn.inter {u : DirectedNet X} {A B : Set X}
    (hA : u.EventuallyIn A) (hB : u.EventuallyIn B) : u.EventuallyIn (A ∩ B) := by
  obtain ⟨i₁, hi₁⟩ := eventuallyIn_iff_forall.mp hA
  obtain ⟨i₂, hi₂⟩ := eventuallyIn_iff_forall.mp hB
  obtain ⟨i₃, h₃₁, h₃₂⟩ := u.directed.directed i₁ i₂
  exact eventuallyIn_iff_forall.mpr
    ⟨i₃, fun j hj ↦ ⟨hi₁ j (u.directed.trans hj h₃₁), hi₂ j (u.directed.trans hj h₃₂)⟩⟩

/-- `u.FrequentlyIn A` holds when `u` cofinally visits `A`. -/
def FrequentlyIn (u : DirectedNet X) (A : Set X) : Prop :=
  ∀ i : u.index, ∃ j : u.index, u.rel j i ∧ u.toFun j ∈ A
@[grind =] theorem frequentlyIn_iff {u : DirectedNet X} {A : Set X} :
    u.FrequentlyIn A ↔ ∀ i : u.index, ∃ j : u.index, u.rel j i ∧ u.toFun j ∈ A := Iff.rfl
theorem not_eventuallyIn_iff {u : DirectedNet X} {A : Set X} :
    ¬ u.EventuallyIn A ↔ u.FrequentlyIn Aᶜ := by
  rw [eventuallyIn_iff_forall, frequentlyIn_iff]; push Not; rfl
/-- Every net is either eventually in `A` or frequently in `Aᶜ`. -/
theorem eventuallyIn_or_frequentlyIn_compl (u : DirectedNet X) (A : Set X) :
    u.EventuallyIn A ∨ u.FrequentlyIn Aᶜ := by
  by_cases h : u.EventuallyIn A
  · exact Or.inl h
  · exact Or.inr (not_eventuallyIn_iff.mp h)
/-- `u` is frequently in `A` iff some Kelley subnet of `u` takes values entirely in `A`. -/
theorem frequentlyIn_iff_exists_isSubnetOf {u : DirectedNet X} {A : Set X} :
    u.FrequentlyIn A ↔ ∃ v : DirectedNet X, v.IsSubnetOf u ∧ ∀ b : v.index, v.toFun b ∈ A := by
  constructor
  · intro hfreq
    have hdir : IsDirectedRel (fun p q : {j : u.index // u.toFun j ∈ A} ↦ u.rel p.1 q.1) := by
      refine ⟨?_, fun _ _ _ h₁ h₂ ↦ u.directed.trans h₁ h₂, fun p q ↦ ?_⟩
      · obtain ⟨i₀⟩ := u.directed.nonempty; obtain ⟨j, _, hjA⟩ := hfreq i₀; exact ⟨⟨j, hjA⟩⟩
      · obtain ⟨k₀, hkp, hkq⟩ := u.directed.directed p.1 q.1; obtain ⟨k, hkk₀, hkA⟩ := hfreq k₀
        exact ⟨⟨k, hkA⟩, u.directed.trans hkk₀ hkp, u.directed.trans hkk₀ hkq⟩
    let v : DirectedNet X :=
      ⟨{j : u.index // u.toFun j ∈ A}, {p | u.rel p.1.1 p.2.1}, hdir, fun p ↦ u.toFun p.1⟩
    refine ⟨v, isSubnetOf_iff.mpr ⟨Subtype.val, fun _ ↦ rfl, isKelleySubnetMap_iff.mpr fun d ↦ ?_⟩,
      fun b ↦ b.2⟩
    obtain ⟨j, hjd, hjA⟩ := hfreq d; exact ⟨⟨j, hjA⟩, fun _ hb ↦ u.directed.trans hb hjd⟩
  · rintro ⟨v, hsub, hvA⟩ i
    obtain ⟨φ, hφ_eq, hφ⟩ := isSubnetOf_iff.mp hsub
    obtain ⟨b₀, hb₀⟩ := (isKelleySubnetMap_iff.mp hφ) i
    obtain ⟨b₁, hb₁, _⟩ := v.directed.directed b₀ b₀; exact ⟨φ b₁, hb₀ b₁ hb₁, hφ_eq b₁ ▸ hvA b₁⟩

/-- The elementary (net) filter `_root_.netFilter u.rel u.toFun` of `u`. -/
def netFilter (u : DirectedNet X) : Filter X := _root_.netFilter u.rel u.toFun
theorem netFilter_def (u : DirectedNet X) : u.netFilter = _root_.netFilter u.rel u.toFun := rfl
/-- The net filter of a `DirectedNet` is always proper (`NeBot`). -/
instance instNeBotNetFilter (u : DirectedNet X) : u.netFilter.NeBot :=
  u.directed.neBot_netFilter u.toFun
theorem mem_netFilter_iff {u : DirectedNet X} {A : Set X} :
    A ∈ u.netFilter ↔ ∃ i : u.index, ∀ j : u.index, u.rel j i → u.toFun j ∈ A :=
  _root_.mem_netFilter_iff u.directed
theorem eventuallyIn_iff_mem_netFilter {u : DirectedNet X} {A : Set X} :
    u.EventuallyIn A ↔ A ∈ u.netFilter := eventuallyIn_iff_forall.trans mem_netFilter_iff.symm
theorem tail_mem_netFilter (u : DirectedNet X) (i : u.index) : u.tail i ∈ u.netFilter :=
  eventuallyIn_iff_mem_netFilter.mp ⟨i, Subset.rfl⟩
@[simp, grind =] theorem netFilter_const (x : X) : (const X x).netFilter = pure x := by
  ext A; rw [mem_netFilter_iff, Filter.mem_pure]
  exact ⟨fun ⟨_, hi⟩ ↦ hi PUnit.unit trivial, fun hx ↦ ⟨PUnit.unit, fun _ _ ↦ hx⟩⟩
@[simp, grind =] theorem netFilter_comp {Y : Type u} (u : DirectedNet X) (f : X → Y) :
    (u.comp f).netFilter = Filter.map f u.netFilter := by
  ext A; rw [mem_netFilter_iff, Filter.mem_map, mem_netFilter_iff]; rfl
@[simp, grind =] theorem netFilter_ofLiftRel {D : Type} (r : D → D → Prop) (hr : IsDirectedRel r)
    (x : D → X) : (ofLiftRel (X := X) r hr x).netFilter = _root_.netFilter r x := by
  ext A; rw [mem_netFilter_iff, _root_.mem_netFilter_iff hr]
  exact ⟨fun ⟨i₀, hi₀⟩ ↦ ⟨i₀.down, fun d hd ↦ hi₀ (ULift.up d) hd⟩,
    fun ⟨d₀, hd₀⟩ ↦ ⟨ULift.up d₀, fun i hi ↦ hd₀ i.down hi⟩⟩
@[simp, grind =] theorem netFilter_ofSeq (x : ℕ → X) :
    (ofSeq x).netFilter = Filter.map x Filter.atTop := by
  rw [ofSeq, netFilter_ofLiftRel, _root_.netFilter_def, directedTailFilter_nat_ge_eq_atTop]
theorem netFilter_biNet {X : Type u} {Y : Type v} (u : DirectedNet X) (v : DirectedNet Y) :
    (u.biNet v).netFilter = u.netFilter ×ˢ v.netFilter := by
  ext S; rw [mem_netFilter_iff, Filter.mem_prod_iff]; constructor
  · rintro ⟨p₀, hp₀⟩
    refine ⟨u.tail p₀.1, u.tail_mem_netFilter p₀.1, v.tail p₀.2, v.tail_mem_netFilter p₀.2, ?_⟩
    rintro ⟨x, y⟩ ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩; exact hp₀ (i, j) ⟨hi, hj⟩
  · rintro ⟨A, hA, B, hB, hAB⟩
    obtain ⟨i₀, hi₀⟩ := mem_netFilter_iff.mp hA; obtain ⟨j₀, hj₀⟩ := mem_netFilter_iff.mp hB
    exact ⟨(i₀, j₀), fun p hp ↦ hAB ⟨hi₀ p.1 hp.1, hj₀ p.2 hp.2⟩⟩
theorem netFilter_tailNet (u : DirectedNet X) (i₀ : u.index) :
    (u.tailNet i₀).netFilter = u.netFilter := by
  ext A; rw [mem_netFilter_iff, mem_netFilter_iff]; constructor
  · rintro ⟨p₀, hp₀⟩; exact ⟨p₀.1, fun j hj ↦ hp₀ ⟨j, u.directed.trans hj p₀.2⟩ hj⟩
  · rintro ⟨j₀, hj₀⟩; obtain ⟨k, hki₀, hkj₀⟩ := u.directed.directed i₀ j₀
    exact ⟨⟨k, hki₀⟩, fun p hp ↦ hj₀ p.1 (u.directed.trans hp hkj₀)⟩
theorem IsSubnetOf.netFilter_le {u v : DirectedNet X} (h : u.IsSubnetOf v) :
    u.netFilter ≤ v.netFilter := IsKelleySubnet.netFilter_le v.directed h

/-- The derived `𝒪`-filter collection $\mathcal{F}_u^{\mathcal{O}}$ of subsets containing a
set `O ∈ 𝒪` that contains a tail of `u`. -/
def derivedOpenFilter (u : DirectedNet X) (𝒪 : Set (Set X)) : Set (Set X) :=
  {A : Set X | ∃ O ∈ 𝒪, u.EventuallyIn O ∧ O ⊆ A}
theorem derivedOpenFilter_def (u : DirectedNet X) (𝒪 : Set (Set X)) :
    u.derivedOpenFilter 𝒪 = {A : Set X | ∃ O ∈ 𝒪, u.EventuallyIn O ∧ O ⊆ A} := rfl
@[simp, grind =] theorem mem_derivedOpenFilter_iff {u : DirectedNet X} {𝒪 : Set (Set X)}
    {A : Set X} : A ∈ u.derivedOpenFilter 𝒪 ↔ ∃ O ∈ 𝒪, u.EventuallyIn O ∧ O ⊆ A := Iff.rfl

/-- Convert a proper Mathlib filter `F : Filter X` into a canonical `DirectedNet X`. -/
def ofFilter (F : Filter X) [F.NeBot] : DirectedNet X :=
  ⟨FilterNetIndex F, {p | filterNetRel F p.1 p.2}, isDirectedRel_filterNetRel F, filterNet F⟩
@[simp, grind =] theorem netFilter_ofFilter (F : Filter X) [F.NeBot] :
    (ofFilter F).netFilter = F := netFilter_filterNet F
end Basic

section Topological
variable {X : Type u} [TopologicalSpace X]

/-- The derived $\tau$-filter $\mathcal{F}_u = \mathcal{F}_u^\tau$ of a net `u` in `X`. -/
def derivedFilter (u : DirectedNet X) : Filter X where
  sets := u.derivedOpenFilter {O : Set X | IsOpen O}
  univ_sets := ⟨univ, isOpen_univ,
    let ⟨i₀⟩ := u.directed.nonempty; eventuallyIn_iff_forall.mpr ⟨i₀, fun _ _ ↦ trivial⟩,
    Subset.rfl⟩
  sets_of_superset := fun ⟨O, hO, hOu, hOA⟩ hAB ↦ ⟨O, hO, hOu, hOA.trans hAB⟩
  inter_sets := fun ⟨O₁, hO₁, hOu₁, hO₁A⟩ ⟨O₂, hO₂, hOu₂, hO₂B⟩ ↦
    ⟨O₁ ∩ O₂, hO₁.inter hO₂, hOu₁.inter hOu₂, inter_subset_inter hO₁A hO₂B⟩
theorem derivedFilter_def (u : DirectedNet X) :
    u.derivedFilter.sets = u.derivedOpenFilter {O : Set X | IsOpen O} := rfl
@[simp, grind =] theorem mem_derivedFilter_iff {u : DirectedNet X} {A : Set X} :
    A ∈ u.derivedFilter ↔ ∃ O : Set X, IsOpen O ∧ u.EventuallyIn O ∧ O ⊆ A := Iff.rfl
/-- The derived filter of a `DirectedNet` is proper (`NeBot`). -/
instance instNeBotDerivedFilter (u : DirectedNet X) : u.derivedFilter.NeBot := by
  rw [Filter.neBot_iff]; intro hbot
  have hempty : (∅ : Set X) ∈ u.derivedFilter := by rw [hbot]; trivial
  obtain ⟨_, _, ⟨i, hi⟩, hOempty⟩ := mem_derivedFilter_iff.mp hempty
  obtain ⟨_, hx⟩ := u.tail_nonempty i; exact hOempty (hi hx)
theorem netFilter_le_derivedFilter (u : DirectedNet X) : u.netFilter ≤ u.derivedFilter := by
  rintro A ⟨O, _, hOu, hOA⟩; exact eventuallyIn_iff_mem_netFilter.mp (hOu.mono hOA)

/-- Convergence `u.Tendsto x` of a `DirectedNet` to `x : X`. -/
def Tendsto (u : DirectedNet X) (x : X) : Prop := IsNetTendsto u.rel u.toFun x
@[grind =] theorem tendsto_iff {u : DirectedNet X} {x : X} :
    u.Tendsto x ↔ ∀ U ∈ 𝓝 x, ∃ i₀ : u.index, ∀ i : u.index, u.rel i i₀ → u.toFun i ∈ U :=
  isNetTendsto_iff
/-- `u.Tendsto x` holds iff `u.netFilter ≤ 𝓝 x`. -/
theorem tendsto_iff_netFilter_le {u : DirectedNet X} {x : X} :
    u.Tendsto x ↔ u.netFilter ≤ 𝓝 x := isNetTendsto_iff_netFilter_le u.directed
/-- `u.Tendsto x` holds iff `u.derivedFilter ≤ 𝓝 x`. -/
theorem tendsto_iff_derivedFilter_le {u : DirectedNet X} {x : X} :
    u.Tendsto x ↔ u.derivedFilter ≤ 𝓝 x := by
  rw [tendsto_iff_netFilter_le]
  refine ⟨fun h U hU ↦ ?_, fun h ↦ u.netFilter_le_derivedFilter.trans h⟩
  obtain ⟨O, hOU, hOopen, hxO⟩ := mem_nhds_iff.mp hU
  exact mem_derivedFilter_iff.mpr
    ⟨O, hOopen, eventuallyIn_iff_mem_netFilter.mpr (h (hOopen.mem_nhds hxO)), hOU⟩
@[simp] theorem tendsto_const (x : X) : (const X x).Tendsto x :=
  tendsto_iff_netFilter_le.mpr (by rw [netFilter_const]; exact pure_le_nhds x)
theorem tendsto_ofSeq_iff {x : ℕ → X} {a : X} :
    (ofSeq x).Tendsto a ↔ Filter.Tendsto x Filter.atTop (𝓝 a) := by
  rw [tendsto_iff_netFilter_le, netFilter_ofSeq]; exact Iff.rfl
theorem tendsto_ofFilter_iff (F : Filter X) [F.NeBot] (x : X) :
    (ofFilter F).Tendsto x ↔ F ≤ 𝓝 x := by rw [tendsto_iff_netFilter_le, netFilter_ofFilter]
theorem Tendsto.unique [T2Space X] {u : DirectedNet X} {a b : X}
    (ha : u.Tendsto a) (hb : u.Tendsto b) : a = b := IsNetTendsto.unique u.directed ha hb
theorem IsSubnetOf.tendsto {u v : DirectedNet X} {x : X} (h : u.IsSubnetOf v)
    (hv : v.Tendsto x) : u.Tendsto x := IsKelleySubnet.isNetTendsto h hv
theorem Tendsto.comp {Y : Type u} [TopologicalSpace Y] {u : DirectedNet X} {x : X}
    {f : X → Y} (hf : Continuous f) (hu : u.Tendsto x) : (u.comp f).Tendsto (f x) :=
  IsNetTendsto.comp_continuous hf hu
theorem Tendsto.biNet {Y : Type v} [TopologicalSpace Y] {u : DirectedNet X} {v : DirectedNet Y}
    {x : X} {y : Y} (hu : u.Tendsto x) (hv : v.Tendsto y) : (u.biNet v).Tendsto (x, y) := by
  rw [tendsto_iff_netFilter_le, netFilter_biNet, nhds_prod_eq]
  exact Filter.prod_mono (tendsto_iff_netFilter_le.mp hu) (tendsto_iff_netFilter_le.mp hv)
end Topological
end DirectedNet

/-! ### $u$-structures, net-approach spaces, NAC spaces, and graded bases -/

namespace BaseSpace

/-! #### $u$-structures and $u$-spaces -/

section UStructures

/-- A $u$-structure on a topological space `X` with target topological space `Z` is a continuous
map `u : X × X → Z`. -/
@[ext]
structure UStructure (X : Type u) (Z : Type v) [TopologicalSpace X] [TopologicalSpace Z] where
  /-- The underlying continuous map `u : X × X → Z`. -/
  u : X × X → Z
  /-- Continuity of `u` on `X × X`. -/
  continuous_u : Continuous u

namespace UStructure

variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]

/-- The $u$-ball $B^u_\varepsilon(x) = \{y \in X \mid u(x, y) \in \varepsilon\}$ of radius
`ε : Set Z` centered at `x : X`. -/
def uBall (S : UStructure X Z) (ε : Set Z) (x : X) : Set X := {y : X | S.u (x, y) ∈ ε}

theorem uBall_def (S : UStructure X Z) (ε : Set Z) (x : X) :
    S.uBall ε x = {y : X | S.u (x, y) ∈ ε} := rfl
@[simp, grind =] theorem mem_uBall_iff {S : UStructure X Z} {ε : Set Z} {x y : X} :
    y ∈ S.uBall ε x ↔ S.u (x, y) ∈ ε := Iff.rfl
@[simp] theorem uBall_inter (S : UStructure X Z) (ε₁ ε₂ : Set Z) (x : X) :
    S.uBall (ε₁ ∩ ε₂) x = S.uBall ε₁ x ∩ S.uBall ε₂ x := rfl
@[simp] theorem uBall_union (S : UStructure X Z) (ε₁ ε₂ : Set Z) (x : X) :
    S.uBall (ε₁ ∪ ε₂) x = S.uBall ε₁ x ∪ S.uBall ε₂ x := rfl
theorem uBall_mono (S : UStructure X Z) {ε₁ ε₂ : Set Z} (h : ε₁ ⊆ ε₂) (x : X) :
    S.uBall ε₁ x ⊆ S.uBall ε₂ x := fun _ hy ↦ h hy
@[simp] theorem uBall_empty (S : UStructure X Z) (x : X) : S.uBall ∅ x = ∅ := rfl
@[simp] theorem uBall_univ (S : UStructure X Z) (x : X) : S.uBall univ x = univ := rfl

/-- A net `s : DirectedNet X` is $u$-Cauchy if the bi-net `(i, j) ↦ u (s i, s j)` converges in
`Z` to some diagonal value `u (x, x)`. -/
def IsUCauchy (S : UStructure X Z) (s : DirectedNet X) : Prop :=
  ∃ x : X, IsNetTendsto (s.biNet s).rel (fun p ↦ S.u (s.toFun p.1, s.toFun p.2)) (S.u (x, x))
@[grind =] theorem isUCauchy_iff {S : UStructure X Z} {s : DirectedNet X} :
    S.IsUCauchy s ↔ ∃ x : X, IsNetTendsto (s.biNet s).rel
      (fun p ↦ S.u (s.toFun p.1, s.toFun p.2)) (S.u (x, x)) := Iff.rfl
/-- A net is $u$-Cauchy iff its bi-net converges to a point in `S.u '' Set.diagonal X`. -/
theorem isUCauchy_iff_exists_mem_image_diagonal {S : UStructure X Z} {s : DirectedNet X} :
    S.IsUCauchy s ↔ ∃ z ∈ S.u '' Set.diagonal X,
      IsNetTendsto (s.biNet s).rel (fun p ↦ S.u (s.toFun p.1, s.toFun p.2)) z := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨S.u (x, x), ⟨(x, x), Set.mem_diagonal x, rfl⟩, hx⟩
  · rintro ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, hz⟩; obtain rfl : x = y := hxy; exact ⟨x, hz⟩
/-- Every convergent net is $u$-Cauchy. -/
theorem IsUCauchy.of_tendsto (S : UStructure X Z) {s : DirectedNet X} {x : X}
    (hs : s.Tendsto x) : S.IsUCauchy s :=
  ⟨x, IsNetTendsto.comp_continuous S.continuous_u (hs.biNet hs)⟩

/-- A space `X` is $u$-complete if every $u$-Cauchy net in `X` converges in `X`. -/
def IsUComplete (S : UStructure X Z) : Prop :=
  ∀ s : DirectedNet X, S.IsUCauchy s → ∃ x : X, s.Tendsto x
@[grind =] theorem isUComplete_iff {S : UStructure X Z} :
    S.IsUComplete ↔ ∀ s : DirectedNet X, S.IsUCauchy s → ∃ x : X, s.Tendsto x := Iff.rfl

/-- The topology $\tau_u$ induced on `X` by a $u$-structure `S` and a nonempty collection
`E : Set (Set Z)` closed under binary intersections. -/
@[instance_reducible]
def uTopology (S : UStructure X Z) (E : Set (Set Z))
    (hE_ne : E.Nonempty) (hE_inter : ∀ ε₁ ∈ E, ∀ ε₂ ∈ E, ε₁ ∩ ε₂ ∈ E) : TopologicalSpace X where
  IsOpen O := ∀ x ∈ O, ∃ ε ∈ E, S.uBall ε x ⊆ O
  isOpen_univ := fun _ _ ↦ let ⟨ε, hε⟩ := hE_ne; ⟨ε, hε, Set.subset_univ _⟩
  isOpen_inter := fun _ _ h₁ h₂ x ⟨hx₁, hx₂⟩ ↦
    let ⟨ε₁, hε₁, hO₁⟩ := h₁ x hx₁; let ⟨ε₂, hε₂, hO₂⟩ := h₂ x hx₂
    ⟨ε₁ ∩ ε₂, hE_inter ε₁ hε₁ ε₂ hε₂, fun _ hy ↦ ⟨hO₁ hy.1, hO₂ hy.2⟩⟩
  isOpen_sUnion := fun _ hs x ⟨O, hOs, hxO⟩ ↦
    let ⟨ε, hε, hO⟩ := hs O hOs x hxO; ⟨ε, hε, hO.trans (Set.subset_sUnion_of_mem hOs)⟩
@[simp] theorem isOpen_uTopology_iff {S : UStructure X Z} {E : Set (Set Z)}
    {hE_ne : E.Nonempty} {hE_inter : ∀ ε₁ ∈ E, ∀ ε₂ ∈ E, ε₁ ∩ ε₂ ∈ E} {O : Set X} :
    @IsOpen X (S.uTopology E hE_ne hE_inter) O ↔ ∀ x ∈ O, ∃ ε ∈ E, S.uBall ε x ⊆ O := Iff.rfl

/-- When `E` consists of open sets in `Z` and contains every `S.u (x, x)`, every $\tau_u$-open
set is open in `X`. -/
theorem uTopology_le_of_isOpen (S : UStructure X Z) {E : Set (Set Z)}
    (hE_ne : E.Nonempty) (hE_inter : ∀ ε₁ ∈ E, ∀ ε₂ ∈ E, ε₁ ∩ ε₂ ∈ E)
    (hE_open : ∀ ε ∈ E, IsOpen ε) (hdiag : ∀ ε ∈ E, ∀ x : X, S.u (x, x) ∈ ε) :
    ‹TopologicalSpace X› ≤ S.uTopology E hE_ne hE_inter := by
  intro O hO; rw [isOpen_iff_forall_mem_open]; intro x hx
  obtain ⟨ε, hε, hsub⟩ := isOpen_uTopology_iff.mp hO x hx
  exact ⟨S.uBall ε x, hsub,
    (hE_open ε hε).preimage (S.continuous_u.comp (continuous_const.prodMk continuous_id)),
    hdiag ε hε x⟩

/-- `S.IsUSpace E hE_ne hE_inter` asserts that the ambient topology on `X` equals $\tau_u$. -/
def IsUSpace (S : UStructure X Z) (E : Set (Set Z))
    (hE_ne : E.Nonempty) (hE_inter : ∀ ε₁ ∈ E, ∀ ε₂ ∈ E, ε₁ ∩ ε₂ ∈ E) : Prop :=
  ‹TopologicalSpace X› = S.uTopology E hE_ne hE_inter
@[grind =] theorem isUSpace_iff {S : UStructure X Z} {E : Set (Set Z)}
    {hE_ne : E.Nonempty} {hE_inter : ∀ ε₁ ∈ E, ∀ ε₂ ∈ E, ε₁ ∩ ε₂ ∈ E} :
    S.IsUSpace E hE_ne hE_inter ↔ ‹TopologicalSpace X› = S.uTopology E hE_ne hE_inter := Iff.rfl
theorem isUSpace_iff_isOpen {S : UStructure X Z} {E : Set (Set Z)}
    {hE_ne : E.Nonempty} {hE_inter : ∀ ε₁ ∈ E, ∀ ε₂ ∈ E, ε₁ ∩ ε₂ ∈ E} :
    S.IsUSpace E hE_ne hE_inter ↔
      ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ ε ∈ E, S.uBall ε x ⊆ O := by
  rw [isUSpace_iff, TopologicalSpace.ext_iff]; rfl

/-- Characterization of the $\tau_u$-interior under diagonal membership and relation-composition
refinement (footnote 5 of `Completeness.tex`). -/
theorem uInterior_eq (S : UStructure X Z) {E : Set (Set Z)}
    (hE_ne : E.Nonempty) (hE_inter : ∀ ε₁ ∈ E, ∀ ε₂ ∈ E, ε₁ ∩ ε₂ ∈ E)
    (hdiag : ∀ ε ∈ E, ∀ x : X, S.u (x, x) ∈ ε)
    (hcomp : ∀ ε ∈ E, ∃ ε' ∈ E,
      ∀ x y z : X, S.u (x, y) ∈ ε' → S.u (y, z) ∈ ε' → S.u (x, z) ∈ ε) (A : Set X) :
    @interior X (S.uTopology E hE_ne hE_inter) A = {x : X | ∃ ε ∈ E, S.uBall ε x ⊆ A} := by
  let O : Set X := {x : X | ∃ ε ∈ E, S.uBall ε x ⊆ A}
  have hOA : O ⊆ A := fun _ ⟨ε, hε, hsub⟩ ↦ hsub (hdiag ε hε _)
  have hOopen : @IsOpen X (S.uTopology E hE_ne hE_inter) O := by
    rw [isOpen_uTopology_iff]; rintro x ⟨ε, hε, hsub⟩; obtain ⟨ε', hε', hcomp'⟩ := hcomp ε hε
    exact ⟨ε', hε', fun y hy ↦ ⟨ε', hε', fun z hz ↦ hsub (hcomp' x y z hy hz)⟩⟩
  refine Subset.antisymm (fun x hx ↦ ?_)
    (@interior_maximal X (S.uTopology E hE_ne hE_inter) A O hOA hOopen)
  obtain ⟨ε, hε, hsub⟩ :=
    isOpen_uTopology_iff.mp (@isOpen_interior X (S.uTopology E hE_ne hE_inter) A) x hx
  exact ⟨ε, hε, hsub.trans (@interior_subset X (S.uTopology E hE_ne hE_inter) A)⟩

end UStructure

section CanonicalUStructures

/-- The radial family `{[0, r) | r > 0}` in `ℝ≥0` for metric $u$-structures. -/
def metricBallSets : Set (Set ℝ≥0) := {s : Set ℝ≥0 | ∃ r : ℝ≥0, 0 < r ∧ s = Set.Iio r}
/-- `metricBallSets` is nonempty. -/
theorem metricBallSets_nonempty : metricBallSets.Nonempty := ⟨Set.Iio 1, 1, one_pos, rfl⟩
/-- `metricBallSets` is closed under binary intersections. -/
theorem metricBallSets_inter :
    ∀ ε₁ ∈ metricBallSets, ∀ ε₂ ∈ metricBallSets, ε₁ ∩ ε₂ ∈ metricBallSets := by
  rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩; exact ⟨min r₁ r₂, lt_min hr₁ hr₂, Set.Iio_inter_Iio⟩

/-- Canonical $u$-structure on a pseudometric space `X` via `nndist : X × X → ℝ≥0`. -/
def metricUStructure (X : Type u) [PseudoMetricSpace X] : UStructure X ℝ≥0 :=
  ⟨fun p ↦ nndist p.1 p.2, continuous_nndist⟩
@[simp, grind =] theorem metricUStructure_u {X : Type u} [PseudoMetricSpace X] (p : X × X) :
    (metricUStructure X).u p = nndist p.1 p.2 := rfl
@[simp] theorem uBall_metricUStructure {X : Type u} [PseudoMetricSpace X] (r : ℝ≥0) (x : X) :
    (metricUStructure X).uBall (Set.Iio r) x = Metric.ball x r := by
  ext y; simp only [UStructure.mem_uBall_iff, metricUStructure_u, Set.mem_Iio, Metric.mem_ball,
    dist_comm, ← NNReal.coe_lt_coe, coe_nndist]

/-- Every pseudometric space is a $u$-space under `metricUStructure X` and `metricBallSets`. -/
theorem isUSpace_metricUStructure (X : Type u) [PseudoMetricSpace X] :
    (metricUStructure X).IsUSpace metricBallSets metricBallSets_nonempty metricBallSets_inter := by
  rw [UStructure.isUSpace_iff_isOpen]; intro O; rw [Metric.isOpen_iff]; constructor
  · intro hO x hx; obtain ⟨r, hr, hsub⟩ := hO x hx; let r' : ℝ≥0 := ⟨r, hr.le⟩
    refine ⟨Set.Iio r', ⟨r', hr, rfl⟩, ?_⟩; rw [uBall_metricUStructure]; exact hsub
  · intro hO x hx; obtain ⟨_, ⟨r, hr, rfl⟩, hsub⟩ := hO x hx
    refine ⟨r, hr, ?_⟩; rw [← uBall_metricUStructure]; exact hsub

/-- In a pseudometric space, a `DirectedNet` is $u$-Cauchy for `metricUStructure X` iff its net
filter is Cauchy. -/
theorem isUCauchy_metricUStructure_iff {X : Type u} [PseudoMetricSpace X] (s : DirectedNet X) :
    (metricUStructure X).IsUCauchy s ↔ Cauchy s.netFilter := by
  rw [UStructure.isUCauchy_iff, Metric.cauchy_iff]; constructor
  · rintro ⟨x, hx⟩; refine ⟨s.instNeBotNetFilter, fun ε hε ↦ ?_⟩
    have hzero : (metricUStructure X).u (x, x) = 0 := nndist_self x
    rw [isNetTendsto_iff, hzero] at hx
    obtain ⟨p₀, hp₀⟩ := hx (Metric.ball (0 : ℝ≥0) ε) (Metric.ball_mem_nhds 0 hε)
    obtain ⟨i₀, hi₁, hi₂⟩ := s.directed.directed p₀.1 p₀.2
    refine ⟨s.tail i₀, s.tail_mem_netFilter i₀, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have hij := hp₀ (i, j) ⟨s.directed.trans hi hi₁, s.directed.trans hj hi₂⟩
    rwa [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg _), metricUStructure_u, coe_nndist] at hij
  · rintro ⟨_, hC⟩; obtain ⟨i_x⟩ := s.directed.nonempty
    refine ⟨s.toFun i_x, isNetTendsto_iff.mpr fun U hU ↦ ?_⟩
    have hzero : (metricUStructure X).u (s.toFun i_x, s.toFun i_x) = 0 := nndist_self _
    rw [hzero] at hU; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨t, ht, hdiam⟩ := hC ε hε; obtain ⟨i₀, hi₀⟩ := DirectedNet.mem_netFilter_iff.mp ht
    refine ⟨(i₀, i₀), fun p hp ↦ hball ?_⟩
    have hdist : dist (s.toFun p.1) (s.toFun p.2) < ε := hdiam _ (hi₀ p.1 hp.1) _ (hi₀ p.2 hp.2)
    rwa [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg _), metricUStructure_u, coe_nndist]

/-- A pseudometric space is $u$-complete under `metricUStructure` iff it is complete. -/
theorem isUComplete_metricUStructure_iff (X : Type u) [PseudoMetricSpace X] :
    (metricUStructure X).IsUComplete ↔ CompleteSpace X := by
  constructor
  · intro hcomp; refine ⟨fun {F} hF ↦ ?_⟩; have _ : F.NeBot := hF.1
    obtain ⟨x, hx⟩ := hcomp (DirectedNet.ofFilter F)
      ((isUCauchy_metricUStructure_iff (DirectedNet.ofFilter F)).mpr (by simpa using hF))
    exact ⟨x, (DirectedNet.tendsto_ofFilter_iff F x).mp hx⟩
  · intro hcomp s hs
    obtain ⟨x, hx⟩ := hcomp.complete ((isUCauchy_metricUStructure_iff s).mp hs)
    exact ⟨x, DirectedNet.tendsto_iff_netFilter_le.mpr hx⟩

/-- Open neighborhoods of `1` in a topological group `X`. -/
def topGroupNhdsOneSets (X : Type u) [Group X] [TopologicalSpace X] : Set (Set X) :=
  {Q : Set X | IsOpen Q ∧ (1 : X) ∈ Q}
/-- `topGroupNhdsOneSets X` is nonempty. -/
theorem topGroupNhdsOneSets_nonempty (X : Type u) [Group X] [TopologicalSpace X] :
    (topGroupNhdsOneSets X).Nonempty := ⟨univ, isOpen_univ, mem_univ 1⟩
/-- `topGroupNhdsOneSets X` is closed under binary intersections. -/
theorem topGroupNhdsOneSets_inter (X : Type u) [Group X] [TopologicalSpace X] :
    ∀ Q₁ ∈ topGroupNhdsOneSets X, ∀ Q₂ ∈ topGroupNhdsOneSets X, Q₁ ∩ Q₂ ∈ topGroupNhdsOneSets X :=
  fun _ h₁ _ h₂ ↦ ⟨h₁.1.inter h₂.1, h₁.2, h₂.2⟩

/-- Canonical $u$-structure on a topological group `X` via `(x, y) ↦ x * y⁻¹`. -/
def topGroupUStructure (X : Type u) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] :
    UStructure X X := ⟨fun p ↦ p.1 * p.2⁻¹, continuous_fst.mul continuous_snd.inv⟩
@[simp, grind =] theorem topGroupUStructure_u {X : Type u} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] (p : X × X) : (topGroupUStructure X).u p = p.1 * p.2⁻¹ := rfl

/-- Every topological group is a $u$-space under `topGroupUStructure X`. -/
theorem isUSpace_topGroupUStructure (X : Type u) [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] :
    (topGroupUStructure X).IsUSpace (topGroupNhdsOneSets X)
      (topGroupNhdsOneSets_nonempty X) (topGroupNhdsOneSets_inter X) := by
  rw [UStructure.isUSpace_iff_isOpen]; intro O; constructor
  · intro hO x hx; let Q : Set X := (fun z : X ↦ z⁻¹ * x) ⁻¹' O
    refine ⟨Q, ⟨hO.preimage (continuous_inv.mul continuous_const), by simp [Q, hx]⟩,
      fun y hy ↦ by simpa [Q, UStructure.mem_uBall_iff] using hy⟩
  · intro hO; rw [isOpen_iff_forall_mem_open]; intro x hx
    obtain ⟨Q, ⟨hQopen, h1Q⟩, hsub⟩ := hO x hx
    exact ⟨(topGroupUStructure X).uBall Q x, hsub,
      hQopen.preimage (continuous_const.mul continuous_inv),
      by simp [UStructure.mem_uBall_iff, h1Q]⟩

/-- The full uniformity entourage family on `X`. -/
def uniformEntourageSets (X : Type u) [UniformSpace X] : Set (Set (X × X)) := (𝓤 X).sets
/-- `uniformEntourageSets X` is nonempty. -/
theorem uniformEntourageSets_nonempty (X : Type u) [UniformSpace X] :
    (uniformEntourageSets X).Nonempty := ⟨univ, Filter.univ_mem⟩
/-- `uniformEntourageSets X` is closed under binary intersections. -/
theorem uniformEntourageSets_inter (X : Type u) [UniformSpace X] :
    ∀ U₁ ∈ uniformEntourageSets X, ∀ U₂ ∈ uniformEntourageSets X,
      U₁ ∩ U₂ ∈ uniformEntourageSets X := fun _ h₁ _ h₂ ↦ Filter.inter_mem h₁ h₂

/-- The open entourage family `{U ∈ 𝓤 X | IsOpen U}` on `X`. -/
def uniformOpenEntourageSets (X : Type u) [UniformSpace X] : Set (Set (X × X)) :=
  {U : Set (X × X) | U ∈ 𝓤 X ∧ IsOpen U}
/-- `uniformOpenEntourageSets X` is nonempty. -/
theorem uniformOpenEntourageSets_nonempty (X : Type u) [UniformSpace X] :
    (uniformOpenEntourageSets X).Nonempty := ⟨univ, Filter.univ_mem, isOpen_univ⟩
/-- `uniformOpenEntourageSets X` is closed under binary intersections. -/
theorem uniformOpenEntourageSets_inter (X : Type u) [UniformSpace X] :
    ∀ U₁ ∈ uniformOpenEntourageSets X, ∀ U₂ ∈ uniformOpenEntourageSets X,
      U₁ ∩ U₂ ∈ uniformOpenEntourageSets X :=
  fun _ h₁ _ h₂ ↦ ⟨Filter.inter_mem h₁.1 h₂.1, h₁.2.inter h₂.2⟩

/-- Canonical $u$-structure on a uniform space `X` via `id : X × X → X × X`. -/
def uniformUStructure (X : Type u) [UniformSpace X] : UStructure X (X × X) := ⟨id, continuous_id⟩
@[simp, grind =] theorem uniformUStructure_u {X : Type u} [UniformSpace X] (p : X × X) :
    (uniformUStructure X).u p = p := rfl

/-- Every uniform space is a $u$-space under `uniformUStructure X` and `uniformEntourageSets X`. -/
theorem isUSpace_uniformUStructure (X : Type u) [UniformSpace X] :
    (uniformUStructure X).IsUSpace (uniformEntourageSets X)
      (uniformEntourageSets_nonempty X) (uniformEntourageSets_inter X) := by
  rw [UStructure.isUSpace_iff_isOpen]; intro O; rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ ↦ ?_; rw [UniformSpace.nhds_eq_comap_uniformity, Filter.mem_comap]
  exact ⟨fun ⟨U, hU, hsub⟩ ↦ ⟨U, hU, fun _ hy ↦ hsub hy⟩,
    fun ⟨U, hU, hsub⟩ ↦ ⟨U, hU, fun _ hy ↦ hsub hy⟩⟩

/-- Every uniform space is a $u$-space under `uniformUStructure X` and
`uniformOpenEntourageSets X` (consisting strictly of open entourages). -/
theorem isUSpace_uniformUStructure_open (X : Type u) [UniformSpace X] :
    (uniformUStructure X).IsUSpace (uniformOpenEntourageSets X)
      (uniformOpenEntourageSets_nonempty X) (uniformOpenEntourageSets_inter X) := by
  rw [UStructure.isUSpace_iff_isOpen]; intro O; rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ ↦ ?_; rw [UniformSpace.nhds_eq_comap_uniformity, Filter.mem_comap]
  constructor
  · rintro ⟨U, hU, hsub⟩
    obtain ⟨V, ⟨hVU, hVopen⟩, hVUsub⟩ := uniformity_hasBasis_open.mem_iff.mp hU
    exact ⟨V, ⟨hVU, hVopen⟩, fun _ hy ↦ hsub (hVUsub hy)⟩
  · rintro ⟨V, ⟨hVU, _⟩, hsub⟩; exact ⟨V, hVU, fun _ hy ↦ hsub hy⟩

/-- For `uniformUStructure X`, a net is $u$-Cauchy if and only if it converges in `X`. -/
theorem isUCauchy_uniformUStructure_iff {X : Type u} [UniformSpace X] (s : DirectedNet X) :
    (uniformUStructure X).IsUCauchy s ↔ ∃ x : X, s.Tendsto x := by
  constructor
  · rintro ⟨x, hx⟩; refine ⟨x, DirectedNet.tendsto_iff_netFilter_le.mpr fun U hU ↦ ?_⟩
    obtain ⟨p₀, hp₀⟩ := isNetTendsto_iff.mp (IsNetTendsto.comp_continuous continuous_fst hx) U hU
    obtain ⟨j₀, hj₀, _⟩ := s.directed.directed p₀.2 p₀.2
    exact DirectedNet.mem_netFilter_iff.mpr ⟨p₀.1, fun i hi ↦ hp₀ (i, j₀) ⟨hi, hj₀⟩⟩
  · rintro ⟨x, hx⟩; exact UStructure.IsUCauchy.of_tendsto (uniformUStructure X) hx

/-- Concrete $u$-structure on `ℝ` via `nndist : ℝ × ℝ → ℝ≥0`. -/
def realUStructure : UStructure ℝ ℝ≥0 := metricUStructure ℝ
/-- `ℝ` is a $u$-space under `realUStructure`. -/
theorem isUSpace_realUStructure :
    realUStructure.IsUSpace metricBallSets metricBallSets_nonempty metricBallSets_inter :=
  isUSpace_metricUStructure ℝ
/-- `ℝ` is $u$-complete under `realUStructure`. -/
theorem isUComplete_realUStructure : realUStructure.IsUComplete :=
  (isUComplete_metricUStructure_iff ℝ).mpr inferInstance

private theorem tendsto_one_div_add_zero_real :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  exact hle.trans_lt hN

/-- Positive witness on `ℝ`: `n ↦ 1 / (n + 1 : ℝ)` is $u$-Cauchy for `realUStructure`. -/
theorem isUCauchy_realUStructure_harmonic :
    realUStructure.IsUCauchy (DirectedNet.ofSeq fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) :=
  UStructure.IsUCauchy.of_tendsto realUStructure
    (DirectedNet.tendsto_ofSeq_iff.mpr tendsto_one_div_add_zero_real)

/-- Negative witness on `ℝ`: `n ↦ (n : ℝ)` is not $u$-Cauchy for `realUStructure`. -/
theorem not_isUCauchy_realUStructure_natCast :
    ¬ realUStructure.IsUCauchy (DirectedNet.ofSeq fun n : ℕ ↦ (n : ℝ)) := by
  intro hs; obtain ⟨x, hx⟩ := isUComplete_realUStructure _ hs
  rw [DirectedNet.tendsto_ofSeq_iff] at hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx (Metric.ball_mem_nhds x one_pos))
  obtain ⟨M, hM⟩ := exists_nat_gt (|x| + 1)
  have h1 := hN (max N M) (le_max_left N M); rw [Metric.mem_ball, Real.dist_eq] at h1
  have h2 : ((max N M : ℕ) : ℝ) ≤ |x| + 1 := by
    have := abs_sub_abs_le_abs_sub ((max N M : ℕ) : ℝ) x
    linarith [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (max N M))]
  have h3 : (M : ℝ) ≤ (max N M : ℕ) := Nat.cast_le.mpr (le_max_right N M); linarith

/-- Non-completeness witness for `uniformUStructure` (erratum on item (iii)): on `(0, 1) ⊂ ℝ`,
`n ↦ 1 / (n + 2)` has a Cauchy net filter yet is not $u$-Cauchy for
`uniformUStructure (Ioo (0 : ℝ) 1)`. -/
theorem exists_cauchy_not_isUCauchy_uniformUStructure_Ioo :
    ∃ s : DirectedNet (Set.Ioo (0 : ℝ) 1),
      Cauchy s.netFilter ∧ ¬ (uniformUStructure (Set.Ioo (0 : ℝ) 1)).IsUCauchy s := by
  let f : ℕ → Set.Ioo (0 : ℝ) 1 := fun n ↦ ⟨1 / ((n : ℝ) + 2), by positivity, by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  refine ⟨DirectedNet.ofSeq f, ?_, ?_⟩
  · rw [DirectedNet.netFilter_ofSeq, Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨f '' Set.Ici N,
      Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨n, hn, rfl⟩⟩), ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have hi' : (N : ℝ) ≤ i := Nat.cast_le.mpr hi; have hj' : (N : ℝ) ≤ j := Nat.cast_le.mpr hj
    have hi_pos : (0 : ℝ) < (f i : ℝ) := (f i).2.1; have hj_pos : (0 : ℝ) < (f j : ℝ) := (f j).2.1
    have hi_lt : (f i : ℝ) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hN
    have hj_lt : (f j : ℝ) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hN
    change |(f i : ℝ) - (f j : ℝ)| < ε; rw [abs_lt]; constructor <;> linarith
  · rw [isUCauchy_uniformUStructure_iff]; rintro ⟨x, hx⟩; rw [DirectedNet.tendsto_ofSeq_iff] at hx
    have hcoe : Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ)) Filter.atTop (𝓝 (x : ℝ)) :=
      (continuous_subtype_val.continuousAt.tendsto (x := x)).comp hx
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using tendsto_one_div_add_zero_real.comp (Filter.tendsto_add_atTop_nat 1)
    exact absurd (tendsto_nhds_unique hcoe htend0) x.2.1.ne'

end CanonicalUStructures
end UStructures

/-! #### Net-approach spaces -/

section NetApproachSpaces

/-- A net-approach structure on a topological space `X` consists of a sufficient family
`sufficientNets` of nets and an approach relation `approaches` satisfying `NetAppAx1`--`NetAppAx4`.
-/
@[ext]
structure NetApproachSpace (X : Type u) [TopologicalSpace X] where
  /-- The sufficient family $N(X)$ of nets in `X`. -/
  sufficientNets : Set (DirectedNet X)
  /-- Constant nets belong to `sufficientNets`. -/
  const_mem : ∀ x : X, DirectedNet.const X x ∈ sufficientNets
  /-- `sufficientNets` is closed under taking Kelley subnets. -/
  subnet_mem : ∀ ⦃u v : DirectedNet X⦄, v ∈ sufficientNets → u.IsSubnetOf v → u ∈ sufficientNets
  /-- The net-approach relation $u \rightarrowtail v$, stored as a subset of pairs `(u, v)`. -/
  approachSet : Set (DirectedNet X × DirectedNet X)
  /-- Axiom 1 (`NetAppAx1`): approach to a constant net agrees with topological convergence. -/
  ax1 : ∀ {u : DirectedNet X}, u ∈ sufficientNets →
    ∀ x : X, ((u, DirectedNet.const X x) ∈ approachSet ↔ u.Tendsto x)
  /-- Axiom 2 (`NetAppAx2`): `approaches` is left hereditary along Kelley subnets. -/
  ax2 : ∀ {u v w : DirectedNet X}, u ∈ sufficientNets → v ∈ sufficientNets →
    w.IsSubnetOf u → (u, v) ∈ approachSet → (w, v) ∈ approachSet
  /-- Axiom 3 (`NetAppAx3`): `approaches` is transitive on `sufficientNets`. -/
  ax3 : ∀ {u v w : DirectedNet X}, u ∈ sufficientNets → v ∈ sufficientNets →
    w ∈ sufficientNets → (u, v) ∈ approachSet → (v, w) ∈ approachSet → (u, w) ∈ approachSet
  /-- Axiom 4 (`NetAppAx4`): `approaches` is preserved by marginal convergence of bi-nets. -/
  ax4 : ∀ {I₁ J₁ I₂ J₂ : Type u} {rI₁ : I₁ → I₁ → Prop} {rJ₁ : J₁ → J₁ → Prop}
    {rI₂ : I₂ → I₂ → Prop} {rJ₂ : J₂ → J₂ → Prop}
    {u : I₁ → J₁ → X} {u' : J₁ → X} {v : I₂ → J₂ → X} {v' : J₂ → X}
    (hrI₁ : IsDirectedRel rI₁) (hrJ₁ : IsDirectedRel rJ₁)
    (hrI₂ : IsDirectedRel rI₂) (hrJ₂ : IsDirectedRel rJ₂),
    DirectedNet.bi hrI₁ hrJ₁ u ∈ sufficientNets →
    DirectedNet.bi hrI₂ hrJ₂ v ∈ sufficientNets →
    (∀ j : J₁, DirectedNet.ofRel rI₁ hrI₁ (fun i ↦ u i j) ∈ sufficientNets) →
    (∀ l : J₂, DirectedNet.ofRel rI₂ hrI₂ (fun k ↦ v k l) ∈ sufficientNets) →
    DirectedNet.ofRel rJ₁ hrJ₁ u' ∈ sufficientNets →
    DirectedNet.ofRel rJ₂ hrJ₂ v' ∈ sufficientNets →
    (DirectedNet.bi hrI₁ hrJ₁ u, DirectedNet.bi hrI₂ hrJ₂ v) ∈ approachSet →
    (∀ j, (DirectedNet.ofRel rI₁ hrI₁ (fun i ↦ u i j), DirectedNet.const X (u' j)) ∈ approachSet) →
    (∀ l, (DirectedNet.ofRel rI₂ hrI₂ (fun k ↦ v k l), DirectedNet.const X (v' l)) ∈ approachSet) →
    (DirectedNet.ofRel rJ₁ hrJ₁ u', DirectedNet.ofRel rJ₂ hrJ₂ v') ∈ approachSet

namespace NetApproachSpace
variable {X : Type u} [TopologicalSpace X]

/-- The net-approach relation $u \rightarrowtail v$. -/
def approaches (S : NetApproachSpace X) (u v : DirectedNet X) : Prop := (u, v) ∈ S.approachSet

/-- A net-approach space `S` is locally symmetric if `u →tail {x}` implies `{x} →tail u`. -/
def IsLocallySymmetric (S : NetApproachSpace X) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, u ∈ S.sufficientNets → ∀ x : X,
    S.approaches u (DirectedNet.const X x) → S.approaches (DirectedNet.const X x) u
@[grind =] theorem isLocallySymmetric_iff (S : NetApproachSpace X) :
    S.IsLocallySymmetric ↔ ∀ ⦃u : DirectedNet X⦄, u ∈ S.sufficientNets → ∀ x : X,
      S.approaches u (DirectedNet.const X x) → S.approaches (DirectedNet.const X x) u := Iff.rfl
/-- A net `u ∈ S.sufficientNets` is Cauchy if all pairs of its subnets approach each other. -/
def IsCauchy (S : NetApproachSpace X) (u : DirectedNet X) : Prop :=
  u ∈ S.sufficientNets ∧
    ∀ ⦃v₁ v₂ : DirectedNet X⦄, v₁.IsSubnetOf u → v₂.IsSubnetOf u → S.approaches v₁ v₂
@[grind =] theorem isCauchy_iff (S : NetApproachSpace X) (u : DirectedNet X) :
    S.IsCauchy u ↔ u ∈ S.sufficientNets ∧
      ∀ ⦃v₁ v₂ : DirectedNet X⦄, v₁.IsSubnetOf u → v₂.IsSubnetOf u → S.approaches v₁ v₂ := Iff.rfl
/-- A net-approach space `S` is Cauchy symmetric if `u →tail v` implies `v →tail u` whenever
`v` is Cauchy. -/
def IsCauchySymmetric (S : NetApproachSpace X) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → S.IsCauchy v →
    S.approaches u v → S.approaches v u
@[grind =] theorem isCauchySymmetric_iff (S : NetApproachSpace X) :
    S.IsCauchySymmetric ↔ ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → S.IsCauchy v →
      S.approaches u v → S.approaches v u := Iff.rfl
/-- A net-approach space `S` is symmetric if `approaches` is symmetric on `S.sufficientNets`. -/
def IsSymmetric (S : NetApproachSpace X) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → v ∈ S.sufficientNets →
    S.approaches u v → S.approaches v u
@[grind =] theorem isSymmetric_iff (S : NetApproachSpace X) :
    S.IsSymmetric ↔ ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → v ∈ S.sufficientNets →
      S.approaches u v → S.approaches v u := Iff.rfl
/-- Every symmetric net-approach space is Cauchy symmetric. -/
theorem IsSymmetric.isCauchySymmetric {S : NetApproachSpace X} (h : S.IsSymmetric) :
    S.IsCauchySymmetric := fun _ _ hu hv huv ↦ h hu hv.1 huv
/-- A Cauchy-symmetric net-approach space with Cauchy constants is locally symmetric. -/
theorem IsCauchySymmetric.isLocallySymmetric {S : NetApproachSpace X}
    (h : S.IsCauchySymmetric) (hc : ∀ x : X, S.IsCauchy (DirectedNet.const X x)) :
    S.IsLocallySymmetric := fun _ hu x hux ↦ h hu (hc x) hux
/-- A net-approach space `S` is complete if every Cauchy net converges. -/
def IsComplete (S : NetApproachSpace X) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, S.IsCauchy u → ∃ x : X, u.Tendsto x
@[grind =] theorem isComplete_iff (S : NetApproachSpace X) :
    S.IsComplete ↔ ∀ ⦃u : DirectedNet X⦄, S.IsCauchy u → ∃ x : X, u.Tendsto x := Iff.rfl
/-- In a locally symmetric net-approach space, every convergent net in `S.sufficientNets` is
Cauchy. -/
theorem convergent_isCauchy_of_isLocallySymmetric {S : NetApproachSpace X}
    (hsym : S.IsLocallySymmetric) {u : DirectedNet X} (hu : u ∈ S.sufficientNets) {x : X}
    (hx : u.Tendsto x) : S.IsCauchy u := by
  refine ⟨hu, fun v₁ v₂ hv₁ hv₂ ↦ ?_⟩
  have hv₁_mem := S.subnet_mem hu hv₁; have hv₂_mem := S.subnet_mem hu hv₂
  exact S.ax3 hv₁_mem (S.const_mem x) hv₂_mem ((S.ax1 hv₁_mem x).mpr (hv₁.tendsto hx))
    (hsym hv₂_mem x ((S.ax1 hv₂_mem x).mpr (hv₂.tendsto hx)))
/-- A map between net-approach spaces is continuous if it sends convergent nets to convergent
nets. -/
def IsContinuousMap {Y : Type u} [TopologicalSpace Y]
    (S₁ : NetApproachSpace X) (S₂ : NetApproachSpace Y) (f : X → Y) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, u ∈ S₁.sufficientNets → ∀ x : X, u.Tendsto x →
    u.comp f ∈ S₂.sufficientNets ∧ (u.comp f).Tendsto (f x)
@[grind =] theorem isContinuousMap_iff {Y : Type u} [TopologicalSpace Y]
    (S₁ : NetApproachSpace X) (S₂ : NetApproachSpace Y) (f : X → Y) :
    IsContinuousMap S₁ S₂ f ↔ ∀ ⦃u : DirectedNet X⦄, u ∈ S₁.sufficientNets → ∀ x : X,
      u.Tendsto x → u.comp f ∈ S₂.sufficientNets ∧ (u.comp f).Tendsto (f x) := Iff.rfl
/-- A map between net-approach spaces is Cauchy continuous if it sends Cauchy nets to Cauchy
nets. -/
def IsCauchyContinuousMap {Y : Type u} [TopologicalSpace Y]
    (S₁ : NetApproachSpace X) (S₂ : NetApproachSpace Y) (f : X → Y) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, S₁.IsCauchy u → S₂.IsCauchy (u.comp f)
@[grind =] theorem isCauchyContinuousMap_iff {Y : Type u} [TopologicalSpace Y]
    (S₁ : NetApproachSpace X) (S₂ : NetApproachSpace Y) (f : X → Y) :
    IsCauchyContinuousMap S₁ S₂ f ↔
      ∀ ⦃u : DirectedNet X⦄, S₁.IsCauchy u → S₂.IsCauchy (u.comp f) := Iff.rfl
/-- A map between net-approach spaces is uniform if it maps approaching nets to approaching
nets. -/
def IsUniformMap {Y : Type u} [TopologicalSpace Y]
    (S₁ : NetApproachSpace X) (S₂ : NetApproachSpace Y) (f : X → Y) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, u ∈ S₁.sufficientNets → v ∈ S₁.sufficientNets → S₁.approaches u v →
    u.comp f ∈ S₂.sufficientNets ∧ v.comp f ∈ S₂.sufficientNets ∧
      S₂.approaches (u.comp f) (v.comp f)
@[grind =] theorem isUniformMap_iff {Y : Type u} [TopologicalSpace Y]
    (S₁ : NetApproachSpace X) (S₂ : NetApproachSpace Y) (f : X → Y) :
    IsUniformMap S₁ S₂ f ↔ ∀ ⦃u v : DirectedNet X⦄, u ∈ S₁.sufficientNets →
      v ∈ S₁.sufficientNets → S₁.approaches u v → u.comp f ∈ S₂.sufficientNets ∧
        v.comp f ∈ S₂.sufficientNets ∧ S₂.approaches (u.comp f) (v.comp f) := Iff.rfl
/-- Every uniform map between net-approach spaces is continuous. -/
theorem IsUniformMap.isContinuousMap {Y : Type u} [TopologicalSpace Y]
    {S₁ : NetApproachSpace X} {S₂ : NetApproachSpace Y} {f : X → Y}
    (hf : IsUniformMap S₁ S₂ f) : IsContinuousMap S₁ S₂ f := by
  intro u hu x hx
  obtain ⟨hcomp, _, hcomp_app⟩ := hf hu (S₁.const_mem x) ((S₁.ax1 hu x).mpr hx)
  refine ⟨hcomp, (S₂.ax1 hcomp (f x)).mp ?_⟩
  rw [DirectedNet.comp_const] at hcomp_app; exact hcomp_app
/-- Every uniform map between net-approach spaces is Cauchy continuous. -/
theorem IsUniformMap.isCauchyContinuousMap {Y : Type u} [TopologicalSpace Y]
    {S₁ : NetApproachSpace X} {S₂ : NetApproachSpace Y} {f : X → Y}
    (hf : IsUniformMap S₁ S₂ f) : IsCauchyContinuousMap S₁ S₂ f := by
  intro u hu
  obtain ⟨huf, _, _⟩ :=
    hf hu.1 hu.1 (hu.2 (DirectedNet.IsSubnetOf.refl u) (DirectedNet.IsSubnetOf.refl u))
  refine ⟨huf, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
  obtain ⟨v₁, hv₁, rfl⟩ := DirectedNet.exists_subnet_comp_eq_of_isSubnetOf_comp hw₁
  obtain ⟨v₂, hv₂, rfl⟩ := DirectedNet.exists_subnet_comp_eq_of_isSubnetOf_comp hw₂
  exact (hf (S₁.subnet_mem hu.1 hv₁) (S₁.subnet_mem hu.1 hv₂) (hu.2 hv₁ hv₂)).2.2
end NetApproachSpace

private theorem discrete_bi_marginal_limit {I J : Type} {rI : I → I → Prop} {rJ : J → J → Prop}
    (hrI : IsDirectedRel rI) (hrJ : IsDirectedRel rJ)
    {u : I → J → ℕ} {u' : J → ℕ} {c : ℕ}
    (hu : (DirectedNet.bi hrI hrJ u).Tendsto c)
    (hu' : ∀ j : J, (DirectedNet.ofRel rI hrI (fun i ↦ u i j)).Tendsto (u' j)) :
    (DirectedNet.ofRel rJ hrJ u').Tendsto c := by
  rw [DirectedNet.tendsto_iff] at hu ⊢; intro U hU
  have hmc : ({c} : Set ℕ) ∈ 𝓝 c := by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hu {c} hmc; refine ⟨j₀, fun j hj ↦ ?_⟩
  have hmj : ({u' j} : Set ℕ) ∈ 𝓝 (u' j) := by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl
  obtain ⟨i₁, hi₁⟩ := (DirectedNet.tendsto_iff.mp (hu' j)) {u' j} hmj
  obtain ⟨i₂, hi₂₀, hi₂₁⟩ := hrI.directed i₀ i₁
  have hu'j : u i₂ j = u' j := hi₁ i₂ hi₂₁; have hc : u i₂ j = c := hij₀ (i₂, j) ⟨hi₂₀, hj⟩
  change u' j ∈ U; rw [← hu'j, hc]; exact mem_of_mem_nhds hU

/-- Concrete non-degenerate net-approach space on discrete `ℕ`, where two nets approach each other
if and only if they converge to a common natural number. -/
noncomputable def discreteNatNetApproachSpace : NetApproachSpace ℕ where
  sufficientNets := Set.univ
  const_mem := fun _ ↦ trivial
  subnet_mem := fun _ _ _ _ ↦ trivial
  approachSet := {p | ∃ c : ℕ, p.1.Tendsto c ∧ p.2.Tendsto c}
  ax1 := fun _ x ↦ ⟨fun ⟨_, huc, hxc⟩ ↦ (DirectedNet.tendsto_const x).unique hxc ▸ huc,
    fun hux ↦ ⟨x, hux, DirectedNet.tendsto_const x⟩⟩
  ax2 := fun _ _ hwu ⟨c, huc, hvc⟩ ↦ ⟨c, hwu.tendsto huc, hvc⟩
  ax3 := fun _ _ _ ⟨c₁, hu, hv₁⟩ ⟨_, hv₂, hw⟩ ↦ ⟨c₁, hu, (hv₁.unique hv₂) ▸ hw⟩
  ax4 := fun hrI₁ hrJ₁ hrI₂ hrJ₂ _ _ _ _ _ _ ⟨c, huBi, hvBi⟩ huRow hvRow ↦ by
    refine ⟨c, discrete_bi_marginal_limit hrI₁ hrJ₁ huBi fun j ↦ ?_,
      discrete_bi_marginal_limit hrI₂ hrJ₂ hvBi fun l ↦ ?_⟩
    · obtain ⟨_, hd, hdj⟩ := huRow j; exact ((DirectedNet.tendsto_const _).unique hdj) ▸ hd
    · obtain ⟨_, hd, hdl⟩ := hvRow l; exact ((DirectedNet.tendsto_const _).unique hdl) ▸ hd

@[simp, grind =] theorem discreteNatNetApproachSpace_approaches_iff {u v : DirectedNet ℕ} :
    discreteNatNetApproachSpace.approaches u v ↔ ∃ c : ℕ, u.Tendsto c ∧ v.Tendsto c := Iff.rfl
/-- Symmetry of `discreteNatNetApproachSpace`. -/
theorem isSymmetric_discreteNatNetApproachSpace : discreteNatNetApproachSpace.IsSymmetric :=
  fun _ _ _ _ ⟨c, hu, hv⟩ ↦ ⟨c, hv, hu⟩
/-- In `discreteNatNetApproachSpace`, a net is Cauchy iff it converges. -/
theorem isCauchy_discreteNatNetApproachSpace_iff {u : DirectedNet ℕ} :
    discreteNatNetApproachSpace.IsCauchy u ↔ ∃ c : ℕ, u.Tendsto c := by
  constructor
  · intro ⟨_, hu⟩
    obtain ⟨c, hc, _⟩ := hu (DirectedNet.IsSubnetOf.refl u) (DirectedNet.IsSubnetOf.refl u)
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact discreteNatNetApproachSpace.convergent_isCauchy_of_isLocallySymmetric
      (isSymmetric_discreteNatNetApproachSpace.isCauchySymmetric.isLocallySymmetric
        fun x ↦ ⟨trivial, fun _ _ hv₁ hv₂ ↦ ⟨x, hv₁.tendsto (DirectedNet.tendsto_const x),
          hv₂.tendsto (DirectedNet.tendsto_const x)⟩⟩) trivial hc
/-- Completeness of `discreteNatNetApproachSpace`. -/
theorem isComplete_discreteNatNetApproachSpace : discreteNatNetApproachSpace.IsComplete :=
  fun _ hu ↦ isCauchy_discreteNatNetApproachSpace_iff.mp hu
/-- Positive Cauchy witness in `discreteNatNetApproachSpace`: constant nets are Cauchy. -/
theorem isCauchy_discreteNat_const (n : ℕ) :
    discreteNatNetApproachSpace.IsCauchy (DirectedNet.const ℕ n) :=
  isCauchy_discreteNatNetApproachSpace_iff.mpr ⟨n, DirectedNet.tendsto_const n⟩
/-- Negative Cauchy witness in `discreteNatNetApproachSpace`: `id : ℕ → ℕ` is not Cauchy. -/
theorem not_isCauchy_discreteNat_id :
    ¬ discreteNatNetApproachSpace.IsCauchy (DirectedNet.ofSeq id) := by
  rw [isCauchy_discreteNatNetApproachSpace_iff]; rintro ⟨c, hc⟩
  rw [DirectedNet.tendsto_ofSeq_iff] at hc
  have hmem : ({c} : Set ℕ) ∈ 𝓝 c := by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hc hmem)
  have h1 : N + c + 1 = c := hN (N + c + 1) (by omega); omega

end NetApproachSpaces

/-! #### Net-convergence and NAC spaces -/

section NetConvergenceAndNACSpaces

/-- A net-convergence space on a set `X` (footnote 7 of `Completeness.tex`), consisting of a
sufficient family of nets and a convergence relation `converges : X → Set (DirectedNet X)`. -/
@[ext]
structure NetConvergenceSpace (X : Type u) where
  /-- The sufficient family $N(X)$ of nets in `X`. -/
  sufficientNets : Set (DirectedNet X)
  /-- Constant nets belong to `sufficientNets`. -/
  const_mem : ∀ x : X, DirectedNet.const X x ∈ sufficientNets
  /-- `sufficientNets` is closed under taking Kelley subnets. -/
  subnet_mem : ∀ ⦃u v : DirectedNet X⦄, v ∈ sufficientNets → u.IsSubnetOf v → u ∈ sufficientNets
  /-- Convergence relation `u ∈ converges x` ($u \xrightarrow{c} x$). -/
  converges : X → Set (DirectedNet X)
  /-- Axiom 1: every constant net converges to its value. -/
  ax1_const : ∀ x : X, DirectedNet.const X x ∈ converges x
  /-- Axiom 2: if a tail of `u` is a subnet of a convergent net `v`, then `u` converges to `x`. -/
  ax2_tail_subnet : ∀ {u v : DirectedNet X} {x : X},
    u ∈ sufficientNets → v ∈ sufficientNets →
    (∃ i₀ : u.index, (u.tailNet i₀).IsSubnetOf v) → v ∈ converges x → u ∈ converges x
  /-- Axiom 3: pointwise choice mixing of two convergent nets on the same index converges. -/
  ax3_choice : ∀ {D : Type u} {r : D → D → Prop} {u v w : D → X} {x : X}
    (hr : IsDirectedRel r),
    DirectedNet.ofRel r hr u ∈ sufficientNets →
    DirectedNet.ofRel r hr v ∈ sufficientNets →
    DirectedNet.ofRel r hr w ∈ sufficientNets →
    DirectedNet.ofRel r hr u ∈ converges x →
    DirectedNet.ofRel r hr v ∈ converges x →
    (∀ α : D, w α = u α ∨ w α = v α) →
    DirectedNet.ofRel r hr w ∈ converges x

namespace NetConvergenceSpace

/-- Any Kelley subnet of a `c`-convergent net converges to the same limit. -/
theorem converges_of_isSubnetOf {X : Type u} (c : NetConvergenceSpace X)
    {u v : DirectedNet X} {x : X} (hu : u ∈ c.sufficientNets) (hv : v ∈ c.sufficientNets)
    (hsub : u.IsSubnetOf v) (hvc : v ∈ c.converges x) : u ∈ c.converges x := by
  obtain ⟨i₀⟩ := u.directed.nonempty
  exact c.ax2_tail_subnet hu hv ⟨i₀, (u.tailNet_isSubnetOf i₀).trans hsub⟩ hvc

/-- Canonical net-convergence space associated to a topological space `X`. -/
def ofTopologicalSpace (X : Type u) [TopologicalSpace X] : NetConvergenceSpace X where
  sufficientNets := Set.univ
  const_mem := fun _ ↦ trivial
  subnet_mem := fun _ _ _ _ ↦ trivial
  converges x := {u : DirectedNet X | u.Tendsto x}
  ax1_const := DirectedNet.tendsto_const
  ax2_tail_subnet := fun {u} _ _ _ _ ⟨_, hsub⟩ hv U hU ↦ by
    obtain ⟨p₀, hp₀⟩ := DirectedNet.tendsto_iff.mp (hsub.tendsto hv) U hU
    exact ⟨p₀.1, fun j hj ↦ hp₀ ⟨j, u.directed.trans hj p₀.2⟩ hj⟩
  ax3_choice := fun hr _ _ _ hu hv hw U hU ↦ by
    obtain ⟨α₁, hα₁⟩ := DirectedNet.tendsto_iff.mp hu U hU
    obtain ⟨α₂, hα₂⟩ := DirectedNet.tendsto_iff.mp hv U hU
    obtain ⟨α₀, h₀₁, h₀₂⟩ := hr.directed α₁ α₂; refine ⟨α₀, fun α hα ↦ ?_⟩
    rcases hw α with heq | heq <;> dsimp [DirectedNet.ofRel] <;> rw [heq]
    · exact hα₁ α (hr.trans hα h₀₁)
    · exact hα₂ α (hr.trans hα h₀₂)

@[simp, grind =] theorem mem_converges_ofTopologicalSpace_iff {X : Type u} [TopologicalSpace X]
    {u : DirectedNet X} {x : X} : u ∈ (ofTopologicalSpace X).converges x ↔ u.Tendsto x := Iff.rfl

/-- The open sets $\tau_c$ of a net-convergence space `c` (`O` is open iff every `c`-convergent
net taking values in `Oᶜ` converges to a point in `Oᶜ`). -/
def convergenceOpenSets {X : Type u} (c : NetConvergenceSpace X) : Set (Set X) :=
  {O : Set X | ∀ (u : DirectedNet X) (x : X),
    u ∈ c.sufficientNets → (∀ i : u.index, u.toFun i ∈ Oᶜ) → u ∈ c.converges x → x ∈ Oᶜ}
@[simp, grind =] theorem mem_convergenceOpenSets_iff {X : Type u} (c : NetConvergenceSpace X)
    {O : Set X} : O ∈ c.convergenceOpenSets ↔ ∀ (u : DirectedNet X) (x : X),
      u ∈ c.sufficientNets → (∀ i : u.index, u.toFun i ∈ Oᶜ) → u ∈ c.converges x → x ∈ Oᶜ :=
  Iff.rfl
theorem univ_mem_convergenceOpenSets {X : Type u} (c : NetConvergenceSpace X) :
    Set.univ ∈ c.convergenceOpenSets := by
  intro u _ _ hu _; obtain ⟨i₀⟩ := u.directed.nonempty; exact absurd (hu i₀) (by simp)
theorem empty_mem_convergenceOpenSets {X : Type u} (c : NetConvergenceSpace X) :
    (∅ : Set X) ∈ c.convergenceOpenSets := fun _ _ _ _ _ ↦ Set.mem_compl (Set.notMem_empty _)
theorem sUnion_mem_convergenceOpenSets {X : Type u} (c : NetConvergenceSpace X)
    (S : Set (Set X)) (hS : ∀ O ∈ S, O ∈ c.convergenceOpenSets) :
    ⋃₀ S ∈ c.convergenceOpenSets := by
  intro u x hu_mem hu_compl hx; rw [Set.mem_compl_iff, Set.mem_sUnion]; rintro ⟨O, hOS, hxO⟩
  exact hS O hOS u x hu_mem (fun i hiO ↦ hu_compl i ⟨O, hOS, hiO⟩) hx hxO
theorem inter_mem_convergenceOpenSets {X : Type u} (c : NetConvergenceSpace X)
    {O₁ O₂ : Set X} (h₁ : O₁ ∈ c.convergenceOpenSets) (h₂ : O₂ ∈ c.convergenceOpenSets) :
    O₁ ∩ O₂ ∈ c.convergenceOpenSets := by
  intro u x hu_mem hu_compl hx; by_contra hx_in; rw [Set.mem_compl_iff, not_not] at hx_in
  rcases u.eventuallyIn_or_frequentlyIn_compl O₁ with hev | hfreq
  · obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hev
    let v := u.tailNet i₀; have hv_sub := u.tailNet_isSubnetOf i₀
    have hv_mem := c.subnet_mem hu_mem hv_sub
    exact h₂ v x hv_mem (fun p hpO₂ ↦ hu_compl p.1 ⟨hi₀ p.1 p.2, hpO₂⟩)
      (c.converges_of_isSubnetOf hv_mem hu_mem hv_sub hx) hx_in.2
  · obtain ⟨v, hv_sub, hv_compl⟩ := DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp hfreq
    have hv_mem := c.subnet_mem hu_mem hv_sub
    exact h₁ v x hv_mem hv_compl (c.converges_of_isSubnetOf hv_mem hu_mem hv_sub hx) hx_in.1

/-- The convergence topology $\tau_c$ induced on `X` by a `NetConvergenceSpace X`. -/
@[instance_reducible]
def convergenceTopology {X : Type u} (c : NetConvergenceSpace X) : TopologicalSpace X where
  IsOpen O := O ∈ c.convergenceOpenSets
  isOpen_univ := c.univ_mem_convergenceOpenSets
  isOpen_inter _ _ h₁ h₂ := c.inter_mem_convergenceOpenSets h₁ h₂
  isOpen_sUnion S hS := c.sUnion_mem_convergenceOpenSets S hS
@[simp] theorem isOpen_convergenceTopology_iff {X : Type u} (c : NetConvergenceSpace X)
    {O : Set X} : @IsOpen X c.convergenceTopology O ↔ O ∈ c.convergenceOpenSets := Iff.rfl

/-- Every `c`-convergent net converges in `c.convergenceTopology`. -/
theorem tendsto_convergenceTopology_of_converges {X : Type u} (c : NetConvergenceSpace X)
    {u : DirectedNet X} {x : X} (hu : u ∈ c.sufficientNets) (hc : u ∈ c.converges x) :
    @DirectedNet.Tendsto X c.convergenceTopology u x := by
  let _ := c.convergenceTopology; rw [DirectedNet.tendsto_iff]; intro U hU
  obtain ⟨O, hOU, hOopen, hxO⟩ := mem_nhds_iff.mp hU; by_contra hnot
  have hnot_ev : ¬ u.EventuallyIn O := fun ⟨i₀, hi₀⟩ ↦
    hnot ⟨i₀, fun i hi ↦ hOU (hi₀ ⟨i, hi, rfl⟩)⟩
  obtain ⟨v, hv_sub, hv_compl⟩ := DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp
    (DirectedNet.not_eventuallyIn_iff.mp hnot_ev)
  have hv_mem := c.subnet_mem hu hv_sub
  exact ((isOpen_convergenceTopology_iff c).mp hOopen v x hv_mem hv_compl
    (c.converges_of_isSubnetOf hv_mem hu hv_sub hc)) hxO

/-- For a topological space `X`, `convergenceTopology (ofTopologicalSpace X)` recovers `X`. -/
theorem convergenceTopology_ofTopologicalSpace (X : Type u) [TopologicalSpace X] :
    (ofTopologicalSpace X).convergenceTopology = ‹TopologicalSpace X› := by
  ext O; rw [isOpen_convergenceTopology_iff, mem_convergenceOpenSets_iff, ← isClosed_compl_iff,
    ← closure_subset_iff_isClosed]; constructor
  · intro hO x hx; obtain ⟨D, r, y, hr, hy, hya⟩ := mem_closure_iff_exists_isNetTendsto.mp hx
    exact hO (DirectedNet.ofRel r hr y) x trivial hy hya
  · intro hclosed u x _ hu hux
    exact hclosed (mem_closure_iff_exists_isNetTendsto.mpr
      ⟨u.index, u.rel, u.toFun, u.directed, hu, hux⟩)
end NetConvergenceSpace

/-- A net-approach convergence (NAC) space on `X`, extending a `NetConvergenceSpace X` with a
set-valued approach operator $\rho : N(X) \to \mathcal{P}(N(X))$ satisfying
`NetCAppAx1`--`NetCAppAx4`. -/
@[ext]
structure NACSpace (X : Type u) extends NetConvergenceSpace X where
  /-- The approach map $\rho(v)$, where `u ∈ approaches v` denotes $u \xrightarrow{\rho} v$. -/
  approaches : DirectedNet X → Set (DirectedNet X)
  /-- Axiom 1 (`NetCAppAx1`): `u` approaches `{x}` iff `u` converges to `x`. -/
  ax1 : ∀ {u : DirectedNet X}, u ∈ sufficientNets →
    ∀ x : X, (u ∈ approaches (DirectedNet.const X x) ↔ u ∈ converges x)
  /-- Axiom 2 (`NetCAppAx2`): `approaches` is transitive on `sufficientNets`. -/
  ax2 : ∀ {u v w : DirectedNet X}, u ∈ sufficientNets → v ∈ sufficientNets →
    w ∈ sufficientNets → u ∈ approaches v → v ∈ approaches w → u ∈ approaches w
  /-- Axiom 3 (`NetCAppAx3`): `approaches` is left hereditary along Kelley subnets. -/
  ax3 : ∀ {u v w : DirectedNet X}, u ∈ sufficientNets → v ∈ sufficientNets →
    w.IsSubnetOf u → u ∈ approaches v → w ∈ approaches v
  /-- Axiom 4 (`NetCAppAx4`): `approaches` is preserved by marginal convergence of bi-nets. -/
  ax4 : ∀ {I₁ J₁ I₂ J₂ : Type u} {rI₁ : I₁ → I₁ → Prop} {rJ₁ : J₁ → J₁ → Prop}
    {rI₂ : I₂ → I₂ → Prop} {rJ₂ : J₂ → J₂ → Prop}
    {u : I₁ → J₁ → X} {u' : J₁ → X} {v : I₂ → J₂ → X} {v' : J₂ → X}
    (hrI₁ : IsDirectedRel rI₁) (hrJ₁ : IsDirectedRel rJ₁)
    (hrI₂ : IsDirectedRel rI₂) (hrJ₂ : IsDirectedRel rJ₂),
    DirectedNet.bi hrI₁ hrJ₁ u ∈ sufficientNets →
    DirectedNet.bi hrI₂ hrJ₂ v ∈ sufficientNets →
    (∀ j : J₁, DirectedNet.ofRel rI₁ hrI₁ (fun i ↦ u i j) ∈ sufficientNets) →
    (∀ l : J₂, DirectedNet.ofRel rI₂ hrI₂ (fun k ↦ v k l) ∈ sufficientNets) →
    DirectedNet.ofRel rJ₁ hrJ₁ u' ∈ sufficientNets →
    DirectedNet.ofRel rJ₂ hrJ₂ v' ∈ sufficientNets →
    DirectedNet.bi hrI₁ hrJ₁ u ∈ approaches (DirectedNet.bi hrI₂ hrJ₂ v) →
    (∀ j, DirectedNet.ofRel rI₁ hrI₁ (fun i ↦ u i j) ∈ approaches (DirectedNet.const X (u' j))) →
    (∀ l, DirectedNet.ofRel rI₂ hrI₂ (fun k ↦ v k l) ∈ approaches (DirectedNet.const X (v' l))) →
    DirectedNet.ofRel rJ₁ hrJ₁ u' ∈ approaches (DirectedNet.ofRel rJ₂ hrJ₂ v')

namespace NACSpace
variable {X : Type u}

/-- A NAC space `S` is locally symmetric if `u ∈ S.approaches {x}` implies
`{x} ∈ S.approaches u`. -/
def IsLocallySymmetric (S : NACSpace X) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, u ∈ S.sufficientNets → ∀ x : X,
    u ∈ S.approaches (DirectedNet.const X x) → DirectedNet.const X x ∈ S.approaches u
@[grind =] theorem isLocallySymmetric_iff (S : NACSpace X) :
    S.IsLocallySymmetric ↔ ∀ ⦃u : DirectedNet X⦄, u ∈ S.sufficientNets → ∀ x : X,
      u ∈ S.approaches (DirectedNet.const X x) → DirectedNet.const X x ∈ S.approaches u := Iff.rfl
/-- A net `u ∈ S.sufficientNets` is $\rho$-Cauchy if all its subnets approach each other. -/
def IsCauchy (S : NACSpace X) (u : DirectedNet X) : Prop :=
  u ∈ S.sufficientNets ∧
    ∀ ⦃v₁ v₂ : DirectedNet X⦄, v₁.IsSubnetOf u → v₂.IsSubnetOf u → v₁ ∈ S.approaches v₂
@[grind =] theorem isCauchy_iff (S : NACSpace X) (u : DirectedNet X) :
    S.IsCauchy u ↔ u ∈ S.sufficientNets ∧
      ∀ ⦃v₁ v₂ : DirectedNet X⦄, v₁.IsSubnetOf u → v₂.IsSubnetOf u → v₁ ∈ S.approaches v₂ := Iff.rfl
/-- A NAC space `S` is Cauchy symmetric if `u ∈ S.approaches v` implies `v ∈ S.approaches u`
for Cauchy `v`. -/
def IsCauchySymmetric (S : NACSpace X) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → S.IsCauchy v →
    u ∈ S.approaches v → v ∈ S.approaches u
@[grind =] theorem isCauchySymmetric_iff (S : NACSpace X) :
    S.IsCauchySymmetric ↔ ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → S.IsCauchy v →
      u ∈ S.approaches v → v ∈ S.approaches u := Iff.rfl
/-- A NAC space `S` is symmetric if `u ∈ S.approaches v` implies `v ∈ S.approaches u`. -/
def IsSymmetric (S : NACSpace X) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → v ∈ S.sufficientNets →
    u ∈ S.approaches v → v ∈ S.approaches u
@[grind =] theorem isSymmetric_iff (S : NACSpace X) :
    S.IsSymmetric ↔ ∀ ⦃u v : DirectedNet X⦄, u ∈ S.sufficientNets → v ∈ S.sufficientNets →
      u ∈ S.approaches v → v ∈ S.approaches u := Iff.rfl
/-- Every symmetric NAC space is Cauchy symmetric. -/
theorem IsSymmetric.isCauchySymmetric {S : NACSpace X} (h : S.IsSymmetric) :
    S.IsCauchySymmetric := fun _ _ hu hv huv ↦ h hu hv.1 huv
/-- A NAC space `S` is complete if every $\rho$-Cauchy net converges in
`S.toNetConvergenceSpace`. -/
def IsComplete (S : NACSpace X) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, S.IsCauchy u → ∃ x : X, u ∈ S.converges x
@[grind =] theorem isComplete_iff (S : NACSpace X) :
    S.IsComplete ↔ ∀ ⦃u : DirectedNet X⦄, S.IsCauchy u → ∃ x : X, u ∈ S.converges x := Iff.rfl
/-- In a locally symmetric NAC space, every `c`-convergent net in `S.sufficientNets` is Cauchy. -/
theorem convergent_isCauchy_of_isLocallySymmetric {S : NACSpace X}
    (hsym : S.IsLocallySymmetric) {u : DirectedNet X} (hu : u ∈ S.sufficientNets) {x : X}
    (hx : u ∈ S.converges x) : S.IsCauchy u := by
  refine ⟨hu, fun v₁ v₂ hv₁ hv₂ ↦ ?_⟩
  have hv₁_mem := S.subnet_mem hu hv₁; have hv₂_mem := S.subnet_mem hu hv₂
  exact S.ax2 hv₁_mem (S.const_mem x) hv₂_mem
    ((S.ax1 hv₁_mem x).mpr (S.toNetConvergenceSpace.converges_of_isSubnetOf hv₁_mem hu hv₁ hx))
    (hsym hv₂_mem x
      ((S.ax1 hv₂_mem x).mpr (S.toNetConvergenceSpace.converges_of_isSubnetOf hv₂_mem hu hv₂ hx)))
/-- A map between NAC spaces is continuous if it sends convergent nets to convergent nets. -/
def IsContinuousMap {Y : Type u} (S₁ : NACSpace X) (S₂ : NACSpace Y) (f : X → Y) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, u ∈ S₁.sufficientNets → ∀ x : X, u ∈ S₁.converges x →
    u.comp f ∈ S₂.sufficientNets ∧ u.comp f ∈ S₂.converges (f x)
/-- A map between NAC spaces is Cauchy continuous if it sends Cauchy nets to Cauchy nets. -/
def IsCauchyContinuousMap {Y : Type u} (S₁ : NACSpace X) (S₂ : NACSpace Y) (f : X → Y) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, S₁.IsCauchy u → S₂.IsCauchy (u.comp f)
/-- A map between NAC spaces is uniform if it maps approaching nets to approaching nets. -/
def IsUniformMap {Y : Type u} (S₁ : NACSpace X) (S₂ : NACSpace Y) (f : X → Y) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, u ∈ S₁.sufficientNets → v ∈ S₁.sufficientNets → u ∈ S₁.approaches v →
    u.comp f ∈ S₂.sufficientNets ∧ v.comp f ∈ S₂.sufficientNets ∧
      u.comp f ∈ S₂.approaches (v.comp f)
/-- View a topological NAC space as a `NetApproachSpace X`. -/
def toNetApproachSpace (S : NACSpace X) [TopologicalSpace X]
    (hconv : ∀ ⦃u : DirectedNet X⦄, u ∈ S.sufficientNets → ∀ x : X,
      (u ∈ S.converges x ↔ u.Tendsto x)) : NetApproachSpace X where
  sufficientNets := S.sufficientNets; const_mem := S.const_mem; subnet_mem := S.subnet_mem
  approachSet := {p | p.1 ∈ S.approaches p.2}
  ax1 hu x := (S.ax1 hu x).trans (hconv hu x); ax2 hu hv hw huv := S.ax3 hu hv hw huv
  ax3 hu hv hw huv hvw := S.ax2 hu hv hw huv hvw; ax4 := S.ax4
end NACSpace

/-- Concrete non-degenerate `NetConvergenceSpace` on discrete `ℕ`. -/
def discreteNatNetConvergenceSpace : NetConvergenceSpace ℕ :=
  NetConvergenceSpace.ofTopologicalSpace ℕ
/-- The convergence topology of `discreteNatNetConvergenceSpace` equals discrete `ℕ`. -/
theorem convergenceTopology_discreteNatNetConvergenceSpace :
    discreteNatNetConvergenceSpace.convergenceTopology = (inferInstance : TopologicalSpace ℕ) :=
  NetConvergenceSpace.convergenceTopology_ofTopologicalSpace ℕ

/-- Concrete non-degenerate `NACSpace` on discrete `ℕ`, extending `discreteNatNetConvergenceSpace`
with symmetric approach `u ∈ approaches v ↔ ∃ c : ℕ, u.Tendsto c ∧ v.Tendsto c`. -/
noncomputable def discreteNatNACSpace : NACSpace ℕ where
  toNetConvergenceSpace := discreteNatNetConvergenceSpace
  approaches v := {u : DirectedNet ℕ | ∃ c : ℕ, u.Tendsto c ∧ v.Tendsto c}
  ax1 := fun _ x ↦ ⟨fun ⟨_, huc, hxc⟩ ↦ (DirectedNet.tendsto_const x).unique hxc ▸ huc,
    fun hux ↦ ⟨x, hux, DirectedNet.tendsto_const x⟩⟩
  ax2 := fun _ _ _ ⟨c₁, hu, hv₁⟩ ⟨_, hv₂, hw⟩ ↦ ⟨c₁, hu, (hv₁.unique hv₂) ▸ hw⟩
  ax3 := fun _ _ hwu ⟨c, huc, hvc⟩ ↦ ⟨c, hwu.tendsto huc, hvc⟩
  ax4 := fun hrI₁ hrJ₁ hrI₂ hrJ₂ _ _ _ _ _ _ ⟨c, huBi, hvBi⟩ huRow hvRow ↦ by
    refine ⟨c, discrete_bi_marginal_limit hrI₁ hrJ₁ huBi fun j ↦ ?_,
      discrete_bi_marginal_limit hrI₂ hrJ₂ hvBi fun l ↦ ?_⟩
    · obtain ⟨_, hd, hdj⟩ := huRow j; exact ((DirectedNet.tendsto_const _).unique hdj) ▸ hd
    · obtain ⟨_, hd, hdl⟩ := hvRow l; exact ((DirectedNet.tendsto_const _).unique hdl) ▸ hd

/-- Symmetry of `discreteNatNACSpace`. -/
theorem isSymmetric_discreteNatNACSpace : discreteNatNACSpace.IsSymmetric :=
  fun _ _ _ _ ⟨c, hu, hv⟩ ↦ ⟨c, hv, hu⟩
/-- Completeness of `discreteNatNACSpace`. -/
theorem isComplete_discreteNatNACSpace : discreteNatNACSpace.IsComplete := by
  intro u hu
  obtain ⟨c, hc, _⟩ := hu.2 (DirectedNet.IsSubnetOf.refl u) (DirectedNet.IsSubnetOf.refl u)
  exact ⟨c, hc⟩

end NetConvergenceAndNACSpaces

/-! #### Graded base spaces -/

section GradedBases

/-- A (graded) base space structure on a topological space `X`, graded by `E : Type v`,
consists of open covers `cover ε` of `X` whose total union generates the topology of `X`. -/
@[ext]
structure GradedBase (X : Type u) (E : Type v) [TopologicalSpace X] where
  /-- The homogeneous open cover $\mathcal{B}_\varepsilon$ for each grade $\varepsilon \in E$. -/
  cover : E → Set (Set X)
  /-- Every member of $\mathcal{B}_\varepsilon$ is open in `X`. -/
  isOpen_mem : ∀ ε : E, ∀ s ∈ cover ε, IsOpen s
  /-- Each $\mathcal{B}_\varepsilon$ covers `X`. -/
  isCover : ∀ ε : E, ∀ x : X, ∃ s ∈ cover ε, x ∈ s
  /-- The total collection $\bigcup_{\varepsilon \in E} \mathcal{B}_\varepsilon$ generates the
  topology of `X`. -/
  isSubbasis : TopologicalSpace.generateFrom (⋃ ε : E, cover ε) = ‹TopologicalSpace X›

namespace GradedBase
variable {X : Type u} {E : Type v} [TopologicalSpace X]

/-- The total subbase $\mathcal{B} = \bigcup_{\varepsilon \in E} \mathcal{B}_\varepsilon$ of a
graded base `B`. -/
def total (B : GradedBase X E) : Set (Set X) := ⋃ ε : E, B.cover ε
theorem total_def (B : GradedBase X E) : B.total = ⋃ ε : E, B.cover ε := rfl
@[simp, grind =] theorem mem_total_iff {B : GradedBase X E} {s : Set X} :
    s ∈ B.total ↔ ∃ ε : E, s ∈ B.cover ε := Set.mem_iUnion
/-- Every member of `B.total` is open in `X`. -/
theorem isOpen_of_mem_total (B : GradedBase X E) {s : Set X} (hs : s ∈ B.total) : IsOpen s := by
  obtain ⟨ε, hε⟩ := mem_total_iff.mp hs; exact B.isOpen_mem ε s hε
/-- When `E` is nonempty, `B.total` covers `X`. -/
theorem sUnion_total_eq_univ (B : GradedBase X E) [Nonempty E] : ⋃₀ B.total = Set.univ := by
  rw [Set.sUnion_eq_univ_iff]; intro x; obtain ⟨ε⟩ := ‹Nonempty E›
  obtain ⟨s, hs, hxs⟩ := B.isCover ε x; exact ⟨s, mem_total_iff.mpr ⟨ε, hs⟩, hxs⟩

/-- A graded base `B` is a graded basis if its total family
$\bigcup_{\varepsilon} \mathcal{B}_\varepsilon$ is a topological basis for `X`. -/
def IsBasis (B : GradedBase X E) : Prop :=
  TopologicalSpace.IsTopologicalBasis (⋃ ε : E, B.cover ε)
@[grind =] theorem isBasis_iff (B : GradedBase X E) :
    B.IsBasis ↔ TopologicalSpace.IsTopologicalBasis (⋃ ε : E, B.cover ε) := Iff.rfl
/-- Criterion for `B.IsBasis`: every open neighborhood of `x` contains a member of `B.total`. -/
theorem isBasis_of_exists_subset_nhds (B : GradedBase X E)
    (h : ∀ (x : X) (O : Set X), x ∈ O → IsOpen O → ∃ s ∈ B.total, x ∈ s ∧ s ⊆ O) : B.IsBasis :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ B.isOpen_of_mem_total hs) h
/-- Extract a graded cover neighborhood of `x` inside an open set `O` from `B.IsBasis`. -/
theorem IsBasis.exists_subset_mem_cover {B : GradedBase X E} (hB : B.IsBasis) {x : X}
    {O : Set X} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ (ε : E) (s : Set X), s ∈ B.cover ε ∧ x ∈ s ∧ s ⊆ O := by
  obtain ⟨s, hs, hxs, hsO⟩ := hB.isOpen_iff.mp hO x hx
  obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hs; exact ⟨ε, s, hε, hxs, hsO⟩

/-- Construct a `GradedBase` from an open cover family satisfying the neighborhood basis
criterion. -/
def ofBasis (cover : E → Set (Set X))
    (isOpen_mem : ∀ ε : E, ∀ s ∈ cover ε, IsOpen s)
    (isCover : ∀ ε : E, ∀ x : X, ∃ s ∈ cover ε, x ∈ s)
    (h_nhds : ∀ (x : X) (O : Set X), x ∈ O → IsOpen O →
      ∃ (ε : E) (s : Set X), s ∈ cover ε ∧ x ∈ s ∧ s ⊆ O) : GradedBase X E where
  cover := cover; isOpen_mem := isOpen_mem; isCover := isCover
  isSubbasis := by
    symm; refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
    · intro s hs; obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hs; exact isOpen_mem ε s hε
    · intro x O hxO hOopen; obtain ⟨ε, s, hs, hxs, hsO⟩ := h_nhds x O hxO hOopen
      exact ⟨s, Set.mem_iUnion.mpr ⟨ε, hs⟩, hxs, hsO⟩

/-- Every `GradedBase.ofBasis` is a graded topological basis. -/
theorem isBasis_ofBasis (cover : E → Set (Set X))
    (isOpen_mem : ∀ ε : E, ∀ s ∈ cover ε, IsOpen s)
    (isCover : ∀ ε : E, ∀ x : X, ∃ s ∈ cover ε, x ∈ s)
    (h_nhds : ∀ (x : X) (O : Set X), x ∈ O → IsOpen O →
      ∃ (ε : E) (s : Set X), s ∈ cover ε ∧ x ∈ s ∧ s ⊆ O) :
    (ofBasis cover isOpen_mem isCover h_nhds).IsBasis :=
  isBasis_of_exists_subset_nhds _ fun x O hxO hOopen ↦
    let ⟨ε, s, hs, hxs, hsO⟩ := h_nhds x O hxO hOopen; ⟨s, mem_total_iff.mpr ⟨ε, hs⟩, hxs, hsO⟩
end GradedBase

/-- The standard uniform graded base $(X, \tau_{\mathcal{U}}, \mathcal{B}_{\mathcal{U}})$ on a
uniform space `X`, graded by `{U : Set (X × X) // U ∈ 𝓤 X}` with open balls
$\mathrm{int}(\{y \mid (x, y) \in U\})$. -/
def standardUniformGradedBase (X : Type u) [UniformSpace X] :
    GradedBase X {U : Set (X × X) // U ∈ 𝓤 X} :=
  GradedBase.ofBasis
    (fun U ↦ Set.range (fun x : X ↦ interior {y : X | (x, y) ∈ U.1}))
    (fun _ _ ⟨_, hx⟩ ↦ hx ▸ isOpen_interior)
    (fun U x ↦ ⟨interior {y : X | (x, y) ∈ U.1}, ⟨x, rfl⟩, mem_interior_iff_mem_nhds.mpr
      (by rw [UniformSpace.nhds_eq_comap_uniformity]; exact Filter.preimage_mem_comap U.2)⟩)
    (fun x O hxO hOopen ↦ by
      have hO_nhds : O ∈ 𝓝 x := hOopen.mem_nhds hxO
      rw [UniformSpace.nhds_eq_comap_uniformity, Filter.mem_comap] at hO_nhds
      obtain ⟨U, hU, hUsub⟩ := hO_nhds
      refine ⟨⟨U, hU⟩, interior {y : X | (x, y) ∈ U}, ⟨x, rfl⟩,
        mem_interior_iff_mem_nhds.mpr ?_, interior_subset.trans fun _ hy ↦ hUsub hy⟩
      rw [UniformSpace.nhds_eq_comap_uniformity]; exact Filter.preimage_mem_comap hU)
@[simp] theorem mem_standardUniformGradedBase_cover_iff {X : Type u} [UniformSpace X]
    (U : {U : Set (X × X) // U ∈ 𝓤 X}) (s : Set X) :
    s ∈ (standardUniformGradedBase X).cover U ↔
      ∃ x : X, interior {y : X | (x, y) ∈ U.1} = s := Iff.rfl
/-- The standard uniform graded base on any uniform space is a topological basis. -/
theorem isBasis_standardUniformGradedBase (X : Type u) [UniformSpace X] :
    (standardUniformGradedBase X).IsBasis := GradedBase.isBasis_ofBasis _ _ _ _

/-- Standard uniform graded base on `ℝ`. -/
def realStdGradedBase : GradedBase ℝ {U : Set (ℝ × ℝ) // U ∈ 𝓤 ℝ} :=
  standardUniformGradedBase ℝ
/-- `realStdGradedBase` is a topological basis for `ℝ`. -/
theorem isBasis_realStdGradedBase : realStdGradedBase.IsBasis := isBasis_standardUniformGradedBase ℝ
/-- Cylinder set of length `n` in Cantor space `ℕ → Bool` determined by `p : Fin n → Bool`. -/
def cantorCylinder (n : ℕ) (p : Fin n → Bool) : Set (ℕ → Bool) :=
  {g : ℕ → Bool | ∀ k : Fin n, g k = p k}
@[simp, grind =] theorem mem_cantorCylinder_iff {n : ℕ} {p : Fin n → Bool} {g : ℕ → Bool} :
    g ∈ cantorCylinder n p ↔ ∀ k : Fin n, g k = p k := Iff.rfl
/-- Every cylinder set `cantorCylinder n p` in `ℕ → Bool` is clopen. -/
theorem isClopen_cantorCylinder (n : ℕ) (p : Fin n → Bool) : IsClopen (cantorCylinder n p) := by
  have heq : cantorCylinder n p = ⋂ k : Fin n, (fun g : ℕ → Bool ↦ g k) ⁻¹' {p k} := by
    ext g; simp [cantorCylinder]
  rw [heq]; exact isClopen_iInter_of_finite fun k ↦
    ⟨(isClosed_discrete {p k}).preimage (continuous_apply (k : ℕ)),
      (isOpen_discrete {p k}).preimage (continuous_apply (k : ℕ))⟩
/-- Graded base on Cantor space `ℕ → Bool` by clopen cylinders of length `n : ℕ`. -/
def cantorGradedBase : GradedBase (ℕ → Bool) ℕ :=
  GradedBase.ofBasis (fun n ↦ Set.range (cantorCylinder n))
    (fun _ _ ⟨p, hp⟩ ↦ hp ▸ (isClopen_cantorCylinder _ p).isOpen)
    (fun n g ↦ ⟨cantorCylinder n (fun k : Fin n ↦ g k), ⟨_, rfl⟩, fun _ ↦ rfl⟩)
    (fun g O hgO hOopen ↦ by
      obtain ⟨I, _, hu, hI⟩ := isOpen_pi_iff.mp hOopen g hgO; let n : ℕ := I.sup Nat.succ
      refine ⟨n, cantorCylinder n (fun k : Fin n ↦ g k), ⟨_, rfl⟩, fun _ ↦ rfl,
        fun h hh ↦ hI fun i hiI ↦ ?_⟩
      have hEq : h i = g i := hh ⟨i, Finset.le_sup (f := Nat.succ) hiI⟩
      rw [hEq]; exact (hu i hiI).2)
@[simp] theorem mem_cantorGradedBase_cover_iff {n : ℕ} {s : Set (ℕ → Bool)} :
    s ∈ cantorGradedBase.cover n ↔ ∃ p : Fin n → Bool, cantorCylinder n p = s := Iff.rfl
/-- `cantorGradedBase` is a topological basis for `ℕ → Bool`. -/
theorem isBasis_cantorGradedBase : cantorGradedBase.IsBasis := GradedBase.isBasis_ofBasis _ _ _ _
/-- Graded base on the one-point compactification `OnePoint ℕ`, graded by `Finset ℕ` partitions
`{ {(n : OnePoint ℕ)} | n ∈ F } ∪ { (coe '' F)ᶜ }`. -/
def onePointNatGradedBase : GradedBase (OnePoint ℕ) (Finset ℕ) :=
  GradedBase.ofBasis
    (fun F ↦ insert (((OnePoint.some : ℕ → OnePoint ℕ) '' (F : Set ℕ))ᶜ)
      {s : Set (OnePoint ℕ) | ∃ n ∈ F, s = {(n : OnePoint ℕ)}})
    (fun F _ hs ↦ by
      rcases hs with rfl | ⟨n, _, rfl⟩
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_discrete _, F.finite_toSet.isCompact⟩
      · have heq : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) =
            (OnePoint.some : ℕ → OnePoint ℕ) '' ({n} : Set ℕ) := by simp [Set.image_singleton]
        rw [heq]; exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _))
    (fun F x ↦ by
      induction x using OnePoint.rec with
      | infty => exact ⟨_, Or.inl rfl, OnePoint.infty_notMem_image_coe⟩
      | coe n =>
        by_cases hn : n ∈ F
        · exact ⟨{(n : OnePoint ℕ)}, Or.inr ⟨n, hn, rfl⟩, rfl⟩
        · exact ⟨_, Or.inl rfl, fun ⟨m, hmF, hm⟩ ↦ hn (OnePoint.coe_injective hm ▸ hmF)⟩)
    (fun x O hxO hOopen ↦ by
      induction x using OnePoint.rec with
      | infty =>
        have hfin : (((OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' O)ᶜ).Finite :=
          ((OnePoint.isOpen_iff_of_mem' hxO).mp hOopen).1.finite_of_discrete
        let F : Finset ℕ := hfin.toFinset
        refine ⟨F, ((OnePoint.some : ℕ → OnePoint ℕ) '' (F : Set ℕ))ᶜ, Or.inl rfl,
          OnePoint.infty_notMem_image_coe, fun y hy ↦ ?_⟩
        induction y using OnePoint.rec with
        | infty => exact hxO
        | coe n => by_contra hnO; exact hy ⟨n, hfin.mem_toFinset.mpr hnO, rfl⟩
      | coe n => exact ⟨{n}, {(n : OnePoint ℕ)}, Or.inr ⟨n, Finset.mem_singleton_self n, rfl⟩,
          rfl, Set.singleton_subset_iff.mpr hxO⟩)
/-- `onePointNatGradedBase` is a topological basis for `OnePoint ℕ`. -/
theorem isBasis_onePointNatGradedBase : onePointNatGradedBase.IsBasis :=
  GradedBase.isBasis_ofBasis _ _ _ _
/-- Graded base on discrete `ℕ` graded by finite partitions `{ {n} | n ∈ F } ∪ { Fᶜ }` for
`F : Finset ℕ`. -/
def natCofiniteGradedBase : GradedBase ℕ (Finset ℕ) :=
  GradedBase.ofBasis (fun F ↦ insert (F : Set ℕ)ᶜ {s : Set ℕ | ∃ n ∈ F, s = {n}})
    (fun _ _ _ ↦ isOpen_discrete _)
    (fun F n ↦ if hn : n ∈ F then ⟨{n}, Or.inr ⟨n, hn, rfl⟩, rfl⟩ else ⟨_, Or.inl rfl, hn⟩)
    (fun n _ hnO _ ↦ ⟨{n}, {n}, Or.inr ⟨n, Finset.mem_singleton_self n, rfl⟩,
      rfl, Set.singleton_subset_iff.mpr hnO⟩)
@[simp] theorem mem_natCofiniteGradedBase_cover_iff {F : Finset ℕ} {s : Set ℕ} :
    s ∈ natCofiniteGradedBase.cover F ↔ s = (F : Set ℕ)ᶜ ∨ ∃ n ∈ F, s = {n} := Iff.rfl
/-- `natCofiniteGradedBase` is a topological basis for `ℕ`. -/
theorem isBasis_natCofiniteGradedBase : natCofiniteGradedBase.IsBasis :=
  GradedBase.isBasis_ofBasis _ _ _ _
end GradedBases
end BaseSpace
end Papers.arxiv_2603_04627
