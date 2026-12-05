module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2603_04627/README.md. -/

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2603_04627.Prelims

import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.RatLemmas

/-!
# Concrete Net-Approach, Symmetry Classes, Compactness, and Baire's Theorem

Formalization of Section 3 (`ApprSec`, lines 326–498) of Earnest Akofor, *Completeness of
topological spaces: An induction-free review* (`arXiv:2603.04627v1`), verified under standard Lean
axioms.

## Main declarations

- **Approach & symmetry (`BaseSpace.GradedBase`)**: `HomogeneousSelection`, `Approaches`,
  `ApproachEquiv`, `IsCauchy`, `IsDerivedNetCauchy`, `IsFilterNetCauchy`, `IsComplete`,
  `IsPrecompact`, `IsLocallyComplete`, `IsUniformMap`, `IsCauchyContinuousMap`, `restrict`,
  `IsLocallySymmetric`, `IsCauchySymmetric`, `IsSymmetric`, `approaches_const_iff_tendsto`,
  `const_approaches_iff`, `PointApproaches`, `PointEquiv`, `Hausdorffization`,
  `t2Space_hausdorffization_iff`, `IsPartitionBase`, `IsPartitionBase.isSymmetric`,
  `isLocallySymmetric_iff_forall_exists_nhds`, `IsLocallySymmetric.isClopen_of_mem_cover`.
- **Structural, compactness, Baire, & witnesses**: `Approaches.trans`,
  `approaches_iff_forall_isSubnetOf_approaches`, `tendsto_iff_of_approachEquiv`,
  `isCauchy_iff_approachEquiv`, `IsCauchy.subnet`, `IsCauchy.tendsto_iff_exists_subnet_tendsto`,
  `tendsto_isCauchy_of_isLocallySymmetric`, `BaseSpace.equivEntourageGradedBase`,
  `BaseSpace.natParityGradedBase`, `IsLocallySymmetric.isSymmetric_of_compactSpace`,
  `isUniformMap_of_compact_sb`, `isUniformMap_of_compactSpace`, `isUniformOn_compact`,
  `compactSpace_iff_isComplete_and_isPrecompact`,
  `IsLocallySymmetric.isLocallyComplete_of_locallyCompactSpace`,
  `isComplete_of_discreteTopology_of_exists_singleton_mem_cover`,
  `IsLocallySymmetric.isClosed_of_isComplete_restrict`,
  `IsComplete.isComplete_restrict_of_isClosed`,
  `IsLocallySymmetric.baireSpace_of_locallyCompactSpace`,
  `IsLocallySymmetric.baireSpace_of_isLocallyComplete_of_countable_refinement`, and witnesses
  `cantorGradedBase`, `onePointNatGradedBase`, `natCofiniteGradedBase`, `sierpinskiGradedBase`,
  `natSubbaseNoBasis`, `indiscreteBoolGradedBase`, `ratPartitionGradedBase`.
- **Notes**: footnote 10 (`exists_isDerivedNetCauchy_not_isFilterNetCauchy`), footnote 12
  (`not_t2Space_hausdorffization_sierpinski`), `\label{SymBsSp}`/`\label{UnifCsbPrp}`
  (`not_isLocallySymmetric_standardUniformGradedBase_real`, `natParityGradedBase`),
  `\label{CompCsbThm}` (`exists_continuous_not_isUniformMap_compact_sb`), `\label{BasicResRmk}`
  (`not_isLocallyComplete_natSubbaseNoBasis`, `not_isComplete_natCofiniteGradedBase`,
  `exists_complete_not_isClosed_indiscrete`), `\label{BaireThm}`
  (`ratPartitionGradedBase_complete_not_baireSpace`). -/
@[expose] public section
namespace Papers.arxiv_2603_04627
open Filter Set Topology
open scoped Uniformity
universe u v v₂
namespace BaseSpace
namespace GradedBase
section BasicDefinitions
variable {X : Type u} {E : Type v} [TopologicalSpace X]
/-- A homogeneous selection $\mathcal{O}_\varepsilon(u) \subset \mathcal{B}_\varepsilon$ of
grade-`ε` cover neighborhoods along `u : DirectedNet X`. -/
@[ext]
structure HomogeneousSelection (B : GradedBase X E) (ε : E) (u : DirectedNet X) where
  /-- The selected cover set in `B.cover ε` for each index of `u`. -/
  toFun : u.index → Set X
  /-- Each selected set belongs to `B.cover ε`. -/
  mem_cover : ∀ i : u.index, toFun i ∈ B.cover ε
  /-- Each selected set contains `u.toFun i`. -/
  mem_toFun : ∀ i : u.index, u.toFun i ∈ toFun i
instance (B : GradedBase X E) (ε : E) (u : DirectedNet X) :
    CoeFun (HomogeneousSelection B ε u) (fun _ ↦ u.index → Set X) := ⟨HomogeneousSelection.toFun⟩
@[simp] theorem HomogeneousSelection.coe_mk (B : GradedBase X E) (ε : E) (u : DirectedNet X)
    (f : u.index → Set X) (hc : ∀ i, f i ∈ B.cover ε) (hm : ∀ i, u.toFun i ∈ f i)
    (i : u.index) : HomogeneousSelection.mk f hc hm i = f i := rfl
private noncomputable def HomogeneousSelection.onSubnet {B : GradedBase X E} {ε : E}
    {w v : DirectedNet X} (hsub : w.IsSubnetOf v) (O : HomogeneousSelection B ε v) :
    HomogeneousSelection B ε w :=
  let φ := (DirectedNet.isSubnetOf_iff.mp hsub).choose
  ⟨fun b ↦ O (φ b), fun b ↦ O.mem_cover (φ b),
    fun b ↦ (DirectedNet.isSubnetOf_iff.mp hsub).choose_spec.1 b ▸ O.mem_toFun (φ b)⟩
private noncomputable def HomogeneousSelection.extendOfSubnet {B : GradedBase X E} {ε : E}
    {w v : DirectedNet X} (φ : w.index → v.index) (hφ : ∀ b, w.toFun b = v.toFun (φ b))
    (O : HomogeneousSelection B ε w) : HomogeneousSelection B ε v :=
  let _ := Classical.propDecidable
  { toFun := fun j ↦
      if h : ∃ b : w.index, φ b = j then O h.choose else (B.isCover ε (v.toFun j)).choose
    mem_cover := fun j ↦ by
      by_cases h : ∃ b : w.index, φ b = j <;> simp only [h, ↓reduceDIte]
      exacts [O.mem_cover h.choose, (B.isCover ε (v.toFun j)).choose_spec.1]
    mem_toFun := fun j ↦ by
      by_cases h : ∃ b : w.index, φ b = j <;> simp only [h, ↓reduceDIte]
      · have hm := O.mem_toFun h.choose; rwa [hφ h.choose, h.choose_spec] at hm
      · exact (B.isCover ε (v.toFun j)).choose_spec.2 }
private lemma HomogeneousSelection.extendOfSubnet_apply {B : GradedBase X E} {ε : E}
    {w v : DirectedNet X} (φ : w.index → v.index) (hφ : ∀ b, w.toFun b = v.toFun (φ b))
    (O : HomogeneousSelection B ε w) (b : w.index) :
    ∃ b' : w.index, extendOfSubnet φ hφ O (φ b) = O b' := by
  classical
  have hex : ∃ b' : w.index, φ b' = φ b := ⟨b, rfl⟩
  exact ⟨hex.choose, by change (if h : _ then _ else _) = _; simp only [hex, ↓reduceDIte]⟩

/-- Net-approach `B.Approaches u v` ($u \rightarrowtail v$). -/
def Approaches (B : GradedBase X E) (u v : DirectedNet X) : Prop :=
  ∀ (ε : E) (O : HomogeneousSelection B ε v),
    ∃ j₀ : v.index, ∀ j : v.index, v.rel j j₀ → u.EventuallyIn (O j)
@[grind =] theorem approaches_iff {B : GradedBase X E} {u v : DirectedNet X} :
    B.Approaches u v ↔ ∀ (ε : E) (O : HomogeneousSelection B ε v),
      ∃ j₀ : v.index, ∀ j : v.index, v.rel j j₀ → u.EventuallyIn (O j) := Iff.rfl
/-- Unbundled characterization of `B.Approaches u v` using explicit cover selections. -/
theorem approaches_iff_forall_mem (B : GradedBase X E) (u v : DirectedNet X) :
    B.Approaches u v ↔ ∀ (ε : E) (O : v.index → Set X),
      (∀ j : v.index, O j ∈ B.cover ε ∧ v.toFun j ∈ O j) →
        ∃ j₀ : v.index, ∀ j : v.index, v.rel j j₀ → u.EventuallyIn (O j) :=
  ⟨fun h ε O hO ↦ h ε ⟨O, fun j ↦ (hO j).1, fun j ↦ (hO j).2⟩,
    fun h ε O ↦ h ε O fun j ↦ ⟨O.mem_cover j, O.mem_toFun j⟩⟩
/-- Characterization of `¬ B.Approaches u v` via cofinally excluding a subnet of `u`. -/
theorem not_approaches_iff (B : GradedBase X E) (u v : DirectedNet X) :
    ¬ B.Approaches u v ↔ ∃ (ε : E) (O : HomogeneousSelection B ε v),
      ∀ j₀ : v.index, ∃ j : v.index, v.rel j j₀ ∧
        ∃ w : DirectedNet X, w.IsSubnetOf u ∧ ∀ b : w.index, w.toFun b ∉ O j := by
  rw [approaches_iff]; push Not
  refine exists₂_congr fun ε O ↦ forall_congr' fun j₀ ↦ exists_congr fun j ↦
    and_congr_right fun _ ↦ ?_
  rw [DirectedNet.not_eventuallyIn_iff, DirectedNet.frequentlyIn_iff_exists_isSubnetOf]; rfl

omit [TopologicalSpace X] in
private lemma not_eventuallyIn_of_exists_subnet_compl {u : DirectedNet X} {s : Set X}
    (h : ∃ w : DirectedNet X, w.IsSubnetOf u ∧ ∀ b : w.index, w.toFun b ∉ s) : ¬ u.EventuallyIn s :=
  DirectedNet.not_eventuallyIn_iff.mpr (DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mpr h)

/-- Non-approach `¬ B.Approaches u v` via a Kelley subnet `w` of `v` and selection along `w`. -/
theorem not_approaches_iff_exists_subnet (B : GradedBase X E) (u v : DirectedNet X) :
    ¬ B.Approaches u v ↔
      ∃ (ε : E) (w : DirectedNet X) (_ : w.IsSubnetOf v) (O : HomogeneousSelection B ε w),
        ∀ b : w.index, ∃ s : DirectedNet X, s.IsSubnetOf u ∧ ∀ c : s.index, s.toFun c ∉ O b := by
  classical
  constructor
  · intro hnot; rw [approaches_iff] at hnot; push Not at hnot; obtain ⟨ε, O, hO⟩ := hnot
    let S := {j : v.index // ¬ u.EventuallyIn (O j)}
    have hdir : IsDirectedRel (fun p q : S ↦ v.rel p.1 q.1) :=
      ⟨let ⟨j₀⟩ := v.directed.nonempty; let ⟨j, _, hj⟩ := hO j₀; ⟨⟨j, hj⟩⟩,
       fun _ _ _ h₁ h₂ ↦ v.directed.trans h₁ h₂, fun p q ↦
         let ⟨k₀, hkp, hkq⟩ := v.directed.directed p.1 q.1; let ⟨k, hkk₀, hk⟩ := hO k₀
         ⟨⟨k, hk⟩, v.directed.trans hkk₀ hkp, v.directed.trans hkk₀ hkq⟩⟩
    exact ⟨ε, DirectedNet.ofRel (fun p q : S ↦ v.rel p.1 q.1) hdir (fun p ↦ v.toFun p.1),
      DirectedNet.isSubnetOf_iff.mpr ⟨Subtype.val, fun _ ↦ rfl, isKelleySubnetMap_iff.mpr fun j₀ ↦
        let ⟨j, hjj₀, hj⟩ := hO j₀; ⟨⟨j, hj⟩, fun _ hb ↦ v.directed.trans hb hjj₀⟩⟩,
      ⟨fun p ↦ O p.1, fun p ↦ O.mem_cover p.1, fun p ↦ O.mem_toFun p.1⟩,
      fun p ↦ DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp
        (DirectedNet.not_eventuallyIn_iff.mp p.2)⟩
  · rintro ⟨ε, w, hw_sub, O, hO⟩ happ
    obtain ⟨φ, hφ_eq, hφ⟩ := DirectedNet.isSubnetOf_iff.mp hw_sub
    obtain ⟨j₀, hj₀⟩ := happ ε (HomogeneousSelection.extendOfSubnet φ hφ_eq O)
    obtain ⟨b₀, hb₀⟩ := (isKelleySubnetMap_iff.mp hφ) j₀
    obtain ⟨b, hbb₀, _⟩ := w.directed.directed b₀ b₀
    obtain ⟨b', hOeq⟩ := HomogeneousSelection.extendOfSubnet_apply φ hφ_eq O b
    exact not_eventuallyIn_of_exists_subnet_compl (hO b') (hOeq ▸ hj₀ (φ b) (hb₀ b hbb₀))

/-- Mutual net-approach `B.ApproachEquiv u v` ($u \sim v$). -/
def ApproachEquiv (B : GradedBase X E) (u v : DirectedNet X) : Prop :=
  B.Approaches u v ∧ B.Approaches v u
@[grind =] theorem approachEquiv_iff {B : GradedBase X E} {u v : DirectedNet X} :
    B.ApproachEquiv u v ↔ B.Approaches u v ∧ B.Approaches v u := Iff.rfl
/-- Symmetry of mutual net-approach `ApproachEquiv`. -/
theorem ApproachEquiv.symm {B : GradedBase X E} {u v : DirectedNet X}
    (h : B.ApproachEquiv u v) : B.ApproachEquiv v u := ⟨h.2, h.1⟩
/-- A net `u` is Cauchy in `B` if all pairs of Kelley subnets of `u` approach each other. -/
def IsCauchy (B : GradedBase X E) (u : DirectedNet X) : Prop :=
  ∀ ⦃v₁ v₂ : DirectedNet X⦄, v₁.IsSubnetOf u → v₂.IsSubnetOf u → B.Approaches v₁ v₂
@[grind =] theorem isCauchy_iff {B : GradedBase X E} {u : DirectedNet X} :
    B.IsCauchy u ↔ ∀ ⦃v₁ v₂ : DirectedNet X⦄,
      v₁.IsSubnetOf u → v₂.IsSubnetOf u → B.Approaches v₁ v₂ := Iff.rfl
omit [TopologicalSpace X] in
/-- Reverse inclusion on `{A : Set X // A ∈ F}` is Moore--Smith directed for any filter `F`. -/
theorem isDirectedRel_filter_superset (F : Filter X) :
    IsDirectedRel (D := {A : Set X // A ∈ F}) (fun A B ↦ A.1 ⊆ B.1) :=
  ⟨⟨⟨Set.univ, Filter.univ_mem⟩⟩, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun A B ↦
    ⟨⟨A.1 ∩ B.1, Filter.inter_mem A.2 B.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
/-- A filter `F` is derived-net Cauchy if every derived selection net is Cauchy in `B`. -/
def IsDerivedNetCauchy (B : GradedBase X E) (F : Filter X) : Prop :=
  ∀ w : {A : Set X // A ∈ F} → X, (∀ A, w A ∈ A.1) →
    B.IsCauchy (DirectedNet.ofRel (fun A B ↦ A.1 ⊆ B.1) (isDirectedRel_filter_superset F) w)
@[grind =] theorem isDerivedNetCauchy_iff {B : GradedBase X E} {F : Filter X} :
    B.IsDerivedNetCauchy F ↔ ∀ w : {A : Set X // A ∈ F} → X, (∀ A, w A ∈ A.1) → B.IsCauchy
      (DirectedNet.ofRel (fun A B ↦ A.1 ⊆ B.1) (isDirectedRel_filter_superset F) w) := Iff.rfl
/-- A proper filter `F` is filter-net Cauchy (footnote 10) if `DirectedNet.ofFilter F` is Cauchy. -/
def IsFilterNetCauchy (B : GradedBase X E) (F : Filter X) [F.NeBot] : Prop :=
  B.IsCauchy (DirectedNet.ofFilter F)
@[grind =] theorem isFilterNetCauchy_iff {B : GradedBase X E} {F : Filter X} [F.NeBot] :
    B.IsFilterNetCauchy F ↔ B.IsCauchy (DirectedNet.ofFilter F) := Iff.rfl
/-- A graded base space `B` is complete if every Cauchy net in `X` converges in `X`. -/
def IsComplete (B : GradedBase X E) : Prop :=
  ∀ u : DirectedNet X, B.IsCauchy u → ∃ x : X, u.Tendsto x
@[grind =] theorem isComplete_iff {B : GradedBase X E} :
    B.IsComplete ↔ ∀ u : DirectedNet X, B.IsCauchy u → ∃ x : X, u.Tendsto x := Iff.rfl
/-- A graded base space `B` is precompact if every net in `X` admits a Cauchy Kelley subnet. -/
def IsPrecompact (B : GradedBase X E) : Prop :=
  ∀ u : DirectedNet X, ∃ v : DirectedNet X, v.IsSubnetOf u ∧ B.IsCauchy v
@[grind =] theorem isPrecompact_iff {B : GradedBase X E} :
    B.IsPrecompact ↔ ∀ u : DirectedNet X, ∃ v : DirectedNet X, v.IsSubnetOf u ∧ B.IsCauchy v :=
  Iff.rfl
/-- Subspace graded base `B.restrict S` induced on `S : Set X` via preimages along `Subtype.val`. -/
def restrict (B : GradedBase X E) (S : Set X) : GradedBase S E where
  cover ε := (fun s : Set X ↦ ((Subtype.val : S → X) ⁻¹' s)) '' B.cover ε
  isOpen_mem _ _ := fun ⟨_, hs, hst⟩ ↦ hst ▸ (B.isOpen_mem _ _ hs).preimage continuous_subtype_val
  isCover ε x := let ⟨s, hs, hxs⟩ := B.isCover ε x.1; ⟨Subtype.val ⁻¹' s, ⟨s, hs, rfl⟩, hxs⟩
  isSubbasis := by
    change TopologicalSpace.generateFrom
        (⋃ ε : E, (fun s : Set X ↦ ((Subtype.val : S → X) ⁻¹' s)) '' B.cover ε) =
      TopologicalSpace.induced Subtype.val ‹TopologicalSpace X›
    conv_rhs => rw [← B.isSubbasis]
    rw [induced_generateFrom_eq, Set.image_iUnion]
@[simp, grind =] theorem mem_restrict_cover_iff {B : GradedBase X E} {S : Set X} {ε : E}
    {t : Set S} : t ∈ (B.restrict S).cover ε ↔ ∃ s ∈ B.cover ε, (Subtype.val : S → X) ⁻¹' s = t :=
  Iff.rfl
/-- `B` is locally complete if every point has a $\mathcal{B}$-neighborhood in a complete set. -/
def IsLocallyComplete (B : GradedBase X E) : Prop :=
  ∀ x : X, ∃ (ε : E) (s C : Set X), s ∈ B.cover ε ∧ x ∈ s ∧ s ⊆ C ∧ (B.restrict C).IsComplete
@[grind =] theorem isLocallyComplete_iff {B : GradedBase X E} : B.IsLocallyComplete ↔
    ∀ x : X, ∃ (ε : E) (s C : Set X), s ∈ B.cover ε ∧ x ∈ s ∧ s ⊆ C ∧ (B.restrict C).IsComplete :=
  Iff.rfl
/-- A map `f : X → Y` is uniform between graded base spaces if it preserves net-approach. -/
def IsUniformMap {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, B₁.Approaches u v → B₂.Approaches (u.comp f) (v.comp f)
@[grind =] theorem isUniformMap_iff {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) :
    B₁.IsUniformMap B₂ f ↔
      ∀ ⦃u v : DirectedNet X⦄, B₁.Approaches u v → B₂.Approaches (u.comp f) (v.comp f) := Iff.rfl
/-- A map `f : X → Y` is Cauchy continuous if it preserves Cauchy nets. -/
def IsCauchyContinuousMap {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) : Prop :=
  ∀ ⦃u : DirectedNet X⦄, B₁.IsCauchy u → B₂.IsCauchy (u.comp f)
@[grind =] theorem isCauchyContinuousMap_iff {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    (B₁ : GradedBase X E) (B₂ : GradedBase Y E₂) (f : X → Y) :
    B₁.IsCauchyContinuousMap B₂ f ↔
      ∀ ⦃u : DirectedNet X⦄, B₁.IsCauchy u → B₂.IsCauchy (u.comp f) := Iff.rfl
/-- Every uniform map between graded base spaces is Cauchy continuous. -/
theorem IsUniformMap.isCauchyContinuousMap {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂} {f : X → Y}
    (hf : B₁.IsUniformMap B₂ f) : B₁.IsCauchyContinuousMap B₂ f := fun _ hu _ _ hw₁ hw₂ ↦ by
  obtain ⟨_, hv₁, rfl⟩ := DirectedNet.exists_subnet_comp_eq_of_isSubnetOf_comp hw₁
  obtain ⟨_, hv₂, rfl⟩ := DirectedNet.exists_subnet_comp_eq_of_isSubnetOf_comp hw₂
  exact hf (hu hv₁ hv₂)
/-- Net-approach in `B.restrict S` coincides with net-approach of the lifted nets in `B`. -/
theorem restrict_approaches_iff {B : GradedBase X E} {S : Set X} (u v : DirectedNet S) :
    (B.restrict S).Approaches u v ↔ B.Approaches (u.comp Subtype.val) (v.comp Subtype.val) := by
  classical
  refine ⟨fun h ε O ↦ ?_, fun h ε O_S ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := h ε ⟨fun j ↦ Subtype.val ⁻¹' O j,
      fun j ↦ mem_restrict_cover_iff.mpr ⟨O j, O.mem_cover j, rfl⟩, fun j ↦ O.mem_toFun j⟩
    exact ⟨j₀, fun j hj ↦ let ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
      DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ hi₀ i hi⟩⟩
  · choose s hs_cov hs_eq using fun j ↦ mem_restrict_cover_iff.mp (O_S.mem_cover j)
    obtain ⟨j₀, hj₀⟩ := h ε ⟨s, hs_cov, fun j ↦ by
      have hm : v.toFun j ∈ Subtype.val ⁻¹' s j := (hs_eq j) ▸ O_S.mem_toFun j; exact hm⟩
    exact ⟨j₀, fun j hj ↦ let ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
      DirectedNet.eventuallyIn_iff_forall.mpr
        ⟨i₀, fun i hi ↦ hs_eq j ▸ (hi₀ i hi : (u.toFun i : X) ∈ s j)⟩⟩
/-- Cauchyness in `B.restrict S` coincides with Cauchyness of the ambient lifted net in `B`. -/
theorem restrict_isCauchy_iff {B : GradedBase X E} {S : Set X} (u : DirectedNet S) :
    (B.restrict S).IsCauchy u ↔ B.IsCauchy (u.comp Subtype.val) :=
  ⟨fun hu _ _ hw₁ hw₂ ↦ by
    obtain ⟨_, hv₁, rfl⟩ := DirectedNet.exists_subnet_comp_eq_of_isSubnetOf_comp hw₁
    obtain ⟨_, hv₂, rfl⟩ := DirectedNet.exists_subnet_comp_eq_of_isSubnetOf_comp hw₂
    exact (restrict_approaches_iff _ _).mp (hu hv₁ hv₂),
   fun hu _ _ hv₁ hv₂ ↦
     (restrict_approaches_iff _ _).mpr (hu (hv₁.comp Subtype.val) (hv₂.comp Subtype.val))⟩
/-- Subspace restriction preserves the `IsBasis` property. -/
theorem IsBasis.restrict {B : GradedBase X E} (hB : B.IsBasis) (S : Set X) :
    (B.restrict S).IsBasis := by
  refine isBasis_of_exists_subset_nhds _ fun x O hxO hOopen ↦ ?_
  obtain ⟨U, hUopen, rfl⟩ := isOpen_induced_iff.mp hOopen
  obtain ⟨ε, s, hs, hxs, hsU⟩ := hB.exists_subset_mem_cover hUopen hxO
  exact ⟨Subtype.val ⁻¹' s, mem_total_iff.mpr ⟨ε, mem_restrict_cover_iff.mpr ⟨s, hs, rfl⟩⟩,
    hxs, Set.preimage_mono hsU⟩
/-- A graded base `B` is locally symmetric (`lsb`-space) if `u →tail {x}` implies `{x} →tail u`. -/
def IsLocallySymmetric (B : GradedBase X E) : Prop :=
  ∀ ⦃u : DirectedNet X⦄ (x : X),
    B.Approaches u (DirectedNet.const X x) → B.Approaches (DirectedNet.const X x) u
@[grind =] theorem isLocallySymmetric_iff {B : GradedBase X E} :
    B.IsLocallySymmetric ↔ ∀ ⦃u : DirectedNet X⦄ (x : X),
      B.Approaches u (DirectedNet.const X x) → B.Approaches (DirectedNet.const X x) u := Iff.rfl
/-- A graded base `B` is Cauchy symmetric (`csb`-space) if `u →tail v` implies `v →tail u`
for Cauchy `v`. -/
def IsCauchySymmetric (B : GradedBase X E) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, B.IsCauchy v → B.Approaches u v → B.Approaches v u
@[grind =] theorem isCauchySymmetric_iff {B : GradedBase X E} :
    B.IsCauchySymmetric ↔
      ∀ ⦃u v : DirectedNet X⦄, B.IsCauchy v → B.Approaches u v → B.Approaches v u := Iff.rfl
/-- A graded base `B` is symmetric (`sb`-space) if `B.Approaches` is symmetric. -/
def IsSymmetric (B : GradedBase X E) : Prop :=
  ∀ ⦃u v : DirectedNet X⦄, B.Approaches u v → B.Approaches v u
@[grind =] theorem isSymmetric_iff {B : GradedBase X E} :
    B.IsSymmetric ↔ ∀ ⦃u v : DirectedNet X⦄, B.Approaches u v → B.Approaches v u := Iff.rfl
/-- Every constant net is Cauchy in any graded base space. -/
theorem isCauchy_const (B : GradedBase X E) (x : X) : B.IsCauchy (DirectedNet.const X x) := by
  intro v₁ v₂ hv₁ hv₂ ε O
  obtain ⟨φ₁, hφ₁_eq, _⟩ := DirectedNet.isSubnetOf_iff.mp hv₁
  obtain ⟨φ₂, hφ₂_eq, _⟩ := DirectedNet.isSubnetOf_iff.mp hv₂
  refine ⟨v₂.directed.nonempty.some, fun j _ ↦
    DirectedNet.eventuallyIn_iff_forall.mpr ⟨v₁.directed.nonempty.some, fun i _ ↦ ?_⟩⟩
  have hx₁ : v₁.toFun i = x := hφ₁_eq i; have hx₂ : v₂.toFun j = x := hφ₂_eq j
  rw [hx₁, ← hx₂]; exact O.mem_toFun j
/-- Every symmetric graded base is Cauchy symmetric. -/
theorem IsSymmetric.isCauchySymmetric {B : GradedBase X E} (h : B.IsSymmetric) :
    B.IsCauchySymmetric := fun _ _ _ huv ↦ h huv
/-- Every Cauchy-symmetric graded base is locally symmetric. -/
theorem IsCauchySymmetric.isLocallySymmetric {B : GradedBase X E} (h : B.IsCauchySymmetric) :
    B.IsLocallySymmetric := fun _ x hux ↦ h (isCauchy_const B x) hux
/-- Subspace restriction preserves local symmetry. -/
theorem IsLocallySymmetric.restrict {B : GradedBase X E} (hB : B.IsLocallySymmetric) (S : Set X) :
    (B.restrict S).IsLocallySymmetric := fun _ x hux ↦ (restrict_approaches_iff _ _).mpr <| by
  rw [DirectedNet.comp_const]
  exact hB x.1 (by simpa only [restrict_approaches_iff, DirectedNet.comp_const] using hux)
/-- Subspace restriction preserves Cauchy symmetry. -/
theorem IsCauchySymmetric.restrict {B : GradedBase X E} (hB : B.IsCauchySymmetric) (S : Set X) :
    (B.restrict S).IsCauchySymmetric := fun _ _ hv huv ↦ (restrict_approaches_iff _ _).mpr <|
  hB ((restrict_isCauchy_iff _).mp hv) ((restrict_approaches_iff _ _).mp huv)
/-- Subspace restriction preserves symmetry. -/
theorem IsSymmetric.restrict {B : GradedBase X E} (hB : B.IsSymmetric) (S : Set X) :
    (B.restrict S).IsSymmetric := fun _ _ huv ↦
  (restrict_approaches_iff _ _).mpr <| hB ((restrict_approaches_iff _ _).mp huv)
/-- Approaching `{x}` means every subbasic `B`-neighborhood of `x` eventually contains `u`. -/
theorem approaches_const_iff_forall_mem (B : GradedBase X E) (u : DirectedNet X) (x : X) :
    B.Approaches u (DirectedNet.const X x) ↔
      ∀ (ε : E) (s : Set X), s ∈ B.cover ε → x ∈ s → u.EventuallyIn s :=
  ⟨fun h ε s hs hxs ↦ (h ε ⟨fun _ ↦ s, fun _ ↦ hs, fun _ ↦ hxs⟩).choose_spec PUnit.unit trivial,
    fun h ε O ↦ ⟨PUnit.unit, fun j _ ↦ h ε (O j) (O.mem_cover j) (O.mem_toFun j)⟩⟩
/-- `u` approaches the constant net `{x}` in `B` if and only if `u` converges to `x` in `X`. -/
theorem approaches_const_iff_tendsto (B : GradedBase X E) (u : DirectedNet X) (x : X) :
    B.Approaches u (DirectedNet.const X x) ↔ u.Tendsto x := by
  rw [approaches_const_iff_forall_mem, DirectedNet.tendsto_iff_netFilter_le]
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis (t := ‹TopologicalSpace X›)
    B.isSubbasis.symm
  refine ⟨fun h U hU ↦ ?_, fun h ε s hs hxs ↦
    DirectedNet.eventuallyIn_iff_mem_netFilter.mpr (h ((B.isOpen_mem ε s hs).mem_nhds hxs))⟩
  obtain ⟨_, ⟨F, ⟨hF_fin, hF_sub⟩, rfl⟩, hxF, hFU⟩ := hbasis.mem_nhds_iff.mp hU
  have hev : ∀ G : Set (Set X), G.Finite → G ⊆ B.total → x ∈ ⋂₀ G → u.EventuallyIn (⋂₀ G) := by
    intro G hG_fin
    induction G, hG_fin using Set.Finite.induction_on with
    | empty => exact fun _ _ ↦
        DirectedNet.eventuallyIn_iff_forall.mpr ⟨u.directed.nonempty.some, fun _ _ ↦ by simp⟩
    | @insert s S _ _ ih =>
      intro hG_sub hxG; rw [Set.insert_subset_iff] at hG_sub
      obtain ⟨ε, hε⟩ := mem_total_iff.mp hG_sub.1; rw [Set.sInter_insert]
      exact (h ε s hε (hxG s (Set.mem_insert s S))).inter
        (ih hG_sub.2 fun t ht ↦ hxG t (Set.mem_insert_of_mem s ht))
  exact Filter.mem_of_superset
    (DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hev F hF_fin hF_sub hxF)) hFU
/-- Every uniform map between graded base spaces is continuous. -/
theorem IsUniformMap.continuous {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂} {f : X → Y}
    (hf : B₁.IsUniformMap B₂ f) : Continuous f := by
  rw [continuous_iff_isClosed]; intro C hC; rw [← closure_subset_iff_isClosed]; intro x hx
  obtain ⟨D, r, y, hr, hys, hyx⟩ := mem_closure_iff_exists_isNetTendsto.mp hx
  let u : DirectedNet X := DirectedNet.ofRel r hr y
  have hcomp : B₂.Approaches (u.comp f) (DirectedNet.const Y (f x)) := by
    simpa only [DirectedNet.comp_const] using hf ((approaches_const_iff_tendsto B₁ u x).mpr hyx)
  exact mem_preimage.mpr (hC.closure_eq ▸ mem_closure_iff_exists_isNetTendsto.mpr
    ⟨u.index, u.rel, (u.comp f).toFun, u.directed, fun i ↦ hys i,
      (approaches_const_iff_tendsto B₂ (u.comp f) (f x)).mp hcomp⟩)
/-- Characterization of `{x} →tail u` (line 397 of `Completeness.tex`). -/
theorem const_approaches_iff (B : GradedBase X E) (x : X) (u : DirectedNet X) :
    B.Approaches (DirectedNet.const X x) u ↔
      ∀ (ε : E) (O : HomogeneousSelection B ε u),
        ∃ i₀ : u.index, ∀ i : u.index, u.rel i i₀ → x ∈ O i :=
  forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun h ↦ (DirectedNet.eventuallyIn_iff_forall.mp h).choose_spec PUnit.unit trivial,
      fun hx ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨PUnit.unit, fun _ _ ↦ hx⟩⟩
/-- Point approach `x →tail y`: `{x} →tail {y}` in `B`. -/
def PointApproaches (B : GradedBase X E) (x y : X) : Prop :=
  B.Approaches (DirectedNet.const X x) (DirectedNet.const X y)
/-- `B.PointApproaches x y` holds iff every subbasic cover set containing `y` contains `x`. -/
theorem pointApproaches_iff_forall_mem (B : GradedBase X E) (x y : X) :
    B.PointApproaches x y ↔ ∀ (ε : E) (s : Set X), s ∈ B.cover ε → y ∈ s → x ∈ s := by
  rw [PointApproaches, approaches_const_iff_forall_mem]
  exact forall₃_congr fun _ _ _ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ (DirectedNet.eventuallyIn_iff_forall.mp h).choose_spec PUnit.unit trivial,
      fun hx ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨PUnit.unit, fun _ _ ↦ hx⟩⟩
/-- `B.PointApproaches x y` coincides with topological specialization `x ⤳ y`. -/
theorem pointApproaches_iff_specializes (B : GradedBase X E) (x y : X) :
    B.PointApproaches x y ↔ x ⤳ y := by
  rw [PointApproaches, approaches_const_iff_tendsto, DirectedNet.tendsto_iff_netFilter_le,
    DirectedNet.netFilter_const, specializes_iff_pure]
/-- Point approach-equivalence `x ~ y` in `B`: `x →tail y` and `y →tail x`. -/
def PointEquiv (B : GradedBase X E) (x y : X) : Prop :=
  B.PointApproaches x y ∧ B.PointApproaches y x
/-- `B.PointEquiv x y` holds iff `x` and `y` belong to the exact same members of `B.total`. -/
theorem pointEquiv_iff_forall_mem (B : GradedBase X E) (x y : X) :
    B.PointEquiv x y ↔ ∀ (ε : E) (s : Set X), s ∈ B.cover ε → (x ∈ s ↔ y ∈ s) := by
  simp only [PointEquiv, pointApproaches_iff_forall_mem]
  exact ⟨fun ⟨hxy, hyx⟩ ε s hs ↦ ⟨hyx ε s hs, hxy ε s hs⟩,
    fun h ↦ ⟨fun ε s hs hy ↦ (h ε s hs).mpr hy, fun ε s hs hx ↦ (h ε s hs).mp hx⟩⟩
/-- `B.PointEquiv x y` coincides with topological inseparability `Inseparable x y`. -/
theorem pointEquiv_iff_inseparable (B : GradedBase X E) (x y : X) :
    B.PointEquiv x y ↔ Inseparable x y := by
  rw [PointEquiv, pointApproaches_iff_specializes, pointApproaches_iff_specializes]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨le_of_eq h, le_of_eq h.symm⟩⟩
/-- `B.PointEquiv` is an equivalence relation on `X`. -/
theorem pointEquiv_equivalence (B : GradedBase X E) : Equivalence B.PointEquiv where
  refl x := (pointEquiv_iff_inseparable B x x).mpr (Inseparable.refl x)
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := (pointEquiv_iff_inseparable B _ _).mpr
    (((pointEquiv_iff_inseparable B _ _).mp h₁).trans ((pointEquiv_iff_inseparable B _ _).mp h₂))
/-- The setoid of mutual point-approach equivalence `B.PointEquiv`. -/
def pointEquivSetoid (B : GradedBase X E) : Setoid X := ⟨B.PointEquiv, pointEquiv_equivalence B⟩
/-- The Hausdorffization `X / PointEquiv` of a graded base space `B` (footnote 12). -/
def Hausdorffization (B : GradedBase X E) : Type u := Quotient (B.pointEquivSetoid)
instance (B : GradedBase X E) : TopologicalSpace (Hausdorffization B) :=
  instTopologicalSpaceQuotient
/-- Canonical homeomorphism between `Hausdorffization B` and `SeparationQuotient X`. -/
def hausdorffizationHomeomorph (B : GradedBase X E) :
    Hausdorffization B ≃ₜ SeparationQuotient X where
  toFun := Quotient.lift SeparationQuotient.mk fun _ _ h ↦
    SeparationQuotient.mk_eq_mk.mpr ((pointEquiv_iff_inseparable B _ _).mp h)
  invFun := Quotient.lift (Quotient.mk B.pointEquivSetoid) fun _ _ h ↦
    Quotient.sound ((pointEquiv_iff_inseparable B _ _).mpr h)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  continuous_toFun := @Continuous.quotient_lift X (SeparationQuotient X) _ _ B.pointEquivSetoid
    SeparationQuotient.mk SeparationQuotient.continuous_mk _
  continuous_invFun := @Continuous.quotient_lift X (Hausdorffization B) _ _ (inseparableSetoid X)
    (Quotient.mk B.pointEquivSetoid) continuous_quot_mk _
instance (B : GradedBase X E) : T0Space (Hausdorffization B) :=
  (hausdorffizationHomeomorph B).isEmbedding.t0Space
/-- `Hausdorffization B` is Hausdorff if and only if `X` is an `R1Space`. -/
theorem t2Space_hausdorffization_iff (B : GradedBase X E) :
    T2Space (Hausdorffization B) ↔ R1Space X := by
  have h := hausdorffizationHomeomorph B; rw [← SeparationQuotient.t2Space_iff]
  exact ⟨fun _ ↦ h.symm.isEmbedding.t2Space, fun _ ↦ h.isEmbedding.t2Space⟩
/-- Transitivity of concrete net-approach (`NetAppHT` (i)). -/
theorem Approaches.trans {B : GradedBase X E} {u v w : DirectedNet X}
    (huv : B.Approaches u v) (hvw : B.Approaches v w) : B.Approaches u w := by
  classical
  intro ε P; obtain ⟨k₀, hk₀⟩ := hvw ε P; refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨j₁, hj₁⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hk₀ k hk)
  let O : HomogeneousSelection B ε v :=
    { toFun := fun j ↦ if v.rel j j₁ then P k else (B.isCover ε (v.toFun j)).choose
      mem_cover := fun j ↦ by
        by_cases hj : v.rel j j₁ <;> simp only [hj, ↓reduceIte]
        exacts [P.mem_cover k, (B.isCover ε (v.toFun j)).choose_spec.1]
      mem_toFun := fun j ↦ by
        by_cases hj : v.rel j j₁ <;> simp only [hj, ↓reduceIte]
        exacts [hj₁ j hj, (B.isCover ε (v.toFun j)).choose_spec.2] }
  obtain ⟨j₀, hj₀⟩ := huv ε O; obtain ⟨j, hjj₀, hjj₁⟩ := v.directed.directed j₀ j₁
  have hjj₁' : v.rel j j₁ := hjj₁
  have hev := hj₀ j hjj₀; rwa [show O j = P k by simp [O, hjj₁']] at hev
/-- Left heredity of net-approach along Kelley subnets. -/
theorem Approaches.mono_left {B : GradedBase X E} {w u v : DirectedNet X}
    (hw : w.IsSubnetOf u) (huv : B.Approaches u v) : B.Approaches w v := fun ε O ↦
  let ⟨j₀, hj₀⟩ := huv ε O
  ⟨j₀, fun j hj ↦ DirectedNet.eventuallyIn_iff_mem_netFilter.mpr
    (hw.netFilter_le (DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hj₀ j hj)))⟩
/-- Right heredity of net-approach along Kelley subnets. -/
theorem Approaches.mono_right {B : GradedBase X E} {u v w : DirectedNet X}
    (hw : w.IsSubnetOf v) (huv : B.Approaches u v) : B.Approaches u w := by
  by_contra hnot
  obtain ⟨ε, w', hw'_sub, O, hO⟩ := (not_approaches_iff_exists_subnet B u w).mp hnot
  obtain ⟨φ, hφ_eq, hφ⟩ := DirectedNet.isSubnetOf_iff.mp (hw'_sub.trans hw)
  obtain ⟨j₀, hj₀⟩ := huv ε (HomogeneousSelection.extendOfSubnet φ hφ_eq O)
  obtain ⟨b₀, hb₀⟩ := (isKelleySubnetMap_iff.mp hφ) j₀
  obtain ⟨b, hbb₀, _⟩ := w'.directed.directed b₀ b₀
  obtain ⟨b', hOeq⟩ := HomogeneousSelection.extendOfSubnet_apply φ hφ_eq O b
  exact not_eventuallyIn_of_exists_subnet_compl (hO b') (hOeq ▸ hj₀ (φ b) (hb₀ b hbb₀))
/-- Net-approach is left hereditary (`NetAppHT` (ii)). -/
theorem approaches_iff_forall_isSubnetOf_approaches {B : GradedBase X E} {u v : DirectedNet X} :
    B.Approaches u v ↔ ∀ ⦃w : DirectedNet X⦄, w.IsSubnetOf u → B.Approaches w v :=
  ⟨fun h _ hw ↦ h.mono_left hw, fun h ↦ h (DirectedNet.IsSubnetOf.refl u)⟩
/-- Transitivity of mutual net-approach `ApproachEquiv`. -/
theorem ApproachEquiv.trans {B : GradedBase X E} {u v w : DirectedNet X}
    (huv : B.ApproachEquiv u v) (hvw : B.ApproachEquiv v w) : B.ApproachEquiv u w :=
  ⟨huv.1.trans hvw.1, hvw.2.trans huv.2⟩
/-- Approach-equivalent nets share the same topological limits (`EqvNetRmk` (1)). -/
theorem tendsto_iff_of_approachEquiv {B : GradedBase X E} {u v : DirectedNet X}
    (h : B.ApproachEquiv u v) (x : X) : u.Tendsto x ↔ v.Tendsto x := by
  rw [← approaches_const_iff_tendsto B u x, ← approaches_const_iff_tendsto B v x]
  exact ⟨fun hu ↦ h.2.trans hu, fun hv ↦ h.1.trans hv⟩
/-- A net `u` is Cauchy iff `u` approaches itself. -/
theorem isCauchy_iff_approaches_self {B : GradedBase X E} {u : DirectedNet X} :
    B.IsCauchy u ↔ B.Approaches u u :=
  ⟨fun h ↦ h (DirectedNet.IsSubnetOf.refl u) (DirectedNet.IsSubnetOf.refl u),
    fun h _ _ hv₁ hv₂ ↦ (h.mono_left hv₁).mono_right hv₂⟩
/-- A net `u` is Cauchy iff `B.ApproachEquiv u u` (`EqvNetRmk` (2)). -/
theorem isCauchy_iff_approachEquiv {B : GradedBase X E} {u : DirectedNet X} :
    B.IsCauchy u ↔ B.ApproachEquiv u u :=
  isCauchy_iff_approaches_self.trans ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩
/-- A net `u` is Cauchy iff all pairs of its subnets are approach-equivalent (`EqvNetRmk` (2)). -/
theorem isCauchy_iff_forall_isSubnetOf_approachEquiv {B : GradedBase X E} {u : DirectedNet X} :
    B.IsCauchy u ↔
      ∀ ⦃v₁ v₂ : DirectedNet X⦄, v₁.IsSubnetOf u → v₂.IsSubnetOf u → B.ApproachEquiv v₁ v₂ :=
  ⟨fun h _ _ hv₁ hv₂ ↦ ⟨h hv₁ hv₂, h hv₂ hv₁⟩, fun h _ _ hv₁ hv₂ ↦ (h hv₁ hv₂).1⟩
/-- `ApproachEquiv` restricts to an equivalence relation on the subtype of Cauchy nets. -/
theorem approachEquiv_equivalence_on_isCauchy (B : GradedBase X E) :
    Equivalence (fun u v : {u : DirectedNet X // B.IsCauchy u} ↦ B.ApproachEquiv u.1 v.1) where
  refl u := isCauchy_iff_approachEquiv.mp u.2
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
/-- In an `lsb`-space, `u ~ {x}` iff `u` converges to `x` (`EqvNetRmk` (3)). -/
theorem IsLocallySymmetric.approachEquiv_const_iff_tendsto {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) (u : DirectedNet X) (x : X) :
    B.ApproachEquiv u (DirectedNet.const X x) ↔ u.Tendsto x :=
  ⟨fun h ↦ (approaches_const_iff_tendsto B u x).mp h.1,
    fun h ↦ let hu := (approaches_const_iff_tendsto B u x).mpr h; ⟨hu, hB x hu⟩⟩
/-- Every Kelley subnet of a Cauchy net is Cauchy. -/
theorem IsCauchy.subnet {B : GradedBase X E} {u v : DirectedNet X}
    (hu : B.IsCauchy u) (hvu : v.IsSubnetOf u) : B.IsCauchy v :=
  fun _ _ hw₁ hw₂ ↦ hu (hw₁.trans hvu) (hw₂.trans hvu)
/-- A Cauchy net converges to `x` iff some Kelley subnet converges to `x`. -/
theorem IsCauchy.tendsto_iff_exists_subnet_tendsto {B : GradedBase X E} {u : DirectedNet X}
    (hu : B.IsCauchy u) (x : X) :
    u.Tendsto x ↔ ∃ v : DirectedNet X, v.IsSubnetOf u ∧ v.Tendsto x :=
  ⟨fun h ↦ ⟨u, DirectedNet.IsSubnetOf.refl u, h⟩, fun ⟨v, hv, hvx⟩ ↦
    (approaches_const_iff_tendsto B u x).mp ((hu (DirectedNet.IsSubnetOf.refl u) hv).trans
      ((approaches_const_iff_tendsto B v x).mpr hvx))⟩
/-- Every Kelley subnet of a Cauchy net `u` has the exact same topological limits as `u`. -/
theorem IsCauchy.tendsto_iff_forall_subnet_tendsto {B : GradedBase X E} {u : DirectedNet X}
    (hu : B.IsCauchy u) (x : X) :
    ∀ ⦃v : DirectedNet X⦄, v.IsSubnetOf u → (u.Tendsto x ↔ v.Tendsto x) :=
  fun _ hv ↦ ⟨fun h ↦ hv.tendsto h,
    fun hvx ↦ (hu.tendsto_iff_exists_subnet_tendsto x).mpr ⟨_, hv, hvx⟩⟩
/-- A Cauchy net converges iff one of its Kelley subnets converges. -/
theorem IsCauchy.converges_iff_exists_subnet_converges {B : GradedBase X E} {u : DirectedNet X}
    (hu : B.IsCauchy u) :
    (∃ x : X, u.Tendsto x) ↔ ∃ (v : DirectedNet X) (x : X), v.IsSubnetOf u ∧ v.Tendsto x :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨u, x, DirectedNet.IsSubnetOf.refl u, hx⟩,
    fun ⟨v, x, hv, hvx⟩ ↦ ⟨x, (hu.tendsto_iff_exists_subnet_tendsto x).mpr ⟨v, hv, hvx⟩⟩⟩
/-- In an `lsb`-space, every convergent net is Cauchy. -/
theorem tendsto_isCauchy_of_isLocallySymmetric {B : GradedBase X E} (hB : B.IsLocallySymmetric)
    {u : DirectedNet X} {x : X} (hu : u.Tendsto x) : B.IsCauchy u := fun _ _ hv₁ hv₂ ↦
  ((approaches_const_iff_tendsto B _ x).mpr (hv₁.tendsto hu)).trans
    (hB x ((approaches_const_iff_tendsto B _ x).mpr (hv₂.tendsto hu)))
/-- Every filter-net Cauchy filter is derived-net Cauchy (forward direction of footnote 10). -/
theorem IsFilterNetCauchy.isDerivedNetCauchy {B : GradedBase X E} {F : Filter X} [F.NeBot]
    (hF : B.IsFilterNetCauchy F) : B.IsDerivedNetCauchy F := fun w hw ↦
  hF.subnet <| DirectedNet.isSubnetOf_iff.mpr
    ⟨fun A ↦ ⟨(w A, A.1), A.2, hw A⟩, fun _ ↦ rfl,
      isKelleySubnetMap_iff.mpr fun p ↦ ⟨⟨p.1.2, p.2.1⟩, fun _ hBA ↦ hBA⟩⟩

/-- Counterexample to the converse of footnote 10: on discrete `Bool`, `⊤ = 𝓟 univ` is
derived-net Cauchy yet not filter-net Cauchy. -/
theorem exists_isDerivedNetCauchy_not_isFilterNetCauchy :
    ∃ (B : GradedBase Bool Unit) (F : Filter Bool) (_ : F.NeBot),
      B.IsDerivedNetCauchy F ∧ ¬ B.IsFilterNetCauchy F := by
  let B : GradedBase Bool Unit := GradedBase.ofBasis
    (fun _ ↦ {({false} : Set Bool), ({true} : Set Bool)}) (fun _ _ _ ↦ isOpen_discrete _)
    (fun _ b ↦ by cases b <;> [exact ⟨{false}, Or.inl rfl, rfl⟩; exact ⟨{true}, Or.inr rfl, rfl⟩])
    (fun b _ hb _ ↦ by cases b <;> [exact ⟨(), {false}, Or.inl rfl, rfl, by simpa using hb⟩;
      exact ⟨(), {true}, Or.inr rfl, rfl, by simpa using hb⟩])
  refine ⟨B, (⊤ : Filter Bool), inferInstance, ?_, fun hF ↦ ?_⟩
  · intro w _; rw [isCauchy_iff_approaches_self]; intro ε O
    let A₀ : {A : Set Bool // A ∈ (⊤ : Filter Bool)} := ⟨Set.univ, Filter.univ_mem⟩
    refine ⟨A₀, fun A _ ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨A₀, fun B _ ↦ ?_⟩⟩
    have hBA : B = A := Subtype.ext ((Filter.mem_top.mp B.2).trans (Filter.mem_top.mp A.2).symm)
    rw [hBA]; exact O.mem_toFun A
  · rw [isFilterNetCauchy_iff, isCauchy_iff_approaches_self] at hF
    let O : HomogeneousSelection B () (DirectedNet.ofFilter (⊤ : Filter Bool)) :=
      ⟨fun p ↦ if p.1.1 = false then {false} else {true},
        fun p ↦ by
          by_cases hp : p.1.1 = false <;> simp only [hp] <;> [exact Or.inl rfl; exact Or.inr rfl],
        fun p ↦ by
          by_cases hp : p.1.1 = false <;> simp only [hp]
          · exact hp
          · change p.1.1 ∈ ({true} : Set Bool); cases h : p.1.1 <;> simp_all⟩
    obtain ⟨p₀, hp₀⟩ := hF () O
    let pf : (DirectedNet.ofFilter (⊤ : Filter Bool)).index :=
      ⟨(false, Set.univ), Filter.univ_mem, trivial⟩
    have hev := DirectedNet.eventuallyIn_iff_mem_netFilter.mp
      (hp₀ pf (by change Set.univ ⊆ p₀.1.2; rw [Filter.mem_top.mp p₀.2.1]))
    rw [DirectedNet.netFilter_ofFilter, show O pf = {false} by simp [O], Filter.mem_top] at hev
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp (hev ▸ Set.mem_univ true)).symm
end BasicDefinitions

section ClopenAndSymmetry
variable {X : Type u} {E : Type v} [TopologicalSpace X]

/-- Neighborhood characterization of local symmetry. -/
theorem isLocallySymmetric_iff_forall_exists_nhds (B : GradedBase X E) :
    B.IsLocallySymmetric ↔
      ∀ (x : X) (ε : E), ∃ U ∈ 𝓝 x, ∀ s ∈ B.cover ε, (U ∩ s).Nonempty → x ∈ s := by
  classical
  refine ⟨fun hB x ε ↦ by_contra fun hnot ↦ ?_, fun h u x hux ↦ ?_⟩
  · push Not at hnot; choose s hs hne hx using hnot
    let u : DirectedNet X := DirectedNet.ofRel _ (isDirectedRel_nhds_superset x)
      fun U : {U : Set X // U ∈ 𝓝 x} ↦ (hne U.1 U.2).some
    have hu_tend : u.Tendsto x := DirectedNet.tendsto_iff.mpr fun V hV ↦
      ⟨⟨V, hV⟩, fun W hWV ↦ hWV (hne W.1 W.2).some_mem.1⟩
    obtain ⟨U₀, hU₀⟩ := (const_approaches_iff B x u).mp
      (hB x ((approaches_const_iff_tendsto B u x).mpr hu_tend)) ε
      ⟨fun U ↦ s U.1 U.2, fun U ↦ hs U.1 U.2, fun U ↦ (hne U.1 U.2).some_mem.2⟩
    exact hx U₀.1 U₀.2 (hU₀ U₀ Subset.rfl)
  · rw [approaches_const_iff_tendsto] at hux; rw [const_approaches_iff]; intro ε O
    obtain ⟨U, hU, hUs⟩ := h x ε; obtain ⟨i₀, hi₀⟩ := DirectedNet.tendsto_iff.mp hux U hU
    exact ⟨i₀, fun i hi ↦ hUs (O i) (O.mem_cover i) ⟨u.toFun i, hi₀ i hi, O.mem_toFun i⟩⟩
/-- Clopen base theorem: every member `s ∈ B.cover ε` of an `lsb`-space is clopen. -/
theorem IsLocallySymmetric.isClopen_of_mem_cover {B : GradedBase X E} (hB : B.IsLocallySymmetric)
    {ε : E} {s : Set X} (hs : s ∈ B.cover ε) : IsClopen s := by
  refine ⟨?_, B.isOpen_mem ε s hs⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
  obtain ⟨U, hU, hUs⟩ := (isLocallySymmetric_iff_forall_exists_nhds B).mp hB x ε
  exact Filter.mem_of_superset hU fun y hyU hys ↦ hx (hUs s hs ⟨y, hyU, hys⟩)
/-- Every `lsb`-space is regular. -/
theorem IsLocallySymmetric.regularSpace {B : GradedBase X E} (hB : B.IsLocallySymmetric) :
    RegularSpace X := by
  refine (regularSpace_generateFrom B.isSubbasis.symm).mpr fun t ht a ha ↦ ?_
  obtain ⟨ε, hε⟩ := mem_total_iff.mp ht; have hcl := hB.isClopen_of_mem_cover hε
  exact disjoint_of_disjoint_of_mem disjoint_compl_left
    (hcl.isClosed.isOpen_compl.mem_nhdsSet.mpr Subset.rfl) (hcl.isOpen.mem_nhds ha)
/-- Every `lsb`-space is preregular (`R1Space`). -/
theorem IsLocallySymmetric.r1Space {B : GradedBase X E} (hB : B.IsLocallySymmetric) : R1Space X :=
  let _ := hB.regularSpace; inferInstance
/-- The Hausdorffization of any `lsb`-space is Hausdorff (`T2Space`, repairing footnote 12). -/
theorem IsLocallySymmetric.t2Space_hausdorffization {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) : T2Space (Hausdorffization B) :=
  (t2Space_hausdorffization_iff B).mpr hB.r1Space
/-- Every graded base on a discrete topological space is locally symmetric. -/
theorem isLocallySymmetric_of_discreteTopology [DiscreteTopology X] (B : GradedBase X E) :
    B.IsLocallySymmetric := by
  rw [isLocallySymmetric_iff_forall_exists_nhds]
  refine fun x _ ↦ ⟨{x}, by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl, ?_⟩
  rintro s _ ⟨y, hy, hys⟩; rwa [← Set.mem_singleton_iff.mp hy]
/-- Every graded base on an indiscrete topological space is locally symmetric. -/
theorem isLocallySymmetric_of_indiscreteTopology [IndiscreteTopology X] (B : GradedBase X E) :
    B.IsLocallySymmetric := by
  intro u x _ ε O; obtain ⟨i₀⟩ := u.directed.nonempty; refine ⟨i₀, fun i _ ↦ ?_⟩
  have hne : (O i).Nonempty := ⟨u.toFun i, O.mem_toFun i⟩
  rcases (IndiscreteTopology.isOpen_iff (O i)).mp (B.isOpen_mem ε (O i) (O.mem_cover i)) with
    h_emp | huniv
  · rw [h_emp] at hne; exact absurd hne (by simp)
  · rw [huniv]; exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨PUnit.unit, fun _ _ ↦ trivial⟩
/-- A graded base `B` is a partition base if each cover `B.cover ε` is pairwise disjoint. -/
def IsPartitionBase (B : GradedBase X E) : Prop :=
  ∀ (ε : E) (s₁ s₂ : Set X) (x : X), s₁ ∈ B.cover ε → s₂ ∈ B.cover ε → x ∈ s₁ → x ∈ s₂ → s₁ = s₂
@[grind =] theorem isPartitionBase_iff {B : GradedBase X E} : B.IsPartitionBase ↔
    ∀ (ε : E) (s₁ s₂ : Set X) (x : X), s₁ ∈ B.cover ε → s₂ ∈ B.cover ε → x ∈ s₁ → x ∈ s₂ →
      s₁ = s₂ := Iff.rfl
/-- Every partition graded base is symmetric (`sb`-space). -/
theorem IsPartitionBase.isSymmetric {B : GradedBase X E} (hB : B.IsPartitionBase) :
    B.IsSymmetric := by
  intro u v huv ε O
  let P : HomogeneousSelection B ε v :=
    ⟨fun j ↦ (B.isCover ε (v.toFun j)).choose, fun j ↦ (B.isCover ε (v.toFun j)).choose_spec.1,
      fun j ↦ (B.isCover ε (v.toFun j)).choose_spec.2⟩
  obtain ⟨j₀, hj₀⟩ := huv ε P; obtain ⟨j₁, hj₁₀, _⟩ := v.directed.directed j₀ j₀
  obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j₁ hj₁₀)
  refine ⟨i₀, fun i hi ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨j₀, fun j hj ↦ ?_⟩⟩
  obtain ⟨i_j, hi_j⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
  obtain ⟨i₂, hi₂₀, hi₂j⟩ := u.directed.directed i₀ i_j
  have hPj : P j = P j₁ := hB ε _ _ _ (P.mem_cover j) (P.mem_cover j₁) (hi_j i₂ hi₂j) (hi₀ i₂ hi₂₀)
  have hOi : P j₁ = O i := hB ε _ _ _ (P.mem_cover j₁) (O.mem_cover i) (hi₀ i hi) (O.mem_toFun i)
  rw [← hOi, ← hPj]; exact P.mem_toFun j
/-- Every partition graded base is Cauchy symmetric (`csb`-space). -/
theorem IsPartitionBase.isCauchySymmetric {B : GradedBase X E} (hB : B.IsPartitionBase) :
    B.IsCauchySymmetric := hB.isSymmetric.isCauchySymmetric
/-- Every partition graded base is locally symmetric (`lsb`-space). -/
theorem IsPartitionBase.isLocallySymmetric {B : GradedBase X E} (hB : B.IsPartitionBase) :
    B.IsLocallySymmetric := hB.isCauchySymmetric.isLocallySymmetric
/-- Subspace restriction preserves `IsPartitionBase`. -/
theorem IsPartitionBase.restrict {B : GradedBase X E} (hB : B.IsPartitionBase) (S : Set X) :
    (B.restrict S).IsPartitionBase := fun ε _ _ x ⟨_, hs₁, h₁⟩ ⟨_, hs₂, h₂⟩ hx₁ hx₂ ↦ by
  subst h₁ h₂; rw [hB ε _ _ x.1 hs₁ hs₂ hx₁ hx₂]
end ClopenAndSymmetry
end GradedBase

section UniformAndParity

/-- Canonical partition graded base on a uniform space `X` whose uniformity admits a basis of
equivalence-relation entourages (`\label{UnifCsbPrp}` (i), repaired). -/
def equivEntourageGradedBase (X : Type u) [UniformSpace X]
    (hEquiv : ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, U ⊆ V ∧ Equivalence (fun x y : X ↦ (x, y) ∈ U)) :
    GradedBase X {U : Set (X × X) // U ∈ 𝓤 X ∧ Equivalence (fun x y : X ↦ (x, y) ∈ U)} :=
  GradedBase.ofBasis (fun U ↦ Set.range (fun x : X ↦ {y : X | (x, y) ∈ U.1}))
    (fun U _ ⟨x, hx⟩ ↦ hx ▸ isOpen_iff_mem_nhds.mpr fun z hz ↦ by
      have hnhds : {y : X | (z, y) ∈ U.1} ∈ 𝓝 z := by
        rw [UniformSpace.nhds_eq_comap_uniformity]; exact Filter.preimage_mem_comap U.2.1
      exact Filter.mem_of_superset hnhds fun _ hy ↦ U.2.2.trans hz hy)
    (fun U x ↦ ⟨{y : X | (x, y) ∈ U.1}, ⟨x, rfl⟩, U.2.2.refl x⟩)
    (fun x O hxO hOopen ↦ by
      have hO_nhds : O ∈ 𝓝 x := hOopen.mem_nhds hxO
      rw [UniformSpace.nhds_eq_comap_uniformity, Filter.mem_comap] at hO_nhds
      obtain ⟨V, hV, hVsub⟩ := hO_nhds; obtain ⟨U, hU, hUV, hEq⟩ := hEquiv V hV
      exact ⟨⟨U, hU, hEq⟩, {y : X | (x, y) ∈ U}, ⟨x, rfl⟩, hEq.refl x,
        fun _ hy ↦ hVsub (hUV hy)⟩)
/-- `equivEntourageGradedBase` is a topological basis for `X`. -/
theorem isBasis_equivEntourageGradedBase (X : Type u) [UniformSpace X]
    (hEquiv : ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, U ⊆ V ∧ Equivalence (fun x y : X ↦ (x, y) ∈ U)) :
    (equivEntourageGradedBase X hEquiv).IsBasis := GradedBase.isBasis_ofBasis _ _ _ _
/-- `equivEntourageGradedBase` is a partition graded base (hence `sb`, `csb`, and `lsb`). -/
theorem isPartitionBase_equivEntourageGradedBase (X : Type u) [UniformSpace X]
    (hEquiv : ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, U ⊆ V ∧ Equivalence (fun x y : X ↦ (x, y) ∈ U)) :
    (equivEntourageGradedBase X hEquiv).IsPartitionBase := by
  rintro U _ _ z ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hz₁ hz₂; ext y
  exact ⟨fun hy ↦ U.2.2.trans hz₂ (U.2.2.trans (U.2.2.symm hz₁) hy),
    fun hy ↦ U.2.2.trans hz₁ (U.2.2.trans (U.2.2.symm hz₂) hy)⟩
/-- Sharpness witness for `\label{UnifCsbPrp}` (i): `standardUniformGradedBase ℝ` is not locally
symmetric, because `(-1, 1)` belongs to its cover without being closed. -/
theorem not_isLocallySymmetric_standardUniformGradedBase_real :
    ¬ (standardUniformGradedBase ℝ).IsLocallySymmetric := by
  intro hB; let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | dist p.1 p.2 < 1}
  have hU : U ∈ 𝓤 ℝ := Metric.dist_mem_uniformity one_pos
  have hs_cov : interior {y : ℝ | ((0 : ℝ), y) ∈ U} ∈
      (standardUniformGradedBase ℝ).cover ⟨U, hU⟩ :=
    (mem_standardUniformGradedBase_cover_iff ⟨U, hU⟩ _).mpr ⟨0, rfl⟩
  have hs_eq : interior {y : ℝ | ((0 : ℝ), y) ∈ U} = Set.Ioo (-1 : ℝ) 1 := by
    rw [show {y : ℝ | ((0 : ℝ), y) ∈ U} = Set.Ioo (-1 : ℝ) 1 from by
      ext y; simp only [Set.mem_ofPred_eq, Real.dist_eq, zero_sub, abs_neg, Set.mem_Ioo, U]
      exact abs_lt, isOpen_Ioo.interior_eq]
  have hcl : IsClosed (Set.Ioo (-1 : ℝ) 1) := hs_eq ▸ (hB.isClopen_of_mem_cover hs_cov).isClosed
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [← hcl.closure_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact ⟨by norm_num, le_rfl⟩
  linarith [h1.2]
/-- Graded base on discrete `ℕ` separating `lsb`-spaces from `csb`-spaces. -/
def natParityGradedBase : GradedBase ℕ ℕ :=
  GradedBase.ofBasis
    (fun k ↦ match k with | 0 => {{n : ℕ | Even n}, Set.univ} | n + 1 => {{n}, Set.univ})
    (fun _ _ _ ↦ isOpen_discrete _)
    (fun k _ ↦ match k with
      | 0 => ⟨Set.univ, Or.inr rfl, trivial⟩ | _ + 1 => ⟨Set.univ, Or.inr rfl, trivial⟩)
    (fun n _ hnO _ ↦ ⟨n + 1, {n}, Or.inl rfl, rfl, Set.singleton_subset_iff.mpr hnO⟩)
private lemma mem_natParityGradedBase_cover_zero_iff {s : Set ℕ} :
    s ∈ natParityGradedBase.cover 0 ↔ s = {n : ℕ | Even n} ∨ s = Set.univ := Iff.rfl
private lemma mem_natParityGradedBase_cover_succ_iff {n : ℕ} {s : Set ℕ} :
    s ∈ natParityGradedBase.cover (n + 1) ↔ s = {n} ∨ s = Set.univ := Iff.rfl
/-- `natParityGradedBase` is a topological basis for discrete `ℕ`. -/
theorem isBasis_natParityGradedBase : natParityGradedBase.IsBasis :=
  GradedBase.isBasis_ofBasis _ _ _ _
/-- `natParityGradedBase` is a Hausdorff `lsb`-space. -/
theorem isLocallySymmetric_natParityGradedBase : natParityGradedBase.IsLocallySymmetric :=
  GradedBase.isLocallySymmetric_of_discreteTopology natParityGradedBase
/-- `natParityGradedBase` is not Cauchy symmetric, showing `csb ⊂ lsb`. -/
theorem not_isCauchySymmetric_natParityGradedBase : ¬ natParityGradedBase.IsCauchySymmetric := by
  intro hcsb; let v := DirectedNet.ofSeq fun k : ℕ ↦ 2 * k; let u := DirectedNet.const ℕ 0
  have hmem : ∀ {w : DirectedNet ℕ} (k : ℕ) (hw : ∀ i, Even (w.toFun i))
      (O : GradedBase.HomogeneousSelection natParityGradedBase k v),
      ∃ j₀, ∀ j, v.rel j j₀ → w.EventuallyIn (O j) := fun {w} k hw O ↦ by
    cases k with
    | zero =>
      refine ⟨ULift.up 0, fun j _ ↦
        DirectedNet.eventuallyIn_iff_forall.mpr ⟨w.directed.nonempty.some, fun i _ ↦ ?_⟩⟩
      rcases mem_natParityGradedBase_cover_zero_iff.mp (O.mem_cover j) with hO | hO
      · rw [hO]; exact hw i
      · rw [hO]; trivial
    | succ m =>
      refine ⟨ULift.up (m + 1), fun j hj ↦ ?_⟩
      have hne : v.toFun j ∉ ({m} : Set ℕ) := by
        change 2 * j.down ≠ m; have hj' : j.down ≥ m + 1 := hj; omega
      rcases mem_natParityGradedBase_cover_succ_iff.mp (O.mem_cover j) with hO | hO
      · exact absurd (hO ▸ O.mem_toFun j) hne
      · rw [hO]; exact DirectedNet.eventuallyIn_iff_forall.mpr
          ⟨w.directed.nonempty.some, fun _ _ ↦ trivial⟩
  have hv_cauchy : natParityGradedBase.IsCauchy v := by
    rw [GradedBase.isCauchy_iff_approaches_self]
    exact fun k ↦ hmem k fun i ↦ ⟨i.down, by change 2 * i.down = i.down + i.down; omega⟩
  let O : GradedBase.HomogeneousSelection natParityGradedBase 1 u :=
    ⟨fun _ ↦ {0}, fun _ ↦ mem_natParityGradedBase_cover_succ_iff.mpr (Or.inl rfl), fun _ ↦ rfl⟩
  obtain ⟨_, hj₀⟩ := (hcsb hv_cauchy fun k ↦ hmem k fun _ ↦ ⟨0, rfl⟩) 1 O
  obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ PUnit.unit trivial)
  have h0 : 2 * (i₀.down + 1) = 0 := hi₀ (ULift.up (i₀.down + 1)) (Nat.le_succ _); omega
end UniformAndParity

namespace GradedBase
section CompactnessAndBasicResults
variable {X : Type u} {E : Type v} [TopologicalSpace X]
private lemma exists_kelleySubnet_tendsto_of_compactSpace [CompactSpace X] (u : DirectedNet X) :
    ∃ v : DirectedNet X, v.IsSubnetOf u ∧ ∃ x : X, v.Tendsto x := by
  obtain ⟨D, r, y, x, hv_sub, hv_tend⟩ :=
    (compactSpace_iff_forall_net_exists_kelleySubnet_tendsto X).mp ‹CompactSpace X›
      u.index u.rel u.toFun u.directed
  exact ⟨DirectedNet.ofRel r hv_sub.1 y,
    DirectedNet.isSubnetOf_iff.mpr (isKelleySubnet_iff.mp hv_sub).2, x, hv_tend⟩
/-- Every compact `lsb`-space is an `sb`-space (`\label{CompCsbThm}` (i)). -/
theorem IsLocallySymmetric.isSymmetric_of_compactSpace [CompactSpace X] {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) : B.IsSymmetric := by
  have _ : R1Space X := hB.r1Space; intro u v huv; by_contra hnot
  obtain ⟨ε, u', hu'_sub, O', hO'⟩ := (not_approaches_iff_exists_subnet B v u).mp hnot
  obtain ⟨u'', hu''_sub_u', xu, hu''_tend⟩ := exists_kelleySubnet_tendsto_of_compactSpace u'
  let O'' : HomogeneousSelection B ε u'' := HomogeneousSelection.onSubnet hu''_sub_u' O'
  obtain ⟨U, hU, hUs⟩ := (isLocallySymmetric_iff_forall_exists_nhds B).mp hB xu ε
  obtain ⟨c₀, hc₀⟩ := DirectedNet.tendsto_iff.mp hu''_tend U hU
  obtain ⟨c₁, hc₁, _⟩ := u''.directed.directed c₀ c₀
  have hxs₀ : xu ∈ O'' c₁ :=
    hUs (O'' c₁) (O''.mem_cover c₁) ⟨u''.toFun c₁, hc₀ c₁ hc₁, O''.mem_toFun c₁⟩
  obtain ⟨v', hv'_sub, hv'_compl⟩ := DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp
    (DirectedNet.not_eventuallyIn_iff.mp (not_eventuallyIn_of_exists_subnet_compl
      (hO' ((DirectedNet.isSubnetOf_iff.mp hu''_sub_u').choose c₁))))
  obtain ⟨v'', hv''_sub_v', y, hv''_tend⟩ := exists_kelleySubnet_tendsto_of_compactSpace v'
  have hy_not_s₀ : y ∉ O'' c₁ := fun hys₀ ↦ by
    obtain ⟨d₀, hd₀⟩ := DirectedNet.tendsto_iff.mp hv''_tend (O'' c₁)
      ((B.isOpen_mem ε (O'' c₁) (O''.mem_cover c₁)).mem_nhds hys₀)
    obtain ⟨d₁, hd₁, _⟩ := v''.directed.directed d₀ d₀
    exact hv'_compl _ ((DirectedNet.isSubnetOf_iff.mp hv''_sub_v').choose_spec.1 d₁ ▸ hd₀ d₁ hd₁)
  have hu_tend_y : u.Tendsto y := (approaches_const_iff_tendsto B u y).mp
    ((huv.mono_right (hv''_sub_v'.trans hv'_sub)).trans
      ((approaches_const_iff_tendsto B v'' y).mpr hv''_tend))
  have hinsep : Inseparable xu y := Inseparable.of_nhds_neBot <| neBot_of_le <| le_inf
    (DirectedNet.tendsto_iff_netFilter_le.mp hu''_tend)
    (DirectedNet.tendsto_iff_netFilter_le.mp ((hu''_sub_u'.trans hu'_sub).tendsto hu_tend_y))
  exact hy_not_s₀ (mem_of_mem_nhds
    (by rw [← hinsep.nhds_eq]; exact (B.isOpen_mem ε (O'' c₁) (O''.mem_cover c₁)).mem_nhds hxs₀))
/-- In a compact `sb`-space, every continuous map into an `lsb`-space is uniform
(`\label{CompCsbThm}` (ii), repaired). -/
theorem isUniformMap_of_compact_sb {Y : Type u} [TopologicalSpace Y]
    {E₂ : Type v₂} {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂} [CompactSpace X]
    (hB₁ : B₁.IsSymmetric) (hB₂ : B₂.IsLocallySymmetric) {f : X → Y} (hf : Continuous f) :
    B₁.IsUniformMap B₂ f := fun u v huv ↦ by
  obtain ⟨u', hu'_sub', x, hu'_tend⟩ := exists_kelleySubnet_tendsto_of_compactSpace u
  have hv_tend : v.Tendsto x := (approaches_const_iff_tendsto B₁ v x).mp
    ((hB₁ (huv.mono_left hu'_sub')).trans ((approaches_const_iff_tendsto B₁ u' x).mpr hu'_tend))
  have hu_tend : u.Tendsto x := (approaches_const_iff_tendsto B₁ u x).mp
    (huv.trans ((approaches_const_iff_tendsto B₁ v x).mpr hv_tend))
  exact ((approaches_const_iff_tendsto B₂ (u.comp f) (f x)).mpr (hu_tend.comp hf)).trans
    (hB₂ (f x) ((approaches_const_iff_tendsto B₂ (v.comp f) (f x)).mpr (hv_tend.comp hf)))
/-- Stronger form of `\label{CompCsbThm}` (ii): continuous map from compact base space into
`lsb`-space is uniform without domain symmetry. -/
theorem isUniformMap_of_compactSpace {Y : Type u} [TopologicalSpace Y]
    {E₂ : Type v₂} {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂} [CompactSpace X]
    (hB₂ : B₂.IsLocallySymmetric) {f : X → Y} (hf : Continuous f) : B₁.IsUniformMap B₂ f := by
  intro u v huv; by_contra hnot
  obtain ⟨ε, w, hw_sub, O, hO⟩ :=
    (not_approaches_iff_exists_subnet B₂ (u.comp f) (v.comp f)).mp hnot
  obtain ⟨v', hv'_sub, rfl⟩ := DirectedNet.exists_subnet_comp_eq_of_isSubnetOf_comp hw_sub
  obtain ⟨v'', hv''_sub', x, hv''_tend⟩ := exists_kelleySubnet_tendsto_of_compactSpace v'
  have hu_tend : u.Tendsto x := (approaches_const_iff_tendsto B₁ u x).mp
    ((huv.mono_right (hv''_sub'.trans hv'_sub)).trans
      ((approaches_const_iff_tendsto B₁ v'' x).mpr hv''_tend))
  have hfw'' : B₂.Approaches (u.comp f) (v''.comp f) :=
    ((approaches_const_iff_tendsto B₂ (u.comp f) (f x)).mpr (hu_tend.comp hf)).trans
      (hB₂ (f x) ((approaches_const_iff_tendsto B₂ (v''.comp f) (f x)).mpr (hv''_tend.comp hf)))
  obtain ⟨c₀, hc₀⟩ := hfw'' ε (HomogeneousSelection.onSubnet (hv''_sub'.comp f) O)
  obtain ⟨c₁, hc₁, _⟩ := (v''.comp f).directed.directed c₀ c₀
  exact not_eventuallyIn_of_exists_subnet_compl
    (hO ((DirectedNet.isSubnetOf_iff.mp (hv''_sub'.comp f)).choose c₁)) (hc₀ c₁ hc₁)
/-- Any continuous map into an `lsb`-space is uniform on every compact subset
(`\label{CompCsbThm}` (iii)). -/
theorem isUniformOn_compact {Y : Type u} [TopologicalSpace Y] {E₂ : Type v₂}
    {B₁ : GradedBase X E} {B₂ : GradedBase Y E₂}
    (hB₁ : B₁.IsLocallySymmetric) (hB₂ : B₂.IsLocallySymmetric)
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : Continuous f) :
    (B₁.restrict K).IsUniformMap B₂ (K.domRestrict f) :=
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  isUniformMap_of_compact_sb (hB₁.restrict K).isSymmetric_of_compactSpace hB₂
    (hf.comp continuous_subtype_val)

/-- Compactness of an `lsb`-space iff completeness and precompactness. -/
theorem compactSpace_iff_isComplete_and_isPrecompact {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) : CompactSpace X ↔ B.IsComplete ∧ B.IsPrecompact := by
  refine ⟨fun _ ↦ ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩, fun ⟨hcomp, hpre⟩ ↦ ?_⟩
  · obtain ⟨v, hv_sub', x, hv_tend⟩ := exists_kelleySubnet_tendsto_of_compactSpace u
    exact ⟨x, (hu.tendsto_iff_exists_subnet_tendsto x).mpr ⟨v, hv_sub', hv_tend⟩⟩
  · obtain ⟨v, hv_sub', _, hv_tend⟩ := exists_kelleySubnet_tendsto_of_compactSpace u
    exact ⟨v, hv_sub', tendsto_isCauchy_of_isLocallySymmetric hB hv_tend⟩
  · rw [compactSpace_iff_forall_net_exists_kelleySubnet_tendsto]; intro D r x hr
    obtain ⟨v, hv_sub, hv_cauchy⟩ := hpre (DirectedNet.ofRel r hr x)
    obtain ⟨a, ha⟩ := hcomp v hv_cauchy
    obtain ⟨φ, hφ_eq, hφ⟩ := DirectedNet.isSubnetOf_iff.mp hv_sub
    exact ⟨v.index, v.rel, v.toFun, a, ⟨v.directed, φ, hφ_eq, hφ⟩, ha⟩
/-- Every compact `lsb`-space is complete (`\label{BasicResRmk}` (1)). -/
theorem IsLocallySymmetric.isComplete_of_compactSpace [CompactSpace X] {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) : B.IsComplete :=
  ((compactSpace_iff_isComplete_and_isPrecompact hB).mp ‹CompactSpace X›).1
/-- Every compact subset `K : Set X` of an `lsb`-space is complete in `B.restrict K`. -/
theorem IsLocallySymmetric.isComplete_restrict_of_isCompact {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) {K : Set X} (hK : IsCompact K) : (B.restrict K).IsComplete :=
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  (hB.restrict K).isComplete_of_compactSpace
/-- Every locally compact `lsb`-space with `B.IsBasis` is locally complete
(`\label{BasicResRmk}` (1), repaired). -/
theorem IsLocallySymmetric.isLocallyComplete_of_locallyCompactSpace [WeaklyLocallyCompactSpace X]
    {B : GradedBase X E} (hB : B.IsLocallySymmetric) (hbasis : B.IsBasis) :
    B.IsLocallyComplete := by
  intro x; obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨U, hUK, hUopen, hxU⟩ := mem_nhds_iff.mp hKx
  obtain ⟨ε, s, hs, hxs, hsU⟩ := hbasis.exists_subset_mem_cover hUopen hxU
  exact ⟨ε, s, K, hs, hxs, hsU.trans hUK, hB.isComplete_restrict_of_isCompact hK⟩
/-- Every indiscrete `lsb`-space is complete (`\label{BasicResRmk}` (2)). -/
theorem IsLocallySymmetric.isComplete_of_indiscreteTopology [IndiscreteTopology X]
    {B : GradedBase X E} (hB : B.IsLocallySymmetric) : B.IsComplete := hB.isComplete_of_compactSpace
/-- Every finite `lsb`-space is complete (`\label{BasicResRmk}` (2)). -/
theorem IsLocallySymmetric.isComplete_of_finite [Finite X] {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) : B.IsComplete := hB.isComplete_of_compactSpace
/-- A discrete graded base space is complete whenever all singletons `{x}` lie in one
grade `B.cover ε` (`\label{BasicResRmk}` (3), repaired). -/
theorem isComplete_of_discreteTopology_of_exists_singleton_mem_cover
    {B : GradedBase X E} (hε : ∃ ε : E, ∀ x : X, ({x} : Set X) ∈ B.cover ε) : B.IsComplete := by
  obtain ⟨ε, hcov⟩ := hε; intro u hu; rw [isCauchy_iff_approaches_self] at hu
  obtain ⟨i₀, hi₀⟩ := hu ε ⟨fun i ↦ {u.toFun i}, fun i ↦ hcov (u.toFun i), fun _ ↦ rfl⟩
  obtain ⟨i₁, hi₁, _⟩ := u.directed.directed i₀ i₀
  obtain ⟨i₂, hi₂⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hi₀ i₁ hi₁)
  exact ⟨u.toFun i₁, DirectedNet.tendsto_iff.mpr fun U hU ↦ ⟨i₂, fun i hi ↦
    (hi₂ i hi : u.toFun i = u.toFun i₁) ▸ mem_of_mem_nhds hU⟩⟩
/-- In a Hausdorff `lsb`-space, every complete subset is closed (`\label{BasicResRmk}` (4),
repaired with `[T2Space X]`). -/
theorem IsLocallySymmetric.isClosed_of_isComplete_restrict [T2Space X] {B : GradedBase X E}
    (hB : B.IsLocallySymmetric) {A : Set X} (hA : (B.restrict A).IsComplete) : IsClosed A := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  obtain ⟨D, r, y, hr, hyA, hyx⟩ := mem_closure_iff_exists_isNetTendsto.mp hx
  let uA : DirectedNet A := DirectedNet.ofRel r hr fun d ↦ ⟨y d, hyA d⟩
  have hu_tend : (uA.comp Subtype.val).Tendsto x := hyx
  obtain ⟨a, ha⟩ := hA uA
    ((restrict_isCauchy_iff uA).mpr (tendsto_isCauchy_of_isLocallySymmetric hB hu_tend))
  rw [hu_tend.unique (ha.comp continuous_subtype_val)]; exact a.2
private lemma tendsto_subtype_of_isClosed {D : Set X} (hD : IsClosed D) (uD : DirectedNet D)
    {c : X} (hc : (uD.comp Subtype.val).Tendsto c) : ∃ x : D, uD.Tendsto x := by
  have hcD : c ∈ D := hD.closure_eq ▸ mem_closure_iff_exists_isNetTendsto.mpr
    ⟨uD.index, uD.rel, (uD.comp Subtype.val).toFun, uD.directed, fun i ↦ (uD.toFun i).2, hc⟩
  refine ⟨⟨c, hcD⟩, DirectedNet.tendsto_iff_netFilter_le.mpr ?_⟩
  rw [nhds_subtype_eq_comap, ← Filter.tendsto_iff_comap]
  exact DirectedNet.tendsto_iff_netFilter_le.mp hc
/-- A closed subset `D ⊆ C` of a complete subset `C : Set X` is complete in `B.restrict D`. -/
theorem isComplete_restrict_of_isClosed_subset {B : GradedBase X E} {C D : Set X}
    (hC : (B.restrict C).IsComplete) (hD : IsClosed D) (hDC : D ⊆ C) :
    (B.restrict D).IsComplete := fun uD huD ↦ by
  obtain ⟨c, hc⟩ := hC (uD.comp fun x ↦ ⟨x.1, hDC x.2⟩)
    (by rw [restrict_isCauchy_iff]; exact (restrict_isCauchy_iff uD).mp huD)
  exact tendsto_subtype_of_isClosed hD uD
    (show (uD.comp Subtype.val).Tendsto (c : X) from hc.comp continuous_subtype_val)
/-- A closed subset of a complete graded base space is complete (`\label{BasicResRmk}` (5)). -/
theorem IsComplete.isComplete_restrict_of_isClosed {B : GradedBase X E} (hB : B.IsComplete)
    {A : Set X} (hA : IsClosed A) : (B.restrict A).IsComplete := fun uA huA ↦
  let ⟨_, hx⟩ := hB (uA.comp Subtype.val) ((restrict_isCauchy_iff uA).mp huA)
  tendsto_subtype_of_isClosed hA uA hx

/-! ### Repaired Baire's Theorem (`BaireThm`, Thm 3.14) -/

private theorem not_iUnion_eq_univ_of_baireSpace [Nonempty X] [BaireSpace X]
    (A : ℕ → Set X) (hA : ∀ n, IsNowhereDense (A n)) : (⋃ n, A n) ≠ Set.univ := by
  intro huniv
  have hcl : interior (⋃ n, closure (A n)) = ∅ :=
    interior_iUnion_of_isClosed (fun _ ↦ isClosed_closure) (fun n ↦ (hA n).closure)
  have huniv_cl : (⋃ n, closure (A n)) = Set.univ :=
    Set.eq_univ_of_univ_subset (huniv ▸ Set.iUnion_mono fun _ ↦ subset_closure)
  rw [huniv_cl, interior_univ] at hcl; exact Set.univ_nonempty.ne_empty hcl
/-- Baire's theorem, locally compact form (`\label{BaireThm}` (a)): every locally compact
`lsb`-space is a `BaireSpace`. -/
theorem IsLocallySymmetric.baireSpace_of_locallyCompactSpace [LocallyCompactSpace X]
    {B : GradedBase X E} (hB : B.IsLocallySymmetric) : BaireSpace X :=
  let _ := hB.r1Space; BaireSpace.of_t2Space_locallyCompactSpace
/-- Nonempty locally compact `lsb`-space is not a countable union of nowhere dense sets. -/
theorem IsLocallySymmetric.not_iUnion_eq_univ_of_locallyCompact [Nonempty X]
    [LocallyCompactSpace X] {B : GradedBase X E} (hB : B.IsLocallySymmetric)
    (A : ℕ → Set X) (hA : ∀ n, IsNowhereDense (A n)) : (⋃ n, A n) ≠ Set.univ :=
  let _ := hB.baireSpace_of_locallyCompactSpace; not_iUnion_eq_univ_of_baireSpace A hA

private theorem baireSpace_of_regularSpace_of_isLocallyComplete_of_countable_refinement
    [RegularSpace X] [T2Space X] {B : GradedBase X E} (hlc : B.IsLocallyComplete)
    (e : ℕ → E)
    (he : ∀ ε : E, ∃ n : ℕ, ∀ (x : X) (s₁ s₂ : Set X),
      s₁ ∈ B.cover (e n) → s₂ ∈ B.cover ε → x ∈ s₁ → x ∈ s₂ → s₁ ⊆ s₂) : BaireSpace X := by
  classical
  refine ⟨fun f hf_open hf_dense ↦ dense_iff_inter_open.mpr fun U hU_open ⟨p₀, hp₀U⟩ ↦ ?_⟩
  let P : ℕ → Set X × X → Prop := fun n p ↦ IsClosed p.1 ∧ (B.restrict p.1).IsComplete ∧
    (interior p.1).Nonempty ∧ p.2 ∈ p.1 ∧ (∃ s ∈ B.cover (e n), p.1 ⊆ s) ∧
    (n = 0 → p.1 ⊆ U) ∧ (∀ m, n = m + 1 → p.1 ⊆ f m)
  have h0 : ∃ p : Set X × X, P 0 p := by
    obtain ⟨ε₀, s₀, C₀, hs₀, hp₀s₀, hs₀C₀, hC₀⟩ := hlc p₀
    obtain ⟨t₀, ht₀, hp₀t₀⟩ := B.isCover (e 0) p₀
    obtain ⟨V₀, hV₀n, hV₀c, hV₀W⟩ := exists_mem_nhds_isClosed_subset
      (((hU_open.inter (B.isOpen_mem ε₀ s₀ hs₀)).inter (B.isOpen_mem (e 0) t₀ ht₀)).mem_nhds
        ⟨⟨hp₀U, hp₀s₀⟩, hp₀t₀⟩)
    exact ⟨(V₀, p₀), hV₀c, isComplete_restrict_of_isClosed_subset hC₀ hV₀c
        (hV₀W.trans (Set.inter_subset_left.trans (Set.inter_subset_right.trans hs₀C₀))),
      ⟨p₀, mem_interior_iff_mem_nhds.mpr hV₀n⟩, mem_of_mem_nhds hV₀n,
      ⟨t₀, ht₀, hV₀W.trans Set.inter_subset_right⟩,
      fun _ ↦ hV₀W.trans (Set.inter_subset_left.trans Set.inter_subset_left),
      fun _ h ↦ absurd h (Nat.zero_ne_add_one _)⟩
  have hstep : ∀ (n : ℕ) (p : {p : Set X × X // P n p}),
      {q : Set X × X // P (n + 1) q ∧ q.1 ⊆ p.1.1} := fun n p ↦ by
    have hex : ∃ q : Set X × X, P (n + 1) q ∧ q.1 ⊆ p.1.1 := by
      obtain ⟨x', hx'⟩ := (hf_dense n).inter_open_nonempty _ isOpen_interior p.2.2.2.1
      obtain ⟨t, ht, hx't⟩ := B.isCover (e (n + 1)) x'
      obtain ⟨V, hVn, hVc, hVW⟩ := exists_mem_nhds_isClosed_subset
        ((((hf_open n).inter isOpen_interior).inter (B.isOpen_mem (e (n + 1)) t ht)).mem_nhds
          ⟨⟨hx'.2, hx'.1⟩, hx't⟩)
      have hsub : V ⊆ p.1.1 :=
        hVW.trans (Set.inter_subset_left.trans (Set.inter_subset_right.trans interior_subset))
      refine ⟨(V, x'), ⟨hVc, isComplete_restrict_of_isClosed_subset p.2.2.1 hVc hsub,
        ⟨x', mem_interior_iff_mem_nhds.mpr hVn⟩, mem_of_mem_nhds hVn,
        ⟨t, ht, hVW.trans Set.inter_subset_right⟩, fun h ↦ absurd h (Nat.succ_ne_zero n),
        fun m hm ↦ ?_⟩, hsub⟩
      obtain rfl : n = m := Nat.succ.inj hm
      exact hVW.trans (Set.inter_subset_left.trans Set.inter_subset_left)
    exact ⟨hex.choose, hex.choose_spec⟩
  let stage : (n : ℕ) → {p : Set X × X // P n p} :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun n prev ↦ ⟨(hstep n prev).1, (hstep n prev).2.1⟩
  have hsub_le : ∀ {m n : ℕ}, m ≤ n → (stage n).1.1 ⊆ (stage m).1.1 := fun hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl | step _ ih => exact (hstep _ (stage _)).2.2.trans ih
  let u : DirectedNet X := DirectedNet.ofSeq fun n ↦ (stage n).1.2
  have hu_cauchy : B.IsCauchy u := by
    rw [isCauchy_iff_approaches_self]; intro ε O; obtain ⟨N, hN⟩ := he ε
    refine ⟨ULift.up N, fun j hj ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨ULift.up N, fun i hi ↦
      let ⟨s₁, hs₁, hCN⟩ := (stage N).2.2.2.2.2.1
      hN (u.toFun j) s₁ (O j) hs₁ (O.mem_cover j) (hCN (hsub_le hj (stage j.down).2.2.2.2.1))
        (O.mem_toFun j) (hCN (hsub_le hi (stage i.down).2.2.2.2.1))⟩⟩
  have hconv_k : ∀ k : ℕ, ∃ a ∈ (stage k).1.1, u.Tendsto a := fun k ↦ by
    let uk : DirectedNet (stage k).1.1 := DirectedNet.ofSeq fun m ↦
      ⟨u.toFun (ULift.up (m + k)), hsub_le (Nat.le_add_left k m) (stage (m + k)).2.2.2.2.1⟩
    have huk_sub : (uk.comp Subtype.val).IsSubnetOf u := DirectedNet.isSubnetOf_iff.mpr
      ⟨fun a ↦ ULift.up (a.down + k), fun _ ↦ rfl, isKelleySubnetMap_iff.mpr fun j₀ ↦
        ⟨ULift.up j₀.down, fun b hb ↦ Nat.le_trans hb (Nat.le_add_right _ k)⟩⟩
    obtain ⟨ak, hak⟩ :=
      (stage k).2.2.1 uk ((restrict_isCauchy_iff uk).mpr (hu_cauchy.subnet huk_sub))
    exact ⟨ak.1, ak.2, (hu_cauchy.tendsto_iff_exists_subnet_tendsto ak.1).mpr
      ⟨uk.comp Subtype.val, huk_sub, hak.comp continuous_subtype_val⟩⟩
  obtain ⟨a₀, ha₀_C0, ha₀_tend⟩ := hconv_k 0
  refine ⟨a₀, (stage 0).2.2.2.2.2.2.1 rfl ha₀_C0, Set.mem_iInter.mpr fun m ↦ ?_⟩
  obtain ⟨am, ham_Cm, ham_tend⟩ := hconv_k (m + 1)
  exact (stage (m + 1)).2.2.2.2.2.2.2 m rfl ((ha₀_tend.unique ham_tend) ▸ ham_Cm)

/-- Baire's theorem, locally complete form (`\label{BaireThm}` (b), repaired): a locally complete
Hausdorff `lsb`-space with countable star-refinement `e : ℕ → E` is a `BaireSpace`. -/
theorem IsLocallySymmetric.baireSpace_of_isLocallyComplete_of_countable_refinement
    [T2Space X] {B : GradedBase X E} (hB : B.IsLocallySymmetric) (hlc : B.IsLocallyComplete)
    (e : ℕ → E) (he : ∀ ε : E, ∃ n : ℕ, ∀ (x : X) (s₁ s₂ : Set X),
      s₁ ∈ B.cover (e n) → s₂ ∈ B.cover ε → x ∈ s₁ → x ∈ s₂ → s₁ ⊆ s₂) : BaireSpace X :=
  let _ := hB.regularSpace
  baireSpace_of_regularSpace_of_isLocallyComplete_of_countable_refinement hlc e he
/-- A nonempty locally complete Hausdorff `lsb`-space with countable star-refinement `e` cannot be
written as a countable union of nowhere dense sets (`\label{BaireThm}` (b)). -/
theorem IsLocallySymmetric.not_iUnion_eq_univ_of_isLocallyComplete [Nonempty X] [T2Space X]
    {B : GradedBase X E} (hB : B.IsLocallySymmetric) (hlc : B.IsLocallyComplete)
    (e : ℕ → E) (he : ∀ ε : E, ∃ n : ℕ, ∀ (x : X) (s₁ s₂ : Set X),
      s₁ ∈ B.cover (e n) → s₂ ∈ B.cover ε → x ∈ s₁ → x ∈ s₂ → s₁ ⊆ s₂)
    (A : ℕ → Set X) (hA : ∀ n, IsNowhereDense (A n)) : (⋃ n, A n) ≠ Set.univ :=
  let _ := hB.baireSpace_of_isLocallyComplete_of_countable_refinement hlc e he
  not_iUnion_eq_univ_of_baireSpace A hA
end CompactnessAndBasicResults
end GradedBase

section ConcreteInstantiations
/-- `cantorGradedBase` on `ℕ → Bool` is a partition graded base. -/
theorem isPartitionBase_cantorGradedBase : cantorGradedBase.IsPartitionBase := by
  rintro n _ _ g ⟨p₁, rfl⟩ ⟨p₂, rfl⟩ hg₁ hg₂; congr 1; funext k
  exact ((mem_cantorCylinder_iff.mp hg₁ k).symm.trans (mem_cantorCylinder_iff.mp hg₂ k))
/-- `cantorGradedBase` is symmetric (`sb`-space). -/
theorem isSymmetric_cantorGradedBase : cantorGradedBase.IsSymmetric :=
  isPartitionBase_cantorGradedBase.isSymmetric
/-- `cantorGradedBase` is Cauchy symmetric (`csb`-space). -/
theorem isCauchySymmetric_cantorGradedBase : cantorGradedBase.IsCauchySymmetric :=
  isPartitionBase_cantorGradedBase.isCauchySymmetric
/-- `cantorGradedBase` is locally symmetric (`lsb`-space). -/
theorem isLocallySymmetric_cantorGradedBase : cantorGradedBase.IsLocallySymmetric :=
  isPartitionBase_cantorGradedBase.isLocallySymmetric
/-- `cantorGradedBase` is complete. -/
theorem isComplete_cantorGradedBase : cantorGradedBase.IsComplete :=
  isLocallySymmetric_cantorGradedBase.isComplete_of_compactSpace
/-- `cantorGradedBase` is precompact. -/
theorem isPrecompact_cantorGradedBase : cantorGradedBase.IsPrecompact :=
  ((GradedBase.compactSpace_iff_isComplete_and_isPrecompact
    isLocallySymmetric_cantorGradedBase).mp inferInstance).2
/-- `cantorGradedBase` is locally complete. -/
theorem isLocallyComplete_cantorGradedBase : cantorGradedBase.IsLocallyComplete :=
  isLocallySymmetric_cantorGradedBase.isLocallyComplete_of_locallyCompactSpace
    isBasis_cantorGradedBase
/-- `ℕ → Bool` is a `BaireSpace` via countable-refinement `lsb` Baire theorem. -/
theorem baireSpace_cantor_via_refinement : BaireSpace (ℕ → Bool) :=
  isLocallySymmetric_cantorGradedBase.baireSpace_of_isLocallyComplete_of_countable_refinement
    isLocallyComplete_cantorGradedBase id fun ε ↦ ⟨ε, fun x s₁ s₂ hs₁ hs₂ hx₁ hx₂ ↦
      (isPartitionBase_cantorGradedBase ε s₁ s₂ x hs₁ hs₂ hx₁ hx₂).subset⟩
/-- `onePointNatGradedBase` on `OnePoint ℕ` is a partition graded base. -/
theorem isPartitionBase_onePointNatGradedBase : onePointNatGradedBase.IsPartitionBase := by
  intro F s₁ s₂ x hs₁ hs₂ hx₁ hx₂
  rcases hs₁ with rfl | ⟨n₁, hn₁, rfl⟩ <;> rcases hs₂ with rfl | ⟨n₂, hn₂, rfl⟩
  · rfl
  · exact absurd (Set.mem_singleton_iff.mp hx₂ ▸ ⟨n₂, hn₂, rfl⟩) hx₁
  · exact absurd (Set.mem_singleton_iff.mp hx₁ ▸ ⟨n₁, hn₁, rfl⟩) hx₂
  · rw [← Set.mem_singleton_iff.mp hx₁, ← Set.mem_singleton_iff.mp hx₂]
/-- `onePointNatGradedBase` is symmetric (`sb`-space). -/
theorem isSymmetric_onePointNatGradedBase : onePointNatGradedBase.IsSymmetric :=
  isPartitionBase_onePointNatGradedBase.isSymmetric
/-- `onePointNatGradedBase` is Cauchy symmetric (`csb`-space). -/
theorem isCauchySymmetric_onePointNatGradedBase : onePointNatGradedBase.IsCauchySymmetric :=
  isPartitionBase_onePointNatGradedBase.isCauchySymmetric
/-- `onePointNatGradedBase` is locally symmetric (`lsb`-space). -/
theorem isLocallySymmetric_onePointNatGradedBase : onePointNatGradedBase.IsLocallySymmetric :=
  isPartitionBase_onePointNatGradedBase.isLocallySymmetric
/-- `onePointNatGradedBase` is complete. -/
theorem isComplete_onePointNatGradedBase : onePointNatGradedBase.IsComplete :=
  isLocallySymmetric_onePointNatGradedBase.isComplete_of_compactSpace
/-- `onePointNatGradedBase` is precompact. -/
theorem isPrecompact_onePointNatGradedBase : onePointNatGradedBase.IsPrecompact :=
  ((GradedBase.compactSpace_iff_isComplete_and_isPrecompact
    isLocallySymmetric_onePointNatGradedBase).mp inferInstance).2
/-- `onePointNatGradedBase` is locally complete. -/
theorem isLocallyComplete_onePointNatGradedBase : onePointNatGradedBase.IsLocallyComplete :=
  isLocallySymmetric_onePointNatGradedBase.isLocallyComplete_of_locallyCompactSpace
    isBasis_onePointNatGradedBase
/-- `OnePoint ℕ` is a `BaireSpace` via countable star-refinement `e n := Finset.range n`. -/
theorem baireSpace_onePointNat_via_refinement : BaireSpace (OnePoint ℕ) :=
  isLocallySymmetric_onePointNatGradedBase.baireSpace_of_isLocallyComplete_of_countable_refinement
    isLocallyComplete_onePointNatGradedBase Finset.range fun F ↦
      ⟨F.sup Nat.succ, fun x s₁ s₂ hs₁ hs₂ hx₁ hx₂ ↦ by
        have hsub : F ⊆ Finset.range (F.sup Nat.succ) := fun m hm ↦
          Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Finset.le_sup hm))
        rcases hs₁ with rfl | ⟨n₁, hn₁, rfl⟩ <;> rcases hs₂ with rfl | ⟨n₂, hn₂, rfl⟩
        · exact fun y hy ⟨m, hm, hmy⟩ ↦ hy ⟨m, hsub hm, hmy⟩
        · exact absurd (Set.mem_singleton_iff.mp hx₂ ▸ ⟨n₂, hsub hn₂, rfl⟩) hx₁
        · exact fun y hy ⟨m, hm, hmy⟩ ↦ hx₂ ⟨m, hm, hmy.trans
            ((Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hx₁).symm)⟩
        · rw [← Set.mem_singleton_iff.mp hx₁, ← Set.mem_singleton_iff.mp hx₂]⟩
/-- `natCofiniteGradedBase` on discrete `ℕ` is a partition graded base. -/
theorem isPartitionBase_natCofiniteGradedBase : natCofiniteGradedBase.IsPartitionBase := by
  intro F s₁ s₂ x hs₁ hs₂ hx₁ hx₂
  rcases mem_natCofiniteGradedBase_cover_iff.mp hs₁ with rfl | ⟨n₁, hn₁, rfl⟩ <;>
    rcases mem_natCofiniteGradedBase_cover_iff.mp hs₂ with rfl | ⟨n₂, hn₂, rfl⟩
  · rfl
  · exact absurd (Set.mem_singleton_iff.mp hx₂ ▸ hn₂) hx₁
  · exact absurd (Set.mem_singleton_iff.mp hx₁ ▸ hn₁) hx₂
  · rw [← Set.mem_singleton_iff.mp hx₁, ← Set.mem_singleton_iff.mp hx₂]
/-- `natCofiniteGradedBase` is symmetric (`sb`-space). -/
theorem isSymmetric_natCofiniteGradedBase : natCofiniteGradedBase.IsSymmetric :=
  isPartitionBase_natCofiniteGradedBase.isSymmetric
/-- `natCofiniteGradedBase` is Cauchy symmetric (`csb`-space). -/
theorem isCauchySymmetric_natCofiniteGradedBase : natCofiniteGradedBase.IsCauchySymmetric :=
  isPartitionBase_natCofiniteGradedBase.isCauchySymmetric
/-- `natCofiniteGradedBase` is locally symmetric (`lsb`-space). -/
theorem isLocallySymmetric_natCofiniteGradedBase : natCofiniteGradedBase.IsLocallySymmetric :=
  isPartitionBase_natCofiniteGradedBase.isLocallySymmetric
private lemma natCofiniteGradedBase_isCauchy_of_eventuallyIn_compl {u : DirectedNet ℕ}
    (h : ∀ n : ℕ, u.EventuallyIn ({n} : Set ℕ)ᶜ) : natCofiniteGradedBase.IsCauchy u := by
  rw [GradedBase.isCauchy_iff_approaches_self]; intro F
  have hevF : u.EventuallyIn (F : Set ℕ)ᶜ := by
    induction F using Finset.induction with
    | empty =>
      exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨u.directed.nonempty.some, fun _ _ ↦ by simp⟩
    | @insert a F' _ ih =>
      rw [Finset.coe_insert, Set.insert_eq, Set.compl_union]; exact (h a).inter ih
  intro O; obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hevF
  refine ⟨i₀, fun j hj ↦ ?_⟩
  rcases mem_natCofiniteGradedBase_cover_iff.mp (O.mem_cover j) with hO | ⟨n, hn, hO⟩
  · rw [hO]; exact hevF
  · exact absurd ((Set.mem_singleton_iff.mp (hO ▸ O.mem_toFun j)).symm ▸ hn) (hi₀ j hj)
/-- `natCofiniteGradedBase` is precompact. -/
theorem isPrecompact_natCofiniteGradedBase : natCofiniteGradedBase.IsPrecompact := fun u ↦ by
  by_cases hfreq : ∃ n : ℕ, u.FrequentlyIn {n}
  · obtain ⟨n, hn⟩ := hfreq; obtain ⟨v, hv_sub, hv_eq⟩ :=
      DirectedNet.frequentlyIn_iff_exists_isSubnetOf.mp hn
    exact ⟨v, hv_sub, GradedBase.tendsto_isCauchy_of_isLocallySymmetric
      isLocallySymmetric_natCofiniteGradedBase (DirectedNet.tendsto_iff.mpr fun U hU ↦
        ⟨v.directed.nonempty.some, fun b _ ↦ hv_eq b ▸ mem_of_mem_nhds hU⟩)⟩
  · push Not at hfreq
    exact ⟨u, DirectedNet.IsSubnetOf.refl u, natCofiniteGradedBase_isCauchy_of_eventuallyIn_compl
      fun n ↦ by_contra fun hnot ↦
        hfreq n (by simpa using DirectedNet.not_eventuallyIn_iff.mp hnot)⟩
private lemma not_exists_tendsto_ofSeq_discrete (g : ℕ → ℕ) (hg : ∀ k, k ≤ g k) :
    ¬ ∃ a : ℕ, (DirectedNet.ofSeq g).Tendsto a := by
  rintro ⟨a, ha⟩; rw [DirectedNet.tendsto_ofSeq_iff] at ha
  have hmem : ({a} : Set ℕ) ∈ 𝓝 a := by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ha hmem)
  have h1 := hg (max N (a + 1)); have h2 : g (max N (a + 1)) = a := hN _ (le_max_left _ _); omega
/-- `natCofiniteGradedBase` is not complete (`\label{BasicResRmk}` (3)): `ofSeq id` diverges. -/
theorem not_isComplete_natCofiniteGradedBase : ¬ natCofiniteGradedBase.IsComplete := fun hcomp ↦
  not_exists_tendsto_ofSeq_discrete id (fun _ ↦ le_rfl) (hcomp _
    (natCofiniteGradedBase_isCauchy_of_eventuallyIn_compl fun n ↦
      DirectedNet.eventuallyIn_iff_forall.mpr ⟨ULift.up (n + 1), fun i hi ↦ by
        change i.down ≠ n; have hi' : i.down ≥ n + 1 := hi; omega⟩))
end ConcreteInstantiations
section ErratumWitnesses
/-- The Sierpinski topology on `Bool`, with open sets `∅`, `{true}`, and `univ`. -/
@[instance_reducible] def sierpinskiTopology : TopologicalSpace Bool :=
  TopologicalSpace.generateFrom {({true} : Set Bool)}
/-- Every open set in Sierpinski `Bool` containing `false` equals `Set.univ`. -/
theorem isOpen_sierpinski_mem_false_eq_univ (W : Set (WithTopology Bool sierpinskiTopology))
    (hW : IsOpen W)
    (hxf : WithTopology.toTopology sierpinskiTopology false ∈ W) : W = Set.univ := by
  rw [WithTopology.isOpen_iff] at hW
  have hsub : ∀ V : Set Bool, TopologicalSpace.GenerateOpen {({true} : Set Bool)} V →
      false ∈ V → Set.univ ⊆ V := fun V hV hfV ↦ by
    induction hV with
    | basic s hs => rw [Set.mem_singleton_iff] at hs; subst hs; simp at hfV
    | univ => exact Subset.rfl
    | inter _ _ _ _ ih₁ ih₂ => exact Set.subset_inter (ih₁ hfV.1) (ih₂ hfV.2)
    | sUnion _ _ ih =>
      obtain ⟨t, ht, hft⟩ := hfV; exact (ih t ht hft).trans (Set.subset_sUnion_of_mem ht)
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ hsub _ hW hxf (Set.mem_univ (WithTopology.ofTopology x))⟩
/-- Graded base on Sierpinski `Bool` with single cover `{{true}, univ}`. -/
def sierpinskiGradedBase : GradedBase (WithTopology Bool sierpinskiTopology) Unit where
  cover _ := {(WithTopology.toTopology sierpinskiTopology) '' ({true} : Set Bool), Set.univ}
  isOpen_mem _ s hs := by
    rcases hs with rfl | rfl
    · rw [WithTopology.image_toTopology]
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _)
    · exact isOpen_univ
  isCover _ _ := ⟨Set.univ, Or.inr rfl, trivial⟩
  isSubbasis := by
    refine le_antisymm ?_ (le_generateFrom fun s hs ↦ ?_)
    · intro U hU; rw [WithTopology.isOpen_iff] at hU
      let S : Set (Set (WithTopology Bool sierpinskiTopology)) :=
        ⋃ _ : Unit, {(WithTopology.toTopology sierpinskiTopology) '' ({true} : Set Bool), Set.univ}
      let _ : TopologicalSpace (WithTopology Bool sierpinskiTopology) :=
        TopologicalSpace.generateFrom S
      have hgen : ∀ V : Set Bool, TopologicalSpace.GenerateOpen {({true} : Set Bool)} V →
          IsOpen (WithTopology.ofTopology ⁻¹' V) := fun V hV ↦ by
        induction hV with
        | basic s hs =>
          rw [Set.mem_singleton_iff] at hs; subst hs; rw [WithTopology.preimage_ofTopology]
          exact @TopologicalSpace.isOpen_generateFrom_of_mem _ S _
            (Set.mem_iUnion.mpr ⟨(), Or.inl rfl⟩)
        | univ => exact isOpen_univ
        | inter _ _ _ _ ih₁ ih₂ => exact IsOpen.inter ih₁ ih₂
        | sUnion _ _ ih => rw [Set.preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ ih s hs
      exact hgen _ hU
    · obtain ⟨_, rfl | rfl⟩ := Set.mem_iUnion.mp hs
      · rw [WithTopology.image_toTopology]
        exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _)
      · exact isOpen_univ
/-- Footnote 12 counterexample: `Hausdorffization sierpinskiGradedBase` is not `T2Space`. -/
theorem not_t2Space_hausdorffization_sierpinski :
    ¬ T2Space (GradedBase.Hausdorffization sierpinskiGradedBase) := by
  rw [GradedBase.t2Space_hausdorffization_iff, r1Space_iff_inseparable_or_disjoint_nhds]
  intro hR1; let xf := WithTopology.toTopology sierpinskiTopology false
  rcases hR1 xf (WithTopology.toTopology sierpinskiTopology true) with hinsep | hdisj
  · obtain ⟨b, hb, hbf⟩ := (hinsep.mem_open_iff
      (sierpinskiGradedBase.isOpen_mem () _ (Or.inl rfl))).mpr ⟨true, rfl, rfl⟩
    have hbeq : b = false := WithTopology.toTopology_injective _ hbf; subst hbeq
    exact Bool.false_ne_true hb
  · obtain ⟨U, hUf, _, hVt, hUV⟩ := Filter.disjoint_iff.mp hdisj
    obtain ⟨O₁, hO₁U, hO₁open, hxfO₁⟩ := mem_nhds_iff.mp hUf
    exact (Set.disjoint_iff.mp hUV)
      ⟨hO₁U ((isOpen_sierpinski_mem_false_eq_univ O₁ hO₁open hxfO₁) ▸ trivial),
        mem_of_mem_nhds hVt⟩
/-- Sharpness witness for `\label{CompCsbThm}` (ii): without `B₂.IsLocallySymmetric`, a
continuous map from compact `sb`-space `OnePoint ℕ` into Sierpinski `Bool` need not be uniform. -/
theorem exists_continuous_not_isUniformMap_compact_sb :
    ∃ (f : OnePoint ℕ → WithTopology Bool sierpinskiTopology),
      Continuous f ∧ ¬ onePointNatGradedBase.IsUniformMap sierpinskiGradedBase f := by
  let f : OnePoint ℕ → WithTopology Bool sierpinskiTopology := fun x ↦
    Option.elim x (WithTopology.toTopology sierpinskiTopology false)
      (fun _ ↦ WithTopology.toTopology sierpinskiTopology true)
  refine ⟨f, continuous_def.mpr fun W hW ↦ ?_, fun hunif ↦ ?_⟩
  · by_cases hfw : WithTopology.toTopology sierpinskiTopology false ∈ W
    · rw [isOpen_sierpinski_mem_false_eq_univ W hW hfw, Set.preimage_univ]; exact isOpen_univ
    · by_cases htw : WithTopology.toTopology sierpinskiTopology true ∈ W
      · have hpre : f ⁻¹' W = {(OnePoint.infty : OnePoint ℕ)}ᶜ := by
          ext x; induction x using OnePoint.rec with
          | infty => exact iff_of_false hfw (by simp)
          | coe n => exact iff_of_true htw (OnePoint.coe_ne_infty n)
        rw [hpre]; exact isClosed_singleton.isOpen_compl
      · have hW0 : W = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
          cases hb' : WithTopology.ofTopology b with
          | false => exact hfw (hb' ▸ hb) | true => exact htw (hb' ▸ hb)
        rw [hW0, Set.preimage_empty]; exact isOpen_empty
  · let u := DirectedNet.const (OnePoint ℕ) (OnePoint.infty : OnePoint ℕ)
    let v := DirectedNet.ofSeq (fun n : ℕ ↦ (n : OnePoint ℕ))
    have hv_tend : v.Tendsto (OnePoint.infty : OnePoint ℕ) := by
      rw [DirectedNet.tendsto_ofSeq_iff]; exact OnePoint.tendsto_coe_infty.mono_left (by
        rw [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite,
          Nat.cofinite_eq_atTop])
    have huv : onePointNatGradedBase.Approaches u v := isLocallySymmetric_onePointNatGradedBase
      OnePoint.infty ((GradedBase.approaches_const_iff_tendsto _ _ _).mpr hv_tend)
    let O : GradedBase.HomogeneousSelection sierpinskiGradedBase () (v.comp f) :=
      ⟨fun _ ↦ (WithTopology.toTopology sierpinskiTopology) '' ({true} : Set Bool),
        fun _ ↦ Or.inl rfl, fun _ ↦ ⟨true, rfl, rfl⟩⟩
    obtain ⟨j₀, hj₀⟩ := (hunif huv) () O
    obtain ⟨_, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j₀ (Nat.le_refl j₀.down))
    obtain ⟨b, _, hbf⟩ := hi₀ PUnit.unit trivial
    have hbeq : b = false := WithTopology.toTopology_injective _ hbf; subst hbeq; simp_all
/-- Subbase (non-basis) `lsb`-space on discrete `ℕ` showing `\label{BasicResRmk}` (1) requires
`B.IsBasis`. -/
def natSubbaseNoBasis : GradedBase ℕ (Finset ℕ) where
  cover F := insert (F : Set ℕ)ᶜ
    ({s : Set ℕ | ∃ n ∈ F, s = {m : ℕ | ∃ k, m = 2 * k} ∪ {n}} ∪
     {s : Set ℕ | ∃ n ∈ F, s = {m : ℕ | ∃ k, m = 2 * k + 1} ∪ {n}})
  isOpen_mem _ _ _ := isOpen_discrete _
  isCover F m := if hm : m ∈ F then ⟨_, Or.inr (Or.inl ⟨m, hm, rfl⟩), Or.inr rfl⟩
    else ⟨_, Or.inl rfl, hm⟩
  isSubbasis := by
    refine le_antisymm ?_ (le_generateFrom fun _ _ ↦ isOpen_discrete _)
    intro U _; rw [show U = ⋃ n ∈ U, ({n} : Set ℕ) by ext x; simp]
    let _ := TopologicalSpace.generateFrom
      (⋃ F : Finset ℕ, insert (F : Set ℕ)ᶜ
        ({s : Set ℕ | ∃ n ∈ F, s = {m : ℕ | ∃ k, m = 2 * k} ∪ {n}} ∪
         {s : Set ℕ | ∃ n ∈ F, s = {m : ℕ | ∃ k, m = 2 * k + 1} ∪ {n}}))
    refine isOpen_biUnion fun n _ ↦ ?_
    have heq : ({n} : Set ℕ) =
        ({m : ℕ | ∃ k, m = 2 * k} ∪ {n}) ∩ ({m : ℕ | ∃ k, m = 2 * k + 1} ∪ {n}) := by
      ext m; refine ⟨fun h ↦ h ▸ ⟨Or.inr rfl, Or.inr rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
      rcases h₁ with ⟨k, hk⟩ | rfl
      · rcases h₂ with ⟨j, hj⟩ | rfl
        · omega
        · rfl
      · rfl
    rw [heq]; exact IsOpen.inter
      (TopologicalSpace.isOpen_generateFrom_of_mem
        (Set.mem_iUnion.mpr ⟨{n}, Or.inr (Or.inl ⟨n, Finset.mem_singleton_self n, rfl⟩)⟩))
      (TopologicalSpace.isOpen_generateFrom_of_mem
        (Set.mem_iUnion.mpr ⟨{n}, Or.inr (Or.inr ⟨n, Finset.mem_singleton_self n, rfl⟩)⟩))
/-- `natSubbaseNoBasis` is locally symmetric yet not locally complete. -/
theorem not_isLocallyComplete_natSubbaseNoBasis :
    natSubbaseNoBasis.IsLocallySymmetric ∧ ¬ natSubbaseNoBasis.IsLocallyComplete := by
  refine ⟨GradedBase.isLocallySymmetric_of_discreteTopology _, fun hlc ↦ ?_⟩
  obtain ⟨F, s, C, hs, _, hsC, hC_comp⟩ := hlc 0
  have hseq_cauchy : ∀ p : ℕ, p < 2 →
      natSubbaseNoBasis.IsCauchy (DirectedNet.ofSeq fun k : ℕ ↦ 2 * k + p) := fun p hp ↦ by
    rw [GradedBase.isCauchy_iff_approaches_self]; intro G O; let K := G.sup id + 1
    refine ⟨ULift.up K, fun j hj ↦
      DirectedNet.eventuallyIn_iff_forall.mpr ⟨ULift.up K, fun i hi ↦ ?_⟩⟩
    have hnot : ∀ m : ULift ℕ, m.down ≥ K → 2 * m.down + p ∉ G := fun m hm' hm ↦ by
      have hle := Finset.le_sup (f := id) hm; dsimp [id] at hle; omega
    have hti : (DirectedNet.ofSeq (fun k : ℕ ↦ 2 * k + p)).toFun i = 2 * i.down + p := rfl
    have htj : (DirectedNet.ofSeq (fun k : ℕ ↦ 2 * k + p)).toFun j = 2 * j.down + p := rfl
    have hpar : ∀ r n : ℕ, r < 2 → n ∈ G →
        (2 * j.down + p ∈ {m : ℕ | ∃ k, m = 2 * k + r} ∪ {n}) → p = r := by
      intro r n hr hnG hm; rcases hm with ⟨k, hk⟩ | hjn
      · omega
      · exact absurd (Set.mem_singleton_iff.mp hjn ▸ hnG) (hnot j hj)
    rcases O.mem_cover j with hO | (⟨n, hnG, hO⟩ | ⟨n, hnG, hO⟩)
    · rw [hO, hti]; exact hnot i hi
    · have hm : (2 * j.down + p) ∈ O j := htj ▸ O.mem_toFun j; rw [hO] at hm
      have hp0 := hpar 0 n (by omega) hnG hm
      rw [hO, hti]; exact Or.inl ⟨i.down, by rw [hp0]; omega⟩
    · have hm : (2 * j.down + p) ∈ O j := htj ▸ O.mem_toFun j; rw [hO] at hm
      have hp1 := hpar 1 n (by omega) hnG hm
      rw [hO, hti]; exact Or.inl ⟨i.down, by rw [hp1]⟩
  have hcontra : ∀ (g : ℕ → ℕ) (p : ℕ), p < 2 → (∀ k, g k = 2 * (k + (F.sup id + 1)) + p) →
      (∀ k, g k ∈ C) → False := fun g p hp hg hgC ↦ by
    let uC : DirectedNet C := DirectedNet.ofSeq fun k ↦ ⟨g k, hgC k⟩
    have hu_sub : (uC.comp Subtype.val).IsSubnetOf (DirectedNet.ofSeq fun k ↦ 2 * k + p) :=
      DirectedNet.isSubnetOf_iff.mpr ⟨fun k ↦ ULift.up (k.down + (F.sup id + 1)),
        fun k ↦ hg k.down, isKelleySubnetMap_iff.mpr fun j₀ ↦
          ⟨ULift.up j₀.down, fun b hb ↦ Nat.le_trans hb (Nat.le_add_right _ _)⟩⟩
    obtain ⟨a, ha⟩ := hC_comp uC ((GradedBase.restrict_isCauchy_iff uC).mpr
      ((hseq_cauchy p hp).subnet hu_sub))
    exact not_exists_tendsto_ofSeq_discrete g (fun k ↦ by rw [hg]; omega)
      ⟨a.1, ha.comp continuous_subtype_val⟩
  rcases hs with rfl | (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩)
  · exact hcontra _ 0 (by omega) (fun _ ↦ rfl) fun k ↦
      hsC fun hmem ↦ by have hle := Finset.le_sup (f := id) hmem; dsimp [id] at hle; omega
  · exact hcontra _ 0 (by omega) (fun _ ↦ rfl) fun k ↦ hsC (Or.inl ⟨k + (F.sup id + 1), by ring⟩)
  · exact hcontra _ 1 (by omega) (fun _ ↦ rfl) fun k ↦ hsC (Or.inl ⟨k + (F.sup id + 1), by ring⟩)
private lemma withTopology_top_eq_top (α : Type*) :
    (WithTopology.instTopologicalSpace α ⊤) = ⊤ := by
  ext U; rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_top_iff,
    TopologicalSpace.isOpen_top_iff]
  refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩; rintro (h | h)
  · left; ext x; exact ⟨fun hx ↦ (Set.eq_empty_iff_forall_notMem.mp h
      (WithTopology.ofTopology x) hx).elim, False.elim⟩
  · right; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ (h ▸ Set.mem_univ
      (WithTopology.ofTopology x) : WithTopology.ofTopology x ∈ (WithTopology.toTopology ⊤) ⁻¹' U)⟩
/-- Graded base on indiscrete `Bool`, witnessing `\label{BasicResRmk}` (4) failure without
`T2Space`. -/
def indiscreteBoolGradedBase : GradedBase (WithTopology Bool ⊤) Unit where
  cover _ := {Set.univ}
  isOpen_mem _ _ hs := hs ▸ isOpen_univ
  isCover _ _ := ⟨Set.univ, rfl, trivial⟩
  isSubbasis := by
    rw [withTopology_top_eq_top Bool]
    exact le_antisymm le_top (le_generateFrom fun _ hs ↦ by
      obtain ⟨_, rfl⟩ := Set.mem_iUnion.mp hs; exact @isOpen_univ _ ⊤)
/-- Counterexample for `\label{BasicResRmk}` (4) without `T2Space`: `{true}` in indiscrete
`Bool` is complete yet not closed. -/
theorem exists_complete_not_isClosed_indiscrete :
    indiscreteBoolGradedBase.IsLocallySymmetric ∧
      ∃ A : Set (WithTopology Bool ⊤),
        (indiscreteBoolGradedBase.restrict A).IsComplete ∧ ¬ IsClosed A := by
  have hind : IndiscreteTopology (WithTopology Bool ⊤) := ⟨withTopology_top_eq_top Bool⟩
  refine ⟨GradedBase.isLocallySymmetric_of_indiscreteTopology _,
    {WithTopology.toTopology ⊤ true}, fun u _ ↦ ?_, fun hcl ↦ ?_⟩
  · refine ⟨⟨WithTopology.toTopology ⊤ true, rfl⟩,
      DirectedNet.tendsto_iff.mpr fun U hU ↦ ⟨u.directed.nonempty.some, fun i _ ↦ ?_⟩⟩
    have heq : u.toFun i = ⟨WithTopology.toTopology ⊤ true, rfl⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp (u.toFun i).2)
    rw [heq]; exact mem_of_mem_nhds hU
  · rcases (IndiscreteTopology.isOpen_iff _).mp hcl.isOpen_compl with h_emp | huniv
    · have : WithTopology.toTopology ⊤ false ∈
          ({WithTopology.toTopology ⊤ true} : Set (WithTopology Bool ⊤))ᶜ :=
        fun h ↦ Bool.false_ne_true (WithTopology.toTopology_injective _ h)
      rw [h_emp] at this; exact this
    · exact (huniv ▸ Set.mem_univ _ : WithTopology.toTopology ⊤ true ∈
        ({WithTopology.toTopology ⊤ true} : Set (WithTopology Bool ⊤))ᶜ) rfl
private lemma rat_sq_ne_two (r : ℚ) : r * r ≠ 2 := fun hr ↦ by
  have hnum : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    rw [(div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz)).mp (Rat.num_div_den r), mul_pow, sq, hr]
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using
      congrArg Int.natAbs (by exact_mod_cast hnum : (r.num : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2)
  rcases Nat.even_or_odd r.num.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases Nat.even_or_odd r.den with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hdvd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, by omega⟩ ⟨m, by omega⟩
      rw [r.reduced] at hdvd; omega
    · have : 2 * (k * k) = 2 * (2 * (m * m) + 2 * m) + 1 := by nlinarith
      omega
  · have : 2 * (r.den * r.den) = 2 * (2 * (k * k) + 2 * k) + 1 := by nlinarith
    omega
private lemma isClopen_ratBall (x c : ℚ) (hc : 0 < c) :
    IsClopen {q : ℚ | (q - x) * (q - x) < 2 * c * c} := by
  have hcont : Continuous (fun q : ℚ ↦ (q - x) * (q - x)) :=
    (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
  refine ⟨?_, isOpen_Iio.preimage hcont⟩
  have heq : {q : ℚ | (q - x) * (q - x) < 2 * c * c} =
      {q : ℚ | (q - x) * (q - x) ≤ 2 * c * c} := by
    ext q; change (q - x) * (q - x) < 2 * c * c ↔ (q - x) * (q - x) ≤ 2 * c * c
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq' ↦
      rat_sq_ne_two ((q - x) / c) (by field_simp [hc.ne']; linarith)⟩
  rw [heq]; exact isClosed_Iic.preimage hcont
/-- Clopen partitions of `ℚ` (sharpness witness for `\label{BaireThm}`). -/
abbrev RatClopenPartition : Type :=
  {C : Set (Set ℚ) // (∀ s ∈ C, IsClopen s) ∧
    (∀ s₁ ∈ C, ∀ s₂ ∈ C, ∀ x : ℚ, x ∈ s₁ → x ∈ s₂ → s₁ = s₂) ∧ (∀ x : ℚ, ∃ s ∈ C, x ∈ s)}
/-- The partition graded base of all clopen partitions of `ℚ`. -/
def ratPartitionGradedBase : GradedBase ℚ RatClopenPartition :=
  GradedBase.ofBasis (fun C ↦ C.1) (fun C s hs ↦ (C.2.1 s hs).isOpen) (fun C x ↦ C.2.2.2 x)
    (fun x O hxO hOopen ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOopen x hxO
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by positivity)
      let c : ℚ := 1 / ((n : ℚ) + 1); have hc_pos : 0 < c := by positivity
      let S : Set ℚ := {q : ℚ | (q - x) * (q - x) < 2 * c * c}
      have hScl : IsClopen S := isClopen_ratBall x c hc_pos
      refine ⟨⟨{S, Sᶜ}, fun s hs ↦ by rcases hs with rfl | rfl; exacts [hScl, hScl.compl],
        fun s₁ hs₁ s₂ hs₂ z hz₁ hz₂ ↦ by
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hs₁ hs₂
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
            first | rfl | exact absurd hz₁ hz₂ | exact absurd hz₂ hz₁
        , fun q ↦ by by_cases hq : q ∈ S; exacts [⟨S, Or.inl rfl, hq⟩, ⟨Sᶜ, Or.inr rfl, hq⟩]⟩,
        S, Or.inl rfl, by dsimp [S]; nlinarith, fun q hq ↦ hball ?_⟩
      have hqr : ((q : ℝ) - x) ^ 2 < 2 * (c : ℝ) ^ 2 := by
        have hlt := (Rat.cast_lt (K := ℝ)).mpr hq; push_cast at hlt; linarith
      have hcr : (c : ℝ) < δ / 2 := by simpa [c] using hn
      have hcn : (0 : ℝ) < c := Rat.cast_pos.mpr hc_pos
      have hc2 : 2 * (c : ℝ) ^ 2 < δ ^ 2 := by nlinarith
      rw [Metric.mem_ball, Rat.dist_eq, ← abs_of_pos hδ]; exact sq_lt_sq.mp (hqr.trans hc2))
/-- `ratPartitionGradedBase` is a partition, symmetric, complete, locally complete topological
basis on `ℚ`, yet `ℚ` is not a `BaireSpace` (refuting `\label{BaireThm}` without countable
refinement). -/
theorem ratPartitionGradedBase_complete_not_baireSpace :
    ratPartitionGradedBase.IsBasis ∧ ratPartitionGradedBase.IsPartitionBase ∧
      ratPartitionGradedBase.IsSymmetric ∧ ratPartitionGradedBase.IsComplete ∧
      ratPartitionGradedBase.IsLocallyComplete ∧ ¬ BaireSpace ℚ := by
  classical
  have hbasis : ratPartitionGradedBase.IsBasis := GradedBase.isBasis_ofBasis _ _ _ _
  have hpart : ratPartitionGradedBase.IsPartitionBase := fun C s₁ s₂ x hs₁ hs₂ hx₁ hx₂ ↦
    C.2.2.1 s₁ hs₁ s₂ hs₂ x hx₁ hx₂
  have hcomp : ratPartitionGradedBase.IsComplete := fun u hu ↦ by
    by_contra hno; push Not at hno
    have hK : ∀ q : ℚ, ∃ K : Set ℚ, IsClopen K ∧ q ∈ K ∧ u.EventuallyIn Kᶜ := fun q ↦ by
      have hnc : ¬ IsNetClusterPt u.rel u.toFun q := fun hclust ↦ by
        obtain ⟨_, rB, y, hsub, htend⟩ :=
          (isNetClusterPt_iff_exists_kelleySubnet_tendsto u.directed).mp hclust
        exact hno q ((hu.tendsto_iff_exists_subnet_tendsto q).mpr ⟨DirectedNet.ofRel rB hsub.1 y,
          DirectedNet.isSubnetOf_iff.mpr (isKelleySubnet_iff.mp hsub).2, htend⟩)
      rw [isNetClusterPt_iff] at hnc; push Not at hnc
      obtain ⟨U, hU, i₀, hi₀⟩ := hnc; obtain ⟨V, hVU, hVopen, hqV⟩ := mem_nhds_iff.mp hU
      obtain ⟨C, K, hKC, hqK, hKV⟩ := hbasis.exists_subset_mem_cover hVopen hqV
      exact ⟨K, C.2.1 K hKC, hqK, DirectedNet.eventuallyIn_iff_forall.mpr
        ⟨i₀, fun i hi hmem ↦ hi₀ i hi (hVU (hKV hmem))⟩⟩
    choose K hK_cl hK_mem hK_ev using hK; obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
    let T : ℕ → Set ℚ := fun n ↦ K (f n) ∩ (⋃ m ∈ Finset.range n, K (f m))ᶜ
    have hT_cl : ∀ n, IsClopen (T n) := fun n ↦
      (hK_cl (f n)).inter (isClopen_biUnion_finset fun m _ ↦ hK_cl (f m)).compl
    have hT_disj : ∀ n₁ n₂ x, x ∈ T n₁ → x ∈ T n₂ → n₁ = n₂ := fun n₁ n₂ x hx₁ hx₂ ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
        [exact hx₂.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hx₁.1);
         exact hx₁.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hx₂.1)]
    have hT_cov : ∀ q : ℚ, ∃ n : ℕ, q ∈ T n := fun q ↦ by
      have hex : ∃ n : ℕ, q ∈ K (f n) := let ⟨n, hn⟩ := hf q; ⟨n, hn ▸ hK_mem q⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, fun hmem ↦ ?_⟩
      obtain ⟨m, hm, hqm⟩ := Set.mem_iUnion₂.mp hmem
      exact Nat.find_min hex (Finset.mem_range.mp hm) hqm
    let C : RatClopenPartition := ⟨Set.range T, fun _ ⟨n, hn⟩ ↦ hn ▸ hT_cl n,
      fun _ ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ x hx₁ hx₂ ↦ by subst hn₁ hn₂; rw [hT_disj n₁ n₂ x hx₁ hx₂],
      fun q ↦ let ⟨n, hn⟩ := hT_cov q; ⟨T n, ⟨n, rfl⟩, hn⟩⟩
    obtain ⟨i₀, hi₀⟩ := (GradedBase.isCauchy_iff_approaches_self.mp hu) C
      ⟨fun i ↦ T (hT_cov (u.toFun i)).choose, fun _ ↦ ⟨_, rfl⟩,
        fun i ↦ (hT_cov (u.toFun i)).choose_spec⟩
    obtain ⟨i₁, hi₁, _⟩ := u.directed.directed i₀ i₀
    obtain ⟨j, hj⟩ := DirectedNet.eventuallyIn_iff_forall.mp
      (((hi₀ i₁ hi₁).mono Set.inter_subset_left).inter (hK_ev (f (hT_cov (u.toFun i₁)).choose)))
    obtain ⟨j₁, hj₁, _⟩ := u.directed.directed j j; exact (hj j₁ hj₁).2 (hj j₁ hj₁).1
  have hlc : ratPartitionGradedBase.IsLocallyComplete := fun _ ↦
    ⟨⟨{Set.univ}, fun _ h ↦ h ▸ isClopen_univ,
      fun _ h₁ _ h₂ _ _ _ ↦ by rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂],
      fun _ ↦ ⟨Set.univ, rfl, trivial⟩⟩, Set.univ, Set.univ, rfl, trivial, Subset.rfl,
      hcomp.isComplete_restrict_of_isClosed isClosed_univ⟩
  have hnot_baire : ¬ BaireSpace ℚ := fun _ ↦
    let ⟨f, hf⟩ := exists_surjective_nat ℚ
    GradedBase.not_iUnion_eq_univ_of_baireSpace (fun n ↦ ({f n} : Set ℚ))
      (fun n ↦ by rw [IsNowhereDense, isClosed_singleton.closure_eq]
                  exact Rat.interior_compact_eq_empty isCompact_singleton)
      (Set.eq_univ_iff_forall.mpr fun q ↦ let ⟨n, hn⟩ := hf q; Set.mem_iUnion.mpr ⟨n, hn.symm⟩)
  exact ⟨hbasis, hpart, hpart.isSymmetric, hcomp, hlc, hnot_baire⟩
end ErratumWitnesses
end BaseSpace
end Papers.arxiv_2603_04627
