module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2603_04627.Approach

import Mathlib.Topology.Connected.PathConnected

/-!
# Integration in Topological Modules

Formalization of Section 6 (`IntModSec`, lines 887–932) of Earnest Akofor, *Completeness of
topological spaces: An induction-free review* (`arXiv:2603.04627v1`,
`Completeness.tex`), verified under standard Lean axioms.

## Main declarations

- **Topological rings, modules, and graded-base obstructions (`BaseSpace`)**:
  `isTopologicalRing_iff_continuousAdd_continuousMul`,
  `isTopologicalRing_iff_isTopologicalAddGroup_continuousMul`, `ProductModelRing`,
  `productModelRing_isTopologicalModule`,
  `GradedBase.not_isLocallySymmetric_of_connected_t0_nontrivial`,
  `GradedBase.not_isLocallySymmetric_realModule`, `discreteGradedBase`,
  `isPartitionBase_discreteGradedBase`, `isComplete_discreteGradedBase`, `discreteSeqCylinder`,
  `discreteSeqGradedBase`, `isPartitionBase_discreteSeqGradedBase`,
  `isSymmetric_discreteSeqGradedBase`, `isComplete_discreteSeqGradedBase`,
  `profiniteZModGradedBase`, `profiniteZMod_sb_topologicalModule`.
- **Module-valued measures and tagged partitions**: `ModuleValuedMeasure`,
  `ModuleValuedMeasure.map_union_disjoint`, `ModuleValuedMeasure.map_biUnion_finset`,
  `ModuleValuedMeasure.map_sUnion_finset`, `TaggedMeasurablePartition`,
  `TaggedMeasurablePartition.partOf`, `TaggedMeasurablePartition.refines`,
  `TaggedMeasurablePartition.partitionRefines`,
  `isDirectedRel_taggedMeasurablePartition_refines`,
  `isDirectedRel_taggedMeasurablePartition_partitionRefines`, `FinMeasSelection`,
  `isDirectedRel_finMeasSelection`.
- **Riemann sum nets, module-valued integral, and concrete witness**:
  `riemannSum`, `riemannSum_mem_span`, `riemannSumNet`, `riemannSumNetOfPartitionRefines`,
  `altRiemannSum`, `altRiemannSumNet`, `HasModuleIntegral`, `HasModuleIntegral.mem_closure_span`,
  `HasModuleIntegral.add`, `HasModuleIntegral.smul`, `hasModuleIntegral_const`,
  `hasModuleIntegral_const_one`, `unique_of_hasModuleIntegral`,
  `hasModuleIntegral_iff_isCauchy_riemannSumNet`, `existsUnique_hasModuleIntegral_iff_isCauchy`,
  `boolMeasure`, `hasModuleIntegral_bool`, `profiniteZMod2_boolMeasure_integral`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`, Section 6, lines 887–932):
  - Topological groups, rings, modules & concrete product rings (lines 889–903):
    `IsTopologicalGroup`, `IsTopologicalRing`, `IsTopologicalAddGroup`, `ContinuousSMul`,
    `isTopologicalRing_iff_isTopologicalAddGroup_continuousMul`, `ProductModelRing`,
    `productModelRing_isTopologicalModule`.
  - `$sb$-topological $R$-module` context & `$X$-valued measure` (`\label{GenMeasInt}`, lines
    905–911): `ModuleValuedMeasure` and additivity lemmas, together with `GradedBase` obstructions
    for connected `T0Space` topological `ℝ`-modules (`not_isLocallySymmetric_realModule`) and
    complete Hausdorff `IsPartitionBase` (`sb`-space) modules
    (`profiniteZMod_sb_topologicalModule`).
  - Indexed measurable partitions `\mathbb{M}_{FP}(U, \Sigma)` (lines 912–918):
    `TaggedMeasurablePartition`, `TaggedMeasurablePartition.partOf`, `refines`, `partitionRefines`,
    `isDirectedRel_taggedMeasurablePartition_refines`,
    `isDirectedRel_taggedMeasurablePartition_partitionRefines`.
  - Riemann sum net & integral (`\label{GenMeasInt}`, lines 920–928): `riemannSum`,
    `riemannSumNet`, `riemannSumNetOfPartitionRefines`, `HasModuleIntegral`,
    `riemannSum_mem_span`, `HasModuleIntegral.mem_closure_span`, `FinMeasSelection`,
    `altRiemannSumNet`.
  - Completeness/uniqueness remark (lines 930–932): `unique_of_hasModuleIntegral`,
    `hasModuleIntegral_iff_isCauchy_riemannSumNet`, `existsUnique_hasModuleIntegral_iff_isCauchy`.

## Formalization notes

- In `\label{GenMeasInt}` (lines 906, 916–918, footnote 19), the source asserts that
  `\mathbb{M}_{FP}(U, \Sigma)` is directed under `refines` with upper bound
  `(F \cup G, \mathcal{P} \cup \mathcal{Q})`. First, `\mathcal{P} \cup \mathcal{Q}` is in
  general not pairwise disjoint (`exists_taggedMeasurablePartition_union_not_pairwiseDisjoint`).
  Second, on `(Bool, \bot)` where `\Sigma = \{\emptyset, \mathrm{univ}\}`, `refines` fails to be
  directed (`not_isDirectedRel_taggedMeasurablePartition_bot_bool`). Directedness under `refines`
  is repaired when `\Sigma` separates points (`isDirectedRel_taggedMeasurablePartition_refines`),
  while dropping the tag-inclusion condition (`partitionRefines`) is unconditionally directed
  (`isDirectedRel_taggedMeasurablePartition_partitionRefines`).
- In `\label{GenMeasInt}` (lines 924–926, footnote 20), the alternative index set `I` requires
  `\mathcal{P}` to exclude `\emptyset` (so selection points `\Delta \mapsto p(\Delta) \in \Delta`
  exist), and ordering by non-disjoint subset inclusion `\mathcal{P} \subseteq \mathcal{P}'` sums
  over all nonempty measurable sets rather than a partition; on `(Bool, \top)`, `altRiemannSumNet`
  of the constant `1` converges to `\mu(\{\mathrm{false}\}) + \mu(\{\mathrm{true}\}) +
  \mu(\mathrm{univ}) = 2 \cdot \mu(\mathrm{univ})` (`tendsto_altRiemannSumNet_const_one_bool`),
  which differs from `\mu(\mathrm{univ})` (`profiniteZMod2_boolMeasure_integral`).
- In `\label{GenMeasInt}` (line 906), the phrase `$sb$-topological $R$-module (i.e., a
  topological $R$-module as a $lsb$-space)` conflates `IsSymmetric` (`sb`) with
  `IsLocallySymmetric` (`lsb`); moreover, every `T0Space` connected nontrivial space—in
  particular every `T0Space` nontrivial topological `ℝ`-module—admits no `lsb`-graded base
  (`GradedBase.not_isLocallySymmetric_realModule`), whereas discrete and profinite modules such as
  `\mathbb{N} \to \mathrm{ZMod}\, p` admit complete Hausdorff `IsPartitionBase` (`sb`-space)
  structures (`profiniteZMod_sb_topologicalModule`).
-/

@[expose] public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology
open scoped Function MeasureTheory

universe u v w

/-! ### Topological Groups, Rings, Modules, and Graded-Base Obstructions -/

namespace BaseSpace

/-- A ring equipped with a topology is a topological ring iff addition and multiplication are
continuous. -/
theorem isTopologicalRing_iff_continuousAdd_continuousMul
    (R : Type u) [Ring R] [TopologicalSpace R] :
    IsTopologicalRing R ↔ ContinuousAdd R ∧ ContinuousMul R :=
  ⟨fun h ↦ ⟨h.toContinuousAdd, h.toContinuousMul⟩,
   fun ⟨hadd, hmul⟩ ↦ (@IsTopologicalSemiring.mk R _ _ hadd hmul).toIsTopologicalRing⟩

/-- A ring equipped with a topology is a topological ring iff it is a topological additive group
with continuous multiplication. -/
theorem isTopologicalRing_iff_isTopologicalAddGroup_continuousMul
    (R : Type u) [Ring R] [TopologicalSpace R] :
    IsTopologicalRing R ↔ IsTopologicalAddGroup R ∧ ContinuousMul R :=
  ⟨fun h ↦ ⟨IsTopologicalRing.isTopologicalAddGroup, h.toContinuousMul⟩,
   fun ⟨hgrp, hmul⟩ ↦
     (@IsTopologicalSemiring.mk R _ _ hgrp.toContinuousAdd hmul).toIsTopologicalRing⟩

/-- Concrete product topological ring `(Fin m → ZMod p) × (Fin n → ℝ) × (Fin k → ℂ)`. -/
abbrev ProductModelRing (p m n k : ℕ) : Type :=
  (Fin m → ZMod p) × (Fin n → ℝ) × (Fin k → ℂ)

/-- `ProductModelRing p m n k` is a topological ring and topological module over itself, and
`Multiplicative (ProductModelRing p m n k)` is a topological group. -/
theorem productModelRing_isTopologicalModule (p m n k : ℕ) :
    IsTopologicalRing (ProductModelRing p m n k) ∧
      IsTopologicalAddGroup (ProductModelRing p m n k) ∧
      ContinuousSMul (ProductModelRing p m n k) (ProductModelRing p m n k) ∧
      IsTopologicalGroup (Multiplicative (ProductModelRing p m n k)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

namespace GradedBase

/-- Every `T0Space` connected nontrivial topological space admits no locally symmetric graded
base (`lsb`-space), because every cover member of an `lsb`-space is clopen. -/
theorem not_isLocallySymmetric_of_connected_t0_nontrivial
    {X : Type u} {E : Type v} [TopologicalSpace X]
    [ConnectedSpace X] [T0Space X] [Nontrivial X] (B : GradedBase X E) :
    ¬ B.IsLocallySymmetric := by
  intro hB
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hinsep : ¬ Inseparable x y := fun h ↦ hxy (inseparable_iff_eq.mp h)
  have hpe : ¬ B.PointEquiv x y := fun h ↦ hinsep ((pointEquiv_iff_inseparable B x y).mp h)
  rw [pointEquiv_iff_forall_mem] at hpe
  push Not at hpe
  obtain ⟨ε, s, hs, hdiff⟩ := hpe
  rcases isClopen_iff.mp (hB.isClopen_of_mem_cover hs) with rfl | rfl
  · simp at hdiff
  · simp at hdiff

/-- Every `T0Space` nontrivial topological `ℝ`-module admits no locally symmetric graded base,
since scalar multiplication by `ℝ` makes it path-connected. -/
theorem not_isLocallySymmetric_realModule
    {X : Type u} {E : Type v} [AddCommGroup X] [TopologicalSpace X]
    [Module ℝ X] [ContinuousSMul ℝ X] [T0Space X] [Nontrivial X]
    (B : GradedBase X E) : ¬ B.IsLocallySymmetric := by
  have hpc : PathConnectedSpace X := by
    refine ⟨⟨0⟩, fun x y ↦ ?_⟩
    have h0x : Joined (0 : X) x :=
      ⟨{ toFun := fun t ↦ (t : ℝ) • x
         continuous_toFun := continuous_subtype_val.smul continuous_const
         source' := by simp
         target' := by simp }⟩
    have h0y : Joined (0 : X) y :=
      ⟨{ toFun := fun t ↦ (t : ℝ) • y
         continuous_toFun := continuous_subtype_val.smul continuous_const
         source' := by simp
         target' := by simp }⟩
    exact h0x.symm.trans h0y
  have hconn : ConnectedSpace X := PathConnectedSpace.connectedSpace
  exact B.not_isLocallySymmetric_of_connected_t0_nontrivial

end GradedBase

section DiscreteAndProfiniteModels

/-- Canonical partition graded base on any discrete space `X` via singleton covers. -/
def discreteGradedBase (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    GradedBase X Unit :=
  GradedBase.ofBasis
    (fun _ ↦ Set.range (fun x : X ↦ ({x} : Set X)))
    (fun _ _ _ ↦ isOpen_discrete _)
    (fun _ x ↦ ⟨{x}, ⟨x, rfl⟩, rfl⟩)
    (fun x _ hxO _ ↦ ⟨(), {x}, ⟨x, rfl⟩, rfl, Set.singleton_subset_iff.mpr hxO⟩)

/-- `discreteGradedBase X` is a topological basis for `X`. -/
theorem isBasis_discreteGradedBase (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (discreteGradedBase X).IsBasis :=
  GradedBase.isBasis_ofBasis _ _ _ _

/-- `discreteGradedBase X` is a partition graded base (hence symmetric `sb`-space). -/
theorem isPartitionBase_discreteGradedBase (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (discreteGradedBase X).IsPartitionBase := by
  rintro _ _ _ z ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hx₁ hx₂
  dsimp only at hx₁ hx₂
  congr 1
  exact (Set.mem_singleton_iff.mp hx₁).symm.trans (Set.mem_singleton_iff.mp hx₂)

/-- `discreteGradedBase X` is complete. -/
theorem isComplete_discreteGradedBase (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    (discreteGradedBase X).IsComplete :=
  GradedBase.isComplete_of_discreteTopology_of_exists_singleton_mem_cover
    ⟨(), fun x ↦ ⟨x, rfl⟩⟩

/-- Cylinder set of length `n` in the sequence space `ℕ → A` determined by `g : Fin n → A`. -/
def discreteSeqCylinder {A : Type u} (n : ℕ) (g : Fin n → A) : Set (ℕ → A) :=
  {x : ℕ → A | ∀ k : Fin n, x k = g k}

@[simp, grind =]
theorem mem_discreteSeqCylinder_iff {A : Type u} {n : ℕ} {g : Fin n → A} {x : ℕ → A} :
    x ∈ discreteSeqCylinder n g ↔ ∀ k : Fin n, x k = g k :=
  Iff.rfl

/-- Every cylinder set `discreteSeqCylinder n g` is clopen when `A` is discrete. -/
theorem isClopen_discreteSeqCylinder {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    (n : ℕ) (g : Fin n → A) : IsClopen (discreteSeqCylinder n g) := by
  have heq : discreteSeqCylinder n g = ⋂ k : Fin n, (fun x : ℕ → A ↦ x k) ⁻¹' {g k} := by
    ext x
    simp [discreteSeqCylinder]
  rw [heq]
  exact isClopen_iInter_of_finite fun k ↦
    ⟨(isClosed_discrete {g k}).preimage (continuous_apply (k : ℕ)),
     (isOpen_discrete {g k}).preimage (continuous_apply (k : ℕ))⟩

/-- Graded base on `ℕ → A` for discrete `A`, graded by `ℕ` via finite-prefix cylinder sets. -/
def discreteSeqGradedBase (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    GradedBase (ℕ → A) ℕ :=
  GradedBase.ofBasis
    (fun n ↦ Set.range (discreteSeqCylinder n))
    (fun n _ ⟨g, hg⟩ ↦ hg ▸ (isClopen_discreteSeqCylinder n g).isOpen)
    (fun n x ↦ ⟨discreteSeqCylinder n (fun k : Fin n ↦ x k), ⟨_, rfl⟩, fun _ ↦ rfl⟩)
    (fun x O hxO hOopen ↦ by
      classical
      obtain ⟨I, _, hu, hI⟩ := isOpen_pi_iff.mp hOopen x hxO
      let n : ℕ := I.sup Nat.succ
      refine ⟨n, discreteSeqCylinder n (fun k : Fin n ↦ x k), ⟨_, rfl⟩, fun _ ↦ rfl,
        fun y hy ↦ hI fun i hiI ↦ ?_⟩
      have hEq : y i = x i := hy ⟨i, Finset.le_sup (f := Nat.succ) hiI⟩
      rw [hEq]
      exact (hu i hiI).2)

@[simp]
theorem mem_discreteSeqGradedBase_cover_iff {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] {n : ℕ} {s : Set (ℕ → A)} :
    s ∈ (discreteSeqGradedBase A).cover n ↔ ∃ g : Fin n → A, discreteSeqCylinder n g = s :=
  Iff.rfl

/-- `discreteSeqGradedBase A` is a topological basis for `ℕ → A`. -/
theorem isBasis_discreteSeqGradedBase (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    (discreteSeqGradedBase A).IsBasis :=
  GradedBase.isBasis_ofBasis _ _ _ _

/-- `discreteSeqGradedBase A` is a partition graded base (`IsPartitionBase`). -/
theorem isPartitionBase_discreteSeqGradedBase
    (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    (discreteSeqGradedBase A).IsPartitionBase := by
  rintro n _ _ x ⟨g₁, rfl⟩ ⟨g₂, rfl⟩ hx₁ hx₂
  congr 1
  funext k
  exact (mem_discreteSeqCylinder_iff.mp hx₁ k).symm.trans (mem_discreteSeqCylinder_iff.mp hx₂ k)

/-- `discreteSeqGradedBase A` is symmetric (`sb`-space). -/
theorem isSymmetric_discreteSeqGradedBase
    (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    (discreteSeqGradedBase A).IsSymmetric :=
  (isPartitionBase_discreteSeqGradedBase A).isSymmetric

/-- `discreteSeqGradedBase A` is locally symmetric (`lsb`-space). -/
theorem isLocallySymmetric_discreteSeqGradedBase
    (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    (discreteSeqGradedBase A).IsLocallySymmetric :=
  (isPartitionBase_discreteSeqGradedBase A).isLocallySymmetric

/-- `discreteSeqGradedBase A` is complete for any discrete space `A`. -/
theorem isComplete_discreteSeqGradedBase
    (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    (discreteSeqGradedBase A).IsComplete := by
  intro u hu
  rw [GradedBase.isCauchy_iff_approaches_self] at hu
  have hstab : ∀ k : ℕ, ∃ (a : A) (i₀ : u.index), ∀ i : u.index, u.rel i i₀ → u.toFun i k = a := by
    intro k
    let O : GradedBase.HomogeneousSelection (discreteSeqGradedBase A) (k + 1) u :=
      ⟨fun j ↦ discreteSeqCylinder (k + 1) (fun m : Fin (k + 1) ↦ u.toFun j m),
       fun j ↦ ⟨_, rfl⟩,
       fun j _ ↦ rfl⟩
    obtain ⟨j₀, hj₀⟩ := hu (k + 1) O
    obtain ⟨j₁, hj₁, _⟩ := u.directed.directed j₀ j₀
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j₁ hj₁)
    refine ⟨u.toFun j₁ k, i₀, fun i hi ↦ ?_⟩
    exact (hi₀ i hi) ⟨k, Nat.lt_succ_self k⟩
  choose x hx using hstab
  refine ⟨x, DirectedNet.tendsto_iff_netFilter_le.mpr ?_⟩
  rw [nhds_pi, Filter.le_pi]
  intro k
  obtain ⟨i₀, hi₀⟩ := hx k
  intro U hU
  exact DirectedNet.mem_netFilter_iff.mpr
    ⟨i₀, fun i hi ↦ by change u.toFun i k ∈ U; rw [hi₀ i hi]; exact mem_of_mem_nhds hU⟩

/-- Cylinder partition graded base on the profinite `(ZMod p)`-module `ℕ → ZMod p`. -/
def profiniteZModGradedBase (p : ℕ) : GradedBase (ℕ → ZMod p) ℕ :=
  discreteSeqGradedBase (ZMod p)

/-- `ℕ → ZMod p` with `profiniteZModGradedBase p` is a complete Hausdorff `IsPartitionBase`
(`sb`-space) topological `(ZMod p)`-module. -/
theorem profiniteZMod_sb_topologicalModule (p : ℕ) :
    (profiniteZModGradedBase p).IsPartitionBase ∧
      (profiniteZModGradedBase p).IsSymmetric ∧
      (profiniteZModGradedBase p).IsLocallySymmetric ∧
      (profiniteZModGradedBase p).IsComplete ∧
      T2Space (ℕ → ZMod p) ∧
      IsTopologicalAddGroup (ℕ → ZMod p) ∧
      ContinuousSMul (ZMod p) (ℕ → ZMod p) :=
  ⟨isPartitionBase_discreteSeqGradedBase (ZMod p),
   isSymmetric_discreteSeqGradedBase (ZMod p),
   isLocallySymmetric_discreteSeqGradedBase (ZMod p),
   isComplete_discreteSeqGradedBase (ZMod p),
   inferInstance, inferInstance, inferInstance⟩

end DiscreteAndProfiniteModels

end BaseSpace

/-! ### Module-Valued Measures and Indexed Measurable Partitions -/

section ModuleValuedMeasure

/-- An `X`-valued measure on a measurable space `(U, mU)` maps `∅` to `0` and sends countable
pairwise-disjoint measurable sequences to unconditional topological sums (`HasSum`). -/
structure ModuleValuedMeasure (U : Type u) (mU : MeasurableSpace U) (X : Type w)
    [AddCommMonoid X] [TopologicalSpace X] where
  /-- Underlying set function `Set U → X`. -/
  toFun : Set U → X
  /-- The measure of the empty set is `0`. -/
  map_empty' : toFun ∅ = 0
  /-- Countable additivity via unconditional `HasSum` for pairwise-disjoint measurable sets. -/
  hasSum_iUnion' : ∀ f : ℕ → Set U, (∀ i, MeasurableSet[mU] (f i)) →
    Pairwise (Disjoint on f) → HasSum (fun i ↦ toFun (f i)) (toFun (⋃ i, f i))

namespace ModuleValuedMeasure

variable {U : Type u} {mU : MeasurableSpace U} {X : Type w}
variable [AddCommMonoid X] [TopologicalSpace X]

instance : CoeFun (ModuleValuedMeasure U mU X) (fun _ ↦ Set U → X) :=
  ⟨ModuleValuedMeasure.toFun⟩

@[simp]
theorem coe_mk (toFun : Set U → X) (he : toFun ∅ = 0)
    (hs : ∀ f : ℕ → Set U, (∀ i, MeasurableSet[mU] (f i)) →
      Pairwise (Disjoint on f) → HasSum (fun i ↦ toFun (f i)) (toFun (⋃ i, f i)))
    (s : Set U) : ModuleValuedMeasure.mk toFun he hs s = toFun s :=
  rfl

@[ext]
theorem ext {μ₁ μ₂ : ModuleValuedMeasure U mU X} (h : ∀ s : Set U, μ₁ s = μ₂ s) :
    μ₁ = μ₂ := by
  cases μ₁
  cases μ₂
  congr 1
  exact funext h

@[simp]
theorem map_empty (μ : ModuleValuedMeasure U mU X) : μ ∅ = 0 :=
  μ.map_empty'

/-- Countable additivity of a module-valued measure `μ`. -/
theorem hasSum_iUnion (μ : ModuleValuedMeasure U mU X) {f : ℕ → Set U}
    (hf : ∀ i, MeasurableSet[mU] (f i)) (hdisj : Pairwise (Disjoint on f)) :
    HasSum (fun i ↦ μ (f i)) (μ (⋃ i, f i)) :=
  μ.hasSum_iUnion' f hf hdisj

/-- Binary finite additivity of a module-valued measure in a Hausdorff codomain. -/
theorem map_union_disjoint [T2Space X] (μ : ModuleValuedMeasure U mU X) {A B : Set U}
    (hA : MeasurableSet[mU] A) (hB : MeasurableSet[mU] B) (hdisj : Disjoint A B) :
    μ (A ∪ B) = μ A + μ B := by
  let f : ℕ → Set U
    | 0 => A
    | 1 => B
    | _ + 2 => ∅
  have hf : ∀ i, MeasurableSet[mU] (f i) := fun i ↦ by
    rcases i with _ | _ | _ <;> simp [f, hA, hB, MeasurableSet.empty]
  have hdisj_f : Pairwise (Disjoint on f) := fun i j hij ↦ by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact absurd rfl hij
    · exact hdisj
    · exact disjoint_empty _
    · exact hdisj.symm
    · exact absurd rfl hij
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
    · exact empty_disjoint _
  have hunion : (⋃ i, f i) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | _ | _, hi⟩
      exacts [Or.inl hi, Or.inr hi, absurd hi (Set.notMem_empty x)]
    · rintro (hxA | hxB)
      exacts [⟨0, hxA⟩, ⟨1, hxB⟩]
  have hsum1 : HasSum (fun i ↦ μ (f i)) (μ (A ∪ B)) := by
    simpa only [hunion] using μ.hasSum_iUnion hf hdisj_f
  have hsum2 : HasSum (fun i ↦ μ (f i)) (μ A + μ B) := by
    have hfin : HasSum (fun i ↦ μ (f i)) (∑ i ∈ ({0, 1} : Finset ℕ), μ (f i)) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        rcases i with _ | _ | _
        · exact absurd (by simp) hi
        · exact absurd (by simp) hi
        · simp [f]
    simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), f] using hfin
  exact hsum1.unique hsum2

/-- Finite additivity over a `Finset`-indexed pairwise-disjoint measurable family. -/
theorem map_biUnion_finset [T2Space X] {ι : Type*} (μ : ModuleValuedMeasure U mU X)
    (s : Finset ι) {g : ι → Set U} (hg : ∀ i ∈ s, MeasurableSet[mU] (g i))
    (hdisj : (s : Set ι).PairwiseDisjoint g) :
    μ (⋃ i ∈ s, g i) = ∑ i ∈ s, μ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    have hga : MeasurableSet[mU] (g a) := hg a (Finset.mem_insert_self a s')
    have hgs : MeasurableSet[mU] (⋃ i ∈ s', g i) :=
      s'.measurableSet_biUnion fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hda : Disjoint (g a) (⋃ i ∈ s', g i) :=
      Set.disjoint_left.mpr fun x hxa hxU ↦ by
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxU
        exact (Set.disjoint_left.mp (hdisj (Finset.mem_insert_self a s')
          (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi))) hxa hxi
    rw [Finset.set_biUnion_insert, μ.map_union_disjoint hga hgs hda,
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s'))),
      Finset.sum_insert ha]

/-- Finite additivity over a `Finset` of pairwise-disjoint measurable sets. -/
theorem map_sUnion_finset [T2Space X] (μ : ModuleValuedMeasure U mU X) (P : Finset (Set U))
    (hPm : ∀ A ∈ P, MeasurableSet[mU] A) (hdisj : (P : Set (Set U)).PairwiseDisjoint id) :
    μ (⋃₀ (P : Set (Set U))) = ∑ A ∈ P, μ A := by
  rw [Set.sUnion_eq_biUnion]
  exact μ.map_biUnion_finset P (fun A hA ↦ hPm A hA) hdisj

end ModuleValuedMeasure

end ModuleValuedMeasure

section TaggedPartitions

/-- A `mU`-measurable indexed finite partition `(F, \mathcal{P})` of `U`
(`\mathbb{M}_{FP}(U, \Sigma)`). -/
@[ext]
structure TaggedMeasurablePartition {U : Type u} (mU : MeasurableSpace U) where
  /-- The finite collection of parts of the partition. -/
  parts : Finset (Set U)
  /-- Each part is `mU`-measurable. -/
  measurable_mem : ∀ P ∈ parts, MeasurableSet[mU] P
  /-- Each part is nonempty. -/
  nonempty_mem : ∀ P ∈ parts, P.Nonempty
  /-- Distinct parts are pairwise disjoint. -/
  pairwiseDisjoint : (parts : Set (Set U)).PairwiseDisjoint id
  /-- The parts cover `Set.univ`. -/
  sUnion_eq : ⋃₀ (parts : Set (Set U)) = Set.univ
  /-- The finite set of tags indexing the parts. -/
  tags : Finset U
  /-- Each part contains a unique tag from `tags`. -/
  tag_unique : ∀ P ∈ parts, ∃! t, t ∈ tags ∧ t ∈ P
  /-- Each tag belongs to at least one part in `parts`. -/
  tags_in_sUnion : ∀ t ∈ tags, ∃ P ∈ parts, t ∈ P

namespace TaggedMeasurablePartition

variable {U : Type u} {mU : MeasurableSpace U}

instance : Nonempty (TaggedMeasurablePartition mU) := by
  by_cases hU : Nonempty U
  · obtain ⟨x₀⟩ := hU
    exact ⟨⟨{Set.univ}, by simp [MeasurableSet.univ],
      fun P hP ↦ by rw [Finset.mem_singleton.mp hP]; exact ⟨x₀, Set.mem_univ x₀⟩,
      by simp, by simp, {x₀}, fun P hP ↦ by
        rw [Finset.mem_singleton] at hP; subst hP
        exact ⟨x₀, ⟨Finset.mem_singleton_self x₀, Set.mem_univ x₀⟩,
          fun y hy ↦ Finset.mem_singleton.mp hy.1⟩,
      fun t _ ↦ ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ t⟩⟩⟩
  · have hE : IsEmpty U := not_nonempty_iff.mp hU
    exact ⟨⟨∅, by simp, by simp, by simp,
      by rw [Finset.coe_empty, Set.sUnion_empty, Set.univ_eq_empty_iff.mpr hE],
      ∅, by simp, by simp⟩⟩

/-- The unique part `P ∈ p.parts` containing `t : U`. -/
noncomputable def partOf (p : TaggedMeasurablePartition mU) (t : U) : Set U :=
  (Set.mem_sUnion.mp (p.sUnion_eq ▸ Set.mem_univ t)).choose

/-- For every `t : U`, `p.partOf t` belongs to `p.parts`. -/
theorem partOf_mem_parts (p : TaggedMeasurablePartition mU) (t : U) : p.partOf t ∈ p.parts :=
  (Set.mem_sUnion.mp (p.sUnion_eq ▸ Set.mem_univ t)).choose_spec.1

/-- For every `t : U`, `t` belongs to `p.partOf t`. -/
theorem mem_partOf (p : TaggedMeasurablePartition mU) (t : U) : t ∈ p.partOf t :=
  (Set.mem_sUnion.mp (p.sUnion_eq ▸ Set.mem_univ t)).choose_spec.2

/-- Any part `P ∈ p.parts` containing `t` equals `p.partOf t`. -/
theorem partOf_eq_of_mem {p : TaggedMeasurablePartition mU} {t : U} {P : Set U}
    (hP : P ∈ p.parts) (ht : t ∈ P) : p.partOf t = P :=
  p.pairwiseDisjoint.eq (p.partOf_mem_parts t) hP
    (Set.not_disjoint_iff.mpr ⟨t, p.mem_partOf t, ht⟩)

/-- Characterization of `p.partOf t = P` as `P ∈ p.parts ∧ t ∈ P`. -/
theorem partOf_spec (p : TaggedMeasurablePartition mU) (t : U) (P : Set U) :
    p.partOf t = P ↔ P ∈ p.parts ∧ t ∈ P :=
  ⟨fun h ↦ h ▸ ⟨p.partOf_mem_parts t, p.mem_partOf t⟩, fun ⟨hP, ht⟩ ↦ p.partOf_eq_of_mem hP ht⟩

/-- Every part `p.partOf t` is `mU`-measurable. -/
theorem partOf_measurable (p : TaggedMeasurablePartition mU) (t : U) :
    MeasurableSet[mU] (p.partOf t) :=
  p.measurable_mem _ (p.partOf_mem_parts t)

/-- The map `t ↦ p.partOf t` is injective on `p.tags`. -/
theorem partOf_injOn (p : TaggedMeasurablePartition mU) : (p.tags : Set U).InjOn p.partOf := by
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨_, _, huniq⟩ := p.tag_unique (p.partOf t₂) (p.partOf_mem_parts t₂)
  have h1 : t₁ ∈ p.tags ∧ t₁ ∈ p.partOf t₂ := ⟨ht₁, heq ▸ p.mem_partOf t₁⟩
  have h2 : t₂ ∈ p.tags ∧ t₂ ∈ p.partOf t₂ := ⟨ht₂, p.mem_partOf t₂⟩
  exact (huniq t₁ h1).trans (huniq t₂ h2).symm

/-- The image of `p.tags` under `p.partOf` equals `p.parts`. -/
theorem image_partOf_tags (p : TaggedMeasurablePartition mU) :
    p.tags.image p.partOf = p.parts := by
  classical
  ext P
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact p.partOf_mem_parts t
  · intro hP
    obtain ⟨t, ⟨ht_tag, ht_P⟩, _⟩ := p.tag_unique P hP
    exact ⟨t, ht_tag, p.partOf_eq_of_mem hP ht_P⟩

/-- For `t ∈ p.tags`, `p.partOf t` meets `p.tags` exclusively at `t`. -/
theorem partOf_inter_tags {p : TaggedMeasurablePartition mU} {t : U} (ht : t ∈ p.tags) :
    (p.tags : Set U) ∩ p.partOf t = {t} := by
  ext s
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs_tag, hs_part⟩
    obtain ⟨_, _, huniq⟩ := p.tag_unique (p.partOf t) (p.partOf_mem_parts t)
    exact (huniq s ⟨hs_tag, hs_part⟩).trans (huniq t ⟨ht, p.mem_partOf t⟩).symm
  · intro hst
    subst hst
    exact ⟨ht, p.mem_partOf s⟩

/-- Distinct tags in `p.tags` yield disjoint parts. -/
theorem disjoint_partOf_of_ne {p : TaggedMeasurablePartition mU} {t₁ t₂ : U}
    (ht₁ : t₁ ∈ p.tags) (ht₂ : t₂ ∈ p.tags) (hne : t₁ ≠ t₂) :
    Disjoint (p.partOf t₁) (p.partOf t₂) :=
  p.pairwiseDisjoint (p.partOf_mem_parts t₁) (p.partOf_mem_parts t₂)
    fun heq ↦ hne (p.partOf_injOn ht₁ ht₂ heq)

/-- `p.refines q` (`(F, \mathcal{P}) \le (F', \mathcal{P}')`) holds when `p.tags ⊆ q.tags` and
every part of `q` is contained in a part of `p`. -/
def refines (p q : TaggedMeasurablePartition mU) : Prop :=
  p.tags ⊆ q.tags ∧ ∀ Q ∈ q.parts, ∃ P ∈ p.parts, Q ⊆ P

theorem refines_def (p q : TaggedMeasurablePartition mU) :
    p.refines q ↔ p.tags ⊆ q.tags ∧ ∀ Q ∈ q.parts, ∃ P ∈ p.parts, Q ⊆ P :=
  Iff.rfl

/-- Reflexivity of `refines`. -/
theorem refines_refl (p : TaggedMeasurablePartition mU) : p.refines p :=
  ⟨Subset.rfl, fun P hP ↦ ⟨P, hP, Subset.rfl⟩⟩

/-- Transitivity of `refines`. -/
theorem refines_trans {p q r : TaggedMeasurablePartition mU}
    (hpq : p.refines q) (hqr : q.refines r) : p.refines r :=
  ⟨hpq.1.trans hqr.1, fun R hR ↦
    let ⟨Q, hQ, hRQ⟩ := hqr.2 R hR
    let ⟨P, hP, hQP⟩ := hpq.2 Q hQ
    ⟨P, hP, hRQ.trans hQP⟩⟩

/-- Partition-only refinement `p.partitionRefines q`: every part of `q` is contained in a part of
`p` (without requiring `p.tags ⊆ q.tags`). -/
def partitionRefines (p q : TaggedMeasurablePartition mU) : Prop :=
  ∀ Q ∈ q.parts, ∃ P ∈ p.parts, Q ⊆ P

theorem partitionRefines_def (p q : TaggedMeasurablePartition mU) :
    p.partitionRefines q ↔ ∀ Q ∈ q.parts, ∃ P ∈ p.parts, Q ⊆ P :=
  Iff.rfl

/-- Reflexivity of `partitionRefines`. -/
theorem partitionRefines_refl (p : TaggedMeasurablePartition mU) : p.partitionRefines p :=
  fun P hP ↦ ⟨P, hP, Subset.rfl⟩

/-- Transitivity of `partitionRefines`. -/
theorem partitionRefines_trans {p q r : TaggedMeasurablePartition mU}
    (hpq : p.partitionRefines q) (hqr : q.partitionRefines r) : p.partitionRefines r :=
  fun R hR ↦
    let ⟨Q, hQ, hRQ⟩ := hqr R hR
    let ⟨P, hP, hQP⟩ := hpq Q hQ
    ⟨P, hP, hRQ.trans hQP⟩

/-- Full refinement `refines` implies partition-only refinement `partitionRefines`. -/
theorem refines.partitionRefines {p q : TaggedMeasurablePartition mU} (h : p.refines q) :
    p.partitionRefines q :=
  h.2

end TaggedMeasurablePartition

private noncomputable def boolUnivPartition (mB : MeasurableSpace Bool) (b : Bool) :
    TaggedMeasurablePartition mB where
  parts := {Set.univ}
  measurable_mem P hP := by rw [Finset.mem_singleton.mp hP]; exact MeasurableSet.univ
  nonempty_mem P hP := by rw [Finset.mem_singleton.mp hP]; exact Set.univ_nonempty
  pairwiseDisjoint := by simp
  sUnion_eq := by simp
  tags := {b}
  tag_unique P hP := by
    rw [Finset.mem_singleton.mp hP]
    exact ⟨b, ⟨Finset.mem_singleton_self b, Set.mem_univ b⟩,
      fun y hy ↦ Finset.mem_singleton.mp hy.1⟩
  tags_in_sUnion t _ := ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ t⟩

private noncomputable def boolPairPartition :
    TaggedMeasurablePartition (⊤ : MeasurableSpace Bool) where
  parts := {({false} : Set Bool), ({true} : Set Bool)}
  measurable_mem _ _ := MeasurableSpace.measurableSet_top
  nonempty_mem P hP := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> simp
  pairwiseDisjoint := by
    intro A hA B hB hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · exact Set.disjoint_singleton.mpr (by decide)
    · exact Set.disjoint_singleton.mpr (by decide)
    · exact absurd rfl hne
  sUnion_eq := by ext b; cases b <;> simp
  tags := {false, true}
  tag_unique P hP := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact ⟨false, ⟨by simp, rfl⟩, fun y hy ↦ hy.2⟩
    · exact ⟨true, ⟨by simp, rfl⟩, fun y hy ↦ hy.2⟩
  tags_in_sUnion t _ := by
    cases t
    · exact ⟨{false}, by simp, rfl⟩
    · exact ⟨{true}, by simp, rfl⟩

/-- Footnote 19 counterexample (1): on `(Bool, \bot)`, `refines` fails to be Moore--Smith directed
because `{Set.univ}` cannot contain two distinct tags. -/
theorem not_isDirectedRel_taggedMeasurablePartition_bot_bool :
    ¬ IsDirectedRel
      (fun q p : TaggedMeasurablePartition (⊥ : MeasurableSpace Bool) ↦ p.refines q) := by
  intro hdir
  obtain ⟨r, hfr, htr⟩ := hdir.directed (boolUnivPartition ⊥ false) (boolUnivPartition ⊥ true)
  have hmem_univ : (Set.univ : Set Bool) ∈ r.parts := by
    have huniv : false ∈ ⋃₀ (r.parts : Set (Set Bool)) := r.sUnion_eq ▸ Set.mem_univ false
    obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.mp huniv
    rcases MeasurableSpace.measurableSet_bot_iff.mp (r.measurable_mem R hR) with rfl | rfl
    · exact absurd hxR (Set.notMem_empty false)
    · exact hR
  obtain ⟨t, _, huniq⟩ := r.tag_unique Set.univ hmem_univ
  have hf_eq : false = t := huniq false ⟨hfr.1 (Finset.mem_singleton_self false), Set.mem_univ _⟩
  have ht_eq : true = t := huniq true ⟨htr.1 (Finset.mem_singleton_self true), Set.mem_univ _⟩
  exact Bool.false_ne_true (hf_eq.trans ht_eq.symm)

/-- Footnote 19 counterexample (2): even on `(Bool, \top)`, the union `p.parts ∪ q.parts` of two
tagged measurable partitions need not be pairwise disjoint. -/
theorem exists_taggedMeasurablePartition_union_not_pairwiseDisjoint :
    ∃ p q : TaggedMeasurablePartition (⊤ : MeasurableSpace Bool),
      ¬ ((p.parts ∪ q.parts : Finset (Set Bool)) : Set (Set Bool)).PairwiseDisjoint id := by
  refine ⟨boolUnivPartition ⊤ false, boolPairPartition, fun hdisj ↦ ?_⟩
  have h1 : (Set.univ : Set Bool) ∈
      (((boolUnivPartition ⊤ false).parts ∪ boolPairPartition.parts :
        Finset (Set Bool)) : Set (Set Bool)) := by simp [boolUnivPartition]
  have h2 : ({false} : Set Bool) ∈
      (((boolUnivPartition ⊤ false).parts ∪ boolPairPartition.parts :
        Finset (Set Bool)) : Set (Set Bool)) := by simp [boolPairPartition]
  have hne : (Set.univ : Set Bool) ≠ ({false} : Set Bool) := by
    intro heq
    have : true ∈ ({false} : Set Bool) := heq ▸ Set.mem_univ true
    simp at this
  exact (Set.disjoint_iff.mp (hdisj h1 h2 hne)) ⟨Set.mem_univ false, rfl⟩

private def IsMeasPartition {U : Type u} (mU : MeasurableSpace U) (parts : Finset (Set U)) : Prop :=
  (∀ P ∈ parts, MeasurableSet[mU] P) ∧
    (∀ P ∈ parts, P.Nonempty) ∧
    (parts : Set (Set U)).PairwiseDisjoint id ∧
    ⋃₀ (parts : Set (Set U)) = Set.univ

private noncomputable def commonRefinementParts {U : Type u} {mU : MeasurableSpace U}
    (p q : TaggedMeasurablePartition mU) : Finset (Set U) :=
  let _ := Classical.propDecidable
  ((p.parts ×ˢ q.parts).image fun PQ ↦ PQ.1 ∩ PQ.2).filter Set.Nonempty

private lemma mem_commonRefinementParts_iff {U : Type u} {mU : MeasurableSpace U}
    {p q : TaggedMeasurablePartition mU} {S : Set U} :
    S ∈ commonRefinementParts p q ↔
      ∃ P ∈ p.parts, ∃ Q ∈ q.parts, S = P ∩ Q ∧ S.Nonempty := by
  classical
  simp only [commonRefinementParts, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩, hne⟩
    exact ⟨P, hP, Q, hQ, rfl, hne⟩
  · rintro ⟨P, hP, Q, hQ, rfl, hne⟩
    exact ⟨⟨(P, Q), ⟨hP, hQ⟩, rfl⟩, hne⟩

private lemma isMeasPartition_commonRefinementParts {U : Type u} {mU : MeasurableSpace U}
    (p q : TaggedMeasurablePartition mU) : IsMeasPartition mU (commonRefinementParts p q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨P, hP, Q, hQ, rfl, _⟩ := mem_commonRefinementParts_iff.mp hS
    exact (p.measurable_mem P hP).inter (q.measurable_mem Q hQ)
  · intro S hS
    obtain ⟨_, _, _, _, _, hne⟩ := mem_commonRefinementParts_iff.mp hS
    exact hne
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨P₁, hP₁, Q₁, hQ₁, rfl, _⟩ := mem_commonRefinementParts_iff.mp hS₁
    obtain ⟨P₂, hP₂, Q₂, hQ₂, rfl, _⟩ := mem_commonRefinementParts_iff.mp hS₂
    by_cases hP : P₁ = P₂
    · subst hP
      have hQ : Q₁ ≠ Q₂ := fun heq ↦ hne (heq ▸ rfl)
      exact (q.pairwiseDisjoint hQ₁ hQ₂ hQ).mono Set.inter_subset_right Set.inter_subset_right
    · exact (p.pairwiseDisjoint hP₁ hP₂ hP).mono Set.inter_subset_left Set.inter_subset_left
  · ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    refine ⟨p.partOf x ∩ q.partOf x, mem_commonRefinementParts_iff.mpr
      ⟨p.partOf x, p.partOf_mem_parts x, q.partOf x, q.partOf_mem_parts x, rfl,
        ⟨x, p.mem_partOf x, q.mem_partOf x⟩⟩,
      ⟨p.mem_partOf x, q.mem_partOf x⟩⟩

private lemma exists_refinement_subsingleton_tags {U : Type u} {mU : MeasurableSpace U}
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    (parts₀ : Finset (Set U)) (hparts₀ : IsMeasPartition mU parts₀) (T : Finset U) :
    ∃ parts : Finset (Set U),
      IsMeasPartition mU parts ∧
        (∀ R ∈ parts, ∃ P ∈ parts₀, R ⊆ P) ∧
        (∀ R ∈ parts, ((T : Set U) ∩ R).Subsingleton) := by
  classical
  induction T using Finset.induction with
  | empty =>
    exact ⟨parts₀, hparts₀, fun P hP ↦ ⟨P, hP, Subset.rfl⟩, fun _ _ ↦ by simp⟩
  | @insert a T' ha ih =>
    obtain ⟨parts', hparts', href', hsub'⟩ := ih
    have ha_univ : a ∈ ⋃₀ (parts' : Set (Set U)) := hparts'.2.2.2 ▸ Set.mem_univ a
    obtain ⟨R₀, hR₀, haR₀⟩ := Set.mem_sUnion.mp ha_univ
    by_cases hb_ex : ∃ b ∈ T', b ∈ R₀
    · obtain ⟨b, hbT, hbR⟩ := hb_ex
      have hne_ab : a ≠ b := fun heq ↦ ha (heq ▸ hbT)
      obtain ⟨A, hAm, haA, hbA⟩ := hsep a b hne_ab
      let parts := insert (R₀ ∩ A) (insert (R₀ ∩ Aᶜ) (parts'.erase R₀))
      have hparts_sub : ∀ S ∈ parts, S ⊆ R₀ ∨ S ∈ parts'.erase R₀ := fun S hS ↦ by
        simp only [parts, Finset.mem_insert] at hS
        rcases hS with rfl | rfl | hS'
        exacts [Or.inl Set.inter_subset_left, Or.inl Set.inter_subset_left, Or.inr hS']
      refine ⟨parts, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro S hS
        simp only [parts, Finset.mem_insert] at hS
        rcases hS with rfl | rfl | hS'
        exacts [(hparts'.1 R₀ hR₀).inter hAm, (hparts'.1 R₀ hR₀).inter hAm.compl,
          hparts'.1 S (Finset.mem_of_mem_erase hS')]
      · intro S hS
        simp only [parts, Finset.mem_insert] at hS
        rcases hS with rfl | rfl | hS'
        exacts [⟨a, haR₀, haA⟩, ⟨b, hbR, hbA⟩, hparts'.2.1 S (Finset.mem_of_mem_erase hS')]
      · intro S₁ hS₁ S₂ hS₂ hne
        simp only [parts, Finset.mem_coe, Finset.mem_insert] at hS₁ hS₂
        rcases hS₁ with rfl | rfl | hS₁' <;> rcases hS₂ with rfl | rfl | hS₂'
        · exact absurd rfl hne
        · exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
        · exact (hparts'.2.2.1 hR₀ (Finset.mem_of_mem_erase hS₂')
            (Finset.ne_of_mem_erase hS₂').symm).mono_left Set.inter_subset_left
        · exact disjoint_compl_left.mono Set.inter_subset_right Set.inter_subset_right
        · exact absurd rfl hne
        · exact (hparts'.2.2.1 hR₀ (Finset.mem_of_mem_erase hS₂')
            (Finset.ne_of_mem_erase hS₂').symm).mono_left Set.inter_subset_left
        · exact (hparts'.2.2.1 (Finset.mem_of_mem_erase hS₁') hR₀
            (Finset.ne_of_mem_erase hS₁')).mono_right Set.inter_subset_left
        · exact (hparts'.2.2.1 (Finset.mem_of_mem_erase hS₁') hR₀
            (Finset.ne_of_mem_erase hS₁')).mono_right Set.inter_subset_left
        · exact hparts'.2.2.1 (Finset.mem_of_mem_erase hS₁') (Finset.mem_of_mem_erase hS₂') hne
      · ext x; simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_univ, iff_true]
        obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.mp (hparts'.2.2.2 ▸ Set.mem_univ x)
        by_cases hRR₀ : R = R₀
        · subst hRR₀
          by_cases hxA : x ∈ A
          exacts [⟨R ∩ A, by simp [parts], hxR, hxA⟩, ⟨R ∩ Aᶜ, by simp [parts], hxR, hxA⟩]
        · exact ⟨R, by simp [parts, hRR₀, Finset.mem_coe.mp hR], hxR⟩
      · intro S hS
        rcases hparts_sub S hS with hSR₀ | hS'
        · obtain ⟨P, hP, hR₀P⟩ := href' R₀ hR₀; exact ⟨P, hP, hSR₀.trans hR₀P⟩
        · exact href' S (Finset.mem_of_mem_erase hS')
      · intro S hS x hx y hy
        simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff] at hx hy
        simp only [parts, Finset.mem_insert] at hS
        rcases hS with rfl | rfl | hS'
        · have hx_eq : x = a := by
            rcases hx.1 with rfl | hxT
            · rfl
            · exact False.elim (hbA ((hsub' R₀ hR₀ ⟨hbT, hbR⟩ ⟨hxT, hx.2.1⟩) ▸ hx.2.2))
          have hy_eq : y = a := by
            rcases hy.1 with rfl | hyT
            · rfl
            · exact False.elim (hbA ((hsub' R₀ hR₀ ⟨hbT, hbR⟩ ⟨hyT, hy.2.1⟩) ▸ hy.2.2))
          exact hx_eq.trans hy_eq.symm
        · exact hsub' R₀ hR₀
            ⟨Or.resolve_left hx.1 (fun hxa ↦ hx.2.2 (hxa ▸ haA)), hx.2.1⟩
            ⟨Or.resolve_left hy.1 (fun hya ↦ hy.2.2 (hya ▸ haA)), hy.2.1⟩
        · have ha_not : a ∉ S := fun haS ↦
            (Set.disjoint_iff.mp (hparts'.2.2.1 hR₀ (Finset.mem_of_mem_erase hS')
              (Finset.ne_of_mem_erase hS').symm)) ⟨haR₀, haS⟩
          exact hsub' S (Finset.mem_of_mem_erase hS')
            ⟨Or.resolve_left hx.1 (fun hxa ↦ ha_not (hxa ▸ hx.2)), hx.2⟩
            ⟨Or.resolve_left hy.1 (fun hya ↦ ha_not (hya ▸ hy.2)), hy.2⟩
    · refine ⟨parts', hparts', href', fun R hR x hx y hy ↦ ?_⟩
      simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff] at hx hy
      by_cases hRR₀ : R = R₀
      · subst hRR₀
        exact (Or.resolve_right hx.1 (fun hxT ↦ hb_ex ⟨x, hxT, hx.2⟩)).trans
          (Or.resolve_right hy.1 (fun hyT ↦ hb_ex ⟨y, hyT, hy.2⟩)).symm
      · have ha_not : a ∉ R := fun haR ↦
          (Set.disjoint_iff.mp (hparts'.2.2.1 hR₀ hR (Ne.symm hRR₀))) ⟨haR₀, haR⟩
        exact hsub' R hR
          ⟨Or.resolve_left hx.1 (fun hxa ↦ ha_not (hxa ▸ hx.2)), hx.2⟩
          ⟨Or.resolve_left hy.1 (fun hya ↦ ha_not (hya ▸ hy.2)), hy.2⟩

private noncomputable def taggedPartitionOfMeasPartition {U : Type u} {mU : MeasurableSpace U}
    (parts : Finset (Set U)) (hparts : IsMeasPartition mU parts)
    (T : Finset U) (hsub : ∀ R ∈ parts, ((T : Set U) ∩ R).Subsingleton) :
    {r : TaggedMeasurablePartition mU // r.parts = parts ∧ T ⊆ r.tags} := by
  classical
  let pick : {R : Set U // R ∈ parts} → U := fun R ↦
    if h : ∃ t ∈ T, t ∈ R.1 then h.choose else (hparts.2.1 R.1 R.2).choose
  have hpick_mem : ∀ R : {R : Set U // R ∈ parts}, pick R ∈ R.1 := fun R ↦ by
    dsimp [pick]
    split_ifs with h
    · exact h.choose_spec.2
    · exact (hparts.2.1 R.1 R.2).choose_spec
  let tags : Finset U := parts.attach.image pick
  have hT_sub : T ⊆ tags := by
    intro t ht
    obtain ⟨R, hR, htR⟩ := Set.mem_sUnion.mp (hparts.2.2.2 ▸ Set.mem_univ t)
    have hex : ∃ t' ∈ T, t' ∈ R := ⟨t, ht, htR⟩
    have heq : pick ⟨R, hR⟩ = t := by
      have hp : pick ⟨R, hR⟩ = hex.choose := by simp only [pick, hex, ↓reduceDIte]
      rw [hp]
      exact hsub R hR ⟨hex.choose_spec.1, hex.choose_spec.2⟩ ⟨ht, htR⟩
    exact Finset.mem_image.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, heq⟩
  refine ⟨{
    parts := parts
    measurable_mem := hparts.1
    nonempty_mem := hparts.2.1
    pairwiseDisjoint := hparts.2.2.1
    sUnion_eq := hparts.2.2.2
    tags := tags
    tag_unique := fun P hP ↦ by
      refine ⟨pick ⟨P, hP⟩, ⟨Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩,
        hpick_mem ⟨P, hP⟩⟩, fun s ⟨hs_tag, hsP⟩ ↦ ?_⟩
      obtain ⟨⟨R, hR⟩, _, rfl⟩ := Finset.mem_image.mp hs_tag
      have hPR : R = P :=
        hparts.2.2.1.eq hR hP (Set.not_disjoint_iff.mpr ⟨pick ⟨R, hR⟩, hpick_mem ⟨R, hR⟩, hsP⟩)
      subst hPR
      rfl
    tags_in_sUnion := fun t _ ↦ Set.mem_sUnion.mp (hparts.2.2.2 ▸ Set.mem_univ t) }, rfl, hT_sub⟩

/-- When `mU` separates points of `U`, the refinement ordering `refines` on
`TaggedMeasurablePartition mU` is Moore--Smith directed. -/
theorem isDirectedRel_taggedMeasurablePartition_refines
    {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A) :
    IsDirectedRel (fun q p : TaggedMeasurablePartition mU ↦ p.refines q) := by
  classical
  refine ⟨inferInstance, fun _ _ _ h₁ h₂ ↦ TaggedMeasurablePartition.refines_trans h₂ h₁,
    fun p q ↦ ?_⟩
  let pqParts := commonRefinementParts p q
  have hpq : IsMeasPartition mU pqParts := isMeasPartition_commonRefinementParts p q
  obtain ⟨parts, hparts, href, hsub⟩ :=
    exists_refinement_subsingleton_tags hsep pqParts hpq (p.tags ∪ q.tags)
  obtain ⟨r, hr_parts, hr_tags⟩ :=
    taggedPartitionOfMeasPartition parts hparts (p.tags ∪ q.tags) hsub
  refine ⟨r, ⟨Finset.subset_union_left.trans hr_tags, fun R hR ↦ ?_⟩,
    ⟨Finset.subset_union_right.trans hr_tags, fun R hR ↦ ?_⟩⟩
  · obtain ⟨S, hS, hRS⟩ := href R (hr_parts ▸ hR)
    obtain ⟨P, hP, _, _, rfl, _⟩ := mem_commonRefinementParts_iff.mp hS
    exact ⟨P, hP, hRS.trans Set.inter_subset_left⟩
  · obtain ⟨S, hS, hRS⟩ := href R (hr_parts ▸ hR)
    obtain ⟨_, _, Q, hQ, rfl, _⟩ := mem_commonRefinementParts_iff.mp hS
    exact ⟨Q, hQ, hRS.trans Set.inter_subset_right⟩

/-- Partition-only refinement `partitionRefines` is unconditionally Moore--Smith directed for any
measurable space `(U, mU)`. -/
theorem isDirectedRel_taggedMeasurablePartition_partitionRefines
    {U : Type u} (mU : MeasurableSpace U) :
    IsDirectedRel (fun q p : TaggedMeasurablePartition mU ↦ p.partitionRefines q) := by
  refine ⟨inferInstance, fun _ _ _ h₁ h₂ ↦ TaggedMeasurablePartition.partitionRefines_trans h₂ h₁,
    fun p q ↦ ?_⟩
  let pqParts := commonRefinementParts p q
  have hpq : IsMeasPartition mU pqParts := isMeasPartition_commonRefinementParts p q
  obtain ⟨r, hr_parts, _⟩ :=
    taggedPartitionOfMeasPartition pqParts hpq ∅ (fun _ _ ↦ by simp)
  refine ⟨r, fun R hR ↦ ?_, fun R hR ↦ ?_⟩
  · obtain ⟨P, hP, _, _, rfl, _⟩ := mem_commonRefinementParts_iff.mp (hr_parts ▸ hR)
    exact ⟨P, hP, Set.inter_subset_left⟩
  · obtain ⟨_, _, Q, hQ, rfl, _⟩ := mem_commonRefinementParts_iff.mp (hr_parts ▸ hR)
    exact ⟨Q, hQ, Set.inter_subset_right⟩

end TaggedPartitions

section AlternativeSelection

/-- Alternative directed family `I` (footnote 20 of `Completeness.tex`): a finite collection
`parts` of nonempty `mU`-measurable subsets of `U` together with a selection point `sel Δ ∈ Δ` for
each `Δ ∈ parts` (excluding `∅`, which admits no selection point). -/
structure FinMeasSelection {U : Type u} (mU : MeasurableSpace U) where
  /-- The finite collection of nonempty measurable subsets. -/
  parts : Finset (Set U)
  /-- Every set in `parts` is `mU`-measurable. -/
  measurable_mem : ∀ Δ ∈ parts, MeasurableSet[mU] Δ
  /-- Every set in `parts` is nonempty so a selection point exists. -/
  nonempty_mem : ∀ Δ ∈ parts, Δ.Nonempty
  /-- Selection map choosing an element in each `Δ ∈ parts`. -/
  sel : ∀ Δ ∈ parts, U
  /-- Each selected point belongs to its set `Δ`. -/
  sel_mem : ∀ (Δ : Set U) (hΔ : Δ ∈ parts), sel Δ hΔ ∈ Δ

instance {U : Type u} (mU : MeasurableSpace U) : Nonempty (FinMeasSelection mU) :=
  ⟨⟨∅, by simp, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩

/-- Subset inclusion on `FinMeasSelection mU` is unconditionally Moore--Smith directed. -/
theorem isDirectedRel_finMeasSelection {U : Type u} (mU : MeasurableSpace U) :
    IsDirectedRel (fun q p : FinMeasSelection mU ↦ p.parts ⊆ q.parts) := by
  classical
  refine ⟨inferInstance, fun _ _ _ h₁ h₂ ↦ h₂.trans h₁, fun p q ↦ ?_⟩
  let r : FinMeasSelection mU :=
    { parts := p.parts ∪ q.parts
      measurable_mem := fun Δ hΔ ↦ by
        rcases Finset.mem_union.mp hΔ with h | h
        · exact p.measurable_mem Δ h
        · exact q.measurable_mem Δ h
      nonempty_mem := fun Δ hΔ ↦ by
        rcases Finset.mem_union.mp hΔ with h | h
        · exact p.nonempty_mem Δ h
        · exact q.nonempty_mem Δ h
      sel := fun Δ hΔ ↦
        if hp : Δ ∈ p.parts then p.sel Δ hp
        else q.sel Δ ((Finset.mem_union.mp hΔ).resolve_left hp)
      sel_mem := fun Δ hΔ ↦ by
        split_ifs with hp
        · exact p.sel_mem Δ hp
        · exact q.sel_mem Δ ((Finset.mem_union.mp hΔ).resolve_left hp) }
  exact ⟨r, Finset.subset_union_left, Finset.subset_union_right⟩

end AlternativeSelection

/-! ### Riemann Sum Nets, Module-Valued Integral, and Completeness/Uniqueness -/

section RiemannSumAndIntegral

/-- The Riemann sum `S_f(F, \mathcal{P}) = \sum_{t \in F} f(t) \cdot \mu(P_t)` associated to a
function `f : U → R`, a module-valued measure `μ`, and a tagged measurable partition `p`. -/
noncomputable def riemannSum {U : Type u} {mU : MeasurableSpace U} {R : Type v} {X : Type w}
    [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) (p : TaggedMeasurablePartition mU) : X :=
  ∑ t ∈ p.tags, f t • μ (p.partOf t)

theorem riemannSum_def {U : Type u} {mU : MeasurableSpace U} {R : Type v} {X : Type w}
    [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) (p : TaggedMeasurablePartition mU) :
    riemannSum f μ p = ∑ t ∈ p.tags, f t • μ (p.partOf t) :=
  rfl

/-- Every Riemann sum belongs to `\mathrm{Span}_R(\mu(\Sigma))`. -/
theorem riemannSum_mem_span {U : Type u} {mU : MeasurableSpace U} {R : Type v} {X : Type w}
    [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) (p : TaggedMeasurablePartition mU) :
    riemannSum f μ p ∈ Submodule.span R (μ '' {Δ : Set U | MeasurableSet[mU] Δ}) :=
  Submodule.sum_mem _ fun t _ ↦
    Submodule.smul_mem _ (f t) (Submodule.subset_span ⟨p.partOf t, p.partOf_measurable t, rfl⟩)

/-- The Riemann sum net `S_f : \mathbb{M}_{FP}(U, \Sigma) \to X` when `mU` separates points. -/
noncomputable def riemannSumNet {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) : DirectedNet X :=
  DirectedNet.ofRel
    (fun q p : TaggedMeasurablePartition mU ↦ p.refines q)
    (isDirectedRel_taggedMeasurablePartition_refines mU hsep)
    (fun p ↦ riemannSum f μ p)

@[simp] theorem riemannSumNet_index {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (riemannSumNet mU hsep f μ).index = TaggedMeasurablePartition mU := rfl
@[simp] theorem riemannSumNet_rel {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (riemannSumNet mU hsep f μ).rel = (fun q p : TaggedMeasurablePartition mU ↦ p.refines q) :=
  rfl
@[simp] theorem riemannSumNet_toFun {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (riemannSumNet mU hsep f μ).toFun = fun p ↦ riemannSum f μ p := rfl

/-- Unconditional Riemann sum net directed by `partitionRefines` for any measurable space `mU`. -/
noncomputable def riemannSumNetOfPartitionRefines {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) : DirectedNet X :=
  DirectedNet.ofRel
    (fun q p : TaggedMeasurablePartition mU ↦ p.partitionRefines q)
    (isDirectedRel_taggedMeasurablePartition_partitionRefines mU)
    (fun p ↦ riemannSum f μ p)

@[simp] theorem riemannSumNetOfPartitionRefines_index {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (riemannSumNetOfPartitionRefines mU f μ).index = TaggedMeasurablePartition mU := rfl
@[simp] theorem riemannSumNetOfPartitionRefines_rel {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (riemannSumNetOfPartitionRefines mU f μ).rel =
      (fun q p : TaggedMeasurablePartition mU ↦ p.partitionRefines q) := rfl
@[simp] theorem riemannSumNetOfPartitionRefines_toFun {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (riemannSumNetOfPartitionRefines mU f μ).toFun = fun p ↦ riemannSum f μ p := rfl

/-- The alternative Riemann sum `\sum_{\Delta \in \mathcal{P}} f(p(\Delta)) \cdot \mu(\Delta)`
from footnote 20 of `Completeness.tex`. -/
def altRiemannSum {U : Type u} {mU : MeasurableSpace U} {R : Type v} {X : Type w}
    [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) (p : FinMeasSelection mU) : X :=
  ∑ Δ ∈ p.parts.attach, f (p.sel Δ.1 Δ.2) • μ Δ.1

theorem altRiemannSum_def {U : Type u} {mU : MeasurableSpace U} {R : Type v} {X : Type w}
    [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) (p : FinMeasSelection mU) :
    altRiemannSum f μ p = ∑ Δ ∈ p.parts.attach, f (p.sel Δ.1 Δ.2) • μ Δ.1 := rfl

/-- The alternative Riemann sum net `S_f : I \to X` from footnote 20 of `Completeness.tex`. -/
noncomputable def altRiemannSumNet {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) : DirectedNet X :=
  DirectedNet.ofRel
    (fun q p : FinMeasSelection mU ↦ p.parts ⊆ q.parts)
    (isDirectedRel_finMeasSelection mU)
    (fun p ↦ altRiemannSum f μ p)

@[simp] theorem altRiemannSumNet_index {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (altRiemannSumNet mU f μ).index = FinMeasSelection mU := rfl
@[simp] theorem altRiemannSumNet_rel {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (altRiemannSumNet mU f μ).rel = (fun q p : FinMeasSelection mU ↦ p.parts ⊆ q.parts) := rfl
@[simp] theorem altRiemannSumNet_toFun {U : Type u} (mU : MeasurableSpace U)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (altRiemannSumNet mU f μ).toFun = fun p ↦ altRiemannSum f μ p := rfl

/-- `I : X` is an `X`-valued integral `\int_U f \, d\mu` if the Riemann sum net
`riemannSumNet mU hsep f μ` converges to `I` in `X`. -/
def HasModuleIntegral {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) (I : X) : Prop :=
  (riemannSumNet mU hsep f μ).Tendsto I

theorem hasModuleIntegral_iff {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : U → R) (μ : ModuleValuedMeasure U mU X) (I : X) :
    HasModuleIntegral mU hsep f μ I ↔ (riemannSumNet mU hsep f μ).Tendsto I := Iff.rfl

/-- Every `X`-valued integral lies in `\overline{\mathrm{Span}_R(\mu(\Sigma))}`. -/
theorem HasModuleIntegral.mem_closure_span {U : Type u} {mU : MeasurableSpace U}
    {hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A}
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    {f : U → R} {μ : ModuleValuedMeasure U mU X} {I : X}
    (hI : HasModuleIntegral mU hsep f μ I) :
    I ∈ closure ((Submodule.span R (μ '' {Δ : Set U | MeasurableSet[mU] Δ}) :
      Submodule R X) : Set X) :=
  mem_closure_iff_exists_isNetTendsto.mpr
    ⟨_, _, _, isDirectedRel_taggedMeasurablePartition_refines mU hsep,
      fun p ↦ riemannSum_mem_span f μ p, hI⟩

/-- Linearity (addition) of the module-valued integral. -/
theorem HasModuleIntegral.add {U : Type u} {mU : MeasurableSpace U}
    {hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A}
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    [ContinuousAdd X] {f g : U → R} {μ : ModuleValuedMeasure U mU X} {If Ig : X}
    (hf : HasModuleIntegral mU hsep f μ If) (hg : HasModuleIntegral mU hsep g μ Ig) :
    HasModuleIntegral mU hsep (f + g) μ (If + Ig) := by
  simp only [hasModuleIntegral_iff, DirectedNet.tendsto_iff_netFilter_le,
    DirectedNet.netFilter_def, netFilter_def, riemannSumNet_index, riemannSumNet_rel,
    riemannSumNet_toFun] at hf hg ⊢
  have heq : (fun p : TaggedMeasurablePartition mU ↦ riemannSum (f + g) μ p) =
      fun p ↦ riemannSum f μ p + riemannSum g μ p := by
    funext p
    simp [riemannSum_def, add_smul, Finset.sum_add_distrib]
  change Filter.Tendsto (fun p ↦ riemannSum (f + g) μ p) _ (𝓝 (If + Ig))
  rw [heq]
  exact Filter.Tendsto.add hf hg

/-- Linearity (scalar multiplication) of the module-valued integral. -/
theorem HasModuleIntegral.smul {U : Type u} {mU : MeasurableSpace U}
    {hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A}
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    [ContinuousConstSMul R X] {f : U → R} {μ : ModuleValuedMeasure U mU X} (c : R) {I : X}
    (hf : HasModuleIntegral mU hsep f μ I) :
    HasModuleIntegral mU hsep (c • f) μ (c • I) := by
  simp only [hasModuleIntegral_iff, DirectedNet.tendsto_iff_netFilter_le,
    DirectedNet.netFilter_def, netFilter_def, riemannSumNet_index, riemannSumNet_rel,
    riemannSumNet_toFun] at hf ⊢
  have heq : (fun p : TaggedMeasurablePartition mU ↦ riemannSum (c • f) μ p) =
      fun p ↦ c • riemannSum f μ p := by
    funext p
    simp [riemannSum_def, Finset.smul_sum, mul_smul]
  change Filter.Tendsto (fun p ↦ riemannSum (c • f) μ p) _ (𝓝 (c • I))
  rw [heq]
  exact Filter.Tendsto.const_smul hf c

private lemma sum_tags_measure_partOf {U : Type u} {mU : MeasurableSpace U} {X : Type w}
    [AddCommMonoid X] [TopologicalSpace X] [T2Space X]
    (μ : ModuleValuedMeasure U mU X) (p : TaggedMeasurablePartition mU) :
    ∑ t ∈ p.tags, μ (p.partOf t) = μ Set.univ := by
  have huniv : (⋃ t ∈ p.tags, p.partOf t) = Set.univ := by
    rw [← p.sUnion_eq]
    ext x
    simp only [Set.mem_iUnion, Set.mem_sUnion, Finset.mem_coe]
    constructor
    · rintro ⟨t, _, hx⟩
      exact ⟨p.partOf t, p.partOf_mem_parts t, hx⟩
    · rintro ⟨P, hP, hxP⟩
      obtain ⟨t, ⟨ht, htP⟩, _⟩ := p.tag_unique P hP
      exact ⟨t, ht, (p.partOf_eq_of_mem hP htP).symm ▸ hxP⟩
  rw [← huniv]
  exact (μ.map_biUnion_finset p.tags (fun t _ ↦ p.partOf_measurable t)
    (fun t₁ ht₁ t₂ ht₂ hne ↦ p.disjoint_partOf_of_ne ht₁ ht₂ hne)).symm

/-- The integral of a constant function `fun _ ↦ c` with respect to `μ` is `c • μ Set.univ`
when `X` is Hausdorff. -/
theorem hasModuleIntegral_const {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    [T2Space X] (μ : ModuleValuedMeasure U mU X) (c : R) :
    HasModuleIntegral mU hsep (fun _ ↦ c) μ (c • μ Set.univ) := by
  rw [hasModuleIntegral_iff, DirectedNet.tendsto_iff]
  simp only [riemannSumNet_index, riemannSumNet_rel, riemannSumNet_toFun]
  intro V hV
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (TaggedMeasurablePartition mU))
  refine ⟨p₀, fun p _ ↦ ?_⟩
  have hsum : riemannSum (fun _ ↦ c) μ p = c • μ Set.univ := by
    rw [riemannSum_def, ← Finset.smul_sum, sum_tags_measure_partOf μ p]
  rw [hsum]
  exact mem_of_mem_nhds hV

/-- The integral of the constant `1` with respect to `μ` is `μ Set.univ` when `X` is Hausdorff. -/
theorem hasModuleIntegral_const_one {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    [T2Space X] (μ : ModuleValuedMeasure U mU X) :
    HasModuleIntegral mU hsep (fun _ ↦ (1 : R)) μ (μ Set.univ) := by
  simpa using hasModuleIntegral_const mU hsep μ (1 : R)

/-- Uniqueness of the module-valued integral in a Hausdorff space (Section 6 remark). -/
theorem unique_of_hasModuleIntegral {U : Type u} {mU : MeasurableSpace U}
    {hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A}
    {R : Type v} {X : Type u} [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    [T2Space X] {f : U → R} {μ : ModuleValuedMeasure U mU X} {I₁ I₂ : X}
    (h₁ : HasModuleIntegral mU hsep f μ I₁) (h₂ : HasModuleIntegral mU hsep f μ I₂) :
    I₁ = I₂ :=
  h₁.unique h₂

/-- In a complete `lsb`-space `B`, existence of the module-valued integral is equivalent to
Cauchyness of the Riemann sum net `riemannSumNet` (Section 6 remark). -/
theorem hasModuleIntegral_iff_isCauchy_riemannSumNet {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} {E : Type*} [Ring R] [AddCommMonoid X] [Module R X]
    [TopologicalSpace X] {B : BaseSpace.GradedBase X E}
    (hB : B.IsLocallySymmetric) (hcomp : B.IsComplete)
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (∃ I : X, HasModuleIntegral mU hsep f μ I) ↔
      B.IsCauchy (riemannSumNet mU hsep f μ) :=
  ⟨fun ⟨_, hI⟩ ↦ BaseSpace.GradedBase.tendsto_isCauchy_of_isLocallySymmetric hB hI,
   fun hc ↦ hcomp (riemannSumNet mU hsep f μ) hc⟩

/-- In a complete Hausdorff `lsb`-space `B`, `riemannSumNet` is Cauchy iff `f` admits a unique
`X`-valued integral (Section 6 remark). -/
theorem existsUnique_hasModuleIntegral_iff_isCauchy {U : Type u} (mU : MeasurableSpace U)
    (hsep : ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[mU] A ∧ x ∈ A ∧ y ∉ A)
    {R : Type v} {X : Type u} {E : Type*} [Ring R] [AddCommMonoid X] [Module R X]
    [TopologicalSpace X] [T2Space X] {B : BaseSpace.GradedBase X E}
    (hB : B.IsLocallySymmetric) (hcomp : B.IsComplete)
    (f : U → R) (μ : ModuleValuedMeasure U mU X) :
    (∃! I : X, HasModuleIntegral mU hsep f μ I) ↔
      B.IsCauchy (riemannSumNet mU hsep f μ) := by
  constructor
  · rintro ⟨I, hI, _⟩
    exact BaseSpace.GradedBase.tendsto_isCauchy_of_isLocallySymmetric hB hI
  · intro hc
    obtain ⟨I, hI⟩ := hcomp (riemannSumNet mU hsep f μ) hc
    exact ⟨I, hI, fun J hJ ↦ hJ.unique hI⟩

end RiemannSumAndIntegral

/-! ### Footnote 20 Divergence Witness and Profinite `(ZMod 2)`-Module Instantiation -/

section ConcreteWitnesses

/-- The discrete `σ`-algebra `⊤` separates points of any type. -/
theorem top_separatesPoints (U : Type u) :
    ∀ x y : U, x ≠ y → ∃ A : Set U, MeasurableSet[⊤] A ∧ x ∈ A ∧ y ∉ A :=
  fun x _ hne ↦ ⟨{x}, MeasurableSpace.measurableSet_top, rfl, fun h ↦ hne h.symm⟩

/-- Footnote 20 contrast on `(Bool, \top)`: the alternative Riemann sum net
`altRiemannSumNet` of the constant `1` sums over all nonempty subsets `{false}`, `{true}`,
`Set.univ`, and therefore converges to `μ {false} + μ {true} + μ Set.univ = 2 • μ Set.univ`
rather than `μ Set.univ`. -/
theorem tendsto_altRiemannSumNet_const_one_bool {R : Type v} {X : Type}
    [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X] [T2Space X]
    (μ : ModuleValuedMeasure Bool ⊤ X) :
    (altRiemannSumNet (⊤ : MeasurableSpace Bool) (fun _ : Bool ↦ (1 : R)) μ).Tendsto
      (2 • μ Set.univ) := by
  classical
  have hne_bool : ∀ Δ ∈ ({({false} : Set Bool), ({true} : Set Bool), Set.univ} :
      Finset (Set Bool)), Δ.Nonempty := fun Δ hΔ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩, Set.univ_nonempty]
  let pMax : FinMeasSelection (⊤ : MeasurableSpace Bool) :=
    { parts := {({false} : Set Bool), ({true} : Set Bool), Set.univ}
      measurable_mem := fun _ _ ↦ MeasurableSpace.measurableSet_top
      nonempty_mem := hne_bool
      sel := fun Δ _ ↦ if false ∈ Δ then false else true
      sel_mem := fun Δ hΔ ↦ by
        obtain ⟨b, hb⟩ := hne_bool Δ hΔ
        split_ifs with h
        · exact h
        · cases b
          · exact absurd hb h
          · exact hb }
  rw [DirectedNet.tendsto_iff]
  simp only [altRiemannSumNet_index, altRiemannSumNet_rel, altRiemannSumNet_toFun]
  intro V hV
  refine ⟨pMax, fun q hq ↦ ?_⟩
  have hq_parts : q.parts = {({false} : Set Bool), ({true} : Set Bool), Set.univ} := by
    ext Δ; refine ⟨fun hΔ ↦ ?_, fun h ↦ hq h⟩
    obtain ⟨b, hb⟩ := q.nonempty_mem Δ hΔ
    by_cases hf : false ∈ Δ <;> by_cases ht : true ∈ Δ
    · rw [show Δ = Set.univ from by ext x; cases x <;> simp [hf, ht]]; simp
    · rw [show Δ = {false} from by ext x; cases x <;> simp [hf, ht]]; simp
    · rw [show Δ = {true} from by ext x; cases x <;> simp [hf, ht]]; simp
    · exfalso; cases b <;> simp_all
  have hsum : altRiemannSum (fun _ : Bool ↦ (1 : R)) μ q = 2 • μ Set.univ := by
    have hsum1 : altRiemannSum (fun _ : Bool ↦ (1 : R)) μ q = ∑ Δ ∈ q.parts, μ Δ := by
      rw [altRiemannSum_def]
      rw [Finset.sum_congr rfl fun Δ _ ↦ one_smul R (μ Δ.1), Finset.sum_attach q.parts μ]
    rw [hsum1, hq_parts]
    have hne1 : ({false} : Set Bool) ∉ ({({true} : Set Bool), Set.univ} : Finset (Set Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by have : false ∈ ({true} : Set Bool) := h ▸ rfl; simp at this,
        fun h ↦ by have : true ∈ ({false} : Set Bool) := h.symm ▸ Set.mem_univ true; simp at this⟩
    have hne2 : ({true} : Set Bool) ∉ ({(Set.univ : Set Bool)} : Finset (Set Bool)) := by
      simp only [Finset.mem_singleton]
      exact fun h ↦ by have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false; simp at this
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have huniv_eq : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
    have hdisj : Disjoint ({false} : Set Bool) {true} := Set.disjoint_singleton.mpr (by decide)
    have hadd : μ ({false} : Set Bool) + μ {true} = μ Set.univ := by
      rw [← huniv_eq]
      exact (μ.map_union_disjoint MeasurableSpace.measurableSet_top
        MeasurableSpace.measurableSet_top hdisj).symm
    rw [← add_assoc, hadd, two_nsmul]
  rw [hsum]
  exact mem_of_mem_nhds hV

private lemma sum_ite_mem_eq_of_mem_subset {X : Type w} [AddCommMonoid X]
    (b₀ : Bool) (a : X) {f : ℕ → Set Bool} (hdisj : Pairwise (Disjoint on f))
    {s : Finset ℕ} (hs : ∀ i, b₀ ∈ f i → i ∈ s) :
    let _ := Classical.propDecidable
    ∑ i ∈ s, (if b₀ ∈ f i then a else 0) = if b₀ ∈ ⋃ i, f i then a else 0 := by
  classical
  by_cases hex : ∃ i, b₀ ∈ f i
  · obtain ⟨i₀, hi₀⟩ := hex
    have hun : b₀ ∈ ⋃ i, f i := Set.mem_iUnion.mpr ⟨i₀, hi₀⟩
    simp only [hun, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hjne
      have hj : b₀ ∉ f j := fun hjf ↦ (Set.disjoint_iff.mp (hdisj hjne)) ⟨hjf, hi₀⟩
      simp [hj]
    · exact fun hnot ↦ absurd (hs i₀ hi₀) hnot
  · have hun : b₀ ∉ ⋃ i, f i := by simpa [Set.mem_iUnion] using hex
    simp only [hun, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show b₀ ∉ f i from fun h ↦ hex ⟨i, h⟩]

/-- Nontrivial module-valued measure on `(Bool, \top)` assigning `a` to `{false}` and `b` to
`{true}` in any topological additive commutative monoid `X`. -/
noncomputable def boolMeasure {X : Type w} [AddCommMonoid X] [TopologicalSpace X]
    (a b : X) : ModuleValuedMeasure Bool ⊤ X where
  toFun S :=
    let _ := Classical.propDecidable
    (if false ∈ S then a else 0) + (if true ∈ S then b else 0)
  map_empty' := by simp
  hasSum_iUnion' f _ hdisj := by
    classical
    let s₀ : Finset ℕ := if h : ∃ i, false ∈ f i then {h.choose} else ∅
    let s₁ : Finset ℕ := if h : ∃ i, true ∈ f i then {h.choose} else ∅
    let s : Finset ℕ := s₀ ∪ s₁
    have hs0 : ∀ i, false ∈ f i → i ∈ s := fun i hi ↦ by
      have hex : ∃ j, false ∈ f j := ⟨i, hi⟩
      have heq : i = hex.choose := by
        by_contra hne; exact (Set.disjoint_iff.mp (hdisj hne)) ⟨hi, hex.choose_spec⟩
      exact Finset.mem_union_left s₁ (by simp [s₀, hex, heq])
    have hs1 : ∀ i, true ∈ f i → i ∈ s := fun i hi ↦ by
      have hex : ∃ j, true ∈ f j := ⟨i, hi⟩
      have heq : i = hex.choose := by
        by_contra hne; exact (Set.disjoint_iff.mp (hdisj hne)) ⟨hi, hex.choose_spec⟩
      exact Finset.mem_union_right s₀ (by simp [s₁, hex, heq])
    have hzero : ∀ i ∉ s,
        (if false ∈ f i then a else 0) + (if true ∈ f i then b else 0) = 0 := fun i hi ↦ by
      have hf0 : false ∉ f i := fun h ↦ hi (hs0 i h)
      have hf1 : true ∉ f i := fun h ↦ hi (hs1 i h)
      simp [hf0, hf1]
    have hsum_eq : ∑ i ∈ s, ((if false ∈ f i then a else 0) + (if true ∈ f i then b else 0)) =
        (if false ∈ ⋃ i, f i then a else 0) + (if true ∈ ⋃ i, f i then b else 0) := by
      rw [Finset.sum_add_distrib,
        sum_ite_mem_eq_of_mem_subset false a hdisj hs0,
        sum_ite_mem_eq_of_mem_subset true b hdisj hs1]
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero hzero

@[simp] theorem boolMeasure_singleton_false {X : Type w} [AddCommMonoid X] [TopologicalSpace X]
    (a b : X) : boolMeasure a b {false} = a := by simp [boolMeasure]
@[simp] theorem boolMeasure_singleton_true {X : Type w} [AddCommMonoid X] [TopologicalSpace X]
    (a b : X) : boolMeasure a b {true} = b := by simp [boolMeasure]
theorem boolMeasure_univ {X : Type w} [AddCommMonoid X] [TopologicalSpace X]
    (a b : X) : boolMeasure a b Set.univ = a + b := by simp [boolMeasure]

/-- Explicit computation of the module-valued integral on `(Bool, \top)`: for any `f : Bool → R`
and any `X`-valued measure `μ` on `(Bool, \top)`, `HasModuleIntegral` evaluates to
`f false • μ {false} + f true • μ {true}`. -/
theorem hasModuleIntegral_bool {R : Type v} {X : Type}
    [Ring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (f : Bool → R) (μ : ModuleValuedMeasure Bool ⊤ X) :
    HasModuleIntegral (⊤ : MeasurableSpace Bool) (top_separatesPoints Bool) f μ
      (f false • μ {false} + f true • μ {true}) := by
  classical
  rw [hasModuleIntegral_iff, DirectedNet.tendsto_iff]
  simp only [riemannSumNet_index, riemannSumNet_rel, riemannSumNet_toFun]
  intro V hV
  refine ⟨boolPairPartition, fun q hq ↦ ?_⟩
  have hq_tags : q.tags = {false, true} := by
    ext b; cases b
    · exact iff_of_true (hq.1 (by simp [boolPairPartition])) (by simp)
    · exact iff_of_true (hq.1 (by simp [boolPairPartition])) (by simp)
  have hpart_false : q.partOf false = {false} := by
    obtain ⟨P, hP, hsub⟩ := hq.2 (q.partOf false) (q.partOf_mem_parts false)
    have hPf : P = {false} := by
      rcases (by simpa [boolPairPartition] using hP : P = {false} ∨ P = {true}) with rfl | rfl
      · rfl
      · exfalso; exact absurd (hsub (q.mem_partOf false)) (by simp)
    rw [hPf] at hsub
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (q.mem_partOf false))
  have hpart_true : q.partOf true = {true} := by
    obtain ⟨P, hP, hsub⟩ := hq.2 (q.partOf true) (q.partOf_mem_parts true)
    have hPt : P = {true} := by
      rcases (by simpa [boolPairPartition] using hP : P = {false} ∨ P = {true}) with rfl | rfl
      · exfalso; exact absurd (hsub (q.mem_partOf true)) (by simp)
      · rfl
    rw [hPt] at hsub
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (q.mem_partOf true))
  have hsum : riemannSum f μ q = f false • μ {false} + f true • μ {true} := by
    rw [riemannSum_def, hq_tags, Finset.sum_pair (by decide : false ≠ true), hpart_false,
      hpart_true]
  rw [hsum]
  exact mem_of_mem_nhds hV

/-- Concrete non-degenerate witness in `ℕ → ZMod 2`: `boolMeasure v₀ v₁` on `(Bool, \top)`
takes values in the complete Hausdorff `sb`-topological `(ZMod 2)`-module `ℕ → ZMod 2`,
every `f : Bool → ZMod 2` has unique integral `f false • v₀ + f true • v₁` (so `riemannSumNet`
is Cauchy in `profiniteZModGradedBase 2`), and for `f = 1` the integral `v₀ + v₁ ≠ 0` differs
from the Footnote 20 net limit `0`. -/
theorem profiniteZMod2_boolMeasure_integral :
    let v₀ : ℕ → ZMod 2 := fun n ↦ if Even n then 1 else 0
    let v₁ : ℕ → ZMod 2 := fun _ ↦ 1
    let μ : ModuleValuedMeasure Bool ⊤ (ℕ → ZMod 2) := boolMeasure v₀ v₁
    Nontrivial (ℕ → ZMod 2) ∧ CompactSpace (ℕ → ZMod 2) ∧
      μ {false} ≠ 0 ∧ μ {true} ≠ 0 ∧ μ Set.univ ≠ 0 ∧
      (∀ f : Bool → ZMod 2,
        HasModuleIntegral (⊤ : MeasurableSpace Bool) (top_separatesPoints Bool) f μ
          (f false • v₀ + f true • v₁) ∧
        (BaseSpace.profiniteZModGradedBase 2).IsCauchy
          (riemannSumNet (⊤ : MeasurableSpace Bool) (top_separatesPoints Bool) f μ)) ∧
      ((altRiemannSumNet (⊤ : MeasurableSpace Bool) (fun _ : Bool ↦ (1 : ZMod 2)) μ).Tendsto 0 ∧
        (0 : ℕ → ZMod 2) ≠ μ Set.univ) := by
  let v₀ : ℕ → ZMod 2 := fun n ↦ if Even n then 1 else 0
  let v₁ : ℕ → ZMod 2 := fun _ ↦ 1
  let μ : ModuleValuedMeasure Bool ⊤ (ℕ → ZMod 2) := boolMeasure v₀ v₁
  have hv0 : v₀ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [v₀] using congrFun h 0)
  have hv1 : v₁ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [v₁] using congrFun h 0)
  have huniv : v₀ + v₁ ≠ 0 :=
    fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [v₀, v₁] using congrFun h 1)
  have hnt : Nontrivial (ℕ → ZMod 2) :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ absurd (congrFun h 0) (by decide)⟩⟩
  refine ⟨hnt, inferInstance, ?_, ?_, ?_, fun f ↦ ?_, ?_⟩
  · simpa [μ] using hv0
  · simpa [μ] using hv1
  · rw [show μ Set.univ = v₀ + v₁ from boolMeasure_univ v₀ v₁]
    exact huniv
  · have hI : HasModuleIntegral (⊤ : MeasurableSpace Bool) (top_separatesPoints Bool) f μ
        (f false • v₀ + f true • v₁) := by simpa [μ] using hasModuleIntegral_bool f μ
    have hc := (hasModuleIntegral_iff_isCauchy_riemannSumNet (⊤ : MeasurableSpace Bool)
      (top_separatesPoints Bool)
      (BaseSpace.profiniteZMod_sb_topologicalModule 2).2.2.1
      (BaseSpace.profiniteZMod_sb_topologicalModule 2).2.2.2.1 f μ).mp ⟨_, hI⟩
    exact ⟨hI, hc⟩
  · have halt : (altRiemannSumNet (⊤ : MeasurableSpace Bool) (fun _ : Bool ↦ (1 : ZMod 2))
        μ).Tendsto 0 := by
      have h2 := tendsto_altRiemannSumNet_const_one_bool (R := ZMod 2) μ
      have hzero : (2 : ℕ) • μ Set.univ = 0 := by
        ext n
        change (2 : ℕ) • (μ Set.univ n) = 0
        match μ Set.univ n with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      rwa [hzero] at h2
    refine ⟨halt, ?_⟩
    rw [show μ Set.univ = v₀ + v₁ from boolMeasure_univ v₀ v₁]
    exact huniv.symm

end ConcreteWitnesses

end Papers.arxiv_2603_04627
