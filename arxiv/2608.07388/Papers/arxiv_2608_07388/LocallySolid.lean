module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Muñoz-Lahoz,
   "The Banach lattice Lean library", arXiv:2608.07388 (2026-08-20),
   https://arxiv.org/abs/2608.07388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Locally Solid, Locally Convex-Solid, and $\sigma$-Lebesgue Vector Lattices

Formalization of locally solid and locally convex-solid topological vector lattices, solid
interiors, Riesz decomposition for moduli, $\sigma$-Lebesgue topologies, and completions of
locally solid and locally convex-solid vector lattices, following Section 3.3 and the
preliminaries for Section 2.3 of David Muñoz-Lahoz, *The Banach lattice Lean library*
(`arXiv:2608.07388`).

## Main declarations

- `VectorLattice.IsLocallySolidVectorLattice`, `VectorLattice.isLocallySolidVectorLattice_def`,
  `VectorLattice.isLocallySolidVectorLattice_iff`,
  `WithSeminorms.toIsLocallySolidVectorLattice`,
  `HasSolidNorm.toIsLocallySolidVectorLattice`: locally solid topologies and constructions from
  families of lattice seminorms or solid norms.
- `VectorLattice.IsLocallyConvexSolidVectorLattice`,
  `VectorLattice.isLocallyConvexSolidVectorLattice_def`,
  `VectorLattice.isLocallyConvexSolidVectorLattice_iff`,
  `WithSeminorms.toIsLocallyConvexSolidVectorLattice`: locally convex-solid topologies.
- `VectorLattice.solidInterior`, `VectorLattice.solidInterior_def`,
  `VectorLattice.mem_solidInterior_iff`, `VectorLattice.solidInterior_subset`,
  `VectorLattice.isSolid_solidInterior`, `VectorLattice.subset_solidInterior_of_isSolid`,
  `VectorLattice.exists_add_eq_abs_le`, `VectorLattice.convex_solidInterior`,
  `VectorLattice.hasBasis_convex_solid`,
  `VectorLattice.IsLocallyConvexSolidVectorLattice.hasBasis_convex_solid`: solid interiors, Riesz
  decomposition for moduli, convexity of the solid interior of a convex set, and existence of a
  neighborhood basis at `0` consisting of convex solid neighborhoods.
- `VectorLattice.IsSigmaLebesgue`, `VectorLattice.isSigmaLebesgue_def`,
  `VectorLattice.isSigmaLebesgue_iff`, `VectorLattice.IsSigmaLebesgue.of_infConvergenceClass`:
  $\sigma$-Lebesgue topological vector lattices.
- `VectorLattice.uniformContinuous_abs`, `VectorLattice.uniformContinuous_sup`,
  `VectorLattice.uniformContinuous_inf`, `UniformSpace.Completion.instLattice`,
  `UniformSpace.Completion.instIsOrderedAddMonoid`, `UniformSpace.Completion.instPosSMulMono`,
  `UniformSpace.Completion.coe_sup`, `UniformSpace.Completion.coe_inf`,
  `UniformSpace.Completion.coe_le_coe`, `UniformSpace.Completion.coe_abs`,
  `UniformSpace.Completion.instContinuousSup`, `UniformSpace.Completion.instContinuousInf`,
  `UniformSpace.Completion.instTopologicalLattice`,
  `UniformSpace.Completion.instOrderClosedTopology`,
  `UniformSpace.Completion.instIsLocallySolidVectorLattice`,
  `UniformSpace.Completion.instLocallyConvexSpace`,
  `UniformSpace.Completion.instIsLocallyConvexSolidVectorLattice`,
  `Seminorm.completion_le_of_abs_le`, `Seminorm.completion_le_of_nonneg_of_le`: uniform
  continuity of lattice operations, vector lattice and locally convex-solid structures on the
  uniform completion `UniformSpace.Completion X`, and solidity/monotonicity of extended continuous
  lattice seminorms.
- `VectorLattice.isLocallySolidVectorLattice_real`,
  `VectorLattice.isLocallySolidVectorLattice_fin_two`,
  `VectorLattice.isLocallyConvexSolidVectorLattice_real`,
  `VectorLattice.isLocallyConvexSolidVectorLattice_fin_two`,
  `VectorLattice.hasBasis_convex_solid_real`, `VectorLattice.hasBasis_convex_solid_fin_two`,
  `VectorLattice.isSigmaLebesgue_real`, `VectorLattice.isSigmaLebesgue_fin_two`,
  `VectorLattice.solidInterior_Icc_neg_one_two_real`,
  `VectorLattice.not_isSolid_Icc_neg_one_two_real`: concrete witnesses on `ℝ` and `Fin 2 → ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2608.07388`):
  - Section 3.3 (lines 866–951): `VectorLattice.IsLocallySolidVectorLattice`,
    `VectorLattice.IsLocallyConvexSolidVectorLattice`, `VectorLattice.solidInterior`,
    `VectorLattice.exists_add_eq_abs_le`, `VectorLattice.convex_solidInterior`
    (`\label{prop:solintconv}`), `VectorLattice.hasBasis_convex_solid`.
  - Section 2.3 (`\label{sec:lcs}`) & Section 4 (`\label{sec:overview}`):
    `VectorLattice.IsSigmaLebesgue`, `WithSeminorms.toIsLocallySolidVectorLattice`,
    `HasSolidNorm.toIsLocallySolidVectorLattice`, `VectorLattice.uniformContinuous_abs`,
    `VectorLattice.uniformContinuous_sup`, `VectorLattice.uniformContinuous_inf`,
    `UniformSpace.Completion.instLattice`, `UniformSpace.Completion.instIsOrderedAddMonoid`,
    `UniformSpace.Completion.instPosSMulMono`,
    `UniformSpace.Completion.instIsLocallySolidVectorLattice`,
    `Seminorm.completion_le_of_abs_le`, `Seminorm.completion_le_of_nonneg_of_le`.
-/

@[expose] public section

open Filter Set Topology
open scoped Uniformity

namespace Papers.arxiv_2608_07388

namespace VectorLattice

/-! ### Locally Solid and Locally Convex-Solid Vector Lattices -/

section LocallySolid

/-- A topological lattice-ordered commutative group `X` is *locally solid* if the neighborhood
filter `𝓝 0` admits a basis of solid neighborhoods of `0`. -/
class IsLocallySolidVectorLattice (X : Type*) [AddCommGroup X] [Lattice X]
    [TopologicalSpace X] : Prop where
  /-- The neighborhood filter at `0` has a basis of solid neighborhoods of `0`. -/
  nhds_zero_basis_isSolid :
    (𝓝 (0 : X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 0 ∧ LatticeOrderedAddCommGroup.IsSolid U) id

/-- Definitional unfolding of `VectorLattice.IsLocallySolidVectorLattice`. -/
theorem isLocallySolidVectorLattice_def (X : Type*) [AddCommGroup X] [Lattice X]
    [TopologicalSpace X] :
    IsLocallySolidVectorLattice X =
      (𝓝 (0 : X)).HasBasis
        (fun U : Set X ↦ U ∈ 𝓝 0 ∧ LatticeOrderedAddCommGroup.IsSolid U) id :=
  propext ⟨fun h ↦ h.nhds_zero_basis_isSolid, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `VectorLattice.IsLocallySolidVectorLattice`. -/
@[simp, grind =]
theorem isLocallySolidVectorLattice_iff (X : Type*) [AddCommGroup X] [Lattice X]
    [TopologicalSpace X] :
    IsLocallySolidVectorLattice X ↔
      (𝓝 (0 : X)).HasBasis
        (fun U : Set X ↦ U ∈ 𝓝 0 ∧ LatticeOrderedAddCommGroup.IsSolid U) id :=
  ⟨fun h ↦ h.nhds_zero_basis_isSolid, fun h ↦ ⟨h⟩⟩

/-- A real vector lattice equipped with a locally solid and locally convex topology is a *locally
convex-solid vector lattice*. -/
class IsLocallyConvexSolidVectorLattice (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X]
    [TopologicalSpace X] : Prop extends IsLocallySolidVectorLattice X, LocallyConvexSpace ℝ X

/-- Definitional unfolding of `VectorLattice.IsLocallyConvexSolidVectorLattice`. -/
theorem isLocallyConvexSolidVectorLattice_def (X : Type*) [AddCommGroup X] [Lattice X]
    [Module ℝ X] [TopologicalSpace X] :
    IsLocallyConvexSolidVectorLattice X =
      (IsLocallySolidVectorLattice X ∧ LocallyConvexSpace ℝ X) :=
  propext ⟨fun h ↦ ⟨h.toIsLocallySolidVectorLattice, h.toLocallyConvexSpace⟩,
    fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Unfolding characterization of `VectorLattice.IsLocallyConvexSolidVectorLattice`. -/
@[grind =]
theorem isLocallyConvexSolidVectorLattice_iff (X : Type*) [AddCommGroup X] [Lattice X]
    [Module ℝ X] [TopologicalSpace X] :
    IsLocallyConvexSolidVectorLattice X ↔
      IsLocallySolidVectorLattice X ∧ LocallyConvexSpace ℝ X :=
  ⟨fun h ↦ ⟨h.toIsLocallySolidVectorLattice, h.toLocallyConvexSpace⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

end LocallySolid

end VectorLattice

namespace WithSeminorms

/-- A topology on a real vector lattice generated by a family of lattice seminorms (monotone under
`|x| ≤ |y|`) is locally solid. -/
theorem toIsLocallySolidVectorLattice {ι X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [TopologicalSpace X] {p : ι → Seminorm ℝ X} (hp : WithSeminorms p)
    (hsolid : ∀ i x y, |x| ≤ |y| → p i x ≤ p i y) :
    VectorLattice.IsLocallySolidVectorLattice X where
  nhds_zero_basis_isSolid := by
    refine hp.hasBasis_zero_ball.to_hasBasis (fun sr hsr ↦ ?_) fun U hU ↦ ?_
    · refine ⟨(sr.1.sup p).ball 0 sr.2, ⟨hp.hasBasis_zero_ball.mem_of_mem hsr, ?_⟩, Subset.rfl⟩
      rw [Seminorm.ball_finset_sup_eq_iInter p sr.1 0 hsr]
      intro x hx y hyx
      simp only [Set.mem_iInter, Seminorm.mem_ball_zero] at hx ⊢
      intro i hi
      exact (hsolid i y x hyx).trans_lt (hx i hi)
    · exact hp.hasBasis_zero_ball.mem_iff.mp hU.1

/-- A topology on a real vector lattice generated by a family of lattice seminorms is locally
convex-solid. -/
theorem toIsLocallyConvexSolidVectorLattice {ι X : Type*} [AddCommGroup X] [Lattice X]
    [Module ℝ X] [TopologicalSpace X] {p : ι → Seminorm ℝ X} (hp : WithSeminorms p)
    (hsolid : ∀ i x y, |x| ≤ |y| → p i x ≤ p i y) :
    VectorLattice.IsLocallyConvexSolidVectorLattice X :=
  @VectorLattice.IsLocallyConvexSolidVectorLattice.mk X _ _ _ _
    (WithSeminorms.toIsLocallySolidVectorLattice hp hsolid) hp.toLocallyConvexSpace

end WithSeminorms

namespace HasSolidNorm

/-- Every normed lattice-ordered group with a solid norm is a locally solid vector lattice. -/
instance (priority := 100) toIsLocallySolidVectorLattice {X : Type*} [NormedAddCommGroup X]
    [Lattice X] [HasSolidNorm X] : VectorLattice.IsLocallySolidVectorLattice X where
  nhds_zero_basis_isSolid := by
    refine Metric.nhds_basis_ball.to_hasBasis (fun r hr ↦ ?_) fun U hU ↦ ?_
    · exact ⟨Metric.ball 0 r,
        ⟨Metric.ball_mem_nhds 0 hr, LatticeOrderedAddCommGroup.isSolid_ball r⟩, Subset.rfl⟩
    · exact Metric.nhds_basis_ball.mem_iff.mp hU.1

end HasSolidNorm

namespace VectorLattice

/-! ### Solid Interior, Riesz Decomposition for Moduli, and Convex Solid Basis -/

section SolidInterior

/-- The *solid interior* of a subset `S` of a lattice-ordered group, consisting of those
`x ∈ S` whose symmetric order interval `[-|x|, |x|]` is contained in `S`. -/
def solidInterior {X : Type*} [AddCommGroup X] [Lattice X] (S : Set X) : Set X :=
  {x ∈ S | Set.Icc (-|x|) |x| ⊆ S}

/-- Definitional unfolding of `VectorLattice.solidInterior`. -/
theorem solidInterior_def {X : Type*} [AddCommGroup X] [Lattice X] (S : Set X) :
    solidInterior S = {x ∈ S | Set.Icc (-|x|) |x| ⊆ S} := rfl

/-- Membership characterization for `VectorLattice.solidInterior`. -/
@[simp, grind =]
theorem mem_solidInterior_iff {X : Type*} [AddCommGroup X] [Lattice X] {S : Set X} {x : X} :
    x ∈ solidInterior S ↔ x ∈ S ∧ Set.Icc (-|x|) |x| ⊆ S := Iff.rfl

/-- The solid interior of `S` is contained in `S`. -/
theorem solidInterior_subset {X : Type*} [AddCommGroup X] [Lattice X] (S : Set X) :
    solidInterior S ⊆ S := fun _ hx ↦ hx.1

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

/-- The solid interior of any set `S` is solid. -/
theorem isSolid_solidInterior (S : Set X) :
    LatticeOrderedAddCommGroup.IsSolid (solidInterior S) := by
  intro x hx y hyx
  refine ⟨hx.2 ⟨neg_le.mp ((neg_le_abs y).trans hyx), (le_abs_self y).trans hyx⟩, fun z hz ↦ ?_⟩
  exact hx.2 ⟨(neg_le_neg hyx).trans hz.1, hz.2.trans hyx⟩

/-- Every solid subset `T ⊆ S` is contained in `solidInterior S`. -/
theorem subset_solidInterior_of_isSolid {S T : Set X}
    (hT : LatticeOrderedAddCommGroup.IsSolid T) (hTS : T ⊆ S) :
    T ⊆ solidInterior S := fun _ hx ↦
  ⟨hTS hx, fun _ hy ↦ hTS (hT hx (abs_le'.mpr ⟨hy.2, neg_le.mp hy.1⟩))⟩

/-- **Riesz decomposition for moduli**: if `0 ≤ a`, `0 ≤ b`, and `|z| ≤ a + b` in a
lattice-ordered commutative group, then `z = w₁ + w₂` for some `w₁, w₂` with `|w₁| ≤ a` and
`|w₂| ≤ b`. -/
theorem exists_add_eq_abs_le {a b z : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : |z| ≤ a + b) :
    ∃ w₁ w₂ : X, z = w₁ + w₂ ∧ |w₁| ≤ a ∧ |w₂| ≤ b := by
  let w₁ : X := (z ⊓ a) ⊔ (-a)
  let w₂ : X := z - w₁
  refine ⟨w₁, w₂, (add_sub_cancel w₁ z).symm, abs_le'.mpr ⟨?_, ?_⟩, abs_le'.mpr ⟨?_, ?_⟩⟩
  · exact sup_le inf_le_right ((neg_nonpos.mpr ha).trans ha)
  · exact neg_le.mp le_sup_right
  · have hzb : z - b ≤ w₁ := by
      refine le_sup_of_le_left (le_inf (sub_le_self z hb) ?_)
      exact sub_le_iff_le_add.mpr ((le_abs_self z).trans hz)
    exact sub_le_comm.mp hzb
  · have hw₁_le : w₁ ≤ z + b := by
      refine sup_le (inf_le_left.trans (le_add_of_nonneg_right hb)) ?_
      have hneg_z : -z - b ≤ a := sub_le_iff_le_add.mpr ((neg_le_abs z).trans hz)
      have hneg_a : -a ≤ -(-z - b) := neg_le_neg hneg_z
      rwa [show -(-z - b) = z + b by abel] at hneg_a
    have hsub_neg : -(z - w₁) = w₁ - z := by abel
    rw [show w₂ = z - w₁ from rfl, hsub_neg]
    exact sub_le_iff_le_add'.mpr hw₁_le

end SolidInterior

section ConvexSolid

/-- The solid interior of a convex set in a real vector lattice is convex. -/
theorem convex_solidInterior {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] {C : Set X} (hC : Convex ℝ C) :
    Convex ℝ (solidInterior C) := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb hab ↦ ?_
  refine ⟨hC hx.1 hy.1 ha.le hb.le hab, fun z hz ↦ ?_⟩
  have hzab : |z| ≤ a • |x| + b • |y| := by
    calc |z| ≤ |a • x + b • y| := abs_le'.mpr ⟨hz.2, neg_le.mp hz.1⟩
      _ ≤ |a • x| + |b • y| := abs_add_le _ _
      _ = a • |x| + b • |y| := by
        rw [VectorLattice.abs_smul, VectorLattice.abs_smul, abs_of_pos ha, abs_of_pos hb]
  obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := exists_add_eq_abs_le
    (smul_nonneg ha.le (abs_nonneg x)) (smul_nonneg hb.le (abs_nonneg y)) hzab
  have hw₁_mem : a⁻¹ • w₁ ∈ solidInterior C := isSolid_solidInterior C hx <| by
    rw [VectorLattice.abs_smul, abs_of_pos (inv_pos.mpr ha)]
    calc a⁻¹ • |w₁| ≤ a⁻¹ • (a • |x|) := smul_le_smul_of_nonneg_left hw₁ (inv_pos.mpr ha).le
      _ = |x| := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hw₂_mem : b⁻¹ • w₂ ∈ solidInterior C := isSolid_solidInterior C hy <| by
    rw [VectorLattice.abs_smul, abs_of_pos (inv_pos.mpr hb)]
    calc b⁻¹ • |w₂| ≤ b⁻¹ • (b • |y|) := smul_le_smul_of_nonneg_left hw₂ (inv_pos.mpr hb).le
      _ = |y| := by rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have hcomb : w₁ + w₂ = a • (a⁻¹ • w₁) + b • (b⁻¹ • w₂) := by
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  rw [hcomb]
  exact hC (solidInterior_subset C hw₁_mem) (solidInterior_subset C hw₂_mem) ha.le hb.le hab

/-- In a locally solid and locally convex real vector lattice, `0` admits a neighborhood basis of
sets that are both convex and solid. -/
theorem hasBasis_convex_solid {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [TopologicalSpace X] [IsLocallySolidVectorLattice X]
    [LocallyConvexSpace ℝ X] :
    (𝓝 (0 : X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 0 ∧ Convex ℝ U ∧ LatticeOrderedAddCommGroup.IsSolid U) id := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨V, hV, hVU⟩ ↦ mem_of_superset hV.1 hVU⟩⟩
  obtain ⟨S, ⟨hS_nhds, _⟩, hSU⟩ :=
    IsLocallySolidVectorLattice.nhds_zero_basis_isSolid.mem_iff.mp hU
  obtain ⟨C, ⟨hC_nhds, hC_conv⟩, hCS⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ X).mem_iff.mp hS_nhds
  obtain ⟨S', ⟨hS'_nhds, hS'_solid⟩, hS'C⟩ :=
    IsLocallySolidVectorLattice.nhds_zero_basis_isSolid.mem_iff.mp hC_nhds
  refine ⟨solidInterior C, ⟨mem_of_superset hS'_nhds ?_, ?_, ?_⟩, ?_⟩
  · exact subset_solidInterior_of_isSolid hS'_solid hS'C
  · exact convex_solidInterior hC_conv
  · exact isSolid_solidInterior C
  · exact (solidInterior_subset C).trans (hCS.trans hSU)

/-- Dot-notation form of `VectorLattice.hasBasis_convex_solid` for a
`VectorLattice.IsLocallyConvexSolidVectorLattice`. -/
theorem IsLocallyConvexSolidVectorLattice.hasBasis_convex_solid {X : Type*} [AddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [TopologicalSpace X]
    [IsLocallyConvexSolidVectorLattice X] :
    (𝓝 (0 : X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 0 ∧ Convex ℝ U ∧ LatticeOrderedAddCommGroup.IsSolid U) id :=
  VectorLattice.hasBasis_convex_solid

end ConvexSolid

/-! ### $\sigma$-Lebesgue Topological Vector Lattices -/

section SigmaLebesgue

/-- A sequence `x : ℕ → X` decreases to `a : X` (`x ↓ a`) if it is antitone and `a` is the
greatest lower bound of its range. -/
structure TendstoDown {X : Type*} [Preorder X] (x : ℕ → X) (a : X) : Prop where
  /-- The sequence is antitone (decreasing). -/
  antitone : Antitone x
  /-- `a` is the greatest lower bound of the range of `x`. -/
  isGLB : IsGLB (Set.range x) a

/-- Every term of a sequence decreasing to `0` is nonnegative. -/
theorem TendstoDown.nonneg {X : Type*} [Preorder X] [Zero X] {x : ℕ → X} (hx : TendstoDown x 0)
    (n : ℕ) : 0 ≤ x n :=
  hx.isGLB.1 ⟨n, rfl⟩

/-- A topological lattice-ordered commutative group `X` is *$\sigma$-Lebesgue* if every sequence
decreasing to `0` (`TendstoDown x 0`) converges to `0` in the topology. -/
class IsSigmaLebesgue (X : Type*) [AddCommGroup X] [Lattice X] [TopologicalSpace X] : Prop where
  /-- Every sequence decreasing to `0` converges to `0` in `X`. -/
  tendsto_zero_of_tendstoDown :
    ∀ ⦃x : ℕ → X⦄, TendstoDown x 0 → Filter.Tendsto x Filter.atTop (𝓝 0)

/-- Definitional unfolding of `VectorLattice.IsSigmaLebesgue`. -/
theorem isSigmaLebesgue_def (X : Type*) [AddCommGroup X] [Lattice X] [TopologicalSpace X] :
    IsSigmaLebesgue X =
      (∀ ⦃x : ℕ → X⦄, TendstoDown x 0 → Filter.Tendsto x Filter.atTop (𝓝 0)) :=
  propext ⟨fun h ↦ h.tendsto_zero_of_tendstoDown, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `VectorLattice.IsSigmaLebesgue`. -/
@[simp, grind =]
theorem isSigmaLebesgue_iff (X : Type*) [AddCommGroup X] [Lattice X] [TopologicalSpace X] :
    IsSigmaLebesgue X ↔
      ∀ ⦃x : ℕ → X⦄, TendstoDown x 0 → Filter.Tendsto x Filter.atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_tendstoDown, fun h ↦ ⟨h⟩⟩

/-- Any topological lattice-ordered group whose topology satisfies `InfConvergenceClass` is
$\sigma$-Lebesgue. -/
instance (priority := 100) IsSigmaLebesgue.of_infConvergenceClass (X : Type*) [AddCommGroup X]
    [Lattice X] [TopologicalSpace X] [InfConvergenceClass X] : IsSigmaLebesgue X where
  tendsto_zero_of_tendstoDown _ hx := tendsto_atTop_isGLB hx.antitone hx.isGLB

end SigmaLebesgue

/-! ### Uniform Continuity of Lattice Operations in Locally Solid Groups -/

section UniformContinuity

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [UniformSpace X] [IsUniformAddGroup X] [IsLocallySolidVectorLattice X]

/-- In a locally solid uniform lattice-ordered group, the modulus map `|·|` is uniformly
continuous. -/
theorem uniformContinuous_abs : UniformContinuous (fun x : X ↦ |x|) := by
  have hbasis := IsLocallySolidVectorLattice.nhds_zero_basis_isSolid (X := X)
  rw [(hbasis.uniformity_of_nhds_zero).uniformContinuous_iff (hbasis.uniformity_of_nhds_zero)]
  rintro U ⟨hU_nhds, hU_solid⟩
  refine ⟨U, ⟨hU_nhds, hU_solid⟩, fun a b hab ↦ ?_⟩
  exact hU_solid hab (abs_abs_sub_abs_le b a)

/-- In a locally solid uniform lattice-ordered group, binary supremum `⊔` is uniformly continuous.
-/
theorem uniformContinuous_sup : UniformContinuous (fun p : X × X ↦ p.1 ⊔ p.2) := by
  have hbasis := IsLocallySolidVectorLattice.nhds_zero_basis_isSolid (X := X)
  rw [UniformContinuous, (hbasis.uniformity_of_nhds_zero).tendsto_right_iff]
  rintro U ⟨hU_nhds, hU_solid⟩
  obtain ⟨W, hW_nhds, hW_half⟩ := exists_nhds_zero_half hU_nhds
  obtain ⟨V, ⟨hV_nhds, hV_solid⟩, hVW⟩ := hbasis.mem_iff.mp hW_nhds
  have hV_mem : {p : X × X | p.2 - p.1 ∈ V} ∈ 𝓤 X :=
    hbasis.uniformity_of_nhds_zero.mem_of_mem ⟨hV_nhds, hV_solid⟩
  have hV1 : {q : (X × X) × (X × X) | q.2.1 - q.1.1 ∈ V} ∈ 𝓤 (X × X) := by
    rw [uniformity_prod]
    exact Filter.mem_inf_of_left ⟨{p : X × X | p.2 - p.1 ∈ V}, hV_mem, fun _ h ↦ h⟩
  have hV2 : {q : (X × X) × (X × X) | q.2.2 - q.1.2 ∈ V} ∈ 𝓤 (X × X) := by
    rw [uniformity_prod]
    exact Filter.mem_inf_of_right ⟨{p : X × X | p.2 - p.1 ∈ V}, hV_mem, fun _ h ↦ h⟩
  filter_upwards [hV1, hV2] with q hq1 hq2
  have h1_abs : |q.2.1 - q.1.1| ∈ V := hV_solid hq1 (by rw [abs_abs])
  have h2_abs : |q.2.2 - q.1.2| ∈ V := hV_solid hq2 (by rw [abs_abs])
  have hsum : |q.2.1 - q.1.1| + |q.2.2 - q.1.2| ∈ U :=
    hW_half _ (hVW h1_abs) _ (hVW h2_abs)
  have hle : |(q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2)| ≤ |(|q.2.1 - q.1.1| + |q.2.2 - q.1.2|)| := by
    nth_rw 2 [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    calc |(q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2)|
        = |((q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.2.2)) + ((q.1.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2))| := by
          abel_nf
      _ ≤ |(q.2.1 ⊔ q.2.2) - (q.1.1 ⊔ q.2.2)| + |(q.1.1 ⊔ q.2.2) - (q.1.1 ⊔ q.1.2)| :=
          abs_add_le _ _
      _ ≤ |q.2.1 - q.1.1| + |q.2.2 - q.1.2| := by
          refine add_le_add (abs_sup_sub_sup_le_abs q.2.1 q.1.1 q.2.2) ?_
          simpa only [sup_comm] using abs_sup_sub_sup_le_abs q.2.2 q.1.2 q.1.1
  exact hU_solid hsum hle

/-- In a locally solid uniform lattice-ordered group, binary infimum `⊓` is uniformly continuous.
-/
theorem uniformContinuous_inf : UniformContinuous (fun p : X × X ↦ p.1 ⊓ p.2) := by
  have heq : (fun p : X × X ↦ p.1 ⊓ p.2) =
      (fun x : X ↦ -x) ∘ (fun p : X × X ↦ p.1 ⊔ p.2) ∘
        Prod.map (fun x : X ↦ -x) (fun x : X ↦ -x) := by
    ext p
    simp [neg_sup]
  rw [heq]
  exact uniformContinuous_neg.comp
    (uniformContinuous_sup.comp (uniformContinuous_neg.prodMap uniformContinuous_neg))

end UniformContinuity

end VectorLattice

/-! ### Completion of a Locally Convex-Solid Vector Lattice -/

namespace UniformSpace.Completion

open _root_.UniformSpace (Completion)
open _root_.UniformSpace.Completion
open Papers.arxiv_2608_07388.VectorLattice

section LatticeCompletion

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [UniformSpace X] [IsUniformAddGroup X] [IsLocallySolidVectorLattice X]

private lemma coe_map₂_sup (a b : X) :
    ((a ⊔ b : X) : Completion X) = Completion.map₂ (· ⊔ ·) (a : Completion X) b :=
  (Completion.map₂_coe_coe a b (· ⊔ ·) uniformContinuous_sup).symm

private lemma coe_map₂_inf (a b : X) :
    ((a ⊓ b : X) : Completion X) = Completion.map₂ (· ⊓ ·) (a : Completion X) b :=
  (Completion.map₂_coe_coe a b (· ⊓ ·) uniformContinuous_inf).symm

/-- Lattice structure on `UniformSpace.Completion X` obtained by uniformly extending `⊔` and `⊓`.
-/
noncomputable scoped instance instLattice : Lattice (Completion X) :=
  @Lattice.mk' (Completion X) ⟨Completion.map₂ (· ⊔ ·)⟩ ⟨Completion.map₂ (· ⊓ ·)⟩
    (fun x y ↦ Completion.induction_on₂ x y
      (isClosed_eq (continuous_map₂ continuous_fst continuous_snd)
        (continuous_map₂ continuous_snd continuous_fst))
      fun a b ↦ by
        change Completion.map₂ (· ⊔ ·) (a : Completion X) b =
          Completion.map₂ (· ⊔ ·) (b : Completion X) a
        rw [← coe_map₂_sup, ← coe_map₂_sup, sup_comm])
    (fun x y z ↦ Completion.induction_on₃ x y z
      (isClosed_eq
        (continuous_map₂ (continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (continuous_map₂ continuous_fst
          (continuous_map₂ (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun a b c ↦ by
        change Completion.map₂ (· ⊔ ·) (Completion.map₂ (· ⊔ ·) (a : Completion X) b) c =
          Completion.map₂ (· ⊔ ·) (a : Completion X) (Completion.map₂ (· ⊔ ·) (b : Completion X) c)
        rw [← coe_map₂_sup, ← coe_map₂_sup, ← coe_map₂_sup, ← coe_map₂_sup, sup_assoc])
    (fun x y ↦ Completion.induction_on₂ x y
      (isClosed_eq (continuous_map₂ continuous_fst continuous_snd)
        (continuous_map₂ continuous_snd continuous_fst))
      fun a b ↦ by
        change Completion.map₂ (· ⊓ ·) (a : Completion X) b =
          Completion.map₂ (· ⊓ ·) (b : Completion X) a
        rw [← coe_map₂_inf, ← coe_map₂_inf, inf_comm])
    (fun x y z ↦ Completion.induction_on₃ x y z
      (isClosed_eq
        (continuous_map₂ (continuous_map₂ continuous_fst (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (continuous_map₂ continuous_fst
          (continuous_map₂ (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun a b c ↦ by
        change Completion.map₂ (· ⊓ ·) (Completion.map₂ (· ⊓ ·) (a : Completion X) b) c =
          Completion.map₂ (· ⊓ ·) (a : Completion X) (Completion.map₂ (· ⊓ ·) (b : Completion X) c)
        rw [← coe_map₂_inf, ← coe_map₂_inf, ← coe_map₂_inf, ← coe_map₂_inf, inf_assoc])
    (fun x y ↦ Completion.induction_on₂ x y
      (isClosed_eq
        (continuous_map₂ continuous_fst (continuous_map₂ continuous_fst continuous_snd))
        continuous_fst)
      fun a b ↦ by
        change Completion.map₂ (· ⊔ ·) (a : Completion X)
          (Completion.map₂ (· ⊓ ·) (a : Completion X) b) = (a : Completion X)
        rw [← coe_map₂_inf, ← coe_map₂_sup, sup_inf_self])
    (fun x y ↦ Completion.induction_on₂ x y
      (isClosed_eq
        (continuous_map₂ continuous_fst (continuous_map₂ continuous_fst continuous_snd))
        continuous_fst)
      fun a b ↦ by
        change Completion.map₂ (· ⊓ ·) (a : Completion X)
          (Completion.map₂ (· ⊔ ·) (a : Completion X) b) = (a : Completion X)
        rw [← coe_map₂_sup, ← coe_map₂_inf, inf_sup_self])

/-- Joint continuity of binary supremum on `UniformSpace.Completion X`. -/
scoped instance instContinuousSup : ContinuousSup (Completion X) where
  continuous_sup := continuous_map₂ continuous_fst continuous_snd

/-- Joint continuity of binary infimum on `UniformSpace.Completion X`. -/
scoped instance instContinuousInf : ContinuousInf (Completion X) where
  continuous_inf := continuous_map₂ continuous_fst continuous_snd

/-- `UniformSpace.Completion X` is a topological lattice. -/
scoped instance instTopologicalLattice : TopologicalLattice (Completion X) :=
  TopologicalLattice.mk

/-- The canonical embedding `X → UniformSpace.Completion X` preserves binary suprema. -/
@[scoped simp, scoped norm_cast]
theorem coe_sup (a b : X) : ((a ⊔ b : X) : Completion X) = (a : Completion X) ⊔ b :=
  coe_map₂_sup a b

/-- The canonical embedding `X → UniformSpace.Completion X` preserves binary infima. -/
@[scoped simp, scoped norm_cast]
theorem coe_inf (a b : X) : ((a ⊓ b : X) : Completion X) = (a : Completion X) ⊓ b :=
  coe_map₂_inf a b

/-- The canonical embedding `X → UniformSpace.Completion X` preserves lattice modulus `|·|`. -/
@[scoped simp, scoped norm_cast]
theorem coe_abs (a : X) : ((|a| : X) : Completion X) = |(a : Completion X)| := by
  change ((a ⊔ -a : X) : Completion X) = (a : Completion X) ⊔ -(a : Completion X)
  rw [coe_sup, coe_neg]

/-- In a `T0Space` locally solid uniform lattice-ordered group, the embedding into
`UniformSpace.Completion X` is an order embedding. -/
@[scoped simp, scoped norm_cast]
theorem coe_le_coe [T0Space X] {a b : X} : (a : Completion X) ≤ b ↔ a ≤ b := by
  rw [← sup_eq_right, ← coe_sup, coe_inj, sup_eq_right]

/-- `UniformSpace.Completion X` is an ordered additive commutative group under the extended lattice
order. -/
scoped instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Completion X) :=
  have hadd_sup : ∀ c a b : Completion X, (c + a) ⊔ (c + b) = c + (a ⊔ b) :=
    fun c a b ↦ Completion.induction_on₃ c a b
      (isClosed_eq
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).sup
          (continuous_fst.add (continuous_snd.comp continuous_snd)))
        (continuous_fst.add
          ((continuous_fst.comp continuous_snd).sup (continuous_snd.comp continuous_snd))))
      fun c' a' b' ↦ by
        rw [← coe_add, ← coe_add, ← coe_sup, ← coe_sup, ← coe_add, add_sup]
  { add_le_add_left := fun a b hab c ↦ by
      rw [add_comm a c, add_comm b c, ← sup_eq_right]
      rw [← sup_eq_right] at hab
      rw [hadd_sup, hab]
    add_le_add_right := fun a b hab c ↦ by
      rw [← sup_eq_right] at hab ⊢
      rw [hadd_sup, hab] }

/-- `UniformSpace.Completion X` has order-closed topology. -/
scoped instance instOrderClosedTopology : OrderClosedTopology (Completion X) where
  isClosed_le' := by
    have hEq : {p : Completion X × Completion X | p.1 ≤ p.2} =
        {p : Completion X × Completion X | p.1 ⊔ p.2 = p.2} := by
      ext p
      exact (sup_eq_right (a := p.1) (b := p.2)).symm
    rw [hEq]
    exact isClosed_eq (continuous_fst.sup continuous_snd) continuous_snd

/-- Nonnegative scalar multiplication is monotone on `UniformSpace.Completion X`. -/
scoped instance instPosSMulMono {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [Module 𝕜 X]
    [PosSMulMono 𝕜 X] [UniformContinuousConstSMul 𝕜 X] : PosSMulMono 𝕜 (Completion X) where
  smul_le_smul_of_nonneg_left r hr x y hxy := by
    have hpos : ∀ z : Completion X, (0 : Completion X) ≤ r • (z ⊔ 0) := fun z ↦
      Completion.induction_on z
        (isClosed_le continuous_const ((continuous_id.sup continuous_const).const_smul r))
        fun a ↦ by
          rw [← coe_zero, ← coe_sup, ← coe_smul]
          change (0 : Completion X) ⊔ ↑(r • (a ⊔ 0)) = ↑(r • (a ⊔ 0))
          rw [← coe_zero, ← coe_sup,
            sup_eq_right.mpr (smul_nonneg hr (le_sup_right : (0 : X) ≤ a ⊔ 0))]
    have hdiff : (0 : Completion X) ≤ y - x := sub_nonneg.mpr hxy
    have hsmul : (0 : Completion X) ≤ r • (y - x) := by
      simpa [sup_eq_left.mpr hdiff] using hpos (y - x)
    rw [smul_sub, sub_nonneg] at hsmul
    exact hsmul

/-- The uniform completion `UniformSpace.Completion X` of a locally solid uniform lattice-ordered
group is again locally solid. -/
scoped instance instIsLocallySolidVectorLattice :
    IsLocallySolidVectorLattice (Completion X) where
  nhds_zero_basis_isSolid := by
    have hbasis :=
      (IsLocallySolidVectorLattice.nhds_zero_basis_isSolid (X := X)).hasBasis_of_isDenseInducing
        (UniformSpace.Completion.isDenseInducing_coe (α := X))
    rw [coe_zero] at hbasis
    refine hbasis.to_hasBasis (fun U hU ↦ ?_) fun V hV ↦ hbasis.mem_iff.mp hV.1
    refine ⟨closure (((↑) : X → Completion X) '' U), ⟨hbasis.mem_of_mem hU, ?_⟩, Subset.rfl⟩
    intro y hy x hxy
    let Φ : Completion X × Completion X → Completion X := fun p ↦ (p.1 ⊓ |p.2|) ⊔ (-|p.2|)
    have habs_cont : Continuous (fun z : Completion X ↦ |z|) := continuous_id.sup continuous_neg
    have hΦ_cont : Continuous Φ :=
      ((continuous_fst.inf (habs_cont.comp continuous_snd)).sup
        (habs_cont.comp continuous_snd).neg)
    have h1 : x ≤ |y| := (le_abs_self x).trans hxy
    have h2 : -|y| ≤ x := neg_le.mp ((neg_le_abs x).trans hxy)
    have hΦxy : Φ (x, y) = x := by
      dsimp [Φ]
      rw [inf_eq_left.mpr h1, sup_eq_left.mpr h2]
    have hmaps : MapsTo Φ ((Set.range ((↑) : X → Completion X)) ×ˢ (((↑) : X → Completion X) '' U))
        (((↑) : X → Completion X) '' U) := by
      rintro ⟨_, _⟩ ⟨⟨b, rfl⟩, ⟨a, haU, rfl⟩⟩
      let c : X := (b ⊓ |a|) ⊔ (-|a|)
      have hcU : c ∈ U := hU.2 haU <| abs_le'.mpr
        ⟨sup_le inf_le_right ((neg_nonpos.mpr (abs_nonneg a)).trans (abs_nonneg a)),
          by rw [neg_sup, neg_neg]; exact inf_le_right⟩
      refine ⟨c, hcU, ?_⟩
      dsimp [Φ, c]
      simp only [coe_sup, coe_inf, coe_neg, coe_abs]
    have hxy_mem : (x, y) ∈ closure ((Set.range ((↑) : X → Completion X)) ×ˢ
        (((↑) : X → Completion X) '' U)) := by
      rw [closure_prod_eq, denseRange_coe.closure_range]
      exact ⟨mem_univ x, hy⟩
    exact hΦxy ▸ hmaps.closure hΦ_cont hxy_mem

end LatticeCompletion

section LocallyConvexCompletion

/-- The uniform completion of a locally convex space with `UniformContinuousConstSMul ℝ X` is
locally convex. -/
scoped instance instLocallyConvexSpace {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [UniformContinuousConstSMul ℝ X] [LocallyConvexSpace ℝ X] :
    LocallyConvexSpace ℝ (Completion X) := by
  have hbasis := (LocallyConvexSpace.convex_basis_zero ℝ X).hasBasis_of_isDenseInducing
    (UniformSpace.Completion.isDenseInducing_coe (α := X))
  rw [coe_zero] at hbasis
  refine LocallyConvexSpace.ofBasisZero ℝ (Completion X) _ _ hbasis fun U hU ↦ ?_
  have hlin : Convex ℝ (((↑) : X → Completion X) '' U) :=
    hU.2.linear_image (toComplL : X →L[ℝ] Completion X).toLinearMap
  exact hlin.closure

/-- The uniform completion of a locally convex-solid real vector lattice is locally convex-solid.
-/
scoped instance instIsLocallyConvexSolidVectorLattice {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X]
    [UniformContinuousConstSMul ℝ X] [IsLocallyConvexSolidVectorLattice X] :
    IsLocallyConvexSolidVectorLattice (Completion X) where

end LocallyConvexCompletion

end UniformSpace.Completion

/-! ### Continuous Lattice Seminorms on the Completion -/

namespace Seminorm

open scoped Papers.arxiv_2608_07388.UniformSpace.Completion

section CompletionLatticeSeminorm

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X] [UniformContinuousConstSMul ℝ X]
  [VectorLattice.IsLocallySolidVectorLattice X]

/-- The continuous extension `q.completion hq` of a continuous lattice seminorm `q` on `X` is a
lattice seminorm on `UniformSpace.Completion X`. -/
theorem completion_le_of_abs_le {q : Seminorm ℝ X}
    (hq_solid : ∀ x y : X, |x| ≤ |y| → q x ≤ q y) (hq : Continuous q)
    {x y : UniformSpace.Completion X} (hxy : |x| ≤ |y|) :
    q.completion hq x ≤ q.completion hq y := by
  let Φ : UniformSpace.Completion X × UniformSpace.Completion X → UniformSpace.Completion X :=
    fun p ↦ (p.1 ⊓ |p.2|) ⊔ (-|p.2|)
  have habs_cont : Continuous (fun z : UniformSpace.Completion X ↦ |z|) :=
    continuous_id.sup continuous_neg
  have hΦ_cont : Continuous Φ :=
    ((continuous_fst.inf (habs_cont.comp continuous_snd)).sup
      (habs_cont.comp continuous_snd).neg)
  have hle_all : ∀ u v : UniformSpace.Completion X,
      q.completion hq (Φ (u, v)) ≤ q.completion hq v := fun u v ↦ by
    induction u, v using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_le ((q.continuous_completion hq).comp hΦ_cont)
        ((q.continuous_completion hq).comp continuous_snd)
    | ih a b =>
      have hc : |((a ⊓ |b|) ⊔ (-|b|))| ≤ |b| := abs_le'.mpr
        ⟨sup_le inf_le_right ((neg_nonpos.mpr (abs_nonneg b)).trans (abs_nonneg b)),
          by rw [neg_sup, neg_neg]; exact inf_le_right⟩
      have hΦ_coe : Φ ((a : UniformSpace.Completion X), (b : UniformSpace.Completion X)) =
          (((a ⊓ |b|) ⊔ (-|b|) : X) : UniformSpace.Completion X) := by
        dsimp [Φ]
        simp only [UniformSpace.Completion.coe_sup, UniformSpace.Completion.coe_inf,
          UniformSpace.Completion.coe_neg, UniformSpace.Completion.coe_abs]
      rw [hΦ_coe, q.completion_coe hq, q.completion_coe hq]
      exact hq_solid ((a ⊓ |b|) ⊔ (-|b|)) b hc
  have h1 : x ≤ |y| := (le_abs_self x).trans hxy
  have h2 : -|y| ≤ x := neg_le.mp ((neg_le_abs x).trans hxy)
  have hΦxy : Φ (x, y) = x := by
    dsimp [Φ]
    rw [inf_eq_left.mpr h1, sup_eq_left.mpr h2]
  simpa only [hΦxy] using hle_all x y

/-- The continuous extension `q.completion hq` of a continuous lattice seminorm `q` on `X` is
monotone on nonnegative elements of `UniformSpace.Completion X`. -/
theorem completion_le_of_nonneg_of_le {q : Seminorm ℝ X}
    (hq_solid : ∀ x y : X, |x| ≤ |y| → q x ≤ q y) (hq : Continuous q)
    {x y : UniformSpace.Completion X} (hx : 0 ≤ x) (hxy : x ≤ y) :
    q.completion hq x ≤ q.completion hq y :=
  Seminorm.completion_le_of_abs_le hq_solid hq (abs_le_abs_of_nonneg hx hxy)

end CompletionLatticeSeminorm

end Seminorm

/-! ### Concrete Witnesses -/

namespace VectorLattice

section Witnesses

/-- Positive witness: `ℝ` is a locally solid vector lattice. -/
theorem isLocallySolidVectorLattice_real : IsLocallySolidVectorLattice ℝ := inferInstance

/-- Positive witness: `Fin 2 → ℝ` is a locally solid vector lattice. -/
theorem isLocallySolidVectorLattice_fin_two : IsLocallySolidVectorLattice (Fin 2 → ℝ) :=
  inferInstance

/-- Positive witness: `ℝ` is a locally convex-solid vector lattice. -/
theorem isLocallyConvexSolidVectorLattice_real : IsLocallyConvexSolidVectorLattice ℝ := ⟨⟩

/-- Positive witness: `Fin 2 → ℝ` is a locally convex-solid vector lattice. -/
theorem isLocallyConvexSolidVectorLattice_fin_two :
    IsLocallyConvexSolidVectorLattice (Fin 2 → ℝ) := ⟨⟩

/-- Positive witness: `0 : ℝ` admits a neighborhood basis of convex solid sets. -/
theorem hasBasis_convex_solid_real :
    (𝓝 (0 : ℝ)).HasBasis
      (fun U : Set ℝ ↦ U ∈ 𝓝 0 ∧ Convex ℝ U ∧ LatticeOrderedAddCommGroup.IsSolid U) id :=
  hasBasis_convex_solid

/-- Positive witness: `0 : Fin 2 → ℝ` admits a neighborhood basis of convex solid sets. -/
theorem hasBasis_convex_solid_fin_two :
    (𝓝 (0 : Fin 2 → ℝ)).HasBasis
      (fun U : Set (Fin 2 → ℝ) ↦
        U ∈ 𝓝 0 ∧ Convex ℝ U ∧ LatticeOrderedAddCommGroup.IsSolid U) id :=
  hasBasis_convex_solid

/-- Positive witness: `ℝ` is a $\sigma$-Lebesgue topological vector lattice. -/
theorem isSigmaLebesgue_real : IsSigmaLebesgue ℝ := inferInstance

/-- Positive witness: `Fin 2 → ℝ` is a $\sigma$-Lebesgue topological vector lattice. -/
theorem isSigmaLebesgue_fin_two : IsSigmaLebesgue (Fin 2 → ℝ) := inferInstance

/-- Concrete evaluation of `solidInterior`: the solid interior of `[-1, 2]` in `ℝ` is `[-1, 1]`.
-/
theorem solidInterior_Icc_neg_one_two_real :
    solidInterior (Set.Icc (-1 : ℝ) 2) = Set.Icc (-1 : ℝ) 1 := by
  ext x
  rw [mem_solidInterior_iff]
  constructor
  · rintro ⟨_, hsub⟩
    have hneg : -|x| ∈ Set.Icc (-1 : ℝ) 2 :=
      hsub ⟨le_rfl, (neg_nonpos.mpr (abs_nonneg x)).trans (abs_nonneg x)⟩
    have hpos : |x| ≤ 1 := by linarith [hneg.1]
    exact abs_le.mp hpos
  · intro hx
    have hle : |x| ≤ 1 := abs_le.mpr hx
    refine ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, fun y hy ↦ ?_⟩
    exact ⟨(neg_le_neg hle).trans hy.1, hy.2.trans (hle.trans (by norm_num))⟩

/-- Negative witness: `[-1, 2]` is not solid in `ℝ`. -/
theorem not_isSolid_Icc_neg_one_two_real :
    ¬ LatticeOrderedAddCommGroup.IsSolid (Set.Icc (-1 : ℝ) 2) := by
  intro hsolid
  have hmem : (-2 : ℝ) ∈ Set.Icc (-1 : ℝ) 2 :=
    hsolid (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ Set.Icc (-1 : ℝ) 2) (by norm_num)
  linarith [hmem.1]

end Witnesses

end VectorLattice

end Papers.arxiv_2608_07388
