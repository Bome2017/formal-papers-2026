module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.IwasawaManifold
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Papers.arxiv_2610_34820.LeftInvariantChern
public import Papers.arxiv_2610_34820.MixedType
public import Papers.arxiv_2610_34820.PureTypeI
public import Papers.arxiv_2610_34820.PureTypeII
public import Papers.arxiv_2610_34820.PureTypeIII
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

import PaperLib.Geometry.Lie.UnimodularGroup
import Mathlib.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Compact Two-Step Solvmanifolds and Lie-Algebraic Corollary

Formalizes the Lie-algebraic corollary at the end of Section 5 and the main solvmanifold theorem
(Theorem 1.1) of `arXiv:2610.34820`, together with a compact nonabelian Chern-flat witness on the
Iwasawa manifold `TauCeti.IwasawaContactManifold = Γ \ ComplexHeisenberg`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_34820.cor_unimodular_twoStep_constChernHSC_derived_invariant`:
  Section 5 Corollary (`J𝔤' = 𝔤'` for any unimodular two-step solvable Hermitian Lie algebra with
  constant Chern holomorphic sectional curvature).
- `Papers.arxiv_2610_34820.cor_unimodular_twoStep_constChernHSC_flat`,
  `Papers.arxiv_2610_34820.cor_unimodular_twoStep_constChernHSC_eq_zero`: Lie-algebraic
  Chern flatness (`R = 0`, `H ≡ 0`, and `c = 0` when `Nontrivial L`).
- `Papers.arxiv_2610_34820.quotientMetric`, `Papers.arxiv_2610_34820.quotientComplexStructure`:
  smooth descent of a left-invariant Hermitian structure on `G` to `MulAction.orbitRel.Quotient Γ G`
  for a discrete subgroup `Γ ≤ G`.
- `Papers.arxiv_2610_34820.thm_compact_solvmanifold_of_quotientIsometry`,
  `Papers.arxiv_2610_34820.thm_main`, `Papers.arxiv_2610_34820.thm_main_eq_zero`: Theorem 1.1
  for compact two-step Lie-Hermitian solvmanifolds `M = Γ \ G` (`J𝔤' = 𝔤'`, `H ≡ 0`, `R = 0`, and
  `c = 0` when `Nontrivial (GroupLieAlgebra I G)`).
- `Papers.arxiv_2610_34820.iwasawa_witness_thm_main`,
  `Papers.arxiv_2610_34820.iwasawa_compact_nonabelian_chernFlat`: non-vacuous compact
  nonabelian Chern-flat witness satisfying all hypotheses of `thm_main` and
  `thm_compact_solvmanifold_of_quotientIsometry`.

## Source correspondence

- Section 1 (`arXiv:2610.34820`, Theorem 1.1 `thm:main`):
  `thm_compact_solvmanifold_of_quotientIsometry`, `thm_main`, `thm_main_eq_zero`.
- Section 5 (`arXiv:2610.34820`, Corollary after Proof of Theorem 1.1):
  `cor_unimodular_twoStep_constChernHSC_derived_invariant`,
  `cor_unimodular_twoStep_constChernHSC_flat`, `cor_unimodular_twoStep_constChernHSC_eq_zero`.
-/

public section

open Bundle FiberBundle VectorField CovariantDerivative TauCeti
open scoped Manifold RealInnerProductSpace TensorProduct ContDiff

namespace Papers.arxiv_2610_34820

/-! ### 1. Lie-Algebraic Corollary (End of Section 5) -/

section LieAlgebraCorollary

/-- **Section 5 Corollary (`arXiv:2610.34820`)**: Every unimodular two-step solvable Hermitian
Lie algebra `(L, J, g)` with constant Chern holomorphic sectional curvature has `J`-invariant
derived subalgebra `J(L') = L'`. -/
theorem cor_unimodular_twoStep_constChernHSC_derived_invariant
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hc : HasConstantChernHSC h) :
    (fsDeriv L).map J = fsDeriv L := by
  rw [← isPureTypeII_iff_map_J_eq J g h, isPureTypeII_def]
  by_contra hV
  have hnonab : ¬ IsLieAbelian L := fun hab ↦ by
    have hderiv_bot : fsDeriv L = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [mem_fsDeriv] at hz
      change z ∈ (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) at hz
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hz
      exact Submodule.span_le.mpr (by rintro _ ⟨x, y, rfl⟩; exact hab.trivial x y) hz
    have hle : fsV J g ≤ ⊥ := hderiv_bot ▸ fsV_le_fsDeriv
    exact hV (le_bot_iff.mp hle)
  rcases freibertSwann_cases_of_fsV_ne_bot J g hV with hI | ⟨_, hIII⟩ | hmix
  · exact thm_pureI h htwo hI hnonab hc
  · exact thm_pureIII h htwo hIII hnonab hc
  · exact thm_mixed h htwo hmix hc

/-- Unimodular two-step solvable Hermitian Lie algebras with constant Chern holomorphic sectional
curvature have `J`-invariant derived ideal, zero Chern curvature, and constant Chern HSC `0`. -/
theorem cor_unimodular_twoStep_constChernHSC_flat
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    (hc : HasConstantChernHSC h) :
    (fsDeriv L).map J = fsDeriv L ∧ lieChernCurvature h = 0 ∧ HasConstChernHSC h 0 := by
  have hJinv := cor_unimodular_twoStep_constChernHSC_derived_invariant h htwo hc
  have hII : IsPureTypeII L J g := (isPureTypeII_iff_map_J_eq J g h).mpr hJinv
  obtain ⟨hR, h0⟩ := pureTypeII_constChernHSC_flat h htwo hII hc
  exact ⟨hJinv, hR, h0⟩

/-- Under `[Nontrivial L]`, if a unimodular two-step solvable Hermitian Lie algebra has constant
Chern holomorphic sectional curvature `c`, then `c = 0`, `J(L') = L'`, and `R = 0`. -/
theorem cor_unimodular_twoStep_constChernHSC_eq_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L] [Nontrivial L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L}
    (h : IsHermitianLieAlgebra J g) (htwo : IsTwoStepSolvable L)
    {c : ℝ} (hc : HasConstChernHSC h c) :
    c = 0 ∧ (fsDeriv L).map J = fsDeriv L ∧ lieChernCurvature h = 0 := by
  have hJinv := cor_unimodular_twoStep_constChernHSC_derived_invariant h htwo ⟨c, hc⟩
  have hII : IsPureTypeII L J g := (isPureTypeII_iff_map_J_eq J g h).mpr hJinv
  obtain ⟨hc0, hR⟩ := pureTypeII_constChernHSC_eq_zero h htwo hII hc
  exact ⟨hc0, hJinv, hR⟩

end LieAlgebraCorollary

/-! ### 2. Quotient Descent and Theorem 1.1 (`thm:main`) -/

section QuotientSetup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private lemma subgroupT2Space {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] : T2Space G :=
  I.t2Space_of_lieGroup ∞

private lemma subgroupLocallyCompactSpace {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G] :
    LocallyCompactSpace G :=
  have : LocallyCompactSpace H := I.locallyCompactSpace
  ChartedSpace.locallyCompactSpace H G

private lemma subgroupProperlyDiscontinuousSMul {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ G :=
  have : T2Space G := subgroupT2Space I
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  Subgroup.properlyDiscontinuousSMul_of_discreteTopology Γ

private lemma subgroupContinuousConstSMul {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (Γ : Subgroup G) :
    ContinuousConstSMul Γ G where
  continuous_const_smul γ := (contMDiff_mul_left (I := I) (n := ∞) (a := γ.1)).continuous

private lemma subgroupIsCancelSMul {G : Type*} [Group G] (Γ : Subgroup G) :
    IsCancelSMul Γ G where
  left_cancel' _ _ _ h := mul_left_cancel h
  right_cancel' _ _ _ h := Subtype.ext (mul_right_cancel h)

private lemma subgroupContMDiffConstSMul {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (Γ : Subgroup G) :
    ContMDiffConstSMul I ∞ Γ G where
  contMDiff_const_smul γ := contMDiff_mul_left (I := I) (n := ∞) (a := γ.1)

/-- Canonical pushed-forward charted space structure on `MulAction.orbitRel.Quotient Γ G` for a
discrete subgroup `Γ ≤ G`. -/
@[instance_reducible] noncomputable def quotientChartedSpace {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    ChartedSpace H (MulAction.orbitRel.Quotient Γ G) :=
  have : T2Space G := subgroupT2Space I
  have : LocallyCompactSpace G := subgroupLocallyCompactSpace I
  have : ProperlyDiscontinuousSMul Γ G := subgroupProperlyDiscontinuousSMul I Γ
  have : ContinuousConstSMul Γ G := subgroupContinuousConstSMul I Γ
  have : IsCancelSMul Γ G := subgroupIsCancelSMul Γ
  MulAction.instChartedSpaceQuotient

/-- Smooth manifold structure on `MulAction.orbitRel.Quotient Γ G` for a discrete subgroup
`Γ ≤ G`. -/
theorem quotientIsManifold {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) :=
  let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
  have : T2Space G := subgroupT2Space I
  have : LocallyCompactSpace G := subgroupLocallyCompactSpace I
  have : ProperlyDiscontinuousSMul Γ G := subgroupProperlyDiscontinuousSMul I Γ
  have : ContinuousConstSMul Γ G := subgroupContinuousConstSMul I Γ
  have : IsCancelSMul Γ G := subgroupIsCancelSMul Γ
  have : ContMDiffConstSMul I ∞ Γ G := subgroupContMDiffConstSMul I Γ
  TauCeti.instIsManifoldQuotient

/-- Hausdorff separation of `MulAction.orbitRel.Quotient Γ G` for a discrete subgroup `Γ ≤ G`. -/
theorem quotientT2Space {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    T2Space (MulAction.orbitRel.Quotient Γ G) :=
  have : T2Space G := subgroupT2Space I
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : ProperSMul Γ G := inferInstance
  t2Space_quotient_mulAction_of_properSMul

/-- Descended smooth Riemannian metric on `MulAction.orbitRel.Quotient Γ G` induced by a
left-invariant Riemannian metric on `G`. -/
noncomputable def quotientMetric {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
    ContMDiffRiemannianMetric I ∞ E
      (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
  let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
  let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
  have : T2Space G := subgroupT2Space I
  have : LocallyCompactSpace G := subgroupLocallyCompactSpace I
  have : ProperlyDiscontinuousSMul Γ G := subgroupProperlyDiscontinuousSMul I Γ
  have : ContinuousConstSMul Γ G := subgroupContinuousConstSMul I Γ
  have : IsCancelSMul Γ G := subgroupIsCancelSMul Γ
  have : ContMDiffConstSMul I ∞ Γ G := subgroupContMDiffConstSMul I Γ
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (B := G)).quotient
    fun (γ : Γ) x v w ↦ by
      rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      exact hgL γ.1 x v w

theorem isLocalRiemannianIsometry_quotientMetric {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
      ⟨(quotientMetric hgL Γ).toRiemannianMetric⟩
    IsLocalRiemannianIsometry I I (Quotient.mk (MulAction.orbitRel Γ G)) := by
  let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
  let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
    ⟨(quotientMetric hgL Γ).toRiemannianMetric⟩
  have : T2Space G := subgroupT2Space I
  have : LocallyCompactSpace G := subgroupLocallyCompactSpace I
  have : ProperlyDiscontinuousSMul Γ G := subgroupProperlyDiscontinuousSMul I Γ
  have : ContinuousConstSMul Γ G := subgroupContinuousConstSMul I Γ
  have : IsCancelSMul Γ G := subgroupIsCancelSMul Γ
  have : ContMDiffConstSMul I ∞ Γ G := subgroupContMDiffConstSMul I Γ
  have hq := TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := Γ) (M := G)
  refine ⟨hq.contMDiff, hq.isInvertible_mfderiv (by simp), fun x v w ↦ ?_⟩
  have hin := (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I)
    (B := G)).quotient_inner_mfderiv
    (fun (γ : Γ) y a b ↦ by
      rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      exact hgL γ.1 y a b)
    x v w
  rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at hin
  exact (ContMDiffRiemannianMetric.inner_riemannianBundle (quotientMetric hgL Γ) _ _ _).trans hin

/-- Descended smooth almost complex structure on `MulAction.orbitRel.Quotient Γ G` induced by a
left-invariant smooth almost complex structure `J` on `G`. -/
noncomputable def quotientComplexStructure {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {J : SmoothAlmostComplexStructure I G}
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
    SmoothAlmostComplexStructure I (MulAction.orbitRel.Quotient Γ G) :=
  let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
  let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
  have : T2Space G := subgroupT2Space I
  have : LocallyCompactSpace G := subgroupLocallyCompactSpace I
  have : ProperlyDiscontinuousSMul Γ G := subgroupProperlyDiscontinuousSMul I Γ
  have : ContinuousConstSMul Γ G := subgroupContinuousConstSMul I Γ
  have : IsCancelSMul Γ G := subgroupIsCancelSMul Γ
  have : ContMDiffConstSMul I ∞ Γ G := subgroupContMDiffConstSMul I Γ
  SmoothAlmostComplexStructure.descend
    (TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := Γ) (M := G))
    Quotient.mk_surjective J fun x x' v v' hx hv ↦ by
      obtain ⟨γ, hγ⟩ := Quotient.exact hx.symm
      dsimp only at hγ
      subst hγ
      have hq := TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := Γ) (M := G)
      have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
      have hmap : mfderiv I I (γ • · : G → G) x v = v' := by
        refine (hq.isInvertible_mfderiv hn (γ • x)).injective ?_
        rw [TauCeti.mfderiv_quotientMk_smul_apply hn ((hq (γ • x)).mdifferentiableAt hn), hv]
      have hcomp := hJL γ.1 x v
      change mfderiv I I (γ • · : G → G) x (J x v) = J (γ • x) (mfderiv I I (γ • · : G → G) x v)
        at hcomp
      rw [hmap] at hcomp
      rw [← hcomp, TauCeti.mfderiv_quotientMk_smul_apply hn ((hq (γ • x)).mdifferentiableAt hn)]

theorem isPseudoholomorphic_quotientComplexStructure {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {J : SmoothAlmostComplexStructure I G}
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
    IsPseudoholomorphic J (quotientComplexStructure hJL Γ)
      (Quotient.mk (MulAction.orbitRel Γ G)) := by
  let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
  let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
  exact SmoothAlmostComplexStructure.isPseudoholomorphic_descend _ _ J _

theorem isRiemannianHermitian_quotientComplexStructure {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
      ⟨(quotientMetric hgL Γ).toRiemannianMetric⟩
    (quotientComplexStructure hJL Γ).IsRiemannianHermitian := by
  let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
  let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
  let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
    ⟨(quotientMetric hgL Γ).toRiemannianMetric⟩
  rw [SmoothAlmostComplexStructure.isRiemannianHermitian_iff]
  intro q u' v'
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have hf := isLocalRiemannianIsometry_quotientMetric hgL Γ
  have hfJ := isPseudoholomorphic_quotientComplexStructure hJL Γ
  obtain ⟨u, rfl⟩ := hf.mfderiv_surjective x u'
  obtain ⟨v, rfl⟩ := hf.mfderiv_surjective x v'
  rw [← (hfJ.isPseudoholomorphicAt x).mfderiv_apply_commute u,
    ← (hfJ.isPseudoholomorphicAt x).mfderiv_apply_commute v,
    hf.inner_mfderiv x, hf.inner_mfderiv x, hJ.inner_apply]

/-- General quotient form of **Theorem 1.1 (`arXiv:2610.34820`, `thm:main`)**: for any compact
quotient manifold `M = Γ \ G` equipped with a Riemannian metric and integrable complex structure
making `Quotient.mk` a pseudoholomorphic local Riemannian isometry from `(G, J, g)` (with `(J, g)`
left-invariant and `GroupLieAlgebra I G` two-step solvable), if `(M, J_M, g_M)` has constant Chern
holomorphic sectional curvature, then `J(𝔤') = 𝔤'`, `H ≡ 0`, and `R = 0`. -/
theorem thm_compact_solvmanifold_of_quotientIsometry
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (htwo : IsTwoStepSolvable (GroupLieAlgebra I G))
    (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G)]
    [ChartedSpace H (MulAction.orbitRel.Quotient Γ G)]
    [T2Space (MulAction.orbitRel.Quotient Γ G)]
    [IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G)]
    [RiemannianBundle (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q)]
    [IsContMDiffRiemannianBundle I ∞ E fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q]
    {J_M : SmoothAlmostComplexStructure I (MulAction.orbitRel.Quotient Γ G)}
    (hJM : J_M.IsRiemannianHermitian)
    (hf : IsLocalRiemannianIsometry I I (Quotient.mk (MulAction.orbitRel Γ G)))
    (hfJ : IsPseudoholomorphic J J_M (Quotient.mk (MulAction.orbitRel Γ G)))
    (hc : HasConstantManifoldChernHSC J_M) :
    (fsDeriv (GroupLieAlgebra I G)).map (lieComplexEnd J) = fsDeriv (GroupLieAlgebra I G) ∧
      HasConstManifoldChernHSC J_M 0 ∧
      ∀ q : MulAction.orbitRel.Quotient Γ G,
        (manifoldChernConnection J_M).curvatureTensor q = 0 := by
  have : T2Space G := subgroupT2Space I
  have : LocallyCompactSpace G := subgroupLocallyCompactSpace I
  have : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I G) :=
    LieGroup.isUnimodular_groupLieAlgebra_of_discrete_compactSpace_quotient (I := I) Γ
  have hcG : HasConstantManifoldChernHSC J :=
    (hasConstantManifoldChernHSC_iff_of_isLocalRiemannianIsometry hJ hJM hf
      Quotient.mk_surjective hfJ).mpr hc
  have hcLie : HasConstantChernHSC (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN) :=
    (hasConstantManifoldChernHSC_iff_leftInvariant hJ hgL hJL hN).mp hcG
  obtain ⟨hJinv, hR_lie, h0_lie⟩ :=
    cor_unimodular_twoStep_constChernHSC_flat (isHermitianLieAlgebra_of_leftInvariant hJ hJL hN)
      htwo hcLie
  have h0G : HasConstManifoldChernHSC J 0 :=
    (hasConstManifoldChernHSC_iff_leftInvariant hJ hgL hJL hN 0).mpr h0_lie
  have h0M : HasConstManifoldChernHSC J_M 0 :=
    (hasConstManifoldChernHSC_iff_of_isLocalRiemannianIsometry hJ hJM hf
      Quotient.mk_surjective hfJ 0).mp h0G
  have hRG : ∀ x : G, (manifoldChernConnection J).curvatureTensor x = 0 :=
    (curvatureTensor_eq_zero_iff_leftInvariant hJ hgL hJL hN).mpr hR_lie
  have hRM : ∀ q : MulAction.orbitRel.Quotient Γ G,
      (manifoldChernConnection J_M).curvatureTensor q = 0 :=
    (curvatureTensor_eq_zero_iff_of_isLocalRiemannianIsometry hJ hJM hf
      Quotient.mk_surjective hfJ).mp hRG
  exact ⟨hJinv, h0M, hRM⟩

/-- **Theorem 1.1 (`arXiv:2610.34820`, `thm:main`)**: Let `M = Γ \ G` be a compact two-step
solvable Lie-Hermitian solvmanifold with descended left-invariant Hermitian structure
`(quotientComplexStructure hJL Γ, quotientMetric hgL Γ)`. If it has constant Chern holomorphic
sectional curvature, then `J(𝔤') = 𝔤'`, `H ≡ 0`, and `R = 0`. -/
theorem thm_main
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (htwo : IsTwoStepSolvable (GroupLieAlgebra I G))
    (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G)] :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    let _ : T2Space (MulAction.orbitRel.Quotient Γ G) := quotientT2Space I Γ
    let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
      ⟨(quotientMetric hgL Γ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E
        (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
      Bundle.instIsContMDiffRiemannianBundle (quotientMetric hgL Γ)
    HasConstantManifoldChernHSC (quotientComplexStructure hJL Γ) →
      (fsDeriv (GroupLieAlgebra I G)).map (lieComplexEnd J) = fsDeriv (GroupLieAlgebra I G) ∧
        HasConstManifoldChernHSC (quotientComplexStructure hJL Γ) 0 ∧
        ∀ q : MulAction.orbitRel.Quotient Γ G,
          (manifoldChernConnection (quotientComplexStructure hJL Γ)).curvatureTensor q = 0 := by
  intro _ _ _ _ _ hc
  exact thm_compact_solvmanifold_of_quotientIsometry hJ hgL hJL hN htwo Γ
    (isRiemannianHermitian_quotientComplexStructure hJ hgL hJL Γ)
    (isLocalRiemannianIsometry_quotientMetric hgL Γ)
    (isPseudoholomorphic_quotientComplexStructure hJL Γ) hc

/-- Version of Theorem 1.1 explicitly concluding `c = 0` when the model space `E` is nontrivial
(positive manifold dimension). -/
theorem thm_main_eq_zero
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : G ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I G} (hJ : J.IsRiemannianHermitian)
    (hgL : ∀ (a x : G) (v w : TangentSpace I x),
      ⟪mfderiv I I (a * ·) x v, mfderiv I I (a * ·) x w⟫ = ⟪v, w⟫)
    (hJL : ∀ (a x : G) (v : TangentSpace I x),
      mfderiv I I (a * ·) x (J x v) = J (a * x) (mfderiv I I (a * ·) x v))
    (hN : J.nijenhuis = 0) (htwo : IsTwoStepSolvable (GroupLieAlgebra I G))
    (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G)] {c : ℝ} :
    let _ : ChartedSpace H (MulAction.orbitRel.Quotient Γ G) := quotientChartedSpace I Γ
    let _ : T2Space (MulAction.orbitRel.Quotient Γ G) := quotientT2Space I Γ
    let _ : IsManifold I ∞ (MulAction.orbitRel.Quotient Γ G) := quotientIsManifold I Γ
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
      ⟨(quotientMetric hgL Γ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E
        (fun q : MulAction.orbitRel.Quotient Γ G ↦ TangentSpace I q) :=
      Bundle.instIsContMDiffRiemannianBundle (quotientMetric hgL Γ)
    HasConstManifoldChernHSC (quotientComplexStructure hJL Γ) c →
      c = 0 ∧
        (fsDeriv (GroupLieAlgebra I G)).map (lieComplexEnd J) = fsDeriv (GroupLieAlgebra I G) ∧
        ∀ q : MulAction.orbitRel.Quotient Γ G,
          (manifoldChernConnection (quotientComplexStructure hJL Γ)).curvatureTensor q = 0 := by
  intro _ _ _ _ _ hc
  obtain ⟨hJinv, h0M, hRM⟩ := thm_main hJ hgL hJL hN htwo Γ ⟨c, hc⟩
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let v : TangentSpace I (1 : G) := (tangentSpaceCastModel I (1 : G)).symm e₀
  have hv : v ≠ 0 := fun h0 ↦ he₀ (by
    simpa [v] using congrArg (tangentSpaceCastModel I (1 : G)) h0)
  let q₀ := Quotient.mk (MulAction.orbitRel Γ G) (1 : G)
  have hf := isLocalRiemannianIsometry_quotientMetric hgL Γ
  let w : TangentSpace I q₀ := mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) 1 v
  have hw : w ≠ 0 := fun h0w ↦ hv (hf.mfderiv_injective 1 (by simpa [w] using h0w))
  let J_M := quotientComplexStructure hJL Γ
  let Z : tangentOneZero J_M q₀ := manifoldOneZeroVec J_M q₀ w
  have hZ : Z ≠ 0 := fun h0Z ↦
    hw ((manifoldOneZeroVec_bijective J_M q₀).1 (h0Z.trans (map_zero _).symm))
  exact ⟨(hc q₀ Z hZ).symm.trans (h0M q₀ Z hZ), hJinv, hRM⟩

end QuotientSetup

/-! ### 3. Compact Nonabelian Chern-Flat Witness on the Iwasawa Manifold -/

section IwasawaWitness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local notation "E6" => EuclideanSpace ℝ (Fin 6)
local notation "I6" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))

private def complexHeisenbergJCoeff (a : E6) : E6 :=
  WithLp.toLp 2 ![a 1, -a 0, a 3, -a 2, a 5, -a 4]

/-- The smooth almost complex structure on `TauCeti.ComplexHeisenberg` underlying
`TauCeti.complexHeisenbergContact`. -/
noncomputable def complexHeisenbergJ : SmoothAlmostComplexStructure I6 ComplexHeisenberg where
  toEndomorphism :=
    { toFun := fun p ↦ (complexHeisenbergContact.J p).toContinuousLinearMap
      contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff
        (fun p ↦ (complexHeisenbergContact.J p).toContinuousLinearMap)).mpr
        fun _ hs ↦ complexHeisenbergContact.contMDiff_J_apply hs }
  square_neg p := by
    ext v
    exact complexHeisenbergContact.J_sq p v

private lemma complexHeisenbergJ_apply (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    complexHeisenbergJ p v = complexHeisenbergContact.J p v := rfl

private lemma complexHeisenbergJ_toEndomorphism (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    complexHeisenbergJ.toEndomorphism p v = complexHeisenbergContact.J p v := rfl

/-- The smooth almost complex structure on `TauCeti.IwasawaContactManifold` underlying
`TauCeti.iwasawaComplexContact`. -/
noncomputable def iwasawaJ : SmoothAlmostComplexStructure I6 IwasawaContactManifold where
  toEndomorphism :=
    { toFun := fun q ↦ (iwasawaComplexContact.J q).toContinuousLinearMap
      contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff
        (fun q ↦ (iwasawaComplexContact.J q).toContinuousLinearMap)).mpr
        fun _ hs ↦ iwasawaComplexContact.contMDiff_J_apply hs }
  square_neg q := by
    ext w
    exact iwasawaComplexContact.J_sq q w

private lemma iwasawaJ_apply (q : IwasawaContactManifold) (w : TangentSpace I6 q) :
    iwasawaJ q w = iwasawaComplexContact.J q w := rfl

private lemma complexHeisenberg_isRiemannianHermitian :
    complexHeisenbergJ.IsRiemannianHermitian :=
  (SmoothAlmostComplexStructure.isRiemannianHermitian_iff).mpr
    complexHeisenbergContact.inner_J_J

private lemma iwasawa_isRiemannianHermitian : iwasawaJ.IsRiemannianHermitian :=
  (SmoothAlmostComplexStructure.isRiemannianHermitian_iff).mpr
    iwasawaComplexContact.inner_J_J

/-- Left multiplication on `TauCeti.ComplexHeisenberg` preserves the Riemannian metric. -/
theorem complexHeisenberg_metric_leftInvariant (a x : ComplexHeisenberg)
    (v w : TangentSpace I6 x) :
    ⟪mfderiv I6 I6 (a * ·) x v, mfderiv I6 I6 (a * ·) x w⟫ = ⟪v, w⟫ := by
  have h : (a * · : ComplexHeisenberg → ComplexHeisenberg) = ComplexHeisenberg.toIsom a :=
    funext fun y ↦ (ComplexHeisenberg.toIsom_apply a y).symm
  have hpt : a * x = ComplexHeisenberg.toIsom a x := (ComplexHeisenberg.toIsom_apply a x).symm
  revert v w
  rw [h, hpt]
  exact (ComplexHeisenberg.toIsom a).inner_mfderiv x

/-- Left multiplication on `TauCeti.ComplexHeisenberg` preserves `complexHeisenbergJ`. -/
theorem complexHeisenberg_J_leftInvariant (a x : ComplexHeisenberg)
    (v : TangentSpace I6 x) :
    mfderiv I6 I6 (a * ·) x (complexHeisenbergJ x v) =
      complexHeisenbergJ (a * x) (mfderiv I6 I6 (a * ·) x v) := by
  have h : (a * · : ComplexHeisenberg → ComplexHeisenberg) = ComplexHeisenberg.toIsom a :=
    funext fun y ↦ (ComplexHeisenberg.toIsom_apply a y).symm
  have hpt : a * x = ComplexHeisenberg.toIsom a x := (ComplexHeisenberg.toIsom_apply a x).symm
  rw [complexHeisenbergJ_apply, complexHeisenbergJ_apply]
  revert v
  rw [h, hpt]
  exact TauCeti.mfderiv_toIsom_J a x

private lemma complexHeisenberg_isPseudoholomorphic_mk :
    IsPseudoholomorphic complexHeisenbergJ iwasawaJ IwasawaContactManifold.mk := by
  rw [isPseudoholomorphic_iff]
  intro p
  rw [isPseudoholomorphicAt_iff_mfderiv]
  refine ⟨(IwasawaContactManifold.isLocalDiffeomorph_mk (n := ∞) p).mdifferentiableAt
    (by simp), fun v ↦ ?_⟩
  rw [complexHeisenbergJ_apply, iwasawaJ_apply, ← iwasawaComplexContact_J_mfderiv_mk]

private lemma complexHeisenberg_bracketCoeff_antisymm (a b : E6) :
    ComplexHeisenberg.bracketCoeff a b = -ComplexHeisenberg.bracketCoeff b a := by
  ext i
  fin_cases i <;>
    simp [ComplexHeisenberg.bracketCoeff_zero, ComplexHeisenberg.bracketCoeff_one,
      ComplexHeisenberg.bracketCoeff_two, ComplexHeisenberg.bracketCoeff_three,
      ComplexHeisenberg.bracketCoeff_four, ComplexHeisenberg.bracketCoeff_five] <;> ring

private lemma complexHeisenberg_JCoeff_neg (a : E6) :
    complexHeisenbergJCoeff (-a) = -complexHeisenbergJCoeff a := by
  ext i
  fin_cases i <;> simp [complexHeisenbergJCoeff]

private lemma complexHeisenberg_JCoeff_JCoeff (a : E6) :
    complexHeisenbergJCoeff (complexHeisenbergJCoeff a) = -a := by
  ext i
  fin_cases i <;> simp [complexHeisenbergJCoeff]

private lemma complexHeisenberg_bracketCoeff_JCoeff_left (a b : E6) :
    ComplexHeisenberg.bracketCoeff (complexHeisenbergJCoeff a) b =
      complexHeisenbergJCoeff (ComplexHeisenberg.bracketCoeff a b) := by
  ext i
  fin_cases i <;>
    simp [complexHeisenbergJCoeff, ComplexHeisenberg.bracketCoeff_zero,
      ComplexHeisenberg.bracketCoeff_one, ComplexHeisenberg.bracketCoeff_two,
      ComplexHeisenberg.bracketCoeff_three, ComplexHeisenberg.bracketCoeff_four,
      ComplexHeisenberg.bracketCoeff_five] <;> ring

private lemma complexHeisenberg_bracketCoeff_JCoeff_right (a b : E6) :
    ComplexHeisenberg.bracketCoeff a (complexHeisenbergJCoeff b) =
      complexHeisenbergJCoeff (ComplexHeisenberg.bracketCoeff a b) := by
  rw [complexHeisenberg_bracketCoeff_antisymm a (complexHeisenbergJCoeff b),
    complexHeisenberg_bracketCoeff_JCoeff_left, ← complexHeisenberg_JCoeff_neg,
    ← complexHeisenberg_bracketCoeff_antisymm]

private lemma complexHeisenberg_bracketCoeff_JCoeff_both (a b : E6) :
    ComplexHeisenberg.bracketCoeff (complexHeisenbergJCoeff a) (complexHeisenbergJCoeff b) =
      -ComplexHeisenberg.bracketCoeff a b := by
  rw [complexHeisenberg_bracketCoeff_JCoeff_left, complexHeisenberg_bracketCoeff_JCoeff_right,
    complexHeisenberg_JCoeff_JCoeff]

private lemma complexHeisenberg_nijenhuis_eq_zero : complexHeisenbergJ.nijenhuis = 0 := by
  have _ : CompleteSpace E6 := FiniteDimensional.completeSpace ℝ E6
  have _ : IsManifold I6 (minSmoothness ℝ 2) ComplexHeisenberg :=
    IsManifold.of_le (n := ∞) (by simp)
  ext p u v
  rw [← ComplexHeisenberg.leftInvariant_of_coframe p u,
    ← ComplexHeisenberg.leftInvariant_of_coframe p v]
  let a : E6 := WithLp.toLp 2 fun k : Fin 6 ↦ 2 * ComplexHeisenberg.coframe k p u
  let b : E6 := WithLp.toLp 2 fun k : Fin 6 ↦ 2 * ComplexHeisenberg.coframe k p v
  let A : Π q : ComplexHeisenberg, TangentSpace I6 q := ComplexHeisenberg.leftInvariant a
  let B : Π q : ComplexHeisenberg, TangentSpace I6 q := ComplexHeisenberg.leftInvariant b
  have hN := complexHeisenbergJ.nijenhuis_apply (X := A) (Y := B) (x := p)
    ((ComplexHeisenberg.contMDiff_leftInvariant a).mdifferentiable (by simp) p)
    ((ComplexHeisenberg.contMDiff_leftInvariant b).mdifferentiable (by simp) p)
  have hJA : (fun q ↦ complexHeisenbergJ q (A q)) =
      ComplexHeisenberg.leftInvariant (complexHeisenbergJCoeff a) :=
    funext fun q ↦ complexHeisenbergContact_J_leftInvariant a q
  have hJB : (fun q ↦ complexHeisenbergJ q (B q)) =
      ComplexHeisenberg.leftInvariant (complexHeisenbergJCoeff b) :=
    funext fun q ↦ complexHeisenbergContact_J_leftInvariant b q
  change complexHeisenbergJ.nijenhuis p (A p) (B p) =
      mlieBracket I6 (fun q ↦ complexHeisenbergJ q (A q))
        (fun q ↦ complexHeisenbergJ q (B q)) p -
      mlieBracket I6 A B p -
      complexHeisenbergJ p (mlieBracket I6 (fun q ↦ complexHeisenbergJ q (A q)) B p) -
      complexHeisenbergJ p (mlieBracket I6 A (fun q ↦ complexHeisenbergJ q (B q)) p) at hN
  rw [hJA, hJB] at hN
  dsimp only [A, B] at hN
  rw [ComplexHeisenberg.mlieBracket_leftInvariant, ComplexHeisenberg.mlieBracket_leftInvariant,
    ComplexHeisenberg.mlieBracket_leftInvariant, ComplexHeisenberg.mlieBracket_leftInvariant,
    complexHeisenbergJ_toEndomorphism, complexHeisenbergContact_J_leftInvariant,
    complexHeisenbergJ_toEndomorphism, complexHeisenbergContact_J_leftInvariant] at hN
  change _ = ComplexHeisenberg.leftInvariant
      (ComplexHeisenberg.bracketCoeff (complexHeisenbergJCoeff a) (complexHeisenbergJCoeff b)) p -
    ComplexHeisenberg.leftInvariant (ComplexHeisenberg.bracketCoeff a b) p -
    ComplexHeisenberg.leftInvariant
      (complexHeisenbergJCoeff
        (ComplexHeisenberg.bracketCoeff (complexHeisenbergJCoeff a) b)) p -
    ComplexHeisenberg.leftInvariant
      (complexHeisenbergJCoeff
        (ComplexHeisenberg.bracketCoeff a (complexHeisenbergJCoeff b))) p at hN
  rw [complexHeisenberg_bracketCoeff_JCoeff_both, complexHeisenberg_bracketCoeff_JCoeff_left,
    complexHeisenberg_bracketCoeff_JCoeff_right, complexHeisenberg_JCoeff_JCoeff,
    ComplexHeisenberg.leftInvariant_neg] at hN
  rw [hN, Pi.zero_apply, zero_apply, zero_apply]
  abel

private noncomputable def chToE6 : GroupLieAlgebra I6 ComplexHeisenberg ≃L[ℝ] E6 :=
  tangentSpaceCastModel I6 (1 : ComplexHeisenberg)

private lemma mulInvariantVectorField_eq_leftInvariant (u : GroupLieAlgebra I6 ComplexHeisenberg)
    (p : ComplexHeisenberg) :
    mulInvariantVectorField u p = ComplexHeisenberg.leftInvariant (chToE6 u) p := by
  have h1 : ComplexHeisenberg.leftInvariant (chToE6 u) (1 : ComplexHeisenberg) = u := by
    apply (tangentSpaceCastModel I6 (1 : ComplexHeisenberg)).injective
    ext i
    rw [ComplexHeisenberg.tangentSpaceCastModel_leftInvariant]
    fin_cases i <;> simp [chToE6]
  have hfn : (p * · : ComplexHeisenberg → ComplexHeisenberg) = ComplexHeisenberg.toIsom p :=
    funext fun y ↦ (ComplexHeisenberg.toIsom_apply p y).symm
  have hm := TauCeti.mfderiv_toIsom_leftInvariant p 1 (chToE6 u)
  rw [h1] at hm
  have hcon : ∀ (f : ComplexHeisenberg → ComplexHeisenberg),
      f = ComplexHeisenberg.toIsom p →
      mfderiv I6 I6 f 1 u = ComplexHeisenberg.leftInvariant (chToE6 u) (f 1) := by
    rintro _ rfl; exact hm
  have haux : ∀ y : ComplexHeisenberg, y = p * 1 →
      mfderiv I6 I6 (p * ·) 1 u = ComplexHeisenberg.leftInvariant (chToE6 u) y := by
    rintro _ rfl; exact hcon (p * ·) hfn
  rw [GroupLieAlgebra.mulInvariantVectorField_apply]
  exact haux p (mul_one p).symm

private lemma chToE6_bracket (a b : GroupLieAlgebra I6 ComplexHeisenberg) :
    chToE6 ⁅a, b⁆ = ComplexHeisenberg.bracketCoeff (chToE6 a) (chToE6 b) := by
  have h1 : mulInvariantVectorField a = ComplexHeisenberg.leftInvariant (chToE6 a) :=
    funext (mulInvariantVectorField_eq_leftInvariant a)
  have h2 : mulInvariantVectorField b = ComplexHeisenberg.leftInvariant (chToE6 b) :=
    funext (mulInvariantVectorField_eq_leftInvariant b)
  rw [GroupLieAlgebra.bracket_def, h1, h2, ComplexHeisenberg.mlieBracket_leftInvariant,
    chToE6, ComplexHeisenberg.tangentSpaceCastModel_leftInvariant]
  ext i
  fin_cases i <;> simp

private lemma complexHeisenberg_isTwoStepSolvable :
    IsTwoStepSolvable (GroupLieAlgebra I6 ComplexHeisenberg) := by
  rw [isTwoStepSolvable_def]
  have hmem : ∀ z ∈ LieAlgebra.derivedSeries ℝ (GroupLieAlgebra I6 ComplexHeisenberg) 1,
      chToE6 z 0 = 0 ∧ chToE6 z 1 = 0 ∧ chToE6 z 2 = 0 ∧ chToE6 z 3 = 0 := by
    intro z hz
    replace hz : z ∈ Submodule.span ℝ
        {⁅u, v⁆ | (u : GroupLieAlgebra I6 ComplexHeisenberg)
          (v : GroupLieAlgebra I6 ComplexHeisenberg)} := by
      rwa [← LieAlgebra.coe_derivedSeries_one_eq]
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, v, rfl⟩ := h
      rw [chToE6_bracket]
      exact ⟨ComplexHeisenberg.bracketCoeff_zero _ _,
        ComplexHeisenberg.bracketCoeff_one _ _,
        ComplexHeisenberg.bracketCoeff_two _ _,
        ComplexHeisenberg.bracketCoeff_three _ _⟩
    | zero => simp
    | add _ _ _ _ ha hb =>
      exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
        by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
    | smul _ _ _ ha =>
      exact ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2]⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
  have hu0 := hmem u hu
  have hv0 := hmem v hv
  change ⁅u, v⁆ = 0
  apply chToE6.injective
  rw [map_zero, chToE6_bracket]
  ext i
  fin_cases i <;>
    simp [hu0.1, hu0.2.1, hu0.2.2.1, hu0.2.2.2, hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2]

private lemma complexHeisenberg_not_isLieAbelian :
    ¬ IsLieAbelian (GroupLieAlgebra I6 ComplexHeisenberg) := by
  intro hab
  let u : GroupLieAlgebra I6 ComplexHeisenberg := chToE6.symm (EuclideanSpace.single 0 1)
  let v : GroupLieAlgebra I6 ComplexHeisenberg := chToE6.symm (EuclideanSpace.single 2 1)
  have h0 : ⁅u, v⁆ = 0 := hab.trivial u v
  have h4 := congrArg (fun z : GroupLieAlgebra I6 ComplexHeisenberg ↦ chToE6 z 4) h0
  rw [chToE6_bracket, ComplexHeisenberg.bracketCoeff_four, map_zero] at h4
  simp [u, v] at h4

/-- The Gaussian-integer lattice `ComplexHeisenberg.gaussianLattice` carries the discrete
topology as a subgroup of `ComplexHeisenberg`. -/
theorem discreteTopology_gaussianLattice :
    DiscreteTopology ComplexHeisenberg.gaussianLattice := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro γ₀
  let e : ComplexHeisenberg ≃ₜ E6 := ComplexHeisenberg.toEucDiffeomorph.toHomeomorph
  let s : Set ComplexHeisenberg := e ⁻¹' Metric.ball (e γ₀.1) 1
  have hs_open : IsOpen s := Metric.isOpen_ball.preimage e.continuous
  have hpre : (Subtype.val ⁻¹' s : Set ComplexHeisenberg.gaussianLattice) = {γ₀} := by
    ext γ
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff, s]
    constructor
    · intro hball
      apply Subtype.ext
      apply ComplexHeisenberg.toEuc.injective
      ext i
      obtain ⟨m, hm⟩ := (ComplexHeisenberg.mem_gaussianLattice_iff γ.1).mp γ.2 i
      obtain ⟨n, hn⟩ := (ComplexHeisenberg.mem_gaussianLattice_iff γ₀.1).mp γ₀.2 i
      have he_eq : ∀ p : ComplexHeisenberg, e p = ComplexHeisenberg.toEuc p := fun p ↦
        congrFun ComplexHeisenberg.coe_toEucDiffeomorph p
      have hball' : ‖ComplexHeisenberg.toEuc γ.1 - ComplexHeisenberg.toEuc γ₀.1‖ < 1 := by
        simpa [dist_eq_norm, he_eq] using hball
      have hdist : |ComplexHeisenberg.toEuc γ.1 i - ComplexHeisenberg.toEuc γ₀.1 i| < 1 :=
        lt_of_le_of_lt
          (PiLp.norm_apply_le (ComplexHeisenberg.toEuc γ.1 - ComplexHeisenberg.toEuc γ₀.1) i)
          hball'
      rw [hm, hn] at hdist
      have hmn : |((m - n : ℤ) : ℝ)| < 1 := by simpa using hdist
      have hint : m - n = 0 := by
        rw [← Int.cast_abs, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_lt, abs_lt] at hmn
        omega
      rw [hm, hn, sub_eq_zero.mp hint]
    · rintro rfl
      simp
  rw [← hpre]
  exact hs_open.preimage continuous_subtype_val

private lemma complexHeisenberg_lieChernConnection_eq_zero :
    ∀ u v : GroupLieAlgebra I6 ComplexHeisenberg,
      lieChernConnection (isHermitianLieAlgebra_of_leftInvariant
        complexHeisenberg_isRiemannianHermitian complexHeisenberg_J_leftInvariant
        complexHeisenberg_nijenhuis_eq_zero) u v = 0 := by
  intro u v
  let h := isHermitianLieAlgebra_of_leftInvariant complexHeisenberg_isRiemannianHermitian
    complexHeisenberg_J_leftInvariant complexHeisenberg_nijenhuis_eq_zero
  have hJ_e6 : ∀ z : GroupLieAlgebra I6 ComplexHeisenberg,
      chToE6 (lieComplexEnd complexHeisenbergJ z) = complexHeisenbergJCoeff (chToE6 z) := fun z ↦ by
    have hL := complexHeisenbergContact_J_leftInvariant (chToE6 z) (1 : ComplexHeisenberg)
    have hz1 : ComplexHeisenberg.leftInvariant (chToE6 z) (1 : ComplexHeisenberg) = z := by
      rw [← mulInvariantVectorField_eq_leftInvariant z 1, mulInvariantVectorField_one]
    have hJ1 : lieComplexEnd complexHeisenbergJ z = complexHeisenbergJ 1 z :=
      lieComplexEnd_apply complexHeisenbergJ z
    rw [hJ1]
    ext i
    rw [← hz1, complexHeisenbergJ_apply, hL, chToE6,
      ComplexHeisenberg.tangentSpaceCastModel_leftInvariant]
    fin_cases i <;> simp [complexHeisenbergJCoeff]
  have h_br_J_left : ∀ a b : GroupLieAlgebra I6 ComplexHeisenberg,
      ⁅lieComplexEnd complexHeisenbergJ a, b⁆ =
        lieComplexEnd complexHeisenbergJ ⁅a, b⁆ := fun a b ↦ by
    apply chToE6.injective
    rw [chToE6_bracket, hJ_e6 a, complexHeisenberg_bracketCoeff_JCoeff_left, ← chToE6_bracket,
      ← hJ_e6]
  have h_sum_zero : ∀ a b : GroupLieAlgebra I6 ComplexHeisenberg,
      ⁅a, b⁆ + lieComplexEnd complexHeisenbergJ ⁅lieComplexEnd complexHeisenbergJ a, b⁆ = 0 :=
    fun a b ↦ by rw [h_br_J_left, h.J_apply_J, add_neg_cancel]
  have hw0 : ∀ w : GroupLieAlgebra I6 ComplexHeisenberg,
      lieMetric (I := I6) (G := ComplexHeisenberg) (lieChernConnection h u v) w = 0 := by
    intro w
    have h1 := inner_lieChernConnection h u v w
    rw [h_sum_zero u v, h_sum_zero u w, map_zero, LinearMap.zero_apply, map_zero,
      sub_zero, mul_zero] at h1
    exact h1
  by_contra hc
  exact (h.apply_self_pos hc).ne' (hw0 (lieChernConnection h u v))

private lemma complexHeisenberg_lieChernCurvature_eq_zero :
    lieChernCurvature (isHermitianLieAlgebra_of_leftInvariant
      complexHeisenberg_isRiemannianHermitian complexHeisenberg_J_leftInvariant
      complexHeisenberg_nijenhuis_eq_zero) = 0 := by
  let h := isHermitianLieAlgebra_of_leftInvariant complexHeisenberg_isRiemannianHermitian
    complexHeisenberg_J_leftInvariant complexHeisenberg_nijenhuis_eq_zero
  have hR (x y z : GroupLieAlgebra I6 ComplexHeisenberg) :
      lieChernCurvature h x y z =
        lieChernConnection h x (lieChernConnection h y z) -
          lieChernConnection h y (lieChernConnection h x z) -
          lieChernConnection h ⁅x, y⁆ z := rfl
  ext u v w
  rw [hR, complexHeisenberg_lieChernConnection_eq_zero,
    complexHeisenberg_lieChernConnection_eq_zero, complexHeisenberg_lieChernConnection_eq_zero]
  simp

private lemma complexHeisenberg_hasConstManifoldChernHSC_zero :
    HasConstManifoldChernHSC complexHeisenbergJ 0 := by
  have _ : T2Space ComplexHeisenberg := ComplexHeisenberg.instT2Space
  let h := isHermitianLieAlgebra_of_leftInvariant complexHeisenberg_isRiemannianHermitian
    complexHeisenberg_J_leftInvariant complexHeisenberg_nijenhuis_eq_zero
  have hR4 := (lieChernCurvature_eq_zero_iff_chernCurv4_eq_zero h).mp
    complexHeisenberg_lieChernCurvature_eq_zero
  have hcLie : HasConstChernHSC h 0 := fun Z _ ↦ by
    rw [chernHSC_def, hR4 Z Z Z Z, Complex.zero_re, zero_div]
  exact (hasConstManifoldChernHSC_iff_leftInvariant complexHeisenberg_isRiemannianHermitian
    complexHeisenberg_metric_leftInvariant complexHeisenberg_J_leftInvariant
    complexHeisenberg_nijenhuis_eq_zero 0).mpr hcLie

/-- Joint compact nonabelian witness on the 6-dimensional Iwasawa manifold
`TauCeti.IwasawaContactManifold = Γ \ ComplexHeisenberg` using its canonical descended metric
`IwasawaContactManifold.riemannianMetric` and complex structure `iwasawaJ`, satisfying every
hypothesis of `thm_compact_solvmanifold_of_quotientIsometry`. -/
theorem iwasawa_compact_nonabelian_chernFlat :
    DiscreteTopology ComplexHeisenberg.gaussianLattice ∧
      CompactSpace IwasawaContactManifold ∧
      IsTwoStepSolvable (GroupLieAlgebra I6 ComplexHeisenberg) ∧
      ¬ IsLieAbelian (GroupLieAlgebra I6 ComplexHeisenberg) ∧
      (fsDeriv (GroupLieAlgebra I6 ComplexHeisenberg)).map
          (lieComplexEnd complexHeisenbergJ) =
        fsDeriv (GroupLieAlgebra I6 ComplexHeisenberg) ∧
      HasConstManifoldChernHSC iwasawaJ 0 ∧
      ∀ q : IwasawaContactManifold, (manifoldChernConnection iwasawaJ).curvatureTensor q = 0 := by
  have _ : DiscreteTopology ComplexHeisenberg.gaussianLattice := discreteTopology_gaussianLattice
  have hcM : HasConstManifoldChernHSC iwasawaJ 0 :=
    (hasConstManifoldChernHSC_iff_of_isLocalRiemannianIsometry
      complexHeisenberg_isRiemannianHermitian iwasawa_isRiemannianHermitian
      IwasawaContactManifold.isLocalRiemannianIsometry_mk IwasawaContactManifold.mk_surjective
      complexHeisenberg_isPseudoholomorphic_mk 0).mp complexHeisenberg_hasConstManifoldChernHSC_zero
  obtain ⟨hJinv, h0M, hRM⟩ := thm_compact_solvmanifold_of_quotientIsometry
    complexHeisenberg_isRiemannianHermitian complexHeisenberg_metric_leftInvariant
    complexHeisenberg_J_leftInvariant complexHeisenberg_nijenhuis_eq_zero
    complexHeisenberg_isTwoStepSolvable ComplexHeisenberg.gaussianLattice
    iwasawa_isRiemannianHermitian IwasawaContactManifold.isLocalRiemannianIsometry_mk
    complexHeisenberg_isPseudoholomorphic_mk ⟨0, hcM⟩
  exact ⟨discreteTopology_gaussianLattice, IwasawaContactManifold.instCompactSpace,
    complexHeisenberg_isTwoStepSolvable, complexHeisenberg_not_isLieAbelian, hJinv, h0M, hRM⟩

/-- Joint non-vacuity witness directly instantiating `thm_main` and `thm_main_eq_zero` on the
compact nonabelian two-step solvmanifold `Γ \ ComplexHeisenberg`. -/
theorem iwasawa_witness_thm_main :
    let _ : DiscreteTopology ComplexHeisenberg.gaussianLattice := discreteTopology_gaussianLattice
    let _ : ChartedSpace E6 (MulAction.orbitRel.Quotient ComplexHeisenberg.gaussianLattice
        ComplexHeisenberg) :=
      quotientChartedSpace I6 ComplexHeisenberg.gaussianLattice
    let _ : T2Space (MulAction.orbitRel.Quotient ComplexHeisenberg.gaussianLattice
        ComplexHeisenberg) :=
      quotientT2Space I6 ComplexHeisenberg.gaussianLattice
    let _ : IsManifold I6 ∞ (MulAction.orbitRel.Quotient ComplexHeisenberg.gaussianLattice
        ComplexHeisenberg) :=
      quotientIsManifold I6 ComplexHeisenberg.gaussianLattice
    let _ : RiemannianBundle (fun q : MulAction.orbitRel.Quotient
        ComplexHeisenberg.gaussianLattice ComplexHeisenberg ↦ TangentSpace I6 q) :=
      ⟨(quotientMetric complexHeisenberg_metric_leftInvariant
        ComplexHeisenberg.gaussianLattice).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I6 ∞ E6 (fun q : MulAction.orbitRel.Quotient
        ComplexHeisenberg.gaussianLattice ComplexHeisenberg ↦ TangentSpace I6 q) :=
      Bundle.instIsContMDiffRiemannianBundle
        (quotientMetric complexHeisenberg_metric_leftInvariant
          ComplexHeisenberg.gaussianLattice)
    HasConstManifoldChernHSC
        (quotientComplexStructure complexHeisenberg_J_leftInvariant
          ComplexHeisenberg.gaussianLattice) 0 ∧
      (fsDeriv (GroupLieAlgebra I6 ComplexHeisenberg)).map
          (lieComplexEnd complexHeisenbergJ) =
        fsDeriv (GroupLieAlgebra I6 ComplexHeisenberg) ∧
      ∀ q : MulAction.orbitRel.Quotient ComplexHeisenberg.gaussianLattice ComplexHeisenberg,
        (manifoldChernConnection
          (quotientComplexStructure complexHeisenberg_J_leftInvariant
            ComplexHeisenberg.gaussianLattice)).curvatureTensor q = 0 := by
  intro _ _ _ _ _ _
  have hcM : HasConstManifoldChernHSC
      (quotientComplexStructure complexHeisenberg_J_leftInvariant
        ComplexHeisenberg.gaussianLattice) 0 :=
    (hasConstManifoldChernHSC_iff_of_isLocalRiemannianIsometry
      complexHeisenberg_isRiemannianHermitian
      (isRiemannianHermitian_quotientComplexStructure
        complexHeisenberg_isRiemannianHermitian complexHeisenberg_metric_leftInvariant
        complexHeisenberg_J_leftInvariant ComplexHeisenberg.gaussianLattice)
      (isLocalRiemannianIsometry_quotientMetric complexHeisenberg_metric_leftInvariant
        ComplexHeisenberg.gaussianLattice)
      Quotient.mk_surjective
      (isPseudoholomorphic_quotientComplexStructure complexHeisenberg_J_leftInvariant
        ComplexHeisenberg.gaussianLattice) 0).mp
      complexHeisenberg_hasConstManifoldChernHSC_zero
  obtain ⟨_, hJinv, hRM⟩ := thm_main_eq_zero
    complexHeisenberg_isRiemannianHermitian complexHeisenberg_metric_leftInvariant
    complexHeisenberg_J_leftInvariant complexHeisenberg_nijenhuis_eq_zero
    complexHeisenberg_isTwoStepSolvable ComplexHeisenberg.gaussianLattice hcM
  exact ⟨hcM, hJinv, hRM⟩

end IwasawaWitness

end Papers.arxiv_2610_34820
