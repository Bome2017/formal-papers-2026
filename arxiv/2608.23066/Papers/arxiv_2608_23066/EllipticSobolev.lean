module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Hui Huang, and Hicham
   Kouhkouh, "Convergence of Time-Discrete Finite-Particle Consensus-Based Optimization in Hilbert
   Spaces", arXiv:2608.23066 (2026-08-24), https://arxiv.org/abs/2608.23066.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import Papers.arxiv_2608_23066.EllipticBenchmark

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Papers.arxiv_2608_23066.SpectralControl

/-!
# Sobolev Hilbert-Space Carrier and Classical Bridge for Example 3

Part 1 of the Sobolev Hilbert-space formalization of Section 5.3 (Example 3: Elliptic Energy with
Mixed Boundary Conditions) on the canonical polyhedral Sobolev space `W^{1,2}((0, 1)²)` and its
closed mixed-Dirichlet subspace `H = {v ∈ H¹(Ω) : v = 0 on Γ_D}` cut out by continuous linear
polyhedral facet trace operators. See `Papers/arxiv_2608_23066/EllipticSobolevOptimal.lean` for
coercivity, the weak variational equation, global optimality, `C^{1,1}` regularity, and the
36-mode Galerkin CBO stability analysis.

## Main declarations

* **Mixed-BC Sobolev Hilbert space `H = {v ∈ H¹(Ω) : v = 0 on Γ_D}`**:
  `Papers.arxiv_2608_23066.unitSquareOpens`, `Papers.arxiv_2608_23066.unitSquareFacet`,
  `Papers.arxiv_2608_23066.mem_unitSquareFacet_inl_zero`,
  `Papers.arxiv_2608_23066.mem_unitSquareFacet_inl_one`,
  `Papers.arxiv_2608_23066.mem_unitSquareFacet_inr_zero`,
  `Papers.arxiv_2608_23066.mem_unitSquareFacet_inr_one`,
  `Papers.arxiv_2608_23066.unitSquareFrontierTrace`,
  `Papers.arxiv_2608_23066.unitSquareFacetTrace`,
  `Papers.arxiv_2608_23066.mixedDirichletSubmodule`,
  `Papers.arxiv_2608_23066.isClosed_mixedDirichletSubmodule`,
  `Papers.arxiv_2608_23066.MixedEllipticSobolev`,
  `Papers.arxiv_2608_23066.not_finiteDimensional_mixedEllipticSobolev`.
* **Coordinate bridge, smooth-to-Sobolev lift, and `manufacturedSolSobolev`**:
  `Papers.arxiv_2608_23066.euclidToPair`,
  `Papers.arxiv_2608_23066.continuous_euclidToPair`,
  `Papers.arxiv_2608_23066.liftAdmissibleToSobolev`,
  `Papers.arxiv_2608_23066.liftAdmissibleToSobolev_congr`,
  `Papers.arxiv_2608_23066.liftAdmissibleToSobolev_zero`,
  `Papers.arxiv_2608_23066.liftAdmissibleToSobolev_add`,
  `Papers.arxiv_2608_23066.liftAdmissibleToSobolev_smul`,
  `Papers.arxiv_2608_23066.setIntegral_unitSquareOpens_comp_euclidToPair`,
  `Papers.arxiv_2608_23066.value_liftAdmissibleToSobolev_ae`,
  `Papers.arxiv_2608_23066.gradient_liftAdmissibleToSobolev_ae`,
  `Papers.arxiv_2608_23066.unitSquareFacetTrace_liftAdmissibleToSobolev_ae`,
  `Papers.arxiv_2608_23066.manufacturedSolSobolev`.
* **Sobolev bilinear form, Neumann trace load, elliptic energy, and classical bridge**:
  `Papers.arxiv_2608_23066.sobolevEllipticBilinear`,
  `Papers.arxiv_2608_23066.sobolevEllipticBilinear_comm`,
  `Papers.arxiv_2608_23066.sobolevEllipticLoad`,
  `Papers.arxiv_2608_23066.sobolevEllipticLoad_eq_neumannUnion_frontierTrace`,
  `Papers.arxiv_2608_23066.sobolevEllipticEnergy`,
  `Papers.arxiv_2608_23066.sobolevEllipticBilinear_liftAdmissibleToSobolev`,
  `Papers.arxiv_2608_23066.sobolevEllipticLoad_liftAdmissibleToSobolev`,
  `Papers.arxiv_2608_23066.sobolevEllipticEnergy_liftAdmissibleToSobolev`.

## Source correspondence

Read against `main.tex` Section 5.3:
* Lines 1227–1250: `unitSquareOpens`, `unitSquareFacetTrace`, `mixedDirichletSubmodule`,
  `MixedEllipticSobolev`, `sobolevEllipticBilinear`, `sobolevEllipticLoad`,
  `sobolevEllipticEnergy`.
* Lines 1263–1266: `manufacturedSolSobolev`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2608_23066

noncomputable section

/-! ### Mixed-BC Sobolev Hilbert space `H = {v ∈ H¹(Ω) : v = 0 on Γ_D}` -/

/-- Ambient Euclidean plane `ℝ² = EuclideanSpace ℝ (Fin 2)` for the polyhedral unit square. -/
abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Open unit square `Ω = (0, 1)²` as a canonical bounded open convex polyhedron in `Euclid2`. -/
@[expose] def unitSquareOpens : Opens Euclid2 :=
  TauCeti.openPolyhedronOpens (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2)

/-- Defining formula for `unitSquareOpens`. -/
theorem unitSquareOpens_def :
    unitSquareOpens =
      TauCeti.openPolyhedronOpens (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2) := rfl

/-- Coordinate membership characterization for `unitSquareOpens`. -/
@[simp, grind =] theorem mem_unitSquareOpens {x : Euclid2} :
    x ∈ unitSquareOpens ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := by
  change x ∈ TauCeti.openPolyhedron (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2) ↔ _
  rw [TauCeti.openPolyhedron_unitCube 2]; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two]; tauto

/-- Boundary facet `Γ_i` (`i : Fin 2 ⊕ Fin 2`) of `unitSquareOpens` (`Sum.inr 0/1` are `{x_0 = 0}`
and `{x_1 = 0}`; `Sum.inl 0/1` are `{x_0 = 1}` and `{x_1 = 1}`). -/
@[expose] def unitSquareFacet (i : Fin 2 ⊕ Fin 2) : Set Euclid2 :=
  TauCeti.polyhedronFacet (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2) i

/-- Defining formula for `unitSquareFacet`. -/
theorem unitSquareFacet_def (i : Fin 2 ⊕ Fin 2) :
    unitSquareFacet i =
      TauCeti.polyhedronFacet (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2) i := rfl

private lemma finrank_euclid2_sub_one : Module.finrank ℝ Euclid2 - 1 = 1 := by simp [Euclid2]
private lemma hausdorff_finrank_eq_one :
    (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2) = (μHE[1] : Measure Euclid2) := by
  rw [finrank_euclid2_sub_one]
private lemma unitCubeNormal_inl (k : Fin 2) :
    TauCeti.unitCubeNormal 2 (Sum.inl k) = EuclideanSpace.single k 1 := rfl
private lemma unitCubeNormal_inr (k : Fin 2) :
    TauCeti.unitCubeNormal 2 (Sum.inr k) = -EuclideanSpace.single k 1 := rfl
private lemma unitCubeThreshold_inl (k : Fin 2) :
    TauCeti.unitCubeThreshold 2 (Sum.inl k) = 1 := rfl
private lemma unitCubeThreshold_inr (k : Fin 2) :
    TauCeti.unitCubeThreshold 2 (Sum.inr k) = 0 := rfl

private lemma mem_unitSquareFacet_iff_closed_and_hyperplane (i : Fin 2 ⊕ Fin 2) {x : Euclid2} :
    x ∈ unitSquareFacet i ↔ (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ⟪x, TauCeti.unitCubeNormal 2 i⟫_ℝ = TauCeti.unitCubeThreshold 2 i := by
  rw [unitSquareFacet_def, TauCeti.polyhedronFacet_eq_closedPolyhedron_inter
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).1,
    TauCeti.closedPolyhedron_unitCube 2]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_Icc,
    TauCeti.mem_polyhedronHyperplane_iff]

/-- Coordinate characterization of the right boundary facet `Γ_{x₀ = 1}`. -/
theorem mem_unitSquareFacet_inl_zero {x : Euclid2} :
    x ∈ unitSquareFacet (Sum.inl 0) ↔ x 0 = 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_unitSquareFacet_iff_closed_and_hyperplane, unitCubeNormal_inl, unitCubeThreshold_inl,
    EuclideanSpace.inner_single_right, one_mul]
  exact ⟨fun ⟨⟨_, h1⟩, hx0⟩ ↦ ⟨hx0, h1⟩,
    fun ⟨hx0, h1⟩ ↦ ⟨⟨by rw [hx0]; exact ⟨zero_le_one, le_rfl⟩, h1⟩, hx0⟩⟩

/-- Coordinate characterization of the top boundary facet `Γ_{x₁ = 1}`. -/
theorem mem_unitSquareFacet_inl_one {x : Euclid2} :
    x ∈ unitSquareFacet (Sum.inl 1) ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 1 := by
  rw [mem_unitSquareFacet_iff_closed_and_hyperplane, unitCubeNormal_inl, unitCubeThreshold_inl,
    EuclideanSpace.inner_single_right, one_mul]
  exact ⟨fun ⟨⟨h0, _⟩, hx1⟩ ↦ ⟨h0, hx1⟩,
    fun ⟨h0, hx1⟩ ↦ ⟨⟨h0, by rw [hx1]; exact ⟨zero_le_one, le_rfl⟩⟩, hx1⟩⟩

/-- Coordinate characterization of the left Dirichlet boundary facet `Γ_{x₀ = 0}`. -/
theorem mem_unitSquareFacet_inr_zero {x : Euclid2} :
    x ∈ unitSquareFacet (Sum.inr 0) ↔ x 0 = 0 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_unitSquareFacet_iff_closed_and_hyperplane, unitCubeNormal_inr, unitCubeThreshold_inr,
    inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_eq_zero]
  exact ⟨fun ⟨⟨_, h1⟩, hx0⟩ ↦ ⟨hx0, h1⟩,
    fun ⟨hx0, h1⟩ ↦ ⟨⟨by rw [hx0]; exact ⟨le_rfl, zero_le_one⟩, h1⟩, hx0⟩⟩

/-- Coordinate characterization of the bottom Dirichlet boundary facet `Γ_{x₁ = 0}`. -/
theorem mem_unitSquareFacet_inr_one {x : Euclid2} :
    x ∈ unitSquareFacet (Sum.inr 1) ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0 := by
  rw [mem_unitSquareFacet_iff_closed_and_hyperplane, unitCubeNormal_inr, unitCubeThreshold_inr,
    inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_eq_zero]
  exact ⟨fun ⟨⟨h0, _⟩, hx1⟩ ↦ ⟨h0, hx1⟩,
    fun ⟨h0, hx1⟩ ↦ ⟨⟨h0, by rw [hx1]; exact ⟨le_rfl, zero_le_one⟩⟩, hx1⟩⟩

/-- Continuous linear global frontier trace operator on `W^{1,2}((0, 1)²)`. -/
def unitSquareFrontierTrace :
    TauCeti.W1p volume unitSquareOpens 2 →L[ℝ]
      Lp ℝ 2 ((μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
        (frontier (unitSquareOpens : Set Euclid2))) :=
  TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2

/-- Defining formula for `unitSquareFrontierTrace`. -/
theorem unitSquareFrontierTrace_def :
    unitSquareFrontierTrace =
      TauCeti.W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top
        (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2 := by rfl

/-- Continuous linear facet trace operator `T_i : W^{1,2}((0, 1)²) →L[ℝ] L²(Γ_i, μHE[1])`. -/
def unitSquareFacetTrace (i : Fin 2 ⊕ Fin 2) :
    TauCeti.W1p volume unitSquareOpens 2 →L[ℝ]
      Lp ℝ 2 ((μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
        (unitSquareFacet i)) :=
  TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2 i

/-- Defining formula for `unitSquareFacetTrace`. -/
theorem unitSquareFacetTrace_def (i : Fin 2 ⊕ Fin 2) :
    unitSquareFacetTrace i =
      TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2 i := by rfl

/-- Admissible mixed-Dirichlet Sobolev submodule
`H = {v ∈ H¹(Ω) : T_{x_0 = 0} v = 0 ∧ T_{x_1 = 0} v = 0}`. -/
def mixedDirichletSubmodule : Submodule ℝ (TauCeti.W1p volume unitSquareOpens 2) :=
  LinearMap.ker (unitSquareFacetTrace (Sum.inr 0)).toLinearMap ⊓
    LinearMap.ker (unitSquareFacetTrace (Sum.inr 1)).toLinearMap

/-- Defining formula for `mixedDirichletSubmodule`. -/
theorem mixedDirichletSubmodule_def :
    mixedDirichletSubmodule =
      LinearMap.ker (unitSquareFacetTrace (Sum.inr 0)).toLinearMap ⊓
        LinearMap.ker (unitSquareFacetTrace (Sum.inr 1)).toLinearMap := by rfl

/-- Membership characterization for `mixedDirichletSubmodule`. -/
@[simp, grind =] theorem mem_mixedDirichletSubmodule_iff
    {u : TauCeti.W1p volume unitSquareOpens 2} :
    u ∈ mixedDirichletSubmodule ↔
      unitSquareFacetTrace (Sum.inr 0) u = 0 ∧ unitSquareFacetTrace (Sum.inr 1) u = 0 := by rfl

/-- `mixedDirichletSubmodule` is closed in `W^{1,2}((0, 1)²)` as the intersection of the kernels
of two continuous linear facet trace operators. -/
theorem isClosed_mixedDirichletSubmodule :
    IsClosed (mixedDirichletSubmodule : Set (TauCeti.W1p volume unitSquareOpens 2)) :=
  (ContinuousLinearMap.isClosed_ker (unitSquareFacetTrace (Sum.inr 0))).inter
    (ContinuousLinearMap.isClosed_ker (unitSquareFacetTrace (Sum.inr 1)))

/-- Admissible mixed-boundary Sobolev Hilbert space `H = {v ∈ H¹(Ω) : v = 0 on Γ_D}`. -/
abbrev MixedEllipticSobolev : Type := mixedDirichletSubmodule

instance instNormedAddCommGroupMixedEllipticSobolev : NormedAddCommGroup MixedEllipticSobolev :=
  inferInstanceAs (NormedAddCommGroup mixedDirichletSubmodule)
instance instInnerProductSpaceMixedEllipticSobolev : InnerProductSpace ℝ MixedEllipticSobolev :=
  inferInstanceAs (InnerProductSpace ℝ mixedDirichletSubmodule)
instance instCompleteSpaceMixedEllipticSobolev : CompleteSpace MixedEllipticSobolev :=
  isClosed_mixedDirichletSubmodule.completeSpace_coe
instance instSecondCountableTopologyMixedEllipticSobolev :
    SecondCountableTopology MixedEllipticSobolev := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology (TauCeti.W1p volume unitSquareOpens 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instMeasurableSpaceMixedEllipticSobolev : MeasurableSpace MixedEllipticSobolev :=
  borel MixedEllipticSobolev
instance instBorelSpaceMixedEllipticSobolev : BorelSpace MixedEllipticSobolev := ⟨rfl⟩

/-! ### Section 2: Coordinate bridge, smooth-to-Sobolev lift, and `manufacturedSolSobolev` -/

private lemma contDiff_of_admissible {v : ℝ × ℝ → ℝ} (hv : IsAdmissibleEllipticTest v) :
    ContDiff ℝ 1 v := (isAdmissibleEllipticTest_iff.mp hv).1
private lemma eq_zero_of_admissible {v : ℝ × ℝ → ℝ} (hv : IsAdmissibleEllipticTest v) :
    ∀ p ∈ dirichletBoundary, v p = 0 := (isAdmissibleEllipticTest_iff.mp hv).2

/-- Coordinate identification `euclidToPair x = (x 0, x 1)` from `Euclid2` to `ℝ × ℝ`. -/
def euclidToPair (x : Euclid2) : ℝ × ℝ := (x 0, x 1)

/-- Defining formula for `euclidToPair`. -/
theorem euclidToPair_def : euclidToPair = fun x ↦ (x 0, x 1) := by rfl

/-- Pointwise evaluation of `euclidToPair`. -/
@[simp, grind =] theorem euclidToPair_apply (x : Euclid2) : euclidToPair x = (x 0, x 1) := by rfl

private def euclidToPairCLM : Euclid2 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

/-- Continuity of `euclidToPair`. -/
theorem continuous_euclidToPair : Continuous euclidToPair := euclidToPairCLM.continuous

private def pairToEuclid (p : ℝ × ℝ) : Euclid2 :=
  p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1

private lemma measurePreserving_euclidToPair : MeasurePreserving euclidToPair volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma measurableEmbedding_euclidToPair : MeasurableEmbedding euclidToPair :=
  Homeomorph.measurableEmbedding
    { toFun := euclidToPair, invFun := pairToEuclid
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp [pairToEuclid, euclidToPair]
      right_inv := fun p ↦ by ext <;> simp [pairToEuclid, euclidToPair]
      continuous_toFun := euclidToPairCLM.continuous
      continuous_invFun :=
        (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const) }

private lemma preimage_euclidToPair_unitSquareOpen :
    euclidToPair ⁻¹' unitSquareOpen = (unitSquareOpens : Set Euclid2) := by
  ext x; change euclidToPair x ∈ unitSquareOpen ↔ x ∈ unitSquareOpens
  rw [mem_unitSquareOpen, mem_unitSquareOpens, euclidToPair_apply]; simp only [Set.mem_Ioo]; tauto

/-- Volume-preserving integral identity equating 2D set integrals over `unitSquareOpens` in
`Euclid2` with set integrals over `unitSquareOpen = (0, 1)²` in `ℝ × ℝ`. -/
theorem setIntegral_unitSquareOpens_comp_euclidToPair (F : ℝ × ℝ → ℝ) :
    (∫ x in (unitSquareOpens : Set Euclid2), F (euclidToPair x)) = ∫ p in unitSquareOpen, F p :=
  preimage_euclidToPair_unitSquareOpen ▸ measurePreserving_euclidToPair.setIntegral_preimage_emb
    measurableEmbedding_euclidToPair F unitSquareOpen

private lemma setIntegral_unitSquareOpen_eq_iterated_local {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p in unitSquareOpen, F p) = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F (x, y) := by
  have hInt : IntegrableOn F (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [unitSquareOpen_def, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod F hInt]
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private def rightEdgeEmbed (y : ℝ) : Euclid2 :=
  EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1
private def topEdgeEmbed (x : ℝ) : Euclid2 :=
  x • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private lemma isometry_rightEdgeEmbed : Isometry rightEdgeEmbed :=
  Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show rightEdgeEmbed y₁ - rightEdgeEmbed y₂ =
        (y₁ - y₂) • TauCeti.unitCubeNormal 2 (Sum.inl 1) by
      rw [unitCubeNormal_inl]; ext i; fin_cases i <;> simp [rightEdgeEmbed],
      norm_smul, TauCeti.norm_unitCubeNormal, mul_one]

private lemma isometry_topEdgeEmbed : Isometry topEdgeEmbed :=
  Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show topEdgeEmbed x₁ - topEdgeEmbed x₂ =
        (x₁ - x₂) • TauCeti.unitCubeNormal 2 (Sum.inl 0) by
      rw [unitCubeNormal_inl]; ext i; fin_cases i <;> simp [topEdgeEmbed],
      norm_smul, TauCeti.norm_unitCubeNormal, mul_one]

private lemma setIntegral_facet_of_isometry {e : ℝ → Euclid2} {S : Set Euclid2}
    (he : Isometry e) (hpre : e ⁻¹' S = Set.Icc (0 : ℝ) 1) (hsub : S ⊆ Set.range e)
    (G : Euclid2 → ℝ) : (∫ x in S, G x ∂μHE[1]) = ∫ t in (0 : ℝ)..1, G (e t) := by
  have hemb : MeasurableEmbedding e := he.isClosedEmbedding.measurableEmbedding
  have hvol_real : (μHE[1] : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  have hmp : MeasurePreserving e (volume.restrict (Set.Icc (0 : ℝ) 1))
      ((μHE[1] : Measure Euclid2).restrict S) :=
    ⟨hemb.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
        Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter, ← hvol_real,
        he.euclideanHausdorffMeasure_preimage,
        Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hsub)]⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact (hmp.integral_comp hemb G).symm

private lemma setIntegral_unitSquareFacet_inl_zero (G : Euclid2 → ℝ) :
    (∫ x in unitSquareFacet (Sum.inl 0), G x ∂μHE[1]) =
      ∫ y in (0 : ℝ)..1, G (rightEdgeEmbed y) :=
  setIntegral_facet_of_isometry isometry_rightEdgeEmbed
    (by ext y; rw [Set.mem_preimage, mem_unitSquareFacet_inl_zero]; simp [rightEdgeEmbed])
    (fun x hx ↦ ⟨x 1, by
      obtain ⟨hx0, _⟩ := mem_unitSquareFacet_inl_zero.1 hx
      ext i; fin_cases i <;> simp [rightEdgeEmbed, hx0]⟩) G

private lemma setIntegral_unitSquareFacet_inl_one (G : Euclid2 → ℝ) :
    (∫ x in unitSquareFacet (Sum.inl 1), G x ∂μHE[1]) = ∫ x in (0 : ℝ)..1, G (topEdgeEmbed x) :=
  setIntegral_facet_of_isometry isometry_topEdgeEmbed
    (by ext x; rw [Set.mem_preimage, mem_unitSquareFacet_inl_one]; simp [topEdgeEmbed])
    (fun z hz ↦ ⟨z 0, by
      obtain ⟨_, hz1⟩ := mem_unitSquareFacet_inl_one.1 hz
      ext i; fin_cases i <;> simp [topEdgeEmbed, hz1]⟩) G

/-- Euclidean gradient vector `(∂_x v(x_0, x_1), ∂_y v(x_0, x_1))` in `Euclid2` associated with a
planar function `v : ℝ × ℝ → ℝ`. -/
def euclidGradVec (v : ℝ × ℝ → ℝ) (x : Euclid2) : Euclid2 :=
  partialX v (euclidToPair x) • EuclideanSpace.single 0 1 +
    partialY v (euclidToPair x) • EuclideanSpace.single 1 1

/-- Defining formula for `euclidGradVec`. -/
theorem euclidGradVec_def (v : ℝ × ℝ → ℝ) (x : Euclid2) :
    euclidGradVec v x =
      partialX v (euclidToPair x) • EuclideanSpace.single 0 1 +
        partialY v (euclidToPair x) • EuclideanSpace.single 1 1 := by rfl

private lemma gradient_comp_euclidToPair {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (x : Euclid2) :
    ∇ (v ∘ euclidToPair) x = euclidGradVec v x := by
  have hdiff : DifferentiableAt ℝ v (x 0, x 1) := (hv.differentiable one_ne_zero) (x 0, x 1)
  have hdiff_ep : DifferentiableAt ℝ v (euclidToPair x) :=
    (hv.differentiable one_ne_zero) (euclidToPair x)
  have hpx : partialX v (euclidToPair x) = fderiv ℝ v (euclidToPair x) (1, 0) := by
    rw [euclidToPair_apply, partialX_apply]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (x 0)
      ((hasDerivAt_id (x 0)).prodMk (hasDerivAt_const (x 0) (x 1)))).deriv
  have hpy : partialY v (euclidToPair x) = fderiv ℝ v (euclidToPair x) (0, 1) := by
    rw [euclidToPair_apply, partialY_apply]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (x 1)
      ((hasDerivAt_const (x 1) (x 0)).prodMk (hasDerivAt_id (x 1)))).deriv
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2
    ((hdiff_ep.hasFDerivAt.comp x euclidToPairCLM.hasFDerivAt).congr_fderiv ?_))
  ext d
  have hd : euclidToPairCLM d = d 0 • ((1 : ℝ), (0 : ℝ)) + d 1 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [euclidToPairCLM]
  simp only [ContinuousLinearMap.comp_apply, hd, map_add, map_smul, smul_eq_mul, add_apply,
    smul_apply, InnerProductSpace.toDual_apply_apply, euclidGradVec_def,
    EuclideanSpace.inner_single_left, conj_trivial, hpx, hpy]; ring

private lemma exists_w1p_of_contDiff {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    ∃ V : TauCeti.W1p volume unitSquareOpens 2,
      TauCeti.W1p.value V =ᵐ[volume.restrict (unitSquareOpens : Set Euclid2)] (v ∘ euclidToPair) ∧
      TauCeti.W1p.gradient V =ᵐ[volume.restrict (unitSquareOpens : Set Euclid2)]
        euclidGradVec v :=
  let ⟨V, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitSquareOpens) (p := 2) isOpen_univ
    (hv.comp euclidToPairCLM.contDiff).contDiffOn
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2.isCompact_closure
    subset_closure (subset_univ _)
  ⟨V, hval, hgrad.trans (Filter.Eventually.of_forall (gradient_comp_euclidToPair hv))⟩

private def liftC1ToW1p (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ 1 v) :
    TauCeti.W1p volume unitSquareOpens 2 := (exists_w1p_of_contDiff hv).choose

private lemma value_liftC1ToW1p_ae (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ 1 v) :
    TauCeti.W1p.value (liftC1ToW1p v hv) =ᵐ[volume.restrict (unitSquareOpens : Set Euclid2)]
      v ∘ euclidToPair := (exists_w1p_of_contDiff hv).choose_spec.1

private lemma gradient_liftC1ToW1p_ae (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ 1 v) :
    TauCeti.W1p.gradient (liftC1ToW1p v hv) =ᵐ[volume.restrict (unitSquareOpens : Set Euclid2)]
      euclidGradVec v := (exists_w1p_of_contDiff hv).choose_spec.2

private lemma unitSquareFacetTrace_liftC1ToW1p_ae (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ 1 v)
    (i : Fin 2 ⊕ Fin 2) :
    unitSquareFacetTrace i (liftC1ToW1p v hv) =ᵐ[
      (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict (unitSquareFacet i)]
      v ∘ euclidToPair :=
  TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2 i
    (hv.continuous.comp euclidToPairCLM.continuous).continuousOn (value_liftC1ToW1p_ae v hv)

private lemma liftC1ToW1p_mem_mixedDirichletSubmodule {v : ℝ × ℝ → ℝ}
    (hv : IsAdmissibleEllipticTest v) :
    liftC1ToW1p v (isAdmissibleEllipticTest_iff.mp hv).1 ∈ mixedDirichletSubmodule := by
  rw [mem_mixedDirichletSubmodule_iff, Lp.eq_zero_iff_ae_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  refine ⟨?_, ?_⟩
  · filter_upwards [unitSquareFacetTrace_liftC1ToW1p_ae v (contDiff_of_admissible hv) (Sum.inr 0),
      ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ (Sum.inr 0))] with x htr hx
    exact htr.trans (eq_zero_of_admissible hv _
      (mem_dirichletBoundary.mpr (Or.inl (mem_unitSquareFacet_inr_zero.1 hx))))
  · filter_upwards [unitSquareFacetTrace_liftC1ToW1p_ae v (contDiff_of_admissible hv) (Sum.inr 1),
      ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ (Sum.inr 1))] with x htr hx
    exact htr.trans (eq_zero_of_admissible hv _
      (mem_dirichletBoundary.mpr (Or.inr (mem_unitSquareFacet_inr_one.1 hx))))

/-- Canonical lift of an admissible smooth test function `v ∈ {w ∈ C¹(ℝ²) : w = 0 on Γ_D}` into
the mixed-Dirichlet Sobolev Hilbert space `MixedEllipticSobolev`. -/
def liftAdmissibleToSobolev (v : ℝ × ℝ → ℝ) (hv : IsAdmissibleEllipticTest v) :
    MixedEllipticSobolev :=
  ⟨liftC1ToW1p v (isAdmissibleEllipticTest_iff.mp hv).1,
    liftC1ToW1p_mem_mixedDirichletSubmodule hv⟩

/-- Almost-everywhere value characterization of `liftAdmissibleToSobolev` on `(0, 1)²`. -/
theorem value_liftAdmissibleToSobolev_ae (v : ℝ × ℝ → ℝ) (hv : IsAdmissibleEllipticTest v) :
    TauCeti.W1p.value (liftAdmissibleToSobolev v hv).1 =ᵐ[
      volume.restrict (unitSquareOpens : Set Euclid2)] v ∘ euclidToPair :=
  value_liftC1ToW1p_ae v (isAdmissibleEllipticTest_iff.mp hv).1

/-- Almost-everywhere weak-gradient characterization of `liftAdmissibleToSobolev` on `(0, 1)²`. -/
theorem gradient_liftAdmissibleToSobolev_ae (v : ℝ × ℝ → ℝ) (hv : IsAdmissibleEllipticTest v) :
    TauCeti.W1p.gradient (liftAdmissibleToSobolev v hv).1 =ᵐ[
      volume.restrict (unitSquareOpens : Set Euclid2)] euclidGradVec v :=
  gradient_liftC1ToW1p_ae v (isAdmissibleEllipticTest_iff.mp hv).1

/-- Almost-everywhere facet trace characterization of `liftAdmissibleToSobolev` across facets. -/
theorem unitSquareFacetTrace_liftAdmissibleToSobolev_ae (v : ℝ × ℝ → ℝ)
    (hv : IsAdmissibleEllipticTest v) (i : Fin 2 ⊕ Fin 2) :
    unitSquareFacetTrace i (liftAdmissibleToSobolev v hv).1 =ᵐ[
      (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict (unitSquareFacet i)]
      v ∘ euclidToPair :=
  unitSquareFacetTrace_liftC1ToW1p_ae v (isAdmissibleEllipticTest_iff.mp hv).1 i

/-- Congruence on `(0, 1)²` for `liftAdmissibleToSobolev`. -/
theorem liftAdmissibleToSobolev_congr {u v : ℝ × ℝ → ℝ} (hu : IsAdmissibleEllipticTest u)
    (hv : IsAdmissibleEllipticTest v) (h : ∀ p ∈ unitSquareOpen, u p = v p) :
    liftAdmissibleToSobolev u hu = liftAdmissibleToSobolev v hv := by
  apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_liftAdmissibleToSobolev_ae u hu, value_liftAdmissibleToSobolev_ae v hv,
    ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hxu hxv hx
  exact hxu.trans ((h (euclidToPair x)
    (by rwa [← Set.mem_preimage, preimage_euclidToPair_unitSquareOpen])).trans hxv.symm)

/-- Zero property for `liftAdmissibleToSobolev`. -/
theorem liftAdmissibleToSobolev_zero :
    liftAdmissibleToSobolev 0 isAdmissibleEllipticTest_zero = 0 := by
  apply Subtype.ext; apply TauCeti.W1p.ext_value
  rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply 0, map_zero, Lp.eq_zero_iff_ae_eq_zero]
  exact value_liftAdmissibleToSobolev_ae 0 isAdmissibleEllipticTest_zero

/-- Additivity of `liftAdmissibleToSobolev`. -/
theorem liftAdmissibleToSobolev_add {u v : ℝ × ℝ → ℝ} (hu : IsAdmissibleEllipticTest u)
    (hv : IsAdmissibleEllipticTest v) :
    liftAdmissibleToSobolev (u + v) (hu.add hv) =
      liftAdmissibleToSobolev u hu + liftAdmissibleToSobolev v hv := by
  apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_liftAdmissibleToSobolev_ae (u + v) (hu.add hv),
    TauCeti.W1p.value_add_ae (liftAdmissibleToSobolev u hu).1 (liftAdmissibleToSobolev v hv).1,
    value_liftAdmissibleToSobolev_ae u hu,
    value_liftAdmissibleToSobolev_ae v hv] with x hxuv hxadd hxu hxv
  rw [hxuv, Function.comp_apply, Pi.add_apply, Submodule.coe_add, hxadd, Pi.add_apply, hxu, hxv,
    Function.comp_apply, Function.comp_apply]

/-- Scalar homogeneity of `liftAdmissibleToSobolev`. -/
theorem liftAdmissibleToSobolev_smul (c : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : IsAdmissibleEllipticTest u) :
    liftAdmissibleToSobolev (c • u) (hu.smul c) = c • liftAdmissibleToSobolev u hu := by
  apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_liftAdmissibleToSobolev_ae (c • u) (hu.smul c),
    TauCeti.W1p.value_smul_ae c (liftAdmissibleToSobolev u hu).1,
    value_liftAdmissibleToSobolev_ae u hu] with x hxcu hxsmul hxu
  rw [hxcu, Function.comp_apply, Pi.smul_apply, Submodule.coe_smul_of_tower, hxsmul,
    Pi.smul_apply, hxu, Function.comp_apply]

/-- Canonical lift of the manufactured analytical solution `u_exact(x, y) = sin(π x) sin(π y)`
into `MixedEllipticSobolev`. -/
def manufacturedSolSobolev : MixedEllipticSobolev :=
  liftAdmissibleToSobolev manufacturedSol isAdmissibleEllipticTest_manufacturedSol

/-- Defining formula for `manufacturedSolSobolev`. -/
theorem manufacturedSolSobolev_def :
    manufacturedSolSobolev =
      liftAdmissibleToSobolev manufacturedSol isAdmissibleEllipticTest_manufacturedSol := by rfl

private def fullSineTest (k : ℕ) (p : ℝ × ℝ) : ℝ := dirichletSineFn k p.1 * dirichletSineFn 0 p.2
private lemma isAdmissibleEllipticTest_fullSineTest (k : ℕ) :
    IsAdmissibleEllipticTest (fullSineTest k) := by
  rw [isAdmissibleEllipticTest_iff]; refine ⟨?_, fun ⟨x, y⟩ hmem ↦ ?_⟩
  · have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ dirichletSineFn k p.1) := by
      rw [funext fun p : ℝ × ℝ ↦ dirichletSineFn_def k p.1]
      exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ dirichletSineFn 0 p.2) := by
      rw [funext fun p : ℝ × ℝ ↦ dirichletSineFn_def 0 p.2]
      exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
    exact h1.mul h2
  · rcases mem_dirichletBoundary.mp hmem with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
      simp [fullSineTest, dirichletSineFn_def]
private def fullSineSobolev (k : ℕ) : MixedEllipticSobolev :=
  liftAdmissibleToSobolev (fullSineTest k) (isAdmissibleEllipticTest_fullSineTest k)

/-- `MixedEllipticSobolev` is genuinely infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_mixedEllipticSobolev :
    ¬ FiniteDimensional ℝ MixedEllipticSobolev := by
  intro _
  let L : MixedEllipticSobolev →ₗ[ℝ] Lp ℝ 2 (volume.restrict (unitSquareOpens : Set Euclid2)) :=
    TauCeti.W1p.valueL.toLinearMap.comp mixedDirichletSubmodule.subtype
  have h00 : (∫ y in (0 : ℝ)..1, dirichletSineFn 0 y * dirichletSineFn 0 y) = 1 := by
    simpa using intervalIntegral_dirichletSineFn_mul 0 0
  have horth : Orthonormal ℝ (fun k : ℕ ↦ L (fullSineSobolev k)) := by
    rw [orthonormal_iff_ite]; intro k m
    dsimp only [L, LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
    rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.inner_value_eq_setIntegral]
    have hae : (fun x : Euclid2 ↦
        TauCeti.W1p.value (fullSineSobolev k).1 x *
          TauCeti.W1p.value (fullSineSobolev m).1 x) =ᵐ[
          volume.restrict (unitSquareOpens : Set Euclid2)]
        fun x ↦ fullSineTest k (euclidToPair x) * fullSineTest m (euclidToPair x) := by
      filter_upwards [
        value_liftAdmissibleToSobolev_ae _ (isAdmissibleEllipticTest_fullSineTest k),
        value_liftAdmissibleToSobolev_ae _ (isAdmissibleEllipticTest_fullSineTest m)] with x hk hm
      exact congrArg₂ (· * ·) hk hm
    have hcont : Continuous (fun p : ℝ × ℝ ↦ fullSineTest k p * fullSineTest m p) :=
      (contDiff_of_admissible (isAdmissibleEllipticTest_fullSineTest k)).continuous.mul
        (contDiff_of_admissible (isAdmissibleEllipticTest_fullSineTest m)).continuous
    rw [integral_congr_ae hae, setIntegral_unitSquareOpens_comp_euclidToPair
        (fun p ↦ fullSineTest k p * fullSineTest m p),
      setIntegral_unitSquareOpen_eq_iterated_local hcont]
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, fullSineTest k (x, y) * fullSineTest m (x, y)) =
        dirichletSineFn k x * dirichletSineFn m x := fun x ↦ by
      rw [show (fun y : ℝ ↦ fullSineTest k (x, y) * fullSineTest m (x, y)) =
          fun y ↦ (dirichletSineFn k x * dirichletSineFn m x) *
            (dirichletSineFn 0 y * dirichletSineFn 0 y) from
        funext fun _ ↦ by dsimp [fullSineTest]; ring,
        intervalIntegral.integral_const_mul, h00, mul_one]
    simp_rw [hinner]; exact intervalIntegral_dirichletSineFn_mul k m
  exact Infinite.not_finite (LinearIndependent.of_comp L horth.linearIndependent).finite

/-! ### Sobolev bilinear form, Neumann trace load functional, and elliptic energy -/

/-- Variable-coefficient elliptic bilinear form on `MixedEllipticSobolev`:
`a(u, w) = ∫_Ω ((1 + x_0 + x_1) ⟪∇u, ∇w⟫ + u w)`. -/
def sobolevEllipticBilinear (u w : MixedEllipticSobolev) : ℝ :=
  ∫ x in (unitSquareOpens : Set Euclid2),
    ((1 + x 0 + x 1) * ⟪TauCeti.W1p.gradient u.1 x, TauCeti.W1p.gradient w.1 x⟫_ℝ +
      TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x)

/-- Defining formula for `sobolevEllipticBilinear`. -/
theorem sobolevEllipticBilinear_def (u w : MixedEllipticSobolev) :
    sobolevEllipticBilinear u w =
      ∫ x in (unitSquareOpens : Set Euclid2),
        ((1 + x 0 + x 1) * ⟪TauCeti.W1p.gradient u.1 x, TauCeti.W1p.gradient w.1 x⟫_ℝ +
          TauCeti.W1p.value u.1 x * TauCeti.W1p.value w.1 x) := by rfl

/-- Symmetry of the variable-coefficient elliptic bilinear form `sobolevEllipticBilinear`. -/
theorem sobolevEllipticBilinear_comm (u w : MixedEllipticSobolev) :
    sobolevEllipticBilinear u w = sobolevEllipticBilinear w u := by
  rw [sobolevEllipticBilinear_def, sobolevEllipticBilinear_def]
  exact setIntegral_congr_fun unitSquareOpens.isOpen.measurableSet fun x _ ↦ by
    rw [real_inner_comm]; ring

/-- Linear load functional on `MixedEllipticSobolev` combining the volume source integral and the
right and top Neumann facet trace integrals. -/
def sobolevEllipticLoad (w : MixedEllipticSobolev) : ℝ :=
  (∫ x in (unitSquareOpens : Set Euclid2),
      manufacturedSource (euclidToPair x) * TauCeti.W1p.value w.1 x) +
    (∫ x in unitSquareFacet (Sum.inl 0),
      neumannFluxRight (x 1) * unitSquareFacetTrace (Sum.inl 0) w.1 x ∂μHE[1]) +
    (∫ x in unitSquareFacet (Sum.inl 1),
      neumannFluxTop (x 0) * unitSquareFacetTrace (Sum.inl 1) w.1 x ∂μHE[1])

/-- Defining formula for `sobolevEllipticLoad`. -/
theorem sobolevEllipticLoad_def (w : MixedEllipticSobolev) :
    sobolevEllipticLoad w =
      (∫ x in (unitSquareOpens : Set Euclid2),
          manufacturedSource (euclidToPair x) * TauCeti.W1p.value w.1 x) +
        (∫ x in unitSquareFacet (Sum.inl 0),
          neumannFluxRight (x 1) * unitSquareFacetTrace (Sum.inl 0) w.1 x ∂μHE[1]) +
        (∫ x in unitSquareFacet (Sum.inl 1),
          neumannFluxTop (x 0) * unitSquareFacetTrace (Sum.inl 1) w.1 x ∂μHE[1]) := by rfl

private lemma isFiniteMeasure_restrict_unitSquareFacet (i : Fin 2 ⊕ Fin 2) :
    IsFiniteMeasure ((μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
      (unitSquareFacet i)) := by
  rw [hausdorff_finrank_eq_one]; refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, unitSquareFacet_def,
    TauCeti.euclideanHausdorffMeasure_polyhedronFacet_unitCube (n := 1) i]
  exact ENNReal.one_lt_top

private lemma integrable_bdd_mul_unitSquareFacetTrace (i : Fin 2 ⊕ Fin 2)
    (w : MixedEllipticSobolev) {g : Euclid2 → ℝ} (hg : Continuous g) {C : ℝ}
    (hbdd : ∀ x ∈ unitSquareFacet i, ‖g x‖ ≤ C) :
    Integrable (fun x : Euclid2 ↦ g x * unitSquareFacetTrace i w.1 x)
      ((μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict (unitSquareFacet i)) := by
  have _ := isFiniteMeasure_restrict_unitSquareFacet i
  refine ((Lp.memLp (unitSquareFacetTrace i w.1)).integrable one_le_two).bdd_mul
    hg.aestronglyMeasurable (c := C) ?_
  filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet _ _ i)] with x hx
  exact hbdd x hx

private lemma norm_neumannFlux_line_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖-Real.pi * (2 + t) * Real.sin (Real.pi * t)‖ ≤ Real.pi * 3 := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
    abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 + t)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
    (by positivity [Real.pi_pos, ht.1])).trans (by nlinarith [Real.pi_pos, ht.2])

/-- Equivalence of `sobolevEllipticLoad` with a single boundary integral over the Neumann union
`Γ_N = Γ_{right} ∪ Γ_{top}` against `unitSquareFrontierTrace` (via corner ridge nullity). -/
theorem sobolevEllipticLoad_eq_neumannUnion_frontierTrace (w : MixedEllipticSobolev) :
    sobolevEllipticLoad w =
      (∫ x in (unitSquareOpens : Set Euclid2),
          manufacturedSource (euclidToPair x) * TauCeti.W1p.value w.1 x) +
        ∫ x in unitSquareFacet (Sum.inl 0) ∪ unitSquareFacet (Sum.inl 1),
          neumannFlux (euclidToPair x) * unitSquareFrontierTrace w.1 x ∂μHE[1] := by
  have hnull : (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2)
      (unitSquareFacet (Sum.inl 0) ∩ unitSquareFacet (Sum.inl 1)) = 0 := by
    rw [show unitSquareFacet (Sum.inl 0) ∩ unitSquareFacet (Sum.inl 1) =
        TauCeti.polyhedronRidge (TauCeti.unitCubeNormal 2) (TauCeti.unitCubeThreshold 2)
          (Sum.inl 0) (Sum.inl 1) by
      ext x; rw [Set.mem_inter_iff, unitSquareFacet_def, unitSquareFacet_def,
        TauCeti.mem_polyhedronFacet_iff, TauCeti.mem_polyhedronFacet_iff,
        TauCeti.mem_polyhedronRidge_iff]; tauto]
    exact TauCeti.euclideanHausdorffMeasure_polyhedronRidge_eq_zero
      (TauCeti.norm_unitCubeNormal 2) (TauCeti.pairwise_ne_unitCubeNormal 2)
      (TauCeti.unitCubeThreshold 2) (by decide)
  have hm0 := TauCeti.measurableSet_polyhedronFacet (TauCeti.unitCubeNormal 2)
    (TauCeti.unitCubeThreshold 2) (Sum.inl 0)
  have hm1 := TauCeti.measurableSet_polyhedronFacet (TauCeti.unitCubeNormal 2)
    (TauCeti.unitCubeThreshold 2) (Sum.inl 1)
  have htr : ∀ i : Fin 2 ⊕ Fin 2, (unitSquareFacetTrace i w.1 : Euclid2 → ℝ) =ᵐ[
      (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict (unitSquareFacet i)]
      (unitSquareFrontierTrace w.1 : Euclid2 → ℝ) := fun i ↦ by
    rw [unitSquareFacetTrace_def, unitSquareFrontierTrace_def]
    exact TauCeti.W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace (p := 2)
      ENNReal.ofNat_ne_top (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).2 i w.1
  let F_fr : Euclid2 → ℝ := fun x ↦ neumannFlux (euclidToPair x) * unitSquareFrontierTrace w.1 x
  let F0 : Euclid2 → ℝ := fun x ↦ neumannFluxRight (x 1) * unitSquareFacetTrace (Sum.inl 0) w.1 x
  let F1 : Euclid2 → ℝ := fun x ↦ neumannFluxTop (x 0) * unitSquareFacetTrace (Sum.inl 1) w.1 x
  have heq0 : F_fr =ᵐ[(μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
      (unitSquareFacet (Sum.inl 0))] F0 := by
    filter_upwards [htr (Sum.inl 0), ae_restrict_mem hm0] with x hxtr hxm
    exact congrArg₂ (· * ·)
      (by rw [euclidToPair_apply, (mem_unitSquareFacet_inl_zero.1 hxm).1, neumannFlux_right])
      hxtr.symm
  have heq1 : F_fr =ᵐ[(μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
      (unitSquareFacet (Sum.inl 1))] F1 := by
    filter_upwards [htr (Sum.inl 1), ae_restrict_mem hm1] with x hxtr hxm
    exact congrArg₂ (· * ·)
      (by rw [euclidToPair_apply, (mem_unitSquareFacet_inl_one.1 hxm).2, neumannFlux_top])
      hxtr.symm
  have hc0 : Continuous (fun x : Euclid2 ↦ neumannFluxRight (x 1)) := by
    rw [funext fun x : Euclid2 ↦ neumannFluxRight_def (x 1)]
    have _ := (EuclideanSpace.proj (1 : Fin 2) : Euclid2 →L[ℝ] ℝ).continuous; fun_prop
  have hc1 : Continuous (fun x : Euclid2 ↦ neumannFluxTop (x 0)) := by
    rw [funext fun x : Euclid2 ↦ neumannFluxTop_def (x 0)]
    have _ := (EuclideanSpace.proj (0 : Fin 2) : Euclid2 →L[ℝ] ℝ).continuous; fun_prop
  have hint0 : IntegrableOn F_fr (unitSquareFacet (Sum.inl 0))
      (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2) :=
    (integrable_congr heq0).mpr <| integrable_bdd_mul_unitSquareFacetTrace (Sum.inl 0) w hc0
      fun x hx ↦ neumannFluxRight_def (x 1) ▸
        norm_neumannFlux_line_le (mem_unitSquareFacet_inl_zero.1 hx).2
  have hint1 : IntegrableOn F_fr (unitSquareFacet (Sum.inl 1))
      (μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2) :=
    (integrable_congr heq1).mpr <| integrable_bdd_mul_unitSquareFacetTrace (Sum.inl 1) w hc1
      fun x hx ↦ neumannFluxTop_def (x 0) ▸
        norm_neumannFlux_line_le (mem_unitSquareFacet_inl_one.1 hx).1
  have hunion := (MeasureTheory.setIntegral_union₀ hnull hm1.nullMeasurableSet hint0 hint1).trans
    (congrArg₂ (· + ·) (integral_congr_ae heq0) (integral_congr_ae heq1))
  rw [hausdorff_finrank_eq_one] at hunion
  rw [sobolevEllipticLoad_def, add_assoc]; exact congrArg _ hunion.symm

/-- Sobolev elliptic energy functional `J(v) = (1 / 2) a(v, v) - ℓ(v)` on
`MixedEllipticSobolev`. -/
def sobolevEllipticEnergy (v : MixedEllipticSobolev) : ℝ :=
  (1 / 2) * sobolevEllipticBilinear v v - sobolevEllipticLoad v

/-- Defining formula for `sobolevEllipticEnergy`. -/
theorem sobolevEllipticEnergy_def (v : MixedEllipticSobolev) :
    sobolevEllipticEnergy v = (1 / 2) * sobolevEllipticBilinear v v - sobolevEllipticLoad v := by
  rfl

/-- Exact consistency of `sobolevEllipticBilinear` with `ellipticBilinear` on lifted admissible
`C¹` test functions. -/
theorem sobolevEllipticBilinear_liftAdmissibleToSobolev {u w : ℝ × ℝ → ℝ}
    (hu : IsAdmissibleEllipticTest u) (hw : IsAdmissibleEllipticTest w) :
    sobolevEllipticBilinear (liftAdmissibleToSobolev u hu) (liftAdmissibleToSobolev w hw) =
      ellipticBilinear u w := by
  rw [sobolevEllipticBilinear_def,
    ellipticBilinear_eq_setIntegral (contDiff_of_admissible hu) (contDiff_of_admissible hw),
    ← setIntegral_unitSquareOpens_comp_euclidToPair]
  refine integral_congr_ae ?_
  filter_upwards [gradient_liftAdmissibleToSobolev_ae u hu,
    gradient_liftAdmissibleToSobolev_ae w hw, value_liftAdmissibleToSobolev_ae u hu,
    value_liftAdmissibleToSobolev_ae w hw] with x hgu hgw hvu hvw
  have hinner : ⟪TauCeti.W1p.gradient (liftAdmissibleToSobolev u hu).1 x,
      TauCeti.W1p.gradient (liftAdmissibleToSobolev w hw).1 x⟫_ℝ =
      partialX u (euclidToPair x) * partialX w (euclidToPair x) +
        partialY u (euclidToPair x) * partialY w (euclidToPair x) := by
    rw [hgu, hgw, euclidGradVec_def, euclidGradVec_def, inner_add_left, inner_add_right,
      inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply]; simp; ring
  rw [hinner, hvu, hvw, Function.comp_apply, Function.comp_apply, euclidToPair_apply,
    ellipticWeight_apply]

/-- Exact consistency of `sobolevEllipticLoad` with `ellipticLoad` on lifted admissible `C¹` test
functions. -/
theorem sobolevEllipticLoad_liftAdmissibleToSobolev {w : ℝ × ℝ → ℝ}
    (hw : IsAdmissibleEllipticTest w) :
    sobolevEllipticLoad (liftAdmissibleToSobolev w hw) = ellipticLoad w := by
  rw [sobolevEllipticLoad_def, ellipticLoad_eq_setIntegral (contDiff_of_admissible hw).continuous]
  have hvol : (∫ x in (unitSquareOpens : Set Euclid2),
      manufacturedSource (euclidToPair x) *
        TauCeti.W1p.value (liftAdmissibleToSobolev w hw).1 x) =
      ∫ p in unitSquareOpen, manufacturedSource p * w p := by
    rw [← setIntegral_unitSquareOpens_comp_euclidToPair]; refine integral_congr_ae ?_
    filter_upwards [value_liftAdmissibleToSobolev_ae w hw] with x hxw
    exact congrArg (manufacturedSource (euclidToPair x) * ·) hxw
  have htr_eq : ∀ (k : Fin 2) (g : Euclid2 → ℝ),
      (∫ x in unitSquareFacet (Sum.inl k),
          g x * unitSquareFacetTrace (Sum.inl k) (liftAdmissibleToSobolev w hw).1 x ∂μHE[1]) =
        ∫ x in unitSquareFacet (Sum.inl k), g x * w (euclidToPair x) ∂μHE[1] := fun k g ↦ by
    let G1 : Euclid2 → ℝ := fun x ↦
      g x * unitSquareFacetTrace (Sum.inl k) (liftAdmissibleToSobolev w hw).1 x
    have hae : G1 =ᵐ[(μHE[Module.finrank ℝ Euclid2 - 1] : Measure Euclid2).restrict
        (unitSquareFacet (Sum.inl k))] fun x ↦ g x * w (euclidToPair x) := by
      filter_upwards [unitSquareFacetTrace_liftAdmissibleToSobolev_ae w hw (Sum.inl k)] with x hx
      exact congrArg (g x * ·) hx
    rw [hausdorff_finrank_eq_one] at hae; exact integral_congr_ae hae
  rw [hvol, htr_eq 0 (fun x ↦ neumannFluxRight (x 1)), setIntegral_unitSquareFacet_inl_zero,
    htr_eq 1 (fun x ↦ neumannFluxTop (x 0)), setIntegral_unitSquareFacet_inl_one]
  exact congrArg₂ (· + ·)
    (congrArg (_ + ·) (intervalIntegral.integral_congr fun y _ ↦ by simp [rightEdgeEmbed]))
    (intervalIntegral.integral_congr fun x _ ↦ by simp [topEdgeEmbed])

/-- Exact consistency of `sobolevEllipticEnergy` with `ellipticEnergy` on lifted admissible `C¹`
test functions. -/
theorem sobolevEllipticEnergy_liftAdmissibleToSobolev {u : ℝ × ℝ → ℝ}
    (hu : IsAdmissibleEllipticTest u) :
    sobolevEllipticEnergy (liftAdmissibleToSobolev u hu) = ellipticEnergy u := by
  rw [sobolevEllipticEnergy_def, ellipticEnergy_def,
    sobolevEllipticBilinear_liftAdmissibleToSobolev hu hu,
    sobolevEllipticLoad_liftAdmissibleToSobolev hu]

end

end Papers.arxiv_2608_23066
