module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domonkos Czifra, Ákos Dúcz, Péter Madarasi,
   Dániel Varga, Pál Zsámboki, "New bounds on simplex-avoiding sets in two dimensions",
   arXiv:2611.23097, https://arxiv.org/abs/2611.23097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.ChordalMetric
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Papers.arxiv_2611_23097.CompactProbes
public import Papers.arxiv_2611_23097.GramCongruence

import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Orthonormal Basis-Avoiding Sets on $\mathbb{S}^2$ and Projective Reduction

Formalization of Section 5 (lines 541–638 of `main.tex`,
`arXiv:2611.23097v1`): orthonormal basis-avoiding sets on $\mathbb{S}^2$, the trivial averaging
upper bound $m_\perp(\mathbb{S}^2) \le 2/3$, the double-cap lower bound
$2 - \sqrt{2} \le m_\perp(\mathbb{S}^2)$, the projective plane $\mathbb{RP}^2$ with its
chordal metric, $O(3)$-action, and pushed-forward Haar/uniform measure $\bar\sigma$, and the
projective reduction $m_\perp(\mathbb{S}^2) = m_{\mathcal{P}_\perp}(\mathbb{RP}^2)$ connecting
to `MeasureTheory.compactIndepDensity_le_probeLPVal`.

## Main declarations

- **Sphere independence density**: `EuclideanGeometry.sphereMeasure`,
  `EuclideanGeometry.orthBasisFamily`, `EuclideanGeometry.isGroupInvariantFamily_orthBasisFamily`,
  `EuclideanGeometry.isGroupInvariantFamily_so3_orthBasisFamily`,
  `EuclideanGeometry.sphereIndepDensity`.
- **Trivial averaging & double-cap bounds**: `EuclideanGeometry.sphereIndepDensity_le_two_thirds`,
  `EuclideanGeometry.doubleCap`, `EuclideanGeometry.disjoint_doubleCap_zero_one`,
  `EuclideanGeometry.sphereMeasureReal_doubleCap`,
  `EuclideanGeometry.two_sub_sqrt_two_le_sphereIndepDensity`.
- **Projective plane $\mathbb{RP}^2$ & projective reduction**: `EuclideanGeometry.RP2`,
  `EuclideanGeometry.projPi`, `EuclideanGeometry.projSphereMeasure`,
  `EuclideanGeometry.projOrthFamily`, `EuclideanGeometry.isGroupInvariantFamily_projOrthFamily`,
  `EuclideanGeometry.projective_reduction`, `EuclideanGeometry.sphereIndepDensity_le_probeLPVal`.

## Source correspondence

- Section 5 (`\label{sec:sphere}`):
  - Trivial averaging bound (`\label{eq:trivial-averaging-sphere}`):
    `EuclideanGeometry.sphereIndepDensity_le_two_thirds`.
  - Double-cap lower bound ($2 - \sqrt{2} \le m_\perp(\mathbb{S}^2)$):
    `EuclideanGeometry.doubleCap`, `EuclideanGeometry.sphereMeasureReal_doubleCap`,
    `EuclideanGeometry.two_sub_sqrt_two_le_sphereIndepDensity`.
  - Projective plane $\mathbb{RP}^2$, $O(3)$-invariance, and projective reduction
    (`\label{lem:projective-reduction}`): `EuclideanGeometry.RP2`, `EuclideanGeometry.projPi`,
    `EuclideanGeometry.projSphereMeasure`, `EuclideanGeometry.projOrthFamily`,
    `EuclideanGeometry.projective_reduction`, `EuclideanGeometry.sphereIndepDensity_le_probeLPVal`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped InnerProductSpace LinearAlgebra.Projectivization Projectivization.Chordal

namespace Papers.arxiv_2611_23097

open MeasureTheory

namespace EuclideanGeometry

/-! ### 1. Orthonormal Basis-Avoiding Sets on $\mathbb{S}^2$ -/

section SphereBasis

/-- Normalized uniform spherical probability measure $\sigma$ on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
noncomputable def sphereMeasure :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-- Definitional formula for `sphereMeasure`. -/
theorem sphereMeasure_def :
    sphereMeasure = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := rfl

instance instIsProbabilityMeasureSphereMeasure : IsProbabilityMeasure sphereMeasure := by
  rw [sphereMeasure_def]
  infer_instance

/-- Canonical action of `Matrix.orthogonalGroup (Fin 3) ℝ` on the unit sphere $\mathbb{S}^2$. -/
noncomputable instance instMulActionOrthogonalSphere :
    MulAction (Matrix.orthogonalGroup (Fin 3) ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  smul g u := Matrix.UnitaryGroup.toLinearIsometryEquiv g • u
  one_smul u := by
    change (Matrix.UnitaryGroup.toLinearIsometryEquiv (1 : Matrix.orthogonalGroup (Fin 3) ℝ)) •
      u = u
    rw [map_one, one_smul]
  mul_smul g₁ g₂ u := by
    change (Matrix.UnitaryGroup.toLinearIsometryEquiv (g₁ * g₂)) • u =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv g₁) •
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv g₂) • u)
    rw [map_mul, mul_smul]

/-- Embedded Euclidean vector of `g • u` for `g ∈ O(3)` and `u ∈ 𝕊²`. -/
@[simp, grind =]
theorem coe_orthogonal_smul_sphere (g : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((g • u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv g (u : EuclideanSpace ℝ (Fin 3)) :=
  LinearIsometryEquiv.coe_smul_unitSphere _ u

private lemma inner_orthogonal_smul_sphere (g : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪((g • u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)),
      ((g • v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  simp only [coe_orthogonal_smul_sphere, LinearIsometryEquiv.inner_map_map]

/-- The action of `O(3)` on $\mathbb{S}^2$ preserves `sphereMeasure`. -/
theorem measurePreserving_orthogonal_smul_sphere (g : Matrix.orthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (g • ·) sphereMeasure sphereMeasure where
  measurable :=
    (Matrix.UnitaryGroup.toLinearIsometryEquiv g).isometry_unitSphereEquiv.continuous.measurable
  map_eq := by
    let e := Matrix.UnitaryGroup.toLinearIsometryEquiv g
    have heq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ g • u) =
        Subtype.map e (fun x hx ↦ by simpa using hx) :=
      funext fun u ↦ Subtype.ext (coe_orthogonal_smul_sphere g u)
    rw [sphereMeasure_def, heq]
    exact e.map_uniformSphereMeasure

/-- Two orthogonal unit vectors in `EuclideanSpace ℝ (Fin 3)` are distinct. -/
theorem ne_of_inner_eq_zero_sphere {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (huv : ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0) :
    u ≠ v := by
  rintro rfl
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at huv
  norm_num at huv

/-- The family of orthonormal bases of $\mathbb{R}^3$ viewed as 3-element subsets of
$\mathbb{S}^2$. -/
def orthBasisFamily : Set (Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  {P | ∃ u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
    ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
    ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
    P = {u₁, u₂, u₃}}

/-- Definitional characterization of `orthBasisFamily`. -/
theorem orthBasisFamily_def :
    orthBasisFamily =
      {P | ∃ u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
        ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
        P = {u₁, u₂, u₃}} := rfl

/-- Membership characterization for `orthBasisFamily`. -/
@[simp, grind =]
theorem mem_orthBasisFamily (P : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    P ∈ orthBasisFamily ↔
      ∃ u₁ u₂ u₃ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
        ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
        ⟪(u₂ : EuclideanSpace ℝ (Fin 3)), (u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 ∧
        P = {u₁, u₂, u₃} := Iff.rfl

/-- Every member of `orthBasisFamily` has cardinality `3` (and hence is nonempty). -/
theorem card_eq_three_of_mem_orthBasisFamily
    {P : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hP : P ∈ orthBasisFamily) :
    P.card = 3 := by
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := hP
  have hne12 := ne_of_inner_eq_zero_sphere h12
  have hne13 := ne_of_inner_eq_zero_sphere h13
  have hne23 := ne_of_inner_eq_zero_sphere h23
  rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- Every member of `orthBasisFamily` is nonempty. -/
theorem nonempty_of_mem_orthBasisFamily
    {P : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hP : P ∈ orthBasisFamily) :
    P.Nonempty :=
  Finset.card_pos.mp (by rw [card_eq_three_of_mem_orthBasisFamily hP]; norm_num)

/-- The orthonormal-basis family `orthBasisFamily` is invariant under `O(3)`. -/
theorem isGroupInvariantFamily_orthBasisFamily :
    IsGroupInvariantFamily (Matrix.orthogonalGroup (Fin 3) ℝ) orthBasisFamily := by
  rw [isGroupInvariantFamily_iff_image]
  intro g P hP
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := hP
  refine ⟨g • u₁, g • u₂, g • u₃, ?_, ?_, ?_, ?_⟩
  · rw [inner_orthogonal_smul_sphere]; exact h12
  · rw [inner_orthogonal_smul_sphere]; exact h13
  · rw [inner_orthogonal_smul_sphere]; exact h23
  · ext x; simp

/-- The orthonormal-basis family `orthBasisFamily` is invariant under `SO(3)`. -/
theorem isGroupInvariantFamily_so3_orthBasisFamily :
    IsGroupInvariantFamily (Matrix.specialOrthogonalGroup (Fin 3) ℝ) orthBasisFamily := by
  rw [isGroupInvariantFamily_iff_image]
  intro g P hP
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := hP
  refine ⟨g • u₁, g • u₂, g • u₃, ?_, ?_, ?_, ?_⟩
  · change ⟪(Matrix.SpecialOrthogonalGroup.actSphere g u₁ : EuclideanSpace ℝ (Fin 3)),
      (Matrix.SpecialOrthogonalGroup.actSphere g u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0
    rw [Matrix.SpecialOrthogonalGroup.inner_actSphere]; exact h12
  · change ⟪(Matrix.SpecialOrthogonalGroup.actSphere g u₁ : EuclideanSpace ℝ (Fin 3)),
      (Matrix.SpecialOrthogonalGroup.actSphere g u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0
    rw [Matrix.SpecialOrthogonalGroup.inner_actSphere]; exact h13
  · change ⟪(Matrix.SpecialOrthogonalGroup.actSphere g u₂ : EuclideanSpace ℝ (Fin 3)),
      (Matrix.SpecialOrthogonalGroup.actSphere g u₃ : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0
    rw [Matrix.SpecialOrthogonalGroup.inner_actSphere]; exact h23
  · ext x; simp

/-- Independence density $m_\perp(\mathbb{S}^2)$ of measurable orthonormal-basis-avoiding subsets
of $\mathbb{S}^2$. -/
noncomputable def sphereIndepDensity : ℝ :=
  MeasureTheory.compactIndepDensity orthBasisFamily sphereMeasure

/-- Definitional formula for `sphereIndepDensity`. -/
theorem sphereIndepDensity_def :
    sphereIndepDensity = MeasureTheory.compactIndepDensity orthBasisFamily sphereMeasure := rfl

end SphereBasis

/-! ### 2. Trivial Averaging Upper Bound (`\label{eq:trivial-averaging-sphere}`) -/

section TrivialAveraging

private noncomputable def stdBasisSphere (i : Fin 3) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single i 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

private lemma inner_stdBasisSphere {i j : Fin 3} (hij : i ≠ j) :
    ⟪(stdBasisSphere i : EuclideanSpace ℝ (Fin 3)),
      (stdBasisSphere j : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0
  rw [EuclideanSpace.inner_single_left]
  simp [hij.symm]

private instance instContinuousSMulSO3Sphere :
    ContinuousSMul (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨Matrix.SpecialOrthogonalGroup.continuous_actSphere⟩

private instance instIsPretransitiveSO3Sphere :
    MulAction.IsPretransitive (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  exists_smul_eq x y := by
    obtain ⟨gx, hgx⟩ := Matrix.SpecialOrthogonalGroup.exists_actSphere_northPole_eq
      (d := 3) (by omega) x
    obtain ⟨gy, hgy⟩ := Matrix.SpecialOrthogonalGroup.exists_actSphere_northPole_eq
      (d := 3) (by omega) y
    refine ⟨gy * gx⁻¹, ?_⟩
    change Matrix.SpecialOrthogonalGroup.actSphere (gy * gx⁻¹) x = y
    rw [Matrix.SpecialOrthogonalGroup.actSphere_mul, ← hgx,
      Matrix.SpecialOrthogonalGroup.actSphere_inv_actSphere, hgy]

/-- **Trivial averaging upper bound** (`\label{eq:trivial-averaging-sphere}`):
$m_\perp(\mathbb{S}^2) \le 2/3$. -/
theorem sphereIndepDensity_le_two_thirds : sphereIndepDensity ≤ 2 / 3 := by
  classical
  rw [sphereIndepDensity_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨A, hA_meas, hA_indep, rfl⟩
  let μ := Matrix.SpecialOrthogonalGroup.haarProbMeasure 3
  let f : Fin 3 → Matrix.specialOrthogonalGroup (Fin 3) ℝ → ℝ := fun i g ↦
    if Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere i) ∈ A then 1 else 0
  have hf_int : ∀ i : Fin 3, Integrable (f i) μ := by
    intro i
    have hm : Measurable (f i) := by
      have hact : Measurable (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere i)) :=
        (Matrix.SpecialOrthogonalGroup.continuous_actSphere_left (stdBasisSphere i)).measurable
      exact Measurable.ite (hA_meas.preimage hact) measurable_const measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp [f]
    split_ifs <;> norm_num
  have hf_eval : ∀ i : Fin 3, ∫ g, f i g ∂μ = sphereMeasure.real A := by
    intro i
    have hmap : Measure.map (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere i)) μ = sphereMeasure := by
      have hμ_eq :
          μ = MeasureTheory.haarProbMeasure (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := rfl
      rw [hμ_eq]
      exact orbitMap_map_haarProbMeasure (stdBasisSphere i) sphereMeasure
        (fun g ↦ Matrix.SpecialOrthogonalGroup.measurePreserving_actSphere g)
    have hind : ∀ g, f i g = (A.indicator (fun _ ↦ (1 : ℝ)))
        (Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere i)) := fun g ↦ by
      simp [f, Set.indicator]
    have hact_meas : AEMeasurable (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere i)) μ :=
      (Matrix.SpecialOrthogonalGroup.continuous_actSphere_left
        (stdBasisSphere i)).measurable.aemeasurable
    have h_ind_aem : AEStronglyMeasurable (A.indicator (fun _ ↦ (1 : ℝ)))
        (Measure.map (fun g : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
          Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere i)) μ) := by
      rw [hmap]
      exact (measurable_const.indicator hA_meas).aestronglyMeasurable
    simp_rw [hind]
    rw [← integral_map hact_meas h_ind_aem, hmap,
      integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hpt : ∀ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∑ i : Fin 3, f i g ≤ 2 := by
    intro g
    have hmem : ({Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 0),
        Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 1),
        Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 2)} :
        Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∈ orthBasisFamily := by
      refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · rw [Matrix.SpecialOrthogonalGroup.inner_actSphere]
        exact inner_stdBasisSphere (by decide : (0 : Fin 3) ≠ 1)
      · rw [Matrix.SpecialOrthogonalGroup.inner_actSphere]
        exact inner_stdBasisSphere (by decide : (0 : Fin 3) ≠ 2)
      · rw [Matrix.SpecialOrthogonalGroup.inner_actSphere]
        exact inner_stdBasisSphere (by decide : (1 : Fin 3) ≠ 2)
    have hnot : ¬ (({Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 0),
        Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 1),
        Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 2)} :
        Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ⊆ A := hA_indep _ hmem
    rw [Fin.sum_univ_three]
    dsimp [f]
    by_cases h0 : Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 0) ∈ A <;>
      by_cases h1 : Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 1) ∈ A <;>
      by_cases h2 : Matrix.SpecialOrthogonalGroup.actSphere g (stdBasisSphere 2) ∈ A
    · exfalso
      apply hnot
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    all_goals simp [h0, h1, h2]
    all_goals norm_num
  have hsum_int : 3 * sphereMeasure.real A ≤ 2 := by
    have h1 : 3 * sphereMeasure.real A = ∫ g, (∑ i : Fin 3, f i g) ∂μ := by
      simp_rw [Fin.sum_univ_three]
      have hint01 : Integrable (fun g ↦ f 0 g + f 1 g) μ := (hf_int 0).add (hf_int 1)
      rw [integral_add hint01 (hf_int 2), integral_add (hf_int 0) (hf_int 1),
        hf_eval 0, hf_eval 1, hf_eval 2]
      ring
    have h2 : ∫ g, (∑ i : Fin 3, f i g) ∂μ ≤
        ∫ _ : Matrix.specialOrthogonalGroup (Fin 3) ℝ, (2 : ℝ) ∂μ := by
      have hint_sum : Integrable (fun g ↦ ∑ i : Fin 3, f i g) μ := by
        simp_rw [Fin.sum_univ_three]
        exact ((hf_int 0).add (hf_int 1)).add (hf_int 2)
      exact integral_mono hint_sum (integrable_const 2) hpt
    have h3 : ∫ _ : Matrix.specialOrthogonalGroup (Fin 3) ℝ, (2 : ℝ) ∂μ = 2 := by
      simp [measureReal_def]
    linarith
  linarith

end TrivialAveraging

/-! ### 3. Double-Cap Lower Bound ($2 - \sqrt{2} \le m_\perp(\mathbb{S}^2)$) -/

section DoubleCap

/-- Double spherical cap of angular radius $\pi / 4$ centered at the $k$-th coordinate axis:
$\{u \in \mathbb{S}^2 : |u_k| > 1/\sqrt{2}\}$. -/
def doubleCap (k : Fin 3) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {u | 1 / Real.sqrt 2 < |(u : EuclideanSpace ℝ (Fin 3)).ofLp k|}

/-- Definitional characterization of `doubleCap`. -/
theorem doubleCap_def (k : Fin 3) :
    doubleCap k = {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      1 / Real.sqrt 2 < |(u : EuclideanSpace ℝ (Fin 3)).ofLp k|} := rfl

/-- Membership characterization for `doubleCap`. -/
@[simp, grind =]
theorem mem_doubleCap (k : Fin 3) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u ∈ doubleCap k ↔ 1 / Real.sqrt 2 < |(u : EuclideanSpace ℝ (Fin 3)).ofLp k| := Iff.rfl

/-- `doubleCap k` is open and hence Borel measurable. -/
theorem measurableSet_doubleCap (k : Fin 3) : MeasurableSet (doubleCap k) := by
  have hcont : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      |(u : EuclideanSpace ℝ (Fin 3)).ofLp k| :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_subtype_val).abs
  exact (isOpen_Ioi.preimage hcont).measurableSet

private lemma one_half_lt_sq_of_mem_doubleCap {k : Fin 3}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hu : u ∈ doubleCap k) :
    (1 : ℝ) / 2 < (u : EuclideanSpace ℝ (Fin 3)).ofLp k ^ 2 := by
  rw [mem_doubleCap] at hu
  have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hsq : (1 / Real.sqrt 2) ^ 2 < |(u : EuclideanSpace ℝ (Fin 3)).ofLp k| ^ 2 :=
    sq_lt_sq' (by linarith) hu
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq
  exact hsq

private lemma sum_sq_ofLp_sphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∑ i : Fin 3, (u : EuclideanSpace ℝ (Fin 3)).ofLp i ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere u)
  rw [PiLp.norm_sq_eq_of_L2] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- The double caps along distinct coordinate axes `0` and `1` are disjoint. -/
theorem disjoint_doubleCap_zero_one : Disjoint (doubleCap 0) (doubleCap 1) := by
  rw [Set.disjoint_left]
  intro u hu0 hu1
  have h0 := one_half_lt_sq_of_mem_doubleCap hu0
  have h1 := one_half_lt_sq_of_mem_doubleCap hu1
  have hsum := sum_sq_ofLp_sphere u
  rw [Fin.sum_univ_three] at hsum
  nlinarith [sq_nonneg ((u : EuclideanSpace ℝ (Fin 3)).ofLp 2)]

/-- No two points in the same double cap `doubleCap k` are orthogonal. -/
theorem inner_ne_zero_of_mem_doubleCap {k : Fin 3}
    {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : u ∈ doubleCap k) (hv : v ∈ doubleCap k) :
    ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ ≠ 0 := by
  intro horth
  let x : Fin 3 → ℝ := (u : EuclideanSpace ℝ (Fin 3)).ofLp
  let y : Fin 3 → ℝ := (v : EuclideanSpace ℝ (Fin 3)).ofLp
  have hinner : ∑ i : Fin 3, x i * y i = 0 := by
    simpa [x, y, PiLp.inner_apply, mul_comm] using horth
  have hsplit : x k * y k + ∑ i ∈ Finset.univ.erase k, x i * y i = 0 := by
    simpa [Finset.add_sum_erase Finset.univ (fun i ↦ x i * y i) (Finset.mem_univ k)] using hinner
  have hcs : (∑ i ∈ Finset.univ.erase k, x i * y i) ^ 2 ≤
      (∑ i ∈ Finset.univ.erase k, x i ^ 2) * (∑ i ∈ Finset.univ.erase k, y i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k) x y
  have hx_rem : ∑ i ∈ Finset.univ.erase k, x i ^ 2 < 1 / 2 := by
    have hx_sum : x k ^ 2 + ∑ i ∈ Finset.univ.erase k, x i ^ 2 = 1 := by
      simpa [x, Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ k)] using
        sum_sq_ofLp_sphere u
    linarith [one_half_lt_sq_of_mem_doubleCap hu]
  have hy_rem : ∑ i ∈ Finset.univ.erase k, y i ^ 2 < 1 / 2 := by
    have hy_sum : y k ^ 2 + ∑ i ∈ Finset.univ.erase k, y i ^ 2 = 1 := by
      simpa [y, Finset.add_sum_erase Finset.univ (fun i ↦ y i ^ 2) (Finset.mem_univ k)] using
        sum_sq_ofLp_sphere v
    linarith [one_half_lt_sq_of_mem_doubleCap hv]
  have hx_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase k, x i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase k, y i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod_lt : (∑ i ∈ Finset.univ.erase k, x i ^ 2) *
      (∑ i ∈ Finset.univ.erase k, y i ^ 2) < 1 / 4 := by
    nlinarith
  have hxy_sq : (x k * y k) ^ 2 = (∑ i ∈ Finset.univ.erase k, x i * y i) ^ 2 := by
    have : x k * y k = - ∑ i ∈ Finset.univ.erase k, x i * y i :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [this, neg_sq]
  have hxy_gt : (1 : ℝ) / 4 < (x k * y k) ^ 2 := by
    have hux := one_half_lt_sq_of_mem_doubleCap hu
    have hvy := one_half_lt_sq_of_mem_doubleCap hv
    have : (x k * y k) ^ 2 = x k ^ 2 * y k ^ 2 := by ring
    rw [this]
    nlinarith
  linarith

/-- The union `doubleCap 0 ∪ doubleCap 1` contains no orthonormal basis triple. -/
theorem isFamilyIndependent_doubleCap_union :
    IsFamilyIndependent orthBasisFamily (doubleCap 0 ∪ doubleCap 1) := by
  intro P hP hsub
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := hP
  have hu₁ : u₁ ∈ doubleCap 0 ∪ doubleCap 1 := hsub (by simp)
  have hu₂ : u₂ ∈ doubleCap 0 ∪ doubleCap 1 := hsub (by simp)
  have hu₃ : u₃ ∈ doubleCap 0 ∪ doubleCap 1 := hsub (by simp)
  rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2 <;> rcases hu₃ with h3 | h3
  · exact inner_ne_zero_of_mem_doubleCap h1 h2 h12
  · exact inner_ne_zero_of_mem_doubleCap h1 h2 h12
  · exact inner_ne_zero_of_mem_doubleCap h1 h3 h13
  · exact inner_ne_zero_of_mem_doubleCap h2 h3 h23
  · exact inner_ne_zero_of_mem_doubleCap h2 h3 h23
  · exact inner_ne_zero_of_mem_doubleCap h1 h3 h13
  · exact inner_ne_zero_of_mem_doubleCap h1 h2 h12
  · exact inner_ne_zero_of_mem_doubleCap h1 h2 h12

/-- Exact measure of each double cap: $\sigma(C_k) = 1 - 1/\sqrt{2}$. -/
theorem sphereMeasureReal_doubleCap (k : Fin 3) :
    sphereMeasure.real (doubleCap k) = 1 - 1 / Real.sqrt 2 := by
  have hcoord : sphereMeasure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 3)).ofLp k) =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
    have hmap := TauCeti.Probability.map_eval_uniformSphereMeasure k
    norm_num at hmap
    have haff : (fun x : ℝ ↦ -1 + (1 - (-1)) * x) = fun x ↦ -1 + 2 * x := by
      ext x; ring
    have hu := TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1)
    rw [haff] at hu
    rw [sphereMeasure_def]
    exact hmap.trans hu
  let T : Set ℝ := {t : ℝ | 1 / Real.sqrt 2 < |t|}
  have hT_meas : MeasurableSet T := (isOpen_Ioi.preimage continuous_abs).measurableSet
  have hpre : doubleCap k = (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 3)).ofLp k) ⁻¹' T := rfl
  have hm_meas : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 3)).ofLp k) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_subtype_val).measurable
  have hsm_eq : sphereMeasure (doubleCap k) = TauCeti.Probability.uniformMeasure (-1) 1 T := by
    rw [hpre, ← Measure.map_apply hm_meas hT_meas, hcoord]
  have hinter : T ∩ Set.Ioc (-1 : ℝ) 1 =
      Set.Ioo (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Ioc (1 / Real.sqrt 2) 1 := by
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hinv_lt : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact hsqrt_gt
    ext t
    simp only [T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_union,
      Set.mem_Ioo]
    constructor
    · rintro ⟨ht_abs, ht_gt, ht_le⟩
      rcases lt_or_ge t 0 with ht0 | ht0
      · left
        rw [abs_of_neg ht0] at ht_abs
        exact ⟨ht_gt, by linarith⟩
      · right
        rw [abs_of_nonneg ht0] at ht_abs
        exact ⟨ht_abs, ht_le⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have ht0 : t < 0 := by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
        refine ⟨?_, h1, by linarith⟩
        rw [abs_of_neg ht0]
        linarith
      · have ht0 : 0 ≤ t := by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
        refine ⟨?_, by linarith, h2⟩
        rwa [abs_of_nonneg ht0]
  have hdisj : Disjoint (Set.Ioo (-1 : ℝ) (-(1 / Real.sqrt 2)))
      (Set.Ioc (1 / Real.sqrt 2) 1) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith [ht1.2, ht2.1]
  have hvol : volume (T ∩ Set.Ioc (-1 : ℝ) 1) =
      ENNReal.ofReal (2 * (1 - 1 / Real.sqrt 2)) := by
    rw [hinter, measure_union hdisj measurableSet_Ioc, Real.volume_Ioo, Real.volume_Ioc]
    have h1 : -(1 / Real.sqrt 2) - (-1 : ℝ) = 1 - 1 / Real.sqrt 2 := by ring
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hnonneg : 0 ≤ 1 - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt_gt
      linarith
    rw [h1, ← two_mul, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  have h_enn : sphereMeasure (doubleCap k) = ENNReal.ofReal (1 - 1 / Real.sqrt 2) := by
    rw [hsm_eq, TauCeti.Probability.uniformMeasure_apply, hvol]
    have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hnonneg : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).mpr hsqrt_gt
    linarith
  rw [measureReal_def, h_enn, ENNReal.toReal_ofReal hnonneg]

/-- **Double-cap lower bound**: $2 - \sqrt{2} \le m_\perp(\mathbb{S}^2)$. -/
theorem two_sub_sqrt_two_le_sphereIndepDensity : 2 - Real.sqrt 2 ≤ sphereIndepDensity := by
  have h_meas : MeasurableSet (doubleCap 0 ∪ doubleCap 1) :=
    (measurableSet_doubleCap 0).union (measurableSet_doubleCap 1)
  have h_val : sphereMeasure.real (doubleCap 0 ∪ doubleCap 1) = 2 - Real.sqrt 2 := by
    rw [measureReal_union disjoint_doubleCap_zero_one (measurableSet_doubleCap 1),
      sphereMeasureReal_doubleCap 0, sphereMeasureReal_doubleCap 1]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith
  rw [← h_val, sphereIndepDensity_def]
  exact le_compactIndepDensity orthBasisFamily sphereMeasure h_meas
    isFamilyIndependent_doubleCap_union

end DoubleCap

/-! ### 4. Projective Plane $\mathbb{RP}^2$ and Projective Reduction -/

section ProjectiveReduction

/-- The real projective plane $\mathbb{RP}^2 = \mathbb{P}(\mathbb{R}^3)$. -/
abbrev RP2 : Type := Projectivization ℝ (EuclideanSpace ℝ (Fin 3))

/-- Compactness of $\mathbb{RP}^2$ in the chordal metric, via surjection from $\mathbb{S}^2$. -/
instance instCompactSpaceRP2 : CompactSpace RP2 := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ 1)
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → RP2 := fun u ↦
    Projectivization.mk ℝ (u : EuclideanSpace ℝ (Fin 3))
      (ne_zero_of_mem_sphere one_ne_zero u)
  have hf_cont : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    have hu := mem_sphere_zero_iff_norm.mp u.2
    have hv := mem_sphere_zero_iff_norm.mp v.2
    simpa [f, Subtype.dist_eq, dist_eq_norm, Projectivization.Chordal.dist_eq_chordalDist] using
      Projectivization.chordalDist_mk_le_of_norm_eq_one (K := ℝ)
        (ne_zero_of_mem_sphere one_ne_zero u) (ne_zero_of_mem_sphere one_ne_zero v) hu hv
    ).continuous
  have hf_surj : Function.Surjective f := fun x ↦
    ⟨⟨x.unitRep, mem_sphere_zero_iff_norm.mpr x.norm_unitRep⟩, x.mk_unitRep⟩
  exact isCompact_univ_iff.mp (hf_surj.range_eq ▸ isCompact_range hf_cont)

/-- Borel measurable space on $\mathbb{RP}^2$ generated by the chordal metric topology. -/
noncomputable instance instMeasurableSpaceRP2 : MeasurableSpace RP2 := borel RP2

/-- Borel space instance on $\mathbb{RP}^2$. -/
instance instBorelSpaceRP2 : BorelSpace RP2 := ⟨rfl⟩

/-- Canonical action of $O(3)$ on $\mathbb{RP}^2$ via `Projectivization.map`. -/
noncomputable instance instMulActionOrthogonalRP2 :
    MulAction (Matrix.orthogonalGroup (Fin 3) ℝ) RP2 where
  smul g x :=
    let e := Matrix.UnitaryGroup.toLinearIsometryEquiv g
    Projectivization.map e.toLinearEquiv.toLinearMap e.injective x
  one_smul x := by
    induction x using Projectivization.ind with | h v hv =>
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, ?_⟩
    simp
  mul_smul g₁ g₂ x := by
    induction x using Projectivization.ind with | h v hv =>
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, ?_⟩
    simp

/-- Evaluation of the $O(3)$ action on a projective class `Projectivization.mk ℝ v hv`. -/
@[simp, grind =]
theorem orthogonal_smul_mk (g : Matrix.orthogonalGroup (Fin 3) ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    g • Projectivization.mk ℝ v hv =
      Projectivization.mk ℝ (Matrix.UnitaryGroup.toLinearIsometryEquiv g v)
        (fun h ↦ hv ((Matrix.UnitaryGroup.toLinearIsometryEquiv g).injective
          (h.trans (map_zero _).symm))) := rfl

/-- The action of $O(3)$ on $\mathbb{RP}^2$ preserves the chordal metric. -/
instance instIsIsometricSMulOrthogonalRP2 :
    IsIsometricSMul (Matrix.orthogonalGroup (Fin 3) ℝ) RP2 where
  isometry_smul g := Isometry.of_dist_eq fun x y ↦ by
    let e := Matrix.UnitaryGroup.toLinearIsometryEquiv g
    change (Projectivization.map e.toLinearEquiv.toLinearMap e.injective x).chordalDist
        (Projectivization.map e.toLinearEquiv.toLinearMap e.injective y) = x.chordalDist y
    exact Projectivization.chordalDist_linearIsometryEquiv e x y

/-- The action of $O(3)$ on $\mathbb{RP}^2$ is jointly continuous. -/
instance instContinuousSMulOrthogonalRP2 :
    ContinuousSMul (Matrix.orthogonalGroup (Fin 3) ℝ) RP2 where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, x₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont_g : Continuous fun g : Matrix.orthogonalGroup (Fin 3) ℝ ↦
        Matrix.UnitaryGroup.toLinearIsometryEquiv g x₀.unitRep := by
      have : (fun g : Matrix.orthogonalGroup (Fin 3) ℝ ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv g x₀.unitRep) =
          fun g : Matrix.orthogonalGroup (Fin 3) ℝ ↦ WithLp.toLp 2
            (Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℝ) x₀.unitRep.ofLp) := by
        ext g i
        simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      rw [this]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
        (continuous_subtype_val.matrix_mulVec continuous_const)
    have hg_ev : ∀ᶠ g in nhds g₀,
        dist (Matrix.UnitaryGroup.toLinearIsometryEquiv g x₀.unitRep)
          (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀ x₀.unitRep) < ε / 2 :=
      (Metric.tendsto_nhds.mp (hcont_g.continuousAt.tendsto)) (ε / 2) (half_pos hε)
    have hx_ev : ∀ᶠ x in nhds x₀, dist x x₀ < ε / 2 :=
      Metric.ball_mem_nhds x₀ (half_pos hε)
    rw [nhds_prod_eq]
    filter_upwards [hg_ev.prod_mk hx_ev] with p ⟨hg, hx⟩
    have h1 : dist (p.1 • p.2) (p.1 • x₀) < ε / 2 := by
      rwa [(isometry_smul (X := RP2) p.1).dist_eq]
    have h2 : dist (p.1 • x₀) (g₀ • x₀) < ε / 2 := by
      have hle : dist (p.1 • x₀) (g₀ • x₀) ≤
          dist (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 x₀.unitRep)
            (Matrix.UnitaryGroup.toLinearIsometryEquiv g₀ x₀.unitRep) := by
        rw [dist_eq_norm]
        conv_lhs =>
          rw [← x₀.mk_unitRep, orthogonal_smul_mk, orthogonal_smul_mk,
            Projectivization.Chordal.dist_eq_chordalDist]
        exact Projectivization.chordalDist_mk_le_of_norm_eq_one (K := ℝ)
          (u := Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 x₀.unitRep)
          (v := Matrix.UnitaryGroup.toLinearIsometryEquiv g₀ x₀.unitRep) _ _
          (by rw [LinearIsometryEquiv.norm_map, x₀.norm_unitRep])
          (by rw [LinearIsometryEquiv.norm_map, x₀.norm_unitRep])
      exact hle.trans_lt hg
    exact (dist_triangle (p.1 • p.2) (p.1 • x₀) (g₀ • x₀)).trans_lt (by linarith)

/-- Transitivity of the $O(3)$ action on $\mathbb{RP}^2$. -/
instance instIsPretransitiveOrthogonalRP2 :
    MulAction.IsPretransitive (Matrix.orthogonalGroup (Fin 3) ℝ) RP2 where
  exists_smul_eq x y := by
    let u : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x.unitRep
    let v : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ y.unitRep
    have huv : ∀ i j : Fin 1, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ := fun _ _ ↦ by
      simp [u, v, x.norm_unitRep, y.norm_unitRep]
    obtain ⟨R, hR⟩ := exists_orthogonalGroup_map_eq_of_inner_eq u v huv
    refine ⟨R, ?_⟩
    rw [← x.mk_unitRep, ← y.mk_unitRep, orthogonal_smul_mk]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨1, by simpa [u, v] using (hR 0).symm⟩

/-- Gram-congruence criterion on $\mathbb{RP}^2$: if two indexed families of nonzero vectors in
$\mathbb{R}^3$ have equal Gram matrices, then a single element of $O(3)$ maps the projective
classes of the first family to those of the second. -/
theorem exists_orthogonalGroup_smul_mk_eq_of_inner_eq {k : ℕ}
    (u v : Fin k → EuclideanSpace ℝ (Fin 3)) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (huv : ∀ i j : Fin k, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    ∃ g : Matrix.orthogonalGroup (Fin 3) ℝ,
      ∀ i : Fin k, g • Projectivization.mk ℝ (u i) (hu i) =
        Projectivization.mk ℝ (v i) (hv i) := by
  obtain ⟨R, hR⟩ := exists_orthogonalGroup_map_eq_of_inner_eq u v huv
  refine ⟨R, fun i ↦ ?_⟩
  rw [orthogonal_smul_mk]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simpa using (hR i).symm⟩

/-- Antipodal quotient map $\pi : \mathbb{S}^2 \to \mathbb{RP}^2$. -/
noncomputable def projPi (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : RP2 :=
  Projectivization.mk ℝ (u : EuclideanSpace ℝ (Fin 3)) (ne_zero_of_mem_sphere one_ne_zero u)

/-- Definitional formula for `projPi`. -/
theorem projPi_def (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    projPi u = Projectivization.mk ℝ (u : EuclideanSpace ℝ (Fin 3))
      (ne_zero_of_mem_sphere one_ne_zero u) := rfl

/-- `projPi` is 1-Lipschitz and hence continuous. -/
@[continuity, fun_prop]
theorem continuous_projPi : Continuous projPi :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    have hu := mem_sphere_zero_iff_norm.mp u.2
    have hv := mem_sphere_zero_iff_norm.mp v.2
    simpa [projPi_def, Subtype.dist_eq, dist_eq_norm,
      Projectivization.Chordal.dist_eq_chordalDist] using
      Projectivization.chordalDist_mk_le_of_norm_eq_one (K := ℝ)
        (ne_zero_of_mem_sphere one_ne_zero u) (ne_zero_of_mem_sphere one_ne_zero v) hu hv
  ).continuous

/-- `projPi` is surjective. -/
theorem surjective_projPi : Function.Surjective projPi := fun x ↦
  ⟨⟨x.unitRep, mem_sphere_zero_iff_norm.mpr x.norm_unitRep⟩, x.mk_unitRep⟩

/-- `projPi` identifies antipodal points on $\mathbb{S}^2$. -/
@[simp, grind =]
theorem projPi_neg (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    projPi (-u) = projPi u :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨-1, by simp⟩

/-- Two points on $\mathbb{S}^2$ have the same image under `projPi` iff they are equal or
antipodal. -/
theorem projPi_eq_projPi_iff {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    projPi u = projPi v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    obtain ⟨c, hc1, hcu⟩ := Projectivization.exists_unit_norm_smul_eq (K := ℝ)
      (ne_zero_of_mem_sphere one_ne_zero u) (ne_zero_of_mem_sphere one_ne_zero v)
      (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere v) h
    rcases (abs_eq zero_le_one).mp (Real.norm_eq_abs c ▸ hc1) with rfl | rfl
    · left; exact Subtype.ext (by simpa using hcu)
    · right; exact Subtype.ext (neg_eq_iff_eq_neg.mp (by simpa using hcu))
  · rintro (rfl | rfl)
    · rfl
    · exact projPi_neg v

/-- `projPi` is equivariant under the action of $O(3)$. -/
@[simp, grind =]
theorem projPi_smul (g : Matrix.orthogonalGroup (Fin 3) ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    projPi (g • u) = g • projPi u := by
  rw [projPi_def, projPi_def, orthogonal_smul_mk]
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    ⟨1, by simp [coe_orthogonal_smul_sphere]⟩

/-- Pushed-forward probability measure $\bar\sigma = \pi_* \sigma$ on $\mathbb{RP}^2$. -/
noncomputable def projSphereMeasure : Measure RP2 :=
  sphereMeasure.map projPi

/-- Definitional formula for `projSphereMeasure`. -/
theorem projSphereMeasure_def : projSphereMeasure = sphereMeasure.map projPi := rfl

instance instIsProbabilityMeasureProjSphereMeasure :
    IsProbabilityMeasure projSphereMeasure := by
  rw [projSphereMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff continuous_projPi.measurable.aemeasurable).2
    inferInstance

/-- The measure `projSphereMeasure` on $\mathbb{RP}^2$ is invariant under $O(3)$. -/
theorem measurePreserving_orthogonal_smul_projSphere (g : Matrix.orthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (g • ·) projSphereMeasure projSphereMeasure where
  measurable := (continuous_const_smul g).measurable
  map_eq := by
    rw [projSphereMeasure_def, Measure.map_map (continuous_const_smul g).measurable
      continuous_projPi.measurable]
    have hcomm : ((fun x : RP2 ↦ g • x) ∘ projPi) = projPi ∘ (fun u ↦ g • u) :=
      funext fun u ↦ (projPi_smul g u).symm
    rw [hcomm, ← Measure.map_map continuous_projPi.measurable
      (measurePreserving_orthogonal_smul_sphere g).measurable,
      (measurePreserving_orthogonal_smul_sphere g).map_eq]

/-- Projective orthonormal triples $\mathcal{P}_\perp$ in $\mathbb{RP}^2$: images under `projPi`
of orthonormal bases in `orthBasisFamily`. -/
def projOrthFamily : Set (Finset RP2) :=
  {Q | ∃ P ∈ orthBasisFamily, (Q : Set RP2) = projPi '' (P : Set _)}

/-- Definitional characterization of `projOrthFamily`. -/
theorem projOrthFamily_def :
    projOrthFamily =
      {Q : Finset RP2 | ∃ P ∈ orthBasisFamily, (Q : Set RP2) = projPi '' (P : Set _)} := rfl

/-- Membership characterization for `projOrthFamily`. -/
@[simp, grind =]
theorem mem_projOrthFamily (Q : Finset RP2) :
    Q ∈ projOrthFamily ↔ ∃ P ∈ orthBasisFamily, (Q : Set RP2) = projPi '' (P : Set _) :=
  Iff.rfl

/-- Every member of `projOrthFamily` is nonempty. -/
theorem nonempty_of_mem_projOrthFamily {Q : Finset RP2} (hQ : Q ∈ projOrthFamily) :
    Q.Nonempty := by
  obtain ⟨P, hP, hPQ⟩ := hQ
  rw [← Finset.coe_nonempty, hPQ]
  exact (Finset.coe_nonempty.mpr (nonempty_of_mem_orthBasisFamily hP)).image projPi

/-- The projective orthonormal-triple family `projOrthFamily` is invariant under $O(3)$. -/
theorem isGroupInvariantFamily_projOrthFamily :
    IsGroupInvariantFamily (Matrix.orthogonalGroup (Fin 3) ℝ) projOrthFamily := by
  classical
  intro g Q hQ
  obtain ⟨P, hP, hPQ⟩ := hQ
  obtain ⟨R, hR, hR_eq⟩ := isGroupInvariantFamily_orthBasisFamily g P hP
  refine ⟨R.image projPi, ⟨R, hR, by simp⟩, ?_⟩
  rw [Finset.coe_image, hR_eq, hPQ, ← Set.image_comp, ← Set.image_comp]
  congr 1
  ext u
  exact projPi_smul g u

private lemma inner_neg_left_sphere (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪((-u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)),
      (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      -⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  simp [inner_neg_left]

private lemma inner_neg_right_sphere (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(u : EuclideanSpace ℝ (Fin 3)),
      ((-v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      -⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  simp [inner_neg_right]

/-- **Projective reduction** (`\label{lem:projective-reduction}`):
$m_\perp(\mathbb{S}^2) = m_{\mathcal{P}_\perp}(\mathbb{RP}^2)$. -/
theorem projective_reduction :
    sphereIndepDensity = MeasureTheory.compactIndepDensity projOrthFamily projSphereMeasure := by
  classical
  rw [sphereIndepDensity_def]
  apply le_antisymm
  · refine Real.sSup_le ?_ (compactIndepDensity_nonneg projOrthFamily projSphereMeasure)
    rintro _ ⟨A, hA_meas, hA_indep, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK_comp, _, hK_indep, hK_gt⟩ :=
      exists_isCompact_subset_independent_measureReal_gt orthBasisFamily sphereMeasure
        hA_meas.nullMeasurableSet hA_indep hε
    let B : Set RP2 := projPi '' K
    have hB_comp : IsCompact B := hK_comp.image continuous_projPi
    have hB_meas : MeasurableSet B := hB_comp.isClosed.measurableSet
    have hB_indep : IsFamilyIndependent projOrthFamily B := by
      intro Q hQ hQB
      obtain ⟨P, hP, hPQ⟩ := hQ
      obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := hP
      have lift_pt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          projPi u ∈ B → ∃ v ∈ K, v = u ∨ v = -u := by
        intro u hpi
        obtain ⟨v, hvK, hv_eq⟩ := hpi
        rcases projPi_eq_projPi_iff.mp hv_eq with rfl | hneg
        · exact ⟨v, hvK, Or.inl rfl⟩
        · exact ⟨v, hvK, Or.inr (by simp [hneg])⟩
      have hmemQ : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          u ∈ ({u₁, u₂, u₃} : Finset _) → projPi u ∈ B := fun u hu ↦
        hQB (hPQ ▸ Set.mem_image_of_mem projPi hu)
      obtain ⟨v₁, hv₁K, hv₁_eq⟩ := lift_pt u₁ (hmemQ u₁ (by simp))
      obtain ⟨v₂, hv₂K, hv₂_eq⟩ := lift_pt u₂ (hmemQ u₂ (by simp))
      obtain ⟨v₃, hv₃K, hv₃_eq⟩ := lift_pt u₃ (hmemQ u₃ (by simp))
      have horth_lift : ∀ a b c d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (a = c ∨ a = -c) → (b = d ∨ b = -d) →
          ⟪(c : EuclideanSpace ℝ (Fin 3)), (d : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 →
          ⟪(a : EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
        intro a b c d hac hbd hcd
        rcases hac with rfl | rfl <;> rcases hbd with rfl | rfl
        · exact hcd
        · rw [inner_neg_right_sphere, hcd, neg_zero]
        · rw [inner_neg_left_sphere, hcd, neg_zero]
        · rw [inner_neg_left_sphere, inner_neg_right_sphere, hcd, neg_zero, neg_zero]
      have hP' : ({v₁, v₂, v₃} :
          Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∈ orthBasisFamily :=
        ⟨v₁, v₂, v₃, horth_lift v₁ v₂ u₁ u₂ hv₁_eq hv₂_eq h12,
          horth_lift v₁ v₃ u₁ u₃ hv₁_eq hv₃_eq h13,
          horth_lift v₂ v₃ u₂ u₃ hv₂_eq hv₃_eq h23, rfl⟩
      apply hK_indep _ hP'
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hK_le_B : sphereMeasure.real K ≤ projSphereMeasure.real B := by
      rw [projSphereMeasure_def, measureReal_def, measureReal_def,
        Measure.map_apply continuous_projPi.measurable hB_meas]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_preimage_image _ _))
    have hB_le : projSphereMeasure.real B ≤
        compactIndepDensity projOrthFamily projSphereMeasure :=
      le_compactIndepDensity projOrthFamily projSphereMeasure hB_meas hB_indep
    linarith
  · refine Real.sSup_le ?_ (compactIndepDensity_nonneg orthBasisFamily sphereMeasure)
    rintro _ ⟨B, hB_meas, hB_indep, rfl⟩
    let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := projPi ⁻¹' B
    have hA_meas : MeasurableSet A := hB_meas.preimage continuous_projPi.measurable
    have hA_indep : IsFamilyIndependent orthBasisFamily A := by
      intro P hP hPA
      apply hB_indep (P.image projPi) ⟨P, hP, by simp⟩
      rw [Finset.coe_image]
      exact (Set.image_mono hPA).trans (Set.image_preimage_subset _ _)
    have hB_eq : projSphereMeasure.real B = sphereMeasure.real A := by
      rw [projSphereMeasure_def, measureReal_def, measureReal_def,
        Measure.map_apply continuous_projPi.measurable hB_meas]
    rw [hB_eq]
    exact le_compactIndepDensity orthBasisFamily sphereMeasure hA_meas hA_indep

/-- **Projective probe bound**: for every finite probe `X : Finset RP2` and base point `x₀ ∈ X`,
$m_\perp(\mathbb{S}^2) \le \Gamma_{\mathcal{P}_\perp}(X)$. -/
theorem sphereIndepDensity_le_probeLPVal {X : Finset RP2} {x₀ : RP2} (hx₀ : x₀ ∈ X) :
    sphereIndepDensity ≤
      MeasureTheory.probeLPVal (Matrix.orthogonalGroup (Fin 3) ℝ) projOrthFamily X x₀ := by
  rw [projective_reduction]
  exact compactIndepDensity_le_probeLPVal isGroupInvariantFamily_projOrthFamily
    projSphereMeasure measurePreserving_orthogonal_smul_projSphere hx₀

end ProjectiveReduction

end EuclideanGeometry

end Papers.arxiv_2611_23097
