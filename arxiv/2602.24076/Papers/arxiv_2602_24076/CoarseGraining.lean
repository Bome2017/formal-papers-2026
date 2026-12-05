module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Potential-Based Beam-Shell Interactions and Coarse-Graining

This module formalizes the foundational theory of potential-based van der Waals and steric
interactions between thin deformable beams and shells from Borković, Gfrerer, and Sauer
(`arXiv:2602.24076v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24076.pointPairPotential` and
  `Papers.arxiv_2602_24076.euclideanPairPotential`: inverse-power point-pair interaction
  potential in radial and three-dimensional Euclidean coordinates, together with symmetry,
  rigid-motion (`SE(3)`) invariance, radial differentiation, Fréchet gradients, and
  equal-and-opposite pairwise interaction forces along the inter-particle line.
* `Papers.arxiv_2602_24076.pairwiseSumPotential`: discrete pairwise summation potential over
  finite particle configurations, with symmetry and disjoint-union additivity.
* `Papers.arxiv_2602_24076.coarseGrainedSpatialPotential` and
  `Papers.arxiv_2602_24076.coarseGrainedMaterialPotential`: six-dimensional spatial (Eulerian)
  and material (Lagrangian) Bochner integrals for coarse-grained continuum bodies, linked by the
  measure-theoretic Jacobian pullback theorem `coarseGrainedSpatialPotential_eq_materialPotential`
  under local particle conservation $\beta_{k 0}\,\mathrm{d}V_k = \beta_k\,\mathrm{d}v_k$.
* `Papers.arxiv_2602_24076.diskSurrogatePlateIntegral` and
  `Papers.arxiv_2602_24076.sbsPotential`: five-dimensional disk--surrogate plate pre-integration
  and one-dimensional surrogate beam-shell (SBS) potential, together with Fubini decomposition
  over `LB × AB`, zero-error exactness for flat-plate shells (`VS = VSP`), and the exterior
  three-dimensional short-range integrability threshold `3 < m`.
* `Papers.arxiv_2602_24076.lennardJonesPotential`: Lennard-Jones 12-6 potential, equivalence with
  the sum of inverse-sixth and inverse-twelfth power laws, unique zero crossing at `σ`, unique
  force-free equilibrium distance `2 ^ (1 / 6) * σ` with global minimum `-ε`, and unique inflection
  (maximal pull-off force) distance `(26 / 7) ^ (1 / 6) * σ`.
* `Papers.arxiv_2602_24076.totalPotentialEnergy`,
  `Papers.arxiv_2602_24076.IsStationaryConfiguration`,
  `Papers.arxiv_2602_24076.BeamConfigurationSpace`, and
  `Papers.arxiv_2602_24076.ShellConfigurationSpace`: total potential energy and variational
  weak form of quasi-static equilibrium on topological vector spaces, instantiated on the
  $C^2 \times C^1$ beam and $C^2$ shell configuration spaces.

## Source correspondence

* `beamshell03.tex`, Section 2.1: `pointPairPotential`, `euclideanPairPotential`,
  `gradient_euclideanPairPotential_fst`, `gradient_euclideanPairPotential_snd`,
  `pairwiseSumPotential`, `coarseGrainedSpatialPotential`, `coarseGrainedMaterialPotential`,
  `coarseGrainedSpatialPotential_eq_materialPotential`.
* `beamshell03.tex`, Section 2.2 (`\label{eq: ip01xhah}`, and Section 4.4 flat-plate exactness):
  `diskSurrogatePlateIntegral`, `sbsPotential`,
  `coarseGrainedMaterialPotential_beamProduct_eq`, `coarseGrainedMaterialPotential_eq_sbsPotential`,
  `integrableOn_exterior_rpow_norm_iff`.
* `beamshell03.tex`, Section 2.3:
  `lennardJonesPotential`, `lennardJonesPotential_eq_sum_pointPair`,
  `lennardJonesEquilibriumDistance`, `lennardJonesPullOffDistance`,
  `totalStrainEnergy`, `totalExternalWork`, `totalPotentialEnergy`,
  `IsStationaryConfiguration`, `weak_form_totalPotentialEnergy`,
  `isStationaryConfiguration_of_isLocalMinOn`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace

namespace Papers.arxiv_2602_24076

/-- Three-dimensional Euclidean space `ℝ³` used for spatial and material continuum coordinates. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional Euclidean space `ℝ²` used for beam cross-section and shell midsurface
coordinates. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 2.1: Inverse-power point-pair potential, forces, and coarse-graining -/

/-- Inverse-power point-point interaction potential $k_m r^{-m}$ of real order $m$ at inter-particle
distance $r$. -/
def pointPairPotential (k_m m r : ℝ) : ℝ :=
  k_m * r ^ (-m)

theorem pointPairPotential_def (k_m m r : ℝ) :
    pointPairPotential k_m m r = k_m * r ^ (-m) := by
  rfl

@[simp, grind =]
theorem pointPairPotential_apply (k_m m r : ℝ) :
    pointPairPotential k_m m r = k_m * r ^ (-m) := by
  rfl

/-- Bridge expressing the inverse-power potential of natural-number exponent $m \in \mathbb{N}$
in terms of division by $r^m$ for positive separation $r > 0$. -/
theorem pointPairPotential_natCast_eq_div {r : ℝ} (k_m : ℝ) (m : ℕ) (hr : 0 < r) :
    pointPairPotential k_m (m : ℝ) r = k_m / r ^ m := by
  rw [pointPairPotential_def, Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]

/-- Specialization of the inverse-power potential to the attractive van der Waals exponent
$m = 6$ for $r > 0$. -/
theorem pointPairPotential_six_eq_div {r : ℝ} (k_6 : ℝ) (hr : 0 < r) :
    pointPairPotential k_6 6 r = k_6 / r ^ 6 := by
  simpa using pointPairPotential_natCast_eq_div k_6 6 hr

/-- Specialization of the inverse-power potential to the repulsive steric exponent $m = 12$
for $r > 0$. -/
theorem pointPairPotential_twelve_eq_div {r : ℝ} (k_12 : ℝ) (hr : 0 < r) :
    pointPairPotential k_12 12 r = k_12 / r ^ 12 := by
  simpa using pointPairPotential_natCast_eq_div k_12 12 hr

/-- Radial derivative of the inverse-power point-pair potential on $(0, \infty)$. -/
theorem hasDerivAt_pointPairPotential (k_m m : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pointPairPotential k_m m) (-m * k_m * r ^ (-m - 1)) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-m)) (-m * r ^ (-m - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (pointPairPotential k_m m) (k_m * (-m * r ^ (-m - 1))) r :=
    h1.const_mul k_m
  refine h2.congr_deriv ?_
  ring

theorem deriv_pointPairPotential (k_m m : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (pointPairPotential k_m m) r = -m * k_m * r ^ (-m - 1) :=
  (hasDerivAt_pointPairPotential k_m m hr).deriv

/-- Three-dimensional Euclidean point-pair interaction potential $k_m \|x_{\mathrm{B}} -
x_{\mathrm{S}}\|^{-m}$ between a particle at $x_{\mathrm{B}}$ and a particle at $x_{\mathrm{S}}$. -/
def euclideanPairPotential (k_m m : ℝ) (xB xS : Vec3) : ℝ :=
  pointPairPotential k_m m ‖xB - xS‖

theorem euclideanPairPotential_def (k_m m : ℝ) (xB xS : Vec3) :
    euclideanPairPotential k_m m xB xS = pointPairPotential k_m m ‖xB - xS‖ := by
  rfl

@[simp, grind =]
theorem euclideanPairPotential_apply (k_m m : ℝ) (xB xS : Vec3) :
    euclideanPairPotential k_m m xB xS = k_m * ‖xB - xS‖ ^ (-m) := by
  rfl

/-- Symmetry of the Euclidean point-pair potential under particle exchange. -/
theorem euclideanPairPotential_symm (k_m m : ℝ) (xB xS : Vec3) :
    euclideanPairPotential k_m m xB xS = euclideanPairPotential k_m m xS xB := by
  simp [norm_sub_rev]

/-- Right-translation invariance of the Euclidean point-pair potential. -/
theorem euclideanPairPotential_add_right (k_m m : ℝ) (xB xS c : Vec3) :
    euclideanPairPotential k_m m (xB + c) (xS + c) = euclideanPairPotential k_m m xB xS := by
  simp [add_sub_add_right_eq_sub]

/-- Left-translation invariance of the Euclidean point-pair potential. -/
theorem euclideanPairPotential_add_left (k_m m : ℝ) (c xB xS : Vec3) :
    euclideanPairPotential k_m m (c + xB) (c + xS) = euclideanPairPotential k_m m xB xS := by
  simp [add_sub_add_left_eq_sub]

/-- Orthogonal transformation invariance of the Euclidean point-pair potential. -/
theorem euclideanPairPotential_linearIsometry (k_m m : ℝ) (Q : Vec3 →ₗᵢ[ℝ] Vec3) (xB xS : Vec3) :
    euclideanPairPotential k_m m (Q xB) (Q xS) = euclideanPairPotential k_m m xB xS := by
  simp [← map_sub, Q.norm_map]

/-- Full rigid-motion (`SE(3)` / Euclidean group) invariance of the point-pair potential under
simultaneous orthogonal transformation and translation. -/
theorem euclideanPairPotential_rigidMotion (k_m m : ℝ) (Q : Vec3 →ₗᵢ[ℝ] Vec3) (c xB xS : Vec3) :
    euclideanPairPotential k_m m (Q xB + c) (Q xS + c) =
      euclideanPairPotential k_m m xB xS := by
  rw [euclideanPairPotential_add_right, euclideanPairPotential_linearIsometry]

/-- Fréchet derivative of the Euclidean norm away from the origin on any real Hilbert space. -/
private theorem hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fun x : E => ‖x‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2))) (‖z‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')
  have hcomp : HasFDerivAt (fun x : E => Real.sqrt (‖x‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z :=
    hsqrt.comp_hasFDerivAt z hsq
  have hfn : (fun x : E => Real.sqrt (‖x‖ ^ 2)) = (fun x : E => ‖x‖) := by
    ext x
    exact Real.sqrt_sq (norm_nonneg x)
  rw [hfn] at hcomp
  convert hcomp using 1
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    Real.sqrt_sq (norm_nonneg z), smul_eq_mul]
  field_simp [hnorm_pos.ne']

/-- Fréchet derivative of `xB ↦ euclideanPairPotential k_m m xB xS` for distinct particle
positions `xB ≠ xS`. -/
theorem hasFDerivAt_euclideanPairPotential_fst (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    HasFDerivAt (fun x => euclideanPairPotential k_m m x xS)
      ((-m * k_m * ‖xB - xS‖ ^ (-m - 2)) • innerSL ℝ (xB - xS)) xB := by
  have hsub_ne : xB - xS ≠ 0 := sub_ne_zero.mpr hne
  have hr_pos : 0 < ‖xB - xS‖ := norm_pos_iff.mpr hsub_ne
  have hsub : HasFDerivAt (fun x : Vec3 => x - xS) (ContinuousLinearMap.id ℝ Vec3) xB :=
    (hasFDerivAt_id xB).sub_const xS
  have hdist : HasFDerivAt (fun x : Vec3 => ‖x - xS‖)
      ((‖xB - xS‖⁻¹ • innerSL ℝ (xB - xS)).comp (ContinuousLinearMap.id ℝ Vec3)) xB :=
    HasFDerivAt.comp (E := Vec3) (F := Vec3) (G := ℝ) xB
      (hasFDerivAt_norm_of_ne_zero hsub_ne) hsub
  have hpot : HasFDerivAt (fun x : Vec3 => euclideanPairPotential k_m m x xS)
      ((-m * k_m * ‖xB - xS‖ ^ (-m - 1)) •
        ((‖xB - xS‖⁻¹ • innerSL ℝ (xB - xS)).comp (ContinuousLinearMap.id ℝ Vec3))) xB :=
    (hasDerivAt_pointPairPotential k_m m hr_pos).comp_hasFDerivAt xB hdist
  convert hpot using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hpow : ‖xB - xS‖ ^ (-m - 1) * ‖xB - xS‖⁻¹ = ‖xB - xS‖ ^ (-m - 2) := by
    rw [← Real.rpow_neg_one ‖xB - xS‖, ← Real.rpow_add hr_pos]
    ring_nf
  rw [← hpow]
  ring

/-- Fréchet derivative of `xS ↦ euclideanPairPotential k_m m xB xS` for distinct particle
positions `xB ≠ xS`. -/
theorem hasFDerivAt_euclideanPairPotential_snd (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    HasFDerivAt (fun y => euclideanPairPotential k_m m xB y)
      ((m * k_m * ‖xB - xS‖ ^ (-m - 2)) • innerSL ℝ (xB - xS)) xS := by
  have hsymm : (fun y => euclideanPairPotential k_m m xB y) =
      (fun y => euclideanPairPotential k_m m y xB) := by
    ext y
    exact euclideanPairPotential_symm k_m m xB y
  rw [hsymm]
  convert hasFDerivAt_euclideanPairPotential_fst k_m m hne.symm using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, norm_sub_rev (xS) (xB), smul_eq_mul]
  rw [← neg_sub xB xS, inner_neg_left]
  ring

/-- Gradient of the Euclidean point-pair potential with respect to the first particle position. -/
theorem hasGradientAt_euclideanPairPotential_fst (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    HasGradientAt (fun x => euclideanPairPotential k_m m x xS)
      ((-m * k_m * ‖xB - xS‖ ^ (-m - 2)) • (xB - xS)) xB := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_euclideanPairPotential_fst k_m m hne using 1
  ext v
  simp [toDual_apply_apply]

/-- Gradient of the Euclidean point-pair potential with respect to the second particle position. -/
theorem hasGradientAt_euclideanPairPotential_snd (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    HasGradientAt (fun y => euclideanPairPotential k_m m xB y)
      ((m * k_m * ‖xB - xS‖ ^ (-m - 2)) • (xB - xS)) xS := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_euclideanPairPotential_snd k_m m hne using 1
  ext v
  simp [toDual_apply_apply]

theorem gradient_euclideanPairPotential_fst (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    gradient (fun x => euclideanPairPotential k_m m x xS) xB =
      (-m * k_m * ‖xB - xS‖ ^ (-m - 2)) • (xB - xS) :=
  (hasGradientAt_euclideanPairPotential_fst k_m m hne).gradient

theorem gradient_euclideanPairPotential_snd (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    gradient (fun y => euclideanPairPotential k_m m xB y) xS =
      (m * k_m * ‖xB - xS‖ ^ (-m - 2)) • (xB - xS) :=
  (hasGradientAt_euclideanPairPotential_snd k_m m hne).gradient

/-- Pairwise interaction force acting on the first particle at `xB` due to the second particle at
`xS`, defined as the negative spatial gradient of the interaction potential. -/
def pairInteractionForceOnFirst (k_m m : ℝ) (xB xS : Vec3) : Vec3 :=
  -gradient (fun x => euclideanPairPotential k_m m x xS) xB

theorem pairInteractionForceOnFirst_def (k_m m : ℝ) (xB xS : Vec3) :
    pairInteractionForceOnFirst k_m m xB xS =
      -gradient (fun x => euclideanPairPotential k_m m x xS) xB := by
  rfl

@[simp, grind =]
theorem pairInteractionForceOnFirst_apply (k_m m : ℝ) (xB xS : Vec3) :
    pairInteractionForceOnFirst k_m m xB xS =
      -gradient (fun x => euclideanPairPotential k_m m x xS) xB := by
  rfl

/-- Pairwise interaction force acting on the second particle at `xS` due to the first particle at
`xB`, defined as the negative spatial gradient with respect to `xS`. -/
def pairInteractionForceOnSecond (k_m m : ℝ) (xB xS : Vec3) : Vec3 :=
  -gradient (fun y => euclideanPairPotential k_m m xB y) xS

theorem pairInteractionForceOnSecond_def (k_m m : ℝ) (xB xS : Vec3) :
    pairInteractionForceOnSecond k_m m xB xS =
      -gradient (fun y => euclideanPairPotential k_m m xB y) xS := by
  rfl

@[simp, grind =]
theorem pairInteractionForceOnSecond_apply (k_m m : ℝ) (xB xS : Vec3) :
    pairInteractionForceOnSecond k_m m xB xS =
      -gradient (fun y => euclideanPairPotential k_m m xB y) xS := by
  rfl

/-- Explicit collinearity of the pairwise force on the first particle along the inter-particle
vector `xB - xS`, with magnitude proportional to the radial potential derivative. -/
theorem pairInteractionForceOnFirst_eq_radial_smul (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    pairInteractionForceOnFirst k_m m xB xS =
      (-deriv (pointPairPotential k_m m) ‖xB - xS‖) • (‖xB - xS‖⁻¹ • (xB - xS)) := by
  have hr_pos : 0 < ‖xB - xS‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [pairInteractionForceOnFirst_def, gradient_euclideanPairPotential_fst k_m m hne,
    deriv_pointPairPotential k_m m hr_pos, smul_smul, ← neg_smul]
  congr 1
  have hpow : ‖xB - xS‖ ^ (-m - 1) * ‖xB - xS‖⁻¹ = ‖xB - xS‖ ^ (-m - 2) := by
    rw [← Real.rpow_neg_one ‖xB - xS‖, ← Real.rpow_add hr_pos]
    ring_nf
  calc
    -(-m * k_m * ‖xB - xS‖ ^ (-m - 2)) = m * k_m * (‖xB - xS‖ ^ (-m - 1) * ‖xB - xS‖⁻¹) := by
      rw [hpow]; ring
    _ = -(-m * k_m * ‖xB - xS‖ ^ (-m - 1)) * ‖xB - xS‖⁻¹ := by ring

/-- Action--reaction law for inverse-power point-pair interactions: the interaction forces acting
on the two particles have opposite direction and identical intensity (`‖F₁‖ = ‖F₂‖`). -/
theorem pairInteractionForce_opposite_and_equal_norm (k_m m : ℝ) {xB xS : Vec3} (hne : xB ≠ xS) :
    pairInteractionForceOnSecond k_m m xB xS = -pairInteractionForceOnFirst k_m m xB xS ∧
      ‖pairInteractionForceOnFirst k_m m xB xS‖ =
        ‖pairInteractionForceOnSecond k_m m xB xS‖ := by
  have h1 := gradient_euclideanPairPotential_fst k_m m hne
  have h2 := gradient_euclideanPairPotential_snd k_m m hne
  have hopp : pairInteractionForceOnSecond k_m m xB xS =
      -pairInteractionForceOnFirst k_m m xB xS := by
    rw [pairInteractionForceOnFirst_def, pairInteractionForceOnSecond_def, h1, h2, neg_neg,
      ← neg_smul]
    congr 1
    ring
  exact ⟨hopp, by rw [hopp, norm_neg]⟩

/-- Discrete pairwise summation interaction potential over finite particle sets `B` and `S`. -/
def pairwiseSumPotential (k_m m : ℝ) (B S : Finset Vec3) : ℝ :=
  ∑ xB ∈ B, ∑ xS ∈ S, euclideanPairPotential k_m m xB xS

theorem pairwiseSumPotential_def (k_m m : ℝ) (B S : Finset Vec3) :
    pairwiseSumPotential k_m m B S = ∑ xB ∈ B, ∑ xS ∈ S, euclideanPairPotential k_m m xB xS := by
  rfl

@[simp, grind =]
theorem pairwiseSumPotential_apply (k_m m : ℝ) (B S : Finset Vec3) :
    pairwiseSumPotential k_m m B S = ∑ xB ∈ B, ∑ xS ∈ S, euclideanPairPotential k_m m xB xS := by
  rfl

/-- Symmetry of the discrete pairwise summation potential under swapping the two bodies. -/
theorem pairwiseSumPotential_symm (k_m m : ℝ) (B S : Finset Vec3) :
    pairwiseSumPotential k_m m B S = pairwiseSumPotential k_m m S B := by
  rw [pairwiseSumPotential_def, pairwiseSumPotential_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun xS _ => Finset.sum_congr rfl fun xB _ => ?_
  exact euclideanPairPotential_symm k_m m xB xS

/-- Additivity of the discrete pairwise summation potential over disjoint unions in the beam
particle set. -/
theorem pairwiseSumPotential_union_left (k_m m : ℝ) {B₁ B₂ : Finset Vec3} (S : Finset Vec3)
    (hdisj : Disjoint B₁ B₂) :
    pairwiseSumPotential k_m m (B₁ ∪ B₂) S =
      pairwiseSumPotential k_m m B₁ S + pairwiseSumPotential k_m m B₂ S := by
  classical
  simp [Finset.sum_union hdisj]

/-- Additivity of the discrete pairwise summation potential over disjoint unions in the shell
particle set. -/
theorem pairwiseSumPotential_union_right (k_m m : ℝ) (B : Finset Vec3) {S₁ S₂ : Finset Vec3}
    (hdisj : Disjoint S₁ S₂) :
    pairwiseSumPotential k_m m B (S₁ ∪ S₂) =
      pairwiseSumPotential k_m m B S₁ + pairwiseSumPotential k_m m B S₂ := by
  classical
  simp [Finset.sum_union hdisj, Finset.sum_add_distrib]

/-- Coarse-grained six-dimensional spatial (Eulerian) interaction potential integrated over current
volumes `vB` and `vS` with spatial particle volume densities `βB` and `βS`. -/
def coarseGrainedSpatialPotential (k_m m : ℝ) (vB vS : Set Vec3) (βB βS : Vec3 → ℝ) : ℝ :=
  ∫ xB in vB, ∫ xS in vS, βB xB * βS xS * euclideanPairPotential k_m m xB xS

theorem coarseGrainedSpatialPotential_def (k_m m : ℝ) (vB vS : Set Vec3) (βB βS : Vec3 → ℝ) :
    coarseGrainedSpatialPotential k_m m vB vS βB βS =
      ∫ xB in vB, ∫ xS in vS, βB xB * βS xS * euclideanPairPotential k_m m xB xS := by
  rfl

@[simp, grind =]
theorem coarseGrainedSpatialPotential_apply (k_m m : ℝ) (vB vS : Set Vec3) (βB βS : Vec3 → ℝ) :
    coarseGrainedSpatialPotential k_m m vB vS βB βS =
      ∫ xB in vB, ∫ xS in vS, βB xB * βS xS * euclideanPairPotential k_m m xB xS := by
  rfl

/-- Coarse-grained six-dimensional Lagrangian (material/reference) interaction potential integrated
over reference volumes `VB` and `VS` with reference particle densities `βB0`, `βS0` and current
deformations `φB`, `φS`. -/
def coarseGrainedMaterialPotential (k_m m : ℝ) (VB VS : Set Vec3) (βB0 βS0 : Vec3 → ℝ)
    (φB φS : Vec3 → Vec3) : ℝ :=
  ∫ XB in VB, ∫ XS in VS, βB0 XB * βS0 XS * euclideanPairPotential k_m m (φB XB) (φS XS)

theorem coarseGrainedMaterialPotential_def (k_m m : ℝ) (VB VS : Set Vec3) (βB0 βS0 : Vec3 → ℝ)
    (φB φS : Vec3 → Vec3) :
    coarseGrainedMaterialPotential k_m m VB VS βB0 βS0 φB φS =
      ∫ XB in VB, ∫ XS in VS, βB0 XB * βS0 XS * euclideanPairPotential k_m m (φB XB) (φS XS) := by
  rfl

@[simp, grind =]
theorem coarseGrainedMaterialPotential_apply (k_m m : ℝ) (VB VS : Set Vec3) (βB0 βS0 : Vec3 → ℝ)
    (φB φS : Vec3 → Vec3) :
    coarseGrainedMaterialPotential k_m m VB VS βB0 βS0 φB φS =
      ∫ XB in VB, ∫ XS in VS, βB0 XB * βS0 XS * euclideanPairPotential k_m m (φB XB) (φS XS) := by
  rfl

/-- Measure-theoretic Jacobian pullback theorem for coarse-grained interaction potentials:
under injective differentiable deformations `φB` on `VB` and `φS` on `VS` satisfying local particle
conservation $\beta_{k 0}(X) = |\det D\varphi_k(X)|\,\beta_k(\varphi_k(X))$, the spatial integral
over deformed volumes equals the Lagrangian integral over reference volumes. -/
theorem coarseGrainedSpatialPotential_eq_materialPotential (k_m m : ℝ)
    {VB VS : Set Vec3} (hVB : MeasurableSet VB) (hVS : MeasurableSet VS)
    {βB βS βB0 βS0 : Vec3 → ℝ} {φB φS : Vec3 → Vec3}
    (hφB_diff : ∀ X ∈ VB, DifferentiableWithinAt ℝ φB VB X)
    (hφS_diff : ∀ Y ∈ VS, DifferentiableWithinAt ℝ φS VS Y)
    (hφB_inj : InjOn φB VB) (hφS_inj : InjOn φS VS)
    (hconsB : ∀ X ∈ VB, βB0 X = |(fderivWithin ℝ φB VB X).det| * βB (φB X))
    (hconsS : ∀ Y ∈ VS, βS0 Y = |(fderivWithin ℝ φS VS Y).det| * βS (φS Y)) :
    coarseGrainedSpatialPotential k_m m (φB '' VB) (φS '' VS) βB βS =
      coarseGrainedMaterialPotential k_m m VB VS βB0 βS0 φB φS := by
  rw [coarseGrainedSpatialPotential_def, coarseGrainedMaterialPotential_def]
  have hB' : ∀ X ∈ VB, HasFDerivWithinAt φB (fderivWithin ℝ φB VB X) VB X :=
    fun X hX => (hφB_diff X hX).hasFDerivWithinAt
  have hS' : ∀ Y ∈ VS, HasFDerivWithinAt φS (fderivWithin ℝ φS VS Y) VS Y :=
    fun Y hY => (hφS_diff Y hY).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hVB hB' hφB_inj]
  refine setIntegral_congr_fun hVB fun XB hXB => ?_
  simp only [smul_eq_mul]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hVS hS' hφS_inj]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hVS fun XS hXS => ?_
  simp only [smul_eq_mul]
  rw [hconsB XB hXB, hconsS XS hXS]
  ring

/-- Version of the Jacobian pullback theorem using full `fderiv ℝ` for deformations differentiable
at every point of their reference domains. -/
theorem coarseGrainedSpatialPotential_eq_materialPotential_of_differentiableAt (k_m m : ℝ)
    {VB VS : Set Vec3} (hVB : MeasurableSet VB) (hVS : MeasurableSet VS)
    {βB βS βB0 βS0 : Vec3 → ℝ} {φB φS : Vec3 → Vec3}
    (hφB_diff : ∀ X ∈ VB, DifferentiableAt ℝ φB X)
    (hφS_diff : ∀ Y ∈ VS, DifferentiableAt ℝ φS Y)
    (hφB_inj : InjOn φB VB) (hφS_inj : InjOn φS VS)
    (hconsB : ∀ X ∈ VB, βB0 X = |(fderiv ℝ φB X).det| * βB (φB X))
    (hconsS : ∀ Y ∈ VS, βS0 Y = |(fderiv ℝ φS Y).det| * βS (φS Y)) :
    coarseGrainedSpatialPotential k_m m (φB '' VB) (φS '' VS) βB βS =
      coarseGrainedMaterialPotential k_m m VB VS βB0 βS0 φB φS := by
  rw [coarseGrainedSpatialPotential_def, coarseGrainedMaterialPotential_def]
  have hB' : ∀ X ∈ VB, HasFDerivWithinAt φB (fderiv ℝ φB X) VB X :=
    fun X hX => (hφB_diff X hX).hasFDerivAt.hasFDerivWithinAt
  have hS' : ∀ Y ∈ VS, HasFDerivWithinAt φS (fderiv ℝ φS Y) VS Y :=
    fun Y hY => (hφS_diff Y hY).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hVB hB' hφB_inj]
  refine setIntegral_congr_fun hVB fun XB hXB => ?_
  simp only [smul_eq_mul]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hVS hS' hφS_inj]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hVS fun XS hXS => ?_
  simp only [smul_eq_mul]
  rw [hconsB XB hXB, hconsS XS hXS]
  ring

/-- Concrete non-degenerate specialization of the Jacobian pullback theorem on smooth invertible
linear deformations $L_{\mathrm{B}}, L_{\mathrm{S}} \in \mathrm{GL}_3(\mathbb{R})$ with translations
$c_{\mathrm{B}}, c_{\mathrm{S}}$, witnessing joint satisfiability of local particle conservation and
change of variables on genuine three-dimensional domains. -/
theorem coarseGrainedSpatialPotential_eq_materialPotential_affine (k_m m : ℝ)
    {VB VS : Set Vec3} (hVB : MeasurableSet VB) (hVS : MeasurableSet VS)
    (LB LS : Vec3 ≃L[ℝ] Vec3) (cB cS : Vec3) (βB βS : Vec3 → ℝ) :
    coarseGrainedSpatialPotential k_m m
      ((fun X => LB X + cB) '' VB) ((fun Y => LS Y + cS) '' VS) βB βS =
      coarseGrainedMaterialPotential k_m m VB VS
        (fun X => |(LB : Vec3 →L[ℝ] Vec3).det| * βB (LB X + cB))
        (fun Y => |(LS : Vec3 →L[ℝ] Vec3).det| * βS (LS Y + cS))
        (fun X => LB X + cB) (fun Y => LS Y + cS) := by
  have hfB : ∀ X : Vec3, HasFDerivAt (fun X => LB X + cB) (LB : Vec3 →L[ℝ] Vec3) X :=
    fun X => (LB.hasFDerivAt).add_const cB
  have hfS : ∀ Y : Vec3, HasFDerivAt (fun Y => LS Y + cS) (LS : Vec3 →L[ℝ] Vec3) Y :=
    fun Y => (LS.hasFDerivAt).add_const cS
  have hinjB : InjOn (fun X => LB X + cB) VB := by
    intro X₁ _ X₂ _ h
    exact LB.injective (add_right_cancel h)
  have hinjS : InjOn (fun Y => LS Y + cS) VS := by
    intro Y₁ _ Y₂ _ h
    exact LS.injective (add_right_cancel h)
  refine coarseGrainedSpatialPotential_eq_materialPotential_of_differentiableAt k_m m hVB hVS
    (fun X _ => (hfB X).differentiableAt) (fun Y _ => (hfS Y).differentiableAt) hinjB hinjS
    (fun X _ => ?_) (fun Y _ => ?_)
  · rw [(hfB X).fderiv]
  · rw [(hfS Y).fderiv]

/-! ### Section 2.2: Disk--surrogate plate law, SBS model, and short-range integrability -/

/-- Canonical isometric embedding $(s, y_1, y_2) \mapsto (s, y_1, y_2)$ from beam arc-length and
two-dimensional cross-section coordinates `ℝ × Vec2` onto three-dimensional reference space
`Vec3`. -/
def beamCylindricalEmbedding : WithLp 2 (ℝ × Vec2) ≃ₗᵢ[ℝ] Vec3 where
  toFun p := !₂[p.ofLp.1, p.ofLp.2 0, p.ofLp.2 1]
  invFun x := WithLp.toLp 2 (x 0, !₂[x 1, x 2])
  map_add' p q := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · simp
    · omega
  map_smul' c p := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · simp
    · omega
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext
    · rfl
    · rename_i i
      rcases i with ⟨_ | _ | i, hi⟩
      · simp
      · simp
      · omega
  right_inv x := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · simp
    · simp
    · simp
    · omega
  norm_map' p := by
    have hvec : ‖(!₂[p.ofLp.1, p.ofLp.2 0, p.ofLp.2 1] : Vec3)‖ =
        Real.sqrt (p.ofLp.1 ^ 2 + (p.ofLp.2 0 ^ 2 + p.ofLp.2 1 ^ 2)) := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    have hprod : ‖p‖ = Real.sqrt (p.ofLp.1 ^ 2 + (p.ofLp.2 0 ^ 2 + p.ofLp.2 1 ^ 2)) := by
      rw [WithLp.prod_norm_eq_of_L2]
      have h1 : ‖p.fst‖ ^ 2 = p.ofLp.1 ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      have h2 : ‖p.snd‖ ^ 2 = p.ofLp.2 0 ^ 2 + p.ofLp.2 1 ^ 2 := by
        have hv : ‖(p.ofLp.2 : Vec2)‖ = Real.sqrt (p.ofLp.2 0 ^ 2 + p.ofLp.2 1 ^ 2) := by
          rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        change ‖(p.ofLp.2 : Vec2)‖ ^ 2 = _
        rw [hv, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      rw [h1, h2]
    exact hvec.trans hprod.symm

/-- Reference beam coordinate map $(s, \xi) \mapsto (s, \xi_1, \xi_2) \in \mathbb{R}^3$. -/
def beamReferencePoint (s : ℝ) (ξ : Vec2) : Vec3 :=
  beamCylindricalEmbedding (WithLp.toLp 2 (s, ξ))

theorem beamReferencePoint_def (s : ℝ) (ξ : Vec2) :
    beamReferencePoint s ξ = beamCylindricalEmbedding (WithLp.toLp 2 (s, ξ)) := by
  rfl

@[simp, grind =]
theorem beamReferencePoint_apply_zero (s : ℝ) (ξ : Vec2) :
    beamReferencePoint s ξ 0 = s := by
  rfl

@[simp, grind =]
theorem beamReferencePoint_apply_one (s : ℝ) (ξ : Vec2) :
    beamReferencePoint s ξ 1 = ξ 0 := by
  rfl

@[simp, grind =]
theorem beamReferencePoint_apply_two (s : ℝ) (ξ : Vec2) :
    beamReferencePoint s ξ 2 = ξ 1 := by
  rfl

/-- Reference beam domain $L_{\mathrm{B}} \times A_{\mathrm{B}} \subset \mathbb{R}^3$ formed by
embedding an axis subset $L_{\mathrm{B}} \subseteq \mathbb{R}$ and a cross-sectional disk
$A_{\mathrm{B}} \subseteq \mathbb{R}^2$. -/
def beamReferenceDomain (LB : Set ℝ) (AB : Set Vec2) : Set Vec3 :=
  (fun p : ℝ × Vec2 => beamReferencePoint p.1 p.2) '' (LB ×ˢ AB)

theorem beamReferenceDomain_def (LB : Set ℝ) (AB : Set Vec2) :
    beamReferenceDomain LB AB =
      (fun p : ℝ × Vec2 => beamReferencePoint p.1 p.2) '' (LB ×ˢ AB) := by
  rfl

/-- Two-dimensional circular cross-sectional disk of radius $R_{\mathrm{B}}$ in $\mathbb{R}^2$. -/
def crossSectionDisk (RB : ℝ) : Set Vec2 :=
  Metric.closedBall 0 RB

theorem crossSectionDisk_def (RB : ℝ) :
    crossSectionDisk RB = Metric.closedBall 0 RB := by
  rfl

@[simp, grind =]
theorem mem_crossSectionDisk_iff (RB : ℝ) (ξ : Vec2) :
    ξ ∈ crossSectionDisk RB ↔ ‖ξ‖ ≤ RB := by
  simp [crossSectionDisk]

private noncomputable def beamParamMeasurableEquiv : (ℝ × Vec2) ≃ᵐ Vec3 :=
  (MeasurableEquiv.toLp 2 (ℝ × Vec2)).trans beamCylindricalEmbedding.toMeasurableEquiv

private theorem measurePreserving_beamParamMeasurableEquiv :
    MeasurePreserving beamParamMeasurableEquiv volume volume :=
  (WithLp.volume_preserving_toLp ℝ Vec2).trans beamCylindricalEmbedding.measurePreserving

private theorem beamParamMeasurableEquiv_apply (p : ℝ × Vec2) :
    beamParamMeasurableEquiv p = beamReferencePoint p.1 p.2 := by
  rfl

/-- Five-dimensional disk--surrogate plate interaction law $\Pi_{\mathrm{D\text{-}SP}}^m(s)$ for a
beam cross-section $A_{\mathrm{B}} \subseteq \mathbb{R}^2$ at arc-length coordinate $s$, deformed by
`φB`, interacting with a surrogate plate volume $V_{\mathrm{SP}} \subseteq \mathbb{R}^3$ deformed by
`φSP`. -/
def diskSurrogatePlateIntegral (m : ℝ) (AB : Set Vec2) (VSP : Set Vec3)
    (φB : Vec3 → Vec3) (φSP : Vec3 → Vec3) (s : ℝ) : ℝ :=
  ∫ ξ in AB, ∫ XS in VSP, ‖φB (beamReferencePoint s ξ) - φSP XS‖ ^ (-m)

theorem diskSurrogatePlateIntegral_def (m : ℝ) (AB : Set Vec2) (VSP : Set Vec3)
    (φB : Vec3 → Vec3) (φSP : Vec3 → Vec3) (s : ℝ) :
    diskSurrogatePlateIntegral m AB VSP φB φSP s =
      ∫ ξ in AB, ∫ XS in VSP, ‖φB (beamReferencePoint s ξ) - φSP XS‖ ^ (-m) := by
  rfl

@[simp, grind =]
theorem diskSurrogatePlateIntegral_apply (m : ℝ) (AB : Set Vec2) (VSP : Set Vec3)
    (φB : Vec3 → Vec3) (φSP : Vec3 → Vec3) (s : ℝ) :
    diskSurrogatePlateIntegral m AB VSP φB φSP s =
      ∫ ξ in AB, ∫ XS in VSP, ‖φB (beamReferencePoint s ξ) - φSP XS‖ ^ (-m) := by
  rfl

/-- Surrogate beam-shell (SBS) one-dimensional interaction potential integrated along the beam axis
$L_{\mathrm{B}}$, allowing each cross section at $s \in L_{\mathrm{B}}$ to interact with its
associated tangent surrogate plate `VSP s` under homogeneous reference densities `βB0`, `βS0`. -/
def sbsPotential (k_m m βB0 βS0 : ℝ) (LB : Set ℝ) (AB : Set Vec2)
    (VSP : ℝ → Set Vec3) (φB φS : Vec3 → Vec3) : ℝ :=
  ∫ s in LB, βB0 * βS0 * k_m * diskSurrogatePlateIntegral m AB (VSP s) φB φS s

theorem sbsPotential_def (k_m m βB0 βS0 : ℝ) (LB : Set ℝ) (AB : Set Vec2)
    (VSP : ℝ → Set Vec3) (φB φS : Vec3 → Vec3) :
    sbsPotential k_m m βB0 βS0 LB AB VSP φB φS =
      ∫ s in LB, βB0 * βS0 * k_m * diskSurrogatePlateIntegral m AB (VSP s) φB φS s := by
  rfl

@[simp, grind =]
theorem sbsPotential_apply (k_m m βB0 βS0 : ℝ) (LB : Set ℝ) (AB : Set Vec2)
    (VSP : ℝ → Set Vec3) (φB φS : Vec3 → Vec3) :
    sbsPotential k_m m βB0 βS0 LB AB VSP φB φS =
      ∫ s in LB, βB0 * βS0 * k_m * diskSurrogatePlateIntegral m AB (VSP s) φB φS s := by
  rfl

/-- Exact Fubini decomposition (`6D = 1D + 2D + 3D`) of the coarse-grained Lagrangian beam-shell
potential over a product beam reference domain $V_{\mathrm{B}} = L_{\mathrm{B}} \times
A_{\mathrm{B}}$. -/
theorem coarseGrainedMaterialPotential_beamProduct_eq (k_m m : ℝ)
    {LB : Set ℝ} {AB : Set Vec2} (VS : Set Vec3)
    (βB0 βS0 : Vec3 → ℝ) (φB φS : Vec3 → Vec3)
    (hint : IntegrableOn
      (fun p : ℝ × Vec2 =>
        ∫ XS in VS, βB0 (beamReferencePoint p.1 p.2) * βS0 XS *
          euclideanPairPotential k_m m (φB (beamReferencePoint p.1 p.2)) (φS XS))
      (LB ×ˢ AB) (volume.prod volume)) :
    coarseGrainedMaterialPotential k_m m (beamReferenceDomain LB AB) VS βB0 βS0 φB φS =
      ∫ s in LB, ∫ ξ in AB, ∫ XS in VS,
        βB0 (beamReferencePoint s ξ) * βS0 XS *
          euclideanPairPotential k_m m (φB (beamReferencePoint s ξ)) (φS XS) := by
  rw [coarseGrainedMaterialPotential_def, beamReferenceDomain_def]
  have himg : (fun p : ℝ × Vec2 => beamReferencePoint p.1 p.2) '' (LB ×ˢ AB) =
      beamParamMeasurableEquiv '' (LB ×ˢ AB) := rfl
  rw [himg, measurePreserving_beamParamMeasurableEquiv.setIntegral_image_emb
    beamParamMeasurableEquiv.measurableEmbedding]
  have hprod : (volume : Measure (ℝ × Vec2)).restrict (LB ×ˢ AB) =
      (volume.restrict LB).prod (volume.restrict AB) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hprod]
  have hint' : Integrable
      (fun p : ℝ × Vec2 =>
        ∫ XS in VS, βB0 (beamReferencePoint p.1 p.2) * βS0 XS *
          euclideanPairPotential k_m m (φB (beamReferencePoint p.1 p.2)) (φS XS))
      ((volume.restrict LB).prod (volume.restrict AB)) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hint
  exact integral_prod _ hint'

/-- Exactness of the surrogate beam-shell (SBS) model for a flat-plate shell with homogeneous
reference densities: when the shell reference volume already coincides with a fixed flat surrogate
plate `VSP` (`VS = VSP`) and the reference densities are spatially constant (`βB0`, `βS0`), the
six-dimensional coarse-grained potential equals the one-dimensional SBS axis integral with zero
approximation error. -/
theorem coarseGrainedMaterialPotential_eq_sbsPotential (k_m m βB0 βS0 : ℝ)
    {LB : Set ℝ} {AB : Set Vec2} (VSP : Set Vec3) (φB φS : Vec3 → Vec3)
    (hint : IntegrableOn
      (fun p : ℝ × Vec2 =>
        ∫ XS in VSP, βB0 * βS0 *
          euclideanPairPotential k_m m (φB (beamReferencePoint p.1 p.2)) (φS XS))
      (LB ×ˢ AB) (volume.prod volume)) :
    coarseGrainedMaterialPotential k_m m (beamReferenceDomain LB AB) VSP
        (fun _ => βB0) (fun _ => βS0) φB φS =
      sbsPotential k_m m βB0 βS0 LB AB (fun _ => VSP) φB φS := by
  rw [coarseGrainedMaterialPotential_beamProduct_eq k_m m VSP (fun _ => βB0) (fun _ => βS0)
    φB φS hint, sbsPotential_def]
  congr 1 with s
  rw [diskSurrogatePlateIntegral_def, ← integral_const_mul]
  congr 1 with ξ
  rw [← integral_const_mul]
  congr 1 with XS
  simp only [euclideanPairPotential_apply]
  ring

/-- Short-range integrability threshold in three-dimensional Euclidean space: on the exterior of
any ball $\{y \in \mathbb{R}^3 \mid r_0 \le \|y\|\}$ of positive radius $r_0 > 0$, the inverse-power
kernel $\|y\|^{-m}$ is Bochner integrable with respect to three-dimensional Lebesgue measure if and
only if $3 < m$. -/
theorem integrableOn_exterior_rpow_norm_iff {r₀ m : ℝ} (hr₀ : 0 < r₀) :
    IntegrableOn (fun y : Vec3 => ‖y‖ ^ (-m)) {y : Vec3 | r₀ ≤ ‖y‖} volume ↔ 3 < m := by
  let S : Set Vec3 := {y : Vec3 | r₀ ≤ ‖y‖}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hind : IntegrableOn (fun y : Vec3 => ‖y‖ ^ (-m)) S volume ↔
      Integrable (fun y : Vec3 => (Ici r₀).indicator (fun r : ℝ => r ^ (-m)) ‖y‖) volume := by
    rw [← integrable_indicator_iff hS_meas]
    refine integrable_congr (Eventually.of_forall fun y => ?_)
    by_cases hy : r₀ ≤ ‖y‖
    · simp [S, indicator, hy]
    · simp [S, indicator, hy]
  rw [hind, integrable_fun_norm_addHaar (E := Vec3) (μ := volume)
    (f := (Ici r₀).indicator (fun r : ℝ => r ^ (-m)))]
  have hdim : Module.finrank ℝ Vec3 = 3 := by simp
  rw [hdim]
  have hIoi_eq : IntegrableOn
      (fun r : ℝ => r ^ (3 - 1 : ℕ) • (Ici r₀).indicator (fun t : ℝ => t ^ (-m)) r) (Ioi 0) ↔
      IntegrableOn (fun r : ℝ => r ^ (2 - m)) (Ioi r₀) := by
    have h1 : IntegrableOn
        (fun r : ℝ => r ^ (2 : ℕ) • (Ici r₀).indicator (fun t : ℝ => t ^ (-m)) r) (Ioi 0) ↔
        IntegrableOn (fun r : ℝ => (Ici r₀).indicator (fun t : ℝ => t ^ (2 - m)) r) (Ioi 0) := by
      refine integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr_pos : 0 < r := hr
      by_cases hrr₀ : r₀ ≤ r
      · simp only [mem_Ici, hrr₀, indicator_of_mem, smul_eq_mul]
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos, Nat.cast_ofNat, ← sub_eq_add_neg]
      · simp [mem_Ici, hrr₀]
    rw [h1, ← integrable_indicator_iff measurableSet_Ioi]
    have heq : (Ioi (0 : ℝ)).indicator
        (fun r : ℝ => (Ici r₀).indicator (fun t : ℝ => t ^ (2 - m)) r) =
        (Ici r₀).indicator (fun t : ℝ => t ^ (2 - m)) := by
      ext r
      by_cases hrr₀ : r₀ ≤ r
      · have hr0 : 0 < r := lt_of_lt_of_le hr₀ hrr₀
        simp [mem_Ioi, mem_Ici, hrr₀, hr0]
      · by_cases hr0 : 0 < r <;> simp [mem_Ioi, mem_Ici, hrr₀, hr0]
    rw [heq, integrable_indicator_iff measurableSet_Ici,
      integrableOn_Ici_iff_integrableOn_Ioi]
  rw [hIoi_eq, integrableOn_Ioi_rpow_iff hr₀]
  constructor <;> intro h <;> linarith

/-- Explicit divergence of the three-dimensional exterior inverse-power integral for long- and
moderate-range exponents $m \le 3$. -/
theorem not_integrableOn_exterior_rpow_norm_of_le_three {r₀ m : ℝ} (hr₀ : 0 < r₀) (hm : m ≤ 3) :
    ¬IntegrableOn (fun y : Vec3 => ‖y‖ ^ (-m)) {y : Vec3 | r₀ ≤ ‖y‖} volume := by
  rw [integrableOn_exterior_rpow_norm_iff hr₀]
  linarith

/-! ### Section 2.3: Lennard-Jones 12-6 potential and weak form of equilibrium -/

/-- Lennard-Jones 12-6 point-pair potential $4\varepsilon [(\sigma / r)^{12} - (\sigma / r)^6]$ at
inter-particle distance $r$, with zero-potential distance $\sigma$ and well depth $\varepsilon$. -/
def lennardJonesPotential (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ (12 : ℕ) - (σ / r) ^ (6 : ℕ))

theorem lennardJonesPotential_def (ε σ r : ℝ) :
    lennardJonesPotential ε σ r = 4 * ε * ((σ / r) ^ (12 : ℕ) - (σ / r) ^ (6 : ℕ)) := by
  rfl

@[simp, grind =]
theorem lennardJonesPotential_apply (ε σ r : ℝ) :
    lennardJonesPotential ε σ r = 4 * ε * ((σ / r) ^ (12 : ℕ) - (σ / r) ^ (6 : ℕ)) := by
  rfl

/-- Equivalence of the Lennard-Jones 12-6 potential with the sum of an attractive inverse-sixth
power potential ($k_6 = -4\varepsilon\sigma^6$) and a repulsive inverse-twelfth power potential
($k_{12} = 4\varepsilon\sigma^{12}$) for $r > 0$. -/
theorem lennardJonesPotential_eq_sum_pointPair (ε σ : ℝ) {r : ℝ} (hr : 0 < r) :
    lennardJonesPotential ε σ r =
      pointPairPotential (-4 * ε * σ ^ (6 : ℕ)) 6 r +
        pointPairPotential (4 * ε * σ ^ (12 : ℕ)) 12 r := by
  rw [lennardJonesPotential_def, pointPairPotential_six_eq_div _ hr,
    pointPairPotential_twelve_eq_div _ hr, div_pow, div_pow]
  ring

private theorem pow_eq_one_iff_of_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    x ^ n = 1 ↔ x = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · exact absurd h (ne_of_lt (pow_lt_one₀ hx.le hlt hn))
    · rfl
    · exact absurd h (ne_of_gt (one_lt_pow₀ hgt hn))
  · rintro rfl
    exact one_pow n

private theorem rpow_one_sixth_pow_six {c : ℝ} (hc : 0 ≤ c) :
    (c ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = c := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

/-- Unique zero crossing of the Lennard-Jones potential on $(0, \infty)$: for $\varepsilon > 0$
and $\sigma > 0$, the potential vanishes at $r > 0$ if and only if $r = \sigma$. -/
theorem lennardJonesPotential_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    lennardJonesPotential ε σ r = 0 ↔ r = σ := by
  rw [lennardJonesPotential_def]
  have h4ε : 4 * ε ≠ 0 := by positivity
  have hq_pos : 0 < σ / r := div_pos hσ hr
  have hfactor : (σ / r) ^ (12 : ℕ) - (σ / r) ^ (6 : ℕ) =
      (σ / r) ^ (6 : ℕ) * ((σ / r) ^ (6 : ℕ) - 1) := by ring
  rw [mul_eq_zero, or_iff_right h4ε, hfactor, mul_eq_zero,
    or_iff_right (pow_ne_zero 6 hq_pos.ne'), sub_eq_zero,
    pow_eq_one_iff_of_pos hq_pos (by decide), div_eq_one_iff_eq hr.ne']
  exact eq_comm

/-- Strict positivity (repulsive potential barrier) of the Lennard-Jones potential at short
separations $0 < r < \sigma$. -/
theorem lennardJonesPotential_pos_of_lt {ε σ r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hrσ : r < σ) :
    0 < lennardJonesPotential ε σ r := by
  rw [lennardJonesPotential_def]
  have hq_gt : 1 < σ / r := (one_lt_div hr).mpr hrσ
  have hq6_gt : 1 < (σ / r) ^ (6 : ℕ) := one_lt_pow₀ hq_gt (by decide)
  have hfactor : (σ / r) ^ (12 : ℕ) - (σ / r) ^ (6 : ℕ) =
      (σ / r) ^ (6 : ℕ) * ((σ / r) ^ (6 : ℕ) - 1) := by ring
  rw [hfactor]
  have hsub_pos : 0 < (σ / r) ^ (6 : ℕ) - 1 := sub_pos.mpr hq6_gt
  positivity

/-- Strict negativity (attractive potential well) of the Lennard-Jones potential at separations
$r > \sigma$. -/
theorem lennardJonesPotential_neg_of_gt {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hrσ : σ < r) :
    lennardJonesPotential ε σ r < 0 := by
  rw [lennardJonesPotential_def]
  have hr : 0 < r := lt_trans hσ hrσ
  have hq_pos : 0 < σ / r := div_pos hσ hr
  have hq_lt : σ / r < 1 := (div_lt_one hr).mpr hrσ
  have hq6_lt : (σ / r) ^ (6 : ℕ) < 1 := pow_lt_one₀ hq_pos.le hq_lt (by decide)
  have hfactor : (σ / r) ^ (12 : ℕ) - (σ / r) ^ (6 : ℕ) =
      (σ / r) ^ (6 : ℕ) * ((σ / r) ^ (6 : ℕ) - 1) := by ring
  rw [hfactor]
  have h1 : 0 < 4 * ε * (σ / r) ^ (6 : ℕ) := by positivity
  have h2 : (σ / r) ^ (6 : ℕ) - 1 < 0 := sub_neg.mpr hq6_lt
  nlinarith

/-- First radial derivative of the Lennard-Jones 12-6 potential away from $r = 0$. -/
theorem hasDerivAt_lennardJonesPotential (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lennardJonesPotential ε σ)
      (4 * ε * (-12 * σ ^ (12 : ℕ) / r ^ (13 : ℕ) + 6 * σ ^ (6 : ℕ) / r ^ (7 : ℕ))) r := by
  have hp12 : HasDerivAt (fun x : ℝ => σ ^ (12 : ℕ) * (x ^ (12 : ℕ))⁻¹)
      (σ ^ (12 : ℕ) * (-(((12 : ℕ) : ℝ) * r ^ (11 : ℕ)) / (r ^ (12 : ℕ)) ^ (2 : ℕ))) r :=
    ((hasDerivAt_pow 12 r).inv (pow_ne_zero 12 hr)).const_mul (σ ^ (12 : ℕ))
  have hp6 : HasDerivAt (fun x : ℝ => σ ^ (6 : ℕ) * (x ^ (6 : ℕ))⁻¹)
      (σ ^ (6 : ℕ) * (-(((6 : ℕ) : ℝ) * r ^ (5 : ℕ)) / (r ^ (6 : ℕ)) ^ (2 : ℕ))) r :=
    ((hasDerivAt_pow 6 r).inv (pow_ne_zero 6 hr)).const_mul (σ ^ (6 : ℕ))
  have hfn : lennardJonesPotential ε σ =
      fun x => 4 * ε * (σ ^ (12 : ℕ) * (x ^ (12 : ℕ))⁻¹ - σ ^ (6 : ℕ) * (x ^ (6 : ℕ))⁻¹) := by
    ext x
    rw [lennardJonesPotential_def, div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv]
  rw [hfn]
  refine ((hp12.sub hp6).const_mul (4 * ε)).congr_deriv ?_
  field_simp [hr]
  ring

theorem deriv_lennardJonesPotential (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (lennardJonesPotential ε σ) r =
      4 * ε * (-12 * σ ^ (12 : ℕ) / r ^ (13 : ℕ) + 6 * σ ^ (6 : ℕ) / r ^ (7 : ℕ)) :=
  (hasDerivAt_lennardJonesPotential ε σ hr).deriv

/-- Force-free equilibrium separation $r_{\mathrm{eq}} = 2^{1/6}\sigma$ of the Lennard-Jones 12-6
potential. -/
def lennardJonesEquilibriumDistance (σ : ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 6) * σ

theorem lennardJonesEquilibriumDistance_def (σ : ℝ) :
    lennardJonesEquilibriumDistance σ = (2 : ℝ) ^ ((1 : ℝ) / 6) * σ := by
  rfl

@[simp, grind =]
theorem lennardJonesEquilibriumDistance_apply (σ : ℝ) :
    lennardJonesEquilibriumDistance σ = (2 : ℝ) ^ ((1 : ℝ) / 6) * σ := by
  rfl

theorem lennardJonesEquilibriumDistance_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < lennardJonesEquilibriumDistance σ := by
  rw [lennardJonesEquilibriumDistance_def]
  positivity

private theorem lennardJonesEquilibriumDistance_pow_six {σ : ℝ} :
    lennardJonesEquilibriumDistance σ ^ (6 : ℕ) = 2 * σ ^ (6 : ℕ) := by
  rw [lennardJonesEquilibriumDistance_def, mul_pow, rpow_one_sixth_pow_six (by positivity)]

private theorem deriv_lennardJonesPotential_factor (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (lennardJonesPotential ε σ) r =
      (24 * ε * σ ^ (6 : ℕ) / r ^ (13 : ℕ)) *
        (r ^ (6 : ℕ) - lennardJonesEquilibriumDistance σ ^ (6 : ℕ)) := by
  rw [deriv_lennardJonesPotential ε σ hr, lennardJonesEquilibriumDistance_pow_six]
  field_simp [hr]
  ring

/-- Unique force-free equilibrium characterization on $(0, \infty)$: the radial derivative of the
Lennard-Jones potential vanishes at $r > 0$ if and only if $r = 2^{1/6}\sigma$. -/
theorem deriv_lennardJonesPotential_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hr : 0 < r) :
    deriv (lennardJonesPotential ε σ) r = 0 ↔ r = lennardJonesEquilibriumDistance σ := by
  rw [deriv_lennardJonesPotential_factor ε σ hr.ne']
  have hpref_pos : 0 < 24 * ε * σ ^ (6 : ℕ) / r ^ (13 : ℕ) := by positivity
  have heq_pos : 0 < lennardJonesEquilibriumDistance σ := lennardJonesEquilibriumDistance_pos hσ
  rw [mul_eq_zero, or_iff_right hpref_pos.ne', sub_eq_zero]
  have hdiv : r ^ (6 : ℕ) = lennardJonesEquilibriumDistance σ ^ (6 : ℕ) ↔
      (r / lennardJonesEquilibriumDistance σ) ^ (6 : ℕ) = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 6 heq_pos.ne')]
  rw [hdiv, pow_eq_one_iff_of_pos (div_pos hr heq_pos) (by decide),
    div_eq_one_iff_eq heq_pos.ne']

/-- Repulsive regime ($0 < r < r_{\mathrm{eq}}$): the potential decreases strictly with $r$, so
`deriv < 0` and the radial interaction force `-deriv` is strictly positive (repulsive). -/
theorem deriv_lennardJonesPotential_neg_of_lt_eq {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hr : 0 < r) (hlt : r < lennardJonesEquilibriumDistance σ) :
    deriv (lennardJonesPotential ε σ) r < 0 := by
  rw [deriv_lennardJonesPotential_factor ε σ hr.ne']
  have hpref_pos : 0 < 24 * ε * σ ^ (6 : ℕ) / r ^ (13 : ℕ) := by positivity
  have hpow_lt : r ^ (6 : ℕ) < lennardJonesEquilibriumDistance σ ^ (6 : ℕ) :=
    pow_lt_pow_left₀ hlt hr.le (by decide)
  nlinarith

/-- Attractive regime ($r > r_{\mathrm{eq}}$): the potential increases strictly toward zero, so
`deriv > 0` and the radial interaction force `-deriv` is strictly negative (adhesive). -/
theorem deriv_lennardJonesPotential_pos_of_gt_eq {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hgt : lennardJonesEquilibriumDistance σ < r) :
    0 < deriv (lennardJonesPotential ε σ) r := by
  have heq_pos : 0 < lennardJonesEquilibriumDistance σ := lennardJonesEquilibriumDistance_pos hσ
  have hr : 0 < r := lt_trans heq_pos hgt
  rw [deriv_lennardJonesPotential_factor ε σ hr.ne']
  have hpref_pos : 0 < 24 * ε * σ ^ (6 : ℕ) / r ^ (13 : ℕ) := by positivity
  have hpow_gt : lennardJonesEquilibriumDistance σ ^ (6 : ℕ) < r ^ (6 : ℕ) :=
    pow_lt_pow_left₀ hgt heq_pos.le (by decide)
  nlinarith

/-- Value of the Lennard-Jones potential at its equilibrium separation equals $-\varepsilon$. -/
theorem lennardJonesPotential_equilibrium (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lennardJonesPotential ε σ (lennardJonesEquilibriumDistance σ) = -ε := by
  rw [lennardJonesPotential_def]
  have h6 : (σ / lennardJonesEquilibriumDistance σ) ^ (6 : ℕ) = 1 / 2 := by
    rw [div_pow, lennardJonesEquilibriumDistance_pow_six]
    field_simp [hσ.ne']
  have h12 : (σ / lennardJonesEquilibriumDistance σ) ^ (12 : ℕ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by
    calc
      (σ / lennardJonesEquilibriumDistance σ) ^ (12 : ℕ) =
          ((σ / lennardJonesEquilibriumDistance σ) ^ (6 : ℕ)) ^ (2 : ℕ) := by ring
      _ = (1 / 2 : ℝ) ^ (2 : ℕ) := by rw [h6]
  rw [h12, h6]
  ring

/-- Global minimum of the Lennard-Jones potential on $(0, \infty)$: for $\varepsilon > 0$ and
$\sigma > 0$, $-\varepsilon \le \Pi_{\mathrm{LJ}}(r)$ for all $r > 0$, with equality if and only if
$r = 2^{1/6}\sigma$. -/
theorem neg_eps_le_lennardJonesPotential_and_eq_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hr : 0 < r) :
    -ε ≤ lennardJonesPotential ε σ r ∧
      (lennardJonesPotential ε σ r = -ε ↔ r = lennardJonesEquilibriumDistance σ) := by
  have hcomplete_sq : lennardJonesPotential ε σ r - (-ε) =
      ε * (2 * (σ / r) ^ (6 : ℕ) - 1) ^ (2 : ℕ) := by
    rw [lennardJonesPotential_def]
    ring
  have hle : -ε ≤ lennardJonesPotential ε σ r := by
    have hnn : 0 ≤ ε * (2 * (σ / r) ^ (6 : ℕ) - 1) ^ (2 : ℕ) := by positivity
    linarith
  refine ⟨hle, ?_⟩
  have heq_iff : lennardJonesPotential ε σ r = -ε ↔ 2 * (σ / r) ^ (6 : ℕ) - 1 = 0 := by
    constructor
    · intro h
      have h0 : ε * (2 * (σ / r) ^ (6 : ℕ) - 1) ^ (2 : ℕ) = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hε.ne')
    · intro h
      have h0 : ε * (2 * (σ / r) ^ (6 : ℕ) - 1) ^ (2 : ℕ) = 0 := by rw [h]; ring
      linarith
  rw [heq_iff, sub_eq_zero, div_pow, mul_div_assoc', div_eq_one_iff_eq (pow_ne_zero 6 hr.ne'),
    eq_comm, ← lennardJonesEquilibriumDistance_pow_six]
  have heq_pos : 0 < lennardJonesEquilibriumDistance σ := lennardJonesEquilibriumDistance_pos hσ
  have hdiv : r ^ (6 : ℕ) = lennardJonesEquilibriumDistance σ ^ (6 : ℕ) ↔
      (r / lennardJonesEquilibriumDistance σ) ^ (6 : ℕ) = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 6 heq_pos.ne')]
  rw [hdiv, pow_eq_one_iff_of_pos (div_pos hr heq_pos) (by decide),
    div_eq_one_iff_eq heq_pos.ne']

/-- Pull-off (inflection) distance $r_{\mathrm{pull}} = (26 / 7)^{1/6}\sigma$ where the attractive
Lennard-Jones force attains its global maximum on $(0, \infty)$. -/
def lennardJonesPullOffDistance (σ : ℝ) : ℝ :=
  (26 / 7 : ℝ) ^ ((1 : ℝ) / 6) * σ

theorem lennardJonesPullOffDistance_def (σ : ℝ) :
    lennardJonesPullOffDistance σ = (26 / 7 : ℝ) ^ ((1 : ℝ) / 6) * σ := by
  rfl

@[simp, grind =]
theorem lennardJonesPullOffDistance_apply (σ : ℝ) :
    lennardJonesPullOffDistance σ = (26 / 7 : ℝ) ^ ((1 : ℝ) / 6) * σ := by
  rfl

theorem lennardJonesPullOffDistance_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < lennardJonesPullOffDistance σ := by
  rw [lennardJonesPullOffDistance_def]
  positivity

private theorem lennardJonesPullOffDistance_pow_six {σ : ℝ} :
    lennardJonesPullOffDistance σ ^ (6 : ℕ) = (26 / 7 : ℝ) * σ ^ (6 : ℕ) := by
  rw [lennardJonesPullOffDistance_def, mul_pow, rpow_one_sixth_pow_six (by positivity)]

/-- Second radial derivative of the Lennard-Jones 12-6 potential away from $r = 0$. -/
theorem hasDerivAt_deriv_lennardJonesPotential (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (lennardJonesPotential ε σ))
      (4 * ε * (156 * σ ^ (12 : ℕ) / r ^ (14 : ℕ) - 42 * σ ^ (6 : ℕ) / r ^ (8 : ℕ))) r := by
  let g : ℝ → ℝ := fun x =>
    4 * ε * (-12 * σ ^ (12 : ℕ) * (x ^ (13 : ℕ))⁻¹ + 6 * σ ^ (6 : ℕ) * (x ^ (7 : ℕ))⁻¹)
  have hgev : deriv (lennardJonesPotential ε σ) =ᶠ[𝓝 r] g := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    rw [deriv_lennardJonesPotential ε σ hx]
    simp only [g, div_eq_mul_inv]
  have hp13 := (hasDerivAt_pow 13 r).inv (pow_ne_zero 13 hr)
  have hp7 := (hasDerivAt_pow 7 r).inv (pow_ne_zero 7 hr)
  have hg_deriv := ((hp13.const_mul (-12 * σ ^ (12 : ℕ))).add
    (hp7.const_mul (6 * σ ^ (6 : ℕ)))).const_mul (4 * ε)
  refine (hg_deriv.congr_of_eventuallyEq hgev).congr_deriv ?_
  field_simp [hr]
  ring

theorem deriv_deriv_lennardJonesPotential (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (lennardJonesPotential ε σ)) r =
      4 * ε * (156 * σ ^ (12 : ℕ) / r ^ (14 : ℕ) - 42 * σ ^ (6 : ℕ) / r ^ (8 : ℕ)) :=
  (hasDerivAt_deriv_lennardJonesPotential ε σ hr).deriv

/-- Unique inflection-point characterization of the Lennard-Jones potential on $(0, \infty)$:
the second derivative vanishes at $r > 0$ if and only if $r = (26 / 7)^{1/6}\sigma$. -/
theorem deriv_deriv_lennardJonesPotential_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hr : 0 < r) :
    deriv (deriv (lennardJonesPotential ε σ)) r = 0 ↔ r = lennardJonesPullOffDistance σ := by
  rw [deriv_deriv_lennardJonesPotential ε σ hr.ne']
  have hfactor : 4 * ε * (156 * σ ^ (12 : ℕ) / r ^ (14 : ℕ) - 42 * σ ^ (6 : ℕ) / r ^ (8 : ℕ)) =
      -(168 * ε * σ ^ (6 : ℕ) / r ^ (14 : ℕ)) * (r ^ (6 : ℕ) - (26 / 7 : ℝ) * σ ^ (6 : ℕ)) := by
    field_simp [hr.ne']
    ring
  have hpref_ne : -(168 * ε * σ ^ (6 : ℕ) / r ^ (14 : ℕ)) ≠ 0 :=
    neg_ne_zero.mpr (by positivity)
  rw [hfactor, mul_eq_zero, or_iff_right hpref_ne, sub_eq_zero,
    ← lennardJonesPullOffDistance_pow_six]
  have hp_pos : 0 < lennardJonesPullOffDistance σ := lennardJonesPullOffDistance_pos hσ
  have hdiv : r ^ (6 : ℕ) = lennardJonesPullOffDistance σ ^ (6 : ℕ) ↔
      (r / lennardJonesPullOffDistance σ) ^ (6 : ℕ) = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 6 hp_pos.ne')]
  rw [hdiv, pow_eq_one_iff_of_pos (div_pos hr hp_pos) (by decide),
    div_eq_one_iff_eq hp_pos.ne']

/-- Global maximization of the adhesive (attractive) pull-off force $\Pi'_{\mathrm{LJ}}(r)$ on
$(0, \infty)$ at $r_{\mathrm{pull}} = (26 / 7)^{1/6}\sigma$: for all $r > 0$,
$\Pi'_{\mathrm{LJ}}(r) \le \Pi'_{\mathrm{LJ}}(r_{\mathrm{pull}})$, with equality if and only if
$r = r_{\mathrm{pull}}$. -/
theorem deriv_lennardJonesPotential_le_pullOff_and_eq_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hr : 0 < r) :
    deriv (lennardJonesPotential ε σ) r ≤
        deriv (lennardJonesPotential ε σ) (lennardJonesPullOffDistance σ) ∧
      (deriv (lennardJonesPotential ε σ) r =
          deriv (lennardJonesPotential ε σ) (lennardJonesPullOffDistance σ) ↔
        r = lennardJonesPullOffDistance σ) := by
  have hp_pos : 0 < lennardJonesPullOffDistance σ := lennardJonesPullOffDistance_pos hσ
  let c : ℝ := (26 / 7 : ℝ) ^ ((1 : ℝ) / 6)
  have hc_pos : 0 < c := by positivity
  have hc6 : c ^ (6 : ℕ) = 26 / 7 := rpow_one_sixth_pow_six (by positivity)
  have hpull_eq : lennardJonesPullOffDistance σ = c * σ := by rfl
  let u : ℝ := c * σ / r
  have hu_pos : 0 < u := div_pos (mul_pos hc_pos hσ) hr
  have hderiv_u : deriv (lennardJonesPotential ε σ) r =
      (24 * ε / (c ^ (7 : ℕ) * σ)) * (u ^ (7 : ℕ) - (7 / 13 : ℝ) * u ^ (13 : ℕ)) := by
    rw [deriv_lennardJonesPotential ε σ hr.ne']
    have hu_def : u = c * σ / r := rfl
    rw [hu_def]
    field_simp [hr.ne', hσ.ne', hc_pos.ne']
    rw [hc6]
    ring
  have hderiv_pull : deriv (lennardJonesPotential ε σ) (lennardJonesPullOffDistance σ) =
      (24 * ε / (c ^ (7 : ℕ) * σ)) * (6 / 13 : ℝ) := by
    rw [deriv_lennardJonesPotential ε σ hp_pos.ne', hpull_eq]
    field_simp [hσ.ne', hc_pos.ne']
    rw [hc6]
    ring
  let P : ℝ := 7 * u ^ (11 : ℕ) + 14 * u ^ (10 : ℕ) + 21 * u ^ (9 : ℕ) + 28 * u ^ (8 : ℕ) +
    35 * u ^ (7 : ℕ) + 42 * u ^ (6 : ℕ) + 36 * u ^ (5 : ℕ) + 30 * u ^ (4 : ℕ) +
    24 * u ^ (3 : ℕ) + 18 * u ^ (2 : ℕ) + 12 * u + 6
  have hpoly : (6 / 13 : ℝ) - (u ^ (7 : ℕ) - (7 / 13 : ℝ) * u ^ (13 : ℕ)) =
      ((u - 1) ^ (2 : ℕ) / 13) * P := by
    dsimp [P]
    ring
  have hP_pos : 0 < P := by positivity
  have hpref_pos : 0 < 24 * ε / (c ^ (7 : ℕ) * σ) := by positivity
  have hdiff : deriv (lennardJonesPotential ε σ) (lennardJonesPullOffDistance σ) -
      deriv (lennardJonesPotential ε σ) r =
      (24 * ε / (c ^ (7 : ℕ) * σ)) * (((u - 1) ^ (2 : ℕ) / 13) * P) := by
    rw [hderiv_pull, hderiv_u, ← mul_sub, hpoly]
  have hle : deriv (lennardJonesPotential ε σ) r ≤
      deriv (lennardJonesPotential ε σ) (lennardJonesPullOffDistance σ) := by
    have hnn : 0 ≤ (24 * ε / (c ^ (7 : ℕ) * σ)) * (((u - 1) ^ (2 : ℕ) / 13) * P) := by positivity
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hzero : (24 * ε / (c ^ (7 : ℕ) * σ)) * (((u - 1) ^ (2 : ℕ) / 13) * P) = 0 := by linarith
    have hrest := (mul_eq_zero.mp hzero).resolve_left hpref_pos.ne'
    have hsq0 := (mul_eq_zero.mp hrest).resolve_right hP_pos.ne'
    have hu1 : u - 1 = 0 := sq_eq_zero_iff.mp (by linarith : (u - 1) ^ (2 : ℕ) = 0)
    rw [hpull_eq]
    exact ((div_eq_one_iff_eq hr.ne').mp (sub_eq_zero.mp hu1)).symm
  · rintro rfl
    rfl

/-! ### Variational total potential energy and weak form of quasi-static equilibrium -/

section EnergyDecomposition

variable {EB ES : Type*}

/-- Combined elastic strain energy $\Pi_{\mathrm{str}}(x_{\mathrm{B}}, x_{\mathrm{S}}) =
\Pi_{\mathrm{B,str}}(x_{\mathrm{B}}) + \Pi_{\mathrm{S,str}}(x_{\mathrm{S}})$ of a beam-shell
system. -/
def totalStrainEnergy (PiB_str : EB → ℝ) (PiS_str : ES → ℝ) (q : EB × ES) : ℝ :=
  PiB_str q.1 + PiS_str q.2

theorem totalStrainEnergy_def (PiB_str : EB → ℝ) (PiS_str : ES → ℝ) (q : EB × ES) :
    totalStrainEnergy PiB_str PiS_str q = PiB_str q.1 + PiS_str q.2 := by
  rfl

@[simp, grind =]
theorem totalStrainEnergy_apply (PiB_str : EB → ℝ) (PiS_str : ES → ℝ) (q : EB × ES) :
    totalStrainEnergy PiB_str PiS_str q = PiB_str q.1 + PiS_str q.2 := by
  rfl

/-- Combined work of external forces $\Pi_{\mathrm{ext}}(x_{\mathrm{B}}, x_{\mathrm{S}}) =
\Pi_{\mathrm{B,ext}}(x_{\mathrm{B}}) + \Pi_{\mathrm{S,ext}}(x_{\mathrm{S}})$ acting on the beam and
shell. -/
def totalExternalWork (PiB_ext : EB → ℝ) (PiS_ext : ES → ℝ) (q : EB × ES) : ℝ :=
  PiB_ext q.1 + PiS_ext q.2

theorem totalExternalWork_def (PiB_ext : EB → ℝ) (PiS_ext : ES → ℝ) (q : EB × ES) :
    totalExternalWork PiB_ext PiS_ext q = PiB_ext q.1 + PiS_ext q.2 := by
  rfl

@[simp, grind =]
theorem totalExternalWork_apply (PiB_ext : EB → ℝ) (PiS_ext : ES → ℝ) (q : EB × ES) :
    totalExternalWork PiB_ext PiS_ext q = PiB_ext q.1 + PiS_ext q.2 := by
  rfl

/-- Total potential energy $\Pi_{\mathrm{tot}} = \Pi_{\mathrm{str}} - \Pi_{\mathrm{ext}} +
\Pi_{\mathrm{B\text{-}S}}$ of a quasi-static elastic beam-shell system interacting via a pairwise
potential $\Pi_{\mathrm{B\text{-}S}}$. -/
def totalPotentialEnergy (PiB_str : EB → ℝ) (PiS_str : ES → ℝ)
    (PiB_ext : EB → ℝ) (PiS_ext : ES → ℝ) (PiBS : EB × ES → ℝ) (q : EB × ES) : ℝ :=
  totalStrainEnergy PiB_str PiS_str q - totalExternalWork PiB_ext PiS_ext q + PiBS q

theorem totalPotentialEnergy_def (PiB_str : EB → ℝ) (PiS_str : ES → ℝ)
    (PiB_ext : EB → ℝ) (PiS_ext : ES → ℝ) (PiBS : EB × ES → ℝ) (q : EB × ES) :
    totalPotentialEnergy PiB_str PiS_str PiB_ext PiS_ext PiBS q =
      totalStrainEnergy PiB_str PiS_str q - totalExternalWork PiB_ext PiS_ext q + PiBS q := by
  rfl

@[simp, grind =]
theorem totalPotentialEnergy_apply (PiB_str : EB → ℝ) (PiS_str : ES → ℝ)
    (PiB_ext : EB → ℝ) (PiS_ext : ES → ℝ) (PiBS : EB × ES → ℝ) (q : EB × ES) :
    totalPotentialEnergy PiB_str PiS_str PiB_ext PiS_ext PiBS q =
      (PiB_str q.1 + PiS_str q.2) - (PiB_ext q.1 + PiS_ext q.2) + PiBS q := by
  rfl

end EnergyDecomposition

section GateauxDef

variable {EB ES : Type*} [AddCommGroup EB] [Module ℝ EB] [AddCommGroup ES] [Module ℝ ES]

/-- Principle of stationary total potential energy: a beam-shell configuration `q` is stationary
with respect to a subspace `V_adm` of kinematically admissible variations if the directional
(Gâteaux / line) variation `lineDeriv ℝ Pi_tot q δq` vanishes for all `δq ∈ V_adm`. -/
def IsStationaryConfiguration (Pi_tot : EB × ES → ℝ) (V_adm : Submodule ℝ (EB × ES))
    (q : EB × ES) : Prop :=
  ∀ δq ∈ V_adm, lineDeriv ℝ Pi_tot q δq = 0

theorem isStationaryConfiguration_def (Pi_tot : EB × ES → ℝ) (V_adm : Submodule ℝ (EB × ES))
    (q : EB × ES) :
    IsStationaryConfiguration Pi_tot V_adm q ↔ ∀ δq ∈ V_adm, lineDeriv ℝ Pi_tot q δq = 0 := by
  rfl

@[simp, grind =]
theorem isStationaryConfiguration_iff (Pi_tot : EB × ES → ℝ) (V_adm : Submodule ℝ (EB × ES))
    (q : EB × ES) :
    IsStationaryConfiguration Pi_tot V_adm q ↔ ∀ δq ∈ V_adm, lineDeriv ℝ Pi_tot q δq = 0 := by
  rfl

end GateauxDef

section GateauxLocalMin

variable {EB ES : Type*} [AddCommGroup EB] [Module ℝ EB] [TopologicalSpace EB]
  [ContinuousAdd EB] [ContinuousSMul ℝ EB]
  [AddCommGroup ES] [Module ℝ ES] [TopologicalSpace ES]
  [ContinuousAdd ES] [ContinuousSMul ℝ ES]

/-- Principle of minimum total potential energy on an affine trial manifold $q_0 + V_{\mathrm{adm}}$
satisfying Dirichlet boundary conditions: any local minimizer `q ∈ q₀ + V_adm` of `Pi_tot` on the
affine subspace `{x | x - q₀ ∈ V_adm}` is a stationary configuration satisfying the weak form
`δΠ_tot(q)[δq] = 0` for all `δq ∈ V_adm`. -/
theorem isStationaryConfiguration_of_isLocalMinOn
    {Pi_tot : EB × ES → ℝ} {V_adm : Submodule ℝ (EB × ES)} {q₀ q : EB × ES}
    (hq_mem : q - q₀ ∈ V_adm)
    (hmin : IsLocalMinOn Pi_tot {x : EB × ES | x - q₀ ∈ V_adm} q) :
    IsStationaryConfiguration Pi_tot V_adm q := by
  intro δq hδq
  have hmem : ∀ t : ℝ, q + t • δq ∈ {x : EB × ES | x - q₀ ∈ V_adm} := by
    intro t
    change (q + t • δq) - q₀ ∈ V_adm
    rw [add_sub_right_comm]
    exact V_adm.add_mem hq_mem (V_adm.smul_mem t hδq)
  have hloc : IsLocalMin (fun t : ℝ => Pi_tot (q + t • δq)) 0 := by
    have hcont : Continuous (fun t : ℝ => q + t • δq) := by fun_prop
    have htend : Tendsto (fun t : ℝ => q + t • δq) (𝓝 0)
        (𝓝[{x : EB × ES | x - q₀ ∈ V_adm}] q) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hmem⟩
      simpa using hcont.tendsto 0
    filter_upwards [htend.eventually hmin] with t ht
    simpa using ht
  simpa [lineDeriv] using hloc.deriv_eq_zero

end GateauxLocalMin

section FrechetWeakForm

variable {EB ES : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES]

/-- Characterization of stationarity via the Fréchet derivative when `Pi_tot` is Fréchet
differentiable at `q`. -/
theorem isStationaryConfiguration_iff_fderiv_eq_zero {Pi_tot : EB × ES → ℝ}
    {V_adm : Submodule ℝ (EB × ES)} {q : EB × ES} (hdiff : DifferentiableAt ℝ Pi_tot q) :
    IsStationaryConfiguration Pi_tot V_adm q ↔ ∀ δq ∈ V_adm, fderiv ℝ Pi_tot q δq = 0 := by
  simp_rw [isStationaryConfiguration_iff, hdiff.lineDeriv_eq_fderiv]

/-- Fréchet derivative decomposition of the total potential energy into strain, external-work, and
beam-shell interaction variations:
$\delta \Pi_{\mathrm{tot}} = (\delta \Pi_{\mathrm{B,str}} + \delta \Pi_{\mathrm{S,str}}) -
(\delta \Pi_{\mathrm{B,ext}} + \delta \Pi_{\mathrm{S,ext}}) + \delta \Pi_{\mathrm{B\text{-}S}}$. -/
theorem hasFDerivAt_totalPotentialEnergy
    {PiB_str : EB → ℝ} {PiS_str : ES → ℝ} {PiB_ext : EB → ℝ} {PiS_ext : ES → ℝ}
    {PiBS : EB × ES → ℝ} {dPiB_str dPiB_ext : EB →L[ℝ] ℝ} {dPiS_str dPiS_ext : ES →L[ℝ] ℝ}
    {dPiBS : (EB × ES) →L[ℝ] ℝ} {q : EB × ES}
    (hB_str : HasFDerivAt PiB_str dPiB_str q.1) (hS_str : HasFDerivAt PiS_str dPiS_str q.2)
    (hB_ext : HasFDerivAt PiB_ext dPiB_ext q.1) (hS_ext : HasFDerivAt PiS_ext dPiS_ext q.2)
    (hBS : HasFDerivAt PiBS dPiBS q) :
    HasFDerivAt (totalPotentialEnergy PiB_str PiS_str PiB_ext PiS_ext PiBS)
      ((dPiB_str.comp (ContinuousLinearMap.fst ℝ EB ES) +
          dPiS_str.comp (ContinuousLinearMap.snd ℝ EB ES)) -
        (dPiB_ext.comp (ContinuousLinearMap.fst ℝ EB ES) +
          dPiS_ext.comp (ContinuousLinearMap.snd ℝ EB ES)) + dPiBS) q := by
  have hstr : HasFDerivAt (totalStrainEnergy PiB_str PiS_str)
      (dPiB_str.comp (ContinuousLinearMap.fst ℝ EB ES) +
        dPiS_str.comp (ContinuousLinearMap.snd ℝ EB ES)) q :=
    (hB_str.comp q (hasFDerivAt_fst (𝕜 := ℝ))).add (hS_str.comp q (hasFDerivAt_snd (𝕜 := ℝ)))
  have hext : HasFDerivAt (totalExternalWork PiB_ext PiS_ext)
      (dPiB_ext.comp (ContinuousLinearMap.fst ℝ EB ES) +
        dPiS_ext.comp (ContinuousLinearMap.snd ℝ EB ES)) q :=
    (hB_ext.comp q (hasFDerivAt_fst (𝕜 := ℝ))).add (hS_ext.comp q (hasFDerivAt_snd (𝕜 := ℝ)))
  exact (hstr.sub hext).add hBS

/-- Variational weak form of the quasi-static beam-shell boundary value problem: a differentiable
configuration `q` is stationary on `V_adm` if and only if
$(\delta \Pi_{\mathrm{B,str}}(q)\,\delta q_{\mathrm{B}} +
  \delta \Pi_{\mathrm{S,str}}(q)\,\delta q_{\mathrm{S}}) -
(\delta \Pi_{\mathrm{B,ext}}(q)\,\delta q_{\mathrm{B}} +
  \delta \Pi_{\mathrm{S,ext}}(q)\,\delta q_{\mathrm{S}}) +
\delta \Pi_{\mathrm{B\text{-}S}}(q)\,(\delta q_{\mathrm{B}}, \delta q_{\mathrm{S}}) = 0$
for all admissible variations $\delta q = (\delta q_{\mathrm{B}}, \delta q_{\mathrm{S}}) \in
V_{\mathrm{adm}}$. -/
theorem weak_form_totalPotentialEnergy
    {PiB_str : EB → ℝ} {PiS_str : ES → ℝ} {PiB_ext : EB → ℝ} {PiS_ext : ES → ℝ}
    {PiBS : EB × ES → ℝ} {V_adm : Submodule ℝ (EB × ES)} {q : EB × ES}
    (hB_str : DifferentiableAt ℝ PiB_str q.1) (hS_str : DifferentiableAt ℝ PiS_str q.2)
    (hB_ext : DifferentiableAt ℝ PiB_ext q.1) (hS_ext : DifferentiableAt ℝ PiS_ext q.2)
    (hBS : DifferentiableAt ℝ PiBS q) :
    IsStationaryConfiguration (totalPotentialEnergy PiB_str PiS_str PiB_ext PiS_ext PiBS) V_adm q ↔
      ∀ δq ∈ V_adm,
        (fderiv ℝ PiB_str q.1 δq.1 + fderiv ℝ PiS_str q.2 δq.2) -
          (fderiv ℝ PiB_ext q.1 δq.1 + fderiv ℝ PiS_ext q.2 δq.2) +
          fderiv ℝ PiBS q δq = 0 := by
  have htot := hasFDerivAt_totalPotentialEnergy hB_str.hasFDerivAt hS_str.hasFDerivAt
    hB_ext.hasFDerivAt hS_ext.hasFDerivAt hBS.hasFDerivAt
  rw [isStationaryConfiguration_iff_fderiv_eq_zero htot.differentiableAt, htot.fderiv]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

end FrechetWeakForm

/-- $C^2(\mathbb{R}, \mathbb{R}^3) \times C^1(\mathbb{R}, \mathbb{R})$ beam configuration space. -/
@[ext]
structure BeamConfigurationSpace where
  /-- Deformed beam centerline curve $r_{\mathrm{B}} \in C^2(\mathbb{R}, \mathbb{R}^3)$. -/
  centerline : ℝ → Vec3
  /-- Bernoulli–Euler scalar torsional twist field $\varphi \in C^1(\mathbb{R}, \mathbb{R})$. -/
  twist : ℝ → ℝ
  /-- Twice continuous differentiability of the beam centerline. -/
  contDiff_centerline : ContDiff ℝ 2 centerline
  /-- Continuous differentiability of the torsional twist field. -/
  contDiff_twist : ContDiff ℝ 1 twist

instance instZeroBeam : Zero BeamConfigurationSpace := ⟨⟨0, 0, contDiff_const, contDiff_const⟩⟩
instance instAddBeam : Add BeamConfigurationSpace :=
  ⟨fun x y => ⟨x.1 + y.1, x.2 + y.2, x.3.add y.3, x.4.add y.4⟩⟩
instance instNegBeam : Neg BeamConfigurationSpace := ⟨fun x => ⟨-x.1, -x.2, x.3.neg, x.4.neg⟩⟩
instance instSubBeam : Sub BeamConfigurationSpace :=
  ⟨fun x y => ⟨x.1 - y.1, x.2 - y.2, x.3.sub y.3, x.4.sub y.4⟩⟩
instance instSMulRealBeam : SMul ℝ BeamConfigurationSpace :=
  ⟨fun c x => ⟨c • x.1, c • x.2, x.3.const_smul c, x.4.const_smul c⟩⟩

instance instAddCommGroupBeam : AddCommGroup BeamConfigurationSpace where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := BeamConfigurationSpace.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := BeamConfigurationSpace.ext (zero_add _) (zero_add _)
  add_zero _ := BeamConfigurationSpace.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := BeamConfigurationSpace.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := BeamConfigurationSpace.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := BeamConfigurationSpace.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instModuleRealBeam : Module ℝ BeamConfigurationSpace where
  one_smul _ := BeamConfigurationSpace.ext (one_smul ℝ _) (one_smul ℝ _)
  smul_zero _ := BeamConfigurationSpace.ext (smul_zero _) (smul_zero _)
  mul_smul _ _ _ := BeamConfigurationSpace.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_add _ _ _ := BeamConfigurationSpace.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := BeamConfigurationSpace.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := BeamConfigurationSpace.ext (zero_smul ℝ _) (zero_smul ℝ _)

section
variable (c : ℝ) (x y : BeamConfigurationSpace)
@[simp, grind =] theorem centerline_zero : (0 : BeamConfigurationSpace).centerline = 0 := rfl
@[simp, grind =] theorem twist_zero : (0 : BeamConfigurationSpace).twist = 0 := rfl
@[simp, grind =] theorem centerline_add : (x + y).centerline = x.centerline + y.centerline := rfl
@[simp, grind =] theorem twist_add : (x + y).twist = x.twist + y.twist := rfl
@[simp, grind =] theorem centerline_neg : (-x).centerline = -x.centerline := rfl
@[simp, grind =] theorem twist_neg : (-x).twist = -x.twist := rfl
@[simp, grind =] theorem centerline_sub : (x - y).centerline = x.centerline - y.centerline := rfl
@[simp, grind =] theorem twist_sub : (x - y).twist = x.twist - y.twist := rfl
@[simp, grind =] theorem centerline_smul : (c • x).centerline = c • x.centerline := rfl
@[simp, grind =] theorem twist_smul : (c • x).twist = c • x.twist := rfl
end

private def beamToProd : BeamConfigurationSpace →ₗ[ℝ] (ℝ → Vec3) × (ℝ → ℝ) :=
  ⟨⟨fun x => (x.1, x.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
instance instTopologicalSpaceBeam : TopologicalSpace BeamConfigurationSpace :=
  TopologicalSpace.induced (fun x : BeamConfigurationSpace => (x.centerline, x.twist))
    inferInstance
instance instContinuousAddBeam : ContinuousAdd BeamConfigurationSpace :=
  ContinuousAdd.induced beamToProd
instance instContinuousSMulRealBeam : ContinuousSMul ℝ BeamConfigurationSpace :=
  continuousSMul_induced beamToProd.toMulActionHom

/-- $C^2(\mathbb{R}^2, \mathbb{R}^3)$ Kirchhoff–Love shell midsurface configuration space. -/
@[ext]
structure ShellConfigurationSpace where
  /-- Deformed shell midsurface $r_{\mathrm{S}} \in C^2(\mathbb{R}^2, \mathbb{R}^3)$. -/
  midsurface : Vec2 → Vec3
  /-- Twice continuous differentiability of the shell midsurface. -/
  contDiff_midsurface : ContDiff ℝ 2 midsurface

instance instZeroShell : Zero ShellConfigurationSpace := ⟨⟨0, contDiff_const⟩⟩
instance instAddShell : Add ShellConfigurationSpace := ⟨fun x y => ⟨x.1 + y.1, x.2.add y.2⟩⟩
instance instNegShell : Neg ShellConfigurationSpace := ⟨fun x => ⟨-x.1, x.2.neg⟩⟩
instance instSubShell : Sub ShellConfigurationSpace := ⟨fun x y => ⟨x.1 - y.1, x.2.sub y.2⟩⟩
instance instSMulRealShell : SMul ℝ ShellConfigurationSpace :=
  ⟨fun c x => ⟨c • x.1, x.2.const_smul c⟩⟩

instance instAddCommGroupShell : AddCommGroup ShellConfigurationSpace where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := ShellConfigurationSpace.ext (add_assoc _ _ _)
  zero_add _ := ShellConfigurationSpace.ext (zero_add _)
  add_zero _ := ShellConfigurationSpace.ext (add_zero _)
  neg_add_cancel _ := ShellConfigurationSpace.ext (neg_add_cancel _)
  add_comm _ _ := ShellConfigurationSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ShellConfigurationSpace.ext (sub_eq_add_neg _ _)

instance instModuleRealShell : Module ℝ ShellConfigurationSpace where
  one_smul _ := ShellConfigurationSpace.ext (one_smul ℝ _)
  mul_smul _ _ _ := ShellConfigurationSpace.ext (mul_smul _ _ _)
  smul_zero _ := ShellConfigurationSpace.ext (smul_zero _)
  smul_add _ _ _ := ShellConfigurationSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := ShellConfigurationSpace.ext (add_smul _ _ _)
  zero_smul _ := ShellConfigurationSpace.ext (zero_smul ℝ _)

section
variable (c : ℝ) (x y : ShellConfigurationSpace)
@[simp, grind =] theorem midsurface_zero : (0 : ShellConfigurationSpace).midsurface = 0 := rfl
@[simp, grind =] theorem midsurface_add : (x + y).midsurface = x.midsurface + y.midsurface := rfl
@[simp, grind =] theorem midsurface_neg : (-x).midsurface = -x.midsurface := rfl
@[simp, grind =] theorem midsurface_sub : (x - y).midsurface = x.midsurface - y.midsurface := rfl
@[simp, grind =] theorem midsurface_smul : (c • x).midsurface = c • x.midsurface := rfl
end

private def shellToFun : ShellConfigurationSpace →ₗ[ℝ] (Vec2 → Vec3) :=
  ⟨⟨fun x => x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
instance instTopologicalSpaceShell : TopologicalSpace ShellConfigurationSpace :=
  TopologicalSpace.induced ShellConfigurationSpace.midsurface inferInstance
instance instContinuousAddShell : ContinuousAdd ShellConfigurationSpace :=
  ContinuousAdd.induced shellToFun
instance instContinuousSMulRealShell : ContinuousSMul ℝ ShellConfigurationSpace :=
  continuousSMul_induced shellToFun.toMulActionHom

/-- Stationarity on `BeamConfigurationSpace × ShellConfigurationSpace`. -/
theorem beamShellFunctionSpace_stationary_witness
    (xB0 : BeamConfigurationSpace) (xS0 : ShellConfigurationSpace) (s₀ : ℝ) (ξ₀ : Vec2) :
    IsStationaryConfiguration (totalPotentialEnergy
      (fun xB : BeamConfigurationSpace =>
        ‖xB.centerline s₀ - xB0.centerline s₀‖ ^ (2 : ℕ) +
          (xB.twist s₀ - xB0.twist s₀) ^ (2 : ℕ))
      (fun xS : ShellConfigurationSpace => ‖xS.midsurface ξ₀ - xS0.midsurface ξ₀‖ ^ (2 : ℕ))
      (fun _ : BeamConfigurationSpace => 0) (fun _ : ShellConfigurationSpace => 0)
      (fun _ : BeamConfigurationSpace × ShellConfigurationSpace => 0)) ⊤ (xB0, xS0) := by
  refine isStationaryConfiguration_of_isLocalMinOn (q₀ := (xB0, xS0)) Submodule.mem_top
    (Filter.Eventually.of_forall fun q => ?_)
  simp only [totalPotentialEnergy_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, sub_zero]
  positivity

private theorem cdLp3 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {f₀ f₁ f₂ : H → ℝ}
    (h₀ : ContDiff ℝ 2 f₀) (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) :
    ContDiff ℝ 2 fun x => WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] := contDiff_piLp' 2 <| by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
  exact ⟨h₀, h₁, h₂⟩

/-- Non-degenerate curved twisted beam and shell witness at `(1, (1, 1))`. -/
theorem curvedBeamShell_stationary_witness :
    let r_B : ℝ → Vec3 := fun ξ => WithLp.toLp 2 ![ξ, ξ ^ 2 / 2, 3 + ξ / 2]
    let φ : ℝ → ℝ := fun ξ => ξ
    let r_S : Vec2 → Vec3 := fun θ => WithLp.toLp 2 ![2 * θ 0, θ 1, -(θ 0 ^ 2 + θ 1 ^ 2) / 2]
    let s₀ : ℝ := 1; let ξ₀ : Vec2 := WithLp.toLp 2 ![1, 1]
    ContDiff ℝ 2 r_B ∧ ContDiff ℝ 1 φ ∧ ContDiff ℝ 2 r_S ∧
      ∃ xB0 : BeamConfigurationSpace, ∃ xS0 : ShellConfigurationSpace,
        xB0.centerline = r_B ∧ xB0.twist = φ ∧ xS0.midsurface = r_S ∧
        xB0.centerline s₀ ≠ 0 ∧ xB0.twist s₀ ≠ 0 ∧ xS0.midsurface ξ₀ ≠ 0 ∧
        IsStationaryConfiguration (totalPotentialEnergy
          (fun xB : BeamConfigurationSpace =>
            ‖xB.centerline s₀ - xB0.centerline s₀‖ ^ (2 : ℕ) +
              (xB.twist s₀ - xB0.twist s₀) ^ (2 : ℕ))
          (fun xS : ShellConfigurationSpace => ‖xS.midsurface ξ₀ - xS0.midsurface ξ₀‖ ^ (2 : ℕ))
          (fun _ : BeamConfigurationSpace => 0) (fun _ : ShellConfigurationSpace => 0)
          (fun _ : BeamConfigurationSpace × ShellConfigurationSpace => 0)) ⊤ (xB0, xS0) := by
  intro r_B φ r_S s₀ ξ₀
  let P : Fin 2 → Vec2 →L[ℝ] ℝ := EuclideanSpace.proj
  have hrB : ContDiff ℝ 2 r_B := cdLp3 contDiff_id ((contDiff_id.pow 2).div_const 2)
    (contDiff_const.add (contDiff_id.div_const 2))
  have hrS : ContDiff ℝ 2 r_S := cdLp3 (contDiff_const.mul (P 0).contDiff) (P 1).contDiff
    ((((P 0).contDiff.pow 2).add ((P 1).contDiff.pow 2)).neg.div_const 2)
  exact ⟨hrB, contDiff_id, hrS, ⟨r_B, φ, hrB, contDiff_id⟩, ⟨r_S, hrS⟩, rfl, rfl, rfl,
    fun h0 => one_ne_zero (congrArg (fun v : Vec3 => v 0) h0), one_ne_zero,
    fun h0 => one_ne_zero (congrArg (fun v : Vec3 => v 1) h0),
    beamShellFunctionSpace_stationary_witness ⟨r_B, φ, hrB, contDiff_id⟩ ⟨r_S, hrS⟩ s₀ ξ₀⟩

/-- Concrete instantiation of stationarity on the full topological vector spaces of unrestricted
beam centerline curves `ℝ → Vec3` and shell midsurfaces `Vec2 → Vec3`. -/
theorem beamShellUnrestrictedMap_stationary_witness
    (xB0 : ℝ → Vec3) (xS0 : Vec2 → Vec3) (s₀ : ℝ) (ξ₀ : Vec2) :
    IsStationaryConfiguration
      (totalPotentialEnergy
        (fun xB : ℝ → Vec3 => ‖xB s₀ - xB0 s₀‖ ^ (2 : ℕ))
        (fun xS : Vec2 → Vec3 => ‖xS ξ₀ - xS0 ξ₀‖ ^ (2 : ℕ))
        (fun _ : ℝ → Vec3 => 0)
        (fun _ : Vec2 → Vec3 => 0)
        (fun _ : (ℝ → Vec3) × (Vec2 → Vec3) => 0))
      ⊤ (xB0, xS0) := by
  have hzero : ((xB0, xS0) : (ℝ → Vec3) × (Vec2 → Vec3)) - (xB0, xS0) ∈
      (⊤ : Submodule ℝ ((ℝ → Vec3) × (Vec2 → Vec3))) := by simp
  refine isStationaryConfiguration_of_isLocalMinOn hzero (Filter.Eventually.of_forall fun q => ?_)
  simp only [totalPotentialEnergy_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, sub_zero]
  positivity

end Papers.arxiv_2602_24076

end
