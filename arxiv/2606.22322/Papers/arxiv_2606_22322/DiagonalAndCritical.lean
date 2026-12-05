/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22322.Hamiltonian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Diagonal Canonical Coordinates, Critical Energies, and Flow Diagnostics

This module formalizes Sections 5, 6, 7, and 8 of Escobar Ruiz, Gómez Quintanar, Jiménez-Lara,
and Llibre (`arXiv:2606.22322v2`):

1. **Diagonal canonical transformation (Section 5)**: the $\pi / 4$ orthogonal rotation
   $(u, v, P_u, P_v) = ((X + Y)/\sqrt{2}, (X - Y)/\sqrt{2}, (P_X + P_Y)/\sqrt{2},
   (P_X - P_Y)/\sqrt{2})$, its symplecticity, and the rotated Hamiltonian
   $$\mathcal{H}(u, v, P_u, P_v) = \frac{1}{2}(P_u^2 + P_v^2) + u^2 + v^2
     + \frac{4\gamma(u^2 + v^2)}{(u^2 - v^2)^2} + \frac{\kappa}{4}(u^2 - v^2)^2.$$
2. **Critical energies and stationary points (Section 6)**: symmetry reduction $X^2 = Y^2$
   for $\gamma > 0$, the reduced diagonal cubic $f(z) = \kappa z^3 + 2 z^2 - 8\gamma$ with
   derivative $f'(z) = z(3\kappa z + 4)$ and positive critical maximum $z_* = -4/(3\kappa) =
   4/(3|\kappa|)$ for $\kappa < 0$, global 4-minima characterization and compactness for
   $\kappa > 0$, threshold $\kappa_{\mathrm{th}} = -2/(3\sqrt{3\gamma})$ with local minima at
   $z_m$, 2D nondegenerate saddle points at $z_s$, well trapping below $E_c$, escape channels
   above $E_c$ for $\kappa < 0$, and the free-barrier Contopoulos limit $\gamma = 0$.
3. **Diagonal flow, Poincaré section, and Benettin telescoping (Sections 7–8)**: partial
   derivatives $\partial_u V, \partial_v V$, Hamiltonian vector field in diagonal coordinates,
   admissible Poincaré section lifts on $v = 0, P_v \ge 0$, compactness of $\mathcal{D}_E$, and
   the finite-time Benettin renormalization telescoping identity, all proved under standard Lean
   axioms.

## Main declarations

* `Papers.arxiv_2606_22322.diagRotation`, `diagRotationInv`, `symplecticForm_diagRotation`:
  canonical $\pi/4$ rotation and symplecticity.
* `Papers.arxiv_2606_22322.diagPotential`, `diagHamiltonian`, `diagHamiltonian_diagRotation`:
  effective potential and Hamiltonian in diagonal coordinates.
* `Papers.arxiv_2606_22322.symplecticForm_hamiltonianVectorField_diagHamiltonian`: diagonal
  Hamiltonian vector field.
* `Papers.arxiv_2606_22322.sectionAdmissibleSet`, `sectionLift`, `diagHamiltonian_sectionLift`,
  `sectionLift_momY_pos`, `sectionLift_momY_eq_zero_iff`, `isCompact_sectionAdmissibleSet`:
  admissible domain $\mathcal{D}_E$, compactness, and Poincaré-section lift on $v = 0, P_v \ge 0$.
* `Papers.arxiv_2606_22322.benettin_lyapunov_telescoping`: Benettin telescoping identity.
* `Papers.arxiv_2606_22322.stationary_sq_eq`, `diagCubic`, `hasDerivAt_diagCubic`: symmetry
  reduction $X^2 = Y^2$, reduced cubic $f(z) = \kappa z^3 + 2 z^2 - 8\gamma$, and
  $f'(z) = z(3\kappa z + 4)$.
* `Papers.arxiv_2606_22322.diagCubic_existsUnique_pos`, `ttwHamiltonian_ge_min_of_pos`,
  `ttwHamiltonian_eq_min_iff_of_pos`, `diagPotential_eq_min_iff_of_pos`,
  `isCompact_sublevel_of_pos`, `isCompact_energySurface_of_pos`: unique root, global 4-minima,
  and compactness for $\gamma > 0, \kappa > 0$.
* `Papers.arxiv_2606_22322.kappaThreshold`, `diagCubic_critPoint_max_of_neg`,
  `diagCubic_no_pos_root_of_lt_threshold`, `diagCubic_threshold_double_root`,
  `diagCubic_two_pos_roots_of_between`, `diagCubic_two_pos_roots_iff_of_neg`,
  `diagPotential_localMin_at_zm`, `diagPotential_saddle_at_zs`, `well_trapped_below_escape`,
  `unbounded_diag_channel_above_escape`: critical point $z_* = -4/(3\kappa)$, threshold
  $\kappa_{\mathrm{th}}$, 2D minima and saddles, trapping below $E_c$, and escape above $E_c$.
* `Papers.arxiv_2606_22322.diagPotential_zero_gamma_crit_iff`,
  `isCompact_sublevel_zero_gamma_of_pos`, `diagPotential_zero_gamma_saddle_crit_iff`,
  `well_trapped_zero_gamma_below_escape`, `unbounded_diag_channel_zero_gamma_above_escape`:
  free-barrier ($\gamma = 0$) stationary-point, compactness, trapping, and escape classification.

## Source correspondence

* Diagonal rotation: `main_JBC_.tex`, Sec. 5 (`\label{eq:Huv}`,
  lines 954–996).
* Critical energies: `main_JBC_.tex`, Sec. 6 (`\label{efpot}`, lines 998–1192;
  `v2` explicit $f(z), f'(z)$ at lines 1104–1115).
* Flow & Lyapunov diagnostics: `main_JBC_.tex`, Secs. 7–8
  (`\label{eq:Huv_RK}`, lines 1194–1492).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap
open scoped InnerProductSpace

/-! ### Section 5: Diagonal canonical rotation and Hamiltonian -/

private lemma sqrt2_props : Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 2 ≠ 0 :=
  ⟨Real.sq_sqrt (by norm_num), Real.sqrt_ne_zero'.mpr (by norm_num)⟩

/-- Orthogonal $\pi/4$ canonical rotation $(X, Y, P_X, P_Y) \mapsto (u, v, P_u, P_v)$ with
$u = (X + Y)/\sqrt{2}$, $v = (X - Y)/\sqrt{2}$, $P_u = (P_X + P_Y)/\sqrt{2}$, and
$P_v = (P_X - P_Y)/\sqrt{2}$. -/
def diagRotation (z : PhaseSpace) : PhaseSpace :=
  mkPhase ((posX z + posY z) / Real.sqrt 2) ((posX z - posY z) / Real.sqrt 2)
    ((momX z + momY z) / Real.sqrt 2) ((momX z - momY z) / Real.sqrt 2)

@[simp] lemma posX_diagRotation (z : PhaseSpace) :
    posX (diagRotation z) = (posX z + posY z) / Real.sqrt 2 := posX_mkPhase ..

@[simp] lemma posY_diagRotation (z : PhaseSpace) :
    posY (diagRotation z) = (posX z - posY z) / Real.sqrt 2 := posY_mkPhase ..

@[simp] lemma momX_diagRotation (z : PhaseSpace) :
    momX (diagRotation z) = (momX z + momY z) / Real.sqrt 2 := momX_mkPhase ..

@[simp] lemma momY_diagRotation (z : PhaseSpace) :
    momY (diagRotation z) = (momX z - momY z) / Real.sqrt 2 := momY_mkPhase ..

/-- Inverse canonical rotation $(u, v, P_u, P_v) \mapsto (X, Y, P_X, P_Y)$ with
$X = (u + v)/\sqrt{2}$, $Y = (u - v)/\sqrt{2}$, $P_X = (P_u + P_v)/\sqrt{2}$, and
$P_Y = (P_u - P_v)/\sqrt{2}$. -/
def diagRotationInv (w : PhaseSpace) : PhaseSpace :=
  mkPhase ((posX w + posY w) / Real.sqrt 2) ((posX w - posY w) / Real.sqrt 2)
    ((momX w + momY w) / Real.sqrt 2) ((momX w - momY w) / Real.sqrt 2)

@[simp] lemma diagRotationInv_diagRotation (z : PhaseSpace) :
    diagRotationInv (diagRotation z) = z := by
  obtain ⟨h2, hne⟩ := sqrt2_props
  apply phaseSpace_ext <;>
    simp only [diagRotationInv, diagRotation, posX_mkPhase, posY_mkPhase, momX_mkPhase,
      momY_mkPhase] <;>
    · field_simp [hne]; rw [h2]; ring

@[simp] lemma diagRotation_diagRotationInv (w : PhaseSpace) :
    diagRotation (diagRotationInv w) = w := diagRotationInv_diagRotation w

/-- `diagRotation` preserves the canonical symplectic form $\omega_0$. -/
theorem symplecticForm_diagRotation (z₁ z₂ : PhaseSpace) :
    symplecticForm (diagRotation z₁) (diagRotation z₂) = symplecticForm z₁ z₂ := by
  obtain ⟨h2, hne⟩ := sqrt2_props
  simp only [diagRotation, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
    symplecticForm_apply_coords]
  field_simp [hne]; rw [h2]; ring

/-- `diagRotationInv` preserves the canonical symplectic form $\omega_0$. -/
theorem symplecticForm_diagRotationInv (w₁ w₂ : PhaseSpace) :
    symplecticForm (diagRotationInv w₁) (diagRotationInv w₂) = symplecticForm w₁ w₂ :=
  symplecticForm_diagRotation w₁ w₂

private lemma posX_add (z₁ z₂ : PhaseSpace) : posX (z₁ + z₂) = posX z₁ + posX z₂ := rfl
private lemma posY_add (z₁ z₂ : PhaseSpace) : posY (z₁ + z₂) = posY z₁ + posY z₂ := rfl
private lemma momX_add (z₁ z₂ : PhaseSpace) : momX (z₁ + z₂) = momX z₁ + momX z₂ := rfl
private lemma momY_add (z₁ z₂ : PhaseSpace) : momY (z₁ + z₂) = momY z₁ + momY z₂ := rfl
private lemma posX_smul (r : ℝ) (z : PhaseSpace) : posX (r • z) = r * posX z := rfl
private lemma posY_smul (r : ℝ) (z : PhaseSpace) : posY (r • z) = r * posY z := rfl
private lemma momX_smul (r : ℝ) (z : PhaseSpace) : momX (r • z) = r * momX z := rfl
private lemma momY_smul (r : ℝ) (z : PhaseSpace) : momY (r • z) = r * momY z := rfl

private def diagRotationLM : PhaseSpace →ₗ[ℝ] PhaseSpace where
  toFun := diagRotation
  map_add' z₁ z₂ := by
    apply phaseSpace_ext <;>
      simp only [posX_diagRotation, posY_diagRotation, momX_diagRotation, momY_diagRotation,
        posX_add, posY_add, momX_add, momY_add] <;> ring
  map_smul' r z := by
    apply phaseSpace_ext <;>
      simp only [posX_diagRotation, posY_diagRotation, momX_diagRotation, momY_diagRotation,
        posX_smul, posY_smul, momX_smul, momY_smul, RingHom.id_apply] <;> ring

/-- `diagRotation` is continuous on `PhaseSpace`. -/
lemma continuous_diagRotation : Continuous diagRotation :=
  diagRotationLM.continuous_of_finiteDimensional

/-- `diagRotationInv` is continuous on `PhaseSpace`. -/
lemma continuous_diagRotationInv : Continuous diagRotationInv := continuous_diagRotation

/-- Effective potential in rotated diagonal coordinates $(u, v)$:
$$V(u, v) = u^2 + v^2 + \frac{4\gamma(u^2 + v^2)}{(u^2 - v^2)^2} + \frac{\kappa}{4}(u^2 - v^2)^2.$$
-/
def diagPotential (γ κ u v : ℝ) : ℝ :=
  u ^ 2 + v ^ 2 + 4 * γ * (u ^ 2 + v ^ 2) / (u ^ 2 - v ^ 2) ^ 2 + κ / 4 * (u ^ 2 - v ^ 2) ^ 2

lemma diagPotential_def (γ κ u v : ℝ) : diagPotential γ κ u v =
    u ^ 2 + v ^ 2 + 4 * γ * (u ^ 2 + v ^ 2) / (u ^ 2 - v ^ 2) ^ 2 + κ / 4 * (u ^ 2 - v ^ 2) ^ 2 :=
  rfl

lemma diagPotential_symm (γ κ u v : ℝ) :
    diagPotential γ κ u v = diagPotential γ κ v u := by
  simp only [diagPotential_def]
  have hsub : (v ^ 2 - u ^ 2) ^ 2 = (u ^ 2 - v ^ 2) ^ 2 := by ring
  rw [hsub]; ring

/-- Dimensionless deformed TTW Hamiltonian in diagonal coordinates $(u, v, P_u, P_v)$. -/
def diagHamiltonian (γ κ : ℝ) (w : PhaseSpace) : ℝ :=
  (momX w ^ 2 + momY w ^ 2) / 2 + diagPotential γ κ (posX w) (posY w)

lemma diagHamiltonian_def (γ κ : ℝ) (w : PhaseSpace) : diagHamiltonian γ κ w =
    (momX w ^ 2 + momY w ^ 2) / 2 + diagPotential γ κ (posX w) (posY w) := rfl

lemma diagRotation_pos_sq_sub (z : PhaseSpace) :
    posX (diagRotation z) ^ 2 - posY (diagRotation z) ^ 2 = 2 * posX z * posY z := by
  obtain ⟨h2, hne⟩ := sqrt2_props
  simp only [diagRotation, posX_mkPhase, posY_mkPhase]; field_simp [hne]; rw [h2]; ring

lemma diagRotation_pos_sq_add (z : PhaseSpace) :
    posX (diagRotation z) ^ 2 + posY (diagRotation z) ^ 2 = posX z ^ 2 + posY z ^ 2 := by
  obtain ⟨h2, hne⟩ := sqrt2_props
  simp only [diagRotation, posX_mkPhase, posY_mkPhase]; field_simp [hne]; rw [h2]; ring

lemma diagRotation_mom_sq_add (z : PhaseSpace) :
    momX (diagRotation z) ^ 2 + momY (diagRotation z) ^ 2 = momX z ^ 2 + momY z ^ 2 := by
  obtain ⟨h2, hne⟩ := sqrt2_props
  simp only [diagRotation, momX_mkPhase, momY_mkPhase]; field_simp [hne]; rw [h2]; ring

/-- Pulling back `diagHamiltonian` along `diagRotation` reproduces `ttwHamiltonian` on
`barrierFreeDomain`. -/
theorem diagHamiltonian_diagRotation (γ κ : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    diagHamiltonian γ κ (diagRotation z) = ttwHamiltonian γ κ z := by
  simp only [diagHamiltonian_def, diagPotential_def, ttwHamiltonian_def,
    diagRotation_pos_sq_sub, diagRotation_pos_sq_add, diagRotation_mom_sq_add]
  field_simp [hz.1, hz.2]; ring

/-- Away from the singular diagonals $u^2 = v^2$, `diagHamiltonian` agrees with
`ttwHamiltonian` composed with `diagRotationInv`. -/
theorem diagHamiltonian_eq_ttwHamiltonian_diagRotationInv (γ κ : ℝ) {w : PhaseSpace}
    (hw : posX w ^ 2 ≠ posY w ^ 2) :
    diagHamiltonian γ κ w = ttwHamiltonian γ κ (diagRotationInv w) := by
  have hbf : diagRotationInv w ∈ barrierFreeDomain := by
    simp only [mem_barrierFreeDomain, diagRotationInv, posX_mkPhase, posY_mkPhase, ne_eq,
      div_eq_zero_iff, sqrt2_props.2, or_false]
    refine ⟨fun h ↦ hw ?_, fun h ↦ hw ?_⟩
    · linear_combination (posX w - posY w) * h
    · linear_combination (posX w + posY w) * h
  conv_lhs => rw [← diagRotation_diagRotationInv w]
  exact diagHamiltonian_diagRotation γ κ hbf

/-! ### Section 7.1–7.3: Diagonal flow, Poincaré section, and Benettin telescoping -/

private lemma hasDerivAt_sq_real (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
  · ext t; simp [sq]
  · dsimp [id]; ring

private lemma hasDerivAt_inv_real {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t⁻¹) (-1 / x ^ 2) x := by
  convert hasDerivAt_inv hx using 1; ring

/-- Partial derivative $\partial_u V(u, v)$ for $u^2 \neq v^2$. -/
theorem hasDerivAt_diagPotential_fst (γ κ u v : ℝ) (huv : u ^ 2 ≠ v ^ 2) :
    HasDerivAt (fun t ↦ diagPotential γ κ t v)
      (2 * u - 8 * γ * u * (u ^ 2 + 3 * v ^ 2) / (u ^ 2 - v ^ 2) ^ 3 +
        κ * u * (u ^ 2 - v ^ 2)) u := by
  have hsub : u ^ 2 - v ^ 2 ≠ 0 := sub_ne_zero.mpr huv
  have hd_u2 := hasDerivAt_sq_real u
  have hd_add : HasDerivAt (fun t : ℝ ↦ t ^ 2 + v ^ 2) (2 * u) u := hd_u2.add_const (v ^ 2)
  have hd_sub : HasDerivAt (fun t : ℝ ↦ t ^ 2 - v ^ 2) (2 * u) u := hd_u2.sub_const (v ^ 2)
  have hd_sub2 :
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 - v ^ 2) ^ 2) (2 * (u ^ 2 - v ^ 2) ^ 1 * (2 * u)) u :=
    hd_sub.pow 2
  have hd_quot := (hd_add.const_mul (4 * γ)).mul (hd_sub2.inv (pow_ne_zero 2 hsub))
  have heq : (fun t ↦ diagPotential γ κ t v) = ((fun t : ℝ ↦ t ^ 2 + v ^ 2) +
        (fun y : ℝ ↦ 4 * γ * (y ^ 2 + v ^ 2)) * (fun t : ℝ ↦ (t ^ 2 - v ^ 2) ^ 2)⁻¹) +
        fun y : ℝ ↦ κ / 4 * (y ^ 2 - v ^ 2) ^ 2 := by
    ext t; simp [diagPotential_def, div_eq_mul_inv]
  rw [heq]
  refine (HasDerivAt.add (HasDerivAt.add hd_add hd_quot) (hd_sub2.const_mul (κ / 4))).congr_deriv ?_
  have hinv_u : ((fun t : ℝ ↦ (t ^ 2 - v ^ 2) ^ 2)⁻¹) u = ((u ^ 2 - v ^ 2) ^ 2)⁻¹ := rfl
  rw [hinv_u]; field_simp [hsub]; ring

/-- Partial derivative $\partial_v V(u, v)$ for $u^2 \neq v^2$. -/
theorem hasDerivAt_diagPotential_snd (γ κ u v : ℝ) (huv : u ^ 2 ≠ v ^ 2) :
    HasDerivAt (fun t ↦ diagPotential γ κ u t)
      (2 * v + 8 * γ * v * (3 * u ^ 2 + v ^ 2) / (u ^ 2 - v ^ 2) ^ 3 -
        κ * v * (u ^ 2 - v ^ 2)) v := by
  have hsym : (fun t ↦ diagPotential γ κ u t) = fun t ↦ diagPotential γ κ t u := by
    ext t; simp only [diagPotential_def]; ring_nf
  rw [hsym]
  convert hasDerivAt_diagPotential_fst γ κ v u huv.symm using 1
  have hsub : u ^ 2 - v ^ 2 ≠ 0 := sub_ne_zero.mpr huv
  have hsub' : v ^ 2 - u ^ 2 ≠ 0 := sub_ne_zero.mpr huv.symm
  field_simp [hsub, hsub']; ring

private def projPosU : PhaseSpace →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2)).comp (fst ℝ _ _)
private def projPosV : PhaseSpace →L[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).comp (fst ℝ _ _)
private def projMomU : PhaseSpace →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2)).comp (snd ℝ _ _)
private def projMomV : PhaseSpace →L[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).comp (snd ℝ _ _)

/-- Explicit Hamiltonian vector field of `diagHamiltonian γ κ` for $u^2 \neq v^2$:
$\dot{u} = P_u$, $\dot{v} = P_v$, $\dot{P}_u = -\partial_u V$, $\dot{P}_v = -\partial_v V$. -/
theorem symplecticForm_hamiltonianVectorField_diagHamiltonian (γ κ : ℝ) {w : PhaseSpace}
    (hw : posX w ^ 2 ≠ posY w ^ 2) :
    symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) w = mkPhase (momX w) (momY w)
        (-(2 * posX w - 8 * γ * posX w * (posX w ^ 2 + 3 * posY w ^ 2) /
            (posX w ^ 2 - posY w ^ 2) ^ 3 + κ * posX w * (posX w ^ 2 - posY w ^ 2)))
        (-(2 * posY w + 8 * γ * posY w * (3 * posX w ^ 2 + posY w ^ 2) /
            (posX w ^ 2 - posY w ^ 2) ^ 3 - κ * posY w * (posX w ^ 2 - posY w ^ 2))) := by
  have hsub : posX w ^ 2 - posY w ^ 2 ≠ 0 := sub_ne_zero.mpr hw
  have hden : (posX w ^ 2 - posY w ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  have hdU : HasFDerivAt posX projPosU w := projPosU.hasFDerivAt
  have hdV : HasFDerivAt posY projPosV w := projPosV.hasFDerivAt
  have hdPu : HasFDerivAt momX projMomU w := projMomU.hasFDerivAt
  have hdPv : HasFDerivAt momY projMomV w := projMomV.hasFDerivAt
  have hkin := ((hdPu.pow 2).add (hdPv.pow 2)).mul_const (2 : ℝ)⁻¹
  have hsum := (hdU.pow 2).add (hdV.pow 2)
  have hdiff2 := ((hdU.pow 2).sub (hdV.pow 2)).pow 2
  have hquot := (hsum.const_mul (4 * γ)).mul ((hasDerivAt_inv_real hden).comp_hasFDerivAt w hdiff2)
  have hquart := hdiff2.const_mul (κ / 4)
  have hH : HasFDerivAt (diagHamiltonian γ κ)
      ((innerSL ℝ (!₂[
          2 * posX w - 8 * γ * posX w * (posX w ^ 2 + 3 * posY w ^ 2) /
            (posX w ^ 2 - posY w ^ 2) ^ 3 + κ * posX w * (posX w ^ 2 - posY w ^ 2),
          2 * posY w + 8 * γ * posY w * (3 * posX w ^ 2 + posY w ^ 2) /
            (posX w ^ 2 - posY w ^ 2) ^ 3 - κ * posY w * (posX w ^ 2 - posY w ^ 2)] :
          EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[momX w, momY w] : EuclideanSpace ℝ (Fin 2)))) w := by
    have heq : diagHamiltonian γ κ = fun ξ ↦
        ((momX ξ ^ 2 + momY ξ ^ 2) * (2 : ℝ)⁻¹ + (posX ξ ^ 2 + posY ξ ^ 2) +
          4 * γ * (posX ξ ^ 2 + posY ξ ^ 2) * ((posX ξ ^ 2 - posY ξ ^ 2) ^ 2)⁻¹) +
          κ / 4 * (posX ξ ^ 2 - posY ξ ^ 2) ^ 2 := by
      ext ξ; simp [diagHamiltonian_def, diagPotential_def, div_eq_mul_inv]; ring
    rw [heq]
    refine (((hkin.add hsum).add hquot).add hquart).congr_fderiv ?_
    refine ContinuousLinearMap.prod_ext ?_ ?_ <;> ext ξ <;>
      simp only [add_apply, sub_apply, smul_apply, comp_apply, coprod_apply, projPosU, projPosV,
        projMomU, projMomV, EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
        Nat.add_one_sub_one, pow_one, Function.comp_apply, Pi.add_apply, Pi.sub_apply,
        WithLp.ofLp_zero, Pi.zero_apply]
    · field_simp [hsub]; ring
    · ring
  have hvf : symplecticForm.hamiltonianVectorField =
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField := rfl
  rw [hvf, stdSymplecticForm_hamiltonianVectorField hH]
  apply phaseSpace_ext <;> rfl

/-- Energetically admissible domain
$\mathcal{D}_E = \{(u, P_u) \mid (\gamma = 0 \lor u \neq 0) \land 2(E - V(u, 0)) - P_u^2 \ge 0\}$
on the Poincaré section $v = 0, P_v \ge 0$ (excluding the singular wall $u = 0$ when
$\gamma \neq 0$). -/
def sectionAdmissibleSet (γ κ E : ℝ) : Set (ℝ × ℝ) :=
  {p | (γ = 0 ∨ p.1 ≠ 0) ∧ 0 ≤ 2 * (E - diagPotential γ κ p.1 0) - p.2 ^ 2}

@[simp] lemma mem_sectionAdmissibleSet {γ κ E : ℝ} {p : ℝ × ℝ} : p ∈ sectionAdmissibleSet γ κ E ↔
    (γ = 0 ∨ p.1 ≠ 0) ∧ 0 ≤ 2 * (E - diagPotential γ κ p.1 0) - p.2 ^ 2 := Iff.rfl

/-- Lift of a section point $(u, P_u)$ to the $v = 0, P_v \ge 0$ hypersurface at energy $E$. -/
def sectionLift (γ κ E u Pu : ℝ) : PhaseSpace :=
  mkPhase u 0 Pu (Real.sqrt (2 * (E - diagPotential γ κ u 0) - Pu ^ 2))

/-- Lifting an admissible section point $(u, P_u) \in \mathcal{D}_E$ places it on the energy
surface $\mathcal{H} = E$. -/
theorem diagHamiltonian_sectionLift {γ κ E u Pu : ℝ} (h : (u, Pu) ∈ sectionAdmissibleSet γ κ E) :
    diagHamiltonian γ κ (sectionLift γ κ E u Pu) = E := by
  simp only [diagHamiltonian_def, sectionLift, posX_mkPhase, posY_mkPhase, momX_mkPhase,
    momY_mkPhase]
  rw [Real.sq_sqrt h.2]; ring

/-- For $u \neq 0$, `sectionLift γ κ E u Pu` lies away from $u^2 = v^2$. -/
lemma sectionLift_pos_sq_ne {γ κ E u Pu : ℝ} (hu : u ≠ 0) :
    posX (sectionLift γ κ E u Pu) ^ 2 ≠ posY (sectionLift γ κ E u Pu) ^ 2 := by
  simp [sectionLift, hu]

/-- The lifted transverse momentum $P_v(0) = \sqrt{2(E - V(u, 0)) - P_u^2}$ is nonnegative. -/
lemma sectionLift_momY_nonneg (γ κ E u Pu : ℝ) : 0 ≤ momY (sectionLift γ κ E u Pu) := by
  simp only [sectionLift, momY_mkPhase]; exact Real.sqrt_nonneg _

/-- On the open interior `(u, Pu) ∈ sectionAdmissibleSet γ κ E` with
$2(E - V(u, 0)) - P_u^2 > 0$, the Poincaré section crossing orientation $P_v(0) > 0$ holds
strictly and the lifted point lies on $\mathcal{H} = E$. -/
theorem sectionLift_momY_pos {γ κ E u Pu : ℝ} (h : (u, Pu) ∈ sectionAdmissibleSet γ κ E)
    (hpos : 0 < 2 * (E - diagPotential γ κ u 0) - Pu ^ 2) :
    0 < momY (sectionLift γ κ E u Pu) ∧ diagHamiltonian γ κ (sectionLift γ κ E u Pu) = E := by
  refine ⟨?_, diagHamiltonian_sectionLift h⟩
  simp only [sectionLift, momY_mkPhase]; exact Real.sqrt_pos.mpr hpos

/-- On the admissible domain $(u, P_u) \in \mathcal{D}_E$, the outer boundary $P_v(0) = 0$ is
characterized by $2(E - V(u, 0)) - P_u^2 = 0$. -/
theorem sectionLift_momY_eq_zero_iff {γ κ E u Pu : ℝ} (h : (u, Pu) ∈ sectionAdmissibleSet γ κ E) :
    momY (sectionLift γ κ E u Pu) = 0 ↔ 2 * (E - diagPotential γ κ u 0) - Pu ^ 2 = 0 := by
  simp only [sectionLift, momY_mkPhase]; exact Real.sqrt_eq_zero h.2

/-- For $\gamma > 0$ and $\kappa \ge 0$, the barrier-free Poincaré section admissible domain
$\mathcal{D}_E \cap \{u \neq 0\}$ is compact in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_barrierFree_sectionAdmissibleSet {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) :
    IsCompact {p ∈ sectionAdmissibleSet γ κ E | p.1 ≠ 0} := by
  let A : Set (ℝ × ℝ) := {p ∈ sectionAdmissibleSet γ κ E | p.1 ≠ 0}
  have hbounds : ∀ p ∈ A, 0 < E ∧ 4 * γ / E ≤ p.1 ^ 2 ∧ p.1 ^ 2 ≤ E ∧ p.2 ^ 2 ≤ 2 * E := by
    rintro ⟨u, Pu⟩ ⟨hadm, hu⟩
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    have hpot : diagPotential γ κ u 0 = u ^ 2 + 4 * γ / u ^ 2 + κ / 4 * u ^ 4 := by
      simp only [diagPotential_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, sub_zero]; field_simp [hu]
    have hrad := hadm.2; rw [hpot] at hrad
    have h4g : 0 < 4 * γ / u ^ 2 := div_pos (by positivity) hu2
    have hq : 0 ≤ κ / 4 * u ^ 4 := by positivity
    have hE_pos : 0 < E := by nlinarith [sq_nonneg Pu]
    have hlb : 4 * γ / E ≤ u ^ 2 := (div_le_comm₀ hu2 hE_pos).mp (by nlinarith [sq_nonneg Pu])
    exact ⟨hE_pos, hlb, by nlinarith [sq_nonneg Pu], by nlinarith⟩
  have hbounded : Bornology.IsBounded A := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (2 * max E 0), fun p hp ↦ ?_⟩
    obtain ⟨_, _, hp1, hp2⟩ := hbounds p hp
    have hle : ∀ x : ℝ, x ^ 2 ≤ 2 * max E 0 → ‖x‖ ≤ Real.sqrt (2 * max E 0) := fun x hx ↦ by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hx
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hle p.1 (hp1.trans (by linarith [le_max_left E 0, le_max_right E 0])),
      hle p.2 (hp2.trans (by linarith [le_max_left E 0, le_max_right E 0]))⟩
  have hclosed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]; intro p hp
    obtain ⟨q, hq, hqt⟩ := mem_closure_iff_seq_limit.mp hp
    obtain ⟨hE_pos, _⟩ := hbounds (q 0) (hq 0)
    have h1_lim : 4 * γ / E ≤ p.1 ^ 2 := ge_of_tendsto (((continuous_fst.pow 2).tendsto p).comp hqt)
      (Filter.Eventually.of_forall fun n ↦ (hbounds (q n) (hq n)).2.1)
    have hp1 : p.1 ≠ 0 := fun h0 ↦ by
      rw [h0, sq, mul_zero] at h1_lim; linarith [div_pos (by positivity : 0 < 4 * γ) hE_pos]
    have hcont_pot : ContinuousAt (fun x : ℝ × ℝ ↦ diagPotential γ κ x.1 0) p := by
      simp only [diagPotential_def]
      have hx1 : ContinuousAt (fun x : ℝ × ℝ ↦ x.1 ^ 2 + (0 : ℝ) ^ 2) p :=
        (continuous_fst.pow 2).continuousAt.add continuousAt_const
      have hx_sub : ContinuousAt (fun x : ℝ × ℝ ↦ (x.1 ^ 2 - (0 : ℝ) ^ 2) ^ 2) p :=
        ((continuous_fst.pow 2).continuousAt.sub continuousAt_const).pow 2
      exact (hx1.add ((continuousAt_const.mul hx1).div hx_sub (by simp [hp1]))).add
        (continuousAt_const.mul hx_sub)
    have hcont_f : ContinuousAt (fun x : ℝ × ℝ ↦ 2 * (E - diagPotential γ κ x.1 0) - x.2 ^ 2) p :=
      (continuousAt_const.mul (continuousAt_const.sub hcont_pot)).sub
        (continuous_snd.pow 2).continuousAt
    exact ⟨mem_sectionAdmissibleSet.mpr ⟨Or.inr hp1, ge_of_tendsto ((hcont_f.tendsto).comp hqt)
      (Filter.Eventually.of_forall fun n ↦ (mem_sectionAdmissibleSet.mp (hq n).1).2)⟩, hp1⟩
  exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed, hbounded⟩

/-- For $\gamma > 0$ and $\kappa \ge 0$, the Poincaré section admissible set
`sectionAdmissibleSet γ κ E` is compact in $\mathbb{R} \times \mathbb{R}$ (since $\gamma > 0$
excludes the singular barrier $u = 0$). -/
theorem isCompact_sectionAdmissibleSet {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) :
    IsCompact (sectionAdmissibleSet γ κ E) := by
  have heq : sectionAdmissibleSet γ κ E = {p ∈ sectionAdmissibleSet γ κ E | p.1 ≠ 0} := by
    ext p; simp only [Set.mem_ofPred_eq, mem_sectionAdmissibleSet]
    exact ⟨fun ⟨hdom, hrad⟩ ↦ ⟨⟨hdom, hrad⟩, hdom.resolve_left hγ.ne'⟩, fun ⟨h, _⟩ ↦ h⟩
  rw [heq]; exact isCompact_barrierFree_sectionAdmissibleSet hγ hκ

/-- Finite-time Benettin renormalization telescoping identity:
$\frac{1}{T} \sum_{k=0}^{N-1} \ln s_k = \frac{1}{T} \ln \frac{\|\delta Z_N\|}{\|\delta Z_0\|}$. -/
theorem benettin_lyapunov_telescoping {N : ℕ} {T : ℝ} {s nrm : ℕ → ℝ}
    (hs : ∀ k < N, 0 < s k) (hnrm : ∀ k < N, 0 < nrm k)
    (hstep : ∀ k < N, nrm (k + 1) = s k * nrm k) :
    (1 / T) * ∑ k ∈ Finset.range N, Real.log (s k) = (1 / T) * Real.log (nrm N / nrm 0) := by
  suffices h : ∑ k ∈ Finset.range N, Real.log (s k) = Real.log (nrm N / nrm 0) by rw [h]
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    by_cases h0 : nrm 0 = 0 <;> [simp [h0]; simp [div_self h0]]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (fun k hk ↦ hs k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hnrm k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))]
    have hnrm0 : 0 < nrm 0 := hnrm 0 (Nat.zero_lt_succ N)
    rw [← Real.log_mul (div_pos (hnrm N (Nat.lt_succ_self N)) hnrm0).ne'
      (hs N (Nat.lt_succ_self N)).ne', hstep N (Nat.lt_succ_self N)]
    congr 1; field_simp [hnrm0.ne']

/-! ### Section 6: Critical energies and stationary points -/

/-- Reduced diagonal cubic polynomial $f(z) = \kappa z^3 + 2z^2 - 8\gamma$ ($z = u^2$). -/
def diagCubic (γ κ z : ℝ) : ℝ := κ * z ^ 3 + 2 * z ^ 2 - 8 * γ

lemma diagCubic_def (γ κ z : ℝ) : diagCubic γ κ z = κ * z ^ 3 + 2 * z ^ 2 - 8 * γ := rfl

/-- Explicit derivative $f'(z) = 3\kappa z^2 + 4z = z(3\kappa z + 4)$ of `diagCubic γ κ`. -/
theorem hasDerivAt_diagCubic (γ κ z : ℝ) :
    HasDerivAt (diagCubic γ κ) (z * (3 * κ * z + 4)) z := by
  have h2 := hasDerivAt_sq_real z
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * z ^ 2) z := by
    have hfun : (fun t : ℝ ↦ t ^ 3) = fun t ↦ t ^ 2 * t := funext fun t ↦ by ring
    rw [hfun]; exact (h2.mul (hasDerivAt_id z)).congr_deriv (by dsimp [id]; ring)
  have hdef : diagCubic γ κ = fun t ↦ κ * t ^ 3 + 2 * t ^ 2 - 8 * γ := rfl
  rw [hdef]; exact (((h3.const_mul κ).add (h2.const_mul 2)).sub_const (8 * γ)).congr_deriv (by ring)

private lemma continuous_diagCubic (γ κ : ℝ) : Continuous (diagCubic γ κ) := by
  have : diagCubic γ κ = fun z ↦ κ * z ^ 3 + 2 * z ^ 2 - 8 * γ := rfl; rw [this]; fun_prop

private lemma isBounded_sublevel_of_quad_bound {S : Set PhaseSpace} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ S, (momX z ^ 2 + momY z ^ 2) / 2 + (posX z ^ 2 + posY z ^ 2) ≤ C) :
    Bornology.IsBounded S := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (2 * C), fun z hz ↦ ?_⟩
  have hle := h z hz
  have hn1 : ‖z.1‖ ^ 2 ≤ 2 * C := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    change posX z ^ 2 + posY z ^ 2 ≤ 2 * C
    linarith [show 0 ≤ (momX z ^ 2 + momY z ^ 2) / 2 by positivity]
  have hn2 : ‖z.2‖ ^ 2 ≤ 2 * C := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    change momX z ^ 2 + momY z ^ 2 ≤ 2 * C
    linarith [show 0 ≤ posX z ^ 2 + posY z ^ 2 by positivity]
  rw [Prod.norm_def, max_le_iff]
  exact ⟨Real.le_sqrt_of_sq_le hn1, Real.le_sqrt_of_sq_le hn2⟩

/-- Symmetry reduction for $\gamma > 0$: every stationary point $(X, Y)$ ($X \neq 0, Y \neq 0$) of
$V(X, Y)$ satisfies $X^2 = Y^2$. -/
theorem stationary_sq_eq {γ κ X Y : ℝ} (hγ : 0 < γ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (h1 : 1 - γ / X ^ 4 + κ * Y ^ 2 = 0) (h2 : 1 - γ / Y ^ 4 + κ * X ^ 2 = 0) :
    X ^ 2 = Y ^ 2 := by
  by_contra hne
  have h1' : (X ^ 2) ^ 2 - γ + κ * (X ^ 2) ^ 2 * Y ^ 2 = 0 := by
    have := mul_eq_zero_of_left h1 ((X ^ 2) ^ 2); field_simp [hX] at this; linarith
  have h2' : (Y ^ 2) ^ 2 - γ + κ * (Y ^ 2) ^ 2 * X ^ 2 = 0 := by
    have := mul_eq_zero_of_left h2 ((Y ^ 2) ^ 2); field_simp [hY] at this; linarith
  have hdiff : (X ^ 2 - Y ^ 2) * (X ^ 2 + Y ^ 2 + κ * X ^ 2 * Y ^ 2) = 0 := by
    linear_combination h1' - h2'
  have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hpos : X ^ 2 * Y ^ 2 + γ = 0 := by linear_combination X ^ 2 * hfac - h1'
  nlinarith [sq_pos_of_ne_zero hX, sq_pos_of_ne_zero hY]

/-- Equivalence between stationary points on $v = 0$ ($u \neq 0$) and positive roots of
`diagCubic γ κ`. -/
lemma diagPotential_zero_deriv_iff_diagCubic (γ κ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    2 * u - 8 * γ / u ^ 3 + κ * u ^ 3 = 0 ↔ diagCubic γ κ (u ^ 2) = 0 := by
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [diagCubic_def]
  constructor
  · intro h
    have := mul_eq_zero_of_left h (u ^ 3); field_simp [hu3] at this; linear_combination this
  · intro h
    have h2 : (2 * u - 8 * γ / u ^ 3 + κ * u ^ 3) * u ^ 3 = 0 := by
      field_simp [hu3]; linear_combination h
    exact (mul_eq_zero.mp h2).resolve_right hu3

/-- For $\gamma > 0$ and $\kappa > 0$, `diagCubic γ κ` has a unique positive root $z_0 > 0$. -/
theorem diagCubic_existsUnique_pos {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃! z₀ : ℝ, 0 < z₀ ∧ diagCubic γ κ z₀ = 0 := by
  let b := 2 * Real.sqrt γ + 1
  have hb_ge : 0 ≤ diagCubic γ κ b := by
    have hb2 : 4 * γ < b ^ 2 := by
      dsimp [b]; nlinarith [Real.sq_sqrt hγ.le, Real.sqrt_nonneg γ]
    simp only [diagCubic_def]; linarith [show 0 < κ * b ^ 3 by positivity]
  obtain ⟨z₀, hz₀_mem, hz₀_root⟩ := intermediate_value_Icc (by positivity)
    (continuous_diagCubic γ κ).continuousOn ⟨by simp [diagCubic_def]; linarith, hb_ge⟩
  have hz₀_pos : 0 < z₀ := by
    rcases eq_or_lt_of_le hz₀_mem.1 with rfl | hpos
    · simp [diagCubic_def] at hz₀_root; linarith
    · exact hpos
  refine ⟨z₀, ⟨hz₀_pos, hz₀_root⟩, fun z ⟨hz_pos, hz_root⟩ ↦ ?_⟩
  by_contra hne
  have hsub : diagCubic γ κ z - diagCubic γ κ z₀ =
      (z - z₀) * (κ * (z ^ 2 + z * z₀ + z₀ ^ 2) + 2 * (z + z₀)) := by
    simp only [diagCubic_def]; ring
  have hpos_fac : 0 < κ * (z ^ 2 + z * z₀ + z₀ ^ 2) + 2 * (z + z₀) := by positivity
  exact mul_ne_zero (sub_ne_zero.mpr hne) hpos_fac.ne'
    (hsub ▸ sub_eq_zero.mpr (hz_root.trans hz₀_root.symm))

private lemma ttwHamiltonian_sub_min_eq {γ κ z₀ : ℝ} (hz₀ : 0 < z₀)
    (hroot : diagCubic γ κ z₀ = 0) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    let x₀ := z₀ / 2; let a := posX z ^ 2; let b := posY z ^ 2
    0 ≤ a ^ 2 * b ^ 2 - 3 * x₀ ^ 2 * a * b + x₀ ^ 3 * (a + b) ∧
      ttwHamiltonian γ κ z - (z₀ + 4 * γ / z₀ + κ / 4 * z₀ ^ 2) =
        momX z ^ 2 / 2 + momY z ^ 2 / 2 + (a - x₀) ^ 2 / a + (b - x₀) ^ 2 / b +
          κ * (a ^ 2 * b ^ 2 - 3 * x₀ ^ 2 * a * b + x₀ ^ 3 * (a + b)) / (a * b) := by
  intro x₀ a b
  have hx₀ : 0 < x₀ := by positivity
  have hγ_eq : γ = x₀ ^ 2 + κ * x₀ ^ 3 := by
    have : κ * z₀ ^ 3 + 2 * z₀ ^ 2 - 8 * γ = 0 := hroot; dsimp [x₀]; linarith
  have ha : 0 < a := sq_pos_of_ne_zero hz.1; have hb : 0 < b := sq_pos_of_ne_zero hz.2
  set p := Real.sqrt (a / x₀); set q := Real.sqrt (b / x₀)
  refine ⟨?_, ?_⟩
  · have ha_eq : a = x₀ * p ^ 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp [hx₀.ne']
    have hb_eq : b = x₀ * q ^ 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp [hx₀.ne']
    have hid : a ^ 2 * b ^ 2 - 3 * x₀ ^ 2 * a * b + x₀ ^ 3 * (a + b) =
        x₀ ^ 4 * ((p * q - 1) ^ 2 * (p * q * (p * q + 2)) + (p - q) ^ 2) := by
      rw [ha_eq, hb_eq]; ring
    rw [hid]; positivity
  · have hmin_eq : z₀ + 4 * γ / z₀ + κ / 4 * z₀ ^ 2 = 2 * x₀ + 2 * γ / x₀ + κ * x₀ ^ 2 := by
      dsimp [x₀]; field_simp; ring
    rw [ttwHamiltonian_def, hmin_eq, hγ_eq]
    dsimp only [a, b]; field_simp [hz.1, hz.2, hx₀.ne']; ring

/-- For $\kappa > 0$ and a positive root $z_0 > 0$ of `diagCubic γ κ`,
$E_{\min} = z_0 + 4\gamma/z_0 + (\kappa/4)z_0^2$ is a global lower bound for `ttwHamiltonian γ κ`
on `barrierFreeDomain`. -/
theorem ttwHamiltonian_ge_min_of_pos {γ κ z₀ : ℝ} (hκ : 0 < κ) (hz₀ : 0 < z₀)
    (hroot : diagCubic γ κ z₀ = 0) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    z₀ + 4 * γ / z₀ + κ / 4 * z₀ ^ 2 ≤ ttwHamiltonian γ κ z := by
  obtain ⟨hpoly, hdiff⟩ := ttwHamiltonian_sub_min_eq hz₀ hroot hz
  have ha : 0 < posX z ^ 2 := sq_pos_of_ne_zero hz.1
  have hb : 0 < posY z ^ 2 := sq_pos_of_ne_zero hz.2
  rw [← sub_nonneg, hdiff]; positivity

/-- For $z_0 > 0$, the value $z_0 + 4\gamma/z_0 + (\kappa/4)z_0^2$ is attained by
`ttwHamiltonian γ κ` on `barrierFreeDomain` at $(\sqrt{z_0/2}, \sqrt{z_0/2}, 0, 0)$. -/
theorem ttwHamiltonian_min_attained_of_pos {γ κ z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ z ∈ barrierFreeDomain, ttwHamiltonian γ κ z = z₀ + 4 * γ / z₀ + κ / 4 * z₀ ^ 2 := by
  refine ⟨mkPhase (Real.sqrt (z₀ / 2)) (Real.sqrt (z₀ / 2)) 0 0, ?_, ?_⟩
  · simp only [mem_barrierFreeDomain, posX_mkPhase, posY_mkPhase]
    exact ⟨Real.sqrt_ne_zero'.mpr (by positivity), Real.sqrt_ne_zero'.mpr (by positivity)⟩
  · simp only [ttwHamiltonian_mkPhase, Real.sq_sqrt (by positivity : 0 ≤ z₀ / 2)]; field_simp; ring

/-- For $\gamma > 0$ and $\kappa > 0$, sublevel sets of `ttwHamiltonian γ κ` on
`barrierFreeDomain` are bounded. -/
theorem isBounded_sublevel_of_pos {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    Bornology.IsBounded {z ∈ barrierFreeDomain | ttwHamiltonian γ κ z ≤ E} := by
  refine isBounded_sublevel_of_quad_bound (le_max_right E 0) (fun z hz ↦ ?_)
  have hx2 : 0 < posX z ^ 2 := sq_pos_of_ne_zero hz.1.1
  have hy2 : 0 < posY z ^ 2 := sq_pos_of_ne_zero hz.1.2
  have h1 : 0 ≤ γ / posX z ^ 2 + γ / posY z ^ 2 + κ * posX z ^ 2 * posY z ^ 2 := by positivity
  have := ttwHamiltonian_def γ κ z; linarith [hz.2, le_max_left E 0]

/-- For $\kappa > 0$ and the positive root $z_0 > 0$ of `diagCubic γ κ`, `ttwHamiltonian γ κ`
attains its global minimum $E_{\min} = z_0 + 4\gamma/z_0 + (\kappa/4)z_0^2$ on
`barrierFreeDomain` if and only if $P_X = P_Y = 0$ and $X^2 = Y^2 = z_0 / 2$. -/
theorem ttwHamiltonian_eq_min_iff_of_pos {γ κ z₀ : ℝ} (hκ : 0 < κ) (hz₀ : 0 < z₀)
    (hroot : diagCubic γ κ z₀ = 0) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    ttwHamiltonian γ κ z = z₀ + 4 * γ / z₀ + κ / 4 * z₀ ^ 2 ↔
      momX z = 0 ∧ momY z = 0 ∧ posX z ^ 2 = z₀ / 2 ∧ posY z ^ 2 = z₀ / 2 := by
  obtain ⟨hpoly, hdiff⟩ := ttwHamiltonian_sub_min_eq hz₀ hroot hz
  set x₀ := z₀ / 2; set a := posX z ^ 2; set b := posY z ^ 2
  have ha : 0 < a := sq_pos_of_ne_zero hz.1; have hb : 0 < b := sq_pos_of_ne_zero hz.2
  constructor
  · intro heq
    have hsum0 : momX z ^ 2 / 2 + momY z ^ 2 / 2 + (a - x₀) ^ 2 / a + (b - x₀) ^ 2 / b +
        κ * (a ^ 2 * b ^ 2 - 3 * x₀ ^ 2 * a * b + x₀ ^ 3 * (a + b)) / (a * b) = 0 := by linarith
    have t1 : 0 ≤ momX z ^ 2 / 2 := by positivity
    have t2 : 0 ≤ momY z ^ 2 / 2 := by positivity
    have t3 : 0 ≤ (a - x₀) ^ 2 / a := by positivity
    have t4 : 0 ≤ (b - x₀) ^ 2 / b := by positivity
    have t5 : 0 ≤ κ * (a ^ 2 * b ^ 2 - 3 * x₀ ^ 2 * a * b + x₀ ^ 3 * (a + b)) / (a * b) := by
      positivity
    exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right ha.ne')),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right hb.ne'))⟩
  · rintro ⟨hpx, hpy, ha_eq, hb_eq⟩
    change a = x₀ at ha_eq; change b = x₀ at hb_eq
    rw [← sub_eq_zero, hdiff, hpx, hpy, ha_eq, hb_eq]; ring

/-- In diagonal coordinates $(u, v)$ away from $u^2 = v^2$, `diagPotential γ κ u v` attains the
global minimum $E_{\min} = z_0 + 4\gamma/z_0 + (\kappa/4)z_0^2$ ($\kappa > 0$) at the four
symmetry-related points $(\pm\sqrt{z_0}, 0)$ and $(0, \pm\sqrt{z_0})$. -/
theorem diagPotential_eq_min_iff_of_pos {γ κ z₀ u v : ℝ} (hκ : 0 < κ) (hz₀ : 0 < z₀)
    (hroot : diagCubic γ κ z₀ = 0) (huv : u ^ 2 ≠ v ^ 2) :
    diagPotential γ κ u v = z₀ + 4 * γ / z₀ + κ / 4 * z₀ ^ 2 ↔
      (u ^ 2 = z₀ ∧ v = 0) ∨ (u = 0 ∧ v ^ 2 = z₀) := by
  let w : PhaseSpace := mkPhase u v 0 0; let z : PhaseSpace := diagRotationInv w
  have hz_bf : z ∈ barrierFreeDomain := by
    simp only [z, w, mem_barrierFreeDomain, diagRotationInv, posX_mkPhase, posY_mkPhase, ne_eq,
      div_eq_zero_iff, sqrt2_props.2, or_false]
    exact ⟨fun h ↦ huv (by linear_combination (u - v) * h),
      fun h ↦ huv (by linear_combination (u + v) * h)⟩
  have hH_eq : ttwHamiltonian γ κ z = diagPotential γ κ u v := by
    rw [← diagHamiltonian_eq_ttwHamiltonian_diagRotationInv γ κ (by simpa [w] using huv)]
    simp [diagHamiltonian_def, w]
  rw [← hH_eq, ttwHamiltonian_eq_min_iff_of_pos hκ hz₀ hroot hz_bf]
  obtain ⟨h2, _⟩ := sqrt2_props
  have hpx : momX z = 0 := by simp [z, w, diagRotationInv]
  have hpy : momY z = 0 := by simp [z, w, diagRotationInv]
  have hx2 : posX z ^ 2 = z₀ / 2 ↔ (u + v) ^ 2 = z₀ := by
    simp only [z, w, diagRotationInv, posX_mkPhase, posY_mkPhase, div_pow, h2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hy2 : posY z ^ 2 = z₀ / 2 ↔ (u - v) ^ 2 = z₀ := by
    simp only [z, w, diagRotationInv, posX_mkPhase, posY_mkPhase, div_pow, h2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [hpx, hpy, true_and, hx2, hy2]
  constructor
  · rintro ⟨hadd, hsub⟩
    rcases mul_eq_zero.mp (by linarith : u * v = 0) with rfl | rfl
    · right; exact ⟨rfl, by simpa using hadd⟩
    · left; exact ⟨by simpa using hadd, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- For $\gamma > 0$ and $\kappa > 0$, sublevel sets of `ttwHamiltonian γ κ` on
`barrierFreeDomain` are compact in `PhaseSpace`. -/
theorem isCompact_sublevel_of_pos {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    IsCompact {z ∈ barrierFreeDomain | ttwHamiltonian γ κ z ≤ E} := by
  let S : Set PhaseSpace := {z ∈ barrierFreeDomain | ttwHamiltonian γ κ z ≤ E}
  have hclosed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro z hz; obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hz
    set M := max E 0; have hM : 0 ≤ M := le_max_right E 0
    have hquad : ∀ n : ℕ, posX (u n) ^ 2 + posY (u n) ^ 2 ≤ M := fun n ↦ by
      have hx2 : 0 < posX (u n) ^ 2 := sq_pos_of_ne_zero (hu n).1.1
      have hy2 : 0 < posY (u n) ^ 2 := sq_pos_of_ne_zero (hu n).1.2
      have h1 : 0 ≤ (momX (u n) ^ 2 + momY (u n) ^ 2) / 2 + γ / posX (u n) ^ 2 +
          γ / posY (u n) ^ 2 + κ * posX (u n) ^ 2 * posY (u n) ^ 2 := by positivity
      have hdef := ttwHamiltonian_def γ κ (u n); linarith [(hu n).2, le_max_left E 0]
    obtain ⟨hden, _⟩ := pos_sq_ge_of_energy_le hγ hM (hu 0).1 (hu 0).2 (hquad 0)
    set c := γ / (E + |κ| * M ^ 2); have hc_pos : 0 < c := div_pos hγ hden
    have hX_cont : Continuous (fun w : PhaseSpace ↦ posX w ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst).pow 2
    have hY_cont : Continuous (fun w : PhaseSpace ↦ posY w ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst).pow 2
    have hX_lim : c ≤ posX z ^ 2 := ge_of_tendsto ((hX_cont.tendsto z).comp hut)
      (Filter.Eventually.of_forall fun n ↦
        (pos_sq_ge_of_energy_le hγ hM (hu n).1 (hu n).2 (hquad n)).2.1)
    have hY_lim : c ≤ posY z ^ 2 := ge_of_tendsto ((hY_cont.tendsto z).comp hut)
      (Filter.Eventually.of_forall fun n ↦
        (pos_sq_ge_of_energy_le hγ hM (hu n).1 (hu n).2 (hquad n)).2.2)
    have hz_bf : z ∈ barrierFreeDomain :=
      ⟨fun hx0 ↦ by rw [hx0, sq, mul_zero] at hX_lim; linarith,
       fun hy0 ↦ by rw [hy0, sq, mul_zero] at hY_lim; linarith⟩
    exact ⟨hz_bf,
      le_of_tendsto ((differentiableAt_ttwHamiltonian γ κ hz_bf).continuousAt.tendsto.comp hut)
      (Filter.Eventually.of_forall fun n ↦ (hu n).2)⟩
  exact Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed, isBounded_sublevel_of_pos hγ hκ⟩

/-- For $\gamma > 0$ and $\kappa > 0$, energy surfaces of `ttwHamiltonian γ κ` on
`barrierFreeDomain` are compact in `PhaseSpace`. -/
theorem isCompact_energySurface_of_pos {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    IsCompact {z ∈ barrierFreeDomain | ttwHamiltonian γ κ z = E} := by
  let S : Set PhaseSpace := {z ∈ barrierFreeDomain | ttwHamiltonian γ κ z ≤ E}
  let Eset : Set PhaseSpace := {z ∈ barrierFreeDomain | ttwHamiltonian γ κ z = E}
  have hsub : Eset ⊆ S := fun z hz ↦ ⟨hz.1, le_of_eq hz.2⟩
  have hS_comp : IsCompact S := isCompact_sublevel_of_pos hγ hκ
  have hclosed : IsClosed Eset := by
    rw [← closure_subset_iff_isClosed]; intro z hz
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp hz
    have hz_S : z ∈ S := hS_comp.isClosed.closure_subset (closure_mono hsub hz)
    exact ⟨hz_S.1, tendsto_nhds_unique
      ((differentiableAt_ttwHamiltonian γ κ hz_S.1).continuousAt.tendsto.comp hut)
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (hu n).2.symm))⟩
  exact hS_comp.of_isClosed_subset hclosed hsub

private lemma diagRotation_image_set (γ κ : ℝ) (P : ℝ → Prop) :
    {w : PhaseSpace | posX w ^ 2 ≠ posY w ^ 2 ∧ P (diagHamiltonian γ κ w)} =
      diagRotation '' {z ∈ barrierFreeDomain | P (ttwHamiltonian γ κ z)} := by
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hw_ne, hw_P⟩
    refine ⟨diagRotationInv w, ⟨?_, ?_⟩, diagRotation_diagRotationInv w⟩
    · simp only [mem_barrierFreeDomain, diagRotationInv, posX_mkPhase, posY_mkPhase, ne_eq,
        div_eq_zero_iff, sqrt2_props.2, or_false]
      exact ⟨fun h ↦ hw_ne (by linear_combination (posX w - posY w) * h),
        fun h ↦ hw_ne (by linear_combination (posX w + posY w) * h)⟩
    · rwa [← diagHamiltonian_eq_ttwHamiltonian_diagRotationInv γ κ hw_ne]
  · rintro ⟨z, ⟨hz_bf, hz_P⟩, rfl⟩
    refine ⟨?_, by rwa [diagHamiltonian_diagRotation γ κ hz_bf]⟩
    rw [← sub_ne_zero, diagRotation_pos_sq_sub]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz_bf.1) hz_bf.2

/-- For $\gamma > 0, \kappa > 0$, sublevels of `diagHamiltonian γ κ` off $u^2 = v^2$ are compact. -/
theorem isCompact_diagSublevel_of_pos {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    IsCompact {w : PhaseSpace | posX w ^ 2 ≠ posY w ^ 2 ∧ diagHamiltonian γ κ w ≤ E} := by
  rw [diagRotation_image_set γ κ (· ≤ E)]
  exact (isCompact_sublevel_of_pos hγ hκ).image continuous_diagRotation

/-- For $\gamma > 0$ and $\kappa > 0$, energy surfaces of `diagHamiltonian γ κ` off $u^2 = v^2$
are compact in `PhaseSpace`. -/
theorem isCompact_diagEnergySurface_of_pos {γ κ E : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    IsCompact {w : PhaseSpace | posX w ^ 2 ≠ posY w ^ 2 ∧ diagHamiltonian γ κ w = E} := by
  rw [diagRotation_image_set γ κ (· = E)]
  exact (isCompact_energySurface_of_pos hγ hκ).image continuous_diagRotation

/-- Saddle-node threshold $\kappa_{\mathrm{th}} = -2 / (3\sqrt{3\gamma})$ for $\gamma > 0$. -/
def kappaThreshold (γ : ℝ) : ℝ := -2 / (3 * Real.sqrt (3 * γ))

/-- For $\gamma > 0$ and $\kappa < 0$, $z_* = -4/(3\kappa) = 4/(3|\kappa|)$ is the unique
positive critical point of `diagCubic γ κ`, is a strict maximum on $(0, \infty)$ with
value $32/(27\kappa^2) - 8\gamma$, and satisfies
`0 < diagCubic γ κ z_* ↔ kappaThreshold γ < κ`. -/
theorem diagCubic_critPoint_max_of_neg {γ κ : ℝ} (hγ : 0 < γ) (hκ : κ < 0) :
    let z_star := -4 / (3 * κ)
    0 < z_star ∧ z_star = 4 / (3 * |κ|) ∧
      (∀ z > 0, z * (3 * κ * z + 4) = 0 ↔ z = z_star) ∧
      diagCubic γ κ z_star = 32 / (27 * κ ^ 2) - 8 * γ ∧
      (∀ z > 0, z ≠ z_star → diagCubic γ κ z < diagCubic γ κ z_star) ∧
      (0 < diagCubic γ κ z_star ↔ kappaThreshold γ < κ) := by
  intro z_star
  have hz_pos : 0 < z_star := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hz_abs : z_star = 4 / (3 * |κ|) := by
    rw [abs_of_neg hκ]; dsimp [z_star]; field_simp [hκ.ne]
  have hval : diagCubic γ κ z_star = 32 / (27 * κ ^ 2) - 8 * γ := by
    rw [diagCubic_def]; dsimp [z_star]; field_simp [hκ.ne]; ring
  have hs3 : 0 < Real.sqrt (3 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hth_neg : kappaThreshold γ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hth_sq : kappaThreshold γ ^ 2 = 4 / (27 * γ) := by
    dsimp [kappaThreshold]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine ⟨hz_pos, hz_abs, ?_, hval, ?_, ?_⟩
  · refine fun z hz ↦ ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
    · have hlin := (mul_eq_zero.mp h0).resolve_left hz.ne'
      dsimp [z_star]; field_simp [hκ.ne]; linarith
    · rw [h]; dsimp [z_star]; field_simp [hκ.ne]; ring
  · intro z hz hne
    have hlin_ne : 3 * κ * z + 4 ≠ 0 := fun h0 ↦ hne <| by
      dsimp [z_star]; field_simp [hκ.ne]; linarith
    have hk2 : 27 * κ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ.ne)
    have hfac : (27 * κ ^ 2) * (diagCubic γ κ z - diagCubic γ κ z_star) =
        (3 * κ * z + 4) ^ 2 * (3 * κ * z - 2) := by
      rw [hval, mul_sub, mul_sub, mul_div_cancel₀ _ hk2, diagCubic_def]; ring
    have hprod_neg : (27 * κ ^ 2) * (diagCubic γ κ z - diagCubic γ κ z_star) < 0 := by
      rw [hfac]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hlin_ne) (by nlinarith)
    rw [← sub_lt_zero]; by_contra hge; push Not at hge
    linarith [mul_nonneg (by positivity : 0 ≤ 27 * κ ^ 2) hge]
  · rw [hval, sub_pos, lt_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_neg hκ))]
    constructor <;> intro h
    · have hsq : κ ^ 2 < kappaThreshold γ ^ 2 := by
        rw [hth_sq, lt_div_iff₀ (by positivity : 0 < 27 * γ)]; linarith
      nlinarith
    · have hsq : κ ^ 2 < kappaThreshold γ ^ 2 := by nlinarith
      rw [hth_sq, lt_div_iff₀ (by positivity : 0 < 27 * γ)] at hsq; linarith

/-- For $\gamma > 0$ and $\kappa < \kappa_{\mathrm{th}}$, `diagCubic γ κ` is strictly negative on
$(0, \infty)$ and hence has no positive roots. -/
theorem diagCubic_no_pos_root_of_lt_threshold {γ κ : ℝ} (hγ : 0 < γ) (hκ : κ < kappaThreshold γ)
    {z : ℝ} (hz : 0 < z) : diagCubic γ κ z < 0 := by
  have hs3 : 0 < Real.sqrt (3 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hth_neg : kappaThreshold γ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hκ_neg : κ < 0 := hκ.trans hth_neg
  have hth_sq : kappaThreshold γ ^ 2 = 4 / (27 * γ) := by
    dsimp [kappaThreshold]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hκ_sq : 4 / (27 * γ) < κ ^ 2 := by rw [← hth_sq]; nlinarith
  obtain ⟨_, _, _, hval, hmax, _⟩ := diagCubic_critPoint_max_of_neg hγ hκ_neg
  have hpeak : diagCubic γ κ (-4 / (3 * κ)) < 0 := by
    rw [hval, sub_lt_zero, div_lt_iff₀ (by positivity [sq_pos_of_neg hκ_neg])]
    rw [div_lt_iff₀ (by positivity)] at hκ_sq; linarith
  rcases eq_or_ne z (-4 / (3 * κ)) with rfl | hne
  · exact hpeak
  · exact (hmax z hz hne).trans hpeak

/-- At the saddle-node threshold $\kappa = \kappa_{\mathrm{th}}$ ($\gamma > 0$),
$z_* = 2\sqrt{3\gamma}$ is the unique positive (double) root of `diagCubic γ (kappaThreshold γ)`
with coalescence energy $E_{\min} = E_c = 2\sqrt{3\gamma}$. -/
theorem diagCubic_threshold_double_root {γ : ℝ} (hγ : 0 < γ) :
    let z_star := 2 * Real.sqrt (3 * γ)
    0 < z_star ∧ diagCubic γ (kappaThreshold γ) z_star = 0 ∧
      (∀ z > 0, z ≠ z_star → diagCubic γ (kappaThreshold γ) z < 0) ∧
      diagPotential γ (kappaThreshold γ) (Real.sqrt z_star) 0 = 2 * Real.sqrt (3 * γ) := by
  intro z_star
  have hs3 : 0 < Real.sqrt (3 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hs3_sq : Real.sqrt (3 * γ) ^ 2 = 3 * γ := Real.sq_sqrt (by positivity)
  have hz_pos : 0 < z_star := by dsimp [z_star]; positivity
  have hth_ne : kappaThreshold γ ≠ 0 := div_ne_zero (by norm_num) (by positivity)
  have hfac : ∀ z : ℝ, diagCubic γ (kappaThreshold γ) z =
      (3 * kappaThreshold γ * z + 4) ^ 2 * (3 * kappaThreshold γ * z - 2) /
        (27 * kappaThreshold γ ^ 2) := by
    intro z; simp only [diagCubic_def, kappaThreshold]; field_simp [hs3.ne']; nlinarith [hs3_sq]
  have hlin0 : 3 * kappaThreshold γ * z_star + 4 = 0 := by
    dsimp [z_star, kappaThreshold]; field_simp [hs3.ne']; ring
  refine ⟨hz_pos, by rw [hfac, hlin0]; simp, ?_, ?_⟩
  · intro z hz hne; rw [hfac]
    have hlin_ne : 3 * kappaThreshold γ * z + 4 ≠ 0 := fun h0 ↦ hne <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (by linarith : 3 * kappaThreshold γ * (z - z_star) = 0)).resolve_left
        (mul_ne_zero (by norm_num) hth_ne)
    have hth_neg : kappaThreshold γ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hlin_ne) (by nlinarith)) (by positivity)
  · simp only [diagPotential_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, sub_zero, Real.sq_sqrt hz_pos.le]
    dsimp [z_star, kappaThreshold]; field_simp [hs3.ne']; nlinarith [hs3_sq]

private lemma diagCubic_strictMono_left (γ : ℝ) {κ : ℝ} (hκ : κ < 0) :
    StrictMonoOn (diagCubic γ κ) (Set.Ioc 0 (-4 / (3 * κ))) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h3κ : 3 * κ ≠ 0 := by linarith
  have hsub : diagCubic γ κ z₂ - diagCubic γ κ z₁ =
      (z₂ - z₁) * (((z₂ + z₁) * (3 * κ * z₂ + 4) + z₁ * (3 * κ * z₁ + 4) +
        2 * (z₂ - z₁)) / 3) := by simp only [diagCubic_def]; ring
  rw [← sub_pos, hsub]
  have h1 : 0 ≤ 3 * κ * z₂ + 4 := by
    have := mul_le_mul_of_nonpos_left hz₂.2 (by linarith : 3 * κ ≤ 0)
    rw [mul_div_cancel₀ _ h3κ] at this; linarith
  have h2 : 0 < 3 * κ * z₁ + 4 := by
    have := mul_lt_mul_of_neg_left (hlt.trans_le hz₂.2) (by linarith : 3 * κ < 0)
    rw [mul_div_cancel₀ _ h3κ] at this; linarith
  exact mul_pos (sub_pos.mpr hlt) (by nlinarith [hz₁.1, hz₂.1])

private lemma diagCubic_strictAnti_right (γ : ℝ) {κ : ℝ} (hκ : κ < 0) :
    StrictAntiOn (diagCubic γ κ) (Set.Ici (-4 / (3 * κ))) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h3κ : 3 * κ ≠ 0 := by linarith
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le (div_pos_of_neg_of_neg (by norm_num) (by linarith)) hz₁
  have hsub : diagCubic γ κ z₂ - diagCubic γ κ z₁ =
      (z₂ - z₁) * (((3 * κ * z₂ ^ 2 + 4 * z₂) + 2 * (3 * κ * z₁ ^ 2 + 4 * z₁) +
        (z₂ - z₁) * (3 * κ * z₁ + 2)) / 3) := by simp only [diagCubic_def]; ring
  rw [← sub_neg, hsub]
  have h1 : 3 * κ * z₁ + 4 ≤ 0 := by
    have := mul_le_mul_of_nonpos_left hz₁ (by linarith : 3 * κ ≤ 0)
    rw [mul_div_cancel₀ _ h3κ] at this; linarith
  have h2 : 3 * κ * z₂ + 4 < 0 := by
    have := mul_lt_mul_of_neg_left (hz₁.trans_lt hlt) (by linarith : 3 * κ < 0)
    rw [mul_div_cancel₀ _ h3κ] at this; linarith
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by nlinarith [hz₁_pos])

/-- For $\gamma > 0$ and $\kappa_{\mathrm{th}} < \kappa < 0$, `diagCubic γ κ` has two distinct
positive roots $0 < z_m < -4/(3\kappa) < z_s$ satisfying $E_{\min} < E_c$. -/
theorem diagCubic_two_pos_roots_of_between {γ κ : ℝ} (hγ : 0 < γ) (hlo : kappaThreshold γ < κ)
    (hhi : κ < 0) :
    ∃ z_m z_s : ℝ, 0 < z_m ∧ z_m < -4 / (3 * κ) ∧ -4 / (3 * κ) < z_s ∧
      diagCubic γ κ z_m = 0 ∧ diagCubic γ κ z_s = 0 ∧
      (∀ z > 0, diagCubic γ κ z = 0 → z = z_m ∨ z = z_s) ∧
      z_m + 4 * γ / z_m + κ / 4 * z_m ^ 2 < z_s + 4 * γ / z_s + κ / 4 * z_s ^ 2 := by
  let z_pk := -4 / (3 * κ)
  have hz_pk : 0 < z_pk := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hpk_pos : 0 < diagCubic γ κ z_pk := (diagCubic_critPoint_max_of_neg hγ hhi).2.2.2.2.2.mpr hlo
  have h0_neg : diagCubic γ κ 0 < 0 := by simp [diagCubic_def]; linarith
  obtain ⟨z_m, hzm_mem, hzm_root⟩ := intermediate_value_Icc hz_pk.le
    (continuous_diagCubic γ κ).continuousOn ⟨h0_neg.le, hpk_pos.le⟩
  have hzm_pos : 0 < z_m := (eq_or_lt_of_le hzm_mem.1).resolve_left (by rintro rfl; linarith)
  have hzm_lt : z_m < z_pk := (eq_or_lt_of_le hzm_mem.2).resolve_left (by rintro rfl; linarith)
  let z_hi := -2 / κ + 1
  have hκ_hi : κ * z_hi = κ - 2 := by
    dsimp [z_hi]; rw [mul_add, mul_div_cancel₀ (-2) hhi.ne]; ring
  have hpk_lt_hi : z_pk < z_hi := by
    have h3κ_pk : 3 * κ * z_pk = -4 := mul_div_cancel₀ (-4) (by linarith)
    have h3κ_hi : 3 * κ * z_hi = 3 * κ - 6 := by rw [mul_assoc, hκ_hi]; ring
    nlinarith
  have hhi_neg : diagCubic γ κ z_hi < 0 := by
    have hval : diagCubic γ κ z_hi = κ * z_hi ^ 2 - 8 * γ := by
      have : κ * z_hi ^ 3 + 2 * z_hi ^ 2 - 8 * γ = z_hi ^ 2 * (κ * z_hi + 2) - 8 * γ := by ring
      rw [diagCubic_def, this, hκ_hi]; ring
    rw [hval]; nlinarith [sq_nonneg z_hi]
  obtain ⟨z_s, hzs_mem, hzs_root⟩ := intermediate_value_Icc' hpk_lt_hi.le
    (continuous_diagCubic γ κ).continuousOn ⟨hhi_neg.le, hpk_pos.le⟩
  have hzs_gt : z_pk < z_s := (eq_or_lt_of_le hzs_mem.1).resolve_left (by rintro rfl; linarith)
  refine ⟨z_m, z_s, hzm_pos, hzm_lt, hzs_gt, hzm_root, hzs_root, ?_, ?_⟩
  · intro z hz hroot
    rcases le_total z z_pk with hle | hge
    · left; by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · linarith [diagCubic_strictMono_left γ hhi ⟨hz, hle⟩ ⟨hzm_pos, hzm_lt.le⟩ h1]
      · linarith [diagCubic_strictMono_left γ hhi ⟨hzm_pos, hzm_lt.le⟩ ⟨hz, hle⟩ h2]
    · right; by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · linarith [diagCubic_strictAnti_right γ hhi hge hzs_gt.le h1]
      · linarith [diagCubic_strictAnti_right γ hhi hzs_gt.le hge h2]
  · have hzs_pos : 0 < z_s := hz_pk.trans hzs_gt
    have hlt : z_m < z_s := hzm_lt.trans hzs_gt
    have hroot_s : κ * z_s ^ 3 + 2 * z_s ^ 2 - 8 * γ = 0 := hzs_root
    have hroot_m : κ * z_m ^ 3 + 2 * z_m ^ 2 - 8 * γ = 0 := hzm_root
    have hsub_roots : κ * (z_s ^ 2 + z_s * z_m + z_m ^ 2) + 2 * (z_s + z_m) = 0 := by
      have hfac : (z_s - z_m) * (κ * (z_s ^ 2 + z_s * z_m + z_m ^ 2) + 2 * (z_s + z_m)) = 0 := by
        linear_combination hroot_s - hroot_m
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlt.ne')
    have h16 : 16 * γ = -2 * z_m * z_s * (κ * (z_s + z_m) + 2) := by
      linear_combination (z_s + z_m) * hsub_roots - (hroot_s + hroot_m)
    have hS : 0 < (z_s + z_m) ^ 2 * (3 * κ * (z_s + z_m) + 8) := by
      have hsq : 0 < (z_s + z_m) * (-κ * (z_s - z_m) ^ 2) :=
        mul_pos (by linarith) (mul_pos (neg_pos.mpr hhi) (sq_pos_of_pos (sub_pos.mpr hlt)))
      have hid : (z_s + z_m) ^ 2 * (3 * κ * (z_s + z_m) + 8) =
          4 * (z_s + z_m) * (κ * (z_s ^ 2 + z_s * z_m + z_m ^ 2) + 2 * (z_s + z_m)) +
            (z_s + z_m) * (-κ * (z_s - z_m) ^ 2) := by ring
      linarith [hid, hsub_roots, hsq]
    have h16_6k : 0 < 16 + 6 * κ * (z_s + z_m) := by
      have := pos_of_mul_pos_right hS (sq_nonneg _); linarith
    have hE_lin : ∀ z > 0, κ * z ^ 3 + 2 * z ^ 2 - 8 * γ = 0 →
        z + 4 * γ / z + κ / 4 * z ^ 2 = z / 2 + 6 * γ / z := fun z hz hr ↦ by
      field_simp [hz.ne']; linarith
    rw [hE_lin z_m hzm_pos hroot_m, hE_lin z_s hzs_pos hroot_s, ← sub_pos]
    have hdiff : (z_s / 2 + 6 * γ / z_s) - (z_m / 2 + 6 * γ / z_m) =
        (z_s - z_m) * (z_m * z_s - 12 * γ) / (2 * z_m * z_s) := by
      field_simp [hzm_pos.ne', hzs_pos.ne']; ring
    have hnum : 0 < z_m * z_s * (16 + 6 * κ * (z_s + z_m)) :=
      mul_pos (mul_pos hzm_pos hzs_pos) h16_6k
    have hnum4 : 4 * (z_m * z_s - 12 * γ) = z_m * z_s * (16 + 6 * κ * (z_s + z_m)) := by
      linear_combination -3 * h16
    rw [hdiff]; exact div_pos (mul_pos (sub_pos.mpr hlt) (by linarith)) (by positivity)

/-- For $\gamma > 0$ and $\kappa < 0$, `diagCubic γ κ` has two distinct positive roots if and
only if $\kappa_{\mathrm{th}} < \kappa$. -/
theorem diagCubic_two_pos_roots_iff_of_neg {γ κ : ℝ} (hγ : 0 < γ) (hκ : κ < 0) :
    (∃ z₁ z₂ : ℝ, 0 < z₁ ∧ z₁ < z₂ ∧ diagCubic γ κ z₁ = 0 ∧ diagCubic γ κ z₂ = 0) ↔
      kappaThreshold γ < κ := by
  refine ⟨fun ⟨z₁, z₂, hz₁, hlt, hr₁, hr₂⟩ ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt_th | rfl
    · exact (diagCubic_no_pos_root_of_lt_threshold hγ hlt_th hz₁).ne hr₁
    · obtain ⟨_, _, huniq, _⟩ := diagCubic_threshold_double_root hγ
      by_cases h1 : z₁ = 2 * Real.sqrt (3 * γ)
      · exact (huniq z₂ (hz₁.trans hlt) (ne_of_gt (by linarith : 2 * Real.sqrt (3 * γ) < z₂))).ne
          hr₂
      · exact (huniq z₁ hz₁ h1).ne hr₁
  · obtain ⟨zm, zs, hzm, h1, h2, hrm, hrs, _⟩ := diagCubic_two_pos_roots_of_between hγ hgt hκ
    exact ⟨zm, zs, hzm, h1.trans h2, hrm, hrs⟩

/-- For $\gamma > 0$, $\kappa < 0$, and $z_s > 0$, on the sphere $u^2 + v^2 = z_s$ away from
$u^2 = v^2$, `diagHamiltonian γ κ` is bounded below by $E_c = z_s + 4\gamma/z_s + (\kappa/4)z_s^2$.
-/
theorem diagHamiltonian_ge_escape_on_sphere {γ κ z_s : ℝ} (hγ : 0 < γ) (hκ : κ < 0) (hz_s : 0 < z_s)
    {w : PhaseSpace} (hw_bf : posX w ^ 2 ≠ posY w ^ 2) (hw_r : posX w ^ 2 + posY w ^ 2 = z_s) :
    z_s + 4 * γ / z_s + κ / 4 * z_s ^ 2 ≤ diagHamiltonian γ κ w := by
  set δ := (posX w ^ 2 - posY w ^ 2) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_ne_zero (sub_ne_zero.mpr hw_bf)
  have hδ_le : δ ≤ z_s ^ 2 := by dsimp [δ]; rw [← hw_r]; nlinarith [sq_nonneg (posX w * posY w)]
  have h1 : 4 * γ / z_s ≤ 4 * γ * z_s / δ := by rw [div_le_div_iff₀ hz_s hδ_pos]; nlinarith
  have h2 : κ / 4 * z_s ^ 2 ≤ κ / 4 * δ := by nlinarith
  simp only [diagHamiltonian_def, diagPotential_def, hw_r]; dsimp [δ] at h1 h2
  linarith [show 0 ≤ (momX w ^ 2 + momY w ^ 2) / 2 by positivity]

/-- For $\gamma > 0$, $\kappa < 0$, and $z_s > 0$, any continuous barrier-free curve on a
connected time set with `diagHamiltonian γ κ ≤ E < E_c` starting in $u^2 + v^2 < z_s$ remains
trapped in $u^2 + v^2 < z_s$. -/
theorem well_trapped_below_escape {γ κ z_s E : ℝ} (hγ : 0 < γ) (hκ : κ < 0) (hz_s : 0 < z_s)
    (hE : E < z_s + 4 * γ / z_s + κ / 4 * z_s ^ 2) {w : ℝ → PhaseSpace} {s : Set ℝ}
    (hs : IsConnected s) (hcont : ContinuousOn (fun t ↦ (posX (w t), posY (w t))) s)
    (hbf : ∀ t ∈ s, posX (w t) ^ 2 ≠ posY (w t) ^ 2)
    (henergy : ∀ t ∈ s, diagHamiltonian γ κ (w t) ≤ E) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hinit : posX (w t₀) ^ 2 + posY (w t₀) ^ 2 < z_s) :
    posX (w t) ^ 2 + posY (w t) ^ 2 < z_s := by
  by_contra hge; push Not at hge
  have hrad_cont : ContinuousOn (fun τ ↦ posX (w τ) ^ 2 + posY (w τ) ^ 2) s :=
    ((continuous_fst.comp_continuousOn hcont).pow 2).add
      ((continuous_snd.comp_continuousOn hcont).pow 2)
  obtain ⟨τ, hτs, hτ_eq⟩ := (hs.isPreconnected.image _ hrad_cont).Icc_subset
    (Set.mem_image_of_mem _ ht₀) (Set.mem_image_of_mem _ ht) ⟨hinit.le, hge⟩
  linarith [diagHamiltonian_ge_escape_on_sphere hγ hκ hz_s (hbf τ hτs) hτ_eq, henergy τ hτs]

/-- For $\kappa < 0$ and a saddle root $z_s > \max(0, -4/(3\kappa))$ of `diagCubic γ κ`, at every
energy $E > E_c$ the diagonal ray $v = 0, u^2 \ge z_s$ satisfies $V(u, 0) < E$ and forms an
unbounded energetically accessible escape channel. -/
theorem unbounded_diag_channel_above_escape {γ κ z_s E : ℝ} (hκ : κ < 0) (hz_s : 0 < z_s)
    (hgt : -4 / (3 * κ) < z_s) (hroot : diagCubic γ κ z_s = 0)
    (hE : z_s + 4 * γ / z_s + κ / 4 * z_s ^ 2 < E) {u : ℝ} (hu : z_s ≤ u ^ 2) :
    diagPotential γ κ u 0 < E := by
  set z := u ^ 2; have hz : 0 < z := hz_s.trans_le hu
  have hu_ne : u ≠ 0 := by rintro rfl; simp [z] at hz
  have hroot' : 16 * γ = 2 * κ * z_s ^ 3 + 4 * z_s ^ 2 := by
    have : κ * z_s ^ 3 + 2 * z_s ^ 2 - 8 * γ = 0 := hroot; linarith
  have hdiff : (z + 4 * γ / z + κ / 4 * z ^ 2) - (z_s + 4 * γ / z_s + κ / 4 * z_s ^ 2) =
      (z - z_s) ^ 2 * (4 + κ * (z + 2 * z_s)) / (4 * z) := by
    field_simp [hz.ne', hz_s.ne']; linear_combination -(z - z_s) * hroot'
  have h4k : 4 + κ * (z + 2 * z_s) ≤ 0 := by
    have h1 := mul_lt_mul_of_neg_left hgt (by linarith : 3 * κ < 0)
    rw [mul_div_cancel₀ (-4) (by linarith : 3 * κ ≠ 0)] at h1
    nlinarith [mul_le_mul_of_nonpos_left hu hκ.le]
  have hle : z + 4 * γ / z + κ / 4 * z ^ 2 ≤ z_s + 4 * γ / z_s + κ / 4 * z_s ^ 2 := by
    rw [← sub_nonpos, hdiff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h4k)
      (by positivity)
  have hpot : diagPotential γ κ u 0 = z + 4 * γ / z + κ / 4 * z ^ 2 := by
    simp only [diagPotential_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, sub_zero, z]; field_simp [hu_ne]
  linarith

private lemma diagPotential_ge_radial_of_neg {γ κ u v : ℝ} (hγ : 0 < γ) (hκ : κ < 0)
    (huv : u ^ 2 ≠ v ^ 2) (hne : u ≠ 0 ∨ v ≠ 0) :
    let s := u ^ 2 + v ^ 2
    s + 4 * γ / s + κ / 4 * s ^ 2 ≤ diagPotential γ κ u v ∧
      (u ≠ 0 ∧ v ≠ 0 → s + 4 * γ / s + κ / 4 * s ^ 2 < diagPotential γ κ u v) := by
  intro s
  have hs_pos : 0 < s := by
    rcases hne with hu | hv <;> positivity [sq_pos_of_ne_zero ‹_›]
  have hd_ne : (u ^ 2 - v ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr huv)
  have hdiff : diagPotential γ κ u v - (s + 4 * γ / s + κ / 4 * s ^ 2) =
      u ^ 2 * v ^ 2 * (16 * γ / (s * (u ^ 2 - v ^ 2) ^ 2) - κ) := by
    have hs_ne : u ^ 2 + v ^ 2 ≠ 0 := hs_pos.ne'
    rw [diagPotential_def]; dsimp [s]; field_simp [hs_ne, hd_ne]; ring
  have hfac_pos : 0 < 16 * γ / (s * (u ^ 2 - v ^ 2) ^ 2) - κ := by
    have : 0 < 16 * γ / (s * (u ^ 2 - v ^ 2) ^ 2) :=
      div_pos (by positivity) (mul_pos hs_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr huv)))
    linarith
  exact ⟨by rw [← sub_nonneg, hdiff]; exact mul_nonneg (by positivity) hfac_pos.le,
    fun ⟨hu, hv⟩ ↦ by rw [← sub_pos, hdiff]; positivity [sq_pos_of_ne_zero hu,
      sq_pos_of_ne_zero hv]⟩

private lemma radialPotential_sub {γ κ z₀ s : ℝ} (hz₀ : 0 < z₀) (hroot : diagCubic γ κ z₀ = 0)
    (hs : 0 < s) :
    (s + 4 * γ / s + κ / 4 * s ^ 2) - (z₀ + 4 * γ / z₀ + κ / 4 * z₀ ^ 2) =
      (s - z₀) ^ 2 * (4 + κ * (s + 2 * z₀)) / (4 * s) := by
  have hroot' : 16 * γ = 2 * κ * z₀ ^ 3 + 4 * z₀ ^ 2 := by
    have : κ * z₀ ^ 3 + 2 * z₀ ^ 2 - 8 * γ = 0 := hroot; linarith
  field_simp [hs.ne', hz₀.ne']; linear_combination -(s - z₀) * hroot'

private lemma diagPotential_on_axis_eq {γ κ u : ℝ} (hu : u ≠ 0) :
    diagPotential γ κ u 0 = u ^ 2 + 4 * γ / u ^ 2 + κ / 4 * u ^ 4 := by
  simp only [diagPotential_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_zero]; field_simp [hu]

private lemma diagPotential_localMin_axis {γ κ z_m u₀ : ℝ} (hγ : 0 < γ) (hκ : κ < 0)
    (hzm_pos : 0 < z_m) (hzm_lt : z_m < -4 / (3 * κ)) (hroot : diagCubic γ κ z_m = 0)
    (hu₀ : u₀ ^ 2 = z_m) :
    ∃ r > 0, ∀ u v : ℝ, (u - u₀) ^ 2 + v ^ 2 < r ^ 2 → (u, v) ≠ (u₀, 0) →
      diagPotential γ κ u₀ 0 < diagPotential γ κ u v := by
  have hu₀_ne : u₀ ≠ 0 := by rintro rfl; simp at hu₀; linarith
  have hκ_pos : 0 < -κ := neg_pos.mpr hκ
  set sqz := Real.sqrt z_m
  have hsqz_pos : 0 < sqz := Real.sqrt_pos.mpr hzm_pos
  have hsqz2 : sqz ^ 2 = z_m := Real.sq_sqrt hzm_pos.le
  have hu₀_abs : |u₀| = sqz := by rw [← Real.sqrt_sq_eq_abs, hu₀]
  have h3k_pos : 0 < 4 + 3 * κ * z_m := by
    have h1 := mul_lt_mul_of_neg_left hzm_lt (by linarith : 3 * κ < 0)
    rw [mul_div_cancel₀ (-4) (by linarith : 3 * κ ≠ 0)] at h1; linarith
  set δ := 4 + 3 * κ * z_m
  set r := min (sqz / 4) (δ / (6 * (-κ) * sqz))
  have hr_pos : 0 < r := lt_min (by positivity) (div_pos h3k_pos (by positivity))
  refine ⟨r, hr_pos, fun u v huv_ball huv_ne ↦ ?_⟩
  have hu_abs : |u - u₀| < r :=
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [sq_nonneg v]) hr_pos.le)
  have hv_abs : |v| < r :=
    abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith [sq_nonneg (u - u₀)]) hr_pos.le)
  have hu_diff : |u - u₀| < sqz / 4 := hu_abs.trans_le (min_le_left _ _)
  have hv_lt : |v| < sqz / 4 := hv_abs.trans_le (min_le_left _ _)
  have hu_lb : 3 * sqz / 4 < |u| := by linarith [abs_sub_abs_le_abs_sub u₀ u, abs_sub_comm u₀ u]
  have hu_ne : u ≠ 0 := abs_pos.mp (by linarith)
  have hv2_lt : v ^ 2 < z_m / 16 := by nlinarith [sq_abs v, abs_nonneg v]
  have hu2_gt : 9 * z_m / 16 < u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have huv_ne_sq : u ^ 2 ≠ v ^ 2 := by linarith
  set s := u ^ 2 + v ^ 2
  have hs_pos : 0 < s := by positivity [sq_pos_of_ne_zero hu_ne]
  have hu_add_abs : |u + u₀| < 3 * sqz := by
    have h1 : |(u - u₀) + 2 * u₀| ≤ |u - u₀| + |2 * u₀| := abs_add_le _ _
    rw [show (u - u₀) + 2 * u₀ = u + u₀ by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hs_diff_abs : |s - z_m| < 6 * r * sqz := by
    have h1 : |(u - u₀) * (u + u₀)| ≤ r * (3 * sqz) := by
      rw [abs_mul]; exact mul_le_mul hu_abs.le hu_add_abs.le (abs_nonneg _) hr_pos.le
    have h2 : v ^ 2 < r * (3 * sqz) := by nlinarith [sq_abs v, abs_nonneg v]
    have htri := abs_add_le ((u - u₀) * (u + u₀)) (v ^ 2)
    rw [show (u - u₀) * (u + u₀) + v ^ 2 = s - z_m by dsimp [s]; rw [← hu₀]; ring,
      abs_of_nonneg (sq_nonneg v)] at htri
    linarith
  have h4k_pos : 0 < 4 + κ * (s + 2 * z_m) := by
    have h1 : (-κ) * |s - z_m| < (-κ) * (6 * r * sqz) := mul_lt_mul_of_pos_left hs_diff_abs hκ_pos
    have h2 : (-κ) * (6 * r * sqz) ≤ δ := by
      calc (-κ) * (6 * r * sqz) = (6 * (-κ) * sqz) * r := by ring
        _ ≤ (6 * (-κ) * sqz) * (δ / (6 * (-κ) * sqz)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)
    have h4 : 4 + κ * (s + 2 * z_m) = δ - (-κ) * (s - z_m) := by dsimp [δ]; ring
    nlinarith [le_abs_self (s - z_m)]
  obtain ⟨hrad_le, hrad_lt⟩ := diagPotential_ge_radial_of_neg hγ hκ huv_ne_sq (Or.inl hu_ne)
  have hrad_sub := radialPotential_sub hzm_pos hroot hs_pos
  have hrad_ge : z_m + 4 * γ / z_m + κ / 4 * z_m ^ 2 ≤ s + 4 * γ / s + κ / 4 * s ^ 2 := by
    rw [← sub_nonneg,
      hrad_sub]; exact div_nonneg (mul_nonneg (sq_nonneg _) h4k_pos.le) (by positivity)
  rw [show diagPotential γ κ u₀ 0 = z_m + 4 * γ / z_m + κ / 4 * z_m ^ 2 by
    rw [diagPotential_on_axis_eq hu₀_ne, show u₀ ^ 4 = (u₀ ^ 2) ^ 2 by ring, hu₀]]
  by_cases hv0 : v = 0
  · subst hv0
    have hu_add_ne : u + u₀ ≠ 0 := fun h0 ↦ by
      have : u = -u₀ := eq_neg_of_add_eq_zero_left h0
      rw [this, show -u₀ - u₀ = -(2 * u₀) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hu₀_abs] at hu_diff; linarith
    have hs_ne : s - z_m ≠ 0 := by
      rw [show s - z_m = (u - u₀) * (u + u₀) by dsimp [s]; rw [← hu₀]; ring]
      exact mul_ne_zero (sub_ne_zero.mpr (fun h ↦ huv_ne (Prod.ext h rfl))) hu_add_ne
    have hrad_strict : z_m + 4 * γ / z_m + κ / 4 * z_m ^ 2 < s + 4 * γ / s + κ / 4 * s ^ 2 := by
      rw [← sub_pos,
        hrad_sub]; exact div_pos (mul_pos (sq_pos_of_ne_zero hs_ne) h4k_pos) (by positivity)
    exact hrad_strict.trans_le hrad_le
  · exact hrad_ge.trans_lt (hrad_lt ⟨hu_ne, hv0⟩)

/-- For $\gamma > 0$ and $\kappa_{\mathrm{th}} < \kappa < 0$, if $0 < z_m < -4/(3\kappa)$ is the
smaller positive root of `diagCubic γ κ`, then each of the four points $(\pm\sqrt{z_m}, 0)$ and
$(0, \pm\sqrt{z_m})$ is a strict 2D local minimum of `diagPotential γ κ`. -/
theorem diagPotential_localMin_at_zm {γ κ z_m u₀ v₀ : ℝ} (hγ : 0 < γ) (hκ : κ < 0)
    (hzm_pos : 0 < z_m) (hzm_lt : z_m < -4 / (3 * κ)) (hroot : diagCubic γ κ z_m = 0)
    (hpt : (u₀ ^ 2 = z_m ∧ v₀ = 0) ∨ (u₀ = 0 ∧ v₀ ^ 2 = z_m)) :
    ∃ r > 0, ∀ u v : ℝ, (u - u₀) ^ 2 + (v - v₀) ^ 2 < r ^ 2 → (u, v) ≠ (u₀, v₀) →
      diagPotential γ κ u₀ v₀ < diagPotential γ κ u v := by
  rcases hpt with ⟨hu₀, rfl⟩ | ⟨rfl, hv₀⟩
  · simpa using diagPotential_localMin_axis hγ hκ hzm_pos hzm_lt hroot hu₀
  · obtain ⟨r, hr, hmin⟩ := diagPotential_localMin_axis hγ hκ hzm_pos hzm_lt hroot hv₀
    refine ⟨r, hr, fun u v huv_ball huv_ne ↦ ?_⟩
    rw [diagPotential_symm γ κ 0 v₀, diagPotential_symm γ κ u v]
    exact hmin v u (by linarith)
      (fun h ↦ huv_ne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))

private lemma diagPotential_transverse_sub {γ κ z_s u₀ v : ℝ} (hz_s : 0 < z_s)
    (hroot : diagCubic γ κ z_s = 0) (hu₀ : u₀ ^ 2 = z_s) (hv2 : v ^ 2 < z_s) :
    diagPotential γ κ u₀ v - diagPotential γ κ u₀ 0 =
      v ^ 2 * (4 * z_s ^ 2 * (4 + κ * z_s) - 3 * z_s * (4 - κ * z_s) * v ^ 2 +
        4 * (1 - κ * z_s) * v ^ 4 + κ * v ^ 6) / (4 * (z_s - v ^ 2) ^ 2) := by
  have hsub : z_s - v ^ 2 ≠ 0 := (sub_pos.mpr hv2).ne'
  have hroot' : 16 * γ = 2 * κ * z_s ^ 3 + 4 * z_s ^ 2 := by
    have : κ * z_s ^ 3 + 2 * z_s ^ 2 - 8 * γ = 0 := hroot; linarith
  simp only [diagPotential_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_zero]
  rw [hu₀]; field_simp [hsub, hz_s.ne']; linear_combination v ^ 2 * (3 * z_s - v ^ 2) * hroot'

/-- For $\gamma > 0$ and $\kappa_{\mathrm{th}} < \kappa < 0$ with saddle root $z_s > -4/(3\kappa)$,
$(\pm\sqrt{z_s}, 0)$ is a nondegenerate 2D saddle of `diagPotential γ κ`: strict local max on
$v = 0$, strict local min on $u = u_0$, with $\partial_{uu} V < 0 < \partial_{vv} V$. -/
theorem diagPotential_saddle_at_zs {γ κ z_s u₀ : ℝ} (hγ : 0 < γ) (hκ : κ < 0)
    (hzs_gt : -4 / (3 * κ) < z_s) (hroot : diagCubic γ κ z_s = 0) (hu₀ : u₀ ^ 2 = z_s) :
    (∃ r > 0, ∀ u : ℝ, |u - u₀| < r → u ≠ u₀ → diagPotential γ κ u 0 < diagPotential γ κ u₀ 0) ∧
    (∃ r > 0, ∀ v : ℝ, |v| < r → v ≠ 0 → diagPotential γ κ u₀ 0 < diagPotential γ κ u₀ v) ∧
    HasDerivAt (fun u ↦ deriv (fun x ↦ diagPotential γ κ x 0) u) (2 * (3 * κ * z_s + 4)) u₀ ∧
    HasDerivAt (fun v ↦ deriv (fun y ↦ diagPotential γ κ u₀ y) v) (2 * (4 + κ * z_s)) 0 ∧
    HasDerivAt (fun v ↦ deriv (fun x ↦ diagPotential γ κ x v) u₀) 0 0 ∧
    2 * (3 * κ * z_s + 4) < 0 ∧ 0 < 2 * (4 + κ * z_s) := by
  have hκ_pos : 0 < -κ := neg_pos.mpr hκ
  have hzs_pos : 0 < z_s := (div_pos_of_neg_of_neg (by norm_num) (by linarith)).trans hzs_gt
  have hu₀_ne : u₀ ≠ 0 := by rintro rfl; simp at hu₀; linarith
  have h3k_neg : 3 * κ * z_s + 4 < 0 := by
    have h1 := mul_lt_mul_of_neg_left hzs_gt (by linarith : 3 * κ < 0)
    rw [mul_div_cancel₀ (-4) (by linarith : 3 * κ ≠ 0)] at h1; linarith
  have hroot' : κ * z_s ^ 3 + 2 * z_s ^ 2 - 8 * γ = 0 := hroot
  have h2k_pos : 0 < 2 + κ * z_s :=
    pos_of_mul_pos_right (by linarith : 0 < z_s ^ 2 * (2 + κ * z_s)) (sq_nonneg z_s)
  have h4k_pos : 0 < 4 + κ * z_s := by linarith
  have hu₀_val : diagPotential γ κ u₀ 0 = z_s + 4 * γ / z_s + κ / 4 * z_s ^ 2 := by
    rw [diagPotential_on_axis_eq hu₀_ne, show u₀ ^ 4 = (u₀ ^ 2) ^ 2 by ring, hu₀]
  let U : Set ℝ := {v : ℝ | v ^ 2 ≠ u₀ ^ 2}
  have hU_open : IsOpen U := isOpen_ne_fun (continuous_pow 2) continuous_const
  have hU_mem : (0 : ℝ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact (pow_ne_zero 2 hu₀_ne).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · set sqz := Real.sqrt z_s; have hsqz_pos : 0 < sqz := Real.sqrt_pos.mpr hzs_pos
    have hu₀_abs : |u₀| = sqz := by rw [← Real.sqrt_sq_eq_abs, hu₀]
    set δ₁ := -(4 + 3 * κ * z_s); have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
    set r₁ := min (sqz / 2) (δ₁ / (3 * (-κ) * sqz))
    have hr₁_pos : 0 < r₁ := lt_min (by positivity) (div_pos hδ₁_pos (by positivity))
    refine ⟨r₁, hr₁_pos, fun u hu_abs hu_ne_u₀ ↦ ?_⟩
    have hu_diff : |u - u₀| < sqz / 2 := hu_abs.trans_le (min_le_left _ _)
    have hu_lb : sqz / 2 < |u| := by linarith [abs_sub_abs_le_abs_sub u₀ u, abs_sub_comm u₀ u]
    have hu_ne : u ≠ 0 := abs_pos.mp (by linarith)
    have hu_add_abs : |u + u₀| < 3 * sqz := by
      have h1 : |(u - u₀) + 2 * u₀| ≤ |u - u₀| + |2 * u₀| := abs_add_le _ _
      rw [show (u - u₀) + 2 * u₀ = u + u₀ by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith
    have hu_add_ne : u + u₀ ≠ 0 := fun h0 ↦ by
      have : u = -u₀ := eq_neg_of_add_eq_zero_left h0
      rw [this, show -u₀ - u₀ = -(2 * u₀) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hu₀_abs] at hu_diff; linarith
    have hu2_ne : u ^ 2 - z_s ≠ 0 := by
      rw [← hu₀, show u ^ 2 - u₀ ^ 2 = (u - u₀) * (u + u₀) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hu_ne_u₀) hu_add_ne
    have h4k_neg : 4 + κ * (u ^ 2 + 2 * z_s) < 0 := by
      have h1 : |u ^ 2 - z_s| < r₁ * (3 * sqz) := by
        calc |u ^ 2 - z_s| = |u - u₀| * |u + u₀| := by
              rw [← hu₀, show u ^ 2 - u₀ ^ 2 = (u - u₀) * (u + u₀) by ring, abs_mul]
          _ ≤ r₁ * |u + u₀| := mul_le_mul_of_nonneg_right hu_abs.le (abs_nonneg _)
          _ < r₁ * (3 * sqz) := mul_lt_mul_of_pos_left hu_add_abs hr₁_pos
      have h2 : (-κ) * (r₁ * (3 * sqz)) ≤ δ₁ := by
        calc (-κ) * (r₁ * (3 * sqz)) = (3 * (-κ) * sqz) * r₁ := by ring
          _ ≤ (3 * (-κ) * sqz) * (δ₁ / (3 * (-κ) * sqz)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = δ₁ := mul_div_cancel₀ _ (by positivity)
      have h3 : (-κ) * |u ^ 2 - z_s| < δ₁ := (mul_lt_mul_of_pos_left h1 hκ_pos).trans_le h2
      have h4 : 4 + κ * (u ^ 2 + 2 * z_s) = -δ₁ - (-κ) * (u ^ 2 - z_s) := by dsimp [δ₁]; ring
      nlinarith [neg_le_abs (u ^ 2 - z_s)]
    rw [hu₀_val, diagPotential_on_axis_eq hu_ne, show u ^ 4 = (u ^ 2) ^ 2 by ring, ← sub_neg,
      radialPotential_sub hzs_pos hroot (sq_pos_of_ne_zero hu_ne)]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hu2_ne) h4k_neg)
      (by positivity)
  · have h4mk_pos : 0 < 4 - κ * z_s := by nlinarith
    set b := min (z_s / 2) (z_s * (4 + κ * z_s) / (4 - κ * z_s))
    have hb_pos : 0 < b := lt_min (by positivity) (div_pos (mul_pos hzs_pos h4k_pos) h4mk_pos)
    refine ⟨Real.sqrt b, Real.sqrt_pos.mpr hb_pos, fun v hv_abs hv_ne ↦ ?_⟩
    have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
    have hv2_lt_b : v ^ 2 < b := by
      have := Real.sq_sqrt hb_pos.le; nlinarith [sq_abs v, abs_nonneg v]
    have hv2_lt_zs : v ^ 2 < z_s := lt_of_lt_of_le hv2_lt_b ((min_le_left _ _).trans (by linarith))
    have hlead_pos : 0 < 4 * z_s ^ 2 * (4 + κ * z_s) - 3 * z_s * (4 - κ * z_s) * v ^ 2 := by
      have h1 := (le_div_iff₀ h4mk_pos).mp (hv2_lt_b.le.trans (min_le_right _ _))
      nlinarith [mul_pos (sq_pos_of_pos hzs_pos) h4k_pos]
    have htail_nonneg : 0 ≤ 4 * (1 - κ * z_s) * v ^ 4 + κ * v ^ 6 := by
      have h1 : κ * z_s ≤ κ * v ^ 2 := mul_le_mul_of_nonpos_left hv2_lt_zs.le hκ.le
      rw [show 4 * (1 - κ * z_s) * v ^ 4 + κ * v ^ 6 =
        v ^ 4 * (4 - 4 * κ * z_s + κ * v ^ 2) by ring]
      exact mul_nonneg (by positivity) (by nlinarith)
    have hden_pos : 0 < 4 * (z_s - v ^ 2) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_pos.mpr hv2_lt_zs).ne')
    rw [← sub_pos, diagPotential_transverse_sub hzs_pos hroot hu₀ hv2_lt_zs]
    exact div_pos (mul_pos hv2_pos (by linarith)) hden_pos
  · have h_ev : (fun u ↦ deriv (fun x ↦ diagPotential γ κ x 0) u) =ᶠ[nhds u₀]
        (fun u ↦ 2 * u + (-8 * γ) * (u ^ 3)⁻¹ + κ * u ^ 3) := by
      refine eventually_nhds_iff.mpr ⟨{u : ℝ | u ≠ 0}, fun u (hu : u ≠ 0) ↦ ?_, isOpen_ne, hu₀_ne⟩
      dsimp only; rw [(hasDerivAt_diagPotential_fst γ κ u 0 (by simp [hu])).deriv]
      field_simp [hu]; ring
    have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 u₀ := by simpa using (hasDerivAt_id u₀).const_mul 2
    have hd2 : HasDerivAt (fun u : ℝ ↦ (-8 * γ) * (u ^ 3)⁻¹)
        ((-8 * γ) * (-(3 * u₀ ^ 2) / (u₀ ^ 3) ^ 2)) u₀ := by
      simpa [Nat.cast_ofNat] using
        ((hasDerivAt_pow 3 u₀).inv (pow_ne_zero 3 hu₀_ne)).const_mul (-8 * γ)
    have hd3 : HasDerivAt (fun u : ℝ ↦ κ * u ^ 3) (κ * (3 * u₀ ^ 2)) u₀ := by
      simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 u₀).const_mul κ
    refine ((hd1.add hd2).add hd3).congr_of_eventuallyEq h_ev |>.congr_deriv ?_
    have h4 : u₀ ^ 4 = z_s ^ 2 := by rw [show u₀ ^ 4 = (u₀ ^ 2) ^ 2 by ring, hu₀]
    have h6 : u₀ ^ 6 = z_s ^ 3 := by rw [show u₀ ^ 6 = (u₀ ^ 2) ^ 3 by ring, hu₀]
    field_simp [hu₀_ne]; rw [h4, h6]; linear_combination -3 * hroot'
  · let h : ℝ → ℝ := fun v ↦
      2 + 8 * γ * (3 * u₀ ^ 2 + v ^ 2) / (u₀ ^ 2 - v ^ 2) ^ 3 - κ * (u₀ ^ 2 - v ^ 2)
    have h_ev : (fun v ↦ deriv (fun y ↦ diagPotential γ κ u₀ y) v) =ᶠ[nhds 0]
        (fun v ↦ v * h v) := by
      refine eventually_nhds_iff.mpr ⟨U, fun v (hv : v ^ 2 ≠ u₀ ^ 2) ↦ ?_, hU_open, hU_mem⟩
      dsimp only; rw [(hasDerivAt_diagPotential_snd γ κ u₀ v hv.symm).deriv]; dsimp [h]; ring
    have hd_v2 : DifferentiableAt ℝ (fun v : ℝ ↦ v ^ 2) 0 := differentiableAt_pow 2
    have hd_h : DifferentiableAt ℝ h 0 :=
      ((differentiableAt_const 2).add ((((differentiableAt_const _).add hd_v2).const_mul _).div
        (((differentiableAt_const _).sub hd_v2).pow 3) (by simp [hu₀_ne]))).sub
        (((differentiableAt_const _).sub hd_v2).const_mul κ)
    refine ((hasDerivAt_id 0).mul hd_h.hasDerivAt).congr_of_eventuallyEq h_ev |>.congr_deriv ?_
    simp only [one_mul, zero_mul, add_zero, h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, hu₀]
    field_simp [hzs_pos.ne']; linear_combination -3 * hroot'
  · let φ : ℝ → ℝ := fun w ↦
      2 * u₀ - 8 * γ * u₀ * (u₀ ^ 2 + 3 * w) / (u₀ ^ 2 - w) ^ 3 + κ * u₀ * (u₀ ^ 2 - w)
    have h_ev : (fun v ↦ deriv (fun x ↦ diagPotential γ κ x v) u₀) =ᶠ[nhds 0]
        (fun v ↦ φ (v ^ 2)) := by
      refine eventually_nhds_iff.mpr ⟨U, fun v (hv : v ^ 2 ≠ u₀ ^ 2) ↦ ?_, hU_open, hU_mem⟩
      dsimp only; rw [(hasDerivAt_diagPotential_fst γ κ u₀ v hv.symm).deriv]
    have hd_φ : DifferentiableAt ℝ φ 0 :=
      ((differentiableAt_const _).sub ((((differentiableAt_const _).add
        (differentiableAt_id.const_mul 3)).const_mul _).div
        (((differentiableAt_const _).sub differentiableAt_id).pow 3) (by simp [hu₀_ne]))).add
        (((differentiableAt_const _).sub differentiableAt_id).const_mul _)
    have hd_φ' : HasDerivAt φ (deriv φ 0) ((0 : ℝ) ^ 2) := by
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num]; exact hd_φ.hasDerivAt
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact ((HasDerivAt.comp (h₂ := φ) (h := fun v : ℝ ↦ v ^ 2) (0 : ℝ) hd_φ' hsq).congr_deriv
      (mul_zero _)).congr_of_eventuallyEq h_ev

/-- Anti-diagonal counterpart of `diagPotential_saddle_at_zs` on $u = 0$ at $(0, \pm\sqrt{z_s})$. -/
theorem diagPotential_saddle_at_zs_antidiag {γ κ z_s v₀ : ℝ} (hγ : 0 < γ) (hκ : κ < 0)
    (hzs_gt : -4 / (3 * κ) < z_s) (hroot : diagCubic γ κ z_s = 0) (hv₀ : v₀ ^ 2 = z_s) :
    (∃ r > 0, ∀ v : ℝ, |v - v₀| < r → v ≠ v₀ → diagPotential γ κ 0 v < diagPotential γ κ 0 v₀) ∧
    (∃ r > 0, ∀ u : ℝ, |u| < r → u ≠ 0 → diagPotential γ κ 0 v₀ < diagPotential γ κ u v₀) ∧
    HasDerivAt (fun v ↦ deriv (fun y ↦ diagPotential γ κ 0 y) v) (2 * (3 * κ * z_s + 4)) v₀ ∧
    HasDerivAt (fun u ↦ deriv (fun x ↦ diagPotential γ κ x v₀) u) (2 * (4 + κ * z_s)) 0 ∧
    HasDerivAt (fun u ↦ deriv (fun y ↦ diagPotential γ κ u y) v₀) 0 0 ∧
    2 * (3 * κ * z_s + 4) < 0 ∧ 0 < 2 * (4 + κ * z_s) := by
  obtain ⟨⟨r1, hr1, hmax⟩, ⟨r2, hr2, hmin⟩, hd1, hd2, hmix, hneg, hpos⟩ :=
    diagPotential_saddle_at_zs hγ hκ hzs_gt hroot hv₀
  refine ⟨⟨r1, hr1, fun v hv hne ↦ ?_⟩, ⟨r2, hr2, fun u hu hne ↦ ?_⟩, ?_, ?_, ?_, hneg, hpos⟩
  · rw [diagPotential_symm γ κ 0 v, diagPotential_symm γ κ 0 v₀]; exact hmax v hv hne
  · rw [diagPotential_symm γ κ 0 v₀, diagPotential_symm γ κ u v₀]; exact hmin u hu hne
  · rwa [show (fun y ↦ diagPotential γ κ 0 y) = fun y ↦ diagPotential γ κ y 0 from
      funext fun y ↦ diagPotential_symm γ κ 0 y]
  · rwa [show (fun x ↦ diagPotential γ κ x v₀) = fun x ↦ diagPotential γ κ v₀ x from
      funext fun x ↦ diagPotential_symm γ κ x v₀]
  · rwa [show (fun u ↦ deriv (fun y ↦ diagPotential γ κ u y) v₀) =
        fun u ↦ deriv (fun x ↦ diagPotential γ κ x u) v₀ from
      funext fun u ↦ congrArg (fun f ↦ deriv f v₀) (funext fun y ↦ diagPotential_symm γ κ u y)]

/-! ### Free-barrier regime $\gamma = 0$ -/

/-- For $\gamma = 0$ and $\kappa > 0$, $(0, 0)$ is the unique stationary point of
$V(u, v) = u^2 + v^2 + (\kappa/4)(u^2 - v^2)^2$. -/
theorem diagPotential_zero_gamma_crit_iff {κ u v : ℝ} (hκ : 0 < κ) :
    2 * u + κ * u * (u ^ 2 - v ^ 2) = 0 ∧ 2 * v - κ * v * (u ^ 2 - v ^ 2) = 0 ↔
      u = 0 ∧ v = 0 := by
  constructor
  · rintro ⟨hu, hv⟩
    have hu' : u * (2 + κ * (u ^ 2 - v ^ 2)) = 0 := by linarith
    have hv' : v * (2 - κ * (u ^ 2 - v ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hu' with rfl | _ <;> rcases mul_eq_zero.mp hv' with rfl | _
    · exact ⟨rfl, rfl⟩
    · nlinarith [sq_nonneg v]
    · nlinarith [sq_nonneg u]
    · linarith
  · rintro ⟨rfl, rfl⟩; simp

/-- For $\gamma = 0$ and $\kappa \ge 0$, $E_{\min} = 0$ is the global minimum of
`ttwHamiltonian 0 κ`. -/
theorem ttwHamiltonian_zero_gamma_ge_zero {κ : ℝ} (hκ : 0 ≤ κ) (z : PhaseSpace) :
    0 ≤ ttwHamiltonian 0 κ z := by
  simp only [ttwHamiltonian_def, zero_div, add_zero]; positivity

/-- For $\gamma = 0$ and $\kappa > 0$, all sublevel sets of `ttwHamiltonian 0 κ` are bounded. -/
theorem isBounded_sublevel_zero_gamma_of_pos {κ E : ℝ} (hκ : 0 < κ) :
    Bornology.IsBounded {z : PhaseSpace | ttwHamiltonian 0 κ z ≤ E} := by
  refine isBounded_sublevel_of_quad_bound (le_max_right E 0) (fun z hz ↦ ?_)
  have hle : ttwHamiltonian 0 κ z ≤ E := hz
  have hdef := ttwHamiltonian_def 0 κ z; simp only [zero_div, add_zero] at hdef
  have hq : 0 ≤ κ * posX z ^ 2 * posY z ^ 2 := by positivity
  linarith [le_max_left E 0]

/-- For $\gamma = 0$ and $\kappa < 0$, the stationary points of $V(u, v)$ are $(0, 0)$ together
with the four saddles $(\pm\sqrt{2/|\kappa|}, 0)$ and $(0, \pm\sqrt{2/|\kappa|})$. -/
theorem diagPotential_zero_gamma_saddle_crit_iff {κ u v : ℝ} (hκ : κ < 0) :
    2 * u + κ * u * (u ^ 2 - v ^ 2) = 0 ∧ 2 * v - κ * v * (u ^ 2 - v ^ 2) = 0 ↔
      (u = 0 ∧ v = 0) ∨ (u ^ 2 = 2 / |κ| ∧ v = 0) ∨ (u = 0 ∧ v ^ 2 = 2 / |κ|) := by
  have habs : |κ| = -κ := abs_of_neg hκ
  constructor
  · rintro ⟨hu, hv⟩
    have hu' : u * (2 + κ * (u ^ 2 - v ^ 2)) = 0 := by linarith
    have hv' : v * (2 - κ * (u ^ 2 - v ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hu' with rfl | _ <;> rcases mul_eq_zero.mp hv' with rfl | _
    · exact Or.inl ⟨rfl, rfl⟩
    · right; right; refine ⟨rfl, ?_⟩; rw [habs, eq_div_iff (by linarith)]; linarith
    · right; left; refine ⟨?_, rfl⟩; rw [habs, eq_div_iff (by linarith)]; linarith
    · linarith
  · rintro (⟨rfl, rfl⟩ | ⟨hu2, rfl⟩ | ⟨rfl, hv2⟩)
    · simp
    · have h1 : κ * u ^ 2 + 2 = 0 := by rw [habs, eq_div_iff (by linarith)] at hu2; linarith
      exact ⟨by linear_combination u * h1, by simp⟩
    · have h1 : κ * v ^ 2 + 2 = 0 := by rw [habs, eq_div_iff (by linarith)] at hv2; linarith
      exact ⟨by simp, by linear_combination v * h1⟩

/-- For $\gamma = 0$ and $\kappa < 0$, $(0, 0)$ is a strict local minimum of `diagPotential 0 κ`
on the disk $u^2 + v^2 < 2 / |\kappa|$. -/
theorem diagPotential_zero_gamma_local_min {κ u v : ℝ} (hκ : κ < 0) (hne : u ≠ 0 ∨ v ≠ 0)
    (hr : u ^ 2 + v ^ 2 < 2 / |κ|) : diagPotential 0 κ 0 0 < diagPotential 0 κ u v := by
  have habs : |κ| = -κ := abs_of_neg hκ
  have hpos : 0 < u ^ 2 + v ^ 2 := by rcases hne with h | h <;> positivity [sq_pos_of_ne_zero h]
  have hbound : |κ| * (u ^ 2 + v ^ 2) < 2 := by rw [lt_div_iff₀ (abs_pos.mpr hκ.ne)] at hr; linarith
  have hdiff_le : (u ^ 2 - v ^ 2) ^ 2 ≤ (u ^ 2 + v ^ 2) ^ 2 := by nlinarith [sq_nonneg (u * v)]
  simp only [diagPotential_def, zero_mul, mul_zero, zero_div, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]; nlinarith [habs]

/-- For $\gamma = 0$ and $\kappa < 0$, the four saddle points $(\pm\sqrt{2/|\kappa|}, 0)$ and
$(0, \pm\sqrt{2/|\kappa|})$ have escape energy $E_c = 1 / |\kappa|$. -/
theorem diagPotential_zero_gamma_saddle_energy {κ u v : ℝ} (hκ : κ < 0)
    (huv : (u ^ 2 = 2 / |κ| ∧ v = 0) ∨ (u = 0 ∧ v ^ 2 = 2 / |κ|)) :
    diagPotential 0 κ u v = 1 / |κ| := by
  have habs : |κ| = -κ := abs_of_neg hκ
  rcases huv with ⟨h, rfl⟩ | ⟨rfl, h⟩ <;>
    (simp only [diagPotential_def, zero_mul, mul_zero, zero_div, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_sub, even_two,
      Even.neg_pow]; rw [h, habs]; field_simp [show -κ ≠ 0 by linarith]; ring)

private lemma continuous_ttwHamiltonian_zero_gamma (κ : ℝ) :
    Continuous (ttwHamiltonian 0 κ) := by
  have heq : ttwHamiltonian 0 κ = fun z ↦
      (momX z ^ 2 + momY z ^ 2) / 2 + (posX z ^ 2 + posY z ^ 2) +
        κ * posX z ^ 2 * posY z ^ 2 := funext fun z ↦ by simp [ttwHamiltonian_def]
  have hX : Continuous posX := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst
  have hY : Continuous posY := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_fst
  have hPX : Continuous momX := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd
  have hPY : Continuous momY := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd
  rw [heq]; fun_prop

/-- For $\gamma = 0$ and $\kappa > 0$, all sublevel sets of `ttwHamiltonian 0 κ` are compact. -/
theorem isCompact_sublevel_zero_gamma_of_pos {κ E : ℝ} (hκ : 0 < κ) :
    IsCompact {z : PhaseSpace | ttwHamiltonian 0 κ z ≤ E} :=
  Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_le (continuous_ttwHamiltonian_zero_gamma κ) continuous_const,
      isBounded_sublevel_zero_gamma_of_pos hκ⟩

/-- For $\gamma = 0$ and $\kappa > 0$, all energy surfaces of `ttwHamiltonian 0 κ` are compact. -/
theorem isCompact_energySurface_zero_gamma_of_pos {κ E : ℝ} (hκ : 0 < κ) :
    IsCompact {z : PhaseSpace | ttwHamiltonian 0 κ z = E} :=
  (isCompact_sublevel_zero_gamma_of_pos hκ).of_isClosed_subset
    (isClosed_eq (continuous_ttwHamiltonian_zero_gamma κ) continuous_const) (fun _ hz ↦ le_of_eq hz)

/-- For $\gamma = 0$ and $\kappa < 0$, on the circle $u^2 + v^2 = 2 / |\kappa|$,
`diagHamiltonian 0 κ` is bounded below by the critical escape energy $E_c = 1 / |\kappa|$. -/
theorem diagHamiltonian_zero_gamma_ge_escape_on_sphere {κ : ℝ} (hκ : κ < 0) {w : PhaseSpace}
    (hw_r : posX w ^ 2 + posY w ^ 2 = 2 / |κ|) :
    1 / |κ| ≤ diagHamiltonian 0 κ w := by
  have habs : |κ| = -κ := abs_of_neg hκ
  rw [habs] at hw_r ⊢
  have hdiff_le : (posX w ^ 2 - posY w ^ 2) ^ 2 ≤ (2 / -κ) ^ 2 := by
    rw [← hw_r]; nlinarith [sq_nonneg (posX w * posY w)]
  have hquart : -1 / -κ ≤ κ / 4 * (posX w ^ 2 - posY w ^ 2) ^ 2 := by
    have h1 : κ / 4 * (2 / -κ) ^ 2 ≤ κ / 4 * (posX w ^ 2 - posY w ^ 2) ^ 2 :=
      mul_le_mul_of_nonpos_left hdiff_le (by linarith)
    have h2 : κ / 4 * (2 / -κ) ^ 2 = -1 / -κ := by field_simp [show -κ ≠ 0 by linarith]; ring
    linarith
  have hsum : 1 / -κ = 2 / -κ + -1 / -κ := by ring
  simp only [diagHamiltonian_def, diagPotential_def, zero_mul, mul_zero, zero_div, add_zero, hw_r]
  linarith [show 0 ≤ (momX w ^ 2 + momY w ^ 2) / 2 by positivity]

/-- For $\gamma = 0$ and $\kappa < 0$, any continuous curve on a connected time set with
`diagHamiltonian 0 κ ≤ E < 1 / |κ|` starting inside $u^2 + v^2 < 2 / |\kappa|$ remains
trapped in $u^2 + v^2 < 2 / |\kappa|$. -/
theorem well_trapped_zero_gamma_below_escape {κ E : ℝ} (hκ : κ < 0) (hE : E < 1 / |κ|)
    {w : ℝ → PhaseSpace} {s : Set ℝ} (hs : IsConnected s)
    (hcont : ContinuousOn (fun t ↦ (posX (w t), posY (w t))) s)
    (henergy : ∀ t ∈ s, diagHamiltonian 0 κ (w t) ≤ E) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hinit : posX (w t₀) ^ 2 + posY (w t₀) ^ 2 < 2 / |κ|) :
    posX (w t) ^ 2 + posY (w t) ^ 2 < 2 / |κ| := by
  by_contra hge; push Not at hge
  have hrad_cont : ContinuousOn (fun τ ↦ posX (w τ) ^ 2 + posY (w τ) ^ 2) s :=
    ((continuous_fst.comp_continuousOn hcont).pow 2).add
      ((continuous_snd.comp_continuousOn hcont).pow 2)
  obtain ⟨τ, hτs, hτ_eq⟩ := (hs.isPreconnected.image _ hrad_cont).Icc_subset
    (Set.mem_image_of_mem _ ht₀) (Set.mem_image_of_mem _ ht) ⟨hinit.le, hge⟩
  linarith [diagHamiltonian_zero_gamma_ge_escape_on_sphere hκ hτ_eq, henergy τ hτs]

/-- For $\gamma = 0$ and $\kappa < 0$, at every energy $E > 1 / |\kappa|$ the diagonal ray
$v = 0, u^2 \ge 2 / |\kappa|$ satisfies $V(u, 0) < E$ and forms an unbounded energetically
accessible escape channel. -/
theorem unbounded_diag_channel_zero_gamma_above_escape {κ E : ℝ} (hκ : κ < 0)
    (hE : 1 / |κ| < E) {u : ℝ} (hu : 2 / |κ| ≤ u ^ 2) :
    diagPotential 0 κ u 0 < E := by
  rw [abs_of_neg hκ] at hu hE
  have h2 : 2 + κ * u ^ 2 ≤ 0 := by linarith [(div_le_iff₀ (by linarith : 0 < -κ)).mp hu]
  have hdiff : diagPotential 0 κ u 0 - 1 / -κ = (u ^ 2 - 2 / -κ) * (2 + κ * u ^ 2) / 4 := by
    simp only [diagPotential_def, zero_mul, mul_zero, zero_div, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]; field_simp [hκ.ne]; ring
  have hle : diagPotential 0 κ u 0 ≤ 1 / -κ := sub_nonpos.mp (hdiff ▸
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h2)
      (by norm_num))
  linarith

end Papers.arxiv_2606_22322
