module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30276.VariationalDynamics
public import Papers.arxiv_2606_30276.InterferingPropagator
public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bose-Hubbard SCS-TDVP Equations, Mean-Field Limit, and Global Bloch-Sphere Flow

Formalizes Sections 2.2 (`RESUMBIT.tex`, lines 189, 192–194), 3 (`RESUMBIT.tex`, lines 214,
224–227, 233–239), 3.1 (`RESUMBIT.tex`, lines 270–272), 3.2 (`RESUMBIT.tex`, lines 385–389), and
4 (`RESUMBIT.tex`, line 433) of *Action on the Sphere: An Interfering Mean-Field Propagator for the
Bose-Hubbard Dimer* (`arXiv:2606.30276v2`):

* Constant-shift invariance (`diracFrenkel_sub_const_id`, `sphere_tdvp_sub_const_id`,
  `RESUMBIT.tex`, line 189) and the explicit Bose-Hubbard SCS-TDVP equations (`bh_tdvp_eoms`,
  `bh_tdvp_eoms_shifted`, `RESUMBIT.tex`, lines 192–194).
* The mean-field Hamiltonian `bhMeanFieldHam` (`RESUMBIT.tex`, line 233), large-$j$ convergence
  `tendsto_sphereCoherentExp_boseHubbardHam_div` (`RESUMBIT.tex`, line 214), Hamiltonian equations
  `bhMeanFieldEOM_iff` (`RESUMBIT.tex`, lines 224–227, 237–239), and verification that `kerrZ`,
  `kerrPhi`, `kerrAmp` solve the $\varepsilon = \nu = 0$ system (`kerr_meanField_solves_eoms`,
  `RESUMBIT.tex`, lines 270–272).
* Global smooth Bloch-sphere vector field `bhBlochVectorField` on `EuclideanSpace ℝ (Fin 3)`,
  orthogonality and norm conservation (`inner_self_bhBlochVectorField`, `bhBloch_norm_const`),
  global existence and uniqueness (`existsUnique_globalForward_bhBloch`) via
  `ODE.existsUnique_globalForwardODESol_of_compact_trap` from
  `PaperLib.Analysis.ODE.CompactExit`, conserved mean-field energy `bhBlochEnergy`
  (`bhBlochEnergy_const`), and bidirectional bridges on $z \in (-1, 1)$ (`sphereEOM_to_bhBloch`,
  `bhBloch_to_sphereEOM`).
* Classification of the four fixed points of `bhBlochVectorField 0 ν κ` on the unit sphere for
  $2\kappa > \nu > 0$ (`bhBlochVectorField_eq_zero_iff_of_mem_sphere`, `RESUMBIT.tex`, lines
  385–389, line 387) and their tangent-plane Jacobian determinants (`bhBlochTangentDet`,
  `RESUMBIT.tex`, lines 385–389).
* Forward invariance and dynamical disconnection of the positive and negative classical
  self-trapping islands `bhSelfTrappingIslandPos` and `bhSelfTrappingIslandNeg` for
  $\varepsilon = 0$, $2\kappa > \nu > 0$ (`bhSelfTrappingIslandPos_nonempty`,
  `bhSelfTrappingIslandNeg_nonempty`, `bhBlochEnergy_le_of_equator`,
  `bhSelfTrappingIsland_forwardInvariant`, `RESUMBIT.tex`, line 433).

All results hold under standard Lean axioms.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_30276

/-! ### 1. Bose-Hubbard SCS-TDVP Equations and Constant Energy Shift -/

private lemma hasDerivAt_bhPotential_z (a b c d φ : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun w ↦ a * w + b * Real.cos φ * Real.sqrt (1 - w ^ 2) + c * w ^ 2 + d)
      (a - b * z * Real.cos φ / Real.sqrt (1 - z ^ 2) + 2 * c * z) z := by
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hr_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr h1mz2
  have hsq : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z) using 1; ring
  have hsqrt : HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) (-z / Real.sqrt (1 - z ^ 2)) z :=
    (hsq.sqrt h1mz2.ne').congr_deriv (by field_simp [hr_pos.ne'])
  have h1 : HasDerivAt (fun w : ℝ ↦ a * w) a z := by simpa using (hasDerivAt_id' z).const_mul a
  have h2 : HasDerivAt (fun w : ℝ ↦ b * Real.cos φ * Real.sqrt (1 - w ^ 2))
      ((b * Real.cos φ) * (-z / Real.sqrt (1 - z ^ 2))) z := hsqrt.const_mul (b * Real.cos φ)
  have h3 : HasDerivAt (fun w : ℝ ↦ c * w ^ 2) (c * (2 * z)) z := by
    convert (hasDerivAt_pow 2 z).const_mul c using 1; ring
  refine (((h1.add h2).add h3).add (hasDerivAt_const z d)).congr_deriv ?_
  field_simp [hr_pos.ne']; ring

private lemma hasDerivAt_bhPotential_phi (a b c d z φ : ℝ) :
    HasDerivAt
      (fun ψ ↦ a * z + b * Real.cos ψ * Real.sqrt (1 - z ^ 2) + c * z ^ 2 + d)
      (-b * Real.sqrt (1 - z ^ 2) * Real.sin φ) φ := by
  have h2 : HasDerivAt (fun ψ ↦ b * Real.cos ψ * Real.sqrt (1 - z ^ 2))
      ((b * (-Real.sin φ)) * Real.sqrt (1 - z ^ 2)) φ :=
    ((Real.hasDerivAt_cos φ).const_mul b).mul_const (Real.sqrt (1 - z ^ 2))
  refine (((hasDerivAt_const φ (a * z)).add h2).add
    (hasDerivAt_const φ (c * z ^ 2))).add (hasDerivAt_const φ d) |>.congr_deriv ?_
  ring

private lemma sphereCoherentExp_sub_const_id (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N) (α : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N (H - (α : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N)) z φ =
      sphereCoherentExp N H z φ - (α : ℂ) := by
  rw [sphereCoherentExp_sub, sphereCoherentExp_smul, sphereCoherentExp_id N hz φ, mul_one]

/-- Shifting a Hamiltonian by `(α : ℝ) • id` leaves the `(z, φ)` spherical TDVP partial
derivatives unchanged on $z \in (-1, 1)$. -/
theorem sphere_tdvp_sub_const_id (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N) (α : ℝ)
    {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    deriv (fun w ↦ (sphereCoherentExp N
        (H - (α : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N)) w φ).re) z =
      deriv (fun w ↦ (sphereCoherentExp N H w φ).re) z ∧
    deriv (fun ψ ↦ (sphereCoherentExp N
        (H - (α : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N)) z ψ).re) φ =
      deriv (fun ψ ↦ (sphereCoherentExp N H z ψ).re) φ := by
  have hev_z :
      (fun w ↦ (sphereCoherentExp N
        (H - (α : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N)) w φ).re) =ᶠ[𝓝 z]
      (fun w ↦ (sphereCoherentExp N H w φ).re - α) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    rw [sphereCoherentExp_sub_const_id N H α ⟨hw.1.le, hw.2.le⟩ φ]; simp [Complex.sub_re]
  have hfun_φ :
      (fun ψ ↦ (sphereCoherentExp N
        (H - (α : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N)) z ψ).re) =
      (fun ψ ↦ (sphereCoherentExp N H z ψ).re - α) := funext fun ψ ↦ by
    rw [sphereCoherentExp_sub_const_id N H α ⟨hz.1.le, hz.2.le⟩ ψ]; simp [Complex.sub_re]
  exact ⟨by rw [hev_z.deriv_eq, deriv_sub_const], by rw [hfun_φ, deriv_sub_const]⟩

/-- Shifting any Hamiltonian $\hat{H}$ by $-\alpha \hat{I}$ leaves the trajectory $\zeta(t)$
unchanged and multiplies the phase-amplitude factor $c(t)$ by $e^{\mathrm{i}\alpha t}$
(`RESUMBIT.tex`, line 189). -/
theorem diracFrenkel_sub_const_id (N : ℕ) (H : SpinSpace N →L[ℂ] SpinSpace N) (α : ℝ)
    {c ζ : ℝ → ℂ} {t : ℝ} (hc : DifferentiableAt ℝ c t) (hζ : DifferentiableAt ℝ ζ t) :
    IsDiracFrenkelAt N (H - (α : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N))
        (fun s ↦ Complex.exp (Complex.I * (α : ℂ) * (s : ℂ)) * c s) ζ t ↔
      IsDiracFrenkelAt N H c ζ t := by
  let e : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (α : ℂ) * (s : ℂ))
  let ψ : ℝ → SpinSpace N := fun s ↦ c s • coherentState N (ζ s)
  have hψ_diff : DifferentiableAt ℝ ψ t :=
    hc.smul ((differentiableAt_coherentState N (ζ t)).comp t hζ)
  have he_deriv : HasDerivAt e ((Complex.I * (α : ℂ)) * e t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (α : ℂ) * (s : ℂ))
        (Complex.I * (α : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul
        (Complex.I * (α : ℂ))
    exact hlin.cexp.congr_deriv (by dsimp only [e]; ring)
  have hcomb : HasDerivAt (fun s ↦ (e s * c s) • coherentState N (ζ s))
      (((Complex.I * (α : ℂ)) * e t) • ψ t + e t • deriv ψ t) t := by
    have hfn : (fun s ↦ (e s * c s) • coherentState N (ζ s)) = e • ψ :=
      funext fun s ↦ mul_smul (e s) (c s) (coherentState N (ζ s))
    rw [hfn]; exact (he_deriv.smul hψ_diff.hasDerivAt).congr_deriv (add_comm _ _)
  rw [isDiracFrenkelAt_iff, isDiracFrenkelAt_iff]
  refine forall₂_congr fun δψ _ ↦ ?_
  rw [hcomb.deriv]
  have he_ne : e t ≠ 0 := Complex.exp_ne_zero _
  have hL : Complex.I * ⟪δψ, ((Complex.I * (α : ℂ)) * e t) • ψ t + e t • deriv ψ t⟫_ℂ =
      e t * (Complex.I * ⟪δψ, deriv ψ t⟫_ℂ - (α : ℂ) * ⟪δψ, ψ t⟫_ℂ) := by
    dsimp only [ψ]; simp only [inner_add_right, inner_smul_right]
    linear_combination (α : ℂ) * e t * c t * ⟪δψ, coherentState N (ζ t)⟫_ℂ * Complex.I_sq
  have hR : ⟪δψ, (H - (α : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N))
      ((e t * c t) • coherentState N (ζ t))⟫_ℂ =
      e t * (⟪δψ, H (ψ t)⟫_ℂ - (α : ℂ) * ⟪δψ, ψ t⟫_ℂ) := by
    rw [mul_smul, map_smul, inner_smul_right, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_right, inner_smul_right]
  rw [hL, hR]
  exact ⟨fun h ↦ sub_left_inj.mp (mul_left_cancel₀ he_ne h), fun h ↦ by rw [h]⟩

private lemma bh_sphereCoherentExp_derivs {N : ℕ} (hN : 1 ≤ N) (ε ν κ : ℝ)
    {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    deriv (fun w ↦ (sphereCoherentExp N (boseHubbardHam N ε ν κ) w φ).re) z =
        spinVal N * (2 * ε - 2 * ν * z * Real.cos φ / Real.sqrt (1 - z ^ 2) +
          4 * κ * (1 - 1 / (2 * spinVal N)) * z) ∧
      deriv (fun ψ ↦ (sphereCoherentExp N (boseHubbardHam N ε ν κ) z ψ).re) φ =
        spinVal N * (-2 * ν * Real.sqrt (1 - z ^ 2) * Real.sin φ) := by
  have hj : (spinVal N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    rw [spinVal_apply]; exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero)
  have hre : ∀ w ∈ Set.Icc (-1 : ℝ) 1, ∀ ψ : ℝ,
      (sphereCoherentExp N (boseHubbardHam N ε ν κ) w ψ).re =
        spinVal N * (2 * ε * w + 2 * ν * Real.cos ψ * Real.sqrt (1 - w ^ 2) +
          2 * κ * (1 - 1 / (2 * spinVal N)) * w ^ 2 + κ / spinVal N) := fun w hw ψ ↦ by
    have hmul := congrArg (fun x : ℂ ↦ (x * (spinVal N : ℂ)).re)
      (sphereCoherentExp_boseHubbardHam hN ε ν κ hw ψ)
    rwa [div_mul_cancel₀ _ hj, mul_comm _ (spinVal N : ℂ), ← Complex.ofReal_mul,
      Complex.ofReal_re] at hmul
  have hev_z :
      (fun w ↦ (sphereCoherentExp N (boseHubbardHam N ε ν κ) w φ).re) =ᶠ[𝓝 z]
      (fun w ↦ spinVal N * (2 * ε * w + 2 * ν * Real.cos φ * Real.sqrt (1 - w ^ 2) +
        2 * κ * (1 - 1 / (2 * spinVal N)) * w ^ 2 + κ / spinVal N)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun w hw ↦ hre w ⟨hw.1.le, hw.2.le⟩ φ
  have hfun_φ :
      (fun ψ ↦ (sphereCoherentExp N (boseHubbardHam N ε ν κ) z ψ).re) =
      (fun ψ ↦ spinVal N * (2 * ε * z + 2 * ν * Real.cos ψ * Real.sqrt (1 - z ^ 2) +
        2 * κ * (1 - 1 / (2 * spinVal N)) * z ^ 2 + κ / spinVal N)) :=
    funext fun ψ ↦ hre z ⟨hz.1.le, hz.2.le⟩ ψ
  have hdz := (hasDerivAt_bhPotential_z (2 * ε) (2 * ν)
    (2 * κ * (1 - 1 / (2 * spinVal N))) (κ / spinVal N) φ hz).const_mul (spinVal N)
  have hdφ := (hasDerivAt_bhPotential_phi (2 * ε) (2 * ν)
    (2 * κ * (1 - 1 / (2 * spinVal N))) (κ / spinVal N) z φ).const_mul (spinVal N)
  refine ⟨?_, ?_⟩
  · rw [hev_z.deriv_eq, hdz.deriv]; ring
  · rw [hfun_φ, hdφ.deriv]; ring

/-- Bose-Hubbard SCS-TDVP equations of motion in canonical spherical coordinates $(z, \phi, c)$
on $z(t) \in (-1, 1)$ (`RESUMBIT.tex`, lines 192–194, retaining $\kappa / j$ from lines 187–189). -/
theorem bh_tdvp_eoms {N : ℕ} (hN : 1 ≤ N) (ε ν κ : ℝ) {z φ : ℝ → ℝ} {c : ℝ → ℂ}
    {z' φ' : ℝ} {c' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) (hφ : HasDerivAt φ φ' t) (hc : HasDerivAt c c' t)
    (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1) (hc0 : c t ≠ 0) :
    let ζ : ℝ → ℂ := fun s ↦
      ((Real.sqrt ((1 - z s) / (1 + z s)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))
    IsDiracFrenkelAt N (boseHubbardHam N ε ν κ) c ζ t ↔
      (φ' = 2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) +
          4 * κ * (1 - 1 / (2 * spinVal N)) * z t) ∧
      (z' = 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t)) ∧
      (Complex.I * c' = (spinVal N : ℂ) * c t *
        (((2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
            2 * κ * (1 - 1 / (2 * spinVal N)) * z t * (z t - 2) + κ / spinVal N : ℝ) : ℂ))) := by
  intro ζ
  have hst := sphere_tdvp_iff_zeta_tdvp hN (boseHubbardHam_adjoint N ε ν κ) hz hφ hc hz_mem hc0
  dsimp only at hst
  rw [hst]
  obtain ⟨hdz, hdφ⟩ := bh_sphereCoherentExp_derivs hN ε ν κ hz_mem (φ t)
  have hj0 : spinVal N ≠ 0 := by
    rw [spinVal_apply]; exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  have hjC : (spinVal N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj0
  have hexp := congrArg (· * (spinVal N : ℂ))
    (sphereCoherentExp_boseHubbardHam hN ε ν κ ⟨hz_mem.1.le, hz_mem.2.le⟩ (φ t))
  rw [div_mul_cancel₀ _ hjC, mul_comm _ (spinVal N : ℂ)] at hexp
  have h1pz : 1 + z t ≠ 0 := by linarith [hz_mem.1]
  have hr_pos : 0 < Real.sqrt (1 - z t ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hz_mem.1, hz_mem.2])
  have hr_sq : Real.sqrt (1 - z t ^ 2) ^ 2 = 1 - z t ^ 2 :=
    Real.sq_sqrt (by nlinarith [hz_mem.1, hz_mem.2])
  have hc_real :
      spinVal N * (2 * ε * z t + 2 * ν * Real.cos (φ t) * Real.sqrt (1 - z t ^ 2) +
          2 * κ * (1 - 1 / (2 * spinVal N)) * z t ^ 2 + κ / spinVal N) +
        (1 - z t) * (spinVal N * (2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) +
          4 * κ * (1 - 1 / (2 * spinVal N)) * z t)) =
      spinVal N * (2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
        2 * κ * (1 - 1 / (2 * spinVal N)) * z t * (z t - 2) + κ / spinVal N) := by
    field_simp [hj0, h1pz, hr_pos.ne']; ring_nf; rw [hr_sq]; ring
  have hc_eq :
      sphereCoherentExp N (boseHubbardHam N ε ν κ) (z t) (φ t) +
          (((1 - z t) * deriv (fun w ↦
            (sphereCoherentExp N (boseHubbardHam N ε ν κ) w (φ t)).re) (z t) : ℝ) : ℂ) =
        (spinVal N : ℂ) * (((2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) /
          (1 + z t) - 2 * κ * (1 - 1 / (2 * spinVal N)) * z t * (z t - 2) +
          κ / spinVal N : ℝ) : ℂ)) := by
    rw [hexp, hdz]; exact_mod_cast hc_real
  rw [hc_eq, hdz, hdφ]
  have h1 : (1 / spinVal N) * (spinVal N * (2 * ε - 2 * ν * z t * Real.cos (φ t) /
      Real.sqrt (1 - z t ^ 2) + 4 * κ * (1 - 1 / (2 * spinVal N)) * z t)) =
      2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) +
        4 * κ * (1 - 1 / (2 * spinVal N)) * z t := by field_simp [hj0]
  have h2 : -(1 / spinVal N) * (spinVal N * (-2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t))) =
      2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t) := by field_simp [hj0]
  rw [h1, h2, mul_left_comm (c t) (spinVal N : ℂ) _, ← mul_assoc]

/-- Shifted Bose-Hubbard SCS-TDVP equations for $\hat{H}_{BH} - \kappa \hat{I}$, recovering
`RESUMBIT.tex`, lines 192–194 verbatim without the constant $\kappa / j$ term. -/
theorem bh_tdvp_eoms_shifted {N : ℕ} (hN : 1 ≤ N) (ε ν κ : ℝ) {z φ : ℝ → ℝ} {c : ℝ → ℂ}
    {z' φ' : ℝ} {c' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) (hφ : HasDerivAt φ φ' t) (hc : HasDerivAt c c' t)
    (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1) (hc0 : c t ≠ 0) :
    let ζ : ℝ → ℂ := fun s ↦
      ((Real.sqrt ((1 - z s) / (1 + z s)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))
    IsDiracFrenkelAt N
        (boseHubbardHam N ε ν κ - (κ : ℂ) • ContinuousLinearMap.id ℂ (SpinSpace N)) c ζ t ↔
      (φ' = 2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) +
          4 * κ * (1 - 1 / (2 * spinVal N)) * z t) ∧
      (z' = 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t)) ∧
      (c' = -Complex.I * (spinVal N : ℂ) * c t *
        (((2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
            2 * κ * (1 - 1 / (2 * spinVal N)) * z t * (z t - 2) : ℝ) : ℂ))) := by
  intro ζ
  let e : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (κ : ℂ) * (s : ℂ))
  let em : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (κ : ℂ) * (s : ℂ))
  let c₀ : ℝ → ℂ := fun s ↦ em s * c s
  have hζ_diff : DifferentiableAt ℝ ζ t := by
    have hz1 : 0 < 1 + z t := by linarith [hz_mem.1]
    have hq : (1 - z t) / (1 + z t) ≠ 0 := (div_pos (by linarith [hz_mem.2]) hz1).ne'
    exact (Complex.ofRealCLM.differentiableAt.comp t
      ((((differentiableAt_const (1 : ℝ)).sub hz.differentiableAt).div
        ((differentiableAt_const (1 : ℝ)).add hz.differentiableAt) hz1.ne').sqrt hq)).mul
      (((Complex.ofRealCLM.differentiableAt.comp t hφ.differentiableAt).const_mul
        Complex.I).cexp)
  have hem : HasDerivAt em (-Complex.I * (κ : ℂ) * em t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (κ : ℂ) * (s : ℂ))
        (-Complex.I * (κ : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul
        (-Complex.I * (κ : ℂ))
    exact hlin.cexp.congr_deriv (by dsimp only [em]; ring)
  have hc₀_d : HasDerivAt c₀ (em t * (c' - Complex.I * (κ : ℂ) * c t)) t :=
    (hem.mul hc).congr_deriv (by ring)
  have hc_eq : (fun s ↦ e s * c₀ s) = c := funext fun s ↦ by
    dsimp only [e, c₀, em]
    rw [← mul_assoc, ← Complex.exp_add, show Complex.I * (κ : ℂ) * (s : ℂ) +
      -Complex.I * (κ : ℂ) * (s : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have hshift := diracFrenkel_sub_const_id N (boseHubbardHam N ε ν κ) κ
    hc₀_d.differentiableAt hζ_diff
  rw [hc_eq] at hshift
  have hbm := bh_tdvp_eoms hN ε ν κ hz hφ hc₀_d hz_mem (mul_ne_zero (Complex.exp_ne_zero _) hc0)
  dsimp only at hbm
  rw [hshift, hbm]
  have hj0 : spinVal N ≠ 0 := by
    rw [spinVal_apply]; exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  have hjC : (spinVal N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj0
  have he_ne : em t ≠ 0 := Complex.exp_ne_zero _
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set X : ℂ := (((2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
    2 * κ * (1 - 1 / (2 * spinVal N)) * z t * (z t - 2) : ℝ) : ℂ))
  have hsplit : (((2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
      2 * κ * (1 - 1 / (2 * spinVal N)) * z t * (z t - 2) + κ / spinVal N : ℝ) : ℂ)) =
      X + (κ : ℂ) / (spinVal N : ℂ) := by dsimp only [X]; push_cast; rfl
  have hL : Complex.I * (em t * (c' - Complex.I * (κ : ℂ) * c t)) =
      em t * (Complex.I * c' + (κ : ℂ) * c t) := by
    linear_combination -em t * (κ : ℂ) * c t * Complex.I_sq
  have hR : (spinVal N : ℂ) * c₀ t * (X + (κ : ℂ) / (spinVal N : ℂ)) =
      em t * ((spinVal N : ℂ) * c t * X + (κ : ℂ) * c t) := by
    dsimp only [c₀]
    have hjmul : (spinVal N : ℂ) * ((κ : ℂ) / (spinVal N : ℂ)) = (κ : ℂ) :=
      mul_div_cancel₀ _ hjC
    linear_combination em t * c t * hjmul
  rw [hsplit, hL, hR]
  constructor
  · intro h
    have h1 := add_right_cancel (mul_left_cancel₀ he_ne h)
    linear_combination -Complex.I * h1 + c' * Complex.I_sq
  · intro h
    rw [h]; congr 1; linear_combination -(spinVal N : ℂ) * c t * X * Complex.I_sq

/-! ### 2. Mean-Field Hamiltonian, Large-j Limit, and Kerr Solution -/

/-- Mean-field Bose-Hubbard dimer Hamiltonian $H(z, \phi) = 2\varepsilon z +
2\nu\cos\phi\sqrt{1 - z^2} + 2\kappa z^2$ (`RESUMBIT.tex`, line 233). -/
def bhMeanFieldHam (ε ν κ z φ : ℝ) : ℝ :=
  2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) + 2 * κ * z ^ 2

theorem bhMeanFieldHam_def (ε ν κ : ℝ) :
    bhMeanFieldHam ε ν κ = fun z φ ↦
      2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) + 2 * κ * z ^ 2 := by
  unfold bhMeanFieldHam; rfl

@[simp] theorem bhMeanFieldHam_apply (ε ν κ z φ : ℝ) :
    bhMeanFieldHam ε ν κ z φ =
      2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) + 2 * κ * z ^ 2 := by
  rw [bhMeanFieldHam_def]

/-- Large-$j$ convergence
$\lim_{j \to \infty} \langle z, \phi | \hat{H}_{BH} | z, \phi \rangle / j = H(z, \phi)$ for all
$z \in [-1, 1]$ (`RESUMBIT.tex`, lines 214, 233). -/
theorem tendsto_sphereCoherentExp_boseHubbardHam_div (ε ν κ : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ sphereCoherentExp N (boseHubbardHam N ε ν κ) z φ / (spinVal N : ℂ))
      Filter.atTop (𝓝 (bhMeanFieldHam ε ν κ z φ : ℂ)) := by
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hreal : Filter.Tendsto
      (fun N : ℕ ↦ 2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) +
        2 * κ * (1 - (N : ℝ)⁻¹) * z ^ 2 + 2 * κ * (N : ℝ)⁻¹)
      Filter.atTop (𝓝 (bhMeanFieldHam ε ν κ z φ)) := by
    rw [bhMeanFieldHam_apply]
    have hlim : 2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) +
        2 * κ * (1 - 0) * z ^ 2 + 2 * κ * 0 =
        2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) + 2 * κ * z ^ 2 := by ring
    rw [← hlim]
    exact (((tendsto_const_nhds.add
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)).mul tendsto_const_nhds))).add
      (tendsto_const_nhds.mul hinv))
  have hcomp : Filter.Tendsto
      (fun N : ℕ ↦ ((2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) +
        2 * κ * (1 - (N : ℝ)⁻¹) * z ^ 2 + 2 * κ * (N : ℝ)⁻¹ : ℝ) : ℂ))
      Filter.atTop (𝓝 (bhMeanFieldHam ε ν κ z φ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [sphereCoherentExp_boseHubbardHam hN ε ν κ hz φ, spinVal_apply]
  congr 1; field_simp

theorem hasDerivAt_bhMeanFieldHam_z {ε ν κ z φ : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun w ↦ bhMeanFieldHam ε ν κ w φ)
      (2 * ε - 2 * ν * z * Real.cos φ / Real.sqrt (1 - z ^ 2) + 4 * κ * z) z := by
  simp_rw [bhMeanFieldHam_apply]
  simpa only [add_zero] using
    (hasDerivAt_bhPotential_z (2 * ε) (2 * ν) (2 * κ) 0 φ hz).congr_deriv (by ring)

theorem hasDerivAt_bhMeanFieldHam_phi (ε ν κ z φ : ℝ) :
    HasDerivAt (fun ψ ↦ bhMeanFieldHam ε ν κ z ψ)
      (-2 * ν * Real.sqrt (1 - z ^ 2) * Real.sin φ) φ := by
  simp_rw [bhMeanFieldHam_apply]
  simpa only [add_zero] using
    (hasDerivAt_bhPotential_phi (2 * ε) (2 * ν) (2 * κ) 0 z φ).congr_deriv (by ring)

/-- Equivalence between the Hamiltonian mean-field equations (`RESUMBIT.tex`, lines 224–227) for
`bhMeanFieldHam` and the explicit Bose-Hubbard mean-field equations (`RESUMBIT.tex`,
lines 237–239) on $z(t) \in (-1, 1)$. -/
theorem bhMeanFieldEOM_iff (N : ℕ) (ε ν κ : ℝ) {z φ : ℝ → ℝ} {c : ℝ → ℂ}
    {z' φ' : ℝ} {c' : ℂ} {t : ℝ} (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1) :
    (φ' = deriv (fun w ↦ bhMeanFieldHam ε ν κ w (φ t)) (z t) ∧
      z' = -deriv (fun ψ ↦ bhMeanFieldHam ε ν κ (z t) ψ) (φ t) ∧
      Complex.I * c' = (spinVal N : ℂ) * c t *
        (((bhMeanFieldHam ε ν κ (z t) (φ t) +
          (1 - z t) * deriv (fun w ↦ bhMeanFieldHam ε ν κ w (φ t)) (z t) : ℝ) : ℂ))) ↔
    (φ' = 2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) + 4 * κ * z t ∧
      z' = 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t) ∧
      c' = -Complex.I * (spinVal N : ℂ) *
        (((2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
            2 * κ * z t * (z t - 2) : ℝ) : ℂ)) * c t) := by
  have hdz : deriv (fun w ↦ bhMeanFieldHam ε ν κ w (φ t)) (z t) =
      2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) + 4 * κ * z t :=
    (hasDerivAt_bhMeanFieldHam_z hz_mem).deriv
  have hdφ : -deriv (fun ψ ↦ bhMeanFieldHam ε ν κ (z t) ψ) (φ t) =
      2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t) := by
    rw [(hasDerivAt_bhMeanFieldHam_phi ε ν κ (z t) (φ t)).deriv]; ring
  have h1pz : 1 + z t ≠ 0 := by linarith [hz_mem.1]
  have hr_pos : 0 < Real.sqrt (1 - z t ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hz_mem.1, hz_mem.2])
  have hr_sq : Real.sqrt (1 - z t ^ 2) ^ 2 = 1 - z t ^ 2 :=
    Real.sq_sqrt (by nlinarith [hz_mem.1, hz_mem.2])
  have hcomb : bhMeanFieldHam ε ν κ (z t) (φ t) +
      (1 - z t) * (2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) +
        4 * κ * z t) =
      2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
        2 * κ * z t * (z t - 2) := by
    rw [bhMeanFieldHam_apply]
    field_simp [h1pz, hr_pos.ne']; ring_nf; rw [hr_sq]; ring
  rw [hdz, hdφ, hcomb]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set X : ℂ := (((2 * ε + 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.cos (φ t) / (1 + z t) -
    2 * κ * z t * (z t - 2) : ℝ) : ℂ))
  exact ⟨fun h ↦ by linear_combination -Complex.I * h + c' * Complex.I_sq,
    fun h ↦ by rw [h]; linear_combination -(spinVal N : ℂ) * c t * X * Complex.I_sq⟩

/-- In the pure-interaction case $\varepsilon = \nu = 0$, the exact trajectories `kerrZ`,
`kerrPhi`, `kerrAmp` solve the mean-field equations (`RESUMBIT.tex`, lines 237–239 and 270–272)
at every time $t$. -/
theorem kerr_meanField_solves_eoms (N : ℕ) (κ z₀ φ₀ t : ℝ) (hz₀ : z₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s ↦ kerrZ s z₀ φ₀) 0 t ∧
      HasDerivAt (fun s ↦ kerrPhi κ s z₀ φ₀) (4 * κ * z₀) t ∧
      HasDerivAt (fun s ↦ kerrAmp N κ s z₀ φ₀)
        (-Complex.I * (spinVal N : ℂ) * (((-2 * κ * z₀ * (z₀ - 2) : ℝ) : ℂ)) *
          kerrAmp N κ t z₀ φ₀) t ∧
      (4 * κ * z₀ = deriv (fun w ↦ bhMeanFieldHam 0 0 κ w (kerrPhi κ t z₀ φ₀))
          (kerrZ t z₀ φ₀) ∧
        0 = -deriv (fun ψ ↦ bhMeanFieldHam 0 0 κ (kerrZ t z₀ φ₀) ψ) (kerrPhi κ t z₀ φ₀) ∧
        Complex.I * (-Complex.I * (spinVal N : ℂ) * (((-2 * κ * z₀ * (z₀ - 2) : ℝ) : ℂ)) *
            kerrAmp N κ t z₀ φ₀) =
          (spinVal N : ℂ) * kerrAmp N κ t z₀ φ₀ *
            (((bhMeanFieldHam 0 0 κ (kerrZ t z₀ φ₀) (kerrPhi κ t z₀ φ₀) +
              (1 - kerrZ t z₀ φ₀) *
                deriv (fun w ↦ bhMeanFieldHam 0 0 κ w (kerrPhi κ t z₀ φ₀))
                  (kerrZ t z₀ φ₀) : ℝ) : ℂ))) := by
  have hz_d : HasDerivAt (fun s ↦ kerrZ s z₀ φ₀) 0 t := by
    simpa [kerrZ_def] using hasDerivAt_const t z₀
  have hφ_d : HasDerivAt (fun s ↦ kerrPhi κ s z₀ φ₀) (4 * κ * z₀) t := by
    simp_rw [kerrPhi_apply]
    exact (((hasDerivAt_id' t).const_mul (4 * κ * z₀)).add_const φ₀).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun s ↦ kerrAmp N κ s z₀ φ₀)
      (-Complex.I * (spinVal N : ℂ) * (((-2 * κ * z₀ * (z₀ - 2) : ℝ) : ℂ)) *
        kerrAmp N κ t z₀ φ₀) t := by
    simp_rw [kerrAmp_apply]
    have hlin : HasDerivAt
        (fun s : ℝ ↦ Complex.I * (N : ℂ) * (κ : ℂ) * (z₀ : ℂ) * ((z₀ : ℂ) - 2) * (s : ℂ))
        (Complex.I * (N : ℂ) * (κ : ℂ) * (z₀ : ℂ) * ((z₀ : ℂ) - 2)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul
        (Complex.I * (N : ℂ) * (κ : ℂ) * (z₀ : ℂ) * ((z₀ : ℂ) - 2))
    refine hlin.cexp.congr_deriv ?_
    rw [spinVal_apply]; push_cast; ring
  have heom := (bhMeanFieldEOM_iff N 0 0 κ (z := fun s ↦ kerrZ s z₀ φ₀)
    (φ := fun s ↦ kerrPhi κ s z₀ φ₀) (c := fun s ↦ kerrAmp N κ s z₀ φ₀)
    (z' := 0) (φ' := 4 * κ * z₀)
    (c' := -Complex.I * (spinVal N : ℂ) * (((-2 * κ * z₀ * (z₀ - 2) : ℝ) : ℂ)) *
      kerrAmp N κ t z₀ φ₀) (t := t) (by simpa using hz₀)).mpr
  refine ⟨hz_d, hφ_d, hc_d, heom ?_⟩
  simp only [kerrZ_apply, mul_zero, zero_mul, zero_div, sub_zero, zero_add, true_and]
  congr 1; push_cast; ring

/-! ### 3. Global Smooth Bloch-Sphere Flow and Coordinate Bridges -/

/-- Mean-field Bloch-sphere vector field on `EuclideanSpace ℝ (Fin 3)` (`RESUMBIT.tex`,
lines 237–238): $\dot{x} = -2(\varepsilon + 2\kappa z) y$,
$\dot{y} = 2(\varepsilon + 2\kappa z) x - 2\nu z$, $\dot{z} = 2\nu y$. -/
def bhBlochVectorField (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![-2 * (ε + 2 * κ * x 2) * x 1,
      2 * (ε + 2 * κ * x 2) * x 0 - 2 * ν * x 2,
      2 * ν * x 1]

theorem bhBlochVectorField_def (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bhBlochVectorField ε ν κ x =
      WithLp.toLp 2
        ![-2 * (ε + 2 * κ * x 2) * x 1,
          2 * (ε + 2 * κ * x 2) * x 0 - 2 * ν * x 2,
          2 * ν * x 1] := by
  unfold bhBlochVectorField; rfl

@[simp] theorem bhBlochVectorField_apply (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    bhBlochVectorField ε ν κ x i =
      ![-2 * (ε + 2 * κ * x 2) * x 1,
        2 * (ε + 2 * κ * x 2) * x 0 - 2 * ν * x 2,
        2 * ν * x 1] i := by
  rw [bhBlochVectorField_def]

/-- Mean-field energy functional $H(x, y, z) = 2\varepsilon z + 2\nu x + 2\kappa z^2$ on
`EuclideanSpace ℝ (Fin 3)`. -/
def bhBlochEnergy (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * ε * x 2 + 2 * ν * x 0 + 2 * κ * x 2 ^ 2

theorem bhBlochEnergy_def (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bhBlochEnergy ε ν κ x = 2 * ε * x 2 + 2 * ν * x 0 + 2 * κ * x 2 ^ 2 := by
  unfold bhBlochEnergy; rfl

@[simp] theorem bhBlochEnergy_apply (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bhBlochEnergy ε ν κ x = 2 * ε * x 2 + 2 * ν * x 0 + 2 * κ * x 2 ^ 2 :=
  bhBlochEnergy_def ε ν κ x

/-- Canonical Bloch-sphere embedding $(z, \phi) \mapsto (\sqrt{1 - z^2}\cos\phi,
\sqrt{1 - z^2}\sin\phi, z)$ into `EuclideanSpace ℝ (Fin 3)`. -/
def blochPoint (z φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.sqrt (1 - z ^ 2) * Real.cos φ, Real.sqrt (1 - z ^ 2) * Real.sin φ, z]

theorem blochPoint_def (z φ : ℝ) :
    blochPoint z φ = WithLp.toLp 2
      ![Real.sqrt (1 - z ^ 2) * Real.cos φ, Real.sqrt (1 - z ^ 2) * Real.sin φ, z] := by
  unfold blochPoint; rfl

@[simp] theorem blochPoint_apply (z φ : ℝ) (i : Fin 3) :
    blochPoint z φ i =
      ![Real.sqrt (1 - z ^ 2) * Real.cos φ, Real.sqrt (1 - z ^ 2) * Real.sin φ, z] i := by
  rw [blochPoint_def]

private lemma euclid3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma euclid3_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma toLp_eq_basis_sum (a b c : ℝ) :
    WithLp.toLp 2 ![a, b, c] =
      a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_euclid3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s])
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  simp_rw [toLp_eq_basis_sum]
  exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)

theorem norm_blochPoint {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    ‖blochPoint z φ‖ = 1 := by
  have h1mz2 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hsq : ‖blochPoint z φ‖ ^ 2 = 1 := by
    rw [euclid3_norm_sq]; simp only [blochPoint_apply]
    calc (Real.sqrt (1 - z ^ 2) * Real.cos φ) ^ 2 +
          (Real.sqrt (1 - z ^ 2) * Real.sin φ) ^ 2 + z ^ 2
        = Real.sqrt (1 - z ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + z ^ 2 := by ring
      _ = (1 - z ^ 2) * 1 + z ^ 2 := by rw [Real.sq_sqrt h1mz2, Real.cos_sq_add_sin_sq]
      _ = 1 := by ring
  nlinarith [norm_nonneg (blochPoint z φ)]

theorem bhBlochEnergy_blochPoint (ε ν κ z φ : ℝ) :
    bhBlochEnergy ε ν κ (blochPoint z φ) = bhMeanFieldHam ε ν κ z φ := by
  rw [bhBlochEnergy_apply, bhMeanFieldHam_apply]; simp [blochPoint_apply]; ring

/-- `bhBlochVectorField ε ν κ` is smooth ($C^\infty$, hence $C^1$) on all of
`EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_bhBlochVectorField (ε ν κ : ℝ) :
    ContDiff ℝ ⊤ (bhBlochVectorField ε ν κ) := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hfun : bhBlochVectorField ε ν κ =
      fun x ↦ e ![-2 * (ε + 2 * κ * p 2 x) * p 1 x,
        2 * (ε + 2 * κ * p 2 x) * p 0 x - 2 * ν * p 2 x,
        2 * ν * p 1 x] := by
    ext x i; fin_cases i <;> rfl
  rw [hfun]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul (p 2).contDiff))).mul
      (p 1).contDiff
  · exact ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul (p 2).contDiff))).mul
      (p 0).contDiff).sub (contDiff_const.mul (p 2).contDiff)
  · exact contDiff_const.mul (p 1).contDiff

/-- Orthogonality of `bhBlochVectorField` to the position vector everywhere in $\mathbb{R}^3$. -/
theorem inner_self_bhBlochVectorField (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, bhBlochVectorField ε ν κ x⟫_ℝ = 0 := by
  rw [euclid3_inner]; simp [bhBlochVectorField_apply]; ring

private lemma norm_const_of_inner_eq_zero_Icc
    {w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ x, ⟪x, w x⟫_ℝ = 0) {t : ℝ} (h0t : 0 ≤ t) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt γ (w (γ s)) (Set.Icc 0 t) s) :
    ‖γ t‖ = ‖γ 0‖ := by
  rcases eq_or_lt_of_le h0t with rfl | hlt
  · rfl
  · have heq : (fun r ↦ ‖γ r‖ ^ 2) = fun r ↦ ⟪γ r, γ r⟫_ℝ :=
      funext fun r ↦ (real_inner_self_eq_norm_sq (γ r)).symm
    have hd_icc : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt (fun r ↦ ‖γ r‖ ^ 2) 0 (Set.Icc 0 t) s := fun s hs ↦ by
      have hds := hγ s hs
      have h1 := hds.inner ℝ hds
      have hzero : ⟪γ s, w (γ s)⟫_ℝ + ⟪w (γ s), γ s⟫_ℝ = 0 := by
        rw [hw, zero_add, real_inner_comm, hw]
      rw [heq]; rwa [hzero] at h1
    have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs ↦ (hd_icc s hs).differentiableWithinAt)
      (fun s hs ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
          (hd_icc s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs))
      ⟨h0t, le_rfl⟩ ⟨le_rfl, h0t⟩
    nlinarith [norm_nonneg (γ t), norm_nonneg (γ 0)]

/-- Any forward solution of `bhBlochVectorField` on `[0, T)` preserves Euclidean norm `‖γ t‖`. -/
theorem bhBloch_norm_const {ε ν κ T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt γ (bhBlochVectorField ε ν κ (γ s)) (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ‖γ t‖ = ‖γ 0‖ :=
  norm_const_of_inner_eq_zero_Icc (inner_self_bhBlochVectorField ε ν κ) ht.1 fun s hs ↦
    (hγ s ⟨hs.1, hs.2.trans_lt ht.2⟩).mono Set.Icc_subset_Ici_self

/-- Any forward solution of `bhBlochVectorField` on `[0, T)` conserves `bhBlochEnergy`. -/
theorem bhBlochEnergy_const {ε ν κ T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt γ (bhBlochVectorField ε ν κ (γ s)) (Set.Ici 0) s)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    bhBlochEnergy ε ν κ (γ t) = bhBlochEnergy ε ν κ (γ 0) := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0t
  · rfl
  · have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    have hc_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt (fun r ↦ bhBlochEnergy ε ν κ (γ r)) 0 (Set.Icc 0 t) s := by
      intro s hs
      have hds := (hγ s (hsub hs)).mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)
      have h0 := (p 0).hasFDerivAt.comp_hasDerivWithinAt s hds
      have h2 := (p 2).hasFDerivAt.comp_hasDerivWithinAt s hds
      have heq : (fun r ↦ bhBlochEnergy ε ν κ (γ r)) =
          fun r ↦ 2 * ε * p 2 (γ r) + 2 * ν * p 0 (γ r) + 2 * κ * p 2 (γ r) ^ 2 :=
        funext fun r ↦ bhBlochEnergy_apply ε ν κ (γ r)
      rw [heq]
      refine (((h2.const_mul (2 * ε)).add (h0.const_mul (2 * ν))).add
        ((h2.pow 2).const_mul (2 * κ))).congr_deriv ?_
      simp [p, bhBlochVectorField_apply]; ring
    exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs ↦ (hc_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
          (hc_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs))
      ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩

/-- **Global smooth Bloch-sphere flow**: for every initial point $x_0 \in \mathbb{R}^3$, there
exists a unique global forward solution $\gamma : [0, \infty) \to \mathbb{R}^3$ of
$\dot{\gamma} = v_{\mathrm{BH}}(\gamma)$, valid globally through the poles $z = \pm 1$, preserving
Euclidean norm $\|\gamma(t)\| = \|x_0\|$ and mean-field energy $H(\gamma(t)) = H(x_0)$. -/
theorem existsUnique_globalForward_bhBloch (ε ν κ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = x₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        ‖γ t‖ = ‖x₀‖ ∧
        bhBlochEnergy ε ν κ (γ t) = bhBlochEnergy ε ν κ x₀ ∧
        HasDerivWithinAt γ (bhBlochVectorField ε ν κ (γ t)) (Set.Ici 0) t ∧
        HasDerivAt γ (bhBlochVectorField ε ν κ (γ t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3), δ 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt δ (bhBlochVectorField ε ν κ (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0) := by
  let v := bhBlochVectorField ε ν κ
  let vneg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ -v x
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 (‖x₀‖ + 1)
  have hv_lip : LocallyLipschitzOn Set.univ v :=
    ((contDiff_bhBlochVectorField ε ν κ).of_le (by simp)).locallyLipschitz.locallyLipschitzOn
  have hvneg_lip : LocallyLipschitzOn Set.univ vneg :=
    ((contDiff_bhBlochVectorField ε ν κ).neg.of_le
      (by simp)).locallyLipschitz.locallyLipschitzOn
  have hK_comp : IsCompact K := isCompact_closedBall 0 (‖x₀‖ + 1)
  have hx₀_K : x₀ ∈ K := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have htrap_pos : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsLocalForwardODESol v Set.univ x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ K := by
    intro T _ x hx t ht
    have hnorm : ‖x t‖ = ‖x 0‖ :=
      norm_const_of_inner_eq_zero_Icc (inner_self_bhBlochVectorField ε ν κ) ht.1 fun s hs ↦
        (hx.hasDerivWithinAt ⟨hs.1, hs.2.trans ht.2⟩).mono (Set.Icc_subset_Icc_right ht.2)
    rw [hx.apply_zero] at hnorm
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]; linarith
  have htrap_neg : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsLocalForwardODESol vneg Set.univ x₀ T x → ∀ t ∈ Set.Icc 0 T, x t ∈ K := by
    intro T _ x hx t ht
    have hinner : ∀ y, ⟪y, vneg y⟫_ℝ = 0 := fun y ↦ by
      dsimp only [vneg, v]
      rw [inner_neg_right, inner_self_bhBlochVectorField, neg_zero]
    have hnorm : ‖x t‖ = ‖x 0‖ :=
      norm_const_of_inner_eq_zero_Icc hinner ht.1 fun s hs ↦
        (hx.hasDerivWithinAt ⟨hs.1, hs.2.trans ht.2⟩).mono (Set.Icc_subset_Icc_right ht.2)
    rw [hx.apply_zero] at hnorm
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]; linarith
  obtain ⟨γ_pos, hγp_sol, -, hγp_uniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hv_lip hK_comp (Set.subset_univ K) hx₀_K htrap_pos
  obtain ⟨γ_neg, hγm_sol, -, -⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hvneg_lip hK_comp (Set.subset_univ K) hx₀_K htrap_neg
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ if 0 ≤ t then γ_pos t else γ_neg (-t)
  have hγ_pos : Set.EqOn γ γ_pos (Set.Ici 0) := fun _ hs ↦ ite_eq_left hs
  have hγ_neg : Set.EqOn γ (fun s ↦ γ_neg (-s)) (Set.Iic 0) := fun _ hs ↦ by
    rcases lt_or_eq_of_le hs with hlt | rfl
    · exact ite_eq_right (not_le.mpr hlt)
    · simp [γ, hγp_sol.apply_zero, hγm_sol.apply_zero]
  have hγ0 : γ 0 = x₀ := by simp [γ, hγp_sol.apply_zero]
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ?_⟩
  · have hwithin : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (v (γ s)) (Set.Ici 0) s :=
      fun s hs ↦ by
        rw [hγ_pos hs]
        exact (hγp_sol.hasDerivWithinAt hs).congr hγ_pos (hγ_pos hs)
    have hIco : ∀ s ∈ Set.Ico 0 (t + 1), HasDerivWithinAt γ (v (γ s)) (Set.Ici 0) s :=
      fun s hs ↦ hwithin s hs.1
    have ht_Ico : t ∈ Set.Ico 0 (t + 1) := ⟨ht, by linarith⟩
    have hderiv : HasDerivAt γ (v (γ t)) t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have hd_right : HasDerivWithinAt γ (v (γ 0)) (Set.Ici 0) 0 := hwithin 0 le_rfl
        have hd_left : HasDerivWithinAt γ (v (γ 0)) (Set.Iic 0) 0 := by
          have hmaps : Set.MapsTo (fun s : ℝ ↦ -s) (Set.Iic 0) (Set.Ici 0) :=
            fun _ hs ↦ neg_nonneg.mpr hs
          have h0 : HasDerivWithinAt γ_neg (vneg (γ_neg (-0))) (Set.Ici 0) (-0) := by
            rw [neg_zero]; exact hγm_sol.hasDerivWithinAt le_rfl
          have hcomp : HasDerivWithinAt (fun s ↦ γ_neg (-s)) (v (γ 0)) (Set.Iic 0) 0 :=
            (h0.scomp 0 (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmaps).congr_deriv (by
              simp [vneg, hγm_sol.apply_zero, hγ0])
          exact hcomp.congr hγ_neg (hγ_neg le_rfl)
        rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
        exact hd_left.union hd_right
      · exact (hwithin t ht).hasDerivAt (Ici_mem_nhds ht_pos)
    exact ⟨(bhBloch_norm_const hIco ht_Ico).trans (by rw [hγ0]),
      (bhBlochEnergy_const hIco ht_Ico).trans (by rw [hγ0]), hwithin t ht, hderiv⟩
  · have hδ_eq := hγp_uniq δ ⟨hδ0, fun _ _ ↦ Set.mem_univ _, hδ⟩
    exact fun s hs ↦ (hδ_eq hs).trans (hγ_pos hs).symm

/-- In the pure-interaction case $\varepsilon = \nu = 0$, the explicit Kerr trajectory on the
Bloch sphere solves the global `bhBlochVectorField` ODE for all $z_0 \in [-1, 1]$ (including the
poles $z_0 = \pm 1$) and all $t \in \mathbb{R}$. -/
theorem kerr_solves_bhBloch (κ z₀ φ₀ t : ℝ) :
    HasDerivAt (fun s ↦ blochPoint (kerrZ s z₀ φ₀) (kerrPhi κ s z₀ φ₀))
      (bhBlochVectorField 0 0 κ (blochPoint (kerrZ t z₀ φ₀) (kerrPhi κ t z₀ φ₀))) t := by
  let r : ℝ := Real.sqrt (1 - z₀ ^ 2)
  have hφ : HasDerivAt (fun s ↦ kerrPhi κ s z₀ φ₀) (4 * κ * z₀) t := by
    simp_rw [kerrPhi_apply]
    exact (((hasDerivAt_id' t).const_mul (4 * κ * z₀)).add_const φ₀).congr_deriv (by ring)
  have hc0 : HasDerivAt (fun s ↦ r * Real.cos (kerrPhi κ s z₀ φ₀))
      (-4 * κ * z₀ * r * Real.sin (kerrPhi κ t z₀ φ₀)) t :=
    ((hφ.cos).const_mul r).congr_deriv (by ring)
  have hc1 : HasDerivAt (fun s ↦ r * Real.sin (kerrPhi κ s z₀ φ₀))
      (4 * κ * z₀ * r * Real.cos (kerrPhi κ t z₀ φ₀)) t :=
    ((hφ.sin).const_mul r).congr_deriv (by ring)
  have hfn : (fun s ↦ blochPoint (kerrZ s z₀ φ₀) (kerrPhi κ s z₀ φ₀)) =
      fun s ↦ WithLp.toLp 2 ![r * Real.cos (kerrPhi κ s z₀ φ₀),
        r * Real.sin (kerrPhi κ s z₀ φ₀), z₀] :=
    funext fun s ↦ by simp [blochPoint_def, kerrZ_apply, r]
  rw [hfn]
  refine (hasDerivAt_euclid3 hc0 hc1 (hasDerivAt_const t z₀)).congr_deriv ?_
  ext i; fin_cases i <;>
    simp [bhBlochVectorField_apply, blochPoint_apply, kerrZ_apply, r] <;> ring

private lemma hasDerivAt_blochPoint_of_Ioo {z φ : ℝ → ℝ} {z' φ' t : ℝ}
    (hz : HasDerivAt z z' t) (hφ : HasDerivAt φ φ' t) (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1) :
    let r : ℝ := Real.sqrt (1 - z t ^ 2)
    HasDerivAt (fun s ↦ blochPoint (z s) (φ s))
      (WithLp.toLp 2 ![(-z t * z' / r) * Real.cos (φ t) - r * Real.sin (φ t) * φ',
        (-z t * z' / r) * Real.sin (φ t) + r * Real.cos (φ t) * φ', z']) t := by
  intro r
  have h1mz2 : 0 < 1 - z t ^ 2 := by nlinarith [hz_mem.1, hz_mem.2]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1mz2
  have hsq : HasDerivAt (fun s ↦ 1 - z s ^ 2) (-2 * z t * z') t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hz.pow 2) using 1; ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (1 - z s ^ 2)) (-z t * z' / r) t :=
    (hsq.sqrt h1mz2.ne').congr_deriv (by dsimp only [r]; field_simp [hr_pos.ne'])
  have h0 : HasDerivAt (fun s ↦ Real.sqrt (1 - z s ^ 2) * Real.cos (φ s))
      ((-z t * z' / r) * Real.cos (φ t) - r * Real.sin (φ t) * φ') t :=
    (hsqrt.mul hφ.cos).congr_deriv (by dsimp only [r]; ring)
  have h1 : HasDerivAt (fun s ↦ Real.sqrt (1 - z s ^ 2) * Real.sin (φ s))
      ((-z t * z' / r) * Real.sin (φ t) + r * Real.cos (φ t) * φ') t :=
    (hsqrt.mul hφ.sin).congr_deriv (by dsimp only [r]; ring)
  simpa [blochPoint_def] using hasDerivAt_euclid3 h0 h1 hz

/-- Forward coordinate bridge on $z \in (-1, 1)$: any solution `(z, φ)` to the Bose-Hubbard
mean-field equations (`RESUMBIT.tex`, lines 237–238) maps under `blochPoint` to a solution of
`bhBlochVectorField`. -/
theorem sphereEOM_to_bhBloch (ε ν κ : ℝ) {z φ : ℝ → ℝ} {z' φ' t : ℝ}
    (hz : HasDerivAt z z' t) (hφ : HasDerivAt φ φ' t) (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1)
    (hφ_eom : φ' = 2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) + 4 * κ * z t)
    (hz_eom : z' = 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t)) :
    HasDerivAt (fun s ↦ blochPoint (z s) (φ s))
      (bhBlochVectorField ε ν κ (blochPoint (z t) (φ t))) t := by
  have hr_pos : 0 < Real.sqrt (1 - z t ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hz_mem.1, hz_mem.2])
  refine (hasDerivAt_blochPoint_of_Ioo hz hφ hz_mem).congr_deriv ?_
  ext i; rw [hφ_eom, hz_eom]
  fin_cases i
  · simp [bhBlochVectorField_apply, blochPoint_apply]
    field_simp [hr_pos.ne']; ring
  · simp [bhBlochVectorField_apply, blochPoint_apply]
    have htrig : Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ t)
    field_simp [hr_pos.ne']
    linear_combination -2 * z t * ν * htrig
  · simp [bhBlochVectorField_apply, blochPoint_apply]; ring

/-- Inverse coordinate bridge on $z \in (-1, 1)$: if `(z, φ)` is differentiable at `t` with
$z(t) \in (-1, 1)$ and `blochPoint (z ·) (φ ·)` solves `bhBlochVectorField`, then `(z', φ')`
satisfies `RESUMBIT.tex`, lines 237–238. -/
theorem bhBloch_to_sphereEOM (ε ν κ : ℝ) {z φ : ℝ → ℝ} {z' φ' t : ℝ}
    (hz : HasDerivAt z z' t) (hφ : HasDerivAt φ φ' t) (hz_mem : z t ∈ Set.Ioo (-1 : ℝ) 1)
    (hbloch : HasDerivAt (fun s ↦ blochPoint (z s) (φ s))
      (bhBlochVectorField ε ν κ (blochPoint (z t) (φ t))) t) :
    (φ' = 2 * ε - 2 * ν * z t * Real.cos (φ t) / Real.sqrt (1 - z t ^ 2) + 4 * κ * z t) ∧
      (z' = 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t)) := by
  have heq := (hasDerivAt_blochPoint_of_Ioo hz hφ hz_mem).unique hbloch
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  simp only [Fin.isValue, neg_mul, Matrix.cons_val_zero, bhBlochVectorField_apply,
    Nat.succ_eq_add_one, Nat.reduceAdd, blochPoint_apply, Matrix.cons_val,
    Matrix.cons_val_one] at hc0 hc1 hc2
  have hz_eq : z' = 2 * ν * Real.sqrt (1 - z t ^ 2) * Real.sin (φ t) := by linarith
  refine ⟨?_, hz_eq⟩
  rw [hz_eq] at hc0 hc1
  set r : ℝ := Real.sqrt (1 - z t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [hz_mem.1, hz_mem.2])
  have htrig : Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ t)
  have hcomb := congrArg₂ (fun a b ↦ -Real.sin (φ t) * a + Real.cos (φ t) * b) hc0 hc1
  have hrφ : r * φ' = r * (2 * ε + 4 * κ * z t) - 2 * ν * z t * Real.cos (φ t) := by
    have hL : -Real.sin (φ t) *
        (-(z t * (2 * ν * r * Real.sin (φ t))) / r * Real.cos (φ t) - r * Real.sin (φ t) * φ') +
        Real.cos (φ t) *
        (-(z t * (2 * ν * r * Real.sin (φ t))) / r * Real.sin (φ t) + r * Real.cos (φ t) * φ') =
        r * φ' := by
      have hdiv : -(z t * (2 * ν * r * Real.sin (φ t))) / r = -2 * ν * z t * Real.sin (φ t) := by
        field_simp [hr_pos.ne']
      rw [hdiv]
      linear_combination r * φ' * htrig
    have hR : -Real.sin (φ t) * (-(2 * (ε + 2 * κ * z t) * (r * Real.sin (φ t)))) +
        Real.cos (φ t) * (2 * (ε + 2 * κ * z t) * (r * Real.cos (φ t)) - 2 * ν * z t) =
        r * (2 * ε + 4 * κ * z t) - 2 * ν * z t * Real.cos (φ t) := by
      linear_combination 2 * (ε + 2 * κ * z t) * r * htrig
    linarith [hcomb, hL, hR]
  field_simp [hr_pos.ne']; linarith

/-! ### 4. Fixed Points and Elliptic / Hyperbolic Classification -/

/-- Exact characterization of all four fixed points of `bhBlochVectorField 0 ν κ` on the unit
Bloch sphere for $2\kappa > \nu > 0$ (`RESUMBIT.tex`, lines 385–389, line 387). -/
theorem bhBlochVectorField_eq_zero_iff_of_mem_sphere {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    bhBlochVectorField 0 ν κ x = 0 ↔
      x = WithLp.toLp 2 ![-1, 0, 0] ∨
      x = WithLp.toLp 2 ![1, 0, 0] ∨
      x = WithLp.toLp 2 ![ν / (2 * κ), 0, Real.sqrt (1 - (ν / (2 * κ)) ^ 2)] ∨
      x = WithLp.toLp 2 ![ν / (2 * κ), 0, -Real.sqrt (1 - (ν / (2 * κ)) ^ 2)] := by
  have hκ : 0 < κ := by linarith
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [← euclid3_norm_sq, hx, one_pow]
  constructor
  · intro hzero
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hzero
    have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hzero
    simp only [Fin.isValue, bhBlochVectorField_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      zero_add, neg_mul, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply,
      Matrix.cons_val] at hc1 hc2
    have hx1 : x 1 = 0 := by nlinarith
    have hfac : x 2 * (2 * κ * x 0 - ν) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx2 | hx0eq
    · have hx0sq : x 0 ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hx0sq with hx0 | hx0
      · right; left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
      · left; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · have hx0 : x 0 = ν / (2 * κ) := by field_simp [show (2 * κ) ≠ 0 by linarith]; linarith
      have hx2sq : x 2 ^ 2 = 1 - (ν / (2 * κ)) ^ 2 := by
        rw [hx0, hx1, zero_pow two_ne_zero, add_zero] at hnorm_sq; linarith
      have habs : |x 2| = Real.sqrt (1 - (ν / (2 * κ)) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, hx2sq]
      rcases abs_cases (x 2) with ⟨hval, _⟩ | ⟨hval, _⟩
      · right; right; left; have hx2 : x 2 = Real.sqrt (1 - (ν / (2 * κ)) ^ 2) := hval ▸ habs
        ext i; fin_cases i <;> simp [hx0, hx1, hx2]
      · right; right; right
        have hx2 : x 2 = -Real.sqrt (1 - (ν / (2 * κ)) ^ 2) := by linarith
        ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro (rfl | rfl | rfl | rfl) <;> ext i <;> fin_cases i <;>
      first
      | (simp [bhBlochVectorField_apply]; done)
      | (rw [bhBlochVectorField_apply, PiLp.zero_apply]; dsimp; field_simp; ring)

/-- All four fixed points of `bhBlochVectorField 0 ν κ` for $2\kappa > \nu > 0$ lie on the unit
Bloch sphere and are pairwise distinct. -/
theorem bhBloch_fixedPoints_sphere_and_distinct {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let p₃ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![ν / (2 * κ), 0, Real.sqrt (1 - (ν / (2 * κ)) ^ 2)]
    let p₄ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![ν / (2 * κ), 0, -Real.sqrt (1 - (ν / (2 * κ)) ^ 2)]
    ‖p₁‖ = 1 ∧ ‖p₂‖ = 1 ∧ ‖p₃‖ = 1 ∧ ‖p₄‖ = 1 ∧ [p₁, p₂, p₃, p₄].Nodup := by
  intro p₁ p₂ p₃ p₄
  have hκ : 0 < κ := by linarith
  have h0_lt : ν / (2 * κ) < 1 := (div_lt_one (by linarith)).mpr hνκ
  have h0_pos : 0 < ν / (2 * κ) := div_pos hν (by linarith)
  have hq_pos : 0 < 1 - (ν / (2 * κ)) ^ 2 := by nlinarith
  have hz_pos : 0 < Real.sqrt (1 - (ν / (2 * κ)) ^ 2) := Real.sqrt_pos.mpr hq_pos
  have hn1 : ‖p₁‖ = 1 := by
    have hsq : ‖p₁‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; norm_num [p₁]
    nlinarith [norm_nonneg p₁]
  have hn2 : ‖p₂‖ = 1 := by
    have hsq : ‖p₂‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; norm_num [p₂]
    nlinarith [norm_nonneg p₂]
  have hn3 : ‖p₃‖ = 1 := by
    have hsq : ‖p₃‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; simp [p₃, Real.sq_sqrt hq_pos.le]
    nlinarith [norm_nonneg p₃]
  have hn4 : ‖p₄‖ = 1 := by
    have hsq : ‖p₄‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; simp [p₄, Real.sq_sqrt hq_pos.le]
    nlinarith [norm_nonneg p₄]
  have h12 : p₁ ≠ p₂ := fun h ↦ by have h0 := congrArg (· 0) h; norm_num [p₁, p₂] at h0
  have h13 : p₁ ≠ p₃ := fun h ↦ by have h0 := congrArg (· 0) h; simp [p₁, p₃] at h0; linarith
  have h14 : p₁ ≠ p₄ := fun h ↦ by have h0 := congrArg (· 0) h; simp [p₁, p₄] at h0; linarith
  have h23 : p₂ ≠ p₃ := fun h ↦ by have h0 := congrArg (· 0) h; simp [p₂, p₃] at h0; linarith
  have h24 : p₂ ≠ p₄ := fun h ↦ by have h0 := congrArg (· 0) h; simp [p₂, p₄] at h0; linarith
  have h34 : p₃ ≠ p₄ := fun h ↦ by have h2 := congrArg (· 2) h; simp [p₃, p₄] at h2; linarith
  refine ⟨hn1, hn2, hn3, hn4, ?_⟩
  simp [h12, h13, h14, h23, h24, h34]

/-- Explicit Fréchet derivative of `bhBlochVectorField ε ν κ` at `x`. -/
def bhBlochFDeriv (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        ![-2 * (ε + 2 * κ * x 2) * v 1 - 4 * κ * x 1 * v 2,
          2 * (ε + 2 * κ * x 2) * v 0 + (4 * κ * x 0 - 2 * ν) * v 2,
          2 * ν * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }

theorem bhBlochFDeriv_def (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    bhBlochFDeriv ε ν κ x = LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2
          ![-2 * (ε + 2 * κ * x 2) * v 1 - 4 * κ * x 1 * v 2,
            2 * (ε + 2 * κ * x 2) * v 0 + (4 * κ * x 0 - 2 * ν) * v 2,
            2 * ν * v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring } := by
  unfold bhBlochFDeriv; rfl

@[simp] theorem bhBlochFDeriv_apply (ε ν κ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    bhBlochFDeriv ε ν κ x v i =
      ![-2 * (ε + 2 * κ * x 2) * v 1 - 4 * κ * x 1 * v 2,
        2 * (ε + 2 * κ * x 2) * v 0 + (4 * κ * x 0 - 2 * ν) * v 2,
        2 * ν * v 1] i := by
  rw [bhBlochFDeriv_def]; rfl

theorem hasFDerivAt_bhBlochVectorField (ε ν κ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (bhBlochVectorField ε ν κ) (bhBlochFDeriv ε ν κ x) x := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hfun : bhBlochVectorField ε ν κ =
      fun y ↦ e ![-2 * (ε + 2 * κ * p 2 y) * p 1 y,
        2 * (ε + 2 * κ * p 2 y) * p 0 y - 2 * ν * p 2 y,
        2 * ν * p 1 y] := by
    ext y i; fin_cases i <;> rfl
  rw [hfun]
  have hpi : HasFDerivAt
      (fun y ↦ ![-2 * (ε + 2 * κ * p 2 y) * p 1 y,
        2 * (ε + 2 * κ * p 2 y) * p 0 y - 2 * ν * p 2 y,
        2 * ν * p 1 y])
      (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => (-2 * (ε + 2 * κ * x 2)) • p 1 - (4 * κ * x 1) • p 2
        | 1 => (2 * (ε + 2 * κ * x 2)) • p 0 + (4 * κ * x 0 - 2 * ν) • p 2
        | 2 => (2 * ν) • p 1) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have hA : HasFDerivAt (fun y ↦ -2 * (ε + 2 * κ * p 2 y)) ((-4 * κ) • p 2) x :=
        ((((p 2).hasFDerivAt.const_mul (2 * κ)).const_add ε).const_mul (-2)).congr_fderiv
          (by ext v; simp; ring)
      refine (hA.mul (p 1).hasFDerivAt).congr_fderiv ?_
      ext v; simp [p]; ring
    · have hA : HasFDerivAt (fun y ↦ 2 * (ε + 2 * κ * p 2 y)) ((4 * κ) • p 2) x :=
        ((((p 2).hasFDerivAt.const_mul (2 * κ)).const_add ε).const_mul 2).congr_fderiv
          (by ext v; simp; ring)
      refine ((hA.mul (p 0).hasFDerivAt).sub
        ((p 2).hasFDerivAt.const_mul (2 * ν))).congr_fderiv ?_
      ext v; simp [p]; ring
    · exact ((p 1).hasFDerivAt.const_mul (2 * ν)).congr_fderiv (by ext v; simp [p])
  refine (e.hasFDerivAt.comp x hpi).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [e, p]

/-- First canonical orthonormal tangent vector $u_1 = (0, 1, 0)$ at
$p = (p_0, 0, p_2) \in S^2$. -/
def blochTangentU₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]

theorem blochTangentU₁_def : blochTangentU₁ = WithLp.toLp 2 ![0, 1, 0] := by
  unfold blochTangentU₁; rfl

@[simp] theorem blochTangentU₁_apply (i : Fin 3) : blochTangentU₁ i = ![0, 1, 0] i := by
  rw [blochTangentU₁_def]

/-- Second canonical orthonormal tangent vector $u_2(p) = (-p_2, 0, p_0)$ at
$p = (p_0, 0, p_2) \in S^2$. -/
def blochTangentU₂ (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-p 2, 0, p 0]

theorem blochTangentU₂_def (p : EuclideanSpace ℝ (Fin 3)) :
    blochTangentU₂ p = WithLp.toLp 2 ![-p 2, 0, p 0] := by
  unfold blochTangentU₂; rfl

@[simp] theorem blochTangentU₂_apply (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    blochTangentU₂ p i = ![-p 2, 0, p 0] i := by
  rw [blochTangentU₂_def]

/-- When $p = (p_0, 0, p_2)$ satisfies $\|p\| = 1$, `{blochTangentU₁, blochTangentU₂ p}` forms an
orthonormal basis of the tangent plane $T_p S^2 = \{v \mid \langle p, v \rangle = 0\}$. -/
theorem orthonormal_blochTangent {p : EuclideanSpace ℝ (Fin 3)} (hp1 : p 1 = 0) (hp : ‖p‖ = 1) :
    ⟪p, blochTangentU₁⟫_ℝ = 0 ∧
      ⟪p, blochTangentU₂ p⟫_ℝ = 0 ∧
      Orthonormal ℝ ![blochTangentU₁, blochTangentU₂ p] ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), ⟪p, v⟫_ℝ = 0 →
        v = ⟪blochTangentU₁, v⟫_ℝ • blochTangentU₁ +
          ⟪blochTangentU₂ p, v⟫_ℝ • blochTangentU₂ p := by
  have hp_sq : p 0 ^ 2 + p 2 ^ 2 = 1 := by
    have h := euclid3_norm_sq p; rw [hp, hp1] at h; linarith
  have hu1 : ⟪p, blochTangentU₁⟫_ℝ = 0 := by rw [euclid3_inner]; simp [hp1]
  have hu2 : ⟪p, blochTangentU₂ p⟫_ℝ = 0 := by rw [euclid3_inner]; simp; ring
  have hn1 : ‖blochTangentU₁‖ = 1 := by
    have hsq : ‖blochTangentU₁‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; simp
    nlinarith [norm_nonneg blochTangentU₁]
  have hn2 : ‖blochTangentU₂ p‖ = 1 := by
    have hsq : ‖blochTangentU₂ p‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; simp; linarith
    nlinarith [norm_nonneg (blochTangentU₂ p)]
  have h12 : ⟪blochTangentU₁, blochTangentU₂ p⟫_ℝ = 0 := by rw [euclid3_inner]; simp
  have horth : Orthonormal ℝ ![blochTangentU₁, blochTangentU₂ p] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [hn1, hn2, h12, real_inner_comm]
  refine ⟨hu1, hu2, horth, fun v hv ↦ ?_⟩
  rw [euclid3_inner, hp1, zero_mul, add_zero] at hv
  have hv1 : ⟪blochTangentU₁, v⟫_ℝ = v 1 := by rw [euclid3_inner]; simp
  have hv2 : ⟪blochTangentU₂ p, v⟫_ℝ = -p 2 * v 0 + p 0 * v 2 := by
    rw [euclid3_inner]; simp
  rw [hv1, hv2]
  ext i; fin_cases i <;> simp
  · linear_combination -v 0 * hp_sq + p 0 * hv
  · linear_combination -v 2 * hp_sq + p 2 * hv

/-- $2 \times 2$ Jacobian matrix of `fderiv ℝ (bhBlochVectorField 0 ν κ) p` in the canonical
orthonormal basis `{blochTangentU₁, blochTangentU₂ p}` of $T_p S^2$. -/
def bhBlochTangentMatrix (ν κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A := fderiv ℝ (bhBlochVectorField 0 ν κ) p
  let b : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![blochTangentU₁, blochTangentU₂ p]
  Matrix.of fun i j ↦ ⟪b i, A (b j)⟫_ℝ

theorem bhBlochTangentMatrix_def (ν κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    bhBlochTangentMatrix ν κ p =
      Matrix.of fun i j ↦
        ⟪![blochTangentU₁, blochTangentU₂ p] i,
          fderiv ℝ (bhBlochVectorField 0 ν κ) p (![blochTangentU₁, blochTangentU₂ p] j)⟫_ℝ := by
  unfold bhBlochTangentMatrix; rfl

@[simp] theorem bhBlochTangentMatrix_apply (ν κ : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 2) :
    bhBlochTangentMatrix ν κ p i j =
      ⟪![blochTangentU₁, blochTangentU₂ p] i,
        fderiv ℝ (bhBlochVectorField 0 ν κ) p (![blochTangentU₁, blochTangentU₂ p] j)⟫_ℝ := by
  rw [bhBlochTangentMatrix_def]; rfl

/-- Determinant of the linearized $2 \times 2$ tangent-plane Jacobian on $T_p S^2$. -/
def bhBlochTangentDet (ν κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (bhBlochTangentMatrix ν κ p).det

theorem bhBlochTangentDet_def (ν κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    bhBlochTangentDet ν κ p = (bhBlochTangentMatrix ν κ p).det := by
  unfold bhBlochTangentDet; rfl

@[simp] theorem bhBlochTangentDet_apply (ν κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    bhBlochTangentDet ν κ p = (bhBlochTangentMatrix ν κ p).det :=
  bhBlochTangentDet_def ν κ p

/-- At any fixed point $p = (p_0, 0, p_2) \in S^2$ of `bhBlochVectorField 0 ν κ`, the Fréchet
derivative maps $T_p S^2$ into $T_p S^2$ with traceless purely off-diagonal $2 \times 2$
tangent matrix `bhBlochTangentMatrix`. -/
theorem bhBlochTangentMatrix_eq {ν κ : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp1 : p 1 = 0) (hp : ‖p‖ = 1) (hfix : bhBlochVectorField 0 ν κ p = 0) :
    (∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪p, fderiv ℝ (bhBlochVectorField 0 ν κ) p v⟫_ℝ = 0) ∧
    (bhBlochTangentMatrix ν κ p =
      Matrix.of ![![0, 4 * κ * (p 0 ^ 2 - p 2 ^ 2) - 2 * ν * p 0],
        ![4 * κ * p 2 ^ 2 + 2 * ν * p 0, 0]]) ∧
    (bhBlochTangentMatrix ν κ p).trace = 0 ∧
    (fderiv ℝ (bhBlochVectorField 0 ν κ) p blochTangentU₁ =
      (4 * κ * p 2 ^ 2 + 2 * ν * p 0) • blochTangentU₂ p) ∧
    (fderiv ℝ (bhBlochVectorField 0 ν κ) p (blochTangentU₂ p) =
      (4 * κ * (p 0 ^ 2 - p 2 ^ 2) - 2 * ν * p 0) • blochTangentU₁) := by
  have hf := (hasFDerivAt_bhBlochVectorField 0 ν κ p).fderiv
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hfix
  simp only [Fin.isValue, bhBlochVectorField_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
    zero_add, neg_mul, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply] at h1
  have hp_sq : p 0 ^ 2 + p 2 ^ 2 = 1 := by
    have h := euclid3_norm_sq p; rw [hp, hp1] at h; linarith
  have htan : ∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪p, fderiv ℝ (bhBlochVectorField 0 ν κ) p v⟫_ℝ = 0 := fun v ↦ by
    rw [hf, euclid3_inner]; simp [-mul_eq_zero, bhBlochFDeriv_apply, hp1]
    linear_combination -v 1 * h1
  have hmat : bhBlochTangentMatrix ν κ p =
      Matrix.of ![![0, 4 * κ * (p 0 ^ 2 - p 2 ^ 2) - 2 * ν * p 0],
        ![4 * κ * p 2 ^ 2 + 2 * ν * p 0, 0]] := by
    ext i j
    rw [bhBlochTangentMatrix_apply, hf, euclid3_inner]
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_zero, bhBlochFDeriv_apply, blochTangentU₁_apply, blochTangentU₂_apply,
        hp1] <;>
      ring
  have htr : (bhBlochTangentMatrix ν κ p).trace = 0 := by
    rw [hmat, Matrix.trace_fin_two]; simp
  have hu1 : fderiv ℝ (bhBlochVectorField 0 ν κ) p blochTangentU₁ =
      (4 * κ * p 2 ^ 2 + 2 * ν * p 0) • blochTangentU₂ p := by
    rw [hf]; ext i; fin_cases i <;>
      simp [-mul_eq_zero, bhBlochFDeriv_apply, blochTangentU₁_apply, blochTangentU₂_apply]
    · linear_combination p 0 * h1 - 4 * κ * p 2 * hp_sq
    · linear_combination -p 2 * h1 - 2 * ν * hp_sq
  have hu2 : fderiv ℝ (bhBlochVectorField 0 ν κ) p (blochTangentU₂ p) =
      (4 * κ * (p 0 ^ 2 - p 2 ^ 2) - 2 * ν * p 0) • blochTangentU₁ := by
    rw [hf]; ext i; fin_cases i <;>
      simp [-mul_eq_zero, bhBlochFDeriv_apply, blochTangentU₁_apply, blochTangentU₂_apply, hp1];
      ring
  exact ⟨htan, hmat, htr, hu1, hu2⟩

private lemma bhBlochTangentDet_of_fixedPoint {ν κ p₀ p₂ : ℝ} (hsq : p₀ ^ 2 + p₂ ^ 2 = 1)
    (hfix : 2 * (2 * κ * p₂) * p₀ - 2 * ν * p₂ = 0) :
    bhBlochTangentDet ν κ (WithLp.toLp 2 ![p₀, 0, p₂]) =
      -(4 * κ * (p₀ ^ 2 - p₂ ^ 2) - 2 * ν * p₀) * (4 * κ * p₂ ^ 2 + 2 * ν * p₀) := by
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p₀, 0, p₂]
  have hp1 : p 1 = 0 := rfl
  have hp : ‖p‖ = 1 := by
    have h : ‖p‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; simp [p, hsq]
    nlinarith [norm_nonneg p]
  have hf : bhBlochVectorField 0 ν κ p = 0 := by
    ext i; fin_cases i <;> simp [bhBlochVectorField_apply, p, hfix]
  obtain ⟨-, hmat, -⟩ := bhBlochTangentMatrix_eq hp1 hp hf
  rw [bhBlochTangentDet_apply, hmat, Matrix.det_fin_two]
  simp [p]; ring

/-- At the fixed point $(-1, 0, 0)$ ($\phi = \pi, z = 0$), the tangent-plane Jacobian determinant
is $4\nu(\nu + 2\kappa) > 0$, so $(-1, 0, 0)$ is elliptic (`RESUMBIT.tex`, line 385). -/
theorem bhBlochTangentDet_neg_one {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    bhBlochTangentDet ν κ p = 4 * ν * (ν + 2 * κ) ∧ 0 < bhBlochTangentDet ν κ p := by
  have hdet : bhBlochTangentDet ν κ (WithLp.toLp 2 ![-1, 0, 0]) = 4 * ν * (ν + 2 * κ) := by
    rw [bhBlochTangentDet_of_fixedPoint (by norm_num) (by norm_num)]; ring
  exact ⟨hdet, by rw [hdet]; nlinarith⟩

/-- At the fixed point $(1, 0, 0)$ ($\phi = 0, z = 0$), the tangent-plane Jacobian determinant is
$-4\nu(2\kappa - \nu) < 0$, so $(1, 0, 0)$ is hyperbolic (`RESUMBIT.tex`, line 385). -/
theorem bhBlochTangentDet_pos_one {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    bhBlochTangentDet ν κ p = -4 * ν * (2 * κ - ν) ∧ bhBlochTangentDet ν κ p < 0 := by
  have hdet : bhBlochTangentDet ν κ (WithLp.toLp 2 ![1, 0, 0]) = -4 * ν * (2 * κ - ν) := by
    rw [bhBlochTangentDet_of_fixedPoint (by norm_num) (by norm_num)]; ring
  exact ⟨hdet, by rw [hdet]; nlinarith⟩

/-- At the upper self-trapping fixed point $(\nu/(2\kappa), 0, +z_{\mathrm{st}})$ (`RESUMBIT.tex`,
line 387), the tangent-plane Jacobian determinant is $16\kappa^2(1 - (\nu/(2\kappa))^2) > 0$
(elliptic). -/
theorem bhBlochTangentDet_selfTrapping_pos {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    let p : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![ν / (2 * κ), 0, Real.sqrt (1 - (ν / (2 * κ)) ^ 2)]
    bhBlochTangentDet ν κ p = 16 * κ ^ 2 * (1 - (ν / (2 * κ)) ^ 2) ∧
      0 < bhBlochTangentDet ν κ p := by
  have hκ : 0 < κ := by linarith
  have hq_pos : 0 < 1 - (ν / (2 * κ)) ^ 2 := by
    have h1 : ν / (2 * κ) < 1 := (div_lt_one (by linarith)).mpr hνκ
    have h2 : 0 < ν / (2 * κ) := div_pos hν (by linarith)
    nlinarith
  have hdet : bhBlochTangentDet ν κ
      (WithLp.toLp 2 ![ν / (2 * κ), 0, Real.sqrt (1 - (ν / (2 * κ)) ^ 2)]) =
      16 * κ ^ 2 * (1 - (ν / (2 * κ)) ^ 2) := by
    rw [bhBlochTangentDet_of_fixedPoint (by rw [Real.sq_sqrt hq_pos.le]; ring)
      (by field_simp; ring), Real.sq_sqrt hq_pos.le]
    field_simp; ring
  exact ⟨hdet, by rw [hdet]; positivity⟩

/-- At the lower self-trapping fixed point $(\nu/(2\kappa), 0, -z_{\mathrm{st}})$ (`RESUMBIT.tex`,
line 387), the tangent-plane Jacobian determinant is $16\kappa^2(1 - (\nu/(2\kappa))^2) > 0$
(elliptic). -/
theorem bhBlochTangentDet_selfTrapping_neg {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    let p : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![ν / (2 * κ), 0, -Real.sqrt (1 - (ν / (2 * κ)) ^ 2)]
    bhBlochTangentDet ν κ p = 16 * κ ^ 2 * (1 - (ν / (2 * κ)) ^ 2) ∧
      0 < bhBlochTangentDet ν κ p := by
  have hκ : 0 < κ := by linarith
  have hq_pos : 0 < 1 - (ν / (2 * κ)) ^ 2 := by
    have h1 : ν / (2 * κ) < 1 := (div_lt_one (by linarith)).mpr hνκ
    have h2 : 0 < ν / (2 * κ) := div_pos hν (by linarith)
    nlinarith
  have hdet : bhBlochTangentDet ν κ
      (WithLp.toLp 2 ![ν / (2 * κ), 0, -Real.sqrt (1 - (ν / (2 * κ)) ^ 2)]) =
      16 * κ ^ 2 * (1 - (ν / (2 * κ)) ^ 2) := by
    rw [bhBlochTangentDet_of_fixedPoint (by rw [neg_sq, Real.sq_sqrt hq_pos.le]; ring)
      (by field_simp; ring), neg_sq, Real.sq_sqrt hq_pos.le]
    field_simp; ring
  exact ⟨hdet, by rw [hdet]; positivity⟩

/-! ### 5. Dynamically Disconnected Self-Trapping Islands (`RESUMBIT.tex`, line 433) -/

/-- Upper classical self-trapping island on the unit Bloch sphere at $\varepsilon = 0$: states
$x \in S^2$ with energy strictly above the separatrix threshold $2\nu$ and $z = x_2 > 0$
(`RESUMBIT.tex`, line 433). -/
def bhSelfTrappingIslandPos (ν κ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ 2 * ν < bhBlochEnergy 0 ν κ x ∧ 0 < x 2}

theorem bhSelfTrappingIslandPos_def (ν κ : ℝ) :
    bhSelfTrappingIslandPos ν κ = {x | ‖x‖ = 1 ∧ 2 * ν < bhBlochEnergy 0 ν κ x ∧ 0 < x 2} := by
  unfold bhSelfTrappingIslandPos; rfl

@[simp] theorem mem_bhSelfTrappingIslandPos_iff {ν κ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ bhSelfTrappingIslandPos ν κ ↔ ‖x‖ = 1 ∧ 2 * ν < bhBlochEnergy 0 ν κ x ∧ 0 < x 2 := by
  rw [bhSelfTrappingIslandPos_def]; rfl

/-- Lower classical self-trapping island on the unit Bloch sphere at $\varepsilon = 0$: states
$x \in S^2$ with energy strictly above the separatrix threshold $2\nu$ and $z = x_2 < 0$
(`RESUMBIT.tex`, line 433). -/
def bhSelfTrappingIslandNeg (ν κ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ 2 * ν < bhBlochEnergy 0 ν κ x ∧ x 2 < 0}

theorem bhSelfTrappingIslandNeg_def (ν κ : ℝ) :
    bhSelfTrappingIslandNeg ν κ = {x | ‖x‖ = 1 ∧ 2 * ν < bhBlochEnergy 0 ν κ x ∧ x 2 < 0} := by
  unfold bhSelfTrappingIslandNeg; rfl

@[simp] theorem mem_bhSelfTrappingIslandNeg_iff {ν κ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ bhSelfTrappingIslandNeg ν κ ↔ ‖x‖ = 1 ∧ 2 * ν < bhBlochEnergy 0 ν κ x ∧ x 2 < 0 := by
  rw [bhSelfTrappingIslandNeg_def]; rfl

private lemma selfTrapping_energy_gt {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    let q : ℝ := ν / (2 * κ)
    2 * ν < 2 * ν * q + 2 * κ * (1 - q ^ 2) := by
  intro q
  have hκ : 0 < κ := by linarith
  have hdiff : (2 * ν * q + 2 * κ * (1 - q ^ 2)) - 2 * ν = (2 * κ - ν) ^ 2 / (2 * κ) := by
    dsimp [q]; field_simp; ring
  have hpos : 0 < (2 * κ - ν) ^ 2 / (2 * κ) := div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  linarith

/-- For $2\kappa > \nu > 0$, the upper self-trapping fixed point $p_3$ witnesses nonemptiness of
`bhSelfTrappingIslandPos ν κ` (`RESUMBIT.tex`, lines 387 and 433). -/
theorem bhSelfTrappingIslandPos_nonempty {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    (bhSelfTrappingIslandPos ν κ).Nonempty := by
  let q : ℝ := ν / (2 * κ)
  let p₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![q, 0, Real.sqrt (1 - q ^ 2)]
  have hκ : 0 < κ := by linarith
  have hq_pos : 0 < 1 - q ^ 2 := by
    have h1 : q < 1 := (div_lt_one (by linarith)).mpr hνκ
    have h2 : 0 < q := div_pos hν (by linarith)
    nlinarith
  have hn : ‖p₃‖ = 1 := by
    have hsq : ‖p₃‖ ^ 2 = 1 := by rw [euclid3_norm_sq]; simp [p₃, Real.sq_sqrt hq_pos.le]
    nlinarith [norm_nonneg p₃]
  have he : 2 * ν < bhBlochEnergy 0 ν κ p₃ := by
    rw [bhBlochEnergy_apply]
    have hsq : p₃ 2 ^ 2 = 1 - q ^ 2 := by simp [p₃, Real.sq_sqrt hq_pos.le]
    have hp0 : p₃ 0 = q := rfl
    rw [hp0, hsq]
    simpa [zero_mul, zero_add] using selfTrapping_energy_gt hν hνκ
  refine ⟨p₃, mem_bhSelfTrappingIslandPos_iff.mpr ⟨hn, he, ?_⟩⟩
  simpa [p₃] using Real.sqrt_pos.mpr hq_pos

/-- For $2\kappa > \nu > 0$, the lower self-trapping fixed point $p_4$ witnesses nonemptiness of
`bhSelfTrappingIslandNeg ν κ` (`RESUMBIT.tex`, lines 387 and 433). -/
theorem bhSelfTrappingIslandNeg_nonempty {ν κ : ℝ} (hν : 0 < ν) (hνκ : ν < 2 * κ) :
    (bhSelfTrappingIslandNeg ν κ).Nonempty := by
  let q : ℝ := ν / (2 * κ)
  let p₄ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![q, 0, -Real.sqrt (1 - q ^ 2)]
  have hκ : 0 < κ := by linarith
  have hq_pos : 0 < 1 - q ^ 2 := by
    have h1 : q < 1 := (div_lt_one (by linarith)).mpr hνκ
    have h2 : 0 < q := div_pos hν (by linarith)
    nlinarith
  have hn : ‖p₄‖ = 1 := by
    have hsq : ‖p₄‖ ^ 2 = 1 := by
      rw [euclid3_norm_sq]; simp [p₄, Real.sq_sqrt hq_pos.le]
    nlinarith [norm_nonneg p₄]
  have he : 2 * ν < bhBlochEnergy 0 ν κ p₄ := by
    rw [bhBlochEnergy_apply]
    have hsq : p₄ 2 ^ 2 = 1 - q ^ 2 := by simp [p₄, Real.sq_sqrt hq_pos.le]
    have hp0 : p₄ 0 = q := rfl
    rw [hp0, hsq]
    simpa [zero_mul, zero_add] using selfTrapping_energy_gt hν hνκ
  refine ⟨p₄, mem_bhSelfTrappingIslandNeg_iff.mpr ⟨hn, he, ?_⟩⟩
  have hsqrt_pos : 0 < Real.sqrt (1 - q ^ 2) := Real.sqrt_pos.mpr hq_pos
  change -Real.sqrt (1 - q ^ 2) < 0
  linarith

/-- On the Bloch-sphere equator $z = x_2 = 0$, the $\varepsilon = 0$ mean-field energy never exceeds
the hyperbolic separatrix energy $2\nu$ whenever $\nu \ge 0$. -/
theorem bhBlochEnergy_le_of_equator {ν κ : ℝ} (hν : 0 ≤ ν) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hz : x 2 = 0) :
    bhBlochEnergy 0 ν κ x ≤ 2 * ν := by
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [← euclid3_norm_sq, hx, one_pow]
  have hx0_le : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1)]
  rw [bhBlochEnergy_apply, hz]
  nlinarith

/-- **Dynamical disconnection of classical self-trapping islands** (`RESUMBIT.tex`, line 433):
any forward mean-field trajectory at $\varepsilon = 0$ ($\nu \ge 0$) starting in
`bhSelfTrappingIslandPos ν κ` remains in `bhSelfTrappingIslandPos ν κ` for all $t \ge 0$ (and never
enters `bhSelfTrappingIslandNeg ν κ`), and symmetrically for `bhSelfTrappingIslandNeg ν κ`. -/
theorem bhSelfTrappingIsland_forwardInvariant {ν κ : ℝ} (hν : 0 ≤ ν)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt γ (bhBlochVectorField 0 ν κ (γ t)) (Set.Ici 0) t) :
    (γ 0 ∈ bhSelfTrappingIslandPos ν κ →
      ∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ bhSelfTrappingIslandPos ν κ ∧ γ t ∉ bhSelfTrappingIslandNeg ν κ) ∧
    (γ 0 ∈ bhSelfTrappingIslandNeg ν κ →
      ∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ bhSelfTrappingIslandNeg ν κ ∧ γ t ∉ bhSelfTrappingIslandPos ν κ) := by
  have hcons : ∀ {s : ℝ}, 0 ≤ s →
      ‖γ s‖ = ‖γ 0‖ ∧ bhBlochEnergy 0 ν κ (γ s) = bhBlochEnergy 0 ν κ (γ 0) := fun {s} hs ↦ by
    have hIco : ∀ r ∈ Set.Ico 0 (s + 1),
        HasDerivWithinAt γ (bhBlochVectorField 0 ν κ (γ r)) (Set.Ici 0) r :=
      fun r hr ↦ hγ r hr.1
    exact ⟨bhBloch_norm_const hIco ⟨hs, by linarith⟩, bhBlochEnergy_const hIco ⟨hs, by linarith⟩⟩
  have hno_eq : ‖γ 0‖ = 1 → 2 * ν < bhBlochEnergy 0 ν κ (γ 0) →
      ∀ {s : ℝ}, 0 ≤ s → γ s 2 ≠ 0 := by
    intro h0_n h0_e s hs hsz
    obtain ⟨hs_n, hs_e⟩ := hcons hs
    have hle := bhBlochEnergy_le_of_equator (κ := κ) hν (hs_n.trans h0_n) hsz
    linarith
  have hcont : ∀ {t : ℝ}, 0 ≤ t → ContinuousOn (fun s ↦ γ s 2) (Set.Icc 0 t) := by
    intro t _
    let p₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
    exact p₂.continuous.comp_continuousOn fun s hs ↦
      (hγ s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  constructor
  · intro h0 t ht
    obtain ⟨h0_n, h0_e, h0_z⟩ := mem_bhSelfTrappingIslandPos_iff.mp h0
    obtain ⟨ht_n, ht_e⟩ := hcons ht
    have ht_z : 0 < γ t 2 := by
      by_contra hle
      have hle' : γ t 2 ≤ 0 := not_lt.mp hle
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-(γ 0 2)) (-(γ t 2)) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht (hcont ht).neg h0_mem
      exact hno_eq h0_n h0_e hs.1 (by dsimp at hgs; linarith)
    refine ⟨mem_bhSelfTrappingIslandPos_iff.mpr ⟨ht_n.trans h0_n, by linarith, ht_z⟩, ?_⟩
    intro hneg
    obtain ⟨-, -, hlt⟩ := mem_bhSelfTrappingIslandNeg_iff.mp hneg
    linarith
  · intro h0 t ht
    obtain ⟨h0_n, h0_e, h0_z⟩ := mem_bhSelfTrappingIslandNeg_iff.mp h0
    obtain ⟨ht_n, ht_e⟩ := hcons ht
    have ht_z : γ t 2 < 0 := by
      by_contra hge
      have hge' : 0 ≤ γ t 2 := not_lt.mp hge
      have h0_mem : (0 : ℝ) ∈ Set.Icc (γ 0 2) (γ t 2) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht (hcont ht) h0_mem
      exact hno_eq h0_n h0_e hs.1 hfs
    refine ⟨mem_bhSelfTrappingIslandNeg_iff.mpr ⟨ht_n.trans h0_n, by linarith, ht_z⟩, ?_⟩
    intro hpos
    obtain ⟨-, -, hgt⟩ := mem_bhSelfTrappingIslandPos_iff.mp hpos
    linarith

end Papers.arxiv_2606_30276

end
