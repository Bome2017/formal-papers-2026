module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Kieran Ricardo, Oswald
   Knoth, Peter Spichtinger, Hendrik Ranocha, "Entropy-Stable and Well-Balanced Discontinuous
   Galerkin Methods for the Compressible Euler Equations in Vector-Invariant Form",
   arXiv:2610.05820, https://arxiv.org/abs/2610.05820. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.StolarskyMean
public import PaperLib.NumericalAnalysis.SummationByParts.NonconservativeFlux
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_05820.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Continuous and Discrete Hydrostatic Well-Balancedness

Continuous hydrostatic steady-state equations, fluctuation-form finite-volume well-balancedness
characterization, and discrete hydrostatic balance for isothermal and isentropic atmospheres at
rest in both vector-invariant and conservative forms of the compressible Euler equations from
`arXiv:2610.05820` (`2_vector_invariant_form.tex`, Section 5),
proved under standard Lean axioms.

## Main declarations

* **Continuous hydrostatic steady states and ODE invariants**: `viPhysFlux_eq_zero_of_rest`,
  `hydrostatic_steady_state_2d`, `hasDerivAt_isothermal_invariant`,
  `hasDerivAt_isentropic_invariant`.
* **Discrete well-balancedness criteria**: `thm_well_balanced_fluxes`, `lemma_wb`.
* **Isothermal hydrostatic background**: `isothermal_log_theta_jump`, `isothermal_exner_eq`,
  `lemma_wb_temperature`, `mkIsothermalRestState`, `mkIsothermalRestState_mem`,
  `mkIsothermalRestState_injective_of_ne`.
* **Isentropic hydrostatic background and arithmetic-mean sharpness**: `isentropic_exner_jump`,
  `lemma_wb_theta_of_eq`, `lemma_wb_theta`, `lemma_wb_theta_etecThetaFlux`,
  `remark_ricardo_central_theta_wb_isentropic`, `central_theta_isothermal_residual_ne_zero`,
  `central_theta_not_wb_isothermal`, `mkIsentropicRestState`, `mkIsentropicRestState_mem`,
  `mkIsentropicRestState_injective_of_ne`.
* **Conservative-form hydrostatic pressure-geopotential jump identities**:
  `isothermal_conservative_pressure_jump`, `isentropic_conservative_pressure_jump`.

## Source correspondence

* `2_vector_invariant_form.tex`, Section 5: continuous hydrostatic steady states, Theorem 5.1,
  Lemma 5.2, Lemma 5.3, Lemma 5.4, Remark 5.5, and conservative-form pressure-geopotential jump
  identities for isothermal and isentropic rest states.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05820

open NumericalAnalysis.SummationByParts

/-! ### 1. Continuous Hydrostatic Steady States and Discrete Well-Balancedness Criteria -/

/-- At zero velocity `u 1 = 0` and `u 2 = 0`, the physical conservative flux part `viPhysFlux j u`
vanishes identically in both coordinate directions. -/
theorem viPhysFlux_eq_zero_of_rest {u : Fin 5 → ℝ} (hv1 : u 1 = 0) (hv3 : u 2 = 0) (j : Fin 2) :
    viPhysFlux j u = 0 := by
  ext c
  fin_cases c <;> fin_cases j <;> simp [hv1, hv3]

/-- Continuous hydrostatic steady-state property of the 2D vector-invariant Euler system: on a
differentiable rest profile `u(x, z)` satisfying `cp * θ * ∂_j Π + ∂_j φ = 0` for `j = x, z`,
both conservative flux derivatives and both nonconservative products vanish identically. -/
theorem hydrostatic_steady_state_2d {cp cv p0 x z dPix dφx dPiz dφz : ℝ}
    {u : ℝ → ℝ → Fin 5 → ℝ}
    (hrest : ∀ ξ ζ : ℝ, u ξ ζ 1 = 0 ∧ u ξ ζ 2 = 0)
    (hPix : HasDerivAt (fun ξ ↦ exnerPressure cp cv p0 (u ξ z 3)) dPix x)
    (hφx : HasDerivAt (fun ξ ↦ u ξ z 4) dφx x)
    (hPiz : HasDerivAt (fun ζ ↦ exnerPressure cp cv p0 (u x ζ 3)) dPiz z)
    (hφz : HasDerivAt (fun ζ ↦ u x ζ 4) dφz z)
    (hhydro_x : cp * potentialTemp (u x z 0) (u x z 3) * dPix + dφx = 0)
    (hhydro_z : cp * potentialTemp (u x z 0) (u x z 3) * dPiz + dφz = 0) :
    HasDerivAt (fun ξ ↦ viPhysFlux 0 (u ξ z)) 0 x ∧
      HasDerivAt (fun ζ ↦ viPhysFlux 1 (u x ζ)) 0 z ∧
      HasDerivAt (fun ξ ↦ viPhysNonconsVec cp cv p0 0 (u ξ z)) ![0, dPix, dφx] x ∧
      viPhysNonconsMat cp 0 (u x z) *ᵥ ![0, dPix, dφx] = 0 ∧
      HasDerivAt (fun ζ ↦ viPhysNonconsVec cp cv p0 1 (u x ζ)) ![0, dPiz, dφz] z ∧
      viPhysNonconsMat cp 1 (u x z) *ᵥ ![0, dPiz, dφz] = 0 := by
  have hflux_x : (fun ξ ↦ viPhysFlux 0 (u ξ z)) = fun _ ↦ 0 :=
    funext fun ξ ↦ viPhysFlux_eq_zero_of_rest (hrest ξ z).1 (hrest ξ z).2 0
  have hflux_z : (fun ζ ↦ viPhysFlux 1 (u x ζ)) = fun _ ↦ 0 :=
    funext fun ζ ↦ viPhysFlux_eq_zero_of_rest (hrest x ζ).1 (hrest x ζ).2 1
  refine ⟨hflux_x ▸ hasDerivAt_const x 0, hflux_z ▸ hasDerivAt_const z 0, ?_, ?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro col
    fin_cases col
    · have h0 : (fun ξ ↦ u ξ z 2) = fun _ ↦ 0 := funext fun ξ ↦ (hrest ξ z).2
      simpa [h0] using hasDerivAt_const x (0 : ℝ)
    · simpa using hPix
    · simpa using hφx
  · ext row
    fin_cases row
    · simp
    · simp only [Fin.mk_one, Fin.isValue, viPhysNonconsMat_apply, viNonconsMatFrom_mulVec_one,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
        (hrest x z).2, neg_zero, zero_mul, zero_add, hhydro_x]
    · simp [(hrest x z).1]
    · simp
    · simp
  · rw [hasDerivAt_pi]
    intro col
    fin_cases col
    · have h0 : (fun ζ ↦ u x ζ 1) = fun _ ↦ 0 := funext fun ζ ↦ (hrest x ζ).1
      simpa [h0] using hasDerivAt_const z (0 : ℝ)
    · simpa using hPiz
    · simpa using hφz
  · ext row
    fin_cases row
    · simp
    · simp [(hrest x z).2]
    · simp only [Fin.reduceFinMk, Fin.isValue, viPhysNonconsMat_apply, viNonconsMatFrom_mulVec_two,
        one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.zero_apply, (hrest x z).1, neg_zero, zero_mul, zero_add, hhydro_z]
    · simp
    · simp

/-- Continuous ODE integration step for isothermal hydrostatic balance: along a profile with
`Π(x) = T0 / θ(x)` (`θ(x) ≠ 0`), `cp * θ(x) * Π'(x) + φ'(x) = 0` implies
`(cp * T0 * log θ - φ)'(x) = 0`. -/
theorem hasDerivAt_isothermal_invariant {cp T0 x dθ dφ : ℝ} {θ φ : ℝ → ℝ}
    (hθ_ne : θ x ≠ 0) (hθ : HasDerivAt θ dθ x) (hφ : HasDerivAt φ dφ x)
    (hhydro : cp * θ x * (-(T0 * dθ) / θ x ^ 2) + dφ = 0) :
    HasDerivAt (fun ξ ↦ cp * T0 * Real.log (θ ξ) - φ ξ) 0 x := by
  have hd : cp * T0 * (dθ / θ x) - dφ = 0 := by
    have hmul : cp * θ x * (-(T0 * dθ) / θ x ^ 2) = -(cp * T0 * (dθ / θ x)) := by
      field_simp
    linarith
  exact (((hθ.log hθ_ne).const_mul (cp * T0)).sub hφ).congr_deriv hd

/-- Continuous ODE integration step for isentropic hydrostatic balance: for constant background
potential temperature `θ0 ≠ 0` and `cp ≠ 0`, `cp * θ0 * Π'(x) + φ'(x) = 0` implies
`(Π + φ / (cp * θ0))'(x) = 0`. -/
theorem hasDerivAt_isentropic_invariant {cp θ0 x dPi dφ : ℝ} {PiVal φ : ℝ → ℝ}
    (hcp : cp ≠ 0) (hθ0 : θ0 ≠ 0) (hPi : HasDerivAt PiVal dPi x) (hφ : HasDerivAt φ dφ x)
    (hhydro : cp * θ0 * dPi + dφ = 0) :
    HasDerivAt (fun ξ ↦ PiVal ξ + φ ξ / (cp * θ0)) 0 x := by
  have hd : dPi + dφ / (cp * θ0) = 0 := by
    have hne : cp * θ0 ≠ 0 := mul_ne_zero hcp hθ0
    field_simp
    linarith
  exact (hPi.add (hφ.div_const (cp * θ0))).congr_deriv hd

/-- Necessary and sufficient fluctuation-form well-balancedness characterization on a uniform
grid (`Δx ≠ 0`) for symmetric numerical fluxes `(fNum, HNum)` consistent with `viPhysFlux j`. -/
theorem thm_well_balanced_fluxes {cp cv p0 Δx : ℝ} {j : Fin 2} {S : Set (Fin 5 → ℝ)}
    {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ}
    (hΔx : Δx ≠ 0) (hcons : IsConsistentFlux S (viPhysFlux j) fNum)
    (hsymF : IsSymmetricFlux S fNum) (hsymH : IsSymmetricFlux S HNum) :
    (∀ uL ∈ S, ∀ uC ∈ S, ∀ uR ∈ S,
        (1 / Δx) • (fNum uC uR - fNum uL uC) +
          (1 / (2 * Δx)) •
            (HNum uC uR *ᵥ
                (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uC) +
              HNum uL uC *ᵥ
                (viPhysNonconsVec cp cv p0 j uC - viPhysNonconsVec cp cv p0 j uL)) = 0) ↔
      (∀ uL ∈ S, ∀ uR ∈ S,
        fNum uL uR +
          (2⁻¹ : ℝ) •
            (HNum uL uR *ᵥ
              (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL)) =
          viPhysFlux j uL) := by
  have hscale : ∀ uL uC uR : Fin 5 → ℝ,
      (1 / Δx) • (fNum uC uR - fNum uL uC) +
          (1 / (2 * Δx)) •
            (HNum uC uR *ᵥ
                (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uC) +
              HNum uL uC *ᵥ
                (viPhysNonconsVec cp cv p0 j uC - viPhysNonconsVec cp cv p0 j uL)) =
        (1 / Δx) • fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) fNum HNum uL uC uR := by
    intro uL uC uR
    ext c
    simp only [fvNonconsFluxDiff_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1Δx : (1 / Δx : ℝ) ≠ 0 := one_div_ne_zero hΔx
  simp_rw [hscale, smul_eq_zero, or_iff_right h1Δx]
  exact fvNonconsFluxDiff_eq_zero_iff hcons hsymF hsymH

/-- Sufficient vector-invariant hydrostatic well-balancedness condition on a rest-state set `S`:
if `fNum`, `v1Num`, and `v3Num` vanish on `S` and `cp * θNum uL uR * ⟦Π⟧ + ⟦φ⟧ = 0`, then both
the two-point fluctuation identity `fNum + (1/2) HNum ⟦g⟧ = viPhysFlux` and the three-point
finite-volume residual `fvNonconsFluxDiff = 0` hold on `S` (without requiring symmetry of `fNum`).
-/
theorem lemma_wb {cp cv p0 : ℝ} {j : Fin 2} {S : Set (Fin 5 → ℝ)}
    {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {v1Num v3Num θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ}
    (hrest : ∀ u ∈ S, u 1 = 0 ∧ u 2 = 0)
    (hf : ∀ uL ∈ S, ∀ uR ∈ S, fNum uL uR = 0)
    (hv1 : ∀ uL ∈ S, ∀ uR ∈ S, v1Num uL uR = 0)
    (hv3 : ∀ uL ∈ S, ∀ uR ∈ S, v3Num uL uR = 0)
    (hhydro : ∀ uL ∈ S, ∀ uR ∈ S,
      cp * θNum uL uR *
          twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
        twoPointJump (uL 4) (uR 4) = 0) :
    let HNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 3) ℝ :=
      fun uL uR ↦ viNonconsMatFrom cp j (v1Num uL uR) (v3Num uL uR) (θNum uL uR)
    (∀ uL ∈ S, ∀ uR ∈ S,
        HNum uL uR *ᵥ (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL) = 0) ∧
      (∀ uL ∈ S, ∀ uR ∈ S,
        fNum uL uR +
            (2⁻¹ : ℝ) •
              (HNum uL uR *ᵥ
                (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL)) =
          viPhysFlux j uL) ∧
      (∀ uL ∈ S, ∀ uC ∈ S, ∀ uR ∈ S,
        fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) fNum HNum uL uC uR = 0) := by
  intro HNum
  have hH0 : ∀ uL ∈ S, ∀ uR ∈ S,
      HNum uL uR *ᵥ (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL) = 0 := by
    intro uL huL uR huR
    have hhyd := hhydro uL huL uR huR
    rw [twoPointJump_apply, twoPointJump_apply] at hhyd
    ext row
    fin_cases j <;> fin_cases row
    · simp [HNum]
    · simp only [HNum, Fin.zero_eta, Fin.mk_one, Fin.isValue, viNonconsMatFrom_mulVec_one,
        ↓reduceIte, Pi.sub_apply, Pi.zero_apply, viPhysNonconsVec_zero, viPhysNonconsVec_one,
        viPhysNonconsVec_two, hv3 uL huL uR huR, neg_zero, zero_mul, zero_add, hhyd]
    · simp [HNum, hv1 uL huL uR huR]
    · simp [HNum]
    · simp [HNum]
    · simp [HNum]
    · simp [HNum, hv3 uL huL uR huR]
    · simp only [HNum, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, viNonconsMatFrom_mulVec_two,
        one_ne_zero, ↓reduceIte, Pi.sub_apply, Pi.zero_apply, viPhysNonconsVec_zero,
        viPhysNonconsVec_one, viPhysNonconsVec_two, hv1 uL huL uR huR, neg_zero, zero_mul,
        zero_add, hhyd]
    · simp [HNum]
    · simp [HNum]
  refine ⟨hH0, fun uL huL uR huR ↦ ?_, fun uL huL uC huC uR huR ↦ ?_⟩
  · rw [hf uL huL uR huR, hH0 uL huL uR huR, smul_zero, add_zero,
      viPhysFlux_eq_zero_of_rest (hrest uL huL).1 (hrest uL huL).2 j]
  · rw [fvNonconsFluxDiff_apply, hf uC huC uR huR, hf uL huL uC huC,
      hH0 uC huC uR huR, hH0 uL huL uC huC, sub_zero, add_zero, smul_zero, add_zero]

/-! ### 2. Isothermal Hydrostatic Atmosphere and Inverse-Logarithmic Mean Flux -/

/-- Exact two-point logarithmic potential-temperature jump identity `cp * T0 * ⟦log θ⟧ = ⟦φ⟧` on
`isothermalRestSet2D cp cv p0 T0 C0`. -/
theorem isothermal_log_theta_jump {cp cv p0 T0 C0 : ℝ} {uL uR : Fin 5 → ℝ}
    (huL : uL ∈ isothermalRestSet2D cp cv p0 T0 C0)
    (huR : uR ∈ isothermalRestSet2D cp cv p0 T0 C0) :
    cp * T0 * twoPointJump (Real.log (potentialTemp (uL 0) (uL 3)))
        (Real.log (potentialTemp (uR 0) (uR 3))) =
      twoPointJump (uL 4) (uR 4) := by
  rw [mem_isothermalRestSet2D_iff] at huL huR
  rw [twoPointJump_apply, twoPointJump_apply]
  linarith [huL.2.2.2.2, huR.2.2.2.2]

/-- On `isothermalRestSet2D cp cv p0 T0 C0`, the Exner pressure equals `T0 / θ`. -/
theorem isothermal_exner_eq {cp cv p0 T0 C0 : ℝ} {u : Fin 5 → ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (hu : u ∈ isothermalRestSet2D cp cv p0 T0 C0) :
    exnerPressure cp cv p0 (u 3) = T0 / potentialTemp (u 0) (u 3) := by
  rw [mem_isothermalRestSet2D_iff] at hu
  obtain ⟨hadm, _, _, hT, _⟩ := hu
  rw [mem_admissibleAugSet2D_iff] at hadm
  have hθ_ne : potentialTemp (u 0) (u 3) ≠ 0 := (potentialTemp_pos hadm.1 hadm.2).ne'
  have hrel := temperature_eq_potentialTemp_mul_exnerPressure hcv hcp hp0 hadm.1 hadm.2
  rw [hT] at hrel
  exact eq_div_of_mul_eq hθ_ne (by linarith)

/-- Well-balancedness of the inverse-logarithmic potential-temperature flux `etecThetaFlux` across
any two states in `isothermalRestSet2D cp cv p0 T0 C0`. -/
theorem lemma_wb_temperature {cp cv p0 T0 C0 : ℝ} {uL uR : Fin 5 → ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (huL : uL ∈ isothermalRestSet2D cp cv p0 T0 C0)
    (huR : uR ∈ isothermalRestSet2D cp cv p0 T0 C0) :
    cp * etecThetaFlux uL uR *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
      twoPointJump (uL 4) (uR 4) = 0 := by
  have hadmL : 0 < uL 0 ∧ 0 < uL 3 := mem_admissibleAugSet2D_iff.mp
    (mem_isothermalRestSet2D_iff.mp huL).1
  have hadmR : 0 < uR 0 ∧ 0 < uR 3 := mem_admissibleAugSet2D_iff.mp
    (mem_isothermalRestSet2D_iff.mp huR).1
  have hθL : 0 < potentialTemp (uL 0) (uL 3) := potentialTemp_pos hadmL.1 hadmL.2
  have hθR : 0 < potentialTemp (uR 0) (uR 3) := potentialTemp_pos hadmR.1 hadmR.2
  have hPiL := isothermal_exner_eq hcv hcp hp0 huL
  have hPiR := isothermal_exner_eq hcv hcp hp0 huR
  have hjumpPi : twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) =
      T0 * twoPointJump (potentialTemp (uL 0) (uL 3))⁻¹ (potentialTemp (uR 0) (uR 3))⁻¹ := by
    rw [hPiL, hPiR, twoPointJump_apply, twoPointJump_apply, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hjumpPi, etecThetaFlux_apply]
  calc
    cp * invLogThetaMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) *
          (T0 * twoPointJump (potentialTemp (uL 0) (uL 3))⁻¹ (potentialTemp (uR 0) (uR 3))⁻¹) +
        twoPointJump (uL 4) (uR 4)
        = cp * T0 * (invLogThetaMean (potentialTemp (uL 0) (uL 3))
              (potentialTemp (uR 0) (uR 3)) *
            twoPointJump (potentialTemp (uL 0) (uL 3))⁻¹ (potentialTemp (uR 0) (uR 3))⁻¹) +
          twoPointJump (uL 4) (uR 4) := by ring
    _ = -(cp * T0 * twoPointJump (Real.log (potentialTemp (uL 0) (uL 3)))
            (Real.log (potentialTemp (uR 0) (uR 3)))) +
          twoPointJump (uL 4) (uR 4) := by
        rw [invLogThetaMean_mul_twoPointJump_inv hθL hθR]; ring
    _ = 0 := by rw [isothermal_log_theta_jump huL huR]; ring

/-- Closed-form barometric state constructor at geopotential `φ` for an isothermal hydrostatic
atmosphere with temperature `T0` and reference `(θ0, φ0)`. -/
noncomputable def mkIsothermalRestState (cp cv p0 T0 θ0 φ0 φ : ℝ) : Fin 5 → ℝ :=
  let θ := θ0 * Real.exp ((φ - φ0) / (cp * T0))
  let mθ := (p0 / gasConst cp cv) * (T0 / θ) ^ (cv / gasConst cp cv)
  ![mθ / θ, 0, 0, mθ, φ]

theorem mkIsothermalRestState_def (cp cv p0 T0 θ0 φ0 φ : ℝ) :
    mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ =
      let θ := θ0 * Real.exp ((φ - φ0) / (cp * T0))
      let mθ := (p0 / gasConst cp cv) * (T0 / θ) ^ (cv / gasConst cp cv)
      ![mθ / θ, 0, 0, mθ, φ] := by rfl

@[simp, grind =]
theorem mkIsothermalRestState_zero (cp cv p0 T0 θ0 φ0 φ : ℝ) :
    mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ 0 =
      let θ := θ0 * Real.exp ((φ - φ0) / (cp * T0))
      (p0 / gasConst cp cv) * (T0 / θ) ^ (cv / gasConst cp cv) / θ := by rfl

@[simp, grind =]
theorem mkIsothermalRestState_one (cp cv p0 T0 θ0 φ0 φ : ℝ) :
    mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ 1 = 0 := by rfl

@[simp, grind =]
theorem mkIsothermalRestState_two (cp cv p0 T0 θ0 φ0 φ : ℝ) :
    mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ 2 = 0 := by rfl

@[simp, grind =]
theorem mkIsothermalRestState_three (cp cv p0 T0 θ0 φ0 φ : ℝ) :
    mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ 3 =
      (p0 / gasConst cp cv) *
        (T0 / (θ0 * Real.exp ((φ - φ0) / (cp * T0)))) ^ (cv / gasConst cp cv) := by rfl

@[simp, grind =]
theorem mkIsothermalRestState_four (cp cv p0 T0 θ0 φ0 φ : ℝ) :
    mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ 4 = φ := by rfl

/-- For every geopotential `φ : ℝ`, `mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ` belongs to
`isothermalRestSet2D cp cv p0 T0 (cp * T0 * Real.log θ0 - φ0)`. -/
theorem mkIsothermalRestState_mem {cp cv p0 T0 θ0 φ0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hT0 : 0 < T0) (hθ0 : 0 < θ0) (φ : ℝ) :
    mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ ∈
      isothermalRestSet2D cp cv p0 T0 (cp * T0 * Real.log θ0 - φ0) := by
  let R := gasConst cp cv
  have hR : 0 < R := gasConst_pos hcp
  have hcp_pos : 0 < cp := hcv.trans hcp
  let θ := θ0 * Real.exp ((φ - φ0) / (cp * T0))
  have hθ_pos : 0 < θ := mul_pos hθ0 (Real.exp_pos _)
  let mθ := (p0 / R) * (T0 / θ) ^ (cv / R)
  have hmθ_pos : 0 < mθ :=
    mul_pos (div_pos hp0 hR) (Real.rpow_pos_of_pos (div_pos hT0 hθ_pos) _)
  have hρ_pos : 0 < mθ / θ := div_pos hmθ_pos hθ_pos
  have hθ_eval : potentialTemp (mθ / θ) mθ = θ := by
    rw [potentialTemp_apply, div_div_cancel₀ hmθ_pos.ne']
  have hPi_eval : exnerPressure cp cv p0 mθ = T0 / θ := by
    rw [exnerPressure_apply]
    have hbase : mθ * R / p0 = (T0 / θ) ^ (cv / R) := by
      dsimp only [mθ, R]
      have hR_ne : gasConst cp cv ≠ 0 := hR.ne'
      have hp0_ne : p0 ≠ 0 := hp0.ne'
      field_simp
    rw [hbase, ← Real.rpow_mul (div_pos hT0 hθ_pos).le]
    have hexp : cv / R * (gasConst cp cv / cv) = 1 := by
      dsimp only [R]; have : gasConst cp cv ≠ 0 := hR.ne'; have := hcv.ne'; field_simp
    rw [hexp, Real.rpow_one]
  rw [mem_isothermalRestSet2D_iff, mem_admissibleAugSet2D_iff]
  refine ⟨⟨hρ_pos, hmθ_pos⟩, rfl, rfl, ?_, ?_⟩
  · rw [mkIsothermalRestState_zero, mkIsothermalRestState_three,
      temperature_eq_potentialTemp_mul_exnerPressure hcv hcp hp0 hρ_pos hmθ_pos, hθ_eval, hPi_eval,
      mul_div_cancel₀ _ hθ_pos.ne']
  · rw [mkIsothermalRestState_zero, mkIsothermalRestState_three, mkIsothermalRestState_four,
      hθ_eval]
    dsimp only [θ]
    rw [Real.log_mul hθ0.ne' (Real.exp_ne_zero _), Real.log_exp]
    have hcpT : cp * T0 ≠ 0 := (mul_pos hcp_pos hT0).ne'
    field_simp; ring

private lemma eq_of_pressure_eq {cp cv p0 mθ₁ mθ₂ : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hmθ₁ : 0 < mθ₁) (hmθ₂ : 0 < mθ₂)
    (hp : pressure cp cv p0 mθ₁ = pressure cp cv p0 mθ₂) : mθ₁ = mθ₂ := by
  have hR := gasConst_pos hcp
  have hγ := (heatRatio_pos hcv hcp).ne'
  rw [pressure_apply, pressure_apply] at hp
  have hrpow := mul_left_cancel₀ hp0.ne' hp
  have hb₁ : 0 ≤ mθ₁ * gasConst cp cv / p0 := (div_pos (mul_pos hmθ₁ hR) hp0).le
  have hb₂ : 0 ≤ mθ₂ * gasConst cp cv / p0 := (div_pos (mul_pos hmθ₂ hR) hp0).le
  have hbase : mθ₁ * gasConst cp cv / p0 = mθ₂ * gasConst cp cv / p0 := by
    calc mθ₁ * gasConst cp cv / p0
        = ((mθ₁ * gasConst cp cv / p0) ^ heatRatio cp cv) ^ (heatRatio cp cv)⁻¹ := by
          rw [← Real.rpow_mul hb₁, mul_inv_cancel₀ hγ, Real.rpow_one]
      _ = ((mθ₂ * gasConst cp cv / p0) ^ heatRatio cp cv) ^ (heatRatio cp cv)⁻¹ := by rw [hrpow]
      _ = mθ₂ * gasConst cp cv / p0 := by
          rw [← Real.rpow_mul hb₂, mul_inv_cancel₀ hγ, Real.rpow_one]
  exact mul_right_cancel₀ hR.ne' ((div_left_inj₀ hp0.ne').mp hbase)

/-- Distinct geopotentials `φ₁ ≠ φ₂` yield isothermal rest states with strictly distinct densities,
pressures, potential temperatures, and geopotentials. -/
theorem mkIsothermalRestState_injective_of_ne {cp cv p0 T0 θ0 φ0 φ₁ φ₂ : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hT0 : 0 < T0) (hθ0 : 0 < θ0)
    (hne : φ₁ ≠ φ₂) :
    let u₁ := mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ₁
    let u₂ := mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ₂
    u₁ 0 ≠ u₂ 0 ∧ pressure cp cv p0 (u₁ 3) ≠ pressure cp cv p0 (u₂ 3) ∧
      potentialTemp (u₁ 0) (u₁ 3) ≠ potentialTemp (u₂ 0) (u₂ 3) ∧ u₁ 4 ≠ u₂ 4 := by
  intro u₁ u₂
  have hm₁ := mkIsothermalRestState_mem (φ0 := φ0) hcv hcp hp0 hT0 hθ0 φ₁
  have hm₂ := mkIsothermalRestState_mem (φ0 := φ0) hcv hcp hp0 hT0 hθ0 φ₂
  have hjump := isothermal_log_theta_jump hm₁ hm₂
  rw [mkIsothermalRestState_four, mkIsothermalRestState_four, twoPointJump_apply,
    twoPointJump_apply] at hjump
  have hθ_ne : potentialTemp (u₁ 0) (u₁ 3) ≠ potentialTemp (u₂ 0) (u₂ 3) := fun heq ↦ by
    rw [heq, sub_self, mul_zero] at hjump
    exact hne (sub_eq_zero.mp hjump.symm).symm
  have hT₁ := (mem_isothermalRestSet2D_iff.mp hm₁).2.2.2.1
  have hT₂ := (mem_isothermalRestSet2D_iff.mp hm₂).2.2.2.1
  have hadm₁ := mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp hm₁).1
  have hadm₂ := mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp hm₂).1
  have hR_ne : gasConst cp cv ≠ 0 := (gasConst_pos hcp).ne'
  have hp₁ : pressure cp cv p0 (u₁ 3) = u₁ 0 * gasConst cp cv * T0 := by
    rw [temperature_apply] at hT₁
    exact ((div_eq_iff (mul_ne_zero hadm₁.1.ne' hR_ne)).mp hT₁).trans (by ring)
  have hp₂ : pressure cp cv p0 (u₂ 3) = u₂ 0 * gasConst cp cv * T0 := by
    rw [temperature_apply] at hT₂
    exact ((div_eq_iff (mul_ne_zero hadm₂.1.ne' hR_ne)).mp hT₂).trans (by ring)
  have hmθ_ne : u₁ 3 ≠ u₂ 3 := fun hmθ_eq ↦ hθ_ne <| by
    have hPi_eq : exnerPressure cp cv p0 (u₁ 3) = exnerPressure cp cv p0 (u₂ 3) := by rw [hmθ_eq]
    rw [isothermal_exner_eq hcv hcp hp0 hm₁, isothermal_exner_eq hcv hcp hp0 hm₂] at hPi_eq
    have hmul := (div_eq_div_iff (potentialTemp_pos hadm₁.1 hadm₁.2).ne'
      (potentialTemp_pos hadm₂.1 hadm₂.2).ne').mp hPi_eq
    exact (mul_left_cancel₀ hT0.ne' hmul).symm
  have hp_ne : pressure cp cv p0 (u₁ 3) ≠ pressure cp cv p0 (u₂ 3) :=
    fun hp_eq ↦ hmθ_ne (eq_of_pressure_eq hcv hcp hp0 hadm₁.2 hadm₂.2 hp_eq)
  have hρ_ne : u₁ 0 ≠ u₂ 0 := fun hρ_eq ↦ hp_ne (by rw [hp₁, hp₂, hρ_eq])
  exact ⟨hρ_ne, hp_ne, hθ_ne, by simpa only [u₁, u₂, mkIsothermalRestState_four] using hne⟩

/-! ### 3. Isentropic Hydrostatic Atmosphere and Consistent Two-Point Fluxes -/

/-- Exact Exner-pressure jump relation `⟦Π⟧ = -⟦φ⟧ / (cp * θ0)` on `isentropicRestSet2D`. -/
theorem isentropic_exner_jump {cp cv p0 θ0 Pi0 : ℝ} {uL uR : Fin 5 → ℝ}
    (huL : uL ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (huR : uR ∈ isentropicRestSet2D cp cv p0 θ0 Pi0) :
    twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) =
      -twoPointJump (uL 4) (uR 4) / (cp * θ0) := by
  rw [mem_isentropicRestSet2D_iff] at huL huR
  rw [twoPointJump_apply, twoPointJump_apply, huL.2.2.2.2, huR.2.2.2.2]
  ring

/-- Well-balancedness on `isentropicRestSet2D` for any state-level numerical potential-temperature
flux `θNum` that evaluates to `θ0` on `(uL, uR)`. -/
theorem lemma_wb_theta_of_eq {cp cv p0 θ0 Pi0 : ℝ} {uL uR : Fin 5 → ℝ}
    {θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ} (hcp : cp ≠ 0)
    (huL : uL ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (huR : uR ∈ isentropicRestSet2D cp cv p0 θ0 Pi0) (hθ : θNum uL uR = θ0) :
    cp * θNum uL uR *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
      twoPointJump (uL 4) (uR 4) = 0 := by
  have hadmL := mem_admissibleAugSet2D_iff.mp (mem_isentropicRestSet2D_iff.mp huL).1
  have hθ0_pos : 0 < θ0 :=
    (mem_isentropicRestSet2D_iff.mp huL).2.2.2.1 ▸ potentialTemp_pos hadmL.1 hadmL.2
  have hden : cp * θ0 ≠ 0 := mul_ne_zero hcp hθ0_pos.ne'
  rw [hθ, isentropic_exner_jump huL huR, mul_div_cancel₀ _ hden]
  ring

/-- Any consistent two-point function `θTwoPt` of `(θL, θR)` (`∀ θ > 0, θTwoPt θ θ = θ`) preserves
the isentropic hydrostatic balance across all states in `isentropicRestSet2D`. -/
theorem lemma_wb_theta {cp cv p0 θ0 Pi0 : ℝ} {uL uR : Fin 5 → ℝ} {θTwoPt : ℝ → ℝ → ℝ}
    (hcp : cp ≠ 0) (huL : uL ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (huR : uR ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (hcons : ∀ θ : ℝ, 0 < θ → θTwoPt θ θ = θ) :
    cp * θTwoPt (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
      twoPointJump (uL 4) (uR 4) = 0 := by
  have hadmL := mem_admissibleAugSet2D_iff.mp (mem_isentropicRestSet2D_iff.mp huL).1
  have hθL := (mem_isentropicRestSet2D_iff.mp huL).2.2.2.1
  have hθR := (mem_isentropicRestSet2D_iff.mp huR).2.2.2.1
  have hθ0_pos : 0 < θ0 := hθL ▸ potentialTemp_pos hadmL.1 hadmL.2
  exact lemma_wb_theta_of_eq
    (θNum := fun vL vR ↦ θTwoPt (potentialTemp (vL 0) (vL 3)) (potentialTemp (vR 0) (vR 3)))
    hcp huL huR (by rw [hθL, hθR, hcons θ0 hθ0_pos])

/-- Specialization of isentropic well-balancedness to `etecThetaFlux`. -/
theorem lemma_wb_theta_etecThetaFlux {cp cv p0 θ0 Pi0 : ℝ} {uL uR : Fin 5 → ℝ}
    (hcp : cp ≠ 0) (huL : uL ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (huR : uR ∈ isentropicRestSet2D cp cv p0 θ0 Pi0) :
    cp * etecThetaFlux uL uR *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
      twoPointJump (uL 4) (uR 4) = 0 := by
  rw [etecThetaFlux_apply]
  exact lemma_wb_theta hcp huL huR fun θ _ ↦ invLogThetaMean_self θ

/-- The central arithmetic mean `twoPointMean θL θR` of Ricardo et al. is consistent and therefore
preserves isentropic hydrostatic balance exactly on `isentropicRestSet2D`. -/
theorem remark_ricardo_central_theta_wb_isentropic {cp cv p0 θ0 Pi0 : ℝ} {uL uR : Fin 5 → ℝ}
    (hcp : cp ≠ 0) (huL : uL ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (huR : uR ∈ isentropicRestSet2D cp cv p0 θ0 Pi0) :
    cp * twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
      twoPointJump (uL 4) (uR 4) = 0 :=
  lemma_wb_theta hcp huL huR fun θ _ ↦ twoPointMean_self θ

/-- Sharpness of the inverse-logarithmic mean on isothermal atmospheres: for any two states in
`isothermalRestSet2D` at distinct geopotentials `uL 4 ≠ uR 4`, replacing `etecThetaFlux` by the
central arithmetic mean `twoPointMean θL θR` produces a strictly nonzero hydrostatic residual. -/
theorem central_theta_isothermal_residual_ne_zero {cp cv p0 T0 C0 : ℝ} {uL uR : Fin 5 → ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (huL : uL ∈ isothermalRestSet2D cp cv p0 T0 C0)
    (huR : uR ∈ isothermalRestSet2D cp cv p0 T0 C0) (hφ : uL 4 ≠ uR 4) :
    cp * twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
      twoPointJump (uL 4) (uR 4) ≠ 0 := by
  have hadmL := mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp huL).1
  have hadmR := mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp huR).1
  have hθL_pos : 0 < potentialTemp (uL 0) (uL 3) := potentialTemp_pos hadmL.1 hadmL.2
  have hθR_pos : 0 < potentialTemp (uR 0) (uR 3) := potentialTemp_pos hadmR.1 hadmR.2
  have hT0_pos : 0 < T0 :=
    (mem_isothermalRestSet2D_iff.mp huL).2.2.2.1 ▸ temperature_pos hcp hp0 hadmL.1 hadmL.2
  have hwb := lemma_wb_temperature hcv hcp hp0 huL huR
  have hlog := isothermal_log_theta_jump huL huR
  have hθ_ne : potentialTemp (uL 0) (uL 3) ≠ potentialTemp (uR 0) (uR 3) := by
    intro heq
    rw [heq, twoPointJump_self, mul_zero, twoPointJump_apply] at hlog
    exact hφ (sub_eq_zero.mp hlog.symm).symm
  have hPi_ne :
      twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) ≠ 0 := by
    rw [isothermal_exner_eq hcv hcp hp0 huL, isothermal_exner_eq hcv hcp hp0 huR,
      twoPointJump_apply]
    intro hsub
    have hdiv := sub_eq_zero.mp hsub
    have hmul := (div_eq_div_iff hθR_pos.ne' hθL_pos.ne').mp hdiv
    exact hθ_ne (mul_left_cancel₀ hT0_pos.ne' hmul)
  have hlt_mean :
      etecThetaFlux uL uR <
        twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) := by
    rw [etecThetaFlux_apply, invLogThetaMean_apply, twoPointMean_apply]
    have hlt_gm := Real.inv_logMean_inv_lt_sqrt_mul hθL_pos hθR_pos hθ_ne
    have hgm_am : √(potentialTemp (uL 0) (uL 3) * potentialTemp (uR 0) (uR 3)) ≤
        (potentialTemp (uL 0) (uL 3) + potentialTemp (uR 0) (uR 3)) / 2 := by
      have hsq : 0 ≤ (√(potentialTemp (uL 0) (uL 3)) - √(potentialTemp (uR 0) (uR 3))) ^ 2 :=
        sq_nonneg _
      have hm := Real.sqrt_mul hθL_pos.le (potentialTemp (uR 0) (uR 3))
      have hsL := Real.sq_sqrt hθL_pos.le
      have hsR := Real.sq_sqrt hθR_pos.le
      nlinarith
    exact hlt_gm.trans_le hgm_am
  have hdiff_eq :
      cp * twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) *
          twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
        twoPointJump (uL 4) (uR 4) =
      cp * (twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) -
          etecThetaFlux uL uR) *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) := by
    linarith
  rw [hdiff_eq]
  exact mul_ne_zero (mul_ne_zero (hcv.trans hcp).ne' (sub_pos.mpr hlt_mean).ne') hPi_ne

/-- Concrete witness that `twoPointMean θL θR` violates isothermal hydrostatic well-balancedness
between any two distinct heights `φ₁ ≠ φ₂` of `mkIsothermalRestState`. -/
theorem central_theta_not_wb_isothermal {cp cv p0 T0 θ0 φ0 φ₁ φ₂ : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hT0 : 0 < T0) (hθ0 : 0 < θ0)
    (hne : φ₁ ≠ φ₂) :
    let uL := mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ₁
    let uR := mkIsothermalRestState cp cv p0 T0 θ0 φ0 φ₂
    cp * twoPointMean (potentialTemp (uL 0) (uL 3)) (potentialTemp (uR 0) (uR 3)) *
        twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
      twoPointJump (uL 4) (uR 4) ≠ 0 := by
  refine central_theta_isothermal_residual_ne_zero hcv hcp hp0
    (mkIsothermalRestState_mem (φ0 := φ0) hcv hcp hp0 hT0 hθ0 φ₁)
    (mkIsothermalRestState_mem (φ0 := φ0) hcv hcp hp0 hT0 hθ0 φ₂) ?_
  simpa only [mkIsothermalRestState_four] using hne

/-- Closed-form barometric state constructor at geopotential `φ < cp * θ0 * Pi0` for an isentropic
hydrostatic atmosphere with potential temperature `θ0` and surface Exner pressure `Pi0`. -/
noncomputable def mkIsentropicRestState (cp cv p0 θ0 Pi0 φ : ℝ) : Fin 5 → ℝ :=
  let PiVal := Pi0 - φ / (cp * θ0)
  let mθ := (p0 / gasConst cp cv) * PiVal ^ (cv / gasConst cp cv)
  ![mθ / θ0, 0, 0, mθ, φ]

theorem mkIsentropicRestState_def (cp cv p0 θ0 Pi0 φ : ℝ) :
    mkIsentropicRestState cp cv p0 θ0 Pi0 φ =
      let PiVal := Pi0 - φ / (cp * θ0)
      let mθ := (p0 / gasConst cp cv) * PiVal ^ (cv / gasConst cp cv)
      ![mθ / θ0, 0, 0, mθ, φ] := by rfl

@[simp, grind =]
theorem mkIsentropicRestState_zero (cp cv p0 θ0 Pi0 φ : ℝ) :
    mkIsentropicRestState cp cv p0 θ0 Pi0 φ 0 =
      (p0 / gasConst cp cv) * (Pi0 - φ / (cp * θ0)) ^ (cv / gasConst cp cv) / θ0 := by rfl

@[simp, grind =]
theorem mkIsentropicRestState_one (cp cv p0 θ0 Pi0 φ : ℝ) :
    mkIsentropicRestState cp cv p0 θ0 Pi0 φ 1 = 0 := by rfl

@[simp, grind =]
theorem mkIsentropicRestState_two (cp cv p0 θ0 Pi0 φ : ℝ) :
    mkIsentropicRestState cp cv p0 θ0 Pi0 φ 2 = 0 := by rfl

@[simp, grind =]
theorem mkIsentropicRestState_three (cp cv p0 θ0 Pi0 φ : ℝ) :
    mkIsentropicRestState cp cv p0 θ0 Pi0 φ 3 =
      (p0 / gasConst cp cv) * (Pi0 - φ / (cp * θ0)) ^ (cv / gasConst cp cv) := by rfl

@[simp, grind =]
theorem mkIsentropicRestState_four (cp cv p0 θ0 Pi0 φ : ℝ) :
    mkIsentropicRestState cp cv p0 θ0 Pi0 φ 4 = φ := by rfl

/-- For every geopotential `φ < cp * θ0 * Pi0`, `mkIsentropicRestState cp cv p0 θ0 Pi0 φ` belongs
to `isentropicRestSet2D cp cv p0 θ0 Pi0`. -/
theorem mkIsentropicRestState_mem {cp cv p0 θ0 Pi0 φ : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hθ0 : 0 < θ0)
    (hφ : φ < cp * θ0 * Pi0) :
    mkIsentropicRestState cp cv p0 θ0 Pi0 φ ∈ isentropicRestSet2D cp cv p0 θ0 Pi0 := by
  let R := gasConst cp cv
  have hR : 0 < R := gasConst_pos hcp
  have hcpθ : 0 < cp * θ0 := mul_pos (hcv.trans hcp) hθ0
  let PiVal := Pi0 - φ / (cp * θ0)
  have hPi_pos : 0 < PiVal := sub_pos.mpr ((div_lt_iff₀ hcpθ).mpr (by linarith))
  let mθ := (p0 / R) * PiVal ^ (cv / R)
  have hmθ_pos : 0 < mθ := mul_pos (div_pos hp0 hR) (Real.rpow_pos_of_pos hPi_pos _)
  have hρ_pos : 0 < mθ / θ0 := div_pos hmθ_pos hθ0
  rw [mem_isentropicRestSet2D_iff, mem_admissibleAugSet2D_iff]
  refine ⟨⟨hρ_pos, hmθ_pos⟩, rfl, rfl, ?_, ?_⟩
  · rw [mkIsentropicRestState_zero, mkIsentropicRestState_three, potentialTemp_apply,
      div_div_cancel₀ hmθ_pos.ne']
  · rw [mkIsentropicRestState_three, mkIsentropicRestState_four, exnerPressure_apply]
    have hbase : mθ * R / p0 = PiVal ^ (cv / R) := by
      dsimp only [mθ, R]
      have hR_ne : gasConst cp cv ≠ 0 := hR.ne'
      have hp0_ne : p0 ≠ 0 := hp0.ne'
      field_simp
    rw [hbase, ← Real.rpow_mul hPi_pos.le]
    have hexp : cv / R * (gasConst cp cv / cv) = 1 := by
      dsimp only [R]
      have hR_ne : gasConst cp cv ≠ 0 := hR.ne'
      have hcv_ne : cv ≠ 0 := hcv.ne'
      field_simp
    rw [hexp, Real.rpow_one]

/-- Distinct geopotentials `φ₁ ≠ φ₂` below `cp * θ0 * Pi0` yield isentropic rest states with
strictly distinct densities, pressures, Exner pressures, and geopotentials. -/
theorem mkIsentropicRestState_injective_of_ne {cp cv p0 θ0 Pi0 φ₁ φ₂ : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hθ0 : 0 < θ0)
    (hφ₁ : φ₁ < cp * θ0 * Pi0) (hφ₂ : φ₂ < cp * θ0 * Pi0) (hne : φ₁ ≠ φ₂) :
    let u₁ := mkIsentropicRestState cp cv p0 θ0 Pi0 φ₁
    let u₂ := mkIsentropicRestState cp cv p0 θ0 Pi0 φ₂
    u₁ 0 ≠ u₂ 0 ∧ pressure cp cv p0 (u₁ 3) ≠ pressure cp cv p0 (u₂ 3) ∧
      exnerPressure cp cv p0 (u₁ 3) ≠ exnerPressure cp cv p0 (u₂ 3) ∧ u₁ 4 ≠ u₂ 4 := by
  intro u₁ u₂
  have hm₁ := mkIsentropicRestState_mem hcv hcp hp0 hθ0 hφ₁
  have hm₂ := mkIsentropicRestState_mem hcv hcp hp0 hθ0 hφ₂
  have hcpθ : cp * θ0 ≠ 0 := (mul_pos (hcv.trans hcp) hθ0).ne'
  have hjump := isentropic_exner_jump hm₁ hm₂
  rw [mkIsentropicRestState_four, mkIsentropicRestState_four, twoPointJump_apply,
    twoPointJump_apply] at hjump
  have hPi_ne : exnerPressure cp cv p0 (u₁ 3) ≠ exnerPressure cp cv p0 (u₂ 3) := by
    intro hPi_eq
    rw [hPi_eq, sub_self] at hjump
    have hsub : -(φ₂ - φ₁) = 0 := (div_eq_zero_iff.mp hjump.symm).resolve_right hcpθ
    exact hne (by linarith)
  have hmθ_ne : u₁ 3 ≠ u₂ 3 := fun hmθ_eq ↦ hPi_ne (by rw [hmθ_eq])
  have hadm₁ := mem_admissibleAugSet2D_iff.mp (mem_isentropicRestSet2D_iff.mp hm₁).1
  have hadm₂ := mem_admissibleAugSet2D_iff.mp (mem_isentropicRestSet2D_iff.mp hm₂).1
  have hρ_ne : u₁ 0 ≠ u₂ 0 := fun hρ_eq ↦ hmθ_ne <| by
    have hθ₁ := (mem_isentropicRestSet2D_iff.mp hm₁).2.2.2.1
    have hθ₂ := (mem_isentropicRestSet2D_iff.mp hm₂).2.2.2.1
    have hmθ₁ : u₁ 0 * θ0 = u₁ 3 := by rw [← hθ₁, mul_potentialTemp hadm₁.1.ne']
    have hmθ₂ : u₂ 0 * θ0 = u₂ 3 := by rw [← hθ₂, mul_potentialTemp hadm₂.1.ne']
    linarith [congrArg (· * θ0) hρ_eq]
  have hp_ne : pressure cp cv p0 (u₁ 3) ≠ pressure cp cv p0 (u₂ 3) :=
    fun hp_eq ↦ hmθ_ne (eq_of_pressure_eq hcv hcp hp0 hadm₁.2 hadm₂.2 hp_eq)
  exact ⟨hρ_ne, hp_ne, hPi_ne, by simpa only [u₁, u₂, mkIsentropicRestState_four] using hne⟩

/-! ### 4. Conservative-Form Hydrostatic Pressure-Geopotential Jump Identities -/

private lemma isothermal_log_rho_theta_const {cp cv p0 T0 C0 : ℝ} {q : Fin 5 → ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (hq : q ∈ isothermalRestSet2D cp cv p0 T0 C0) :
    pressure cp cv p0 (q 3) = q 0 * gasConst cp cv * T0 ∧
      gasConst cp cv * Real.log (q 0) + cp * Real.log (potentialTemp (q 0) (q 3)) =
        cv * Real.log T0 - gasConst cp cv * Real.log (gasConst cp cv / p0) := by
  have hadm := mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp hq).1
  have hT := (mem_isothermalRestSet2D_iff.mp hq).2.2.2.1
  have hR_pos : 0 < gasConst cp cv := gasConst_pos hcp
  have hT0_pos : 0 < T0 := hT ▸ temperature_pos hcp hp0 hadm.1 hadm.2
  have hθ_pos : 0 < potentialTemp (q 0) (q 3) := potentialTemp_pos hadm.1 hadm.2
  have hp_eq : pressure cp cv p0 (q 3) = q 0 * gasConst cp cv * T0 := by
    rw [temperature_apply] at hT
    exact ((div_eq_iff (mul_ne_zero hadm.1.ne' hR_pos.ne')).mp hT).trans (by ring)
  have hPi := isothermal_exner_eq hcv hcp hp0 hq
  have hlogPi : Real.log (exnerPressure cp cv p0 (q 3)) =
      Real.log T0 - Real.log (potentialTemp (q 0) (q 3)) := by
    rw [hPi, Real.log_div hT0_pos.ne' hθ_pos.ne']
  have hbase_pos : 0 < q 3 * gasConst cp cv / p0 := div_pos (mul_pos hadm.2 hR_pos) hp0
  have hq3_split : q 3 * gasConst cp cv / p0 =
      q 0 * potentialTemp (q 0) (q 3) * (gasConst cp cv / p0) := by
    rw [mul_potentialTemp hadm.1.ne', mul_div_assoc]
  rw [exnerPressure_apply, Real.log_rpow hbase_pos, hq3_split,
    Real.log_mul (mul_pos hadm.1 hθ_pos).ne' (div_pos hR_pos hp0).ne',
    Real.log_mul hadm.1.ne' hθ_pos.ne'] at hlogPi
  have hmul_cv := congrArg (cv * ·) hlogPi
  have hcancel : cv * (gasConst cp cv / cv *
      (Real.log (q 0) + Real.log (potentialTemp (q 0) (q 3)) +
        Real.log (gasConst cp cv / p0))) =
      gasConst cp cv *
        (Real.log (q 0) + Real.log (potentialTemp (q 0) (q 3)) +
          Real.log (gasConst cp cv / p0)) := by
    have hcv_ne : cv ≠ 0 := hcv.ne'
    field_simp
  rw [hcancel] at hmul_cv
  refine ⟨hp_eq, ?_⟩
  rw [gasConst_apply] at hmul_cv ⊢
  linarith

/-- Exact conservative-form hydrostatic jump identity `⟦p⟧ + {{ρ}}_log * ⟦φ⟧ = 0` on
`isothermalRestSet2D cp cv p0 T0 C0`. -/
theorem isothermal_conservative_pressure_jump {cp cv p0 T0 C0 : ℝ} {qL qR : Fin 5 → ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (hqL : qL ∈ isothermalRestSet2D cp cv p0 T0 C0)
    (hqR : qR ∈ isothermalRestSet2D cp cv p0 T0 C0) :
    twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) +
      Real.logMean (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4) = 0 := by
  have hadmL := mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp hqL).1
  have hadmR := mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp hqR).1
  obtain ⟨hpL, hlogL⟩ := isothermal_log_rho_theta_const hcv hcp hp0 hqL
  obtain ⟨hpR, hlogR⟩ := isothermal_log_rho_theta_const hcv hcp hp0 hqR
  have hlog_diff :
      gasConst cp cv * (Real.log (qR 0) - Real.log (qL 0)) =
        -cp * (Real.log (potentialTemp (qR 0) (qR 3)) -
          Real.log (potentialTemp (qL 0) (qL 3))) := by
    linarith
  have hφ_jump := isothermal_log_theta_jump hqL hqR
  rw [twoPointJump_apply] at hφ_jump
  have hRT_log :
      gasConst cp cv * T0 * (Real.log (qR 0) - Real.log (qL 0)) =
        -twoPointJump (qL 4) (qR 4) := by
    calc
      gasConst cp cv * T0 * (Real.log (qR 0) - Real.log (qL 0))
          = T0 * (gasConst cp cv * (Real.log (qR 0) - Real.log (qL 0))) := by ring
      _ = -(cp * T0 * (Real.log (potentialTemp (qR 0) (qR 3)) -
            Real.log (potentialTemp (qL 0) (qL 3)))) := by rw [hlog_diff]; ring
      _ = -twoPointJump (qL 4) (qR 4) := by rw [hφ_jump]
  have hmean := Real.sub_log_mul_logMean hadmR.1 hadmL.1
  rw [Real.logMean_comm (qR 0) (qL 0)] at hmean
  rw [twoPointJump_apply, hpL, hpR]
  calc
    qR 0 * gasConst cp cv * T0 - qL 0 * gasConst cp cv * T0 +
          Real.logMean (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4)
        = gasConst cp cv * T0 * (qR 0 - qL 0) +
            Real.logMean (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4) := by ring
    _ = gasConst cp cv * T0 * ((Real.log (qR 0) - Real.log (qL 0)) *
            Real.logMean (qL 0) (qR 0)) +
          Real.logMean (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4) := by rw [← hmean]
    _ = (gasConst cp cv * T0 * (Real.log (qR 0) - Real.log (qL 0)) +
          twoPointJump (qL 4) (qR 4)) * Real.logMean (qL 0) (qR 0) +
        Real.logMean (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4) -
        twoPointJump (qL 4) (qR 4) * Real.logMean (qL 0) (qR 0) := by ring
    _ = 0 := by rw [hRT_log]; ring

/-- Exact conservative-form hydrostatic jump identity `⟦p⟧ + {{ρ}}_γ * ⟦φ⟧ = 0` on
`isentropicRestSet2D cp cv p0 θ0 Pi0`, where `{{ρ}}_γ = Real.stolarskyDiffMean (heatRatio cp cv)`.
-/
theorem isentropic_conservative_pressure_jump {cp cv p0 θ0 Pi0 : ℝ} {qL qR : Fin 5 → ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (hqL : qL ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (hqR : qR ∈ isentropicRestSet2D cp cv p0 θ0 Pi0) :
    twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) +
      Real.stolarskyDiffMean (heatRatio cp cv) (qL 0) (qR 0) *
        twoPointJump (qL 4) (qR 4) = 0 := by
  let γ := heatRatio cp cv
  let R := gasConst cp cv
  have hadmL := mem_admissibleAugSet2D_iff.mp (mem_isentropicRestSet2D_iff.mp hqL).1
  have hadmR := mem_admissibleAugSet2D_iff.mp (mem_isentropicRestSet2D_iff.mp hqR).1
  have hθL := (mem_isentropicRestSet2D_iff.mp hqL).2.2.2.1
  have hθR := (mem_isentropicRestSet2D_iff.mp hqR).2.2.2.1
  have hθ0_pos : 0 < θ0 := hθL ▸ potentialTemp_pos hadmL.1 hadmL.2
  have hR_pos : 0 < R := gasConst_pos hcp
  have hγ_gt1 : 1 < γ := one_lt_heatRatio hcv hcp
  have hγ_pos : 0 < γ := heatRatio_pos hcv hcp
  let B := θ0 * R / p0
  have hB_pos : 0 < B := div_pos (mul_pos hθ0_pos hR_pos) hp0
  have hqL3 : qL 3 = qL 0 * θ0 := by rw [← hθL, mul_potentialTemp hadmL.1.ne']
  have hqR3 : qR 3 = qR 0 * θ0 := by rw [← hθR, mul_potentialTemp hadmR.1.ne']
  have hp_scale : ∀ ρ : ℝ, 0 ≤ ρ →
      pressure cp cv p0 (ρ * θ0) = θ0 * R * B ^ (γ - 1) * ρ ^ γ := fun ρ hρ ↦ by
    have hsplit : ρ * θ0 * R / p0 = B * ρ := by dsimp only [B]; ring
    have hBpow : p0 * B ^ γ = θ0 * R * B ^ (γ - 1) := by
      have hexp : γ = 1 + (γ - 1) := by ring
      conv_lhs => rw [hexp, Real.rpow_add hB_pos, Real.rpow_one]
      dsimp only [B]
      have hp0_ne : p0 ≠ 0 := hp0.ne'
      field_simp
    calc
      pressure cp cv p0 (ρ * θ0)
          = p0 * (B * ρ) ^ γ := by rw [pressure_apply, hsplit]
      _ = (p0 * B ^ γ) * ρ ^ γ := by rw [Real.mul_rpow hB_pos.le hρ, mul_assoc]
      _ = θ0 * R * B ^ (γ - 1) * ρ ^ γ := by rw [hBpow]
  have hPi_scale : ∀ ρ : ℝ, 0 ≤ ρ →
      exnerPressure cp cv p0 (ρ * θ0) = B ^ (γ - 1) * ρ ^ (γ - 1) := fun ρ hρ ↦ by
    have hsplit : ρ * θ0 * R / p0 = B * ρ := by dsimp only [B]; ring
    rw [exnerPressure_eq_rpow_sub_one hcv.ne', hsplit, Real.mul_rpow hB_pos.le hρ]
  have hstol := Real.stolarskyDiffMean_mul_sub_rpow hγ_gt1 hadmR.1.le hadmL.1.le
  rw [Real.stolarskyDiffMean_comm γ (qR 0) (qL 0)] at hstol
  have hcp_rel : cp * ((γ - 1) / γ) = R := by
    have h1 := cp_mul_heatRatio_sub_one (cp := cp) hcv.ne'
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    dsimp only [γ, R] at hγ_ne ⊢
    calc
      cp * ((heatRatio cp cv - 1) / heatRatio cp cv)
          = cp * (heatRatio cp cv - 1) / heatRatio cp cv := by ring
      _ = heatRatio cp cv * gasConst cp cv / heatRatio cp cv := by rw [h1]
      _ = gasConst cp cv := mul_div_cancel_left₀ _ hγ_ne
  have hPi_jump := isentropic_exner_jump hqL hqR
  have hcpθ_ne : cp * θ0 ≠ 0 := (mul_pos (hcv.trans hcp) hθ0_pos).ne'
  have hφ_eq : twoPointJump (qL 4) (qR 4) =
      -(cp * θ0 * twoPointJump (exnerPressure cp cv p0 (qL 3))
          (exnerPressure cp cv p0 (qR 3))) := by
    rw [hPi_jump, mul_div_cancel₀ _ hcpθ_ne]; ring
  rw [hφ_eq, twoPointJump_apply (pressure cp cv p0 (qL 3)),
    twoPointJump_apply (exnerPressure cp cv p0 (qL 3)),
    hqL3, hqR3, hp_scale (qL 0) hadmL.1.le, hp_scale (qR 0) hadmR.1.le,
    hPi_scale (qL 0) hadmL.1.le, hPi_scale (qR 0) hadmR.1.le]
  calc
    θ0 * R * B ^ (γ - 1) * qR 0 ^ γ - θ0 * R * B ^ (γ - 1) * qL 0 ^ γ +
          Real.stolarskyDiffMean γ (qL 0) (qR 0) *
            -(cp * θ0 * (B ^ (γ - 1) * qR 0 ^ (γ - 1) - B ^ (γ - 1) * qL 0 ^ (γ - 1)))
        = θ0 * R * B ^ (γ - 1) * (qR 0 ^ γ - qL 0 ^ γ) -
            cp * θ0 * B ^ (γ - 1) *
              (Real.stolarskyDiffMean γ (qL 0) (qR 0) * (qR 0 ^ (γ - 1) - qL 0 ^ (γ - 1))) := by
          ring
    _ = θ0 * R * B ^ (γ - 1) * (qR 0 ^ γ - qL 0 ^ γ) -
          θ0 * (cp * ((γ - 1) / γ)) * B ^ (γ - 1) * (qR 0 ^ γ - qL 0 ^ γ) := by
          rw [hstol]; ring
    _ = 0 := by rw [hcp_rel]; ring

end Papers.arxiv_2610_05820
