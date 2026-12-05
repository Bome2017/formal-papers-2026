module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Traveling-Wave Ansatz, ODE Reductions, and Energy First Integral

Traveling-wave reduction `u(x, t) = U(x - s t)` of the polynomial generalized Korteweg--de Vries
(pgKdV) equation `u_t + P(u) u_x + κ u_{xxx} = 0` (`κ ≠ 0`), equivalence with the third-order
ODE `(P(U) - s) U' + κ U''' = 0`, integration to `κ U'' + A(U) - s U = C`, and equivalence
with the Hamiltonian energy first integral `(κ / 2) (U')^2 + W_s(U) = E` and algebraic curve
`(U')^2 = R_{m+2}(U)`.

## Main declarations

* `Papers.arxiv_2609_12006.travelingWave`, `travelingWave_def`, `travelingWave_apply`,
  `contDiff_travelingWave`, `contDiff_travelingWave_iff`, `partialT_travelingWave`,
  `partialX_travelingWave`, `partialXX_travelingWave`, `partialXXX_travelingWave`:
  traveling-wave ansatz `u(x, t) = U(x - s t)` and derivative rules.
* `Papers.arxiv_2609_12006.IsTravelingWaveODE`, `isTravelingWaveODE_def`,
  `isTravelingWaveODE_iff`, `isPgKdVSolution_travelingWave_iff`: third-order traveling-wave ODE
  `(P(U) - s) U' + κ U''' = 0`.
* `Papers.arxiv_2609_12006.IsIntegratedTravelingWaveODE`, `isIntegratedTravelingWaveODE_def`,
  `isIntegratedTravelingWaveODE_iff`, `isTravelingWaveODE_iff_exists_integratedODE`,
  `isPgKdVSolution_travelingWave_iff_exists_integratedODE`: once-integrated ODE
  `κ U'' + A(U) - s U = C`.
* `Papers.arxiv_2609_12006.HasTravelingEnergy`, `hasTravelingEnergy_def`,
  `hasTravelingEnergy_iff`, `SatisfiesTravelingCurve`, `satisfiesTravelingCurve_def`,
  `satisfiesTravelingCurve_iff`, `hasTravelingEnergy_iff_satisfiesTravelingCurve`,
  `isIntegratedTravelingWaveODE_implies_exists_energy`,
  `satisfiesTravelingCurve_implies_integratedODE_on_open`,
  `satisfiesTravelingCurve_implies_integratedODE_of_dense`,
  `isPgKdVSolution_travelingWave_of_satisfiesTravelingCurve`: energy first integral and algebraic
  curve equivalence.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 5:
    `travelingWave`, `IsTravelingWaveODE`, `IsIntegratedTravelingWaveODE`, `HasTravelingEnergy`,
    `SatisfiesTravelingCurve`, `isPgKdVSolution_travelingWave_iff_exists_integratedODE`,
    `isIntegratedTravelingWaveODE_implies_exists_energy`,
    `satisfiesTravelingCurve_implies_integratedODE_of_dense`,
    `isPgKdVSolution_travelingWave_of_satisfiesTravelingCurve`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

section TravelingWaveODE

/-- Traveling-wave profile `u(x, t) = U(x - s t)` with wave speed `s`. -/
def travelingWave (U : ℝ → ℝ) (s : ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ U (p.1 - s * p.2)

/-- Definitional expansion of `travelingWave`. -/
theorem travelingWave_def (U : ℝ → ℝ) (s : ℝ) :
    travelingWave U s = fun p : ℝ × ℝ ↦ U (p.1 - s * p.2) := by rfl

@[simp, grind =] theorem travelingWave_apply (U : ℝ → ℝ) (s x t : ℝ) :
    travelingWave U s (x, t) = U (x - s * t) := by rfl

private lemma contDiff_waveCoord (s : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 - s * p.2) :=
  ContDiff.sub contDiff_fst (contDiff_const.mul contDiff_snd)

/-- If `U` is `C^n`, then `travelingWave U s` is `C^n`. -/
theorem contDiff_travelingWave {n : ℕ∞ω} {U : ℝ → ℝ} (hU : ContDiff ℝ n U) (s : ℝ) :
    ContDiff ℝ n (travelingWave U s) :=
  hU.comp ((contDiff_waveCoord s).of_le le_top)

/-- `travelingWave U s` is `C^n` if and only if `U` is `C^n`. -/
theorem contDiff_travelingWave_iff {n : ℕ∞ω} {U : ℝ → ℝ} (s : ℝ) :
    ContDiff ℝ n (travelingWave U s) ↔ ContDiff ℝ n U := by
  refine ⟨fun h ↦ ?_, fun h ↦ contDiff_travelingWave h s⟩
  have hU : U = fun z : ℝ ↦ travelingWave U s (z, 0) := by
    ext z; simp
  rw [hU]
  exact h.comp (contDiff_id.prodMk contDiff_const)

private lemma hasDerivAt_waveCoord_time (s x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ x - s * τ) (-s) t := by
  simpa using ((hasDerivAt_id t).const_mul s).const_sub x

private lemma hasDerivAt_waveCoord_space (s x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y - s * t) 1 x := by
  simpa using (hasDerivAt_id x).sub_const (s * t)

/-- Time derivative `∂_t (U(x - s t)) = -s U'(x - s t)` for `C^1` profiles. -/
theorem partialT_travelingWave {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U) (s x t : ℝ) :
    partialT (travelingWave U s) x t = -s * deriv U (x - s * t) := by
  have h1 : HasDerivAt U (deriv U (x - s * t)) (x - s * t) :=
    (hU.differentiable (by norm_num) (x - s * t)).hasDerivAt
  have hc : HasDerivAt (fun τ ↦ U (x - s * τ)) (deriv U (x - s * t) * -s) t :=
    h1.comp t (hasDerivAt_waveCoord_time s x t)
  rw [partialT_def]
  change deriv (fun τ ↦ U (x - s * τ)) t = -s * deriv U (x - s * t)
  rw [hc.deriv, mul_comm]

/-- Spatial derivative `∂_x (U(x - s t)) = U'(x - s t)` for `C^1` profiles. -/
theorem partialX_travelingWave {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U) (s x t : ℝ) :
    partialX (travelingWave U s) x t = deriv U (x - s * t) := by
  have h1 : HasDerivAt U (deriv U (x - s * t)) (x - s * t) :=
    (hU.differentiable (by norm_num) (x - s * t)).hasDerivAt
  have hc : HasDerivAt (fun y ↦ U (y - s * t)) (deriv U (x - s * t) * 1) x :=
    h1.comp x (hasDerivAt_waveCoord_space s x t)
  rw [partialX_def]
  change deriv (fun y ↦ U (y - s * t)) x = deriv U (x - s * t)
  rw [hc.deriv, mul_one]

private lemma iteratedDeriv_travelingWave_space {k : ℕ} {U : ℝ → ℝ} (hU : ContDiff ℝ k U)
    (s t x : ℝ) :
    iteratedDeriv k (fun y ↦ travelingWave U s (y, t)) x = iteratedDeriv k U (x - s * t) := by
  induction k generalizing U x with
  | zero => simp
  | succ k ih =>
    have hU1 : ContDiff ℝ 1 U := hU.of_le (by simp)
    have hU' : ContDiff ℝ ((k : ℕ∞ω) + 1) U := by
      simpa [Nat.cast_add] using hU
    have hUd : ContDiff ℝ k (deriv U) := (contDiff_succ_iff_deriv.mp hU').2.2
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hslice : (fun y ↦ deriv (fun w ↦ travelingWave U s (w, t)) y) =
        fun y ↦ travelingWave (deriv U) s (y, t) := by
      ext y
      exact partialX_travelingWave hU1 s y t
    change iteratedDeriv k (fun y ↦ deriv (fun w ↦ travelingWave U s (w, t)) y) x = _
    rw [hslice]
    exact ih hUd x

/-- Second spatial derivative `∂_x^2 (U(x - s t)) = U''(x - s t)` for `C^2` profiles. -/
theorem partialXX_travelingWave {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (s x t : ℝ) :
    partialXX (travelingWave U s) x t = iteratedDeriv 2 U (x - s * t) := by
  rw [partialXX_def]
  exact iteratedDeriv_travelingWave_space hU s t x

/-- Third spatial derivative `∂_x^3 (U(x - s t)) = U'''(x - s t)` for `C^3` profiles. -/
theorem partialXXX_travelingWave {U : ℝ → ℝ} (hU : ContDiff ℝ 3 U) (s x t : ℝ) :
    partialXXX (travelingWave U s) x t = iteratedDeriv 3 U (x - s * t) := by
  rw [partialXXX_def]
  exact iteratedDeriv_travelingWave_space hU s t x

/-- Third-order traveling-wave ODE `(P(U(z)) - s) U'(z) + κ U'''(z) = 0` for `C^3` profiles. -/
def IsTravelingWaveODE (P : Polynomial ℝ) (κ s : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 U ∧ ∀ z : ℝ, (P.eval (U z) - s) * deriv U z + κ * iteratedDeriv 3 U z = 0

/-- Definitional expansion of `IsTravelingWaveODE`. -/
theorem isTravelingWaveODE_def (P : Polynomial ℝ) (κ s : ℝ) (U : ℝ → ℝ) :
    IsTravelingWaveODE P κ s U ↔
      ContDiff ℝ 3 U ∧ ∀ z : ℝ, (P.eval (U z) - s) * deriv U z + κ * iteratedDeriv 3 U z = 0 :=
  Iff.rfl

@[simp, grind =] theorem isTravelingWaveODE_iff (P : Polynomial ℝ) (κ s : ℝ) (U : ℝ → ℝ) :
    IsTravelingWaveODE P κ s U ↔
      ContDiff ℝ 3 U ∧ ∀ z : ℝ, (P.eval (U z) - s) * deriv U z + κ * iteratedDeriv 3 U z = 0 :=
  Iff.rfl

/-- A traveling wave `u(x, t) = U(x - s t)` solves `u_t + P(u) u_x + κ u_{xxx} = 0` if and only
if `U` is `C^3` and solves `(P(U) - s) U' + κ U''' = 0`. -/
theorem isPgKdVSolution_travelingWave_iff (P : Polynomial ℝ) (κ s : ℝ) (U : ℝ → ℝ) :
    IsPgKdVSolution P κ (travelingWave U s) ↔ IsTravelingWaveODE P κ s U := by
  rw [isPgKdVSolution_iff, isTravelingWaveODE_iff, contDiff_travelingWave_iff]
  refine and_congr_right fun hU ↦ ⟨fun hpde z ↦ ?_, fun hode x t ↦ ?_⟩
  · have h := hpde z 0
    rw [partialT_travelingWave (hU.of_le (by norm_num)) s z 0,
      partialX_travelingWave (hU.of_le (by norm_num)) s z 0,
      partialXXX_travelingWave hU s z 0] at h
    simp only [travelingWave_apply, mul_zero, sub_zero] at h
    linear_combination h
  · rw [partialT_travelingWave (hU.of_le (by norm_num)) s x t,
      partialX_travelingWave (hU.of_le (by norm_num)) s x t,
      partialXXX_travelingWave hU s x t, travelingWave_apply]
    linear_combination hode (x - s * t)

/-- Once-integrated traveling-wave ODE `κ U''(z) + A(U(z)) - s U(z) = C_const`, where
`A = potentialPoly P`. -/
def IsIntegratedTravelingWaveODE (P : Polynomial ℝ) (κ s C_const : ℝ) (U : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 U ∧
    ∀ z : ℝ, κ * iteratedDeriv 2 U z + (potentialPoly P).eval (U z) - s * U z = C_const

/-- Definitional expansion of `IsIntegratedTravelingWaveODE`. -/
theorem isIntegratedTravelingWaveODE_def (P : Polynomial ℝ) (κ s C_const : ℝ) (U : ℝ → ℝ) :
    IsIntegratedTravelingWaveODE P κ s C_const U ↔ ContDiff ℝ 3 U ∧
      ∀ z : ℝ, κ * iteratedDeriv 2 U z + (potentialPoly P).eval (U z) - s * U z = C_const :=
  Iff.rfl

@[simp, grind =] theorem isIntegratedTravelingWaveODE_iff (P : Polynomial ℝ)
    (κ s C_const : ℝ) (U : ℝ → ℝ) :
    IsIntegratedTravelingWaveODE P κ s C_const U ↔ ContDiff ℝ 3 U ∧
      ∀ z : ℝ, κ * iteratedDeriv 2 U z + (potentialPoly P).eval (U z) - s * U z = C_const :=
  Iff.rfl

private lemma hasDerivAt_integratedPrimitive (P : Polynomial ℝ) (κ s : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ κ * iteratedDeriv 2 U y + (potentialPoly P).eval (U y) - s * U y)
      ((P.eval (U z) - s) * deriv U z + κ * iteratedDeriv 3 U z) z := by
  have hU1 : HasDerivAt U (deriv U z) z :=
    (hU.differentiable (by norm_num) z).hasDerivAt
  have hU2 : HasDerivAt (iteratedDeriv 2 U) (iteratedDeriv 3 U z) z := by
    rw [iteratedDeriv_succ']
    have hd2 : Differentiable ℝ (iteratedDeriv 2 U) :=
      hU.differentiable_iteratedDeriv 2 (by norm_num)
    simpa [iteratedDeriv_succ'] using (hd2 z).hasDerivAt
  have hA : HasDerivAt (fun y ↦ (potentialPoly P).eval (U y))
      (P.eval (U z) * deriv U z) z := by
    have hp := (potentialPoly P).hasDerivAt (U z)
    rw [derivative_potentialPoly] at hp
    exact hp.comp z hU1
  convert ((hU2.const_mul κ).add hA).sub (hU1.const_mul s) using 1
  ring

/-- The third-order traveling-wave ODE `(P(U) - s) U' + κ U''' = 0` holds if and only if
there exists an integration constant `C_const` such that `κ U'' + A(U) - s U = C_const`. -/
theorem isTravelingWaveODE_iff_exists_integratedODE (P : Polynomial ℝ) (κ s : ℝ) (U : ℝ → ℝ) :
    IsTravelingWaveODE P κ s U ↔ ∃ C_const : ℝ, IsIntegratedTravelingWaveODE P κ s C_const U := by
  constructor
  · rintro ⟨hU, hode⟩
    let F : ℝ → ℝ :=
      fun y ↦ κ * iteratedDeriv 2 U y + (potentialPoly P).eval (U y) - s * U y
    have hderiv0 : ∀ z : ℝ, deriv F z = 0 := fun z ↦ by
      rw [(hasDerivAt_integratedPrimitive P κ s hU z).deriv]
      exact hode z
    refine ⟨F 0, hU, fun z ↦ is_const_of_deriv_eq_zero
      (fun y ↦ (hasDerivAt_integratedPrimitive P κ s hU y).differentiableAt) hderiv0 z 0⟩
  · rintro ⟨C_const, hU, hint⟩
    refine ⟨hU, fun z ↦ ?_⟩
    have hev : (fun _ : ℝ ↦ C_const) =ᶠ[𝓝 z]
        fun y ↦ κ * iteratedDeriv 2 U y + (potentialPoly P).eval (U y) - s * U y :=
      Filter.Eventually.of_forall fun y ↦ (hint y).symm
    have hderiv := (hasDerivAt_integratedPrimitive P κ s hU z).congr_of_eventuallyEq hev
    exact hderiv.unique (hasDerivAt_const z C_const)

/-- A traveling wave `u(x, t) = U(x - s t)` is a `C^3` solution of the pgKdV PDE if and only if
`U` is `C^3` and satisfies `κ U'' + A(U) - s U = C_const` for some constant `C_const`. -/
theorem isPgKdVSolution_travelingWave_iff_exists_integratedODE
    (P : Polynomial ℝ) (κ s : ℝ) (U : ℝ → ℝ) :
    IsPgKdVSolution P κ (travelingWave U s) ↔
      ∃ C_const : ℝ, IsIntegratedTravelingWaveODE P κ s C_const U := by
  rw [isPgKdVSolution_travelingWave_iff, isTravelingWaveODE_iff_exists_integratedODE]

/-- Energy first integral `(κ / 2) (U'(z))^2 + W_s(U(z)) = E` for traveling waves. -/
def HasTravelingEnergy (P : Polynomial ℝ) (κ s C_const E : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, (κ / 2) * deriv U z ^ 2 + (travelingPotential P s C_const).eval (U z) = E

/-- Definitional expansion of `HasTravelingEnergy`. -/
theorem hasTravelingEnergy_def (P : Polynomial ℝ) (κ s C_const E : ℝ) (U : ℝ → ℝ) :
    HasTravelingEnergy P κ s C_const E U ↔
      ∀ z : ℝ, (κ / 2) * deriv U z ^ 2 + (travelingPotential P s C_const).eval (U z) = E :=
  Iff.rfl

@[simp, grind =] theorem hasTravelingEnergy_iff (P : Polynomial ℝ) (κ s C_const E : ℝ)
    (U : ℝ → ℝ) :
    HasTravelingEnergy P κ s C_const E U ↔
      ∀ z : ℝ, (κ / 2) * deriv U z ^ 2 + (travelingPotential P s C_const).eval (U z) = E :=
  Iff.rfl

/-- Algebraic traveling-wave curve equation `(U'(z))^2 = R_{m+2}(U(z))`. -/
def SatisfiesTravelingCurve (P : Polynomial ℝ) (κ s C_const E : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, deriv U z ^ 2 = (travelingCurvePoly P κ s C_const E).eval (U z)

/-- Definitional expansion of `SatisfiesTravelingCurve`. -/
theorem satisfiesTravelingCurve_def (P : Polynomial ℝ) (κ s C_const E : ℝ) (U : ℝ → ℝ) :
    SatisfiesTravelingCurve P κ s C_const E U ↔
      ∀ z : ℝ, deriv U z ^ 2 = (travelingCurvePoly P κ s C_const E).eval (U z) :=
  Iff.rfl

@[simp, grind =] theorem satisfiesTravelingCurve_iff (P : Polynomial ℝ) (κ s C_const E : ℝ)
    (U : ℝ → ℝ) :
    SatisfiesTravelingCurve P κ s C_const E U ↔
      ∀ z : ℝ, deriv U z ^ 2 = (travelingCurvePoly P κ s C_const E).eval (U z) :=
  Iff.rfl

/-- For `κ ≠ 0`, the energy integral `(κ / 2) (U')^2 + W_s(U) = E` is equivalent to
`(U')^2 = R_{m+2}(U)`. -/
theorem hasTravelingEnergy_iff_satisfiesTravelingCurve (P : Polynomial ℝ) {κ : ℝ} (hκ : κ ≠ 0)
    (s C_const E : ℝ) (U : ℝ → ℝ) :
    HasTravelingEnergy P κ s C_const E U ↔ SatisfiesTravelingCurve P κ s C_const E U := by
  simp only [hasTravelingEnergy_iff, satisfiesTravelingCurve_iff, travelingCurvePoly_eval]
  refine forall_congr' fun z ↦ ?_
  constructor <;> intro h
  · field_simp; linarith
  · rw [h]; field_simp; ring

private lemma hasDerivAt_travelingEnergyFunctional (P : Polynomial ℝ) (κ s C_const : ℝ)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (κ / 2) * deriv U y ^ 2 + (travelingPotential P s C_const).eval (U y))
      (deriv U z * (κ * iteratedDeriv 2 U z + (potentialPoly P).eval (U z) - s * U z - C_const))
      z := by
  have hU1 : HasDerivAt U (deriv U z) z :=
    (hU.differentiable (by norm_num) z).hasDerivAt
  have hUd : HasDerivAt (deriv U) (iteratedDeriv 2 U z) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hU' : ContDiff ℝ ((1 : ℕ∞ω) + 1) U := by simpa [one_add_one_eq_two] using hU
    have hd : Differentiable ℝ (deriv U) :=
      (contDiff_succ_iff_deriv.mp hU').2.2.differentiable (by norm_num)
    exact (hd z).hasDerivAt
  have hW : HasDerivAt (fun y ↦ (travelingPotential P s C_const).eval (U y))
      (((potentialPoly P).eval (U z) - s * U z - C_const) * deriv U z) z := by
    have hp := (travelingPotential P s C_const).hasDerivAt (U z)
    rw [derivative_travelingPotential] at hp
    simp only [eval_sub, eval_mul, eval_C, eval_X] at hp
    exact hp.comp z hU1
  convert ((hUd.pow 2).const_mul (κ / 2)).add hW using 1
  ring

/-- Every `C^3` solution of `κ U'' + A(U) - s U = C_const` admits a constant energy `E` such that
`(κ / 2) (U')^2 + W_s(U) = E` (and `(U')^2 = R_{m+2}(U)` when `κ ≠ 0`). -/
theorem isIntegratedTravelingWaveODE_implies_exists_energy
    (P : Polynomial ℝ) (κ s C_const : ℝ) {U : ℝ → ℝ}
    (hode : IsIntegratedTravelingWaveODE P κ s C_const U) :
    ∃ E : ℝ, HasTravelingEnergy P κ s C_const E U ∧
      (κ ≠ 0 → SatisfiesTravelingCurve P κ s C_const E U) := by
  rcases hode with ⟨hU, hint⟩
  let G : ℝ → ℝ :=
    fun y ↦ (κ / 2) * deriv U y ^ 2 + (travelingPotential P s C_const).eval (U y)
  have hderiv0 : ∀ z : ℝ, deriv G z = 0 := fun z ↦ by
    rw [(hasDerivAt_travelingEnergyFunctional P κ s C_const (hU.of_le (by norm_num)) z).deriv,
      sub_eq_zero.mpr (hint z), mul_zero]
  have hE : HasTravelingEnergy P κ s C_const (G 0) U := fun z ↦
    is_const_of_deriv_eq_zero
      (fun y ↦ (hasDerivAt_travelingEnergyFunctional P κ s C_const
        (hU.of_le (by norm_num)) y).differentiableAt)
      hderiv0 z 0
  exact ⟨G 0, hE,
    fun hκ ↦ (hasTravelingEnergy_iff_satisfiesTravelingCurve P hκ s C_const _ U).mp hE⟩

/-- On any set where `U' ≠ 0`, the curve identity `(U')^2 = R_{m+2}(U)` (`κ ≠ 0`) implies the
once-integrated second-order ODE `κ U'' + A(U) - s U = C_const`. -/
theorem satisfiesTravelingCurve_implies_integratedODE_on_open
    (P : Polynomial ℝ) {κ : ℝ} (hκ : κ ≠ 0) (s C_const E : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hcurve : SatisfiesTravelingCurve P κ s C_const E U)
    {z : ℝ} (hz : deriv U z ≠ 0) :
    κ * iteratedDeriv 2 U z + (potentialPoly P).eval (U z) - s * U z = C_const := by
  have hE := (hasTravelingEnergy_iff_satisfiesTravelingCurve P hκ s C_const E U).mpr hcurve
  have hev : (fun _ : ℝ ↦ E) =ᶠ[𝓝 z]
      fun y ↦ (κ / 2) * deriv U y ^ 2 + (travelingPotential P s C_const).eval (U y) :=
    Filter.Eventually.of_forall fun y ↦ (hE y).symm
  have hderiv := (hasDerivAt_travelingEnergyFunctional P κ s C_const hU z).congr_of_eventuallyEq hev
  have hprod : deriv U z *
      (κ * iteratedDeriv 2 U z + (potentialPoly P).eval (U z) - s * U z - C_const) = 0 :=
    hderiv.unique (hasDerivAt_const z E)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hz)

/-- If `U` is `C^3`, solves `(U')^2 = R_{m+2}(U)` (`κ ≠ 0`), and `{z | U'(z) ≠ 0}` is dense in
`ℝ`, then `U` solves `κ U'' + A(U) - s U = C_const` everywhere on `ℝ`. -/
theorem satisfiesTravelingCurve_implies_integratedODE_of_dense
    (P : Polynomial ℝ) {κ : ℝ} (hκ : κ ≠ 0) (s C_const E : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hcurve : SatisfiesTravelingCurve P κ s C_const E U)
    (hdense : Dense {z : ℝ | deriv U z ≠ 0}) :
    IsIntegratedTravelingWaveODE P κ s C_const U := by
  refine ⟨hU, fun z ↦ ?_⟩
  let Φ : ℝ → ℝ :=
    fun y ↦ κ * iteratedDeriv 2 U y + (potentialPoly P).eval (U y) - s * U y
  have hcont : Continuous Φ := by
    have hd2 : Continuous (iteratedDeriv 2 U) := hU.continuous_iteratedDeriv 2 (by norm_num)
    have hUcont : Continuous U := hU.continuous
    exact ((continuous_const.mul hd2).add
      ((potentialPoly P).continuous.comp hUcont)).sub (continuous_const.mul hUcont)
  exact congrFun (Continuous.ext_on hdense hcont continuous_const fun y hy ↦
    satisfiesTravelingCurve_implies_integratedODE_on_open P hκ s C_const E
      (hU.of_le (by norm_num)) hcurve hy) z

/-- If `U` is `C^3`, solves `(U')^2 = R_{m+2}(U)` (`κ ≠ 0`), and `{z | U'(z) ≠ 0}` is dense in
`ℝ`, then `u(x, t) = U(x - s t)` is a classical solution of `u_t + P(u) u_x + κ u_{xxx} = 0`. -/
theorem isPgKdVSolution_travelingWave_of_satisfiesTravelingCurve
    (P : Polynomial ℝ) {κ : ℝ} (hκ : κ ≠ 0) (s C_const E : ℝ) {U : ℝ → ℝ}
    (hU : ContDiff ℝ 3 U) (hcurve : SatisfiesTravelingCurve P κ s C_const E U)
    (hdense : Dense {z : ℝ | deriv U z ≠ 0}) :
    IsPgKdVSolution P κ (travelingWave U s) :=
  (isPgKdVSolution_travelingWave_iff_exists_integratedODE P κ s U).mpr
    ⟨C_const, satisfiesTravelingCurve_implies_integratedODE_of_dense P hκ s C_const E hU hcurve
      hdense⟩

end TravelingWaveODE

end Papers.arxiv_2609_12006
