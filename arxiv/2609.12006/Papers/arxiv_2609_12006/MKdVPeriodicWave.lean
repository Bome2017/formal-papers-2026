module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.RealOrbitPeriod
public import Papers.arxiv_2609_12006.TravelingWaveODE
public import Papers.arxiv_2609_12006.WeierstrassMap
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Papers.arxiv_2609_12006.WeierstrassElliptic

/-!
# Periodic Elliptic Focusing mKdV Waves and Double-Well Potential

Explicit double-well potential structure and periodic Jacobi-`dn` traveling-wave solutions for the
normalized focusing modified Korteweg--de Vries (mKdV) equation `u_t + 6 u^2 u_x + u_{xxx} = 0`,
together with the explicit nonsingular elliptic orbit at `s = 2`, `E = -8 / 25`, its Weierstrass
invariants `(73 / 75, 119 / 675, 1296 / 15625)`, and its root-based Weierstrass `℘` representation.

## Main declarations

* `Papers.arxiv_2609_12006.mkdvCharPoly`, `mkdvCharPoly_def`, `mkdvPotential`,
  `mkdvPotential_def`, `isIntegratedTravelingWaveODE_mkdv_iff`, `hasTravelingEnergy_mkdv_iff`,
  `mkdvPotential_double_well_structure`: focusing mKdV polynomial primitives and double-well
  potential structure (`V(±1) = -1 / 2`, `V(0) = 0`, turning points `±√(2 / 5)` and `±√(8 / 5)` at
  `E = -8 / 25`).
* `Papers.arxiv_2609_12006.mkdvMinRoot`, `mkdvMaxRoot`, `mkdvModulus`, `mkdvOrbitPeriod`,
  `mkdvPeriodicFamily`, `mkdv_turning_point_bounds`, `contDiff_mkdvPeriodicFamily`,
  `mkdvPeriodicFamily_solves_all`, `mkdvPeriodicFamily_bounds_and_period`: smooth periodic `dn`
  branch for `s > 0` and `-s^2 / 8 < E < 0` with period matching `realOrbitPeriod`.
* `Papers.arxiv_2609_12006.mkdvExamplePoly`, `mkdvPeriodicWave`, `mkdvPeriodicWave_solves_all`,
  `mkdvPeriodicWave_period`, `mkdvPeriodicWave_invariants`,
  `exists_weierstrass_rep_mkdvPeriodicWave`: explicit `s = 2, E = -8 / 25` orbit
  `U(z) = √(8 / 5) dn(√(8 / 5) z | 3 / 4)`, period `2 K(3 / 4) / √(8 / 5)`, invariants
  `g₂ = 73 / 75`, `g₃ = 119 / 675`, `Δ = 1296 / 15625 > 0`, and Weierstrass `℘` representation.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 7:
    `mkdvCharPoly`, `isIntegratedTravelingWaveODE_mkdv_iff`, `hasTravelingEnergy_mkdv_iff`.
  * Section 7.1 & Figure 1: `mkdvPotential`,
    `mkdvPotential_double_well_structure`, `mkdvMinRoot`, `mkdvMaxRoot`, `mkdvModulus`,
    `mkdvOrbitPeriod`, `mkdvPeriodicFamily`, `mkdvPeriodicFamily_solves_all`,
    `mkdvPeriodicFamily_bounds_and_period`, `mkdvExamplePoly`, `mkdvPeriodicWave`,
    `mkdvPeriodicWave_solves_all`, `mkdvPeriodicWave_period`, `mkdvPeriodicWave_invariants`,
    `exists_weierstrass_rep_mkdvPeriodicWave`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set TauCeti TauCeti.Real
open scoped ContDiff PeriodPair Topology

namespace Papers.arxiv_2609_12006

/-! ### 1. Focusing mKdV Equations and Double-Well Potential -/

section MKdVPrimitives

/-- Normalized focusing mKdV characteristic speed polynomial `P(u) = 6 u^2` (`m = 2`, `κ = 1`). -/
def mkdvCharPoly : Polynomial ℝ :=
  C 6 * X ^ 2

/-- Definitional expansion of `mkdvCharPoly`. -/
theorem mkdvCharPoly_def : mkdvCharPoly = C 6 * X ^ 2 := by rfl

@[simp] theorem eval_mkdvCharPoly (u : ℝ) : mkdvCharPoly.eval u = 6 * u ^ 2 := by
  simp [mkdvCharPoly]

@[simp] theorem potentialPoly_mkdvCharPoly : potentialPoly mkdvCharPoly = C 2 * X ^ 3 := by
  rw [mkdvCharPoly_def, potentialPoly_C_mul, potentialPoly_X_pow, ← mul_assoc, ← C_mul]
  norm_num

@[simp] theorem superPotentialPoly_mkdvCharPoly :
    superPotentialPoly mkdvCharPoly = C (1 / 2 : ℝ) * X ^ 4 := by
  rw [superPotentialPoly_def, potentialPoly_mkdvCharPoly, potentialPoly_C_mul,
    potentialPoly_X_pow, ← mul_assoc, ← C_mul]
  norm_num

/-- Traveling-wave double-well potential `V_s(U) = -(s / 2) U^2 + (1 / 2) U^4` for `C = 0`. -/
def mkdvPotential (s U : ℝ) : ℝ :=
  -(s / 2) * U ^ 2 + (1 / 2 : ℝ) * U ^ 4

/-- Definitional expansion of `mkdvPotential`. -/
theorem mkdvPotential_def (s U : ℝ) :
    mkdvPotential s U = -(s / 2) * U ^ 2 + (1 / 2 : ℝ) * U ^ 4 := by rfl

/-- Evaluation of `travelingPotential mkdvCharPoly s 0` equals `mkdvPotential s`. -/
theorem travelingPotential_eval_mkdv (s U : ℝ) :
    (travelingPotential mkdvCharPoly s 0).eval U = mkdvPotential s U := by
  simp [mkdvPotential_def]
  ring

/-- Evaluation of `travelingCurvePoly mkdvCharPoly 1 s 0 E` equals `s U^2 - U^4 + 2 E`. -/
theorem travelingCurvePoly_eval_mkdv (s E U : ℝ) :
    (travelingCurvePoly mkdvCharPoly 1 s 0 E).eval U = s * U ^ 2 - U ^ 4 + 2 * E := by
  simp [travelingCurvePoly_eval]
  ring

/-- Equivalence between `IsIntegratedTravelingWaveODE mkdvCharPoly 1 s 0 U` and the focusing mKdV
second-order traveling-wave ODE `U'' - s U + 2 U^3 = 0`. -/
theorem isIntegratedTravelingWaveODE_mkdv_iff (s : ℝ) (U : ℝ → ℝ) :
    IsIntegratedTravelingWaveODE mkdvCharPoly 1 s 0 U ↔
      ContDiff ℝ 3 U ∧ ∀ z : ℝ, iteratedDeriv 2 U z - s * U z + 2 * U z ^ 3 = 0 := by
  rw [isIntegratedTravelingWaveODE_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  simp only [potentialPoly_mkdvCharPoly, eval_mul, eval_C, eval_pow, eval_X, one_mul]
  constructor <;> intro h <;> linarith

/-- Equivalence between `HasTravelingEnergy mkdvCharPoly 1 s 0 E U` and the first integral
`(U')^2 = s U^2 - U^4 + 2 E`. -/
theorem hasTravelingEnergy_mkdv_iff (s E : ℝ) (U : ℝ → ℝ) :
    HasTravelingEnergy mkdvCharPoly 1 s 0 E U ↔
      ∀ z : ℝ, deriv U z ^ 2 = s * U z ^ 2 - U z ^ 4 + 2 * E := by
  rw [hasTravelingEnergy_iff]
  refine forall_congr' fun z ↦ ?_
  rw [travelingPotential_eval_mkdv, mkdvPotential_def]
  constructor <;> intro h <;> linarith

/-- Double-well potential structure for `s = 2` (`V(U) = -U^2 + (1 / 2) U^4`):
global minima `-1 / 2` at `U = ±1`, local saddle `0` at `U = 0`, and four real turning points
`±√(2 / 5)` and `±√(8 / 5)` on the periodic energy level `E = -8 / 25`. -/
theorem mkdvPotential_double_well_structure :
    (∀ U : ℝ, mkdvPotential 2 U = (1 / 2 : ℝ) * (U ^ 2 - 1) ^ 2 - 1 / 2) ∧
    (∀ U : ℝ, (-1 / 2 : ℝ) ≤ mkdvPotential 2 U) ∧
    mkdvPotential 2 1 = -1 / 2 ∧
    mkdvPotential 2 (-1) = -1 / 2 ∧
    mkdvPotential 2 0 = 0 ∧
    mkdvPotential 2 √(2 / 5) = -8 / 25 ∧
    mkdvPotential 2 (-√(2 / 5)) = -8 / 25 ∧
    mkdvPotential 2 √(8 / 5) = -8 / 25 ∧
    mkdvPotential 2 (-√(8 / 5)) = -8 / 25 := by
  have h25 : (√(2 / 5 : ℝ)) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have h85 : (√(8 / 5 : ℝ)) ^ 2 = 8 / 5 := Real.sq_sqrt (by norm_num)
  have h25_4 : (√(2 / 5 : ℝ)) ^ 4 = 4 / 25 := by
    calc (√(2 / 5 : ℝ)) ^ 4 = ((√(2 / 5 : ℝ)) ^ 2) ^ 2 := by ring
      _ = 4 / 25 := by rw [h25]; norm_num
  have h85_4 : (√(8 / 5 : ℝ)) ^ 4 = 64 / 25 := by
    calc (√(8 / 5 : ℝ)) ^ 4 = ((√(8 / 5 : ℝ)) ^ 2) ^ 2 := by ring
      _ = 64 / 25 := by rw [h85]; norm_num
  refine ⟨fun U ↦ by rw [mkdvPotential_def]; ring, fun U ↦ ?_,
    by norm_num [mkdvPotential_def], by norm_num [mkdvPotential_def],
    by norm_num [mkdvPotential_def], ?_, ?_, ?_, ?_⟩
  · have hsq : 0 ≤ (U ^ 2 - 1) ^ 2 := sq_nonneg _
    rw [mkdvPotential_def]
    linarith
  · rw [mkdvPotential_def]; ring_nf; rw [h25_4, h25]; norm_num
  · rw [mkdvPotential_def]; ring_nf; rw [h25_4, h25]; norm_num
  · rw [mkdvPotential_def]; ring_nf; rw [h85_4, h85]; norm_num
  · rw [mkdvPotential_def]; ring_nf; rw [h85_4, h85]; norm_num

end MKdVPrimitives

/-! ### 2. Smoothness of Jacobi Elliptic Functions and General Periodic `dn` Family -/

section PeriodicFamily

private lemma contDiff_nat_jacobi {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) :
    ContDiff ℝ n (jacobiSn k) ∧ ContDiff ℝ n (jacobiCn k) ∧ ContDiff ℝ n (jacobiDn k) := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_jacobiSn k),
      contDiff_zero.mpr (continuous_jacobiCn k),
      contDiff_zero.mpr (continuous_jacobiDn k)⟩
  | succ n ih =>
    rcases ih with ⟨hsn, hcn, hdn⟩
    have dsn : Differentiable ℝ (jacobiSn k) :=
      fun u ↦ (hasDerivAt_jacobiSn hk u).differentiableAt
    have dcn : Differentiable ℝ (jacobiCn k) :=
      fun u ↦ (hasDerivAt_jacobiCn hk u).differentiableAt
    have ddn : Differentiable ℝ (jacobiDn k) :=
      fun u ↦ (hasDerivAt_jacobiDn hk u).differentiableAt
    have hsn' : deriv (jacobiSn k) = fun u ↦ jacobiCn k u * jacobiDn k u :=
      funext fun u ↦ (hasDerivAt_jacobiSn hk u).deriv
    have hcn' : deriv (jacobiCn k) = fun u ↦ -jacobiSn k u * jacobiDn k u :=
      funext fun u ↦ (hasDerivAt_jacobiCn hk u).deriv
    have hdn' : deriv (jacobiDn k) = fun u ↦ -k ^ 2 * jacobiSn k u * jacobiCn k u :=
      funext fun u ↦ (hasDerivAt_jacobiDn hk u).deriv
    rw [Nat.cast_add, Nat.cast_one]
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨dsn, by simp, ?_⟩,
      contDiff_succ_iff_deriv.mpr ⟨dcn, by simp, ?_⟩,
      contDiff_succ_iff_deriv.mpr ⟨ddn, by simp, ?_⟩⟩
    · rw [hsn']; exact hcn.mul hdn
    · rw [hcn']; exact hsn.neg.mul hdn
    · rw [hdn']; exact (contDiff_const.mul hsn).mul hcn

private lemma contDiff_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) : ContDiff ℝ ∞ (jacobiDn k) :=
  contDiff_infty.mpr fun n ↦ (contDiff_nat_jacobi hk n).2.2

private lemma hasDerivAt_second_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiDn k))
      ((2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3) u := by
  have hd_eq : deriv (jacobiDn k) = fun v ↦ -k ^ 2 * jacobiSn k v * jacobiCn k v :=
    funext fun v ↦ (hasDerivAt_jacobiDn hk v).deriv
  rw [hd_eq]
  have hmul : HasDerivAt (fun v ↦ jacobiSn k v * jacobiCn k v)
      ((jacobiCn k u * jacobiDn k u) * jacobiCn k u +
        jacobiSn k u * (-jacobiSn k u * jacobiDn k u)) u :=
    (hasDerivAt_jacobiSn hk u).mul (hasDerivAt_jacobiCn hk u)
  have hfull : HasDerivAt (fun v ↦ -k ^ 2 * (jacobiSn k v * jacobiCn k v))
      (-k ^ 2 * ((jacobiCn k u * jacobiDn k u) * jacobiCn k u +
        jacobiSn k u * (-jacobiSn k u * jacobiDn k u))) u :=
    hmul.const_mul (-k ^ 2)
  have hcongr : (fun v ↦ -k ^ 2 * (jacobiSn k v * jacobiCn k v)) =
      fun v ↦ -k ^ 2 * jacobiSn k v * jacobiCn k v :=
    funext fun v ↦ by ring
  rw [hcongr] at hfull
  have hsc : jacobiSn k u ^ 2 + jacobiCn k u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k u
  have hdn2 : jacobiDn k u ^ 2 = 1 - k ^ 2 * jacobiSn k u ^ 2 := jacobiDn_sq hk.le u
  have halg : -k ^ 2 * ((jacobiCn k u * jacobiDn k u) * jacobiCn k u +
      jacobiSn k u * (-jacobiSn k u * jacobiDn k u)) =
      (2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3 := by
    calc -k ^ 2 * ((jacobiCn k u * jacobiDn k u) * jacobiCn k u +
          jacobiSn k u * (-jacobiSn k u * jacobiDn k u))
        = k ^ 2 * (2 * jacobiSn k u ^ 2 - (jacobiSn k u ^ 2 + jacobiCn k u ^ 2)) *
            jacobiDn k u := by ring
      _ = k ^ 2 * (2 * jacobiSn k u ^ 2 - 1) * jacobiDn k u := by rw [hsc]
      _ = (2 * (k ^ 2 * jacobiSn k u ^ 2) - k ^ 2) * jacobiDn k u := by ring
      _ = (2 * (1 - jacobiDn k u ^ 2) - k ^ 2) * jacobiDn k u := by rw [hdn2]; ring
      _ = (2 - k ^ 2) * jacobiDn k u - 2 * jacobiDn k u ^ 3 := by ring
  rwa [halg] at hfull

private lemma deriv_jacobiDn_sq_eq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiDn k) u ^ 2 = (1 - jacobiDn k u ^ 2) * (jacobiDn k u ^ 2 - (1 - k ^ 2)) := by
  rw [(hasDerivAt_jacobiDn hk u).deriv]
  have hsc : jacobiSn k u ^ 2 + jacobiCn k u ^ 2 = 1 := jacobiSn_sq_add_jacobiCn_sq k u
  have hdn2 : jacobiDn k u ^ 2 = 1 - k ^ 2 * jacobiSn k u ^ 2 := jacobiDn_sq hk.le u
  calc (-k ^ 2 * jacobiSn k u * jacobiCn k u) ^ 2
      = (k ^ 2 * jacobiSn k u ^ 2) * (k ^ 2 * jacobiCn k u ^ 2) := by ring
    _ = (k ^ 2 * jacobiSn k u ^ 2) * (k ^ 2 * (1 - jacobiSn k u ^ 2)) := by
        rw [show jacobiCn k u ^ 2 = 1 - jacobiSn k u ^ 2 by linarith]
    _ = (k ^ 2 * jacobiSn k u ^ 2) * (k ^ 2 - k ^ 2 * jacobiSn k u ^ 2) := by ring
    _ = (1 - jacobiDn k u ^ 2) * (k ^ 2 - (1 - jacobiDn k u ^ 2)) := by rw [hdn2]; ring
    _ = (1 - jacobiDn k u ^ 2) * (jacobiDn k u ^ 2 - (1 - k ^ 2)) := by ring

/-- Positive lower turning point `U_min(s, E) = √((s - √(s^2 + 8 E)) / 2)` for focusing mKdV. -/
def mkdvMinRoot (s E : ℝ) : ℝ :=
  √((s - √(s ^ 2 + 8 * E)) / 2)

/-- Definitional expansion of `mkdvMinRoot`. -/
theorem mkdvMinRoot_def (s E : ℝ) :
    mkdvMinRoot s E = √((s - √(s ^ 2 + 8 * E)) / 2) := by rfl

/-- Positive upper turning point `U_max(s, E) = √((s + √(s^2 + 8 E)) / 2)` for focusing mKdV. -/
def mkdvMaxRoot (s E : ℝ) : ℝ :=
  √((s + √(s ^ 2 + 8 * E)) / 2)

/-- Definitional expansion of `mkdvMaxRoot`. -/
theorem mkdvMaxRoot_def (s E : ℝ) :
    mkdvMaxRoot s E = √((s + √(s ^ 2 + 8 * E)) / 2) := by rfl

/-- Elliptic modulus `k(s, E) = √(1 - U_min(s, E)^2 / U_max(s, E)^2)` for focusing mKdV. -/
def mkdvModulus (s E : ℝ) : ℝ :=
  √(1 - mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2)

/-- Definitional expansion of `mkdvModulus`. -/
theorem mkdvModulus_def (s E : ℝ) :
    mkdvModulus s E = √(1 - mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2) := by rfl

/-- Elliptic period `T(s, E) = 2 K(k(s, E)) / U_max(s, E)` of the periodic focusing mKdV orbit. -/
def mkdvOrbitPeriod (s E : ℝ) : ℝ :=
  2 * legendreK (mkdvModulus s E) / mkdvMaxRoot s E

/-- Definitional expansion of `mkdvOrbitPeriod`. -/
theorem mkdvOrbitPeriod_def (s E : ℝ) :
    mkdvOrbitPeriod s E = 2 * legendreK (mkdvModulus s E) / mkdvMaxRoot s E := by rfl

/-- Periodic `dn` traveling-wave family
`U_{s,E}(z) = U_max(s, E) dn(U_max(s, E) z | k(s, E))` for `s > 0` and `-s^2 / 8 < E < 0`. -/
def mkdvPeriodicFamily (s E z : ℝ) : ℝ :=
  mkdvMaxRoot s E * jacobiDn (mkdvModulus s E) (mkdvMaxRoot s E * z)

/-- Definitional expansion of `mkdvPeriodicFamily`. -/
theorem mkdvPeriodicFamily_def (s E z : ℝ) :
    mkdvPeriodicFamily s E z =
      mkdvMaxRoot s E * jacobiDn (mkdvModulus s E) (mkdvMaxRoot s E * z) := by rfl

/-- Ordering, modulus bounds, and Vieta relations for the focusing mKdV turning points
`0 < mkdvMinRoot s E < mkdvMaxRoot s E` in the periodic double-well window `-s^2 / 8 < E < 0`. -/
theorem mkdv_turning_point_bounds {s E : ℝ} (hs : 0 < s) (hE_lo : -(s ^ 2) / 8 < E)
    (hE_hi : E < 0) :
    0 < mkdvMinRoot s E ∧
    mkdvMinRoot s E < mkdvMaxRoot s E ∧
    0 < mkdvModulus s E ∧
    mkdvModulus s E ^ 2 < 1 ∧
    mkdvMinRoot s E ^ 2 + mkdvMaxRoot s E ^ 2 = s ∧
    mkdvMinRoot s E ^ 2 * mkdvMaxRoot s E ^ 2 = -2 * E := by
  set δ := √(s ^ 2 + 8 * E)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = s ^ 2 + 8 * E := Real.sq_sqrt (by linarith)
  have hδ_lt : δ < s := by
    nlinarith [sq_nonneg (s - δ), sq_nonneg (s + δ)]
  have ha_sq : mkdvMinRoot s E ^ 2 = (s - δ) / 2 :=
    Real.sq_sqrt (by linarith)
  have hb_sq : mkdvMaxRoot s E ^ 2 = (s + δ) / 2 :=
    Real.sq_sqrt (by linarith)
  have ha_pos : 0 < mkdvMinRoot s E := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < mkdvMaxRoot s E := Real.sqrt_pos.mpr (by linarith)
  have hab : mkdvMinRoot s E < mkdvMaxRoot s E :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hab_sq : mkdvMinRoot s E ^ 2 < mkdvMaxRoot s E ^ 2 := by nlinarith
  have hk_num : 0 < 1 - mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hb_pos)]
    exact hab_sq
  have hk_lt1 : 1 - mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2 < 1 := by
    have hdiv_pos : 0 < mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2 := by positivity
    linarith
  have hk_pos : 0 < mkdvModulus s E := Real.sqrt_pos.mpr hk_num
  have hk_sq : mkdvModulus s E ^ 2 = 1 - mkdvMinRoot s E ^ 2 / mkdvMaxRoot s E ^ 2 :=
    Real.sq_sqrt hk_num.le
  refine ⟨ha_pos, hab, hk_pos, by rw [hk_sq]; exact hk_lt1, by linarith, ?_⟩
  rw [ha_sq, hb_sq]
  linarith

/-- Smoothness (`C^∞`) of the periodic `dn` family `mkdvPeriodicFamily s E` for `s > 0` and
`-s^2 / 8 < E < 0`. -/
theorem contDiff_mkdvPeriodicFamily {s E : ℝ} (hs : 0 < s) (hE_lo : -(s ^ 2) / 8 < E)
    (hE_hi : E < 0) : ContDiff ℝ ∞ (mkdvPeriodicFamily s E) := by
  obtain ⟨_, _, _, hk2, _, _⟩ := mkdv_turning_point_bounds hs hE_lo hE_hi
  exact contDiff_const.mul ((contDiff_jacobiDn hk2).comp (contDiff_const.mul contDiff_id))

/-- The periodic `dn` family `mkdvPeriodicFamily s E` solves the focusing mKdV second-order
traveling-wave ODE `U'' - s U + 2 U^3 = 0`, the energy law `(U')^2 = s U^2 - U^4 + 2 E`, and
the focusing mKdV PDE `u_t + 6 u^2 u_x + u_{xxx} = 0`. -/
theorem mkdvPeriodicFamily_solves_all {s E : ℝ} (hs : 0 < s) (hE_lo : -(s ^ 2) / 8 < E)
    (hE_hi : E < 0) :
    IsIntegratedTravelingWaveODE mkdvCharPoly 1 s 0 (mkdvPeriodicFamily s E) ∧
    HasTravelingEnergy mkdvCharPoly 1 s 0 E (mkdvPeriodicFamily s E) ∧
    IsPgKdVSolution mkdvCharPoly 1 (travelingWave (mkdvPeriodicFamily s E) s) := by
  obtain ⟨_, hb, _, hk2, hsum, hprod⟩ := mkdv_turning_point_bounds hs hE_lo hE_hi
  have hb_pos : 0 < mkdvMaxRoot s E := by linarith
  set a := mkdvMinRoot s E
  set b := mkdvMaxRoot s E
  set k := mkdvModulus s E
  have hk_eq : k ^ 2 = 1 - a ^ 2 / b ^ 2 := by
    have hnum : 0 ≤ 1 - a ^ 2 / b ^ 2 := by
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hb_pos)]
      nlinarith
    exact Real.sq_sqrt hnum
  have hsmooth := contDiff_mkdvPeriodicFamily hs hE_lo hE_hi
  have hderiv1 : ∀ z : ℝ,
      deriv (mkdvPeriodicFamily s E) z = b ^ 2 * deriv (jacobiDn k) (b * z) := by
    intro z
    have hinner : HasDerivAt (fun w : ℝ ↦ b * w) b z := by
      simpa using (hasDerivAt_id z).const_mul b
    have houter : HasDerivAt (jacobiDn k) (deriv (jacobiDn k) (b * z)) (b * z) :=
      (hasDerivAt_jacobiDn hk2 (b * z)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (mkdvPeriodicFamily s E)
        (b * (deriv (jacobiDn k) (b * z) * b)) z :=
      (houter.comp z hinner).const_mul b
    rw [hcomp.deriv]
    ring
  have hode : IsIntegratedTravelingWaveODE mkdvCharPoly 1 s 0 (mkdvPeriodicFamily s E) := by
    rw [isIntegratedTravelingWaveODE_mkdv_iff]
    refine ⟨hsmooth.of_le (by norm_num), fun z ↦ ?_⟩
    have hinner : HasDerivAt (fun w : ℝ ↦ b * w) b z := by
      simpa using (hasDerivAt_id z).const_mul b
    have hd2 : HasDerivAt (deriv (mkdvPeriodicFamily s E))
        (b ^ 3 * ((2 - k ^ 2) * jacobiDn k (b * z) - 2 * jacobiDn k (b * z) ^ 3)) z := by
      have hc := ((hasDerivAt_second_jacobiDn hk2 (b * z)).comp z hinner).const_mul (b ^ 2)
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall hderiv1)).congr_deriv ?_
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
    have hscale : b ^ 2 * (2 - k ^ 2) = s := by
      rw [hk_eq]
      field_simp [hb_pos.ne']
      linarith
    calc b ^ 3 * ((2 - k ^ 2) * jacobiDn k (b * z) - 2 * jacobiDn k (b * z) ^ 3) -
          s * (b * jacobiDn k (b * z)) + 2 * (b * jacobiDn k (b * z)) ^ 3
        = (b ^ 2 * (2 - k ^ 2) - s) * (b * jacobiDn k (b * z)) := by ring
      _ = 0 := by rw [hscale, sub_self, zero_mul]
  have henergy : HasTravelingEnergy mkdvCharPoly 1 s 0 E (mkdvPeriodicFamily s E) := by
    rw [hasTravelingEnergy_mkdv_iff]
    intro z
    rw [hderiv1 z]
    have hdn_sq := deriv_jacobiDn_sq_eq hk2 (b * z)
    calc (b ^ 2 * deriv (jacobiDn k) (b * z)) ^ 2
        = b ^ 4 * deriv (jacobiDn k) (b * z) ^ 2 := by ring
      _ = b ^ 4 * ((1 - jacobiDn k (b * z) ^ 2) * (jacobiDn k (b * z) ^ 2 - (1 - k ^ 2))) := by
          rw [hdn_sq]
      _ = (b ^ 2 - (b * jacobiDn k (b * z)) ^ 2) *
            ((b * jacobiDn k (b * z)) ^ 2 - b ^ 2 * (1 - k ^ 2)) := by ring
      _ = (b ^ 2 - (b * jacobiDn k (b * z)) ^ 2) *
            ((b * jacobiDn k (b * z)) ^ 2 - a ^ 2) := by
          rw [hk_eq]
          field_simp [hb_pos.ne']
          ring
      _ = (a ^ 2 + b ^ 2) * (b * jacobiDn k (b * z)) ^ 2 -
            (b * jacobiDn k (b * z)) ^ 4 - a ^ 2 * b ^ 2 := by ring
      _ = s * (mkdvPeriodicFamily s E z) ^ 2 - (mkdvPeriodicFamily s E z) ^ 4 + 2 * E := by
          rw [hsum, hprod]
          simp only [mkdvPeriodicFamily]
          ring
  have hpde : IsPgKdVSolution mkdvCharPoly 1 (travelingWave (mkdvPeriodicFamily s E) s) :=
    (isPgKdVSolution_travelingWave_iff_exists_integratedODE mkdvCharPoly 1 s
      (mkdvPeriodicFamily s E)).mpr ⟨0, hode⟩
  exact ⟨hode, henergy, hpde⟩

/-- Turning-point range `mkdvMinRoot s E ≤ U_{s,E}(z) ≤ mkdvMaxRoot s E`, initial data
`U_{s,E}(0) = mkdvMaxRoot s E`, `U'_{s,E}(0) = 0`, and minimal positive period matching
`realOrbitPeriod`. -/
theorem mkdvPeriodicFamily_bounds_and_period {s E : ℝ} (hs : 0 < s) (hE_lo : -(s ^ 2) / 8 < E)
    (hE_hi : E < 0) :
    (∀ z : ℝ, mkdvMinRoot s E ≤ mkdvPeriodicFamily s E z ∧
      mkdvPeriodicFamily s E z ≤ mkdvMaxRoot s E) ∧
    mkdvPeriodicFamily s E 0 = mkdvMaxRoot s E ∧
    deriv (mkdvPeriodicFamily s E) 0 = 0 ∧
    0 < mkdvOrbitPeriod s E ∧
    Function.Periodic (mkdvPeriodicFamily s E) (mkdvOrbitPeriod s E) ∧
    realOrbitPeriod (travelingCurvePoly mkdvCharPoly 1 s 0 E)
      (mkdvMinRoot s E) (mkdvMaxRoot s E) = mkdvOrbitPeriod s E := by
  obtain ⟨ha_pos, hab, _, hk2, hsum, hprod⟩ := mkdv_turning_point_bounds hs hE_lo hE_hi
  have hb_pos : 0 < mkdvMaxRoot s E := ha_pos.trans hab
  set a := mkdvMinRoot s E
  set b := mkdvMaxRoot s E
  set k := mkdvModulus s E
  have hk_eq : k ^ 2 = 1 - a ^ 2 / b ^ 2 :=
    Real.sq_sqrt (by rw [sub_nonneg, div_le_one (sq_pos_of_pos hb_pos)]; nlinarith)
  have hbounds : ∀ z : ℝ, a ≤ mkdvPeriodicFamily s E z ∧ mkdvPeriodicFamily s E z ≤ b := by
    intro z
    have hdn_pos : 0 < jacobiDn k (b * z) := jacobiDn_pos hk2 (b * z)
    have hdn_le1 : jacobiDn k (b * z) ≤ 1 := jacobiDn_le_one k (b * z)
    have hsn_le1 : jacobiSn k (b * z) ^ 2 ≤ 1 := by
      simpa [jacobiSn_def] using Real.sin_sq_le_one (jacobiAm k (b * z))
    have hdn_sq_ge : 1 - k ^ 2 ≤ jacobiDn k (b * z) ^ 2 := by
      rw [jacobiDn_sq hk2.le]
      nlinarith [sq_nonneg k]
    have ha_le_sq : a ^ 2 ≤ (b * jacobiDn k (b * z)) ^ 2 := by
      have h1 : b ^ 2 * (1 - k ^ 2) = a ^ 2 := by
        rw [hk_eq]
        field_simp [hb_pos.ne']
        ring
      nlinarith [sq_pos_of_pos hb_pos]
    refine ⟨?_, by simpa [mkdvPeriodicFamily] using mul_le_of_le_one_right hb_pos.le hdn_le1⟩
    change a ≤ b * jacobiDn k (b * z)
    rw [← Real.sqrt_sq ha_pos.le, ← Real.sqrt_sq (mul_pos hb_pos hdn_pos).le]
    exact Real.sqrt_le_sqrt ha_le_sq
  have h0 : mkdvPeriodicFamily s E 0 = b := by
    simp [mkdvPeriodicFamily]
    rfl
  have hd0 : deriv (mkdvPeriodicFamily s E) 0 = 0 := by
    have hinner : HasDerivAt (fun w : ℝ ↦ b * w) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
    have houter : HasDerivAt (jacobiDn k) (-k ^ 2 * jacobiSn k 0 * jacobiCn k 0) 0 := by
      simpa using hasDerivAt_jacobiDn hk2 0
    have hcomp : HasDerivAt (mkdvPeriodicFamily s E)
        (b * (-k ^ 2 * jacobiSn k 0 * jacobiCn k 0 * b)) 0 :=
      (houter.comp_of_eq 0 hinner (by simp)).const_mul b
    simpa using hcomp.deriv
  have hT_pos : 0 < mkdvOrbitPeriod s E := by
    have hK := legendreK_pos hk2
    rw [mkdvOrbitPeriod]
    positivity
  have hper : Function.Periodic (mkdvPeriodicFamily s E) (mkdvOrbitPeriod s E) := by
    intro z
    simp only [mkdvPeriodicFamily, mkdvOrbitPeriod]
    have harg : b * (z + 2 * legendreK k / b) = b * z + 2 * legendreK k := by
      field_simp [hb_pos.ne']
    rw [harg, jacobiDn_periodic hk2]
  have hper_int : realOrbitPeriod (travelingCurvePoly mkdvCharPoly 1 s 0 E) a b =
      mkdvOrbitPeriod s E := by
    have hR : ∀ U : ℝ, (travelingCurvePoly mkdvCharPoly 1 s 0 E).eval U =
        1 * (b ^ 2 - U ^ 2) * (U ^ 2 - a ^ 2) := fun U ↦ by
      calc (travelingCurvePoly mkdvCharPoly 1 s 0 E).eval U
          = s * U ^ 2 - U ^ 4 - (-2 * E) := by rw [travelingCurvePoly_eval_mkdv]; ring
        _ = (a ^ 2 + b ^ 2) * U ^ 2 - U ^ 4 - a ^ 2 * b ^ 2 := by rw [hsum, hprod]
        _ = 1 * (b ^ 2 - U ^ 2) * (U ^ 2 - a ^ 2) := by ring
    rw [realOrbitPeriod_symmetric_quartic_eq_legendreK ha_pos hab zero_lt_one hR,
      Real.sqrt_one, one_mul]
    rfl
  exact ⟨hbounds, h0, hd0, hT_pos, hper, hper_int⟩

end PeriodicFamily

/-! ### 3. Nonsingular Elliptic Example (`s = 2`, `E = -8 / 25`) -/

section EllipticExample

/-- Quartic traveling-wave polynomial `R_4(U) = -U^4 + 2 U^2 - 16 / 25` for focusing mKdV with
`s = 2` and `E = -8 / 25`. -/
def mkdvExamplePoly : Polynomial ℝ :=
  -X ^ 4 + C 2 * X ^ 2 - C (16 / 25 : ℝ)

/-- Definitional expansion of `mkdvExamplePoly`. -/
theorem mkdvExamplePoly_def :
    mkdvExamplePoly = -X ^ 4 + C 2 * X ^ 2 - C (16 / 25 : ℝ) := by rfl

@[simp] theorem eval_mkdvExamplePoly (U : ℝ) :
    mkdvExamplePoly.eval U = (8 / 5 - U ^ 2) * (U ^ 2 - 2 / 5) := by
  simp [mkdvExamplePoly]
  ring

@[simp] theorem travelingCurvePoly_mkdv_example :
    travelingCurvePoly mkdvCharPoly 1 2 0 (-8 / 25 : ℝ) = mkdvExamplePoly := by
  ext n
  rcases n with _ | _ | _ | _ | _ | n <;>
    simp [travelingCurvePoly_def, travelingPotential_def, mkdvExamplePoly]
  norm_num

/-- Explicit periodic elliptic mKdV wave `U(z) = √(8 / 5) dn(√(8 / 5) z | 3 / 4)` (written with
modulus `k = √(3 / 4)` corresponding to parameter `m = k^2 = 3 / 4`). -/
def mkdvPeriodicWave (z : ℝ) : ℝ :=
  √(8 / 5) * jacobiDn √(3 / 4) (√(8 / 5) * z)

/-- Definitional expansion of `mkdvPeriodicWave`. -/
theorem mkdvPeriodicWave_def (z : ℝ) :
    mkdvPeriodicWave z = √(8 / 5) * jacobiDn √(3 / 4) (√(8 / 5) * z) := by rfl

private lemma mkdvExample_params_eq :
    mkdvMinRoot 2 (-8 / 25 : ℝ) = √(2 / 5) ∧
    mkdvMaxRoot 2 (-8 / 25 : ℝ) = √(8 / 5) ∧
    mkdvModulus 2 (-8 / 25 : ℝ) = √(3 / 4) ∧
    mkdvPeriodicFamily 2 (-8 / 25 : ℝ) = mkdvPeriodicWave := by
  have hδ : √((2 : ℝ) ^ 2 + 8 * (-8 / 25 : ℝ)) = 6 / 5 := by
    rw [show (2 : ℝ) ^ 2 + 8 * (-8 / 25 : ℝ) = (6 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have ha : mkdvMinRoot 2 (-8 / 25 : ℝ) = √(2 / 5) := by
    rw [mkdvMinRoot, hδ]
    congr 1
    norm_num
  have hb : mkdvMaxRoot 2 (-8 / 25 : ℝ) = √(8 / 5) := by
    rw [mkdvMaxRoot, hδ]
    congr 1
    norm_num
  have hk : mkdvModulus 2 (-8 / 25 : ℝ) = √(3 / 4) := by
    rw [mkdvModulus, ha, hb, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    congr 1
    norm_num
  have hfn : mkdvPeriodicFamily 2 (-8 / 25 : ℝ) = mkdvPeriodicWave := by
    ext z
    rw [mkdvPeriodicFamily, mkdvPeriodicWave, hb, hk]
  exact ⟨ha, hb, hk, hfn⟩

/-- The explicit elliptic wave `mkdvPeriodicWave` is `C^∞` and satisfies the focusing mKdV PDE
`u_t + 6 u^2 u_x + u_{xxx} = 0`, the traveling-wave ODE `U'' - 2 U + 2 U^3 = 0`, and the
first integral `(U')^2 = (8 / 5 - U^2)(U^2 - 2 / 5)`. -/
theorem mkdvPeriodicWave_solves_all :
    ContDiff ℝ ∞ mkdvPeriodicWave ∧
    IsPgKdVSolution mkdvCharPoly 1 (travelingWave mkdvPeriodicWave 2) ∧
    (∀ z : ℝ, iteratedDeriv 2 mkdvPeriodicWave z - 2 * mkdvPeriodicWave z +
      2 * mkdvPeriodicWave z ^ 3 = 0) ∧
    (∀ z : ℝ, deriv mkdvPeriodicWave z ^ 2 =
      (8 / 5 - mkdvPeriodicWave z ^ 2) * (mkdvPeriodicWave z ^ 2 - 2 / 5)) := by
  have hsmooth := contDiff_mkdvPeriodicFamily (s := 2) (E := -8 / 25)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hode, henergy, hpde⟩ := mkdvPeriodicFamily_solves_all (s := 2) (E := -8 / 25)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, hfn⟩ := mkdvExample_params_eq
  rw [hfn] at hsmooth hode henergy hpde
  rw [isIntegratedTravelingWaveODE_mkdv_iff] at hode
  rw [hasTravelingEnergy_mkdv_iff] at henergy
  refine ⟨hsmooth, hpde, hode.2, fun z ↦ ?_⟩
  rw [henergy z]
  ring

/-- Amplitude bounds `√(2 / 5) ≤ U(z) ≤ √(8 / 5)`, initial data `U(0) = √(8 / 5)`, `U'(0) = 0`,
and exact elliptic period `T = 2 * legendreK √(3 / 4) / √(8 / 5)` (modulus `k = √(3 / 4)`,
parameter `m = k^2 = 3 / 4`) matching `realOrbitPeriod mkdvExamplePoly √(2 / 5) √(8 / 5)`. -/
theorem mkdvPeriodicWave_period :
    (∀ z : ℝ, √(2 / 5) ≤ mkdvPeriodicWave z ∧ mkdvPeriodicWave z ≤ √(8 / 5)) ∧
    mkdvPeriodicWave 0 = √(8 / 5) ∧
    deriv mkdvPeriodicWave 0 = 0 ∧
    0 < 2 * legendreK √(3 / 4) / √(8 / 5) ∧
    Function.Periodic mkdvPeriodicWave (2 * legendreK √(3 / 4) / √(8 / 5)) ∧
    realOrbitPeriod mkdvExamplePoly √(2 / 5) √(8 / 5) =
      2 * legendreK √(3 / 4) / √(8 / 5) := by
  obtain ⟨hbounds, h0, hd0, hT_pos, hper, hper_int⟩ :=
    mkdvPeriodicFamily_bounds_and_period (s := 2) (E := -8 / 25)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ha, hb, hk, hfn⟩ := mkdvExample_params_eq
  have hT_eq : mkdvOrbitPeriod 2 (-8 / 25 : ℝ) = 2 * legendreK √(3 / 4) / √(8 / 5) := by
    rw [mkdvOrbitPeriod, hb, hk]
  rw [hfn, ha, hb] at hbounds
  rw [hfn, hb] at h0
  rw [hfn] at hd0
  rw [hT_eq] at hT_pos
  rw [hfn, hT_eq] at hper
  rw [travelingCurvePoly_mkdv_example, ha, hb, hT_eq] at hper_int
  exact ⟨hbounds, h0, hd0, hT_pos, hper, hper_int⟩

private lemma deriv_mkdvExamplePoly :
    mkdvExamplePoly.derivative = -C 4 * X ^ 3 + C 4 * X := by
  rw [mkdvExamplePoly_def]
  simp only [derivative_sub, derivative_add, derivative_neg, derivative_C_mul, derivative_C,
    derivative_X_pow, Nat.reduceSub, Nat.cast_ofNat, sub_zero, pow_one, ← mul_assoc, ← C_mul]
  norm_num

private lemma second_deriv_mkdvExamplePoly :
    mkdvExamplePoly.derivative.derivative = -C 12 * X ^ 2 + C 4 := by
  rw [deriv_mkdvExamplePoly]
  simp only [neg_mul, derivative_add, derivative_neg, derivative_C_mul, derivative_X_pow,
    derivative_X, Nat.reduceSub, Nat.cast_ofNat, mul_one, ← mul_assoc, ← C_mul]
  norm_num

private lemma third_deriv_mkdvExamplePoly :
    mkdvExamplePoly.derivative.derivative.derivative = -C 24 * X := by
  rw [second_deriv_mkdvExamplePoly]
  simp only [neg_mul, derivative_add, derivative_neg, derivative_C_mul, derivative_C,
    derivative_X_pow, Nat.reduceSub, Nat.cast_ofNat, add_zero, pow_one, ← mul_assoc, ← C_mul]
  norm_num

private lemma fourth_deriv_mkdvExamplePoly :
    mkdvExamplePoly.derivative.derivative.derivative.derivative = -C 24 := by
  rw [third_deriv_mkdvExamplePoly]
  simp only [neg_mul, derivative_neg, derivative_C_mul, derivative_X, mul_one]

/-- Exact Weierstrass invariants `g₂ = 73 / 75`, `g₃ = 119 / 675`, and positive discriminant
`Δ = 1296 / 15625 > 0` for `mkdvExamplePoly` anchored at the simple root `U₀ = √(8 / 5)`. -/
theorem mkdvPeriodicWave_invariants :
    mkdvExamplePoly.eval √(8 / 5) = 0 ∧
    mkdvExamplePoly.derivative.eval √(8 / 5) ≠ 0 ∧
    quarticWeierstrassG2 mkdvExamplePoly √(8 / 5) = 73 / 75 ∧
    quarticWeierstrassG3 mkdvExamplePoly √(8 / 5) = 119 / 675 ∧
    weierstrassDiscriminant (quarticWeierstrassG2 mkdvExamplePoly √(8 / 5))
      (quarticWeierstrassG3 mkdvExamplePoly √(8 / 5)) = 1296 / 15625 ∧
    0 < weierstrassDiscriminant (quarticWeierstrassG2 mkdvExamplePoly √(8 / 5))
      (quarticWeierstrassG3 mkdvExamplePoly √(8 / 5)) := by
  set U₀ : ℝ := √(8 / 5)
  have hU₀_pos : 0 < U₀ := Real.sqrt_pos.mpr (by norm_num)
  have hU₀2 : U₀ ^ 2 = 8 / 5 := Real.sq_sqrt (by norm_num)
  have hU₀3 : U₀ ^ 3 = (8 / 5 : ℝ) * U₀ := by
    calc U₀ ^ 3 = U₀ ^ 2 * U₀ := by ring
      _ = (8 / 5 : ℝ) * U₀ := by rw [hU₀2]
  have hroot : mkdvExamplePoly.eval U₀ = 0 := by
    rw [eval_mkdvExamplePoly, hU₀2]
    norm_num
  have hd1_val : mkdvExamplePoly.derivative.eval U₀ = -(12 / 5 : ℝ) * U₀ := by
    rw [deriv_mkdvExamplePoly]
    simp [hU₀3]
    ring
  have hsimple : mkdvExamplePoly.derivative.eval U₀ ≠ 0 := by
    rw [hd1_val]
    exact mul_ne_zero (by norm_num) hU₀_pos.ne'
  have hd2_val : mkdvExamplePoly.derivative.derivative.eval U₀ = -76 / 5 := by
    rw [second_deriv_mkdvExamplePoly]
    simp [hU₀2]
    norm_num
  have hd3_val : mkdvExamplePoly.derivative.derivative.derivative.eval U₀ = -24 * U₀ := by
    rw [third_deriv_mkdvExamplePoly]
    simp
  have hd4_val : mkdvExamplePoly.derivative.derivative.derivative.derivative.eval U₀ = -24 := by
    rw [fourth_deriv_mkdvExamplePoly]
    simp
  have hg2 : quarticWeierstrassG2 mkdvExamplePoly U₀ = 73 / 75 := by
    rw [quarticWeierstrassG2_def, hd1_val, hd2_val, hd3_val]
    ring_nf
    rw [hU₀2]
    norm_num
  have hg3 : quarticWeierstrassG3 mkdvExamplePoly U₀ = 119 / 675 := by
    rw [quarticWeierstrassG3_def, hd1_val, hd2_val, hd3_val, hd4_val]
    ring_nf
    rw [hU₀2]
    norm_num
  have hΔ : weierstrassDiscriminant (quarticWeierstrassG2 mkdvExamplePoly U₀)
      (quarticWeierstrassG3 mkdvExamplePoly U₀) = 1296 / 15625 := by
    rw [weierstrassDiscriminant_def, hg2, hg3]
    norm_num
  exact ⟨hroot, hsimple, hg2, hg3, hΔ, by rw [hΔ]; norm_num⟩

/-- Application of `exists_weierstrass_rep_of_quartic_first_integral` to `mkdvPeriodicWave`
anchored at `U₀ = √(8 / 5)`: yields a period lattice `L` with invariants `L.g₂ = 73 / 75`,
`L.g₃ = 119 / 675`, and a phase constant `z₀ ∈ ℂ` representing `mkdvPeriodicWave` via
`rootWeierstrassMap` across all of `ℝ`. -/
theorem exists_weierstrass_rep_mkdvPeriodicWave :
    let Rℂ := mkdvExamplePoly.map (algebraMap ℝ ℂ)
    let U₀ℂ := ((√(8 / 5 : ℝ) : ℝ) : ℂ)
    ∃ (L : PeriodPair) (z₀ : ℂ),
      L.g₂ = ((73 / 75 : ℝ) : ℂ) ∧
      L.g₃ = ((119 / 675 : ℝ) : ℂ) ∧
      (∀ z : ℝ, mkdvPeriodicWave z ≠ √(8 / 5) →
        (z : ℂ) - z₀ ∉ L.lattice ∧
        ℘[L] ((z : ℂ) - z₀) ≠ ((-19 / 30 : ℝ) : ℂ) ∧
        ((mkdvPeriodicWave z : ℝ) : ℂ) = rootWeierstrassMap Rℂ U₀ℂ L z₀ (z : ℂ)) ∧
      (∀ z : ℝ, mkdvPeriodicWave z = √(8 / 5) ↔ (z : ℂ) - z₀ ∈ L.lattice) := by
  have hdeg : mkdvExamplePoly.natDegree ≤ 4 := by
    rw [mkdvExamplePoly_def]
    compute_degree!
  obtain ⟨hroot, hsimple, hg2, hg3, hΔ_eq, hΔ_pos⟩ := mkdvPeriodicWave_invariants
  have hΔ_ne : weierstrassDiscriminant (quarticWeierstrassG2 mkdvExamplePoly √(8 / 5))
      (quarticWeierstrassG3 mkdvExamplePoly √(8 / 5)) ≠ 0 := hΔ_pos.ne'
  obtain ⟨hsmooth, _, hode2, hcurve⟩ := mkdvPeriodicWave_solves_all
  have hnonconst : ¬ ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ),
      mkdvPeriodicWave x = mkdvPeriodicWave y := by
    intro hconst
    have h0 := hconst 0 trivial (2 * legendreK √(3 / 4) / √(8 / 5) / 2) trivial
    have hT_pos : 0 < 2 * legendreK √(3 / 4) / √(8 / 5) :=
      mkdvPeriodicWave_period.2.2.2.1
    set K₀ := legendreK √(3 / 4)
    have hhalf_eq : √(8 / 5) * (2 * K₀ / √(8 / 5) / 2) = K₀ := by
      have hne : (√(8 / 5 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
    have hk2 : (√(3 / 4 : ℝ)) ^ 2 < 1 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hval0 : mkdvPeriodicWave 0 = √(8 / 5) := mkdvPeriodicWave_period.2.1
    have hval_half : mkdvPeriodicWave (2 * K₀ / √(8 / 5) / 2) = √(8 / 5) * √(1 / 4) := by
      rw [mkdvPeriodicWave_def, hhalf_eq, jacobiDn_legendreK hk2, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hval0, hval_half] at h0
    have hgt : √(8 / 5) * √(1 / 4) < √(8 / 5) := by
      have h14 : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h14]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8 / 5)]
    linarith
  have hUode : ∀ z ∈ (univ : Set ℝ), deriv mkdvPeriodicWave z ^ 2 =
      mkdvExamplePoly.eval (mkdvPeriodicWave z) ∧
      2 * iteratedDeriv 2 mkdvPeriodicWave z =
        mkdvExamplePoly.derivative.eval (mkdvPeriodicWave z) := by
    intro z _
    refine ⟨by rw [hcurve z, eval_mkdvExamplePoly], ?_⟩
    rw [deriv_mkdvExamplePoly]
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_X]
    linarith [hode2 z]
  obtain ⟨L, z₀, hLg2, hLg3, hrep, hlat⟩ := exists_weierstrass_rep_of_quartic_first_integral
    hdeg hroot hsimple hΔ_ne isOpen_univ isPreconnected_univ
    (hsmooth.of_le (by norm_num)).contDiffOn hnonconst hUode
  have hd2_val : mkdvExamplePoly.derivative.derivative.eval √(8 / 5) / 24 = -19 / 30 := by
    rw [second_deriv_mkdvExamplePoly]
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_X]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨L, z₀, by rw [hLg2, hg2], by rw [hLg3, hg3], fun z hz ↦ ?_, fun z ↦ hlat z trivial⟩
  obtain ⟨h1, h2, h3⟩ := hrep z trivial hz
  rw [hd2_val] at h2
  exact ⟨h1, h2, h3⟩

end EllipticExample

end Papers.arxiv_2609_12006
