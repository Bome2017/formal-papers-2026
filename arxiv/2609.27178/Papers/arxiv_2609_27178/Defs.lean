module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Christ–Lee Potential, Kink Background, and Fluctuation Operators

Shared definitions and foundational algebraic and analytic identities for the `(1+1)`-dimensional
Christ–Lee scalar field model, its static kink and elementary `(0, +v)` subkink profiles,
perturbative vacuum and one-kink sector Hamiltonians, localized fluctuation potentials and
Schrödinger operators, and general-Heun coordinate transformations.

## Main declarations

* Classical potential and vacua: `potential`, `lagrangianDensity`, `vacuumMass`,
  `hasDerivAt_potential`, `deriv_potential`, `iteratedDeriv_two_potential`,
  `potential_eq_zero_iff`, `iteratedDeriv_two_potential_v`, `iteratedDeriv_two_potential_zero`.
* Kink profiles and two-subkink geometry: `kinkProfile`, `elemKinkProfile`, `dimlessKink`,
  `elemDimlessKink`, `subkinkCenter`, `subkinkSep`, `elemKinkProfile_eq_sqrt_tanh`,
  `one_sub_dimlessKink_sq`, `abs_dimlessKink_lt_one`, `deriv_dimlessKink`.
* Shifted vacuum and kink sector: `shiftedPotential`, `vacC3`, `vacC4`, `vacC5`, `vacC6`,
  `vacFreq`, `shiftedKink`, `kinkGamma3`, `kinkGamma4`, `kinkGamma5`, `kinkGamma6`,
  `shiftedPotential_eq_poly`, `shiftedPotential_add`, `localizedWell`, `dimLocalizedWell`,
  `hessianPotential`, `iteratedDeriv_two_shiftedPotential_shiftedKink`, `localizedWell_le_exp`,
  `dimlessFluctOp`, `fluctOp`, `fluctOp_comp_vacuumMass`.
* Heun coordinates: `heunCoord`, `heunDenom`, `heunSingularity`, `heunPotentialR`,
  `heunDenom_eq`, `localizedWell_eq_heunPotentialR`.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`):
  `\label{eq:lagrangian}` (`lagrangianDensity`), `\label{eq:potential}` (`potential`),
  `\label{eq:classical-eom}` (`hasDerivAt_potential`, `deriv_potential`),
  `\label{eq:true-vacua}` (`potential_v`, `potential_neg_v`, `potential_eq_zero_iff`),
  `\label{eq:vacuum-mass}` (`vacuumMass`, `iteratedDeriv_two_potential_v`,
  `iteratedDeriv_two_potential_neg_v`), `\label{eq:central-vacuum-data}` (`potential_zero`,
  `iteratedDeriv_two_potential_zero`, `iteratedDeriv_two_potential_zero_pos_iff`),
  `\label{eq:unshifted-kink}` (`kinkProfile`), `\label{eq:epsilon-zero-kink}` (`elemKinkProfile`,
  `elemKinkProfile_eq_sqrt_tanh`), `\label{eq:dimensionless-classical-variables}`
  (`kinkProfile_eq_mul_dimlessKink`), `\label{eq:scaled-kink-small}` (`dimlessKink`),
  `\label{eq:phi6-elementary}` (`elemDimlessKink`), `\label{eq:subkink-centres}` (`subkinkCenter`),
  `\label{eq:subkink-separation}` (`subkinkSep`, `subkinkSep_eq`),
  `\label{eq:vacuum-shift}` (`shiftedPotential`), `\label{eq:C5-C6}` (`vacC3`, `vacC4`, `vacC5`,
  `vacC6`,
  `shiftedPotential_eq_poly`), `\label{eq:plane-wave-dispersion}` (`vacFreq`),
  `\label{eq:shifted-kink}` (`shiftedKink`),
  `\label{eq:Gamma5-Gamma6}` (`kinkGamma3`, `kinkGamma4`, `kinkGamma5`, `kinkGamma6`,
  `shiftedPotential_add`), `\label{eq:localized-potential}`
  (`localizedWell`, `dimLocalizedWell`, `iteratedDeriv_two_shiftedPotential_shiftedKink`),
  `\label{eq:dimensional-hessian}` (`hessianPotential`,
  `dimlessFluctOp`, `fluctOp`, `fluctOp_comp_vacuumMass`), `\label{eq:appendix-R}` (`heunCoord`,
  `heunDenom`, `heunSingularity`,
  `heunPotentialR`, `heunDenom_eq`, `localizedWell_eq_heunPotentialR`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open scoped ContDiff

/-! ### 1. Classical Potential, Lagrangian Density, and Vacuum Structure -/

/-- Christ–Lee potential `V(Φ) = λ / (4 v² (1 + ε²)) * (ε² v² + Φ²) * (v² - Φ²)²`. -/
noncomputable def potential (lam v eps Φ : ℝ) : ℝ :=
  lam / (4 * v ^ 2 * (1 + eps ^ 2)) * (eps ^ 2 * v ^ 2 + Φ ^ 2) * (v ^ 2 - Φ ^ 2) ^ 2
theorem potential_def (lam v eps Φ : ℝ) : potential lam v eps Φ =
    lam / (4 * v ^ 2 * (1 + eps ^ 2)) * (eps ^ 2 * v ^ 2 + Φ ^ 2) * (v ^ 2 - Φ ^ 2) ^ 2 := by rfl

/-- Classical `(1+1)`-dimensional Lagrangian density `(1/2)(∂_t Φ)² - (1/2)(∂_x Φ)² - V(Φ)`. -/
noncomputable def lagrangianDensity (lam v eps dtPhi dxPhi Φ : ℝ) : ℝ :=
  1 / 2 * dtPhi ^ 2 - 1 / 2 * dxPhi ^ 2 - potential lam v eps Φ
theorem lagrangianDensity_def (lam v eps dtPhi dxPhi Φ : ℝ) :
    lagrangianDensity lam v eps dtPhi dxPhi Φ =
      1 / 2 * dtPhi ^ 2 - 1 / 2 * dxPhi ^ 2 - potential lam v eps Φ := by rfl

/-- Even parity `V(-Φ) = V(Φ)` of the Christ–Lee potential. -/
theorem potential_neg (lam v eps Φ : ℝ) :
    potential lam v eps (-Φ) = potential lam v eps Φ := by rw [potential_def, potential_def]; ring

/-- Smoothness (`C^∞`) of the Christ–Lee potential `Φ ↦ V(Φ)`. -/
theorem contDiff_potential (lam v eps : ℝ) : ContDiff ℝ ⊤ (potential lam v eps) := by
  unfold potential; fun_prop

/-- Nonnegativity of `potential lam v eps Φ` when `0 ≤ lam`. -/
theorem potential_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (v eps Φ : ℝ) :
    0 ≤ potential lam v eps Φ := by rw [potential_def]; positivity

@[simp] theorem potential_v (lam v eps : ℝ) : potential lam v eps v = 0 := by
  rw [potential_def]; ring
@[simp] theorem potential_neg_v (lam v eps : ℝ) : potential lam v eps (-v) = 0 := by
  rw [potential_def]; ring

/-- For `0 < lam, v, eps`, `potential lam v eps Φ = 0` iff `Φ = ±v` (two degenerate true vacua). -/
theorem potential_eq_zero_iff {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps)
    (Φ : ℝ) : potential lam v eps Φ = 0 ↔ Φ = v ∨ Φ = -v := by
  rw [potential_def]
  have hc : lam / (4 * v ^ 2 * (1 + eps ^ 2)) ≠ 0 := by positivity
  have hmid : eps ^ 2 * v ^ 2 + Φ ^ 2 ≠ 0 := by positivity
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hc, or_iff_right hmid, sq_eq_zero_iff, sub_eq_zero,
    eq_comm, sq_eq_sq_iff_eq_or_eq_neg]

/-- At `eps = 0` (`0 < lam, v`), the potential has three degenerate vacua `0`, `v`, `-v`. -/
theorem potential_zero_eps_eq_zero_iff {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (Φ : ℝ) :
    potential lam v 0 Φ = 0 ↔ Φ = 0 ∨ Φ = v ∨ Φ = -v := by
  rw [potential_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add, add_zero]
  have hc : lam / (4 * v ^ 2 * 1) ≠ 0 := by positivity
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hc, sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero,
    eq_comm (a := v ^ 2), sq_eq_sq_iff_eq_or_eq_neg]

/-- Exact first derivative `HasDerivAt` of `potential` matching the classical field equation. -/
theorem hasDerivAt_potential (lam v eps Φ : ℝ) :
    HasDerivAt (potential lam v eps)
      (lam / (2 * v ^ 2 * (1 + eps ^ 2)) * Φ * (v ^ 2 - Φ ^ 2) *
        (v ^ 2 - 2 * eps ^ 2 * v ^ 2 - 3 * Φ ^ 2)) Φ := by
  unfold potential
  have h1 := (hasDerivAt_pow 2 Φ).const_add (eps ^ 2 * v ^ 2)
  have hsub := (hasDerivAt_pow 2 Φ).const_sub (v ^ 2)
  convert ((h1.const_mul (lam / (4 * v ^ 2 * (1 + eps ^ 2)))).mul (hsub.mul hsub)) using 1
  · ext x; simp only [Pi.mul_apply]; ring
  · have hdiv : lam / (4 * v ^ 2 * (1 + eps ^ 2)) = lam / (2 * v ^ 2 * (1 + eps ^ 2)) / 2 := by
      rw [div_div]; congr 1; ring
    simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, hdiv]; ring

/-- First derivative `V'(Φ)` of the Christ–Lee potential. -/
theorem deriv_potential (lam v eps Φ : ℝ) : deriv (potential lam v eps) Φ =
    lam / (2 * v ^ 2 * (1 + eps ^ 2)) * Φ * (v ^ 2 - Φ ^ 2) *
      (v ^ 2 - 2 * eps ^ 2 * v ^ 2 - 3 * Φ ^ 2) :=
  (hasDerivAt_potential lam v eps Φ).deriv

/-- Second derivative `V''(Φ)` of the Christ–Lee potential. -/
theorem iteratedDeriv_two_potential (lam v eps Φ : ℝ) :
    iteratedDeriv 2 (potential lam v eps) Φ = lam / (2 * v ^ 2 * (1 + eps ^ 2)) *
      (v ^ 4 * (1 - 2 * eps ^ 2) - 6 * v ^ 2 * (2 - eps ^ 2) * Φ ^ 2 + 15 * Φ ^ 4) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (potential lam v eps) = fun x ↦ lam / (2 * v ^ 2 * (1 + eps ^ 2)) *
      (v ^ 4 * (1 - 2 * eps ^ 2) * x - 2 * v ^ 2 * (2 - eps ^ 2) * x ^ 3 + 3 * x ^ 5) := by
    ext x; rw [deriv_potential]; ring
  rw [hfun]
  have hd : HasDerivAt
      (fun x : ℝ ↦ v ^ 4 * (1 - 2 * eps ^ 2) * x - 2 * v ^ 2 * (2 - eps ^ 2) * x ^ 3 + 3 * x ^ 5)
      (v ^ 4 * (1 - 2 * eps ^ 2) - 6 * v ^ 2 * (2 - eps ^ 2) * Φ ^ 2 + 15 * Φ ^ 4) Φ := by
    convert (((hasDerivAt_pow 1 Φ).const_mul (v ^ 4 * (1 - 2 * eps ^ 2))).sub
      ((hasDerivAt_pow 3 Φ).const_mul (2 * v ^ 2 * (2 - eps ^ 2)))).add
      ((hasDerivAt_pow 5 Φ).const_mul (3 : ℝ)) using 1
    · ext x; simp only [Pi.add_apply, Pi.sub_apply, pow_one]
    · norm_num; ring
  exact (hd.const_mul (lam / (2 * v ^ 2 * (1 + eps ^ 2)))).deriv

/-- Elementary vacuum fluctuation mass `m = √(2λ) v`. -/
noncomputable def vacuumMass (lam v : ℝ) : ℝ := Real.sqrt (2 * lam) * v
theorem vacuumMass_def (lam v : ℝ) : vacuumMass lam v = Real.sqrt (2 * lam) * v := by rfl

/-- Nonnegativity of `vacuumMass lam v` when `0 ≤ v`. -/
theorem vacuumMass_nonneg (lam : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ vacuumMass lam v := by
  rw [vacuumMass_def]; positivity

/-- Strict positivity of `vacuumMass lam v` when `0 < lam` and `0 < v`. -/
theorem vacuumMass_pos {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) : 0 < vacuumMass lam v := by
  rw [vacuumMass_def]; positivity

/-- Square of `vacuumMass`: `m² = 2 λ v²` for `0 ≤ lam`. -/
theorem vacuumMass_sq {lam : ℝ} (hlam : 0 ≤ lam) (v : ℝ) :
    vacuumMass lam v ^ 2 = 2 * lam * v ^ 2 := by
  rw [vacuumMass_def, mul_pow, Real.sq_sqrt (by positivity)]

/-- Curvature `V''(v) = 2 λ v²` at the right true vacuum `Φ = v` (`v ≠ 0`). -/
theorem iteratedDeriv_two_potential_v (lam : ℝ) {v : ℝ} (hv : v ≠ 0) (eps : ℝ) :
    iteratedDeriv 2 (potential lam v eps) v = 2 * lam * v ^ 2 := by
  rw [iteratedDeriv_two_potential]; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Curvature `V''(-v) = 2 λ v²` at the left true vacuum `Φ = -v` (`v ≠ 0`). -/
theorem iteratedDeriv_two_potential_neg_v (lam : ℝ) {v : ℝ} (hv : v ≠ 0) (eps : ℝ) :
    iteratedDeriv 2 (potential lam v eps) (-v) = 2 * lam * v ^ 2 := by
  rw [iteratedDeriv_two_potential]; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Central false-vacuum energy density `V(0) = λ ε² v⁴ / (4 (1 + ε²))` for `v ≠ 0`. -/
theorem potential_zero (lam : ℝ) {v : ℝ} (hv : v ≠ 0) (eps : ℝ) :
    potential lam v eps 0 = lam * eps ^ 2 * v ^ 4 / (4 * (1 + eps ^ 2)) := by
  rw [potential_def]; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Strict positivity of `V(0)` for `0 < lam, v, eps`. -/
theorem potential_zero_pos {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v) (heps : 0 < eps) :
    0 < potential lam v eps 0 := by rw [potential_zero lam hv.ne' eps]; positivity

@[simp] theorem potential_zero_eps_zero (lam v : ℝ) : potential lam v 0 0 = 0 := by
  rw [potential_def]; ring

/-- Central curvature `V''(0) = (m² / 4) * (1 - 2 ε²) / (1 + ε²)` for `0 ≤ lam` and `v ≠ 0`. -/
theorem iteratedDeriv_two_potential_zero {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps : ℝ) :
    iteratedDeriv 2 (potential lam v eps) 0 =
      vacuumMass lam v ^ 2 / 4 * (1 - 2 * eps ^ 2) / (1 + eps ^ 2) := by
  rw [iteratedDeriv_two_potential, vacuumMass_sq hlam]
  have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- At `Φ = 0`, `V''(0) > 0` (local secondary false vacuum) iff `eps < 1 / √2` (`0 ≤ eps`). -/
theorem iteratedDeriv_two_potential_zero_pos_iff {lam v eps : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (heps : 0 ≤ eps) :
    0 < iteratedDeriv 2 (potential lam v eps) 0 ↔ eps < 1 / Real.sqrt 2 := by
  rw [iteratedDeriv_two_potential_zero hlam.le hv.ne' eps]
  have hm : 0 < vacuumMass lam v ^ 2 / 4 := by have := vacuumMass_pos hlam hv; positivity
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left hm]
  refine ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_, fun h ↦ ?_⟩
  · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith
  · have hsq : eps ^ 2 < (1 / Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ h heps (by norm_num)
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith

/-! ### 2. Kink Profiles and Two-Subkink Geometry Variables -/

/-- Centered finite-`ε` Christ–Lee kink `Φ_K(x) = v ε sinh(mx/2) / √(1 + ε² cosh²(mx/2))`. -/
noncomputable def kinkProfile (lam v eps x : ℝ) : ℝ :=
  v * eps * Real.sinh (vacuumMass lam v * x / 2) /
    Real.sqrt (1 + eps ^ 2 * Real.cosh (vacuumMass lam v * x / 2) ^ 2)
theorem kinkProfile_def (lam v eps x : ℝ) :
    kinkProfile lam v eps x = v * eps * Real.sinh (vacuumMass lam v * x / 2) /
      Real.sqrt (1 + eps ^ 2 * Real.cosh (vacuumMass lam v * x / 2) ^ 2) := by rfl

@[simp] theorem kinkProfile_zero (lam v eps : ℝ) : kinkProfile lam v eps 0 = 0 := by
  simp [kinkProfile_def]

/-- Oddness `Φ_K(-x) = -Φ_K(x)` of the centered Christ–Lee kink profile. -/
theorem kinkProfile_neg (lam v eps x : ℝ) :
    kinkProfile lam v eps (-x) = -kinkProfile lam v eps x := by
  rw [kinkProfile_def, kinkProfile_def, mul_neg, neg_div, Real.sinh_neg, Real.cosh_neg]; ring

/-- Strict `ε = 0` elementary `(0, +v)` kink profile `Φ_{0+}(x) = v / √(1 + e^{-m x})`. -/
noncomputable def elemKinkProfile (lam v x : ℝ) : ℝ :=
  v / Real.sqrt (1 + Real.exp (-(vacuumMass lam v * x)))
theorem elemKinkProfile_def (lam v x : ℝ) :
    elemKinkProfile lam v x = v / Real.sqrt (1 + Real.exp (-(vacuumMass lam v * x))) := by rfl

/-- Exact hyperbolic-tangent identity `v √((1 + tanh(m x / 2)) / 2) = Φ_{0+}(x)`. -/
theorem elemKinkProfile_eq_sqrt_tanh (lam v x : ℝ) :
    v * Real.sqrt ((1 + Real.tanh (vacuumMass lam v * x / 2)) / 2) = elemKinkProfile lam v x := by
  rw [elemKinkProfile_def]
  set y := vacuumMass lam v * x
  have hident : (1 + Real.tanh (y / 2)) / 2 = (1 + Real.exp (-y))⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg (y / 2),
      show -y = -((2 : ℕ) * (y / 2)) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul]
    have hE : Real.exp (y / 2) ≠ 0 := Real.exp_ne_zero _
    have h1 : Real.exp (y / 2) + (Real.exp (y / 2))⁻¹ ≠ 0 := by positivity
    have h2 : 1 + (Real.exp (y / 2) ^ 2)⁻¹ ≠ 0 := by positivity
    field_simp; ring
  rw [hident, Real.sqrt_inv, div_eq_mul_inv]

/-- Dimensionless Christ–Lee kink profile `χ_ε(X) = ε sinh(X / 2) / √(1 + ε² cosh²(X / 2))`. -/
noncomputable def dimlessKink (eps X : ℝ) : ℝ :=
  eps * Real.sinh (X / 2) / Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)
theorem dimlessKink_def (eps X : ℝ) : dimlessKink eps X =
    eps * Real.sinh (X / 2) / Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) := by rfl

/-- Dimensionless rescaling `Φ_K(x) = v χ_ε(m x)`. -/
theorem kinkProfile_eq_mul_dimlessKink (lam v eps x : ℝ) :
    kinkProfile lam v eps x = v * dimlessKink eps (vacuumMass lam v * x) := by
  rw [kinkProfile_def, dimlessKink_def]; ring

@[simp] theorem dimlessKink_zero (eps : ℝ) : dimlessKink eps 0 = 0 := by simp [dimlessKink_def]

/-- Oddness `χ_ε(-X) = -χ_ε(X)` of the dimensionless kink profile. -/
theorem dimlessKink_neg (eps X : ℝ) : dimlessKink eps (-X) = -dimlessKink eps X := by
  rw [dimlessKink_def, dimlessKink_def, neg_div, Real.sinh_neg, Real.cosh_neg]; ring

/-- Square of the dimensionless kink profile `χ_ε(X)²`. -/
theorem dimlessKink_sq (eps X : ℝ) : dimlessKink eps X ^ 2 =
    eps ^ 2 * Real.sinh (X / 2) ^ 2 / (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) := by
  rw [dimlessKink_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]

/-- Exact rational identity `1 - χ_ε(X)² = (1 + ε²) / (1 + ε² cosh²(X / 2))`. -/
theorem one_sub_dimlessKink_sq (eps X : ℝ) :
    1 - dimlessKink eps X ^ 2 = (1 + eps ^ 2) / (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) := by
  rw [dimlessKink_sq]; have : (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; linear_combination eps ^ 2 * Real.cosh_sq_sub_sinh_sq (X / 2)

/-- Pointwise bound `|χ_ε(X)| < 1` on the dimensionless kink profile. -/
theorem abs_dimlessKink_lt_one (eps X : ℝ) : |dimlessKink eps X| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]; have h := one_sub_dimlessKink_sq eps X
  have : 0 < (1 + eps ^ 2) / (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) := by positivity
  linarith

/-- Smoothness (`C^∞`) of the dimensionless kink profile `X ↦ χ_ε(X)`. -/
theorem contDiff_dimlessKink (eps : ℝ) : ContDiff ℝ ⊤ (dimlessKink eps) := by
  unfold dimlessKink
  exact ContDiff.div (by fun_prop) (ContDiff.sqrt (by fun_prop) (fun _ ↦ by positivity))
    (fun _ ↦ by positivity)

/-- Smoothness (`C^∞`) of the dimensional kink profile `x ↦ Φ_K(x)`. -/
theorem contDiff_kinkProfile (lam v eps : ℝ) : ContDiff ℝ ⊤ (kinkProfile lam v eps) := by
  have h : kinkProfile lam v eps = fun x ↦ v * dimlessKink eps (vacuumMass lam v * x) := by
    ext x; exact kinkProfile_eq_mul_dimlessKink lam v eps x
  rw [h]; exact contDiff_const.mul ((contDiff_dimlessKink eps).comp (by fun_prop))

/-- Exact `HasDerivAt` formula for `dimlessKink`. -/
theorem hasDerivAt_dimlessKink (eps X : ℝ) :
    HasDerivAt (dimlessKink eps)
      (eps * (1 + eps ^ 2) * Real.cosh (X / 2) /
        (2 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) *
          Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2))) X := by
  unfold dimlessKink
  have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) X := by
    simpa using (hasDerivAt_id X).div_const 2
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sinh (y / 2)) (Real.cosh (X / 2) * (1 / 2)) X := by
    change HasDerivAt (Real.sinh ∘ fun y : ℝ ↦ y / 2) _ X
    exact (Real.hasDerivAt_sinh (X / 2)).comp X hhalf
  have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh (y / 2)) (Real.sinh (X / 2) * (1 / 2)) X := by
    change HasDerivAt (Real.cosh ∘ fun y : ℝ ↦ y / 2) _ X
    exact (Real.hasDerivAt_cosh (X / 2)).comp X hhalf
  have hDpos : 0 < 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := by positivity
  have hD : HasDerivAt (fun y : ℝ ↦ 1 + eps ^ 2 * Real.cosh (y / 2) ^ 2)
      (eps ^ 2 * (Real.sinh (X / 2) * (1 / 2) * Real.cosh (X / 2) +
        Real.cosh (X / 2) * (Real.sinh (X / 2) * (1 / 2)))) X := by
    convert (((hc.mul hc).const_mul (eps ^ 2)).const_add 1) using 1
    ext y; simp only [Pi.mul_apply, sq]
  convert (hs.const_mul eps).div (hD.sqrt hDpos.ne') (Real.sqrt_pos.mpr hDpos).ne' using 1
  have hsqrt_ne : Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hDpos).ne'
  field_simp [hsqrt_ne, hDpos.ne']
  rw [Real.sq_sqrt hDpos.le, show Real.cosh (X / 2) ^ 2 = 1 + Real.sinh (X / 2) ^ 2 by
    linear_combination Real.cosh_sq_sub_sinh_sq (X / 2)]
  ring

/-- First derivative `χ_ε'(X)` of the dimensionless kink profile. -/
theorem deriv_dimlessKink (eps X : ℝ) : deriv (dimlessKink eps) X =
    eps * (1 + eps ^ 2) * Real.cosh (X / 2) / (2 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) *
      Real.sqrt (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)) :=
  (hasDerivAt_dimlessKink eps X).deriv

/-- First derivative `Φ_K'(x) = v m χ_ε'(m x)` of the dimensional kink profile. -/
theorem deriv_kinkProfile (lam v eps x : ℝ) : deriv (kinkProfile lam v eps) x =
    v * vacuumMass lam v * deriv (dimlessKink eps) (vacuumMass lam v * x) := by
  have h : kinkProfile lam v eps = fun y ↦ v * dimlessKink eps (vacuumMass lam v * y) := by
    ext y; exact kinkProfile_eq_mul_dimlessKink lam v eps y
  rw [h, deriv_const_mul_field, deriv_comp_mul_left]; ring

/-- Dimensionless `ε = 0` elementary `(0, +v)` kink profile `χ_{0+}(X) = 1 / √(1 + e^{-X})`. -/
noncomputable def elemDimlessKink (X : ℝ) : ℝ := 1 / Real.sqrt (1 + Real.exp (-X))
theorem elemDimlessKink_def (X : ℝ) : elemDimlessKink X = 1 / Real.sqrt (1 + Real.exp (-X)) := by
  rfl

/-- Dimensionless rescaling `Φ_{0+}(x) = v χ_{0+}(m x)` of the elementary kink. -/
theorem elemKinkProfile_eq_mul_elemDimlessKink (lam v x : ℝ) :
    elemKinkProfile lam v x = v * elemDimlessKink (vacuumMass lam v * x) := by
  rw [elemKinkProfile_def, elemDimlessKink_def, mul_one_div]

/-- Smoothness (`C^∞`) of `elemDimlessKink`. -/
theorem contDiff_elemDimlessKink : ContDiff ℝ ⊤ elemDimlessKink := by
  unfold elemDimlessKink
  exact contDiff_const.div (ContDiff.sqrt (by fun_prop) (fun _ ↦ by positivity))
    (fun _ ↦ by positivity)

/-- Leading small-`ε` dimensionless subkink center coordinate `X_0 = 2 log(2 / ε)`. -/
noncomputable def subkinkCenter (eps : ℝ) : ℝ := 2 * Real.log (2 / eps)
theorem subkinkCenter_def (eps : ℝ) : subkinkCenter eps = 2 * Real.log (2 / eps) := by rfl

/-- Leading small-`ε` dimensionless inter-subkink separation `ℓ_X = 2 X_0`. -/
noncomputable def subkinkSep (eps : ℝ) : ℝ := 2 * subkinkCenter eps
theorem subkinkSep_def (eps : ℝ) : subkinkSep eps = 2 * subkinkCenter eps := by rfl

/-- Explicit logarithmic formula `ℓ_X = 4 log(2 / ε)` for the dimensionless subkink separation. -/
theorem subkinkSep_eq (eps : ℝ) : subkinkSep eps = 4 * Real.log (2 / eps) := by
  rw [subkinkSep_def, subkinkCenter_def]; ring

/-! ### 3. Shifted Vacuum, Kink Background, and Fluctuation Operators -/

/-- Potential `𝒱(φ) = V(φ - v)` shifted to the left true vacuum `Φ = -v`. -/
noncomputable def shiftedPotential (lam v eps φ : ℝ) : ℝ := potential lam v eps (φ - v)
theorem shiftedPotential_def (lam v eps φ : ℝ) :
    shiftedPotential lam v eps φ = potential lam v eps (φ - v) := by rfl

/-- Smoothness (`C^∞`) of `shiftedPotential`. -/
theorem contDiff_shiftedPotential (lam v eps : ℝ) :
    ContDiff ℝ ⊤ (shiftedPotential lam v eps) :=
  (contDiff_potential lam v eps).comp (contDiff_id.sub contDiff_const)

@[simp] theorem shiftedPotential_zero (lam v eps : ℝ) : shiftedPotential lam v eps 0 = 0 := by
  rw [shiftedPotential_def, zero_sub, potential_neg_v]

/-- First derivative `𝒱'(φ) = V'(φ - v)` of `shiftedPotential`. -/
theorem deriv_shiftedPotential (lam v eps φ : ℝ) :
    deriv (shiftedPotential lam v eps) φ = deriv (potential lam v eps) (φ - v) := by
  unfold shiftedPotential; exact deriv_comp_sub_const (potential lam v eps) v φ

@[simp] theorem deriv_shiftedPotential_zero (lam v eps : ℝ) :
    deriv (shiftedPotential lam v eps) 0 = 0 := by
  rw [deriv_shiftedPotential, zero_sub, deriv_potential]; ring

/-- Second derivative `𝒱''(φ) = V''(φ - v)` of `shiftedPotential`. -/
theorem iteratedDeriv_two_shiftedPotential (lam v eps φ : ℝ) :
    iteratedDeriv 2 (shiftedPotential lam v eps) φ =
      iteratedDeriv 2 (potential lam v eps) (φ - v) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (shiftedPotential lam v eps) = fun y ↦ deriv (potential lam v eps) (y - v) := by
    ext y; exact deriv_shiftedPotential lam v eps y
  rw [hfun, deriv_comp_sub_const]

/-- Curvature `𝒱''(0) = m²` at the shifted perturbative vacuum `φ = 0` (`0 ≤ lam`, `v ≠ 0`). -/
theorem iteratedDeriv_two_shiftedPotential_zero {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0)
    (eps : ℝ) : iteratedDeriv 2 (shiftedPotential lam v eps) 0 = vacuumMass lam v ^ 2 := by
  rw [iteratedDeriv_two_shiftedPotential, zero_sub, iteratedDeriv_two_potential_neg_v lam hv,
    vacuumMass_sq hlam]

/-- Cubic perturbative vacuum coupling `C_3 = -m √(λ / 2) (3 + ε²) / (1 + ε²)`. -/
noncomputable def vacC3 (lam v eps : ℝ) : ℝ :=
  -vacuumMass lam v * Real.sqrt (lam / 2) * (3 + eps ^ 2) / (1 + eps ^ 2)
theorem vacC3_def (lam v eps : ℝ) : vacC3 lam v eps =
    -vacuumMass lam v * Real.sqrt (lam / 2) * (3 + eps ^ 2) / (1 + eps ^ 2) := by rfl

/-- Quartic perturbative vacuum coupling `C_4 = (λ / 4) (13 + ε²) / (1 + ε²)`. -/
noncomputable def vacC4 (lam eps : ℝ) : ℝ := lam / 4 * (13 + eps ^ 2) / (1 + eps ^ 2)
theorem vacC4_def (lam eps : ℝ) : vacC4 lam eps = lam / 4 * (13 + eps ^ 2) / (1 + eps ^ 2) := by rfl

/-- Quintic perturbative vacuum coupling `C_5 = -3 λ^{3/2} / (√2 m (1 + ε²))`. -/
noncomputable def vacC5 (lam v eps : ℝ) : ℝ :=
  -(3 * lam ^ ((3 : ℝ) / 2)) / (Real.sqrt 2 * vacuumMass lam v * (1 + eps ^ 2))
theorem vacC5_def (lam v eps : ℝ) : vacC5 lam v eps =
    -(3 * lam ^ ((3 : ℝ) / 2)) / (Real.sqrt 2 * vacuumMass lam v * (1 + eps ^ 2)) := by rfl

/-- Sextic perturbative vacuum coupling `C_6 = λ² / (2 m² (1 + ε²))`. -/
noncomputable def vacC6 (lam v eps : ℝ) : ℝ :=
  lam ^ 2 / (2 * vacuumMass lam v ^ 2 * (1 + eps ^ 2))
theorem vacC6_def (lam v eps : ℝ) :
    vacC6 lam v eps = lam ^ 2 / (2 * vacuumMass lam v ^ 2 * (1 + eps ^ 2)) := by rfl

/-- Rational form of `vacC3` for `0 ≤ lam`. -/
theorem vacC3_eq {lam : ℝ} (hlam : 0 ≤ lam) (v eps : ℝ) :
    vacC3 lam v eps = -(lam * v * (3 + eps ^ 2)) / (1 + eps ^ 2) := by
  rw [vacC3_def, vacuumMass_def]
  have hmul : Real.sqrt (2 * lam) * Real.sqrt (lam / 2) = lam := by
    rw [← Real.sqrt_mul (by positivity), show 2 * lam * (lam / 2) = lam ^ 2 by ring,
      Real.sqrt_sq hlam]
  congr 1; linear_combination -(v * (3 + eps ^ 2)) * hmul

/-- Rational form of `vacC5` for `0 < lam` and `v ≠ 0`. -/
theorem vacC5_eq {lam v : ℝ} (hlam : 0 < lam) (hv : v ≠ 0) (eps : ℝ) :
    vacC5 lam v eps = -(3 * lam) / (2 * v * (1 + eps ^ 2)) := by
  rw [vacC5_def, vacuumMass_def]
  have hrpow : lam ^ ((3 : ℝ) / 2) = lam * Real.sqrt lam := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hlam, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hden : Real.sqrt 2 * (Real.sqrt (2 * lam) * v) = 2 * Real.sqrt lam * v := by
    rw [Real.sqrt_mul (by norm_num), ← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  have : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  rw [hrpow, hden]; field_simp

/-- Rational form of `vacC6` for `0 < lam` and `v ≠ 0`. -/
theorem vacC6_eq {lam v : ℝ} (hlam : 0 < lam) (hv : v ≠ 0) (eps : ℝ) :
    vacC6 lam v eps = lam / (4 * v ^ 2 * (1 + eps ^ 2)) := by
  rw [vacC6_def, vacuumMass_sq hlam.le]
  have : lam ≠ 0 := hlam.ne'; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Exact sextic expansion of `shiftedPotential` around the `Φ = -v` vacuum (`0 < lam, v`). -/
theorem shiftedPotential_eq_poly {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (eps φ : ℝ) :
    shiftedPotential lam v eps φ =
      vacuumMass lam v ^ 2 / 2 * φ ^ 2 + vacC3 lam v eps * φ ^ 3 +
        vacC4 lam eps * φ ^ 4 + vacC5 lam v eps * φ ^ 5 + vacC6 lam v eps * φ ^ 6 := by
  rw [shiftedPotential_def, potential_def, vacuumMass_sq hlam.le, vacC3_eq hlam.le, vacC4_def,
    vacC5_eq hlam hv.ne', vacC6_eq hlam hv.ne']
  have : v ≠ 0 := hv.ne'; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Vacuum plane-wave dispersion relation `ω_p = √(m² + p²)`. -/
noncomputable def vacFreq (m p : ℝ) : ℝ := Real.sqrt (m ^ 2 + p ^ 2)
theorem vacFreq_def (m p : ℝ) : vacFreq m p = Real.sqrt (m ^ 2 + p ^ 2) := by rfl

/-- Nonnegativity of `vacFreq m p`. -/
theorem vacFreq_nonneg (m p : ℝ) : 0 ≤ vacFreq m p := by rw [vacFreq_def]; positivity

/-- Strict positivity of `vacFreq m p` when `0 < m`. -/
theorem vacFreq_pos {m : ℝ} (hm : 0 < m) (p : ℝ) : 0 < vacFreq m p := by
  rw [vacFreq_def]; positivity

/-- Dispersion square identity `ω_p² = m² + p²`. -/
theorem vacFreq_sq (m p : ℝ) : vacFreq m p ^ 2 = m ^ 2 + p ^ 2 := by
  rw [vacFreq_def, Real.sq_sqrt (by positivity)]

@[simp] theorem vacFreq_neg (m p : ℝ) : vacFreq m (-p) = vacFreq m p := by simp [vacFreq_def]

/-- Shifted classical kink background `f(x) = Φ_K(x) + v`. -/
noncomputable def shiftedKink (lam v eps x : ℝ) : ℝ := kinkProfile lam v eps x + v
theorem shiftedKink_def (lam v eps x : ℝ) :
    shiftedKink lam v eps x = kinkProfile lam v eps x + v := by rfl

/-- Explicit formula `f(x) = v (1 + χ_ε(m x))` for the shifted kink background. -/
theorem shiftedKink_eq (lam v eps x : ℝ) :
    shiftedKink lam v eps x = v * (1 + dimlessKink eps (vacuumMass lam v * x)) := by
  rw [shiftedKink_def, kinkProfile_eq_mul_dimlessKink]; ring

/-- Smoothness (`C^∞`) of `shiftedKink`. -/
theorem contDiff_shiftedKink (lam v eps : ℝ) : ContDiff ℝ ⊤ (shiftedKink lam v eps) :=
  (contDiff_kinkProfile lam v eps).add contDiff_const

/-- Cubic kink-sector interaction coupling `Γ_3(f) = C_3 + 4 C_4 f + 10 C_5 f² + 20 C_6 f³`. -/
noncomputable def kinkGamma3 (lam v eps f : ℝ) : ℝ :=
  vacC3 lam v eps + 4 * vacC4 lam eps * f + 10 * vacC5 lam v eps * f ^ 2 +
    20 * vacC6 lam v eps * f ^ 3
theorem kinkGamma3_def (lam v eps f : ℝ) : kinkGamma3 lam v eps f = vacC3 lam v eps +
    4 * vacC4 lam eps * f + 10 * vacC5 lam v eps * f ^ 2 + 20 * vacC6 lam v eps * f ^ 3 := by rfl

/-- Quartic kink-sector interaction coupling `Γ_4(f) = C_4 + 5 C_5 f + 15 C_6 f²`. -/
noncomputable def kinkGamma4 (lam v eps f : ℝ) : ℝ :=
  vacC4 lam eps + 5 * vacC5 lam v eps * f + 15 * vacC6 lam v eps * f ^ 2
theorem kinkGamma4_def (lam v eps f : ℝ) : kinkGamma4 lam v eps f =
    vacC4 lam eps + 5 * vacC5 lam v eps * f + 15 * vacC6 lam v eps * f ^ 2 := by rfl

/-- Quintic kink-sector interaction coupling `Γ_5(f) = C_5 + 6 C_6 f`. -/
noncomputable def kinkGamma5 (lam v eps f : ℝ) : ℝ := vacC5 lam v eps + 6 * vacC6 lam v eps * f
theorem kinkGamma5_def (lam v eps f : ℝ) :
    kinkGamma5 lam v eps f = vacC5 lam v eps + 6 * vacC6 lam v eps * f := by rfl

/-- Sextic kink-sector interaction coupling `Γ_6 = C_6`. -/
noncomputable def kinkGamma6 (lam v eps : ℝ) : ℝ := vacC6 lam v eps
theorem kinkGamma6_def (lam v eps : ℝ) : kinkGamma6 lam v eps = vacC6 lam v eps := by rfl

/-- Exact polynomial Taylor shift of `shiftedPotential` around any background value `f`. -/
theorem shiftedPotential_add {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (eps f φ : ℝ) :
    shiftedPotential lam v eps (f + φ) =
      shiftedPotential lam v eps f + deriv (shiftedPotential lam v eps) f * φ +
        1 / 2 * iteratedDeriv 2 (shiftedPotential lam v eps) f * φ ^ 2 +
        kinkGamma3 lam v eps f * φ ^ 3 + kinkGamma4 lam v eps f * φ ^ 4 +
        kinkGamma5 lam v eps f * φ ^ 5 + kinkGamma6 lam v eps * φ ^ 6 := by
  rw [shiftedPotential_eq_poly hlam hv eps (f + φ), shiftedPotential_eq_poly hlam hv eps f,
    deriv_shiftedPotential, iteratedDeriv_two_shiftedPotential, deriv_potential,
    iteratedDeriv_two_potential, kinkGamma3_def, kinkGamma4_def, kinkGamma5_def, kinkGamma6_def,
    vacuumMass_sq hlam.le, vacC3_eq hlam.le, vacC4_def, vacC5_eq hlam hv.ne',
    vacC6_eq hlam hv.ne']
  have : v ≠ 0 := hv.ne'; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Dimensionless localized fluctuation well
`u_ε(X) = 3 (1 - χ_ε(X)²) (1 + 2 ε² + 5 χ_ε(X)²) / (4 (1 + ε²))`. -/
noncomputable def localizedWell (eps X : ℝ) : ℝ :=
  3 * (1 - dimlessKink eps X ^ 2) * (1 + 2 * eps ^ 2 + 5 * dimlessKink eps X ^ 2) /
    (4 * (1 + eps ^ 2))
theorem localizedWell_def (eps X : ℝ) : localizedWell eps X =
    3 * (1 - dimlessKink eps X ^ 2) * (1 + 2 * eps ^ 2 + 5 * dimlessKink eps X ^ 2) /
      (4 * (1 + eps ^ 2)) := by rfl

/-- Dimensional localized fluctuation well `U_ε(x) = m² u_ε(m x)`. -/
noncomputable def dimLocalizedWell (lam v eps x : ℝ) : ℝ :=
  vacuumMass lam v ^ 2 * localizedWell eps (vacuumMass lam v * x)
theorem dimLocalizedWell_def (lam v eps x : ℝ) : dimLocalizedWell lam v eps x =
    vacuumMass lam v ^ 2 * localizedWell eps (vacuumMass lam v * x) := by rfl

/-- Dimensionless kink Hessian potential `W_ε(X) = 1 - u_ε(X)`. -/
noncomputable def hessianPotential (eps X : ℝ) : ℝ := 1 - localizedWell eps X
theorem hessianPotential_def (eps X : ℝ) : hessianPotential eps X = 1 - localizedWell eps X := by
  rfl

/-- Simplified formula `u_ε(X) = 3 (1 + 2 ε² + 5 χ_ε(X)²) / (4 (1 + ε² cosh²(X / 2)))`. -/
theorem localizedWell_eq_div_cosh (eps X : ℝ) : localizedWell eps X =
    3 * (1 + 2 * eps ^ 2 + 5 * dimlessKink eps X ^ 2) /
      (4 * (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2)) := by
  rw [localizedWell_def, one_sub_dimlessKink_sq]; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  have : (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Even parity `u_ε(-X) = u_ε(X)` of `localizedWell`. -/
theorem localizedWell_neg (eps X : ℝ) : localizedWell eps (-X) = localizedWell eps X := by
  rw [localizedWell_def, localizedWell_def, dimlessKink_neg, neg_sq]
/-- Even parity `W_ε(-X) = W_ε(X)` of `hessianPotential`. -/
theorem hessianPotential_neg (eps X : ℝ) : hessianPotential eps (-X) = hessianPotential eps X := by
  rw [hessianPotential_def, hessianPotential_def, localizedWell_neg]

/-- Smoothness (`C^∞`) of `localizedWell`. -/
theorem contDiff_localizedWell (eps : ℝ) : ContDiff ℝ ⊤ (localizedWell eps) := by
  unfold localizedWell; have hk := contDiff_dimlessKink eps; fun_prop
/-- Smoothness (`C^∞`) of `hessianPotential`. -/
theorem contDiff_hessianPotential (eps : ℝ) : ContDiff ℝ ⊤ (hessianPotential eps) :=
  contDiff_const.sub (contDiff_localizedWell eps)

/-- Strict positivity `0 < u_ε(X)` of `localizedWell`. -/
theorem localizedWell_pos (eps X : ℝ) : 0 < localizedWell eps X := by
  rw [localizedWell_eq_div_cosh]; positivity
/-- Nonnegativity `0 ≤ u_ε(X)` of `localizedWell`. -/
theorem localizedWell_nonneg (eps X : ℝ) : 0 ≤ localizedWell eps X := (localizedWell_pos eps X).le

/-- Exponential tail bound `1 - χ_ε(X)² ≤ 4 (1 + ε²) / ε² * e^{-|X|}` for `0 < eps`. -/
theorem one_sub_dimlessKink_sq_le_exp {eps : ℝ} (heps : 0 < eps) (X : ℝ) :
    1 - dimlessKink eps X ^ 2 ≤ 4 * (1 + eps ^ 2) / eps ^ 2 * Real.exp (-|X|) := by
  rw [one_sub_dimlessKink_sq]
  have hcosh : Real.exp (|X| / 2) / 2 ≤ Real.cosh (X / 2) := by
    rw [← Real.cosh_abs, abs_div, Nat.abs_ofNat, Real.cosh_eq]
    linarith [Real.exp_pos (-(|X| / 2))]
  have hsq : Real.exp |X| / 4 ≤ Real.cosh (X / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hcosh 2
    rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (|X| / 2) = |X| by ring] at h1; linarith
  have hden : eps ^ 2 * Real.exp |X| / 4 ≤ 1 + eps ^ 2 * Real.cosh (X / 2) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg eps)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_
  have : eps ≠ 0 := heps.ne'; have : Real.exp |X| ≠ 0 := Real.exp_ne_zero |X|
  field_simp

/-- Exponential decay bound `u_ε(X) ≤ 6 (3 + ε²) / ε² * e^{-|X|}` for `0 < eps`. -/
theorem localizedWell_le_exp {eps : ℝ} (heps : 0 < eps) (X : ℝ) :
    localizedWell eps X ≤ 6 * (3 + eps ^ 2) / eps ^ 2 * Real.exp (-|X|) := by
  rw [localizedWell_def]
  have hchi := (sq_lt_one_iff_abs_lt_one (a := dimlessKink eps X)).mpr (abs_dimlessKink_lt_one _ _)
  have hmid : 1 + 2 * eps ^ 2 + 5 * dimlessKink eps X ^ 2 ≤ 2 * (3 + eps ^ 2) := by linarith
  have hnum := mul_le_mul
    (mul_le_mul_of_nonneg_left (one_sub_dimlessKink_sq_le_exp heps X) (by norm_num : (0 : ℝ) ≤ 3))
    hmid (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
  have : eps ≠ 0 := heps.ne'; have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Exact kink Hessian bridge `𝒱''(f(x)) = m² - U_ε(x)` (`0 ≤ lam`, `v ≠ 0`). -/
theorem iteratedDeriv_two_shiftedPotential_shiftedKink {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0)
    (eps x : ℝ) : iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x) =
      vacuumMass lam v ^ 2 - dimLocalizedWell lam v eps x := by
  rw [iteratedDeriv_two_shiftedPotential, shiftedKink_def, add_sub_cancel_right,
    kinkProfile_eq_mul_dimlessKink, iteratedDeriv_two_potential, dimLocalizedWell_def,
    localizedWell_def, vacuumMass_sq hlam]
  have : (1 + eps ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Dimensionless Hessian factorization `𝒱''(f(x)) = m² W_ε(m x)` (`0 ≤ lam`, `v ≠ 0`). -/
theorem iteratedDeriv_two_shiftedPotential_shiftedKink_eq_mul_hessianPotential {lam v : ℝ}
    (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps x : ℝ) :
    iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x) =
      vacuumMass lam v ^ 2 * hessianPotential eps (vacuumMass lam v * x) := by
  rw [iteratedDeriv_two_shiftedPotential_shiftedKink hlam hv, dimLocalizedWell_def,
    hessianPotential_def]; ring

/-- Dimensionless kink fluctuation Schrödinger operator `𝓚_ε ψ(X) = -ψ''(X) + W_ε(X) ψ(X)`. -/
noncomputable def dimlessFluctOp (eps : ℝ) (ψ : ℝ → ℝ) (X : ℝ) : ℝ :=
  ODE.schrodingerOp (hessianPotential eps) ψ X
theorem dimlessFluctOp_def (eps : ℝ) (ψ : ℝ → ℝ) (X : ℝ) :
    dimlessFluctOp eps ψ X = ODE.schrodingerOp (hessianPotential eps) ψ X := by rfl

@[simp] theorem dimlessFluctOp_apply (eps : ℝ) (ψ : ℝ → ℝ) (X : ℝ) :
    dimlessFluctOp eps ψ X = -deriv (deriv ψ) X + hessianPotential eps X * ψ X := by rfl

/-- Dimensional kink fluctuation Schrödinger operator `𝓚̂_ε g(x) = -g''(x) + 𝒱''(f(x)) g(x)`. -/
noncomputable def fluctOp (lam v eps : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ODE.schrodingerOp
    (fun y ↦ iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps y)) g x
theorem fluctOp_def (lam v eps : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fluctOp lam v eps g x = ODE.schrodingerOp
      (fun y ↦ iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps y)) g x := by rfl

@[simp] theorem fluctOp_apply (lam v eps : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    fluctOp lam v eps g x = -deriv (deriv g) x +
      iteratedDeriv 2 (shiftedPotential lam v eps) (shiftedKink lam v eps x) * g x := by rfl

/-- Coordinate rescaling `𝓚̂_ε (x ↦ ψ(m x))(x) = m² 𝓚_ε ψ(m x)` (`0 ≤ lam`, `v ≠ 0`). -/
theorem fluctOp_comp_vacuumMass {lam v : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) (eps : ℝ)
    (ψ : ℝ → ℝ) (x : ℝ) :
    fluctOp lam v eps (fun y ↦ ψ (vacuumMass lam v * y)) x =
      vacuumMass lam v ^ 2 * dimlessFluctOp eps ψ (vacuumMass lam v * x) := by
  rw [fluctOp_apply, dimlessFluctOp_apply,
    iteratedDeriv_two_shiftedPotential_shiftedKink_eq_mul_hessianPotential hlam hv]
  have hd1 : deriv (fun y ↦ ψ (vacuumMass lam v * y)) =
      fun y ↦ vacuumMass lam v * deriv ψ (vacuumMass lam v * y) := by
    ext y; exact deriv_comp_mul_left (vacuumMass lam v) ψ y
  rw [hd1, deriv_const_mul_field, deriv_comp_mul_left]; ring

/-! ### 4. Heun Change-of-Variable Coordinates -/

/-- General-Heun spatial coordinate `z(x) = -sinh²(m x / 2) ∈ (-∞, 0]`. -/
noncomputable def heunCoord (m x : ℝ) : ℝ := -Real.sinh (m * x / 2) ^ 2
theorem heunCoord_def (m x : ℝ) : heunCoord m x = -Real.sinh (m * x / 2) ^ 2 := by rfl

@[simp] theorem heunCoord_zero (m : ℝ) : heunCoord m 0 = 0 := by simp [heunCoord_def]

/-- Evenness `z(-x) = z(x)` of `heunCoord`. -/
theorem heunCoord_neg (m x : ℝ) : heunCoord m (-x) = heunCoord m x := by
  rw [heunCoord_def, heunCoord_def, mul_neg, neg_div, Real.sinh_neg, neg_sq]

/-- Nonpositivity `heunCoord m x ≤ 0`. -/
theorem heunCoord_nonpos (m x : ℝ) : heunCoord m x ≤ 0 := by
  rw [heunCoord_def]; linarith [sq_nonneg (Real.sinh (m * x / 2))]

/-- Auxiliary denominator `D_ε(x) = 1 + ε² cosh²(m x / 2)`. -/
noncomputable def heunDenom (eps m x : ℝ) : ℝ := 1 + eps ^ 2 * Real.cosh (m * x / 2) ^ 2
theorem heunDenom_def (eps m x : ℝ) :
    heunDenom eps m x = 1 + eps ^ 2 * Real.cosh (m * x / 2) ^ 2 := by rfl

/-- Strict positivity `0 < D_ε(x)` of `heunDenom`. -/
theorem heunDenom_pos (eps m x : ℝ) : 0 < heunDenom eps m x := by rw [heunDenom_def]; positivity

/-- Fourth regular singular point `a = (1 + ε²) / ε² > 1` in the Heun `z`-plane. -/
noncomputable def heunSingularity (eps : ℝ) : ℝ := (1 + eps ^ 2) / eps ^ 2
theorem heunSingularity_def (eps : ℝ) : heunSingularity eps = (1 + eps ^ 2) / eps ^ 2 := by rfl

/-- For `eps ≠ 0`, the Heun singular point satisfies `1 < a`. -/
theorem one_lt_heunSingularity {eps : ℝ} (heps : eps ≠ 0) : 1 < heunSingularity eps := by
  rw [heunSingularity_def, lt_div_iff₀ (sq_pos_of_ne_zero heps)]; linarith

/-- Rational potential term `R(z)` in the `z`-coordinate fluctuation equation. -/
noncomputable def heunPotentialR (eps z : ℝ) : ℝ :=
  3 / 4 * ((1 + eps ^ 2) * (1 + 2 * eps ^ 2) - 2 * eps ^ 2 * (eps ^ 2 + 3) * z) /
    (1 + eps ^ 2 - eps ^ 2 * z) ^ 2
theorem heunPotentialR_def (eps z : ℝ) : heunPotentialR eps z =
    3 / 4 * ((1 + eps ^ 2) * (1 + 2 * eps ^ 2) - 2 * eps ^ 2 * (eps ^ 2 + 3) * z) /
      (1 + eps ^ 2 - eps ^ 2 * z) ^ 2 := by rfl

/-- Exact linear relation `D_ε(x) = ε² (a - z(x))` for `eps ≠ 0`. -/
theorem heunDenom_eq {eps : ℝ} (heps : eps ≠ 0) (m x : ℝ) :
    heunDenom eps m x = eps ^ 2 * (heunSingularity eps - heunCoord m x) := by
  rw [heunDenom_def, heunSingularity_def, heunCoord_def]
  field_simp; linear_combination eps ^ 2 * Real.cosh_sq_sub_sinh_sq (m * x / 2)

/-- Exact pull-back identity `u_ε(m x) = R(z(x))` matching `localizedWell` to `heunPotentialR`. -/
theorem localizedWell_eq_heunPotentialR (eps m x : ℝ) :
    localizedWell eps (m * x) = heunPotentialR eps (heunCoord m x) := by
  rw [localizedWell_eq_div_cosh, dimlessKink_sq, heunPotentialR_def, heunCoord_def]
  have hch := Real.cosh_sq_sub_sinh_sq (m * x / 2)
  have hden : 1 + eps ^ 2 - eps ^ 2 * -Real.sinh (m * x / 2) ^ 2 =
      1 + eps ^ 2 * Real.cosh (m * x / 2) ^ 2 := by linear_combination -eps ^ 2 * hch
  rw [hden]; have : (1 + eps ^ 2 * Real.cosh (m * x / 2) ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; linear_combination (1 + 2 * eps ^ 2) * eps ^ 2 * hch

end Papers.arxiv_2609_27178
