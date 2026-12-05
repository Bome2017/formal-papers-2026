module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.MaxeyRiley
public import Papers.arxiv_2607_03455.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Small-Scale Power-Law Asymptotics for Particle Structure Function Fluxes (§3.2, Appendix B)

Formalizes the small-scale power-law moment fields (`ϱ`, `⟨ω_i⟩`, `⟨ω'_i²⟩`, `⟨ω'_∥ ω'_i⟩`,
`⟨w' ω'_i⟩`, `⟨w' ω'_i²⟩`, `⟨ω'_∥ ω'_i²⟩`, `⟨w⟩`), their exact spatial derivatives via
`partialZ`, `partialR`, and `radialDiv`, the closed-form Appendix B expressions and JPDF bridges
for `ℳ_∥`, `ℳ_z`, `𝒟_i`, `ℱ_∥`, and `ℱ_z`, the main-text `O((r/z)^{2/3})` remainder bounds,
the `r / z → 0⁺` equilibrium plateaus, anisotropy distinctness, and `A₀` vs `√A₀` invariance,
all under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2607.03455v1`), §3.2 (lines 378–437):
  power-law moment closures, longitudinal and vertical `O((r/z)^{2/3})` asymptotic expansions,
  and small-scale equilibrium plateaus.
- `appendix2.tex` (lines 1–117): explicit spatial derivatives
  and closed-form expressions for `ℳ_∥`, `ℳ_z`, `𝒟_i`, `ℱ_∥`, and `ℱ_z`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open Filter Asymptotics
open scoped Topology

/-! ### Power-Law Moment Functions (`main.tex` §3.2, `appendix2.tex:8-26`) -/

/-- Power-law radial distribution density `ϱ(r, z) = R * (r / z)^(-α)` (`appendix2.tex:14`). -/
def powDensity (R α r z : ℝ) : ℝ := R * (r / z) ^ (-α)
theorem powDensity_def : powDensity = fun R α r z ↦ R * (r / z) ^ (-α) := by rfl
@[simp] theorem powDensity_apply (R α r z : ℝ) :
    powDensity R α r z = R * (r / z) ^ (-α) := by rfl

theorem powDensity_ne_zero {R α r z : ℝ} (hR : R ≠ 0) (hr : 0 < r) (hz : 0 < z) :
    powDensity R α r z ≠ 0 :=
  mul_ne_zero hR (Real.rpow_pos_of_pos (div_pos hr hz) (-α)).ne'

/-- Power-law mean relative velocity `⟨ω_i⟩ = uτ * C_i^(1/3) * (r / z)^(1/3)`. -/
def powMeanComp (uτ C r z : ℝ) : ℝ := uτ * C ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3)
theorem powMeanComp_def :
    powMeanComp = fun uτ C r z ↦ uτ * C ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3) := by rfl
@[simp] theorem powMeanComp_apply (uτ C r z : ℝ) :
    powMeanComp uτ C r z = uτ * C ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3) := by rfl

/-- Power-law second-order particle structure function `uτ² * L_i^(2/3) * (r / z)^(2/3)`. -/
def powSoSF (uτ L r z : ℝ) : ℝ := uτ ^ 2 * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3)
theorem powSoSF_def :
    powSoSF = fun uτ L r z ↦ uτ ^ 2 * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by rfl
@[simp] theorem powSoSF_apply (uτ L r z : ℝ) :
    powSoSF uτ L r z = uτ ^ 2 * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by rfl

/-- Power-law relative velocity covariance `⟨ω'_∥ ω'_i⟩ = uτ² φ (L_∥ L_i)^(1/3) (r/z)^(2/3)`. -/
def powCovPar (uτ φ Lpar Lc r z : ℝ) : ℝ :=
  uτ ^ 2 * φ * (Lpar * Lc) ^ ((1 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3)
theorem powCovPar_def : powCovPar = fun uτ φ Lpar Lc r z ↦
    uτ ^ 2 * φ * (Lpar * Lc) ^ ((1 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by rfl
@[simp] theorem powCovPar_apply (uτ φ Lpar Lc r z : ℝ) : powCovPar uτ φ Lpar Lc r z =
    uτ ^ 2 * φ * (Lpar * Lc) ^ ((1 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by rfl

theorem powCovPar_self_eq_powSoSF {uτ Lpar r z : ℝ} (hL : 0 ≤ Lpar) :
    powCovPar uτ 1 Lpar Lpar r z = powSoSF uτ Lpar r z := by
  simp only [powCovPar_apply, powSoSF_apply, mul_one]
  rw [← pow_two, ← Real.rpow_natCast Lpar 2, ← Real.rpow_mul hL]; norm_num

/-- Power-law mixed covariance `⟨w' ω'_i⟩` using the literal `A₀` form (`appendix2.tex:24`). -/
def powCovW (uτ A₀ lam L r z : ℝ) : ℝ :=
  uτ ^ 2 * (lam * A₀ * L ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3))
theorem powCovW_def : powCovW = fun uτ A₀ lam L r z ↦
    uτ ^ 2 * (lam * A₀ * L ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3)) := by rfl
@[simp] theorem powCovW_apply (uτ A₀ lam L r z : ℝ) : powCovW uτ A₀ lam L r z =
    uτ ^ 2 * (lam * A₀ * L ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3)) := by rfl

/-- Corrected mixed covariance `⟨w' ω'_i⟩` with `A₀^(1/2)` (`appendix2.tex:20-24`). -/
def powCovWCorr (uτ A₀ lam L r z : ℝ) : ℝ :=
  uτ ^ 2 * (lam * Real.sqrt A₀ * L ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3))
theorem powCovWCorr_def : powCovWCorr = fun uτ A₀ lam L r z ↦
    uτ ^ 2 * (lam * Real.sqrt A₀ * L ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3)) := by rfl
@[simp] theorem powCovWCorr_apply (uτ A₀ lam L r z : ℝ) : powCovWCorr uτ A₀ lam L r z =
    uτ ^ 2 * (lam * Real.sqrt A₀ * L ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3)) := by rfl

theorem powCovWCorr_eq_powCovW (uτ A₀ lam L r z : ℝ) :
    powCovWCorr uτ A₀ lam L r z = powCovW uτ (Real.sqrt A₀) lam L r z := by rfl

/-- Power-law third-order vertical flux `⟨w' ω'_i²⟩` (`appendix2.tex:24`, literal `A₀`). -/
def powFluxW (uτ A₀ lam L r z : ℝ) : ℝ :=
  uτ ^ 3 * (lam * A₀ * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3))
theorem powFluxW_def : powFluxW = fun uτ A₀ lam L r z ↦
    uτ ^ 3 * (lam * A₀ * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3)) := by rfl
@[simp] theorem powFluxW_apply (uτ A₀ lam L r z : ℝ) : powFluxW uτ A₀ lam L r z =
    uτ ^ 3 * (lam * A₀ * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3)) := by rfl

/-- Corrected third-order vertical flux `⟨w' ω'_i²⟩` replacing `A₀` by `A₀^(1/2)`. -/
def powFluxWCorr (uτ A₀ lam L r z : ℝ) : ℝ :=
  uτ ^ 3 * (lam * Real.sqrt A₀ * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3))
theorem powFluxWCorr_def : powFluxWCorr = fun uτ A₀ lam L r z ↦
    uτ ^ 3 * (lam * Real.sqrt A₀ * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3)) := by rfl
@[simp] theorem powFluxWCorr_apply (uτ A₀ lam L r z : ℝ) : powFluxWCorr uτ A₀ lam L r z =
    uτ ^ 3 * (lam * Real.sqrt A₀ * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3)) := by rfl

theorem powFluxWCorr_eq_powFluxW (uτ A₀ lam L r z : ℝ) :
    powFluxWCorr uτ A₀ lam L r z = powFluxW uτ (Real.sqrt A₀) lam L r z := by rfl

/-- Power-law third-order longitudinal flux `⟨ω'_∥ ω'_i²⟩` (`appendix2.tex:9`). -/
def powFluxPar (uτ ψ Lpar Lc r z : ℝ) : ℝ :=
  -(uτ ^ 3 * ψ * (Lpar * Lc ^ 2) ^ ((1 : ℝ) / 3) * (r / z))
theorem powFluxPar_def : powFluxPar = fun uτ ψ Lpar Lc r z ↦
    -(uτ ^ 3 * ψ * (Lpar * Lc ^ 2) ^ ((1 : ℝ) / 3) * (r / z)) := by rfl
@[simp] theorem powFluxPar_apply (uτ ψ Lpar Lc r z : ℝ) : powFluxPar uτ ψ Lpar Lc r z =
    -(uτ ^ 3 * ψ * (Lpar * Lc ^ 2) ^ ((1 : ℝ) / 3) * (r / z)) := by rfl

/-- Conditioned mean vertical velocity `⟨w⟩ = -β uτ Sv⁺` (`main.tex:410`, `appendix2.tex:79`). -/
def powMeanW (uτ β SvPlus : ℝ) : ℝ := -β * uτ * SvPlus
theorem powMeanW_def : powMeanW = fun uτ β SvPlus ↦ -β * uτ * SvPlus := by rfl
@[simp] theorem powMeanW_apply (uτ β SvPlus : ℝ) : powMeanW uτ β SvPlus = -β * uτ * SvPlus := by
  rfl

theorem powMeanW_settlingPlus {uτ β vg : ℝ} (hu : uτ ≠ 0) :
    powMeanW uτ β (settlingPlus vg uτ) = -β * vg := by
  rw [powMeanW_apply, settlingPlus_apply]; field_simp

/-- Grouped coupling parameter `γ_i = A₀ λ_i / L_∥^(1/3)` (`appendix2.tex:53, 61`). -/
def gammaParam (A₀ lam Lpar : ℝ) : ℝ := A₀ * lam / Lpar ^ ((1 : ℝ) / 3)
theorem gammaParam_def :
    gammaParam = fun A₀ lam Lpar ↦ A₀ * lam / Lpar ^ ((1 : ℝ) / 3) := by rfl
@[simp] theorem gammaParam_apply (A₀ lam Lpar : ℝ) :
    gammaParam A₀ lam Lpar = A₀ * lam / Lpar ^ ((1 : ℝ) / 3) := by rfl

theorem gammaParam_ne_sqrt {A₀ lam Lpar : ℝ}
    (hA₀ : 0 ≤ A₀) (hA0 : A₀ ≠ 0) (hA1 : A₀ ≠ 1) (hlam : lam ≠ 0) (hL : 0 < Lpar) :
    gammaParam A₀ lam Lpar ≠ gammaParam (Real.sqrt A₀) lam Lpar := by
  simp only [gammaParam_apply, ne_eq, div_left_inj₀ (Real.rpow_pos_of_pos hL _).ne',
    mul_left_inj' hlam]
  intro h
  have hsq : A₀ ^ 2 = A₀ := (congrArg (· ^ 2) h).trans (Real.sq_sqrt hA₀)
  rcases mul_eq_zero.mp (show A₀ * (A₀ - 1) = 0 by linarith) with rfl | h1
  exacts [hA0 rfl, hA1 (sub_eq_zero.mp h1)]

/-! ### Exact Spatial Derivatives (`appendix2.tex:37-41, 71-75, 100-104`) -/

private theorem deriv_const_mul_div_rpow_z {c p r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    deriv (fun z' ↦ c * (r / z') ^ p) z = -p * (c / z) * (r / z) ^ p := by
  have hdiv : HasDerivAt (fun z' : ℝ ↦ r / z') (-r / z ^ 2) z := by
    simpa [neg_div] using (hasDerivAt_const z r).fun_div (hasDerivAt_id z) hz.ne'
  have hpow : HasDerivAt (fun z' : ℝ ↦ c * (r / z') ^ p)
      (c * (p * (r / z) ^ (p - 1) * (-r / z ^ 2))) z := by
    simpa only [Function.comp_apply] using
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl (div_pos hr hz).ne')).comp z hdiv).const_mul c
  rw [hpow.deriv, sub_eq_add_neg, Real.rpow_add (div_pos hr hz), Real.rpow_neg_one, inv_div]
  field_simp

private theorem deriv_const_mul_div_rpow_r {c p r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    deriv (fun r' ↦ c * (r' / z) ^ p) r = p * (c / r) * (r / z) ^ p := by
  have hdiv : HasDerivAt (fun r' : ℝ ↦ r' / z) (1 / z) r := by
    simpa using (hasDerivAt_id r).div_const z
  have hpow : HasDerivAt (fun r' : ℝ ↦ c * (r' / z) ^ p)
      (c * (p * (r / z) ^ (p - 1) * (1 / z))) r := by
    simpa only [Function.comp_apply] using
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl (div_pos hr hz).ne')).comp r hdiv).const_mul c
  rw [hpow.deriv, sub_eq_add_neg, Real.rpow_add (div_pos hr hz), Real.rpow_neg_one, inv_div]
  field_simp

/-- Vertical derivative `∂_z ⟨ω_i⟩` (`appendix2.tex:37`). -/
theorem partialZ_powMeanComp {uτ C r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    partialZ (powMeanComp uτ C) r z =
      -(1 / 3 : ℝ) * (uτ / z) * C ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3) := by
  rw [partialZ_apply, powMeanComp_def, deriv_const_mul_div_rpow_z hr hz]; ring

/-- Radial derivative `∂_r ⟨ω_i⟩` (`appendix2.tex:41`). -/
theorem partialR_powMeanComp {uτ C r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    partialR (powMeanComp uτ C) r z =
      (1 / 3 : ℝ) * (uτ / r) * C ^ ((1 : ℝ) / 3) * (r / z) ^ ((1 : ℝ) / 3) := by
  rw [partialR_apply, powMeanComp_def, deriv_const_mul_div_rpow_r hr hz]; ring

/-- Vertical derivative `∂_z ⟨ω'_i²⟩` (`appendix2.tex:71`). -/
theorem partialZ_powSoSF {uτ L r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    partialZ (powSoSF uτ L) r z =
      -(2 / 3 : ℝ) * (uτ ^ 2 / z) * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by
  rw [partialZ_apply, powSoSF_def, deriv_const_mul_div_rpow_z hr hz]; ring

/-- Radial derivative `∂_r ⟨ω'_i²⟩` (`appendix2.tex:75`). -/
theorem partialR_powSoSF {uτ L r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    partialR (powSoSF uτ L) r z =
      (2 / 3 : ℝ) * (uτ ^ 2 / r) * L ^ ((2 : ℝ) / 3) * (r / z) ^ ((2 : ℝ) / 3) := by
  rw [partialR_apply, powSoSF_def, deriv_const_mul_div_rpow_r hr hz]; ring

private theorem rpow_sub_eq_neg_mul {x a b : ℝ} (hx : 0 < x) :
    x ^ (b - a) = x ^ (-a) * x ^ b := by
  rw [← Real.rpow_add hx]; ring_nf

/-- Vertical flux derivative `∂_z (ϱ ⟨w' ω'_j²⟩)` (`appendix2.tex:100`). -/
theorem partialZ_weighted_powFluxW {R α uτ A₀ lam L r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxW uτ A₀ lam L r' z') r z =
      -(2 / 3 - α) * powDensity R α r z * uτ ^ 3 * (lam * A₀ * L ^ ((2 : ℝ) / 3) / z) *
        (r / z) ^ ((2 : ℝ) / 3) := by
  let c : ℝ := R * uτ ^ 3 * (lam * A₀ * L ^ ((2 : ℝ) / 3))
  have heq : (fun z' ↦ powDensity R α r z' * powFluxW uτ A₀ lam L r z') =ᶠ[𝓝 z]
      (fun z' ↦ c * (r / z') ^ ((2 : ℝ) / 3 - α)) := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz'
    simp only [powDensity_apply, powFluxW_apply, c, rpow_sub_eq_neg_mul (div_pos hr hz')]; ring
  rw [partialZ_apply, heq.deriv_eq, deriv_const_mul_div_rpow_z hr hz,
    rpow_sub_eq_neg_mul (div_pos hr hz), powDensity_apply]
  dsimp only [c]; ring

/-- Corrected vertical flux derivative `∂_z (ϱ ⟨w' ω'_j²⟩)` with `Real.sqrt A₀`. -/
theorem partialZ_weighted_powFluxWCorr {R α uτ A₀ lam L r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxWCorr uτ A₀ lam L r' z') r z =
      -(2 / 3 - α) * powDensity R α r z * uτ ^ 3 *
        (lam * Real.sqrt A₀ * L ^ ((2 : ℝ) / 3) / z) * (r / z) ^ ((2 : ℝ) / 3) := by
  simpa only [powFluxWCorr_eq_powFluxW] using partialZ_weighted_powFluxW hr hz

/-- Radial flux divergence `r⁻¹ ∂_r (r ϱ ⟨ω'_∥ ω'_j²⟩)` (`appendix2.tex:104`). -/
theorem radialDiv_weighted_powFluxPar {R α uτ ψ Lpar Lc r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    radialDiv (fun r' z' ↦ powDensity R α r' z' * powFluxPar uτ ψ Lpar Lc r' z') r z =
      -(2 - α) * powDensity R α r z * uτ ^ 3 * (ψ * (Lpar * Lc ^ 2) ^ ((1 : ℝ) / 3) / z) := by
  let c : ℝ := -(z * R * uτ ^ 3 * ψ * (Lpar * Lc ^ 2) ^ ((1 : ℝ) / 3))
  have heq : (fun s ↦ s * (powDensity R α s z * powFluxPar uτ ψ Lpar Lc s z)) =ᶠ[𝓝 r]
      (fun s ↦ c * (s / z) ^ ((2 : ℝ) - α)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simp only [powDensity_apply, powFluxPar_apply, c]
    rw [rpow_sub_eq_neg_mul (div_pos hs hz), Real.rpow_two]; field_simp [hz.ne']
  rw [radialDiv_apply, heq.deriv_eq, deriv_const_mul_div_rpow_r hr hz,
    rpow_sub_eq_neg_mul (div_pos hr hz), Real.rpow_two, powDensity_apply]
  dsimp only [c]; field_simp [hr.ne', hz.ne']

/-! ### Closed-Form Appendix B Operators and JPDF Bridges -/

/-- Power-law longitudinal mean-gradient coupling operator `ℳ_∥` (`appendix2.tex:32`). -/
def powMeanCouplingPar (R α uτ A₀ lamPar Lpar Cpar r z : ℝ) : ℝ :=
  2 * powDensity R α r z * powCovW uτ A₀ lamPar Lpar r z * partialZ (powMeanComp uτ Cpar) r z +
    2 * powDensity R α r z * powSoSF uτ Lpar r z * partialR (powMeanComp uτ Cpar) r z
theorem powMeanCouplingPar_def : powMeanCouplingPar = fun R α uτ A₀ lamPar Lpar Cpar r z ↦
    2 * powDensity R α r z * powCovW uτ A₀ lamPar Lpar r z * partialZ (powMeanComp uτ Cpar) r z +
      2 * powDensity R α r z * powSoSF uτ Lpar r z * partialR (powMeanComp uτ Cpar) r z := by rfl
@[simp] theorem powMeanCouplingPar_apply (R α uτ A₀ lamPar Lpar Cpar r z : ℝ) :
    powMeanCouplingPar R α uτ A₀ lamPar Lpar Cpar r z =
      2 * powDensity R α r z * powCovW uτ A₀ lamPar Lpar r z *
          partialZ (powMeanComp uτ Cpar) r z +
        2 * powDensity R α r z * powSoSF uτ Lpar r z *
          partialR (powMeanComp uτ Cpar) r z := by rfl

/-- Power-law vertical mean-gradient coupling operator `ℳ_z` (`appendix2.tex:33`). -/
def powMeanCouplingVert (R α uτ A₀ lamZ φ Lpar Lz Cz r z : ℝ) : ℝ :=
  2 * powDensity R α r z * powCovW uτ A₀ lamZ Lz r z * partialZ (powMeanComp uτ Cz) r z +
    2 * powDensity R α r z * powCovPar uτ φ Lpar Lz r z * partialR (powMeanComp uτ Cz) r z
theorem powMeanCouplingVert_def : powMeanCouplingVert = fun R α uτ A₀ lamZ φ Lpar Lz Cz r z ↦
    2 * powDensity R α r z * powCovW uτ A₀ lamZ Lz r z * partialZ (powMeanComp uτ Cz) r z +
      2 * powDensity R α r z * powCovPar uτ φ Lpar Lz r z *
        partialR (powMeanComp uτ Cz) r z := by rfl
@[simp] theorem powMeanCouplingVert_apply (R α uτ A₀ lamZ φ Lpar Lz Cz r z : ℝ) :
    powMeanCouplingVert R α uτ A₀ lamZ φ Lpar Lz Cz r z =
      2 * powDensity R α r z * powCovW uτ A₀ lamZ Lz r z * partialZ (powMeanComp uτ Cz) r z +
        2 * powDensity R α r z * powCovPar uτ φ Lpar Lz r z *
          partialR (powMeanComp uτ Cz) r z := by rfl

/-- Power-law mean transport operator `𝒟_i` (`appendix2.tex:67, 79`). -/
def powTransport (R α uτ β SvPlus Li Cpar r z : ℝ) : ℝ :=
  powDensity R α r z * powMeanW uτ β SvPlus * partialZ (powSoSF uτ Li) r z +
    powDensity R α r z * powMeanComp uτ Cpar r z * partialR (powSoSF uτ Li) r z
theorem powTransport_def : powTransport = fun R α uτ β SvPlus Li Cpar r z ↦
    powDensity R α r z * powMeanW uτ β SvPlus * partialZ (powSoSF uτ Li) r z +
      powDensity R α r z * powMeanComp uτ Cpar r z * partialR (powSoSF uτ Li) r z := by rfl
@[simp] theorem powTransport_apply (R α uτ β SvPlus Li Cpar r z : ℝ) :
    powTransport R α uτ β SvPlus Li Cpar r z =
      powDensity R α r z * powMeanW uτ β SvPlus * partialZ (powSoSF uτ Li) r z +
        powDensity R α r z * powMeanComp uτ Cpar r z * partialR (powSoSF uτ Li) r z := by rfl

/-- Power-law longitudinal energy-flux divergence operator `ℱ_∥` (`appendix2.tex:90`). -/
def powFluxParOp (R α uτ A₀ lamPar Lpar r z : ℝ) : ℝ :=
  partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxW uτ A₀ lamPar Lpar r' z') r z +
    radialDiv (fun r' z' ↦ powDensity R α r' z' * powFluxPar uτ 1 Lpar Lpar r' z') r z
theorem powFluxParOp_def : powFluxParOp = fun R α uτ A₀ lamPar Lpar r z ↦
    partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxW uτ A₀ lamPar Lpar r' z') r z +
      radialDiv (fun r' z' ↦ powDensity R α r' z' * powFluxPar uτ 1 Lpar Lpar r' z') r z := by rfl
@[simp] theorem powFluxParOp_apply (R α uτ A₀ lamPar Lpar r z : ℝ) :
    powFluxParOp R α uτ A₀ lamPar Lpar r z =
      partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxW uτ A₀ lamPar Lpar r' z') r z +
        radialDiv (fun r' z' ↦ powDensity R α r' z' * powFluxPar uτ 1 Lpar Lpar r' z') r z := by
  rfl

/-- Power-law vertical energy-flux divergence operator `ℱ_z` (`appendix2.tex:91`). -/
def powFluxVertOp (R α uτ A₀ lamZ ψ Lpar Lz r z : ℝ) : ℝ :=
  partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxW uτ A₀ lamZ Lz r' z') r z +
    radialDiv (fun r' z' ↦ powDensity R α r' z' * powFluxPar uτ ψ Lpar Lz r' z') r z
theorem powFluxVertOp_def : powFluxVertOp = fun R α uτ A₀ lamZ ψ Lpar Lz r z ↦
    partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxW uτ A₀ lamZ Lz r' z') r z +
      radialDiv (fun r' z' ↦ powDensity R α r' z' * powFluxPar uτ ψ Lpar Lz r' z') r z := by rfl
@[simp] theorem powFluxVertOp_apply (R α uτ A₀ lamZ ψ Lpar Lz r z : ℝ) :
    powFluxVertOp R α uτ A₀ lamZ ψ Lpar Lz r z =
      partialZ (fun r' z' ↦ powDensity R α r' z' * powFluxW uτ A₀ lamZ Lz r' z') r z +
        radialDiv (fun r' z' ↦ powDensity R α r' z' * powFluxPar uτ ψ Lpar Lz r' z') r z := by rfl

private theorem rpow_two_thirds_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((2 : ℝ) / 3) = (x ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hx]; norm_num

private theorem rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hx]; norm_num

private theorem div_rpow_cube {u r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    u / r = (u / z) / ((r / z) ^ ((1 : ℝ) / 3)) ^ 3 := by
  rw [rpow_one_third_cube (div_pos hr hz).le]; field_simp [hr.ne', hz.ne']

/-- Closed-form expression for `ℳ_∥` (`appendix2.tex:49`). -/
theorem powMeanCouplingPar_eq {R α uτ A₀ lamPar Lpar Cpar r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) (hL : 0 < Lpar) :
    powMeanCouplingPar R α uτ A₀ lamPar Lpar Cpar r z =
      (2 / 3 : ℝ) * powDensity R α r z * uτ ^ 3 *
        (Lpar ^ ((2 : ℝ) / 3) * Cpar ^ ((1 : ℝ) / 3) / z) *
        (1 - gammaParam A₀ lamPar Lpar * (r / z) ^ ((2 : ℝ) / 3)) := by
  have hrz := div_pos hr hz
  rw [powMeanCouplingPar_apply, partialZ_powMeanComp hr hz, partialR_powMeanComp hr hz,
    powCovW_apply, powSoSF_apply, gammaParam_apply, div_rpow_cube (u := uτ) hr hz,
    rpow_two_thirds_eq hrz.le, rpow_two_thirds_eq hL.le]
  field_simp [hz.ne', (Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos hrz _).ne']; ring

/-- Closed-form expression for `ℳ_z` (`appendix2.tex:57`). -/
theorem powMeanCouplingVert_eq {R α uτ A₀ lamZ φ Lpar Lz Cz r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) (hLpar : 0 < Lpar) (hLz : 0 < Lz) (hCz : 0 ≤ Cz) :
    powMeanCouplingVert R α uτ A₀ lamZ φ Lpar Lz Cz r z =
      (2 / 3 : ℝ) * powDensity R α r z * uτ ^ 3 * ((Lpar * Lz * Cz) ^ ((1 : ℝ) / 3) / z) *
        (φ - gammaParam A₀ lamZ Lpar * (r / z) ^ ((2 : ℝ) / 3)) := by
  have hrz := div_pos hr hz
  rw [powMeanCouplingVert_apply, partialZ_powMeanComp hr hz, partialR_powMeanComp hr hz,
    powCovW_apply, powCovPar_apply, gammaParam_apply, div_rpow_cube (u := uτ) hr hz,
    Real.mul_rpow (mul_nonneg hLpar.le hLz.le) hCz, Real.mul_rpow hLpar.le hLz.le,
    rpow_two_thirds_eq hrz.le]
  field_simp [hz.ne', (Real.rpow_pos_of_pos hLpar _).ne', (Real.rpow_pos_of_pos hrz _).ne']; ring

/-- Closed-form expression for `𝒟_i` (`appendix2.tex:79, 84`). -/
theorem powTransport_eq {R α uτ β SvPlus Li Cpar r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) (hCpar : 0 < Cpar) :
    powTransport R α uτ β SvPlus Li Cpar r z =
      (2 / 3 : ℝ) * powDensity R α r z * uτ ^ 3 *
        (Li ^ ((2 : ℝ) / 3) * Cpar ^ ((1 : ℝ) / 3) / z) *
        (1 + (β * SvPlus / Cpar ^ ((1 : ℝ) / 3)) * (r / z) ^ ((2 : ℝ) / 3)) := by
  have hrz := div_pos hr hz
  rw [powTransport_apply, partialZ_powSoSF hr hz, partialR_powSoSF hr hz, powMeanW_apply,
    powMeanComp_apply, div_rpow_cube (u := uτ ^ 2) hr hz, rpow_two_thirds_eq hrz.le]
  field_simp [hz.ne', (Real.rpow_pos_of_pos hCpar _).ne']; ring

/-- Closed-form expression for `ℱ_∥` (`appendix2.tex:109`). -/
theorem powFluxParOp_eq {R α uτ A₀ lamPar Lpar r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) (hL : 0 < Lpar) :
    powFluxParOp R α uτ A₀ lamPar Lpar r z =
      -powDensity R α r z * uτ ^ 3 * (Lpar / z) *
        ((2 - α) + (2 / 3 - α) * gammaParam A₀ lamPar Lpar * (r / z) ^ ((2 : ℝ) / 3)) := by
  have hL3 : (Lpar * Lpar ^ 2) ^ ((1 : ℝ) / 3) = (Lpar ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [show Lpar * Lpar ^ 2 = Lpar ^ (3 : ℕ) by ring, ← Real.rpow_natCast Lpar 3,
      ← Real.rpow_mul hL.le]; norm_num; exact (rpow_one_third_cube hL.le).symm
  rw [powFluxParOp_apply, partialZ_weighted_powFluxW hr hz, radialDiv_weighted_powFluxPar hr hz,
    gammaParam_apply, hL3, rpow_two_thirds_eq hL.le,
    show Lpar / z = (Lpar ^ ((1 : ℝ) / 3)) ^ 3 / z by rw [rpow_one_third_cube hL.le]]
  field_simp [hz.ne', (Real.rpow_pos_of_pos hL _).ne']; ring

/-- Closed-form expression for `ℱ_z` (`appendix2.tex:110`). -/
theorem powFluxVertOp_eq {R α uτ A₀ lamZ ψ Lpar Lz r z : ℝ}
    (hr : 0 < r) (hz : 0 < z) (hLpar : 0 < Lpar) (hLz : 0 < Lz) :
    powFluxVertOp R α uτ A₀ lamZ ψ Lpar Lz r z =
      -powDensity R α r z * uτ ^ 3 * (Lpar / z) * (Lz / Lpar) ^ ((2 : ℝ) / 3) *
        ((2 - α) * ψ + (2 / 3 - α) * gammaParam A₀ lamZ Lpar * (r / z) ^ ((2 : ℝ) / 3)) := by
  have hLz2 : (Lz ^ 2) ^ ((1 : ℝ) / 3) = Lz ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast Lz 2, ← Real.rpow_mul hLz.le]; norm_num
  rw [powFluxVertOp_apply, partialZ_weighted_powFluxW hr hz, radialDiv_weighted_powFluxPar hr hz,
    gammaParam_apply, Real.mul_rpow hLpar.le (sq_nonneg Lz), hLz2,
    Real.div_rpow hLz.le hLpar.le ((2 : ℝ) / 3), rpow_two_thirds_eq hLpar.le,
    show Lpar / z = (Lpar ^ ((1 : ℝ) / 3)) ^ 3 / z by rw [rpow_one_third_cube hLpar.le]]
  field_simp [hz.ne', (Real.rpow_pos_of_pos hLpar _).ne',
    (Real.rpow_pos_of_pos hLpar ((2 : ℝ) / 3)).ne']; ring

/-- `covParComp P .par` coincides pointwise with `particleSoSF P .par`. -/
theorem covParComp_par_eq_particleSoSF (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) :
    covParComp P .par r z = particleSoSF P .par r z := by
  simp only [covParComp_apply, particleSoSF_apply, sq]

/-- Bridge from a JPDF `P` matching longitudinal power-law moments near `(r, z)` to
`meanCouplingOp P .par r z` (`appendix2.tex:32, 49`). -/
theorem meanCouplingOp_par_eq_pow
    {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {R α uτ A₀ lamPar Lpar Cpar r z : ℝ}
    (hρ : marginalDensity P r z = powDensity R α r z)
    (hW : covWComp P .par r z = powCovW uτ A₀ lamPar Lpar r z)
    (hS : particleSoSF P .par r z = powSoSF uτ Lpar r z)
    (hMz : (fun z' ↦ meanComp P .par r z') =ᶠ[𝓝 z] (fun z' ↦ powMeanComp uτ Cpar r z'))
    (hMr : (fun r' ↦ meanComp P .par r' z) =ᶠ[𝓝 r] (fun r' ↦ powMeanComp uτ Cpar r' z)) :
    meanCouplingOp P .par r z = powMeanCouplingPar R α uτ A₀ lamPar Lpar Cpar r z := by
  rw [meanCouplingOp_apply, powMeanCouplingPar_apply, covParComp_par_eq_particleSoSF,
    hρ, hW, hS, partialZ_apply, partialZ_apply, hMz.deriv_eq,
    partialR_apply, partialR_apply, hMr.deriv_eq]

/-- Bridge from a JPDF `P` matching vertical power-law moments near `(r, z)` to
`meanCouplingOp P .vert r z` (`appendix2.tex:33, 57`). -/
theorem meanCouplingOp_vert_eq_pow
    {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {R α uτ A₀ lamZ φ Lpar Lz Cz r z : ℝ}
    (hρ : marginalDensity P r z = powDensity R α r z)
    (hW : covWComp P .vert r z = powCovW uτ A₀ lamZ Lz r z)
    (hC : covParComp P .vert r z = powCovPar uτ φ Lpar Lz r z)
    (hMz : (fun z' ↦ meanComp P .vert r z') =ᶠ[𝓝 z] (fun z' ↦ powMeanComp uτ Cz r z'))
    (hMr : (fun r' ↦ meanComp P .vert r' z) =ᶠ[𝓝 r] (fun r' ↦ powMeanComp uτ Cz r' z)) :
    meanCouplingOp P .vert r z = powMeanCouplingVert R α uτ A₀ lamZ φ Lpar Lz Cz r z := by
  rw [meanCouplingOp_apply, powMeanCouplingVert_apply, hρ, hW, hC,
    partialZ_apply, partialZ_apply, hMz.deriv_eq, partialR_apply, partialR_apply, hMr.deriv_eq]

/-- Bridge from a JPDF `P` matching transport power-law moments near `(r, z)` to
`transportOp P c r z` (`appendix2.tex:67, 84`). -/
theorem transportOp_eq_pow
    {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {c : SFComp} {R α uτ β SvPlus Li Cpar r z : ℝ}
    (hρ : marginalDensity P r z = powDensity R α r z) (hw : meanW P r z = powMeanW uτ β SvPlus)
    (hω : meanComp P .par r z = powMeanComp uτ Cpar r z)
    (hSz : (fun z' ↦ particleSoSF P c r z') =ᶠ[𝓝 z] (fun z' ↦ powSoSF uτ Li r z'))
    (hSr : (fun r' ↦ particleSoSF P c r' z) =ᶠ[𝓝 r] (fun r' ↦ powSoSF uτ Li r' z)) :
    transportOp P c r z = powTransport R α uτ β SvPlus Li Cpar r z := by
  rw [transportOp_apply, powTransport_apply, hρ, hw, hω,
    partialZ_apply, partialZ_apply, hSz.deriv_eq, partialR_apply, partialR_apply, hSr.deriv_eq]

private theorem fluxOp_eq_pow_aux {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {c : SFComp}
    {R α r z : ℝ} {fw fp : ℝ → ℝ → ℝ}
    (hρz : (fun z' ↦ marginalDensity P r z') =ᶠ[𝓝 z] (fun z' ↦ powDensity R α r z'))
    (hρr : (fun r' ↦ marginalDensity P r' z) =ᶠ[𝓝 r] (fun r' ↦ powDensity R α r' z))
    (hWz : (fun z' ↦ fluxWCompSq P c r z') =ᶠ[𝓝 z] (fun z' ↦ fw r z'))
    (hPr : (fun r' ↦ fluxParCompSq P c r' z) =ᶠ[𝓝 r] (fun r' ↦ fp r' z)) :
    fluxOp P c r z =
      partialZ (fun r' z' ↦ powDensity R α r' z' * fw r' z') r z +
        radialDiv (fun r' z' ↦ powDensity R α r' z' * fp r' z') r z := by
  have h1 : (fun z' ↦ marginalDensity P r z' * fluxWCompSq P c r z') =ᶠ[𝓝 z]
      (fun z' ↦ powDensity R α r z' * fw r z') := hρz.mul hWz
  have h2 : (fun r' ↦ r' * (marginalDensity P r' z * fluxParCompSq P c r' z)) =ᶠ[𝓝 r]
      (fun r' ↦ r' * (powDensity R α r' z * fp r' z)) :=
    (EventuallyEq.refl (𝓝 r) id).mul (hρr.mul hPr)
  rw [fluxOp_apply, partialZ_apply, partialZ_apply, h1.deriv_eq,
    radialDiv_apply, radialDiv_apply, h2.deriv_eq]

/-- Bridge from a JPDF `P` matching longitudinal flux moments near `(r, z)` to
`fluxOp P .par r z` (`appendix2.tex:90, 109`). -/
theorem fluxOp_par_eq_pow
    {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {R α uτ A₀ lamPar Lpar r z : ℝ}
    (hρz : (fun z' ↦ marginalDensity P r z') =ᶠ[𝓝 z] (fun z' ↦ powDensity R α r z'))
    (hρr : (fun r' ↦ marginalDensity P r' z) =ᶠ[𝓝 r] (fun r' ↦ powDensity R α r' z))
    (hWz : (fun z' ↦ fluxWCompSq P .par r z') =ᶠ[𝓝 z] (fun z' ↦ powFluxW uτ A₀ lamPar Lpar r z'))
    (hPr : (fun r' ↦ fluxParCompSq P .par r' z) =ᶠ[𝓝 r]
      (fun r' ↦ powFluxPar uτ 1 Lpar Lpar r' z)) :
    fluxOp P .par r z = powFluxParOp R α uτ A₀ lamPar Lpar r z :=
  fluxOp_eq_pow_aux hρz hρr hWz hPr

/-- Bridge from a JPDF `P` matching vertical flux moments near `(r, z)` to
`fluxOp P .vert r z` (`appendix2.tex:91, 110`). -/
theorem fluxOp_vert_eq_pow
    {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {R α uτ A₀ lamZ ψ Lpar Lz r z : ℝ}
    (hρz : (fun z' ↦ marginalDensity P r z') =ᶠ[𝓝 z] (fun z' ↦ powDensity R α r z'))
    (hρr : (fun r' ↦ marginalDensity P r' z) =ᶠ[𝓝 r] (fun r' ↦ powDensity R α r' z))
    (hWz : (fun z' ↦ fluxWCompSq P .vert r z') =ᶠ[𝓝 z] (fun z' ↦ powFluxW uτ A₀ lamZ Lz r z'))
    (hPr : (fun r' ↦ fluxParCompSq P .vert r' z) =ᶠ[𝓝 r]
      (fun r' ↦ powFluxPar uτ ψ Lpar Lz r' z)) :
    fluxOp P .vert r z = powFluxVertOp R α uτ A₀ lamZ ψ Lpar Lz r z :=
  fluxOp_eq_pow_aux hρz hρr hWz hPr

/-! ### Main-Text §3.2 Asymptotic Expansions and Equilibrium Plateaus -/

/-- Dimensionless viscous flux-balance contribution
`-(1/2) * St⁺ * (ν / (ϱ uτ⁴)) * (𝒟_i + ℳ_i + ℱ_i)` (Eq. (11), `main.tex:192`, §3.2). -/
def viscousFluxContrib (stPlus ν ϱ uτ op : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * stPlus * (ν / (ϱ * uτ ^ 4)) * op
theorem viscousFluxContrib_def : viscousFluxContrib = fun stPlus ν ϱ uτ op ↦
    -(1 / 2 : ℝ) * stPlus * (ν / (ϱ * uτ ^ 4)) * op := by rfl
@[simp] theorem viscousFluxContrib_apply (stPlus ν ϱ uτ op : ℝ) :
    viscousFluxContrib stPlus ν ϱ uτ op = -(1 / 2 : ℝ) * stPlus * (ν / (ϱ * uτ ^ 4)) * op := by
  rfl

/-- Longitudinal viscous flux-balance contribution evaluated on the power-law closures. -/
def viscousFluxContribPar
    (R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν r z : ℝ) (β : ℝ → ℝ) : ℝ :=
  viscousFluxContrib stPlus ν (powDensity R α r z) uτ
    (powTransport R α uτ (β (r / z)) SvPlus Lpar Cpar r z +
      powMeanCouplingPar R α uτ A₀ lamPar Lpar Cpar r z +
      powFluxParOp R α uτ A₀ lamPar Lpar r z)
theorem viscousFluxContribPar_def :
    viscousFluxContribPar = fun R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν r z β ↦
      viscousFluxContrib stPlus ν (powDensity R α r z) uτ
        (powTransport R α uτ (β (r / z)) SvPlus Lpar Cpar r z +
          powMeanCouplingPar R α uτ A₀ lamPar Lpar Cpar r z +
          powFluxParOp R α uτ A₀ lamPar Lpar r z) := by rfl
@[simp] theorem viscousFluxContribPar_apply
    (R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν r z : ℝ) (β : ℝ → ℝ) :
    viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν r z β =
      viscousFluxContrib stPlus ν (powDensity R α r z) uτ
        (powTransport R α uτ (β (r / z)) SvPlus Lpar Cpar r z +
          powMeanCouplingPar R α uτ A₀ lamPar Lpar Cpar r z +
          powFluxParOp R α uτ A₀ lamPar Lpar r z) := by rfl

/-- Vertical viscous flux-balance contribution evaluated on the power-law closures. -/
def viscousFluxContribVert
    (R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν r z : ℝ) (β : ℝ → ℝ) : ℝ :=
  viscousFluxContrib stPlus ν (powDensity R α r z) uτ
    (powTransport R α uτ (β (r / z)) SvPlus Lz Cpar r z +
      powMeanCouplingVert R α uτ A₀ lamZ φ Lpar Lz Cz r z +
      powFluxVertOp R α uτ A₀ lamZ ψ Lpar Lz r z)
theorem viscousFluxContribVert_def :
    viscousFluxContribVert = fun R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν r z β ↦
      viscousFluxContrib stPlus ν (powDensity R α r z) uτ
        (powTransport R α uτ (β (r / z)) SvPlus Lz Cpar r z +
          powMeanCouplingVert R α uτ A₀ lamZ φ Lpar Lz Cz r z +
          powFluxVertOp R α uτ A₀ lamZ ψ Lpar Lz r z) := by rfl
@[simp] theorem viscousFluxContribVert_apply
    (R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν r z : ℝ) (β : ℝ → ℝ) :
    viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν r z β =
      viscousFluxContrib stPlus ν (powDensity R α r z) uτ
        (powTransport R α uτ (β (r / z)) SvPlus Lz Cpar r z +
          powMeanCouplingVert R α uτ A₀ lamZ φ Lpar Lz Cz r z +
          powFluxVertOp R α uτ A₀ lamZ ψ Lpar Lz r z) := by rfl

/-- Longitudinal small-scale equilibrium plateau (`\eqref{eqn:long flux}`, `main.tex:419`). -/
def viscousFluxPlateauPar (α Lpar Cpar stPlus zPlus : ℝ) : ℝ :=
  stPlus * Lpar / zPlus * (1 - α / 2 - (2 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3))
theorem viscousFluxPlateauPar_def : viscousFluxPlateauPar = fun α Lpar Cpar stPlus zPlus ↦
    stPlus * Lpar / zPlus * (1 - α / 2 - (2 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3)) := by rfl
@[simp] theorem viscousFluxPlateauPar_apply (α Lpar Cpar stPlus zPlus : ℝ) :
    viscousFluxPlateauPar α Lpar Cpar stPlus zPlus =
      stPlus * Lpar / zPlus * (1 - α / 2 - (2 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3)) := by rfl

/-- Vertical small-scale equilibrium plateau (`main.tex:433-436`). -/
def viscousFluxPlateauVert (α φ ψ Lpar Lz Cpar Cz stPlus zPlus : ℝ) : ℝ :=
  stPlus * Lpar / zPlus * (Lz / Lpar) ^ ((2 : ℝ) / 3) *
    ((1 - α / 2) * ψ - (φ / 3) * (Cz / Lz) ^ ((1 : ℝ) / 3) -
      (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3))
theorem viscousFluxPlateauVert_def :
    viscousFluxPlateauVert = fun α φ ψ Lpar Lz Cpar Cz stPlus zPlus ↦
      stPlus * Lpar / zPlus * (Lz / Lpar) ^ ((2 : ℝ) / 3) *
        ((1 - α / 2) * ψ - (φ / 3) * (Cz / Lz) ^ ((1 : ℝ) / 3) -
          (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3)) := by rfl
@[simp] theorem viscousFluxPlateauVert_apply (α φ ψ Lpar Lz Cpar Cz stPlus zPlus : ℝ) :
    viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus zPlus =
      stPlus * Lpar / zPlus * (Lz / Lpar) ^ ((2 : ℝ) / 3) *
        ((1 - α / 2) * ψ - (φ / 3) * (Cz / Lz) ^ ((1 : ℝ) / 3) -
          (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3)) := by rfl

/-- Exact finite-`(r / z)` decomposition of the longitudinal viscous flux balance
(`\eqref{asymptotic longitudinal}`, `main.tex:415`). -/
theorem viscousFluxContribPar_eq
    {R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν r z : ℝ}
    (hR : R ≠ 0) (hr : 0 < r) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0)
    (hLpar : 0 < Lpar) (hCpar : 0 < Cpar) (β : ℝ → ℝ) :
    viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν r z β =
      stPlus * Lpar / (z * uτ / ν) *
        (1 - α / 2 - (2 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3) +
          ((1 / 2 : ℝ) * (2 / 3 - α) * gammaParam A₀ lamPar Lpar +
            (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3) * gammaParam A₀ lamPar Lpar -
            (1 / 3 : ℝ) * (β (r / z) * SvPlus) / Lpar ^ ((1 : ℝ) / 3)) *
            (r / z) ^ ((2 : ℝ) / 3)) := by
  have hLcube : (Lpar ^ ((1 : ℝ) / 3)) ^ 3 = Lpar := rpow_one_third_cube hLpar.le
  have hLdiv : Lpar / z = (Lpar ^ ((1 : ℝ) / 3)) ^ 3 / z := by rw [hLcube]
  have hLst : stPlus * Lpar / (z * uτ / ν) =
      stPlus * (Lpar ^ ((1 : ℝ) / 3)) ^ 3 / (z * uτ / ν) := by rw [hLcube]
  rw [viscousFluxContribPar_apply, viscousFluxContrib_apply, powTransport_eq hr hz hCpar,
    powMeanCouplingPar_eq hr hz hLpar, powFluxParOp_eq hr hz hLpar,
    Real.div_rpow hCpar.le hLpar.le ((1 : ℝ) / 3), rpow_two_thirds_eq hLpar.le, hLdiv, hLst]
  field_simp [powDensity_ne_zero hR hr hz, hu.ne', hν, hz.ne',
    (Real.rpow_pos_of_pos hLpar _).ne', (Real.rpow_pos_of_pos hCpar _).ne']; ring

/-- Exact finite-`(r / z)` decomposition of the vertical viscous flux balance
(`\eqref{asymptotic vertical}`, `main.tex:428-430`). -/
theorem viscousFluxContribVert_eq
    {R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν r z : ℝ}
    (hR : R ≠ 0) (hr : 0 < r) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0)
    (hLpar : 0 < Lpar) (hLz : 0 < Lz) (hCpar : 0 < Cpar) (hCz : 0 ≤ Cz) (β : ℝ → ℝ) :
    viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν r z β =
      stPlus * Lpar / (z * uτ / ν) * (Lz / Lpar) ^ ((2 : ℝ) / 3) *
        ((1 - α / 2) * ψ - (φ / 3) * (Cz / Lz) ^ ((1 : ℝ) / 3) -
          (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3) +
          ((1 / 2 : ℝ) * (2 / 3 - α) * gammaParam A₀ lamZ Lpar +
            (1 / 3 : ℝ) * (Cz / Lz) ^ ((1 : ℝ) / 3) * gammaParam A₀ lamZ Lpar -
            (1 / 3 : ℝ) * (β (r / z) * SvPlus) / Lpar ^ ((1 : ℝ) / 3)) *
            (r / z) ^ ((2 : ℝ) / 3)) := by
  have hLcube : (Lpar ^ ((1 : ℝ) / 3)) ^ 3 = Lpar := rpow_one_third_cube hLpar.le
  have hLdiv : Lpar / z = (Lpar ^ ((1 : ℝ) / 3)) ^ 3 / z := by rw [hLcube]
  have hLst : stPlus * Lpar / (z * uτ / ν) =
      stPlus * (Lpar ^ ((1 : ℝ) / 3)) ^ 3 / (z * uτ / ν) := by rw [hLcube]
  have hprod : (Lpar * Lz * Cz) ^ ((1 : ℝ) / 3) =
      Lpar ^ ((1 : ℝ) / 3) * Lz ^ ((1 : ℝ) / 3) * Cz ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (mul_nonneg hLpar.le hLz.le) hCz, Real.mul_rpow hLpar.le hLz.le]
  rw [viscousFluxContribVert_apply, viscousFluxContrib_apply, powTransport_eq hr hz hCpar,
    powMeanCouplingVert_eq hr hz hLpar hLz hCz, powFluxVertOp_eq hr hz hLpar hLz, hprod,
    Real.div_rpow hCpar.le hLpar.le ((1 : ℝ) / 3), Real.div_rpow hCz hLz.le ((1 : ℝ) / 3),
    Real.div_rpow hLz.le hLpar.le ((2 : ℝ) / 3), rpow_two_thirds_eq hLpar.le,
    rpow_two_thirds_eq hLz.le, hLdiv, hLst]
  field_simp [powDensity_ne_zero hR hr hz, hu.ne', hν, hz.ne',
    (Real.rpow_pos_of_pos hLpar _).ne', (Real.rpow_pos_of_pos hLpar ((2 : ℝ) / 3)).ne',
    (Real.rpow_pos_of_pos hLz _).ne', (Real.rpow_pos_of_pos hCpar _).ne']; ring

private theorem isBigO_const_sub_mul_rpow (K c₀ c₁ : ℝ) {f β : ℝ → ℝ}
    (hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|))
    (heq : ∀ s : ℝ, 0 < s → f s = K * (c₀ - c₁ * β s) * s ^ ((2 : ℝ) / 3)) :
    f =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3)) := by
  obtain ⟨M, hM⟩ := hβ
  refine IsBigO.of_bound (|K| * (|c₀| + |c₁| * max M 0)) ?_
  filter_upwards [hM, self_mem_nhdsWithin] with s hsM hs0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq s hs0, abs_mul, abs_mul]
  have hMnn : |β s| ≤ max M 0 := hsM.trans (le_max_left M 0)
  have hcoeff : |c₀ - c₁ * β s| ≤ |c₀| + |c₁| * max M 0 :=
    (abs_sub c₀ (c₁ * β s)).trans (by rw [abs_mul]; gcongr)
  gcongr

private theorem isBigO_const_mul_rpow (C : ℝ) {f : ℝ → ℝ}
    (heq : ∀ s : ℝ, 0 < s → f s = C * s ^ ((2 : ℝ) / 3)) :
    f =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3)) :=
  IsBigO.of_bound |C| <| by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, heq s hs, abs_mul]

/-- `O((r / z)^{2/3})` remainder bound for the longitudinal viscous flux contribution
(`\eqref{asymptotic longitudinal}`, `main.tex:415`) whenever `β` is bounded near `0⁺`. -/
theorem viscousFluxContribPar_sub_plateau_isBigO
    {R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν z : ℝ}
    (hR : R ≠ 0) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0) (hLpar : 0 < Lpar) (hCpar : 0 < Cpar)
    {β : ℝ → ℝ} (hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|)) :
    (fun s : ℝ ↦
        viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z β -
          viscousFluxPlateauPar α Lpar Cpar stPlus (z * uτ / ν)) =O[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3)) := by
  refine isBigO_const_sub_mul_rpow (stPlus * Lpar / (z * uτ / ν))
    ((1 / 2 : ℝ) * (2 / 3 - α) * gammaParam A₀ lamPar Lpar +
      (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3) * gammaParam A₀ lamPar Lpar)
    ((1 / 3 : ℝ) * SvPlus / Lpar ^ ((1 : ℝ) / 3)) hβ fun s hs ↦ ?_
  have heq := @viscousFluxContribPar_eq R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z
    hR (mul_pos hs hz) hz hu hν hLpar hCpar β
  rw [mul_div_cancel_right₀ s hz.ne'] at heq; rw [heq, viscousFluxPlateauPar_apply]; ring

/-- `O((r / z)^{2/3})` remainder bound for the vertical viscous flux contribution
(`\eqref{asymptotic vertical}`, `main.tex:428-430`) whenever `β` is bounded near `0⁺`. -/
theorem viscousFluxContribVert_sub_plateau_isBigO
    {R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν z : ℝ}
    (hR : R ≠ 0) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0)
    (hLpar : 0 < Lpar) (hLz : 0 < Lz) (hCpar : 0 < Cpar) (hCz : 0 ≤ Cz)
    {β : ℝ → ℝ} (hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|)) :
    (fun s : ℝ ↦
        viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν (s * z) z β -
          viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus (z * uτ / ν)) =O[𝓝[>] (0 : ℝ)]
      (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3)) := by
  refine isBigO_const_sub_mul_rpow (stPlus * Lpar / (z * uτ / ν) * (Lz / Lpar) ^ ((2 : ℝ) / 3))
    ((1 / 2 : ℝ) * (2 / 3 - α) * gammaParam A₀ lamZ Lpar +
      (1 / 3 : ℝ) * (Cz / Lz) ^ ((1 : ℝ) / 3) * gammaParam A₀ lamZ Lpar)
    ((1 / 3 : ℝ) * SvPlus / Lpar ^ ((1 : ℝ) / 3)) hβ fun s hs ↦ ?_
  have heq := @viscousFluxContribVert_eq R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν
    (s * z) z hR (mul_pos hs hz) hz hu hν hLpar hLz hCpar hCz β
  rw [mul_div_cancel_right₀ s hz.ne'] at heq; rw [heq, viscousFluxPlateauVert_apply]; ring

private theorem tendsto_add_const_of_isBigO_rpow {f : ℝ → ℝ} {L : ℝ}
    (hO : (fun s ↦ f s - L) =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3))) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  have hpow : Tendsto (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3)) :=
      Real.continuous_rpow_const (by norm_num)
    simpa [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)] using
      (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  have hC0 : Tendsto (fun s : ℝ ↦ C * ‖s ^ ((2 : ℝ) / 3)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hpow.norm.const_mul C
  have hnorm := squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hC hC0
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm).add_const L

/-- Equilibrium limit as `s = r / z → 0⁺` for the longitudinal flux contribution
(`\eqref{eqn:long flux}`, `main.tex:419`). -/
theorem tendsto_viscousFluxContribPar_nhdsGT_zero
    {R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν z : ℝ}
    (hR : R ≠ 0) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0) (hLpar : 0 < Lpar) (hCpar : 0 < Cpar)
    {β : ℝ → ℝ} (hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|)) :
    Tendsto (fun s : ℝ ↦
        viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z β)
      (𝓝[>] (0 : ℝ)) (𝓝 (viscousFluxPlateauPar α Lpar Cpar stPlus (z * uτ / ν))) :=
  tendsto_add_const_of_isBigO_rpow
    (viscousFluxContribPar_sub_plateau_isBigO hR hz hu hν hLpar hCpar hβ)

/-- Equilibrium limit as `s = r / z → 0⁺` for the vertical flux contribution
(`main.tex:433-436`). -/
theorem tendsto_viscousFluxContribVert_nhdsGT_zero
    {R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν z : ℝ}
    (hR : R ≠ 0) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0)
    (hLpar : 0 < Lpar) (hLz : 0 < Lz) (hCpar : 0 < Cpar) (hCz : 0 ≤ Cz)
    {β : ℝ → ℝ} (hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|)) :
    Tendsto (fun s : ℝ ↦
        viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν (s * z) z β)
      (𝓝[>] (0 : ℝ)) (𝓝 (viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus (z * uτ / ν))) :=
  tendsto_add_const_of_isBigO_rpow
    (viscousFluxContribVert_sub_plateau_isBigO hR hz hu hν hLpar hLz hCpar hCz hβ)

/-- Distinctness of the longitudinal and vertical small-scale plateaus (`main.tex:437`). -/
theorem smallScale_plateau_ne_of_aniso
    {α φ ψ Lpar Lz Cpar Cz stPlus zPlus : ℝ}
    (hst : stPlus ≠ 0) (hLpar : Lpar ≠ 0) (hz : zPlus ≠ 0)
    (hne : 1 - α / 2 - (2 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3) ≠
      (Lz / Lpar) ^ ((2 : ℝ) / 3) * ((1 - α / 2) * ψ - (φ / 3) * (Cz / Lz) ^ ((1 : ℝ) / 3) -
        (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3))) :
    viscousFluxPlateauPar α Lpar Cpar stPlus zPlus ≠
      viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus zPlus := by
  intro heq; apply hne
  rw [viscousFluxPlateauPar_apply, viscousFluxPlateauVert_apply, mul_assoc] at heq
  exact mul_left_cancel₀ (div_ne_zero (mul_ne_zero hst hLpar) hz) heq

/-- Concrete anisotropic witness for `smallScale_plateau_ne_of_aniso` (`L_z = 1 < 8 = L_∥`). -/
theorem smallScale_plateau_ne_witness {stPlus zPlus : ℝ} (hst : stPlus ≠ 0) (hz : zPlus ≠ 0) :
    viscousFluxPlateauPar 0 8 0 stPlus zPlus ≠
      viscousFluxPlateauVert 0 0 1 8 1 0 0 stPlus zPlus := by
  refine smallScale_plateau_ne_of_aniso hst (by norm_num) hz ?_
  have hlt : ((1 : ℝ) / 8) ^ ((2 : ℝ) / 3) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_div, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0), mul_zero, sub_zero,
    mul_one]; linarith

/-- `A₀` vs `√A₀` invariance for the longitudinal asymptotic expansion (`appendix2.tex:24`):
both closures share the `O(1)` equilibrium limit while differing purely at `O((r / z)^{2/3})`. -/
theorem viscousFluxContribPar_sqrt_invariance
    {R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν z : ℝ}
    (hR : R ≠ 0) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0) (hLpar : 0 < Lpar) (hCpar : 0 < Cpar)
    {β : ℝ → ℝ} (hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|)) :
    Tendsto (fun s : ℝ ↦ viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν
        (s * z) z β) (𝓝[>] (0 : ℝ))
        (𝓝 (viscousFluxPlateauPar α Lpar Cpar stPlus (z * uτ / ν))) ∧
      Tendsto (fun s : ℝ ↦ viscousFluxContribPar R α uτ (Real.sqrt A₀) lamPar Lpar Cpar SvPlus
          stPlus ν (s * z) z β) (𝓝[>] (0 : ℝ))
        (𝓝 (viscousFluxPlateauPar α Lpar Cpar stPlus (z * uτ / ν))) ∧
      (∀ s : ℝ, 0 < s →
        viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z β -
          viscousFluxContribPar R α uτ (Real.sqrt A₀) lamPar Lpar Cpar SvPlus stPlus ν
            (s * z) z β = stPlus * Lpar / (z * uτ / ν) * (((1 / 2 : ℝ) * (2 / 3 - α) +
            (1 / 3 : ℝ) * (Cpar / Lpar) ^ ((1 : ℝ) / 3)) *
          (gammaParam A₀ lamPar Lpar - gammaParam (Real.sqrt A₀) lamPar Lpar)) *
          s ^ ((2 : ℝ) / 3)) ∧
      ((fun s : ℝ ↦ viscousFluxContribPar R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z β -
          viscousFluxContribPar R α uτ (Real.sqrt A₀) lamPar Lpar Cpar SvPlus stPlus ν
            (s * z) z β) =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3))) := by
  refine ⟨tendsto_viscousFluxContribPar_nhdsGT_zero hR hz hu hν hLpar hCpar hβ,
    tendsto_viscousFluxContribPar_nhdsGT_zero hR hz hu hν hLpar hCpar hβ,
    (fun h ↦ ⟨h, isBigO_const_mul_rpow _ h⟩) fun s hs ↦ ?_⟩
  have he1 := @viscousFluxContribPar_eq R α uτ A₀ lamPar Lpar Cpar SvPlus stPlus ν (s * z) z
    hR (mul_pos hs hz) hz hu hν hLpar hCpar β
  have he2 := @viscousFluxContribPar_eq R α uτ (Real.sqrt A₀) lamPar Lpar Cpar SvPlus stPlus ν
    (s * z) z hR (mul_pos hs hz) hz hu hν hLpar hCpar β
  rw [mul_div_cancel_right₀ s hz.ne'] at he1 he2; rw [he1, he2]; ring

/-- `A₀` vs `√A₀` invariance for the vertical asymptotic expansion (`appendix2.tex:24`):
both closures share the `O(1)` equilibrium limit while differing purely at `O((r / z)^{2/3})`. -/
theorem viscousFluxContribVert_sqrt_invariance
    {R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν z : ℝ}
    (hR : R ≠ 0) (hz : 0 < z) (hu : 0 < uτ) (hν : ν ≠ 0)
    (hLpar : 0 < Lpar) (hLz : 0 < Lz) (hCpar : 0 < Cpar) (hCz : 0 ≤ Cz)
    {β : ℝ → ℝ} (hβ : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun s ↦ |β s|)) :
    Tendsto (fun s : ℝ ↦ viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus
        ν (s * z) z β) (𝓝[>] (0 : ℝ))
        (𝓝 (viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus (z * uτ / ν))) ∧
      Tendsto (fun s : ℝ ↦ viscousFluxContribVert R α uτ (Real.sqrt A₀) lamZ φ ψ Lpar Lz Cpar Cz
          SvPlus stPlus ν (s * z) z β) (𝓝[>] (0 : ℝ))
        (𝓝 (viscousFluxPlateauVert α φ ψ Lpar Lz Cpar Cz stPlus (z * uτ / ν))) ∧
      (∀ s : ℝ, 0 < s →
        viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν (s * z) z β -
          viscousFluxContribVert R α uτ (Real.sqrt A₀) lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν
            (s * z) z β = stPlus * Lpar / (z * uτ / ν) * (Lz / Lpar) ^ ((2 : ℝ) / 3) *
          (((1 / 2 : ℝ) * (2 / 3 - α) + (1 / 3 : ℝ) * (Cz / Lz) ^ ((1 : ℝ) / 3)) *
            (gammaParam A₀ lamZ Lpar - gammaParam (Real.sqrt A₀) lamZ Lpar)) *
          s ^ ((2 : ℝ) / 3)) ∧
      ((fun s : ℝ ↦ viscousFluxContribVert R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν
          (s * z) z β - viscousFluxContribVert R α uτ (Real.sqrt A₀) lamZ φ ψ Lpar Lz Cpar Cz
          SvPlus stPlus ν (s * z) z β) =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ ((2 : ℝ) / 3))) := by
  refine ⟨tendsto_viscousFluxContribVert_nhdsGT_zero hR hz hu hν hLpar hLz hCpar hCz hβ,
    tendsto_viscousFluxContribVert_nhdsGT_zero hR hz hu hν hLpar hLz hCpar hCz hβ,
    (fun h ↦ ⟨h, isBigO_const_mul_rpow _ h⟩) fun s hs ↦ ?_⟩
  have he1 := @viscousFluxContribVert_eq R α uτ A₀ lamZ φ ψ Lpar Lz Cpar Cz SvPlus stPlus ν
    (s * z) z hR (mul_pos hs hz) hz hu hν hLpar hLz hCpar hCz β
  have he2 := @viscousFluxContribVert_eq R α uτ (Real.sqrt A₀) lamZ φ ψ Lpar Lz Cpar Cz SvPlus
    stPlus ν (s * z) z hR (mul_pos hs hz) hz hu hν hLpar hLz hCpar hCz β
  rw [mul_div_cancel_right₀ s hz.ne'] at he1 he2; rw [he1, he2]; ring

end Papers.arxiv_2607_03455

end
end
