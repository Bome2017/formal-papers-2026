module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Hardy Criticality in
   Axisymmetric Swirl", arXiv:2605.01875, https://arxiv.org/abs/2605.01875. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_01875.Defs
public import Papers.arxiv_2605_01875.SwirlSpectrum
public import Papers.arxiv_2605_01875.VorticitySpectrum

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2605_01875.DiffusionIdentity
import Papers.arxiv_2605_01875.HardyInequality
import Papers.arxiv_2605_01875.WeightedCalculus

/-!
# Intrinsic Characterization of the Five-Dimensional Weight and Three-Regime Summary

Intrinsic characterization of the five-dimensional power weight $d\mu_3 = r^3\,dr\,dz$ on the open
meridional half-plane $(0, \infty) \times \mathbb{R}$, together with the three-regime
classification for power-weighted $F^p$ energies across $\alpha \ge 3$ and $p > 1$, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_01875.IsConservativeSwirlEqAt`,
  `Papers.arxiv_2605_01875.IsConservativeSwirlWeight`,
  `Papers.arxiv_2605_01875.swirlEq_weightedDiv_eq`,
  `Papers.arxiv_2605_01875.isConservativeSwirlEqAt_three`,
  `Papers.arxiv_2605_01875.isConservativeSwirlEqAt_iff_eq_three`,
  `Papers.arxiv_2605_01875.conservative_swirlEq_forall_iff_eq_three`:
  weighted-divergence identity for the swirl-rate equation and uniqueness of $\alpha = 3$ for
  conservative transport with respect to $d\mu_\alpha$.
* `Papers.arxiv_2605_01875.besselLaplacian5_radial_divergence_form`,
  `Papers.arxiv_2605_01875.IsBessel5FormallySelfAdjoint`,
  `Papers.arxiv_2605_01875.isBessel5FormallySelfAdjoint_iff_eq_three`:
  radial divergence form of $\Delta_5$ and characterization of formal self-adjointness of
  $\Delta_5$ in $L^2(d\mu_\alpha)$ by $\alpha = 3$.
* `Papers.arxiv_2605_01875.integral_meridionalMeasure_zero`,
  `Papers.arxiv_2605_01875.HasFlatVorticitySourcePairing`,
  `Papers.arxiv_2605_01875.hasFlatVorticitySourcePairing_iff_eq_three`:
  flat (weightless) vorticity-ratio source pairing characterization by $\alpha = 3$.
* `Papers.arxiv_2605_01875.five_dim_weight_characterization`:
  combined characterization of $\alpha = 3$ by the three intrinsic structural properties and
  unique optimality of the compression-to-coercivity ratios and form-bound thresholds for both the
  $G^2$ and $F^p$ families.
* `Papers.arxiv_2605_01875.diffusionForm_exists_pos`,
  `Papers.arxiv_2605_01875.swirlEnergy_critical_eq_circulation_energy`,
  `Papers.arxiv_2605_01875.power_weight_three_regimes`:
  sign indefiniteness above the Hardy threshold, identification of the critical endpoint energy
  with the circulation $L^p$ energy, and the three-regime classification for $\alpha \ge 3$ and
  $p > 1$.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  * Section 7, Theorem 7.1:
    * Property (i): `IsConservativeSwirlEqAt`, `IsConservativeSwirlWeight`,
      `swirlEq_weightedDiv_eq`, `isConservativeSwirlEqAt_three`,
      `isConservativeSwirlEqAt_iff_eq_three`, `conservative_swirlEq_forall_iff_eq_three`.
    * Property (ii): `besselLaplacian5_radial_divergence_form`,
      `IsBessel5FormallySelfAdjoint`, `isBessel5FormallySelfAdjoint_iff_eq_three`.
    * Property (iii): `integral_meridionalMeasure_zero`, `HasFlatVorticitySourcePairing`,
      `hasFlatVorticitySourcePairing_iff_eq_three`.
    * Combined theorem and optimality over $[3, 5)$ and $[3, 2p + 1)$:
      `five_dim_weight_characterization`.
  * Section 8 (three-regime phase diagram summary and endpoint circulation-energy
    identification): `diffusionForm_exists_pos`, `swirlEnergy_critical_eq_circulation_energy`,
    `power_weight_three_regimes`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2605_01875

/-! ### 1. Conservative swirl-rate equation with respect to `meridionalMeasure α` -/

/-- Pointwise conservative form of the swirl-rate equation with respect to the power-weighted
measure $d\mu_\alpha = r^\alpha\,dr\,dz$:
$F_t + \mathrm{div}_{\mu_\alpha}(b F) = \nu \Delta_5 F$ at $(t_0, q)$. -/
def IsConservativeSwirlEqAt (α ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (q : ℝ × ℝ) : Prop :=
  deriv (fun t ↦ F t q) t₀ +
      weightedDiv α (fun x ↦ uR x * F t₀ x) (fun x ↦ uZ x * F t₀ x) q =
    ν * besselLaplacian5 (F t₀) q

@[simp, grind =]
lemma isConservativeSwirlEqAt_iff (α ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (q : ℝ × ℝ) :
    IsConservativeSwirlEqAt α ν uR uZ F t₀ q ↔
      deriv (fun t ↦ F t q) t₀ +
          weightedDiv α (fun x ↦ uR x * F t₀ x) (fun x ↦ uZ x * F t₀ x) q =
        ν * besselLaplacian5 (F t₀) q :=
  Iff.rfl

/-- Universal conservation of the swirl-rate equation with respect to $d\mu_\alpha$: every
pointwise differentiable divergence-free solution of the swirl-rate equation satisfies
$F_t + \mathrm{div}_{\mu_\alpha}(b F) = \nu \Delta_5 F$. -/
def IsConservativeSwirlWeight (α : ℝ) : Prop :=
  ∀ (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t₀ : ℝ) (q : ℝ × ℝ),
    q ∈ meridionalHalfPlane →
    DifferentiableAt ℝ uR q →
    DifferentiableAt ℝ uZ q →
    DifferentiableAt ℝ (F t₀) q →
    IsAxisymmetricDivergenceFreeAt uR uZ q →
    SatisfiesSwirlEqAt ν uR uZ F t₀ q →
    IsConservativeSwirlEqAt α ν uR uZ F t₀ q

@[simp, grind =]
lemma isConservativeSwirlWeight_iff (α : ℝ) :
    IsConservativeSwirlWeight α ↔
      ∀ (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t₀ : ℝ) (q : ℝ × ℝ),
        q ∈ meridionalHalfPlane →
        DifferentiableAt ℝ uR q →
        DifferentiableAt ℝ uZ q →
        DifferentiableAt ℝ (F t₀) q →
        IsAxisymmetricDivergenceFreeAt uR uZ q →
        SatisfiesSwirlEqAt ν uR uZ F t₀ q →
        IsConservativeSwirlEqAt α ν uR uZ F t₀ q :=
  Iff.rfl

/-- Exact weighted-divergence identity for the axisymmetric swirl-rate equation:
$F_t + \mathrm{div}_{\mu_\alpha}(b F) = \nu \Delta_5 F + (\alpha - 3) U F$ at any point of the
open meridional half-plane where the velocity field is axisymmetric divergence-free. -/
theorem swirlEq_weightedDiv_eq {α ν : ℝ} {uR uZ : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ}
    {t₀ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane)
    (huR : DifferentiableAt ℝ uR q)
    (huZ : DifferentiableAt ℝ uZ q)
    (hF : DifferentiableAt ℝ (F t₀) q)
    (hdiv : IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hswirl : SatisfiesSwirlEqAt ν uR uZ F t₀ q) :
    deriv (fun t ↦ F t q) t₀ +
        weightedDiv α (fun x ↦ uR x * F t₀ x) (fun x ↦ uZ x * F t₀ x) q =
      ν * besselLaplacian5 (F t₀) q + (α - 3) * radialStrain uR q * F t₀ q := by
  have hwd := weightedDiv_mul_scalar (α := α) hq huR huZ hF hdiv
  have hsw := (satisfiesSwirlEqAt_iff ν uR uZ F t₀ q).mp hswirl
  linarith

/-- At $\alpha = 3$, every pointwise differentiable divergence-free solution of the swirl-rate
equation is conservative with respect to $d\mu_3 = r^3\,dr\,dz$. -/
theorem isConservativeSwirlEqAt_three {ν : ℝ} {uR uZ : ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ}
    {t₀ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane)
    (huR : DifferentiableAt ℝ uR q)
    (huZ : DifferentiableAt ℝ uZ q)
    (hF : DifferentiableAt ℝ (F t₀) q)
    (hdiv : IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hswirl : SatisfiesSwirlEqAt ν uR uZ F t₀ q) :
    IsConservativeSwirlEqAt 3 ν uR uZ F t₀ q := by
  rw [isConservativeSwirlEqAt_iff]
  have hid := swirlEq_weightedDiv_eq (α := 3) hq huR huZ hF hdiv hswirl
  linarith

/-- Pointwise characterization of conservative swirl transport: wherever $U F \ne 0$, the
swirl-rate equation takes conservative form with respect to $d\mu_\alpha$ if and only if
$\alpha = 3$. -/
theorem isConservativeSwirlEqAt_iff_eq_three {α ν : ℝ} {uR uZ : ℝ × ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {t₀ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane)
    (huR : DifferentiableAt ℝ uR q)
    (huZ : DifferentiableAt ℝ uZ q)
    (hF : DifferentiableAt ℝ (F t₀) q)
    (hdiv : IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hswirl : SatisfiesSwirlEqAt ν uR uZ F t₀ q)
    (hne : radialStrain uR q * F t₀ q ≠ 0) :
    IsConservativeSwirlEqAt α ν uR uZ F t₀ q ↔ α = 3 := by
  rw [isConservativeSwirlEqAt_iff]
  have hid := swirlEq_weightedDiv_eq (α := α) hq huR huZ hF hdiv hswirl
  constructor
  · intro hcons
    have hprod : (α - 3) * (radialStrain uR q * F t₀ q) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)
  · rintro rfl
    linarith

/-- Universal characterization of conservative swirl transport: the swirl-rate equation is
conservative with respect to $d\mu_\alpha$ for every smooth axisymmetric divergence-free solution
if and only if $\alpha = 3$. -/
theorem conservative_swirlEq_forall_iff_eq_three (α : ℝ) :
    (∀ (ν : ℝ) (uR uZ : ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (t₀ : ℝ) (q : ℝ × ℝ),
      q ∈ meridionalHalfPlane →
      DifferentiableAt ℝ uR q →
      DifferentiableAt ℝ uZ q →
      DifferentiableAt ℝ (F t₀) q →
      IsAxisymmetricDivergenceFreeAt uR uZ q →
      SatisfiesSwirlEqAt ν uR uZ F t₀ q →
      IsConservativeSwirlEqAt α ν uR uZ F t₀ q) ↔ α = 3 := by
  constructor
  · intro hall
    let uR : ℝ × ℝ → ℝ := fun p ↦ p.1
    let uZ : ℝ × ℝ → ℝ := fun p ↦ -2 * p.2
    let F : ℝ → ℝ × ℝ → ℝ := fun t _ ↦ 1 - 2 * t
    let q : ℝ × ℝ := (1, 0)
    have hq : q ∈ meridionalHalfPlane := (mem_meridionalHalfPlane_iff q).mpr zero_lt_one
    have huR : DifferentiableAt ℝ uR q := differentiableAt_fst
    have huZ : DifferentiableAt ℝ uZ q := differentiableAt_snd.const_mul (-2)
    have hF : DifferentiableAt ℝ (F 0) q := differentiableAt_const _
    have hpr_uR : partialRho uR q = 1 := by
      rw [partialRho_def]
      exact (hasDerivAt_id (1 : ℝ)).deriv
    have hpz_uZ : partialZ uZ q = -2 := by
      rw [partialZ_def]
      have hd : HasDerivAt (fun z : ℝ ↦ -2 * z) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      exact hd.deriv
    have hdiv : IsAxisymmetricDivergenceFreeAt uR uZ q := by
      rw [isAxisymmetricDivergenceFreeAt_iff, hpr_uR, hpz_uZ]
      change (1 : ℝ) + (1 : ℝ) / 1 + (-2 : ℝ) = 0
      norm_num
    have hdt : deriv (fun t : ℝ ↦ F t q) 0 = -2 := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub 1
      exact hd.deriv
    have hpr_F : partialRho (F 0) q = 0 := by
      rw [partialRho_def]
      exact deriv_const _ _
    have hpz_F : partialZ (F 0) q = 0 := by
      rw [partialZ_def]
      exact deriv_const _ _
    have hswirl : SatisfiesSwirlEqAt 0 uR uZ F 0 q := by
      rw [satisfiesSwirlEqAt_iff, hdt, hpr_F, hpz_F, radialStrain_apply]
      change -2 + 1 * 0 + (-2 * 0) * 0 = 0 * besselLaplacian5 (F 0) q - 2 * (1 / 1) * (1 - 2 * 0)
      norm_num
    have hne : radialStrain uR q * F 0 q ≠ 0 := by
      rw [radialStrain_apply]
      change (1 : ℝ) / 1 * (1 - 2 * 0) ≠ 0
      norm_num
    exact (isConservativeSwirlEqAt_iff_eq_three hq huR huZ hF hdiv hswirl hne).mp
      (hall 0 uR uZ F 0 q hq huR huZ hF hdiv hswirl)
  · rintro rfl _ _ _ _ _ _ hq huR huZ hF hdiv hswirl
    exact isConservativeSwirlEqAt_three hq huR huZ hF hdiv hswirl

/-- Equivalent predicate form of `conservative_swirlEq_forall_iff_eq_three`. -/
theorem isConservativeSwirlWeight_iff_eq_three (α : ℝ) :
    IsConservativeSwirlWeight α ↔ α = 3 :=
  conservative_swirlEq_forall_iff_eq_three α

/-! ### 2. Formal self-adjointness of $\Delta_5$ in $L^2(d\mu_\alpha)$ -/

/-- Radial divergence form of the five-dimensional Bessel Laplacian:
$\partial_{rr} f + \frac{3}{r} \partial_r f = r^{-3} \partial_r(r^3 \partial_r f)$ on
$(0, \infty) \times \mathbb{R}$. -/
theorem besselLaplacian5_radial_divergence_form {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hq : q ∈ meridionalHalfPlane) (hf : ContDiffAt ℝ 2 f q) :
    partialRho (partialRho f) q + (3 / q.1) * partialRho f q =
      q.1 ^ (-3 : ℝ) * partialRho (fun x ↦ x.1 ^ 3 * partialRho f x) q := by
  have hr : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
  have hfr : DifferentiableAt ℝ (partialRho f) q :=
    (contDiffAt_partialRho hf (by norm_num)).differentiableAt one_ne_zero
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ 3 * partialRho f (r, q.2))
      (3 * q.1 ^ 2 * partialRho f q + q.1 ^ 3 * partialRho (partialRho f) q) q.1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * q.1 ^ 2) q.1 := by
      simpa using hasDerivAt_pow 3 q.1
    have h2 : HasDerivAt (fun r : ℝ ↦ partialRho f (r, q.2))
        (partialRho (partialRho f) q) q.1 := hasDerivAt_partialRho_slice hfr
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.fun_mul h2
  have hpr : partialRho (fun x ↦ x.1 ^ 3 * partialRho f x) q =
      3 * q.1 ^ 2 * partialRho f q + q.1 ^ 3 * partialRho (partialRho f) q := by
    rw [partialRho_def]
    exact hd.deriv
  have hrneg : q.1 ^ (-3 : ℝ) = (q.1 ^ 3)⁻¹ := by
    rw [Real.rpow_neg hr.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpr, hrneg]
  field_simp [hr.ne']
  ring

/-- Formal self-adjointness of the five-dimensional Bessel Laplacian $\Delta_5$ in
$L^2(d\mu_\alpha)$ tested on smooth compactly supported meridional functions. -/
def IsBessel5FormallySelfAdjoint (α : ℝ) : Prop :=
  ∀ f g : ℝ × ℝ → ℝ, IsSmoothCompactMeridional f → IsSmoothCompactMeridional g →
    ∫ q, f q * besselLaplacian5 g q ∂(meridionalMeasure α) =
      ∫ q, besselLaplacian5 f q * g q ∂(meridionalMeasure α)

@[simp, grind =]
lemma isBessel5FormallySelfAdjoint_iff (α : ℝ) :
    IsBessel5FormallySelfAdjoint α ↔
      ∀ f g : ℝ × ℝ → ℝ, IsSmoothCompactMeridional f → IsSmoothCompactMeridional g →
        ∫ q, f q * besselLaplacian5 g q ∂(meridionalMeasure α) =
          ∫ q, besselLaplacian5 f q * g q ∂(meridionalMeasure α) :=
  Iff.rfl

/-- Characterization of formal self-adjointness: $\Delta_5$ is formally self-adjoint in
$L^2(d\mu_\alpha)$ on $C_c^\infty((0, \infty) \times \mathbb{R})$ if and only if $\alpha = 3$. -/
theorem isBessel5FormallySelfAdjoint_iff_eq_three (α : ℝ) :
    IsBessel5FormallySelfAdjoint α ↔ α = 3 := by
  constructor
  · intro hsa
    let φ : ℝ × ℝ → ℝ := hardyNearExtremizer (α - 1) 4 1
    let g : ℝ × ℝ → ℝ := fun q ↦ q.1 * φ q
    have hφ : IsSmoothCompactMeridional φ :=
      isSmoothCompactMeridional_hardyNearExtremizer le_rfl zero_lt_one
    have hg : IsSmoothCompactMeridional g := by
      rw [isSmoothCompactMeridional_iff]
      refine ⟨contDiff_fst.mul hφ.contDiff, hφ.hasCompactSupport.mul_left, ?_⟩
      exact Subset.trans (tsupport_mul_subset_right (f := Prod.fst) (g := φ)) hφ.tsupport_subset
    have hskew := besselLaplacian5_skew_pairing (α := α) hφ hg
    have heq := hsa φ g hφ hg
    have hzero : (3 - α) * ∫ q, (φ q * partialRho g q - partialRho φ q * g q)
        ∂(meridionalMeasure (α - 1)) = 0 := by linarith
    have hpr_g : ∀ q : ℝ × ℝ, partialRho g q = φ q + q.1 * partialRho φ q := fun q ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ r * φ (r, q.2)) (1 * φ q + q.1 * partialRho φ q) q.1 :=
        (hasDerivAt_id q.1).fun_mul
          (hasDerivAt_partialRho_slice (hφ.contDiff.differentiable (by simp) q))
      rw [partialRho_def]
      simpa [g] using hd.deriv
    have hwronsk : ∫ q, (φ q * partialRho g q - partialRho φ q * g q)
        ∂(meridionalMeasure (α - 1)) =
        ∫ q, φ q ^ 2 ∂(meridionalMeasure (α - 1)) := by
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      dsimp only [g]
      rw [hpr_g q]
      ring
    have hpos : 0 < ∫ q, φ q ^ 2 ∂(meridionalMeasure (α - 1)) := by
      rw [integral_hardyNearExtremizer_sq (α - 1) (α - 1) 4 zero_lt_one, one_mul]
      exact mul_pos (radialHardyExtremizer_weightedL2_pos (α - 1) le_rfl)
        axialPlateau_sq_integral_pos
    rw [hwronsk] at hzero
    have h3α : 3 - α = 0 := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
    linarith
  · rintro rfl f g hf hg
    have hskew := besselLaplacian5_skew_pairing (α := 3) hf hg
    linarith

/-! ### 3. Flat (weightless) vorticity-ratio source pairing -/

/-- At exponent $\alpha = 0$, integration against `meridionalMeasure 0` reduces to unweighted
Lebesgue integration on $(0, \infty) \times \mathbb{R}$. -/
theorem integral_meridionalMeasure_zero (h : ℝ × ℝ → ℝ) :
    ∫ q, h q ∂(meridionalMeasure 0) = ∫ q in meridionalHalfPlane, h q := by
  simp [integral_meridionalMeasure_eq]

/-- Flat (weightless) vorticity-ratio source pairing property for exponent $\alpha$:
$\int G\,\partial_z(F^2)\,d\mu_\alpha = 2 \int \Gamma W G\,dr\,dz$ for all smooth compactly
supported meridional fields $F, G$. -/
def HasFlatVorticitySourcePairing (α : ℝ) : Prop :=
  ∀ F G : ℝ × ℝ → ℝ, IsSmoothCompactMeridional F → IsSmoothCompactMeridional G →
    ∫ q, G q * partialZ (fun x ↦ F x ^ 2) q ∂(meridionalMeasure α) =
      2 * ∫ q, swirlCirculation F q * axialCircDeriv (swirlCirculation F) q * G q
        ∂(meridionalMeasure 0)

@[simp, grind =]
lemma hasFlatVorticitySourcePairing_iff (α : ℝ) :
    HasFlatVorticitySourcePairing α ↔
      ∀ F G : ℝ × ℝ → ℝ, IsSmoothCompactMeridional F → IsSmoothCompactMeridional G →
        ∫ q, G q * partialZ (fun x ↦ F x ^ 2) q ∂(meridionalMeasure α) =
          2 * ∫ q, swirlCirculation F q * axialCircDeriv (swirlCirculation F) q * G q
            ∂(meridionalMeasure 0) :=
  Iff.rfl

private lemma axialPlateau_sq_deriv_sq_integrable :
    Integrable (fun z : ℝ ↦ deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2) := by
  have hcd : ContDiff ℝ ∞ (fun y : ℝ ↦ axialPlateau y ^ 2) := contDiff_axialPlateau.pow 2
  have hcont : Continuous (fun z : ℝ ↦ deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2) :=
    (hcd.continuous_deriv (by simp)).pow 2
  have hsupp : HasCompactSupport (fun z : ℝ ↦ deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-3 : ℝ)) (b := 3)) fun z hz ↦ ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    have hev : (fun y : ℝ ↦ axialPlateau y ^ 2) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      rcases hz with h | h
      · filter_upwards [Iio_mem_nhds h] with w hw
        rw [axialPlateau_eq_zero (le_abs.mpr (Or.inr (by linarith [hw.out])))]
        norm_num
      · filter_upwards [Ioi_mem_nhds h] with w hw
        rw [axialPlateau_eq_zero (le_abs.mpr (Or.inl (by linarith [hw.out])))]
        norm_num
    simp [hev.deriv_eq]
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma axialPlateau_sq_deriv_sq_integral_pos :
    0 < ∫ z : ℝ, deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2 := by
  have hcd : ContDiff ℝ ∞ (fun y : ℝ ↦ axialPlateau y ^ 2) := contDiff_axialPlateau.pow 2
  have hcont : Continuous (deriv (fun y : ℝ ↦ axialPlateau y ^ 2)) :=
    hcd.continuous_deriv (by simp)
  have hint1 : IntervalIntegrable (deriv (fun y : ℝ ↦ axialPlateau y ^ 2)) volume (0 : ℝ) 2 :=
    hcont.intervalIntegrable 0 2
  have hint2 : IntervalIntegrable
      (fun z ↦ deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2) volume (0 : ℝ) 2 :=
    (hcont.pow 2).intervalIntegrable 0 2
  have hftc : ∫ z in (0 : ℝ)..2, deriv (fun y ↦ axialPlateau y ^ 2) z = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hcd.differentiable (by simp) z).hasDerivAt) hint1,
      axialPlateau_eq_zero (by norm_num), axialPlateau_eq_one (by norm_num)]
    norm_num
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..2, (deriv (fun y ↦ axialPlateau y ^ 2) z + 1 / 2) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hexp : ∫ z in (0 : ℝ)..2, (deriv (fun y ↦ axialPlateau y ^ 2) z + 1 / 2) ^ 2 =
      (∫ z in (0 : ℝ)..2, deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2) +
        (∫ z in (0 : ℝ)..2, deriv (fun y ↦ axialPlateau y ^ 2) z) +
        (∫ _ in (0 : ℝ)..2, (1 / 4 : ℝ)) := by
    have hcongr : ∫ z in (0 : ℝ)..2, (deriv (fun y ↦ axialPlateau y ^ 2) z + 1 / 2) ^ 2 =
        ∫ z in (0 : ℝ)..2,
          (deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2 +
            deriv (fun y ↦ axialPlateau y ^ 2) z + (1 / 4 : ℝ)) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (hint2.add hint1) intervalIntegrable_const,
      intervalIntegral.integral_add hint2 hint1]
  rw [hexp, hftc, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hle_univ : ∫ z in (0 : ℝ)..2, deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2 ≤
      ∫ z : ℝ, deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral axialPlateau_sq_deriv_sq_integrable
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  linarith

private lemma radial_rpow_moment_lt {χ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hb0 : 0 ≤ b)
    (hχ_zero_le : ∀ r : ℝ, r ≤ 2 → χ r = 0)
    (hχ_one : ∀ r : ℝ, 4 ≤ r → r ≤ 16 → χ r = 1)
    (ha_int : IntegrableOn (fun r : ℝ ↦ χ r ^ 4 * r ^ a) (Ioi (0 : ℝ)))
    (hb_int : IntegrableOn (fun r : ℝ ↦ χ r ^ 4 * r ^ b) (Ioi (0 : ℝ))) :
    ∫ r in Ioi (0 : ℝ), χ r ^ 4 * r ^ a < ∫ r in Ioi (0 : ℝ), χ r ^ 4 * r ^ b := by
  have hsub_Icc : Icc (4 : ℝ) 16 ⊆ Ioi (0 : ℝ) := fun r hr ↦ show (0 : ℝ) < r by linarith [hr.1]
  have hdiff_int : IntegrableOn (fun r : ℝ ↦ χ r ^ 4 * (r ^ b - r ^ a)) (Ioi (0 : ℝ)) :=
    (hb_int.sub ha_int).congr (Eventually.of_forall fun r ↦ by dsimp only [Pi.sub_apply]; ring)
  have hdiff_eq :
      ∫ r in Ioi (0 : ℝ), χ r ^ 4 * (r ^ b - r ^ a) =
        (∫ r in Ioi (0 : ℝ), χ r ^ 4 * r ^ b) - ∫ r in Ioi (0 : ℝ), χ r ^ 4 * r ^ a := by
    have heq : (fun r : ℝ ↦ χ r ^ 4 * (r ^ b - r ^ a)) =
        fun r ↦ χ r ^ 4 * r ^ b - χ r ^ 4 * r ^ a := funext fun r ↦ by ring
    rw [heq, integral_sub hb_int ha_int]
  have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ χ r ^ 4 * (r ^ b - r ^ a) := fun r _ ↦ by
    rcases le_or_gt r 2 with hr2 | hr2
    · simp [hχ_zero_le r hr2]
    · have hr1 : 1 < r := by linarith
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.rpow_lt_rpow_of_exponent_lt hr1 hab).le)
  set c : ℝ := 4 ^ b * (1 - 4 ^ (a - b))
  have hc_pos : 0 < c :=
    mul_pos (by positivity)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hab)))
  have hIcc_le : 12 * c ≤ ∫ r in Icc (4 : ℝ) 16, χ r ^ 4 * (r ^ b - r ^ a) := by
    have hconst : ∫ _ in Icc (4 : ℝ) 16, c = 12 * c := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      ring
    rw [← hconst]
    refine setIntegral_mono_on continuousOn_const.integrableOn_Icc
      (hdiff_int.mono_set hsub_Icc) measurableSet_Icc fun r hr ↦ ?_
    have hr_pos : 0 < r := by linarith [hr.1]
    rw [hχ_one r hr.1 hr.2, one_pow, one_mul]
    have hfact : r ^ b - r ^ a = r ^ b * (1 - r ^ (a - b)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hr_pos]
      congr 2; ring
    have h1 : (4 : ℝ) ^ b ≤ r ^ b := Real.rpow_le_rpow (by norm_num) hr.1 hb0
    have h2 : 1 - (4 : ℝ) ^ (a - b) ≤ 1 - r ^ (a - b) :=
      sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hr.1 (by linarith)) 1
    rw [hfact]
    exact mul_le_mul h1 h2
      (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hab)).le)
      (Real.rpow_nonneg hr_pos.le b)
  have hIoi_ge : ∫ r in Icc (4 : ℝ) 16, χ r ^ 4 * (r ^ b - r ^ a) ≤
      ∫ r in Ioi (0 : ℝ), χ r ^ 4 * (r ^ b - r ^ a) :=
    setIntegral_mono_set hdiff_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
      (Eventually.of_forall hsub_Icc)
  linarith

/-- Characterization of the flat vorticity-ratio source pairing: the source integral
$\int G\,\partial_z(F^2)\,d\mu_\alpha$ equals the weightless pairing $2 \int \Gamma W G\,dr\,dz$
for all $F, G \in C_c^\infty((0, \infty) \times \mathbb{R})$ if and only if $\alpha = 3$. -/
theorem hasFlatVorticitySourcePairing_iff_eq_three (α : ℝ) :
    HasFlatVorticitySourcePairing α ↔ α = 3 := by
  constructor
  · intro hflat
    let χ : ℝ → ℝ := fun r ↦ radialHardyExtremizer 1 4 (r / 4)
    have hχ_cd : ContDiff ℝ ∞ χ :=
      (contDiff_radialHardyExtremizer 1 4).comp (contDiff_id.div_const 4)
    have hχ_zero_le : ∀ r : ℝ, r ≤ 2 → χ r = 0 := fun r hr ↦
      radialHardyExtremizer_eq_zero_of_le (by linarith)
    have hχ_zero_ge : ∀ r : ℝ, 32 ≤ r → χ r = 0 := fun r hr ↦
      radialHardyExtremizer_eq_zero_of_ge (by norm_num) (by linarith)
    have hχ_one : ∀ r : ℝ, 4 ≤ r → r ≤ 16 → χ r = 1 := fun r hr4 hr16 ↦ by
      dsimp only [χ]
      rw [radialHardyExtremizer_eq_rpow (by norm_num) (by linarith) (by linarith)]
      norm_num
    let F : ℝ × ℝ → ℝ := fun q ↦ χ q.1 * axialPlateau q.2
    have hF : IsSmoothCompactMeridional F := by
      rw [isSmoothCompactMeridional_iff]
      refine ⟨(hχ_cd.comp contDiff_fst).mul (contDiff_axialPlateau.comp contDiff_snd), ?_, ?_⟩
      · refine HasCompactSupport.intro
          ((isCompact_Icc (a := (2 : ℝ)) (b := 32)).prod
            (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
          fun p hp ↦ ?_
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
        rcases hp with (hr | hr) | (hz | hz)
        · simp [F, hχ_zero_le p.1 hr.le]
        · simp [F, hχ_zero_ge p.1 hr.le]
        · simp [F, axialPlateau_eq_zero (le_abs.mpr (Or.inr (by linarith)))]
        · simp [F, axialPlateau_eq_zero (le_abs.mpr (Or.inl (by linarith)))]
      · refine Subset.trans
          (closure_minimal (fun p hp ↦ ?_)
            ((isClosed_Icc (a := (2 : ℝ)) (b := 32)).prod
              (isClosed_Icc (a := (-2 : ℝ)) (b := 2))))
          (fun p hp ↦ (mem_meridionalHalfPlane_iff p).mpr (by linarith [hp.1.1]))
        rw [Function.mem_support, mul_ne_zero_iff] at hp
        have hr2 : 2 < p.1 := by
          by_contra hle
          exact hp.1 (hχ_zero_le p.1 (not_lt.mp hle))
        have hr32 : p.1 < 32 := by
          by_contra hle
          exact hp.1 (hχ_zero_ge p.1 (not_lt.mp hle))
        have hz_abs : |p.2| < 2 := by
          by_contra hle
          exact hp.2 (axialPlateau_eq_zero (not_lt.mp hle))
        exact ⟨⟨hr2.le, hr32.le⟩, abs_le.mp hz_abs.le⟩
    let G : ℝ × ℝ → ℝ := partialZ (fun x ↦ F x ^ 2)
    have hG : IsSmoothCompactMeridional G := by
      have hsq : (fun x ↦ F x ^ 2) = fun x ↦ F x * F x := funext fun _ ↦ sq _
      simpa only [G, hsq] using (hF.mul hF).partialZ_mem
    have hG_eval : ∀ q : ℝ × ℝ,
        G q = χ q.1 ^ 2 * deriv (fun y ↦ axialPlateau y ^ 2) q.2 := fun q ↦ by
      dsimp only [G]
      rw [partialZ_def]
      have hfun : (fun z : ℝ ↦ F (q.1, z) ^ 2) = fun z ↦ χ q.1 ^ 2 * axialPlateau z ^ 2 :=
        funext fun z ↦ by dsimp only [F]; ring
      have hdiff : DifferentiableAt ℝ (fun z : ℝ ↦ axialPlateau z ^ 2) q.2 :=
        (contDiff_axialPlateau.pow 2).differentiable (by simp) q.2
      rw [hfun, deriv_const_mul _ hdiff]
    have hsrc3 := integral_vorticityRatio_source_eq (α := 3) (G := G)
      (hF.contDiff.differentiable (by simp)).differentiableOn
    rw [show (3 : ℝ) - 3 = 0 by norm_num] at hsrc3
    have hEqInt : ∫ q, G q ^ 2 ∂(meridionalMeasure α) = ∫ q, G q ^ 2 ∂(meridionalMeasure 3) := by
      have h1 := hflat F G hF hG
      have hsq : (fun q ↦ G q * partialZ (fun x ↦ F x ^ 2) q) = fun q ↦ G q ^ 2 :=
        funext fun q ↦ (sq (G q)).symm
      rw [hsq] at h1 hsrc3
      exact h1.trans hsrc3.symm
    have hprod : ∀ β : ℝ,
        ∫ q, G q ^ 2 ∂(meridionalMeasure β) =
          (∫ r in Ioi (0 : ℝ), χ r ^ 4 * r ^ β) *
            ∫ z : ℝ, deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2 := fun β ↦ by
      let fR : ℝ → ℝ := fun r ↦ χ r ^ 4
      let fZ : ℝ → ℝ := fun z ↦ deriv (fun y ↦ axialPlateau y ^ 2) z ^ 2
      have hfun : (fun q : ℝ × ℝ ↦ G q ^ 2) = fun q ↦ fR q.1 * fZ q.2 :=
        funext fun q ↦ by dsimp only [fR, fZ]; rw [hG_eval q]; ring
      rw [hfun, integral_meridionalMeasure_mul_prod β fR fZ]
    rw [hprod α, hprod 3] at hEqInt
    have hrad_eq :
        ∫ r in Ioi (0 : ℝ), χ r ^ 4 * r ^ α = ∫ r in Ioi (0 : ℝ), χ r ^ 4 * r ^ (3 : ℝ) :=
      mul_right_cancel₀ axialPlateau_sq_deriv_sq_integral_pos.ne' hEqInt
    have hint : ∀ β : ℝ, IntegrableOn (fun r : ℝ ↦ χ r ^ 4 * r ^ β) (Ioi (0 : ℝ)) := fun β ↦ by
      have hcont : Continuous (fun r : ℝ ↦ χ r ^ 4 * r ^ β) := by
        rw [continuous_iff_continuousAt]
        intro r
        rcases lt_or_ge r 2 with hr | hr
        · have hev : (fun s : ℝ ↦ χ s ^ 4 * s ^ β) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hr] with s hs
            simp [hχ_zero_le s hs.le]
          exact continuousAt_const.congr hev.symm
        · exact ((hχ_cd.continuous.pow 4).continuousAt).mul
            (continuousAt_id.rpow_const (Or.inl (by simp only [id_eq]; linarith)))
      have hcs : HasCompactSupport (fun r : ℝ ↦ χ r ^ 4 * r ^ β) := by
        refine HasCompactSupport.intro (isCompact_Icc (a := (2 : ℝ)) (b := 32)) fun r hr ↦ ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hr
        rcases hr with h | h
        · simp [hχ_zero_le r h.le]
        · simp [hχ_zero_ge r h.le]
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    rcases lt_trichotomy α 3 with hlt | rfl | hgt
    · exact absurd hrad_eq (radial_rpow_moment_lt hlt (by norm_num) hχ_zero_le hχ_one
        (hint α) (hint 3)).ne
    · rfl
    · exact absurd hrad_eq.symm (radial_rpow_moment_lt hgt (by linarith) hχ_zero_le hχ_one
        (hint 3) (hint α)).ne
  · rintro rfl F G hF _
    have hsrc := integral_vorticityRatio_source_eq (α := 3) (G := G)
      (hF.contDiff.differentiable (by simp)).differentiableOn
    simpa using hsrc

/-! ### 4. Combined intrinsic characterization of the five-dimensional weight $\alpha = 3$ -/

/-- Intrinsic characterization of the five-dimensional weight $d\mu_3 = r^3\,dr\,dz$:
1. Each of conservative swirl transport, formal self-adjointness of $\Delta_5$ in
   $L^2(d\mu_\alpha)$, and weightless vorticity-ratio source pairing holds if and only if
   $\alpha = 3$; in particular, among power weights with $\alpha > 1$, $\alpha = 3$ is the unique
   exponent for which all three hold simultaneously.
2. Among $3 \le \alpha < 5$ (where the $G$-source pairing carries no negative radial factor and
   the quadratic diffusion retains a positive Hardy gap), $\alpha = 3$ uniquely minimizes the
   quadratic compression-to-gap ratio (with value $1$) and for every $\nu > 0$ uniquely maximizes
   the absorbable expansive-strain form-bound threshold (with value $\nu$).
3. For every $p > 1$, over the Hardy-coercive range $3 \le \alpha < 2p + 1$, $\alpha = 3$ uniquely
   minimizes the swirl compression-to-coercivity ratio (value $p / 2$) and for every $\nu > 0$
   uniquely maximizes the absorbable radial-strain form-bound threshold (value $2\nu / p$). -/
theorem five_dim_weight_characterization :
    ((∀ α : ℝ,
      (IsConservativeSwirlWeight α ↔ α = 3) ∧
        (IsBessel5FormallySelfAdjoint α ↔ α = 3) ∧
        (HasFlatVorticitySourcePairing α ↔ α = 3)) ∧
      (∀ α : ℝ,
        (1 < α ∧ IsConservativeSwirlWeight α ∧ IsBessel5FormallySelfAdjoint α ∧
          HasFlatVorticitySourcePairing α) ↔ α = 3)) ∧
    ((vorticityCompressionRatio 3 = 1 ∧
      ∀ α : ℝ, 3 ≤ α → α < 5 →
        0 ≤ α - 3 ∧ 0 < coercivityGap α 2 ∧
          vorticityCompressionRatio 3 ≤ vorticityCompressionRatio α ∧
          (3 < α → vorticityCompressionRatio 3 < vorticityCompressionRatio α)) ∧
      (∀ ν : ℝ, 0 < ν →
        vorticityFormBoundThreshold ν 3 = ν ∧
          ∀ α : ℝ, 3 ≤ α → α < 5 →
            vorticityFormBoundThreshold ν α ≤ vorticityFormBoundThreshold ν 3 ∧
              (3 < α → vorticityFormBoundThreshold ν α < vorticityFormBoundThreshold ν 3))) ∧
    (∀ p : ℝ, 1 < p →
      (compressionCoercivityRatio 3 p = p / 2 ∧
        ∀ α : ℝ, 3 ≤ α → α < 2 * p + 1 →
          compressionCoercivityRatio 3 p ≤ compressionCoercivityRatio α p ∧
            (3 < α → compressionCoercivityRatio 3 p < compressionCoercivityRatio α p)) ∧
      (∀ ν : ℝ, 0 < ν →
        swirlFormBoundThreshold ν 3 p = 2 * ν / p ∧
          ∀ α : ℝ, 3 ≤ α → α < 2 * p + 1 →
            swirlFormBoundThreshold ν α p ≤ swirlFormBoundThreshold ν 3 p ∧
              (3 < α → swirlFormBoundThreshold ν α p < swirlFormBoundThreshold ν 3 p))) := by
  refine ⟨⟨fun α ↦ ⟨isConservativeSwirlWeight_iff_eq_three α,
      isBessel5FormallySelfAdjoint_iff_eq_three α,
      hasFlatVorticitySourcePairing_iff_eq_three α⟩,
    fun α ↦ ?_⟩, ⟨⟨vorticityCompressionRatio_three, fun α hα3 hα5 ↦ ?_⟩,
      fun ν hν ↦ ⟨vorticity_formbound_threshold_three ν, fun α hα3 hα5 ↦ ?_⟩⟩,
    fun p hp ↦ ⟨⟨compressionCoercivityRatio_at_three hp, fun α hα3 hα_lt ↦
      ⟨compressionCoercivityRatio_min_at_three hp hα3 hα_lt,
        fun hgt ↦ compressionCoercivityRatio_lt_of_three_lt hp hgt hα_lt⟩⟩,
      fun ν hν ↦ ⟨swirl_formbound_threshold_at_three ν p, fun α hα3 hα_lt ↦
        ⟨swirl_formbound_threshold_max_at_three hν hp hα3 hα_lt,
          fun hgt ↦ swirl_formbound_threshold_lt_of_three_lt hν hp hgt hα_lt⟩⟩⟩⟩
  · constructor
    · rintro ⟨_, h1, _, _⟩
      exact (isConservativeSwirlWeight_iff_eq_three α).mp h1
    · rintro rfl
      exact ⟨by norm_num,
        (isConservativeSwirlWeight_iff_eq_three 3).mpr rfl,
        (isBessel5FormallySelfAdjoint_iff_eq_three 3).mpr rfl,
        (hasFlatVorticitySourcePairing_iff_eq_three 3).mpr rfl⟩
  · refine ⟨sub_nonneg.mpr hα3, ?_, ?_, fun hgt ↦ ?_⟩
    · rw [coercivityGap_two_eq]
      exact div_pos (sub_pos.mpr hα5) (by linarith)
    · rw [vorticityCompressionRatio_three]
      exact vorticityCompressionRatio_min_at_three hα3 hα5
    · rw [vorticityCompressionRatio_three]
      exact vorticityCompressionRatio_gt_one hgt hα5
  · rw [vorticity_formbound_threshold_three]
    exact ⟨vorticity_formbound_threshold_max_at_three hν hα3 hα5,
      fun hgt ↦ vorticity_formbound_threshold_lt_nu hν hgt hα5⟩

/-! ### 5. Three-regime summary classification for power-weighted swirl energies -/

/-- For every $p > 1$ and every exponent $\alpha \in \mathbb{R}$, the full diffusion form
$\mathcal{D}_{\alpha, p}$ takes strictly positive values on
$C_c^\infty((0, \infty) \times \mathbb{R})$ (establishing genuine sign indefiniteness whenever
negative values also occur). -/
theorem diffusionForm_exists_pos {p : ℝ} (hp : 1 < p) (α : ℝ) :
    ∃ H : ℝ × ℝ → ℝ, IsSmoothCompactMeridional H ∧ 0 < diffusionForm α p H := by
  have hc_pos : 0 < 4 * (p - 1) / p ^ 2 := by
    have h1 : 0 < p - 1 := sub_pos.mpr hp
    have h2 : 0 < p := by linarith
    positivity
  have ht := tendsto_diffusionForm_div_grad_hardyNearExtremizer_small_axial α p
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨L, hgt, hL⟩ := ((ht.eventually (Ioi_mem_nhds hc_pos)).and self_mem_nhdsWithin).exists
  refine ⟨hardyNearExtremizer α 4 L, isSmoothCompactMeridional_hardyNearExtremizer le_rfl hL, ?_⟩
  have hmul := (lt_div_iff₀ (hardyNearExtremizer_grad_pos (α := α) le_rfl hL)).mp hgt
  simpa using hmul

/-- Identification of the critical endpoint swirl energy: at $\alpha = 2p + 1$, the power-weighted
swirl energy $Z_{2p + 1, p}[F]$ coincides with the three-dimensional $L^p$ energy of the
circulation $\Gamma = r^2 F$ (up to $2\pi$). -/
theorem swirlEnergy_critical_eq_circulation_energy (p : ℝ) (F : ℝ × ℝ → ℝ) :
    swirlEnergy (2 * p + 1) p F =
      ∫ q, |swirlCirculation F q| ^ p ∂(meridionalMeasure 1) := by
  have h := parameter_dictionary_weighted_circ_norm (p := p) (a := 0) F
  simpa [Real.rpow_zero] using h.symm

/-- Three-regime summary classification of power-weighted $F^p$ energies across $\alpha \ge 3$ for
every $p > 1$:
* $3 \le \alpha < 2p + 1$: Hardy-coercive full diffusion with sharp positive gap $c_{\alpha, p}$
  and uncancelled inward radial compression $(\alpha - (2p + 1)) / p < 0$;
* $\alpha = 2p + 1$: exact radial-strain cancellation, Hardy-critical nonnegative diffusion with
  no positive uniform gradient gap, and identity with the $L^p$ circulation energy;
* $\alpha > 2p + 1$: sign-indefinite full diffusion form $\mathcal{D}_{\alpha, p}$ taking both
  strictly negative and strictly positive values on $C_c^\infty((0, \infty) \times \mathbb{R})$.
-/
theorem power_weight_three_regimes {p : ℝ} (hp : 1 < p) :
    (∀ α : ℝ, 3 ≤ α → α < 2 * p + 1 →
      0 < coercivityGap α p ∧
        (∀ H : ℝ × ℝ → ℝ, IsSmoothCompactMeridional H →
          coercivityGap α p * ∫ q, gradSq2D H q ∂(meridionalMeasure α) ≤
            diffusionForm α p H) ∧
        (α - (2 * p + 1)) / p < 0) ∧
    (((2 * p + 1) - (2 * p + 1)) / p = 0 ∧
      (∀ H : ℝ × ℝ → ℝ, IsSmoothCompactMeridional H →
        0 ≤ diffusionForm (2 * p + 1) p H) ∧
      (¬ ∃ c > 0, ∀ H : ℝ × ℝ → ℝ, IsSmoothCompactMeridional H →
        c * ∫ q, gradSq2D H q ∂(meridionalMeasure (2 * p + 1)) ≤
          diffusionForm (2 * p + 1) p H) ∧
      (∀ F : ℝ × ℝ → ℝ,
        swirlEnergy (2 * p + 1) p F =
          ∫ q, |swirlCirculation F q| ^ p ∂(meridionalMeasure 1))) ∧
    (∀ α : ℝ, 2 * p + 1 < α →
      (∃ H : ℝ × ℝ → ℝ, IsSmoothCompactMeridional H ∧ diffusionForm α p H < 0) ∧
      (∃ H : ℝ × ℝ → ℝ, IsSmoothCompactMeridional H ∧ 0 < diffusionForm α p H)) := by
  refine ⟨fun α hα3 hα_lt ↦ ⟨coercivityGap_pos (by linarith) hα_lt hp,
      fun _ hH ↦ diffusionForm_coercive_gap hα3 hp hH,
      div_neg_of_neg_of_pos (sub_neg.mpr hα_lt) (by linarith)⟩,
    ⟨by ring, fun _ hH ↦ diffusionForm_critical_nonneg hp hH,
      diffusionForm_critical_no_gap hp, swirlEnergy_critical_eq_circulation_energy p⟩,
    fun α hα_gt ↦ ⟨diffusionForm_supercritical_indefinite hp hα_gt,
      diffusionForm_exists_pos hp α⟩⟩

end Papers.arxiv_2605_01875
