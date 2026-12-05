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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_01875.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Divergence, Convex Renormalization, and Half-Power Chain Rule

Weighted meridional calculus for axisymmetric incompressible flows on the open meridional
half-plane $(0, \infty) \times \mathbb{R}$ equipped with $d\mu_\alpha = r^\alpha\,dr\,dz$:
weighted divergence and transport identities, convex $L^p$ renormalization $\Phi_\varepsilon$ for
$1 < p < 2$, and the almost-everywhere half-power chain rule for $H = |f|^{p/2}$.

## Main declarations

* `Papers.arxiv_2605_01875.weightedDiv_eq_mul_radialStrain`,
  `Papers.arxiv_2605_01875.weightedDiv_mul_scalar`,
  `Papers.arxiv_2605_01875.weighted_transport_comp_eq`,
  `Papers.arxiv_2605_01875.weighted_transport_integral_eq`,
  `Papers.arxiv_2605_01875.weighted_transport_rpow_eq`:
  weighted divergence and transport integration by parts.
* `Papers.arxiv_2605_01875.convexRenormDeriv2`,
  `Papers.arxiv_2605_01875.convexRenormDeriv`,
  `Papers.arxiv_2605_01875.convexRenorm`:
  smooth even convex regularization $\Phi_\varepsilon$ of $|s|^p$ for $1 < p < 2$, with bounds
  and $\varepsilon \downarrow 0$ limits.
* `Papers.arxiv_2605_01875.ae_ne_zero_or_gradSq2D_eq_zero`,
  `Papers.arxiv_2605_01875.gradSq2D_halfPower_ae_eq`:
  almost-everywhere vanishing of $|\nabla f|^2$ on $\{f = 0\}$ and the half-power chain rule
  $\frac{4(p-1)}{p^2} |\nabla |f|^{p/2}|^2 = (p - 1)|f|^{p-2} |\nabla f|^2$ for $C^2$ functions
  and $p > 1$.

## Source correspondence

* `main.tex` (`arXiv:2605.01875`):
  * Section 2, Lemma 2.1: `weightedDiv_eq_mul_radialStrain`,
    `weighted_transport_integral_eq`.
  * Section 2, Lemma 2.2: convex renormalization `convexRenorm` and
    almost-everywhere half-power chain rule `gradSq2D_halfPower_ae_eq`.
  * Section 3, Theorem 3.1: `weighted_transport_rpow_eq`.
  * Section 7, Theorem 7.1: `weightedDiv_mul_scalar`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.PDE Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2605_01875

/-! ### 1. Weighted divergence and transport integration by parts -/

/-- Weighted divergence of a divergence-free axisymmetric meridional velocity field:
$r^{-\alpha}[\partial_r(r^\alpha u^r) + \partial_z(r^\alpha u^z)] = (\alpha - 1) U$. -/
theorem weightedDiv_eq_mul_radialStrain {α : ℝ} {uR uZ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane)
    (huR : DifferentiableAt ℝ uR p)
    (huZ : DifferentiableAt ℝ uZ p)
    (hdiv : IsAxisymmetricDivergenceFreeAt uR uZ p) :
    weightedDiv α uR uZ p = (α - 1) * radialStrain uR p := by
  have hr : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr_ne : p.1 ≠ 0 := hr.ne'
  have hdr : HasDerivAt (fun r : ℝ ↦ r ^ α * uR (r, p.2))
      (α * p.1 ^ (α - 1) * uR p + p.1 ^ α * partialRho uR p) p.1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ α) (α * p.1 ^ (α - 1)) p.1 := by
      simpa using Real.hasDerivAt_rpow_const (x := p.1) (p := α) (Or.inl hr_ne)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      h1.fun_mul (hasDerivAt_partialRho_slice huR)
  have hdz : HasDerivAt (fun z : ℝ ↦ p.1 ^ α * uZ (p.1, z))
      (p.1 ^ α * partialZ uZ p) p.2 :=
    (hasDerivAt_partialZ_slice huZ).const_mul (p.1 ^ α)
  have hpr : partialRho (fun q ↦ q.1 ^ α * uR q) p =
      α * p.1 ^ (α - 1) * uR p + p.1 ^ α * partialRho uR p := by
    rw [partialRho_def]
    exact hdr.deriv
  have hpz : partialZ (fun q ↦ q.1 ^ α * uZ q) p = p.1 ^ α * partialZ uZ p := by
    rw [partialZ_def]
    exact hdz.deriv
  have hpow0 : p.1 ^ (-α) * p.1 ^ α = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  have hpow1 : p.1 ^ (-α) * p.1 ^ (α - 1) = p.1⁻¹ := by
    rw [← Real.rpow_add hr]
    have hsum : -α + (α - 1) = -1 := by ring
    rw [hsum, Real.rpow_neg_one]
  have hdiv' : partialRho uR p + uR p / p.1 + partialZ uZ p = 0 :=
    (isAxisymmetricDivergenceFreeAt_iff uR uZ p).mp hdiv
  rw [weightedDiv_apply, hpr, hpz, radialStrain_apply]
  calc
    p.1 ^ (-α) * (α * p.1 ^ (α - 1) * uR p + p.1 ^ α * partialRho uR p +
        p.1 ^ α * partialZ uZ p)
      = α * (p.1 ^ (-α) * p.1 ^ (α - 1)) * uR p +
          (p.1 ^ (-α) * p.1 ^ α) * (partialRho uR p + partialZ uZ p) := by ring
    _ = α * p.1⁻¹ * uR p + 1 * (partialRho uR p + partialZ uZ p) := by rw [hpow1, hpow0]
    _ = (α - 1) * (uR p / p.1) := by
        rw [div_eq_mul_inv] at hdiv' ⊢
        linarith

/-- Product rule for the weighted divergence of a scalar multiple of a divergence-free
meridional velocity field:
$\mathrm{div}_{\mu_\alpha}(b f) = u^r \partial_r f + u^z \partial_z f + (\alpha - 1) U f$. -/
theorem weightedDiv_mul_scalar {α : ℝ} {uR uZ f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane)
    (huR : DifferentiableAt ℝ uR p)
    (huZ : DifferentiableAt ℝ uZ p)
    (hf : DifferentiableAt ℝ f p)
    (hdiv : IsAxisymmetricDivergenceFreeAt uR uZ p) :
    weightedDiv α (fun q ↦ uR q * f q) (fun q ↦ uZ q * f q) p =
      uR p * partialRho f p + uZ p * partialZ f p + (α - 1) * radialStrain uR p * f p := by
  have hr : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr_ne : p.1 ≠ 0 := hr.ne'
  have hpow0 : p.1 ^ (-α) * p.1 ^ α = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  have hduR : HasDerivAt (fun r : ℝ ↦ r ^ α * uR (r, p.2))
      (partialRho (fun q ↦ q.1 ^ α * uR q) p) p.1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ α) (α * p.1 ^ (α - 1)) p.1 := by
      simpa using Real.hasDerivAt_rpow_const (x := p.1) (p := α) (Or.inl hr_ne)
    have hm := h1.fun_mul (hasDerivAt_partialRho_slice huR)
    rw [partialRho_def, hm.deriv]
    exact hm
  have hduZ : HasDerivAt (fun z : ℝ ↦ p.1 ^ α * uZ (p.1, z))
      (partialZ (fun q ↦ q.1 ^ α * uZ q) p) p.2 := by
    have hm := (hasDerivAt_partialZ_slice huZ).const_mul (p.1 ^ α)
    rw [partialZ_def, hm.deriv]
    exact hm
  have hpr : partialRho (fun q ↦ q.1 ^ α * (uR q * f q)) p =
      partialRho (fun q ↦ q.1 ^ α * uR q) p * f p +
        p.1 ^ α * uR p * partialRho f p := by
    have hmul := hduR.fun_mul (hasDerivAt_partialRho_slice hf)
    have heq : (fun r ↦ r ^ α * (uR (r, p.2) * f (r, p.2))) =
        fun r ↦ (r ^ α * uR (r, p.2)) * f (r, p.2) := funext fun r ↦ by ring
    rw [partialRho_def, heq, hmul.deriv]
  have hpz : partialZ (fun q ↦ q.1 ^ α * (uZ q * f q)) p =
      partialZ (fun q ↦ q.1 ^ α * uZ q) p * f p +
        p.1 ^ α * uZ p * partialZ f p := by
    have hmul := hduZ.fun_mul (hasDerivAt_partialZ_slice hf)
    have heq : (fun z ↦ p.1 ^ α * (uZ (p.1, z) * f (p.1, z))) =
        fun z ↦ (p.1 ^ α * uZ (p.1, z)) * f (p.1, z) := funext fun z ↦ by ring
    rw [partialZ_def, heq, hmul.deriv]
  have hw := weightedDiv_eq_mul_radialStrain (α := α) hp huR huZ hdiv
  rw [weightedDiv_apply] at hw ⊢
  calc
    p.1 ^ (-α) * (partialRho (fun q ↦ q.1 ^ α * (uR q * f q)) p +
        partialZ (fun q ↦ q.1 ^ α * (uZ q * f q)) p)
      = (p.1 ^ (-α) * p.1 ^ α) * (uR p * partialRho f p + uZ p * partialZ f p) +
          (p.1 ^ (-α) * (partialRho (fun q ↦ q.1 ^ α * uR q) p +
            partialZ (fun q ↦ q.1 ^ α * uZ q) p)) * f p := by
        rw [hpr, hpz]; ring
    _ = uR p * partialRho f p + uZ p * partialZ f p +
          (α - 1) * radialStrain uR p * f p := by
        rw [hpow0, one_mul, hw]

private lemma partialRho_comp_real {Φ Φ' : ℝ → ℝ} (hΦ : ∀ s, HasDerivAt Φ (Φ' s) s)
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialRho (fun q ↦ Φ (f q)) p = Φ' (f p) * partialRho f p := by
  rw [partialRho_def]
  exact ((hΦ (f p)).comp p.1 (hasDerivAt_partialRho_slice hf)).deriv

private lemma partialZ_comp_real {Φ Φ' : ℝ → ℝ} (hΦ : ∀ s, HasDerivAt Φ (Φ' s) s)
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialZ (fun q ↦ Φ (f q)) p = Φ' (f p) * partialZ f p := by
  rw [partialZ_def]
  exact ((hΦ (f p)).comp p.2 (hasDerivAt_partialZ_slice hf)).deriv

/-- General weighted transport integration by parts for a $C^1$ scalar function $\Phi$ and an
axisymmetric divergence-free meridional velocity field $(u^r, u^z)$:
$\int (u^r f_r + u^z f_z)\,\Phi'(f)\,d\mu_\alpha = -(\alpha - 1) \int U \Phi(f)\,d\mu_\alpha$. -/
theorem weighted_transport_comp_eq {Φ Φ' : ℝ → ℝ} (hΦ : ∀ s, HasDerivAt Φ (Φ' s) s)
    {α : ℝ} {uR uZ f : ℝ × ℝ → ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hf : DifferentiableOn ℝ f meridionalHalfPlane)
    (hdiv : ∀ p ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ p)
    (hint_r1 : IntegrableOn (fun p ↦ partialRho uR p * Φ (f p) * p.1 ^ α) meridionalHalfPlane)
    (hint_r2 : IntegrableOn (fun p ↦ uR p * (Φ' (f p) * partialRho f p) * p.1 ^ α)
      meridionalHalfPlane)
    (hint_r3 : IntegrableOn (fun p ↦ uR p * Φ (f p) * p.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun p ↦ uZ p * Φ (f p) * p.1 ^ α) meridionalHalfPlane)
    (hint_z1 : IntegrableOn (fun p ↦ partialZ uZ p * Φ (f p) * p.1 ^ α) meridionalHalfPlane)
    (hint_z2 : IntegrableOn (fun p ↦ uZ p * (Φ' (f p) * partialZ f p) * p.1 ^ α)
      meridionalHalfPlane)
    (h0 : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * Φ (f (r, z)) * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * Φ (f (r, z)) * r ^ α) atTop (𝓝 0)) :
    ∫ p, (uR p * partialRho f p + uZ p * partialZ f p) * Φ' (f p) ∂(meridionalMeasure α) =
      -(α - 1) * ∫ p, radialStrain uR p * Φ (f p) ∂(meridionalMeasure α) := by
  let v : ℝ × ℝ → ℝ := fun p ↦ Φ (f p)
  have hv : DifferentiableOn ℝ v meridionalHalfPlane := fun p hp ↦
    (hΦ (f p)).differentiableAt.comp_differentiableWithinAt p (hf p hp)
  have hpr_eq : EqOn (fun p ↦ uR p * partialRho v p * p.1 ^ α)
      (fun p ↦ uR p * (Φ' (f p) * partialRho f p) * p.1 ^ α) meridionalHalfPlane := fun p hp ↦ by
    have hfp := (hf p hp).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hp)
    dsimp only [v]
    rw [partialRho_comp_real hΦ hfp]
  have hpz_eq : EqOn (fun p ↦ uZ p * partialZ v p * p.1 ^ α)
      (fun p ↦ uZ p * (Φ' (f p) * partialZ f p) * p.1 ^ α) meridionalHalfPlane := fun p hp ↦ by
    have hfp := (hf p hp).differentiableAt (isOpen_meridionalHalfPlane.mem_nhds hp)
    dsimp only [v]
    rw [partialZ_comp_real hΦ hfp]
  have hint_r2' : IntegrableOn (fun p ↦ uR p * partialRho v p * p.1 ^ α) meridionalHalfPlane :=
    hint_r2.congr_fun hpr_eq.symm measurableSet_meridionalHalfPlane
  have hint_z2' : IntegrableOn (fun p ↦ uZ p * partialZ v p * p.1 ^ α) meridionalHalfPlane :=
    hint_z2.congr_fun hpz_eq.symm measurableSet_meridionalHalfPlane
  have hibp_r := integral_meridional_partialRho_mul_eq (α := α) huR hv hint_r1 hint_r2' hint_r3
    h0 htop
  have hibp_z := integral_meridional_partialZ_mul_eq (α := α) huZ hv hint_z0 hint_z1 hint_z2'
  have hlhs_r : ∫ p, uR p * partialRho v p ∂(meridionalMeasure α) =
      ∫ p, uR p * (Φ' (f p) * partialRho f p) ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    exact setIntegral_congr_fun measurableSet_meridionalHalfPlane hpr_eq
  have hlhs_z : ∫ p, uZ p * partialZ v p ∂(meridionalMeasure α) =
      ∫ p, uZ p * (Φ' (f p) * partialZ f p) ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    exact setIntegral_congr_fun measurableSet_meridionalHalfPlane hpz_eq
  have hU_eq : ∫ p, uR p * Φ (f p) ∂(meridionalMeasure (α - 1)) =
      ∫ p, radialStrain uR p * Φ (f p) ∂(meridionalMeasure α) := by
    rw [integral_meridionalMeasure_eq, integral_meridionalMeasure_eq]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun p hp ↦ ?_
    have hr : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    rw [radialStrain_apply, Real.rpow_sub hr, Real.rpow_one]
    ring
  have hdiv_int : ∫ p, partialRho uR p * Φ (f p) ∂(meridionalMeasure α) +
      ∫ p, partialZ uZ p * Φ (f p) ∂(meridionalMeasure α) =
      -∫ p, radialStrain uR p * Φ (f p) ∂(meridionalMeasure α) := by
    rw [← integral_add ((integrable_meridionalMeasure_iff α _).mpr hint_r1)
      ((integrable_meridionalMeasure_iff α _).mpr hint_z1),
      integral_meridionalMeasure_eq, integral_meridionalMeasure_eq, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_meridionalHalfPlane fun p hp ↦ ?_
    have hd := (isAxisymmetricDivergenceFreeAt_iff uR uZ p).mp (hdiv p hp)
    rw [radialStrain_apply]
    linear_combination (Φ (f p) * p.1 ^ α) * hd
  have hsum : ∫ p, (uR p * partialRho f p + uZ p * partialZ f p) * Φ' (f p)
        ∂(meridionalMeasure α) =
      ∫ p, uR p * (Φ' (f p) * partialRho f p) ∂(meridionalMeasure α) +
        ∫ p, uZ p * (Φ' (f p) * partialZ f p) ∂(meridionalMeasure α) := by
    rw [← integral_add ((integrable_meridionalMeasure_iff α _).mpr hint_r2)
      ((integrable_meridionalMeasure_iff α _).mpr hint_z2)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    ring
  rw [hsum, ← hlhs_r, ← hlhs_z, hibp_r, hibp_z]
  change -(∫ p, partialRho uR p * Φ (f p) ∂(meridionalMeasure α)) -
      α * ∫ p, uR p * Φ (f p) ∂(meridionalMeasure (α - 1)) +
      -(∫ p, partialZ uZ p * Φ (f p) ∂(meridionalMeasure α)) = _
  rw [hU_eq]
  linarith [hdiv_int]

/-- Quadratic weighted transport identity:
$\int (u^r h_r + u^z h_z)\,h\,d\mu_\alpha = -\frac{\alpha - 1}{2} \int U h^2\,d\mu_\alpha$. -/
theorem weighted_transport_integral_eq {α : ℝ} {uR uZ h : ℝ × ℝ → ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hh : DifferentiableOn ℝ h meridionalHalfPlane)
    (hdiv : ∀ p ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ p)
    (hint_r1 : IntegrableOn (fun p ↦ partialRho uR p * h p ^ 2 * p.1 ^ α) meridionalHalfPlane)
    (hint_r2 : IntegrableOn (fun p ↦ uR p * (h p * partialRho h p) * p.1 ^ α)
      meridionalHalfPlane)
    (hint_r3 : IntegrableOn (fun p ↦ uR p * h p ^ 2 * p.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun p ↦ uZ p * h p ^ 2 * p.1 ^ α) meridionalHalfPlane)
    (hint_z1 : IntegrableOn (fun p ↦ partialZ uZ p * h p ^ 2 * p.1 ^ α) meridionalHalfPlane)
    (hint_z2 : IntegrableOn (fun p ↦ uZ p * (h p * partialZ h p) * p.1 ^ α)
      meridionalHalfPlane)
    (h0 : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * h (r, z) ^ 2 * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * h (r, z) ^ 2 * r ^ α) atTop (𝓝 0)) :
    ∫ p, (uR p * partialRho h p + uZ p * partialZ h p) * h p ∂(meridionalMeasure α) =
      -((α - 1) / 2) * ∫ p, radialStrain uR p * h p ^ 2 ∂(meridionalMeasure α) := by
  have hΦ : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s ↦ by
    have hd := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
    convert hd using 1
    ring
  have hr1 : IntegrableOn (fun p ↦ partialRho uR p * (h p ^ 2 / 2) * p.1 ^ α)
      meridionalHalfPlane :=
    (hint_r1.div_const (2 : ℝ)).congr (Eventually.of_forall fun _ ↦ by ring)
  have hr3 : IntegrableOn (fun p ↦ uR p * (h p ^ 2 / 2) * p.1 ^ (α - 1))
      meridionalHalfPlane :=
    (hint_r3.div_const (2 : ℝ)).congr (Eventually.of_forall fun _ ↦ by ring)
  have hz0 : IntegrableOn (fun p ↦ uZ p * (h p ^ 2 / 2) * p.1 ^ α) meridionalHalfPlane :=
    (hint_z0.div_const (2 : ℝ)).congr (Eventually.of_forall fun _ ↦ by ring)
  have hz1 : IntegrableOn (fun p ↦ partialZ uZ p * (h p ^ 2 / 2) * p.1 ^ α)
      meridionalHalfPlane :=
    (hint_z1.div_const (2 : ℝ)).congr (Eventually.of_forall fun _ ↦ by ring)
  have h0' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ uR (r, z) * (h (r, z) ^ 2 / 2) * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h0] with z hz
    have hdiv2 : Tendsto (fun r ↦ uR (r, z) * h (r, z) ^ 2 * r ^ α / 2) (𝓝[>] 0) (𝓝 (0 / 2)) :=
      hz.div_const 2
    rw [zero_div] at hdiv2
    refine hdiv2.congr fun r ↦ ?_; ring
  have htop' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ uR (r, z) * (h (r, z) ^ 2 / 2) * r ^ α) atTop (𝓝 0) := by
    filter_upwards [htop] with z hz
    have hdiv2 : Tendsto (fun r ↦ uR (r, z) * h (r, z) ^ 2 * r ^ α / 2) atTop (𝓝 (0 / 2)) :=
      hz.div_const 2
    rw [zero_div] at hdiv2
    refine hdiv2.congr fun r ↦ ?_; ring
  have hmain := weighted_transport_comp_eq hΦ huR huZ hh hdiv hr1 hint_r2 hr3 hz0 hz1 hint_z2
    h0' htop'
  have hrhs : ∫ p, radialStrain uR p * (h p ^ 2 / 2) ∂(meridionalMeasure α) =
      (∫ p, radialStrain uR p * h p ^ 2 ∂(meridionalMeasure α)) / 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); ring
  rw [hmain, hrhs]
  ring

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * (|s| ^ (p - 2) * s)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hneg : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ (-x) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (p * (-s) ^ (p - 1) * (-1)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id s).neg
      have h2 := (Real.hasDerivAt_rpow_const (x := -s) (p := p) (Or.inl (neg_pos.mpr hs).ne')).comp
        s h1
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h2
    refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
    rw [abs_of_neg hs]
    have hpow : (-s) ^ (p - 1) = (-s) ^ (p - 2) * (-s) := by
      have h1 : p - 1 = (p - 2) + 1 := by ring
      rw [h1, Real.rpow_add (neg_pos.mpr hs), Real.rpow_one]
    rw [hpow]; ring
  · rw [mul_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
        continuous_abs.continuousAt.rpow_const (Or.inr hp1.le)
      have ht : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 (|(0 : ℝ)| ^ (p - 1))) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [abs_zero, Real.zero_rpow hp1.ne'] at ht
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg ht_pos.le p),
      ← Real.rpow_neg_one |t|, ← Real.rpow_add ht_pos]
    have hexp : -1 + p = p - 1 := by ring
    rw [hexp]
  · have hpos : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 s] fun x ↦ x ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * s ^ (p - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
    rw [abs_of_pos hs]
    have hpow : s ^ (p - 1) = s ^ (p - 2) * s := by
      have h1 : p - 1 = (p - 2) + 1 := by ring
      rw [h1, Real.rpow_add hs, Real.rpow_one]
    rw [hpow]

private lemma hasDerivAt_abs_rpow_div {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p / p) (|s| ^ (p - 2) * s) s := by
  have hp_ne : p ≠ 0 := by linarith
  convert (hasDerivAt_abs_rpow hp s).div_const p using 1
  field_simp [hp_ne]

/-- $L^p$ weighted transport identity for all $p > 1$:
$\int (u^r f_r + u^z f_z)\,|f|^{p-2} f\,d\mu_\alpha
= -\frac{\alpha - 1}{p} \int U |f|^p\,d\mu_\alpha$. -/
theorem weighted_transport_rpow_eq {α p : ℝ} (hp : 1 < p) {uR uZ f : ℝ × ℝ → ℝ}
    (huR : DifferentiableOn ℝ uR meridionalHalfPlane)
    (huZ : DifferentiableOn ℝ uZ meridionalHalfPlane)
    (hf : DifferentiableOn ℝ f meridionalHalfPlane)
    (hdiv : ∀ q ∈ meridionalHalfPlane, IsAxisymmetricDivergenceFreeAt uR uZ q)
    (hint_r1 : IntegrableOn (fun q ↦ partialRho uR q * |f q| ^ p * q.1 ^ α) meridionalHalfPlane)
    (hint_r2 : IntegrableOn (fun q ↦ uR q * (|f q| ^ (p - 2) * f q * partialRho f q) * q.1 ^ α)
      meridionalHalfPlane)
    (hint_r3 : IntegrableOn (fun q ↦ uR q * |f q| ^ p * q.1 ^ (α - 1)) meridionalHalfPlane)
    (hint_z0 : IntegrableOn (fun q ↦ uZ q * |f q| ^ p * q.1 ^ α) meridionalHalfPlane)
    (hint_z1 : IntegrableOn (fun q ↦ partialZ uZ q * |f q| ^ p * q.1 ^ α) meridionalHalfPlane)
    (hint_z2 : IntegrableOn (fun q ↦ uZ q * (|f q| ^ (p - 2) * f q * partialZ f q) * q.1 ^ α)
      meridionalHalfPlane)
    (h0 : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |f (r, z)| ^ p * r ^ α) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ᵐ z : ℝ, Tendsto (fun r ↦ uR (r, z) * |f (r, z)| ^ p * r ^ α) atTop (𝓝 0)) :
    ∫ q, (uR q * partialRho f q + uZ q * partialZ f q) * (|f q| ^ (p - 2) * f q)
        ∂(meridionalMeasure α) =
      -((α - 1) / p) * ∫ q, radialStrain uR q * |f q| ^ p ∂(meridionalMeasure α) := by
  have hr1 : IntegrableOn (fun q ↦ partialRho uR q * (|f q| ^ p / p) * q.1 ^ α)
      meridionalHalfPlane :=
    (hint_r1.div_const p).congr (Eventually.of_forall fun _ ↦ by ring)
  have hr3 : IntegrableOn (fun q ↦ uR q * (|f q| ^ p / p) * q.1 ^ (α - 1))
      meridionalHalfPlane :=
    (hint_r3.div_const p).congr (Eventually.of_forall fun _ ↦ by ring)
  have hz0 : IntegrableOn (fun q ↦ uZ q * (|f q| ^ p / p) * q.1 ^ α) meridionalHalfPlane :=
    (hint_z0.div_const p).congr (Eventually.of_forall fun _ ↦ by ring)
  have hz1 : IntegrableOn (fun q ↦ partialZ uZ q * (|f q| ^ p / p) * q.1 ^ α)
      meridionalHalfPlane :=
    (hint_z1.div_const p).congr (Eventually.of_forall fun _ ↦ by ring)
  have h0' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ uR (r, z) * (|f (r, z)| ^ p / p) * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h0] with z hz
    have hdivp : Tendsto (fun r ↦ uR (r, z) * |f (r, z)| ^ p * r ^ α / p) (𝓝[>] 0) (𝓝 (0 / p)) :=
      hz.div_const p
    rw [zero_div] at hdivp
    refine hdivp.congr fun r ↦ ?_; ring
  have htop' : ∀ᵐ z : ℝ,
      Tendsto (fun r ↦ uR (r, z) * (|f (r, z)| ^ p / p) * r ^ α) atTop (𝓝 0) := by
    filter_upwards [htop] with z hz
    have hdivp : Tendsto (fun r ↦ uR (r, z) * |f (r, z)| ^ p * r ^ α / p) atTop (𝓝 (0 / p)) :=
      hz.div_const p
    rw [zero_div] at hdivp
    refine hdivp.congr fun r ↦ ?_; ring
  have hmain := weighted_transport_comp_eq (hasDerivAt_abs_rpow_div hp) huR huZ hf hdiv
    hr1 hint_r2 hr3 hz0 hz1 hint_z2 h0' htop'
  have hrhs : ∫ q, radialStrain uR q * (|f q| ^ p / p) ∂(meridionalMeasure α) =
      (∫ q, radialStrain uR q * |f q| ^ p ∂(meridionalMeasure α)) / p := by
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_); ring
  rw [hmain, hrhs]
  ring

/-! ### 2. Convex renormalization `Φ_ε` and almost-everywhere half-power chain rule -/

/-- Second derivative $\Phi_\varepsilon''(s) = p(p - 1)(s^2 + \varepsilon^2)^{(p - 2)/2}$ of the
smooth even convex renormalization of $|s|^p$ for $1 < p < 2$. -/
def convexRenormDeriv2 (p ε s : ℝ) : ℝ :=
  p * (p - 1) * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)

@[simp, grind =]
lemma convexRenormDeriv2_apply (p ε s : ℝ) :
    convexRenormDeriv2 p ε s = p * (p - 1) * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) := by
  rfl

/-- First derivative $\Phi_\varepsilon'(s) = \int_0^s \Phi_\varepsilon''(u)\,du$ of the smooth
even convex renormalization of $|s|^p$. -/
def convexRenormDeriv (p ε s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, convexRenormDeriv2 p ε u

lemma convexRenormDeriv_def (p ε s : ℝ) :
    convexRenormDeriv p ε s = ∫ u in (0 : ℝ)..s, convexRenormDeriv2 p ε u := by
  rfl

/-- Smooth even convex renormalization
$\Phi_\varepsilon(s) = \int_0^s \Phi_\varepsilon'(u)\,du$ of $|s|^p$ satisfying
$\Phi_\varepsilon(0) = \Phi_\varepsilon'(0) = 0$. -/
def convexRenorm (p ε s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, convexRenormDeriv p ε u

lemma convexRenorm_def (p ε s : ℝ) :
    convexRenorm p ε s = ∫ u in (0 : ℝ)..s, convexRenormDeriv p ε u := by
  rfl

@[simp]
lemma convexRenormDeriv_zero (p ε : ℝ) : convexRenormDeriv p ε 0 = 0 := by
  rw [convexRenormDeriv_def, intervalIntegral.integral_same]

@[simp]
lemma convexRenorm_zero (p ε : ℝ) : convexRenorm p ε 0 = 0 := by
  rw [convexRenorm_def, intervalIntegral.integral_same]

lemma convexRenormDeriv2_neg (p ε s : ℝ) :
    convexRenormDeriv2 p ε (-s) = convexRenormDeriv2 p ε s := by
  simp [convexRenormDeriv2_apply]

lemma convexRenormDeriv_neg (p ε s : ℝ) :
    convexRenormDeriv p ε (-s) = -convexRenormDeriv p ε s := by
  rw [convexRenormDeriv_def, convexRenormDeriv_def]
  calc
    ∫ u in (0 : ℝ)..(-s), convexRenormDeriv2 p ε u
      = ∫ u in (0 : ℝ)..(-s), convexRenormDeriv2 p ε (-u) :=
          intervalIntegral.integral_congr fun u _ ↦ (convexRenormDeriv2_neg p ε u).symm
    _ = ∫ u in -(-s)..(-0), convexRenormDeriv2 p ε u :=
          intervalIntegral.integral_comp_neg (f := convexRenormDeriv2 p ε)
    _ = -∫ u in (0 : ℝ)..s, convexRenormDeriv2 p ε u := by
          rw [neg_neg, neg_zero, intervalIntegral.integral_symm]

lemma convexRenorm_neg (p ε s : ℝ) : convexRenorm p ε (-s) = convexRenorm p ε s := by
  rw [convexRenorm_def, convexRenorm_def]
  calc
    ∫ u in (0 : ℝ)..(-s), convexRenormDeriv p ε u
      = -∫ u in (0 : ℝ)..(-s), convexRenormDeriv p ε (-u) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun u _ ↦ by
            rw [convexRenormDeriv_neg, neg_neg]
    _ = -∫ u in -(-s)..(-0), convexRenormDeriv p ε u := by
          rw [intervalIntegral.integral_comp_neg (f := convexRenormDeriv p ε)]
    _ = ∫ u in (0 : ℝ)..s, convexRenormDeriv p ε u := by
          rw [neg_neg, neg_zero, intervalIntegral.integral_symm, neg_neg]

/-- Continuity of $\Phi_\varepsilon''$ on $\mathbb{R}$ for $\varepsilon > 0$. -/
theorem continuous_convexRenormDeriv2 {p ε : ℝ} (hε : 0 < ε) :
    Continuous (convexRenormDeriv2 p ε) := by
  have hpos : ∀ s : ℝ, s ^ 2 + ε ^ 2 ≠ 0 := fun s ↦ by positivity
  refine continuous_const.mul ?_
  exact ((continuous_pow 2).add continuous_const).rpow_const fun s ↦ Or.inl (hpos s)

/-- Fundamental theorem of calculus for $\Phi_\varepsilon'$:
$(\Phi_\varepsilon')'(s) = \Phi_\varepsilon''(s)$ for all $s \in \mathbb{R}$ and
$\varepsilon > 0$. -/
theorem hasDerivAt_convexRenormDeriv {p ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (convexRenormDeriv p ε) (convexRenormDeriv2 p ε s) s := by
  have hc := continuous_convexRenormDeriv2 (p := p) hε
  have hfun : convexRenormDeriv p ε = fun u ↦ ∫ x in (0 : ℝ)..u, convexRenormDeriv2 p ε x :=
    funext (convexRenormDeriv_def p ε)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt

/-- Continuity of $\Phi_\varepsilon'$ on $\mathbb{R}$ for $\varepsilon > 0$. -/
theorem continuous_convexRenormDeriv {p ε : ℝ} (hε : 0 < ε) :
    Continuous (convexRenormDeriv p ε) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_convexRenormDeriv hε s).continuousAt

/-- Fundamental theorem of calculus for $\Phi_\varepsilon$:
$(\Phi_\varepsilon)'(s) = \Phi_\varepsilon'(s)$ for all $s \in \mathbb{R}$ and
$\varepsilon > 0$. -/
theorem hasDerivAt_convexRenorm {p ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (convexRenorm p ε) (convexRenormDeriv p ε s) s := by
  have hc := continuous_convexRenormDeriv (p := p) hε
  have hfun : convexRenorm p ε = fun u ↦ ∫ x in (0 : ℝ)..u, convexRenormDeriv p ε x :=
    funext (convexRenorm_def p ε)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt

/-- Positivity of $\Phi_\varepsilon''(s)$ for $p > 1$ and $\varepsilon > 0$. -/
theorem convexRenormDeriv2_pos {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (s : ℝ) :
    0 < convexRenormDeriv2 p ε s := by
  rw [convexRenormDeriv2_apply]
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hbase : 0 < s ^ 2 + ε ^ 2 := by positivity
  exact mul_pos (mul_pos hp0 hp1) (Real.rpow_pos_of_pos hbase _)

/-- Nonnegativity of $\Phi_\varepsilon'(s)$ for $s \ge 0$, $p > 1$, and $\varepsilon > 0$. -/
theorem convexRenormDeriv_nonneg {p ε s : ℝ} (hp : 1 < p) (hε : 0 < ε) (hs : 0 ≤ s) :
    0 ≤ convexRenormDeriv p ε s := by
  rw [convexRenormDeriv_def]
  exact intervalIntegral.integral_nonneg hs fun u _ ↦ (convexRenormDeriv2_pos hp hε u).le

/-- Nonnegativity of $\Phi_\varepsilon(s)$ on $\mathbb{R}$ for $p > 1$ and $\varepsilon > 0$. -/
theorem convexRenorm_nonneg {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (s : ℝ) :
    0 ≤ convexRenorm p ε s := by
  rcases le_total 0 s with hs | hs
  · rw [convexRenorm_def]
    exact intervalIntegral.integral_nonneg hs fun u hu ↦ convexRenormDeriv_nonneg hp hε hu.1
  · rw [← convexRenorm_neg, convexRenorm_def]
    exact intervalIntegral.integral_nonneg (neg_nonneg.mpr hs) fun u hu ↦
      convexRenormDeriv_nonneg hp hε hu.1

private lemma abs_sq_rpow_half_sub_two {p s : ℝ} (hs : s ≠ 0) :
    (s ^ 2) ^ ((p - 2) / 2) = |s| ^ (p - 2) := by
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  rw [← sq_abs, ← Real.rpow_natCast |s| 2, ← Real.rpow_mul hs_pos.le]
  congr 1
  push_cast
  ring

/-- Upper bound $\Phi_\varepsilon''(s) / p \le (p - 1)|s|^{p - 2}$ for $1 < p < 2$,
$\varepsilon > 0$, and $s \ne 0$. -/
theorem convexRenormDeriv2_le_abs_rpow {p ε s : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hε : 0 < ε)
    (hs : s ≠ 0) :
    convexRenormDeriv2 p ε s / p ≤ (p - 1) * |s| ^ (p - 2) := by
  have hp0 : 0 < p := by linarith
  have hexp : (p - 2) / 2 ≤ 0 := by linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hle : s ^ 2 ≤ s ^ 2 + ε ^ 2 := by linarith [sq_pos_of_pos hε]
  have hrpow : (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2) ≤ (s ^ 2) ^ ((p - 2) / 2) :=
    Real.rpow_le_rpow_of_nonpos hs2 hle hexp
  rw [abs_sq_rpow_half_sub_two hs] at hrpow
  rw [convexRenormDeriv2_apply, mul_assoc, mul_div_cancel_left₀ _ hp0.ne']
  exact mul_le_mul_of_nonneg_left hrpow (by linarith)

/-- Monotonicity of $\Phi_\varepsilon''(s)$ as $\varepsilon \downarrow 0$ for $1 < p < 2$. -/
theorem convexRenormDeriv2_antitone {p ε₁ ε₂ : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (s : ℝ) :
    convexRenormDeriv2 p ε₂ s ≤ convexRenormDeriv2 p ε₁ s := by
  rw [convexRenormDeriv2_apply, convexRenormDeriv2_apply]
  have hpos : 0 < s ^ 2 + ε₁ ^ 2 := by positivity
  have hle : s ^ 2 + ε₁ ^ 2 ≤ s ^ 2 + ε₂ ^ 2 := by nlinarith
  have hrpow : (s ^ 2 + ε₂ ^ 2) ^ ((p - 2) / 2) ≤ (s ^ 2 + ε₁ ^ 2) ^ ((p - 2) / 2) :=
    Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  exact mul_le_mul_of_nonneg_left hrpow (by nlinarith)

/-- First-derivative bound $|\Phi_\varepsilon'(s)| \le p |s|^{p - 1}$ for $1 < p < 2$ and
$\varepsilon > 0$. -/
theorem abs_convexRenormDeriv_le {p ε : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hε : 0 < ε) (s : ℝ) :
    |convexRenormDeriv p ε s| ≤ p * |s| ^ (p - 1) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → convexRenormDeriv p ε t ≤ p * t ^ (p - 1) by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg (convexRenormDeriv_nonneg hp1 hε hs), abs_of_nonneg hs]
      exact hnonneg s hs
    · rw [← abs_neg, ← convexRenormDeriv_neg,
        abs_of_nonneg (convexRenormDeriv_nonneg hp1 hε (neg_nonneg.mpr hs)),
        abs_of_nonpos hs]
      exact hnonneg (-s) (neg_nonneg.mpr hs)
  intro t ht
  have hp0 : 0 < p := by linarith
  have hint_lhs : IntervalIntegrable (convexRenormDeriv2 p ε) volume 0 t :=
    (continuous_convexRenormDeriv2 hε).intervalIntegrable 0 t
  have hint_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (p - 2)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rhs : IntervalIntegrable (fun u : ℝ ↦ p * (p - 1) * u ^ (p - 2)) volume 0 t :=
    hint_rpow.const_mul (p * (p - 1))
  have hle_int : ∫ u in (0 : ℝ)..t, convexRenormDeriv2 p ε u ≤
      ∫ u in (0 : ℝ)..t, p * (p - 1) * u ^ (p - 2) := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_mono_ae (hint_lhs.1) (hint_rhs.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    have hbd := convexRenormDeriv2_le_abs_rpow hp1 hp2 hε hu_pos.ne'
    rw [abs_of_pos hu_pos] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd hp0.le
    rwa [mul_div_cancel₀ _ hp0.ne', ← mul_assoc] at hmul
  have heval : ∫ u in (0 : ℝ)..t, p * (p - 1) * u ^ (p - 2) = p * t ^ (p - 1) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    have hexp : p - 2 + 1 = p - 1 := by ring
    rw [hexp, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
    field_simp [show p - 1 ≠ 0 by linarith]
  rw [convexRenormDeriv_def]
  linarith

/-- Product bound $s \Phi_\varepsilon'(s) / p \le |s|^p$ for $1 < p < 2$ and $\varepsilon > 0$. -/
theorem mul_convexRenormDeriv_div_le {p ε : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hε : 0 < ε) (s : ℝ) :
    s * convexRenormDeriv p ε s / p ≤ |s| ^ p := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow hp0.ne']
  · have habs := abs_convexRenormDeriv_le hp1 hp2 hε s
    have h1 : s * convexRenormDeriv p ε s ≤ |s| * (p * |s| ^ (p - 1)) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg s))
    have hpow : |s| * |s| ^ (p - 1) = |s| ^ p := by
      have hpos : 0 < |s| := abs_pos.mpr hs
      conv_lhs => arg 1; rw [← Real.rpow_one |s|]
      rw [← Real.rpow_add hpos]
      congr 1; ring
    have h2 : s * convexRenormDeriv p ε s ≤ p * |s| ^ p :=
      h1.trans_eq (by rw [← hpow]; ring)
    exact (div_le_iff₀ hp0).mpr (by linarith)

/-- Renormalization upper bound $\Phi_\varepsilon(s) \le |s|^p$ for $1 < p < 2$ and
$\varepsilon > 0$. -/
theorem convexRenorm_le_abs_rpow {p ε : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hε : 0 < ε) (s : ℝ) :
    convexRenorm p ε s ≤ |s| ^ p := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → convexRenorm p ε t ≤ t ^ p by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]; exact hnonneg s hs
    · rw [← convexRenorm_neg, abs_of_nonpos hs]; exact hnonneg (-s) (neg_nonneg.mpr hs)
  intro t ht
  have hint_lhs : IntervalIntegrable (convexRenormDeriv p ε) volume 0 t :=
    (continuous_convexRenormDeriv hε).intervalIntegrable 0 t
  have hint_rhs : IntervalIntegrable (fun u : ℝ ↦ p * u ^ (p - 1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
  have hle_int : ∫ u in (0 : ℝ)..t, convexRenormDeriv p ε u ≤
      ∫ u in (0 : ℝ)..t, p * u ^ (p - 1) := by
    refine intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun u hu ↦ ?_
    have hbd := abs_convexRenormDeriv_le hp1 hp2 hε u
    rw [abs_of_nonneg (convexRenormDeriv_nonneg hp1 hε hu.1), abs_of_nonneg hu.1] at hbd
    exact hbd
  have heval : ∫ u in (0 : ℝ)..t, p * u ^ (p - 1) = t ^ p := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    have hexp : p - 1 + 1 = p := by ring
    rw [hexp, Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
    field_simp [show p ≠ 0 by linarith]
  rw [convexRenorm_def]
  linarith

/-- Pointwise limit $\Phi_\varepsilon''(s) / p \to (p - 1)|s|^{p - 2}$ as $\varepsilon \downarrow 0$
for $s \ne 0$. -/
theorem tendsto_convexRenormDeriv2_div {p s : ℝ} (hp1 : 1 < p) (hs : s ≠ 0) :
    Tendsto (fun ε ↦ convexRenormDeriv2 p ε s / p) (𝓝[>] 0) (𝓝 ((p - 1) * |s| ^ (p - 2))) := by
  have hp0 : p ≠ 0 := by linarith
  have hs2 : s ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
  have hc : ContinuousAt (fun ε : ℝ ↦ (p - 1) * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)) 0 :=
    continuousAt_const.mul
      (((continuousAt_const.add (continuous_pow 2).continuousAt)).rpow_const (Or.inl hs2))
  have hlim : Tendsto (fun ε : ℝ ↦ (p - 1) * (s ^ 2 + ε ^ 2) ^ ((p - 2) / 2)) (𝓝[>] 0)
      (𝓝 ((p - 1) * (s ^ 2 + (0 : ℝ) ^ 2) ^ ((p - 2) / 2))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_pow two_ne_zero, add_zero, abs_sq_rpow_half_sub_two hs] at hlim
  refine hlim.congr fun ε ↦ ?_
  rw [convexRenormDeriv2_apply, mul_assoc, mul_div_cancel_left₀ _ hp0]

/-- Pointwise limit $\Phi_\varepsilon'(s) / p \to |s|^{p - 2} s$ as $\varepsilon \downarrow 0$ for
$1 < p < 2$ and all $s \in \mathbb{R}$. -/
theorem tendsto_convexRenormDeriv_div {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (s : ℝ) :
    Tendsto (fun ε ↦ convexRenormDeriv p ε s / p) (𝓝[>] 0) (𝓝 (|s| ^ (p - 2) * s)) := by
  have hpos : ∀ t : ℝ, 0 < t →
      Tendsto (fun ε ↦ convexRenormDeriv p ε t / p) (𝓝[>] 0) (𝓝 (t ^ (p - 1))) := by
    intro t ht
    have hbound_int : IntegrableOn (fun u : ℝ ↦ (p - 1) * u ^ (p - 2)) (Ioc 0 t) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t)
        (by linarith)).const_mul (p - 1)).1
    have hdom : Tendsto (fun ε ↦ ∫ u in Ioc (0 : ℝ) t, convexRenormDeriv2 p ε u / p) (𝓝[>] 0)
        (𝓝 (∫ u in Ioc (0 : ℝ) t, (p - 1) * u ^ (p - 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ ↦ (p - 1) * u ^ (p - 2)) ?_ ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (((continuous_convexRenormDeriv2 hε).div_const p).aestronglyMeasurable)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu_pos : 0 < u := hu.1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (convexRenormDeriv2_pos hp1 hε u).le
          (by linarith))]
        simpa [abs_of_pos hu_pos] using convexRenormDeriv2_le_abs_rpow hp1 hp2 hε hu_pos.ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu_pos : 0 < u := hu.1
        simpa [abs_of_pos hu_pos] using tendsto_convexRenormDeriv2_div hp1 hu_pos.ne'
    have heval : ∫ u in Ioc (0 : ℝ) t, (p - 1) * u ^ (p - 2) = t ^ (p - 1) := by
      rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith))]
      have hexp : p - 2 + 1 = p - 1 := by ring
      rw [hexp, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
      field_simp [show p - 1 ≠ 0 by linarith]
    rw [heval] at hdom
    refine hdom.congr fun ε ↦ ?_
    rw [convexRenormDeriv_def, intervalIntegral.integral_of_le ht.le, integral_div]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have ht := (hpos (-s) (neg_pos.mpr hs)).neg
    have hpow : -((-s) ^ (p - 1)) = |s| ^ (p - 2) * s := by
      rw [abs_of_neg hs]
      have h1 : p - 1 = (p - 2) + 1 := by ring
      rw [h1, Real.rpow_add (neg_pos.mpr hs), Real.rpow_one]; ring
    rw [hpow] at ht
    refine ht.congr fun ε ↦ ?_
    rw [convexRenormDeriv_neg]; ring
  · simp
  · have ht := hpos s hs
    have hpow : s ^ (p - 1) = |s| ^ (p - 2) * s := by
      rw [abs_of_pos hs]
      have h1 : p - 1 = (p - 2) + 1 := by ring
      rw [h1, Real.rpow_add hs, Real.rpow_one]
    rwa [hpow] at ht

/-- Pointwise limit $\Phi_\varepsilon(s) \to |s|^p$ as $\varepsilon \downarrow 0$ for $1 < p < 2$
and all $s \in \mathbb{R}$. -/
theorem tendsto_convexRenorm {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (s : ℝ) :
    Tendsto (fun ε ↦ convexRenorm p ε s) (𝓝[>] 0) (𝓝 (|s| ^ p)) := by
  have hpos : ∀ t : ℝ, 0 < t →
      Tendsto (fun ε ↦ convexRenorm p ε t) (𝓝[>] 0) (𝓝 (t ^ p)) := by
    intro t ht
    have hp0 : 0 < p := by linarith
    have hbound_int : IntegrableOn (fun u : ℝ ↦ p * u ^ (p - 1)) (Ioc 0 t) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t)
        (by linarith)).const_mul p).1
    have hdom : Tendsto (fun ε ↦ ∫ u in Ioc (0 : ℝ) t, convexRenormDeriv p ε u) (𝓝[>] 0)
        (𝓝 (∫ u in Ioc (0 : ℝ) t, p * u ^ (p - 1))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ ↦ p * u ^ (p - 1)) ?_ ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact (continuous_convexRenormDeriv hε).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        simpa [abs_of_pos hu.1] using abs_convexRenormDeriv_le hp1 hp2 hε u
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu_pos : 0 < u := hu.1
        have hlim := (tendsto_convexRenormDeriv_div hp1 hp2 u).const_mul p
        have hval : p * (|u| ^ (p - 2) * u) = p * u ^ (p - 1) := by
          rw [abs_of_pos hu_pos]
          have h1 : p - 1 = (p - 2) + 1 := by ring
          rw [h1, Real.rpow_add hu_pos, Real.rpow_one]
        rw [hval] at hlim
        refine hlim.congr fun ε ↦ ?_
        field_simp [hp0.ne']
    have heval : ∫ u in Ioc (0 : ℝ) t, p * u ^ (p - 1) = t ^ p := by
      rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith))]
      have hexp : p - 1 + 1 = p := by ring
      rw [hexp, Real.zero_rpow hp0.ne', sub_zero]
      field_simp [hp0.ne']
    rw [heval] at hdom
    refine hdom.congr fun ε ↦ ?_
    rw [convexRenorm_def, intervalIntegral.integral_of_le ht.le]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [abs_of_neg hs]
    exact (hpos (-s) (neg_pos.mpr hs)).congr fun ε ↦ convexRenorm_neg p ε s
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [abs_of_pos hs]
    exact hpos s hs

/-! #### Almost-everywhere zero-set derivative vanishing and half-power chain rule -/

private lemma volume_zero_noncrit_eq_zero {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g U) :
    volume {x ∈ U | g x = 0 ∧ deriv g x ≠ 0} = 0 := by
  let A : Set ℝ := {x ∈ U | g x = 0 ∧ deriv g x ≠ 0}
  have hiso : ∀ x ∈ A, ∃ δ > 0, ∀ y ∈ Ioo (x - δ) (x + δ), y ≠ x → g y ≠ 0 := by
    rintro x ⟨hxU, hgx, hdx⟩
    have hd : HasDerivAt g (deriv g x) x := (hg.differentiableAt (hU.mem_nhds hxU)).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    have hne : ∀ᶠ y in 𝓝[≠] x, slope g x y ≠ 0 :=
      hslope.eventually (isOpen_ne.mem_nhds hdx)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨δ, hδ, hball⟩ := hne
    refine ⟨δ, hδ, fun y hy hyx hgy ↦ ?_⟩
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hne0 := hball hdist hyx
    rw [slope_def_field, hgy, hgx, sub_self, zero_div] at hne0
    exact hne0 rfl
  have hcount : A.Countable := by
    have hpair : ∀ x : A, ∃ ab : ℚ × ℚ,
        (ab.1 : ℝ) < x.1 ∧ (x.1 : ℝ) < ab.2 ∧
          ∀ y ∈ A, (ab.1 : ℝ) < y → y < ab.2 → y = x.1 := by
      intro ⟨x, hx⟩
      obtain ⟨δ, hδ, hδ_prop⟩ := hiso x hx
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + δ by linarith)
      refine ⟨(a, b), ha2, hb1, fun y hy hy1 hy2 ↦ ?_⟩
      by_contra hyx
      exact hδ_prop y ⟨by linarith, by linarith⟩ hyx hy.2.1
    choose φ hφ using hpair
    have hinj : Function.Injective φ := by
      intro x₁ x₂ heq
      have hx₁ := hφ x₁
      have hx₂ := hφ x₂
      rw [heq] at hx₁
      exact Subtype.ext (hx₂.2.2 x₁.1 x₁.2 hx₁.1 hx₁.2.1)
    exact (Set.countable_coe_iff.mp (hinj.countable))
  exact hcount.measure_zero volume

/-- For any $C^2$ function $f$ on the meridional half-plane, almost everywhere on
$(0, \infty) \times \mathbb{R}$ either $f(q) \ne 0$ or $|\nabla f(q)|^2 = 0$. -/
theorem ae_ne_zero_or_gradSq2D_eq_zero {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ∀ᵐ q ∂(volume.restrict meridionalHalfPlane), f q ≠ 0 ∨ gradSq2D f q = 0 := by
  have hcont_f : ContinuousOn f meridionalHalfPlane := hf.continuousOn
  have hcont_r : ContinuousOn (partialRho f) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialRho (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hcont_z : ContinuousOn (partialZ f) meridionalHalfPlane := fun q hq ↦
    (contDiffAt_partialZ (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt.continuousWithinAt
  have hmeas_f0 : MeasurableSet {q ∈ meridionalHalfPlane | f q = 0} := by
    have hopen_ne : IsOpen {q ∈ meridionalHalfPlane | f q ≠ 0} :=
      hcont_f.isOpen_inter_preimage isOpen_meridionalHalfPlane isOpen_ne
    have heq : {q ∈ meridionalHalfPlane | f q = 0} =
        meridionalHalfPlane \ {q ∈ meridionalHalfPlane | f q ≠ 0} := by
      ext q; simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_not]; tauto
    rw [heq]
    exact measurableSet_meridionalHalfPlane.diff hopen_ne.measurableSet
  have hmeas_Sr : MeasurableSet {q ∈ meridionalHalfPlane | f q = 0 ∧ partialRho f q ≠ 0} := by
    have hopen_r : IsOpen {q ∈ meridionalHalfPlane | partialRho f q ≠ 0} :=
      hcont_r.isOpen_inter_preimage isOpen_meridionalHalfPlane isOpen_ne
    have heq : {q ∈ meridionalHalfPlane | f q = 0 ∧ partialRho f q ≠ 0} =
        {q ∈ meridionalHalfPlane | f q = 0} ∩ {q ∈ meridionalHalfPlane | partialRho f q ≠ 0} := by
      ext q; simp; tauto
    rw [heq]
    exact hmeas_f0.inter hopen_r.measurableSet
  have hmeas_Sz : MeasurableSet {q ∈ meridionalHalfPlane | f q = 0 ∧ partialZ f q ≠ 0} := by
    have hopen_z : IsOpen {q ∈ meridionalHalfPlane | partialZ f q ≠ 0} :=
      hcont_z.isOpen_inter_preimage isOpen_meridionalHalfPlane isOpen_ne
    have heq : {q ∈ meridionalHalfPlane | f q = 0 ∧ partialZ f q ≠ 0} =
        {q ∈ meridionalHalfPlane | f q = 0} ∩ {q ∈ meridionalHalfPlane | partialZ f q ≠ 0} := by
      ext q; simp; tauto
    rw [heq]
    exact hmeas_f0.inter hopen_z.measurableSet
  have hprod : volume.restrict meridionalHalfPlane =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    rw [meridionalHalfPlane_eq_prod, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      Measure.restrict_univ]
  have hSr_zero : volume.restrict meridionalHalfPlane
      {q ∈ meridionalHalfPlane | f q = 0 ∧ partialRho f q ≠ 0} = 0 := by
    rw [hprod, Measure.prod_apply_symm hmeas_Sr]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas_Sr) |>.mpr ?_
    refine Eventually.of_forall fun z ↦ ?_
    have hg : DifferentiableOn ℝ (fun r ↦ f (r, z)) (Ioi (0 : ℝ)) := fun r hr ↦ by
      have hmem : (r, z) ∈ meridionalHalfPlane := (mem_meridionalHalfPlane_iff (r, z)).mpr hr
      have hdiff := (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hmem)).differentiableAt
        (by norm_num)
      exact (hasDerivAt_partialRho_slice hdiff).differentiableAt.differentiableWithinAt
    have hset : (fun r ↦ (r, z)) ⁻¹' {q ∈ meridionalHalfPlane | f q = 0 ∧ partialRho f q ≠ 0} =
        {r ∈ Ioi (0 : ℝ) | f (r, z) = 0 ∧ deriv (fun r' ↦ f (r', z)) r ≠ 0} := by
      ext r; simp [mem_meridionalHalfPlane_iff, partialRho_def]
    dsimp only
    rw [hset, Measure.restrict_apply' measurableSet_Ioi]
    have hsub : {r ∈ Ioi (0 : ℝ) | f (r, z) = 0 ∧ deriv (fun r' ↦ f (r', z)) r ≠ 0} ⊆
        Ioi (0 : ℝ) := fun _ hr ↦ hr.1
    rw [inter_eq_left.mpr hsub]
    exact volume_zero_noncrit_eq_zero isOpen_Ioi hg
  have hSz_zero : volume.restrict meridionalHalfPlane
      {q ∈ meridionalHalfPlane | f q = 0 ∧ partialZ f q ≠ 0} = 0 := by
    rw [hprod, Measure.prod_apply hmeas_Sz]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas_Sz) |>.mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hg : DifferentiableOn ℝ (fun z ↦ f (r, z)) univ := fun z _ ↦ by
      have hmem : (r, z) ∈ meridionalHalfPlane := (mem_meridionalHalfPlane_iff (r, z)).mpr hr
      have hdiff := (hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hmem)).differentiableAt
        (by norm_num)
      exact (hasDerivAt_partialZ_slice hdiff).differentiableAt.differentiableWithinAt
    have hset : Prod.mk r ⁻¹' {q ∈ meridionalHalfPlane | f q = 0 ∧ partialZ f q ≠ 0} =
        {z ∈ (univ : Set ℝ) | f (r, z) = 0 ∧ deriv (fun z' ↦ f (r, z')) z ≠ 0} := by
      ext z; simp [mem_meridionalHalfPlane_iff, hr, partialZ_def]
    rw [hset]
    exact volume_zero_noncrit_eq_zero isOpen_univ hg
  have hae_r : ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      q ∉ {q ∈ meridionalHalfPlane | f q = 0 ∧ partialRho f q ≠ 0} :=
    compl_mem_ae_iff.mpr (by simpa using hSr_zero)
  have hae_z : ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      q ∉ {q ∈ meridionalHalfPlane | f q = 0 ∧ partialZ f q ≠ 0} :=
    compl_mem_ae_iff.mpr (by simpa using hSz_zero)
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane, hae_r, hae_z] with q hq hr hz
  by_cases hfq : f q = 0
  · right
    have hfr : partialRho f q = 0 := by
      by_contra hne; exact hr ⟨hq, hfq, hne⟩
    have hfz : partialZ f q = 0 := by
      by_contra hne; exact hz ⟨hq, hfq, hne⟩
    simp [gradSq2D_apply, hfr, hfz]
  · exact Or.inl hfq

private lemma hasDerivAt_halfPower_of_zero_deriv_zero {p x₀ : ℝ} (hp : 1 < p) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g x₀) (hg0 : g x₀ = 0) (hdg0 : deriv g x₀ = 0) :
    HasDerivAt (fun x : ℝ ↦ |g x| ^ (p / 2)) 0 x₀ := by
  have hg1 : ContDiffAt ℝ 1 (deriv g) x₀ := by
    have h := (hg.fderiv_right (m := 1) (by norm_num)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
    refine h.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦ by simp
  have hdg_diff : DifferentiableAt ℝ (deriv g) x₀ := hg1.differentiableAt one_ne_zero
  have hdg_bound : ∀ᶠ y in 𝓝 x₀, |deriv g y| ≤ (|deriv (deriv g) x₀| + 1) * |y - x₀| := by
    have ho := (hasDerivAt_iff_isLittleO.mp hdg_diff.hasDerivAt).bound zero_lt_one
    filter_upwards [ho] with y hy
    rw [hdg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, smul_eq_mul] at hy
    have htri := abs_sub_abs_le_abs_sub (deriv g y) ((y - x₀) * deriv (deriv g) x₀)
    rw [abs_mul] at htri
    nlinarith [abs_nonneg (y - x₀), abs_nonneg (deriv (deriv g) x₀)]
  have hg_diff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω))).mono fun y hy ↦
      hy.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hg_diff_ev.and hdg_bound)
  let M : ℝ := |deriv (deriv g) x₀| + 1
  have hM_pos : 0 < M := by positivity
  have hquad : ∀ y ∈ Metric.ball x₀ δ, |g y| ≤ M * |y - x₀| ^ 2 := by
    intro y hy
    rcases lt_trichotomy y x₀ with hyx | rfl | hyx
    · have hsub : Icc y x₀ ⊆ Metric.ball x₀ δ := fun c hc ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have hcont : ContinuousOn g (Icc y x₀) := fun c hc ↦
        (hball (hsub hc)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Ioo y x₀) := fun c hc ↦
        (hball (hsub (Ioo_subset_Icc_self hc))).1.differentiableWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hyx hcont hdiff
      have hcmem : c ∈ Metric.ball x₀ δ := hsub (Ioo_subset_Icc_self hc)
      have hcb : |deriv g c| ≤ M * |c - x₀| := (hball hcmem).2
      have hgy : g y = -(deriv g c * (x₀ - y)) := by
        have hne : x₀ - y ≠ 0 := by linarith
        rw [hg0, zero_sub] at hmv
        have := (eq_div_iff hne).mp hmv
        linarith
      have hc_le : |c - x₀| ≤ |y - x₀| := by
        rw [abs_of_neg (by linarith [hc.2]), abs_of_neg (by linarith)]
        linarith [hc.1]
      calc |g y| = |deriv g c| * |x₀ - y| := by rw [hgy, abs_neg, abs_mul]
        _ = |deriv g c| * |y - x₀| := by rw [abs_sub_comm]
        _ ≤ (M * |c - x₀|) * |y - x₀| := mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
        _ ≤ (M * |y - x₀|) * |y - x₀| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hM_pos.le)
            (abs_nonneg _)
        _ = M * |y - x₀| ^ 2 := by ring
    · simp [hg0]
    · have hsub : Icc x₀ y ⊆ Metric.ball x₀ δ := fun c hc ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have hcont : ContinuousOn g (Icc x₀ y) := fun c hc ↦
        (hball (hsub hc)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Ioo x₀ y) := fun c hc ↦
        (hball (hsub (Ioo_subset_Icc_self hc))).1.differentiableWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hyx hcont hdiff
      have hcmem : c ∈ Metric.ball x₀ δ := hsub (Ioo_subset_Icc_self hc)
      have hcb : |deriv g c| ≤ M * |c - x₀| := (hball hcmem).2
      have hgy : g y = deriv g c * (y - x₀) := by
        have hne : y - x₀ ≠ 0 := by linarith
        rw [hg0, sub_zero] at hmv
        exact ((eq_div_iff hne).mp hmv).symm
      have hc_le : |c - x₀| ≤ |y - x₀| := by
        rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith)]
        linarith [hc.2]
      calc |g y| = |deriv g c| * |y - x₀| := by rw [hgy, abs_mul]
        _ ≤ (M * |c - x₀|) * |y - x₀| := mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
        _ ≤ (M * |y - x₀|) * |y - x₀| := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hM_pos.le)
            (abs_nonneg _)
        _ = M * |y - x₀| ^ 2 := by ring
  rw [hasDerivAt_iff_tendsto_slope]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlim : Tendsto (fun y : ℝ ↦ M ^ (p / 2) * |y - x₀| ^ (p - 1)) (𝓝[≠] x₀) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦ M ^ (p / 2) * |y - x₀| ^ (p - 1)) x₀ :=
      continuousAt_const.mul
        ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.rpow_const
          (Or.inr hp1.le))
    have ht : Tendsto (fun y : ℝ ↦ M ^ (p / 2) * |y - x₀| ^ (p - 1)) (𝓝[≠] x₀)
        (𝓝 (M ^ (p / 2) * |x₀ - x₀| ^ (p - 1))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [sub_self, abs_zero, Real.zero_rpow hp1.ne', mul_zero] at ht
  refine squeeze_zero_norm' ?_ hlim
  have hmem : Metric.ball x₀ δ ∈ 𝓝[≠] x₀ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ)
  filter_upwards [hmem, self_mem_nhdsWithin] with y hy (hyx : y ≠ x₀)
  have hsub_pos : 0 < |y - x₀| := abs_pos.mpr (sub_ne_zero.mpr hyx)
  have hrp : |g y| ^ (p / 2) ≤ M ^ (p / 2) * |y - x₀| ^ p := by
    calc |g y| ^ (p / 2) ≤ (M * |y - x₀| ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (abs_nonneg _) (hquad y hy) (by linarith)
      _ = M ^ (p / 2) * (|y - x₀| ^ 2) ^ (p / 2) :=
          Real.mul_rpow hM_pos.le (sq_nonneg _)
      _ = M ^ (p / 2) * |y - x₀| ^ p := by
          rw [← Real.rpow_natCast |y - x₀| 2, ← Real.rpow_mul hsub_pos.le]
          congr 2; push_cast; ring
  rw [slope_def_field, hg0, abs_zero, Real.zero_rpow (by linarith : p / 2 ≠ 0), sub_zero,
    Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |g y| ^ (p / 2) / |y - x₀| ≤ (M ^ (p / 2) * |y - x₀| ^ p) / |y - x₀| :=
        div_le_div_of_nonneg_right hrp hsub_pos.le
    _ = M ^ (p / 2) * |y - x₀| ^ (p - 1) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hsub_pos.ne']

/-- Almost-everywhere half-power chain rule for $C^2$ functions on $(0, \infty) \times \mathbb{R}$
and all $p > 1$:
$\frac{4(p - 1)}{p^2} |\nabla |f|^{p/2}|^2 = (p - 1)|f|^{p - 2} |\nabla f|^2$ almost everywhere. -/
theorem gradSq2D_halfPower_ae_eq {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ∀ᵐ q ∂(volume.restrict meridionalHalfPlane),
      (4 * (p - 1) / p ^ 2) * gradSq2D (halfPower p f) q =
        (p - 1) * |f q| ^ (p - 2) * gradSq2D f q := by
  have hp0 : p ≠ 0 := by linarith
  filter_upwards [ae_restrict_mem measurableSet_meridionalHalfPlane,
    ae_ne_zero_or_gradSq2D_eq_zero hf] with q hq hcase
  have hfq_cd : ContDiffAt ℝ 2 f q := hf.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)
  have hfq_diff : DifferentiableAt ℝ f q := hfq_cd.differentiableAt (by norm_num)
  have hhp_r : (fun r ↦ halfPower p f (r, q.2)) = (fun x : ℝ ↦ |x| ^ (p / 2)) ∘
      fun r ↦ f (r, q.2) := funext fun r ↦ halfPower_apply p f (r, q.2)
  have hhp_z : (fun z ↦ halfPower p f (q.1, z)) = (fun x : ℝ ↦ |x| ^ (p / 2)) ∘
      fun z ↦ f (q.1, z) := funext fun z ↦ halfPower_apply p f (q.1, z)
  rcases hcase with hne | hgrad0
  · have habs_pos : 0 < |f q| := abs_pos.mpr hne
    have hpow_sq : (|f q| ^ (p / 2 - 1)) ^ 2 = |f q| ^ (p - 2) := by
      rw [← Real.rpow_natCast (|f q| ^ (p / 2 - 1)) 2, ← Real.rpow_mul habs_pos.le]
      congr 1; push_cast; ring
    have hd_abs : ∃ sgn : ℝ, sgn ^ 2 = 1 ∧
        HasDerivAt (fun x : ℝ ↦ |x| ^ (p / 2)) (sgn * (p / 2) * |f q| ^ (p / 2 - 1)) (f q) := by
      rcases lt_or_gt_of_ne hne with hs | hs
      · refine ⟨-1, by norm_num, ?_⟩
        have hneg : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (f q)] fun x ↦ (-x) ^ (p / 2) :=
          Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
        have hd := (Real.hasDerivAt_rpow_const (x := -f q) (p := p / 2)
          (Or.inl (neg_pos.mpr hs).ne')).comp (f q) (hasDerivAt_id (f q)).neg
        refine (hd.congr_of_eventuallyEq hneg).congr_deriv ?_
        rw [abs_of_neg hs]; ring
      · refine ⟨1, by norm_num, ?_⟩
        have hpos : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (f q)] fun x ↦ x ^ (p / 2) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
        have hd := Real.hasDerivAt_rpow_const (x := f q) (p := p / 2) (Or.inl hs.ne')
        refine (hd.congr_of_eventuallyEq hpos).congr_deriv ?_
        rw [abs_of_pos hs]; ring
    obtain ⟨sgn, hsgn, hd_abs⟩ := hd_abs
    have hpr : partialRho (halfPower p f) q =
        sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialRho f q := by
      rw [partialRho_def, hhp_r]
      exact (hd_abs.comp q.1 (hasDerivAt_partialRho_slice hfq_diff)).deriv
    have hpz : partialZ (halfPower p f) q =
        sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialZ f q := by
      rw [partialZ_def, hhp_z]
      exact (hd_abs.comp q.2 (hasDerivAt_partialZ_slice hfq_diff)).deriv
    rw [gradSq2D_apply, gradSq2D_apply, hpr, hpz]
    calc
      (4 * (p - 1) / p ^ 2) *
          ((sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialRho f q) ^ 2 +
            (sgn * (p / 2) * |f q| ^ (p / 2 - 1) * partialZ f q) ^ 2)
        = (4 * (p - 1) / p ^ 2) * (p ^ 2 / 4) * sgn ^ 2 *
            (|f q| ^ (p / 2 - 1)) ^ 2 * (partialRho f q ^ 2 + partialZ f q ^ 2) := by ring
      _ = (p - 1) * |f q| ^ (p - 2) * (partialRho f q ^ 2 + partialZ f q ^ 2) := by
          rw [hsgn, hpow_sq]; field_simp [hp0]
  · have hsum0 : partialRho f q ^ 2 + partialZ f q ^ 2 = 0 := by
      rwa [gradSq2D_apply] at hgrad0
    have hfr0 : partialRho f q = 0 := by
      nlinarith [sq_nonneg (partialRho f q), sq_nonneg (partialZ f q)]
    have hfz0 : partialZ f q = 0 := by
      nlinarith [sq_nonneg (partialRho f q), sq_nonneg (partialZ f q)]
    by_cases hfq0 : f q = 0
    · have hcd_r : ContDiffAt ℝ 2 (fun r ↦ f (r, q.2)) q.1 :=
        hfq_cd.comp q.1 (contDiffAt_id.prodMk contDiffAt_const)
      have hcd_z : ContDiffAt ℝ 2 (fun z ↦ f (q.1, z)) q.2 :=
        hfq_cd.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)
      have hpr0 : partialRho (halfPower p f) q = 0 := by
        rw [partialRho_def, hhp_r]
        exact (hasDerivAt_halfPower_of_zero_deriv_zero hp hcd_r hfq0
          (by rwa [partialRho_def] at hfr0)).deriv
      have hpz0 : partialZ (halfPower p f) q = 0 := by
        rw [partialZ_def, hhp_z]
        exact (hasDerivAt_halfPower_of_zero_deriv_zero hp hcd_z hfq0
          (by rwa [partialZ_def] at hfz0)).deriv
      rw [gradSq2D_apply, hpr0, hpz0, hgrad0]; ring
    · have hd_abs : DifferentiableAt ℝ (fun x : ℝ ↦ |x| ^ (p / 2)) (f q) := by
        rcases lt_or_gt_of_ne hfq0 with hs | hs
        · have hneg : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (f q)] fun x ↦ (-x) ^ (p / 2) :=
            Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
          have hd := (Real.hasDerivAt_rpow_const (x := -f q) (p := p / 2)
            (Or.inl (neg_pos.mpr hs).ne')).comp (f q) (hasDerivAt_id (f q)).neg
          exact (hd.congr_of_eventuallyEq hneg).differentiableAt
        · have hpos : (fun x : ℝ ↦ |x| ^ (p / 2)) =ᶠ[𝓝 (f q)] fun x ↦ x ^ (p / 2) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
          exact ((Real.hasDerivAt_rpow_const (x := f q) (p := p / 2)
            (Or.inl hs.ne')).congr_of_eventuallyEq hpos).differentiableAt
      have hpr0 : partialRho (halfPower p f) q = 0 := by
        rw [partialRho_def, hhp_r]
        have hd := (hd_abs.hasDerivAt.comp q.1 (hasDerivAt_partialRho_slice hfq_diff)).deriv
        rw [hfr0, mul_zero] at hd
        exact hd
      have hpz0 : partialZ (halfPower p f) q = 0 := by
        rw [partialZ_def, hhp_z]
        have hd := (hd_abs.hasDerivAt.comp q.2 (hasDerivAt_partialZ_slice hfq_diff)).deriv
        rw [hfz0, mul_zero] at hd
        exact hd
      rw [gradSq2D_apply, hpr0, hpz0, hgrad0]; ring

end Papers.arxiv_2605_01875
