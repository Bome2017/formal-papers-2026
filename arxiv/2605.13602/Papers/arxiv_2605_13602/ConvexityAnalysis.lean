module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Abeyaratne, Roberto Paroni, Marco
   Picchi Scardaoni, "Surface Growth Driven by an Optimality Criterion", arXiv:2605.13602 (v1),
   https://arxiv.org/abs/2605.13602v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2605_13602.VariationalGrowth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexity and Regularization Analysis of Mean Compliance under Surface Growth

Formalization of the cross-sectional mean compliance densities, integral-level compliance
reductions, dimensionless scalings, second-derivative convexity criteria, numerical non-convexity
benchmarks, zero-absorption submass specialization, quadratic minimizing-movement regularization,
and uniform growth under constant bending moment for the three prestrain regimes studied in
Section 4 of Abeyaratne, Paroni, and Picchi Scardaoni.

## Main declarations

- `uniformLoadMoment`, `deriv_uniformLoadMoment`, `deriv2_uniformLoadMoment`: bending moment
  $M(x) = \frac{p}{2}(\ell - x)^2$ induced by a uniform transverse load $p$ and its derivatives
  and free-end boundary conditions.
- `baselineComplianceDensity`, `baselineComplianceDensity_eq_strain_energy`,
  `multiLayerMeanCompliance_zero_prestrain_eq`, `strictConvexOn_baselineComplianceDensity`:
  stress-free baseline compliance density $12 M^2 / (E h^3)$, integral reduction `\label{Ccase1}`,
  and strict convexity on $(0, \infty)$.
- `axialPrestrainDensity`, `axialPrestrainDensity_eq_multiLayer_energy`,
  `multiLayerMeanCompliance_const_axialPrestrain_eq`, `dimlessAxialCompliance`,
  `convexOn_axialPrestrainDensity_iff_dimless`, `deriv2_dimlessAxialCompliance_eq`,
  `dimlessAxialCompliance_deriv2_nonpos_iff`:
  constant-prestrain compliance density, integral reduction `\label{C1}`, dimensionless reduction
  $f(\hbar)$ and convexity equivalence, exact second derivative, and exact non-convexity interval.
- `benchmark_neg_prestrain_deriv2_at_one`, `benchmark_pos_prestrain_nonconvex`,
  `benchmark_neg_prestrain_zero_absorption`: loss of convexity and global minimum $f''(1) = -8/9$
  at $\varepsilon^p = -0.01$, benchmark evaluation at $\varepsilon^p = 0.01$, and zero material
  absorption under the submass constraint.
- `dimlessAxialCompliance_deriv2_ge`, `strictConvexOn_regularizedAxialDensity`: uniform lower
  bound $f''(\hbar) \ge -\frac{9}{2}(2\eta + 1)^2$ for $\hbar \ge 1$ and strict convexity of the
  $\frac{1}{2\tau}(h - h_{\mathrm{prev}})^2$-regularized compliance density for small $\tau > 0$.
- `precurvatureDensity`, `precurvatureDensity_eq_oneLayer_energy`,
  `oneLayerMeanCompliance_const_precurvature_eq`, `dimlessCurvatureCompliance`,
  `deriv2_dimlessCurvatureCompliance_eq`, `deriv2_dimlessCurvatureCompliance_pos`,
  `strictConvexOn_precurvatureDensity`, `uniformGrowth_isGrowthMinimizer_precurvature`,
  `uniformGrowth_isRegularizedMinimizer_precurvature`: constant-precurvature first-step compliance
  density, integral reduction `\label{C12}`, dimensionless reduction $g(\mu, \hbar)$, positivity
  of $\partial_{\hbar}^2 g(\mu, \hbar)$ for $\hbar \ge 1$, strict convexity on $[h_0, \infty)$, and
  optimality of spatially uniform growth under constant bending moment.

## Source correspondence

- Section 4.1 (`section_00`), equations `\label{M0}` and `\label{Ccase1}`.
- Section 4.2 (`subsection_cbm`), equation `\label{C1}`, dimensionless compliance $f(\hbar)$,
  second-derivative interval analysis, regularized step `\label{prob_disc1_cor}`, and Remark
  `\label{rem3}`.
- Section 4.3, equation `\label{C12}`, dimensionless compliance $g(\mu, \hbar)$, positivity of
  $\partial^2 g / \partial \hbar^2$ for $\hbar \ge 1$, and Section 4.3.1 constant bending moment
  (`arXiv:2605.13602v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_13602

open MeasureTheory Set

/-! ### Auxiliary Calculus Helpers for Scaled Functions -/

private lemma hasDerivAt_linear_sub (ℓ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ℓ - t) (-1) x := by
  have hd : HasDerivAt ((fun _ : ℝ ↦ ℓ) - id) (0 - 1) x :=
    (hasDerivAt_const x ℓ).sub (hasDerivAt_id x)
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

private lemma deriv2_eq_of_hasDerivAt_ne_zero {f f' f'' : ℝ → ℝ}
    (hf : ∀ y ≠ 0, HasDerivAt f (f' y) y)
    (hf' : ∀ y ≠ 0, HasDerivAt f' (f'' y) y)
    {x : ℝ} (hx : x ≠ 0) :
    deriv^[2] f x = f'' x := by
  have heq : deriv f =ᶠ[nhds x] f' :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ (hf y hy).deriv
  have hd2 : HasDerivAt (deriv f) (f'' x) x :=
    (hf' x hx).congr_of_eventuallyEq heq
  simp only [Function.iterate_succ_apply']
  exact hd2.deriv

private lemma hasDerivAt_scaled_div {g f f' : ℝ → ℝ} {c h₀ x : ℝ}
    (hh₀ : h₀ ≠ 0) (hx : x ≠ 0)
    (hg : ∀ y ≠ 0, g y = c * f (y / h₀))
    (hf : ∀ u ≠ 0, HasDerivAt f (f' u) u) :
    HasDerivAt g (c * f' (x / h₀) / h₀) x := by
  have hxu : x / h₀ ≠ 0 := div_ne_zero hx hh₀
  have hlin : HasDerivAt (fun t : ℝ ↦ t / h₀) (1 / h₀) x := by
    simpa using (hasDerivAt_id x).div_const h₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ c * f (t / h₀)) (c * f' (x / h₀) / h₀) x := by
    have h0 := ((hf (x / h₀) hxu).comp x hlin).const_mul c
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  exact hcomp.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun z hz ↦ hg z hz)

private lemma deriv2_scaled_div_eq {g f f' f'' : ℝ → ℝ} {c h₀ x : ℝ}
    (hh₀ : h₀ ≠ 0) (hx : x ≠ 0)
    (hg : ∀ y ≠ 0, g y = c * f (y / h₀))
    (hf : ∀ u ≠ 0, HasDerivAt f (f' u) u)
    (hf' : ∀ u ≠ 0, HasDerivAt f' (f'' u) u) :
    deriv^[2] g x = c * f'' (x / h₀) / h₀ ^ 2 := by
  have h1 : ∀ y ≠ 0, HasDerivAt g (c * f' (y / h₀) / h₀) y :=
    fun y hy ↦ hasDerivAt_scaled_div hh₀ hy hg hf
  have h2 : ∀ y ≠ 0, HasDerivAt (fun t ↦ c * f' (t / h₀) / h₀) (c * f'' (y / h₀) / h₀ ^ 2) y := by
    intro y hy
    have hd := hasDerivAt_scaled_div (c := c) hh₀ hy (fun _ _ ↦ rfl) hf'
    exact (hd.div_const h₀).congr_deriv (by field_simp [hh₀])
  exact @deriv2_eq_of_hasDerivAt_ne_zero g (fun t ↦ c * f' (t / h₀) / h₀)
    (fun t ↦ c * f'' (t / h₀) / h₀ ^ 2) h1 h2 x hx

private lemma deriv2_scaled_div_add_quad_eq {g f f' f'' : ℝ → ℝ} {c h₀ hPrev τ x : ℝ}
    (hh₀ : h₀ ≠ 0) (hτ : τ ≠ 0) (hx : x ≠ 0)
    (hg : ∀ y ≠ 0, g y = c * f (y / h₀))
    (hf : ∀ u ≠ 0, HasDerivAt f (f' u) u)
    (hf' : ∀ u ≠ 0, HasDerivAt f' (f'' u) u) :
    deriv^[2] (fun t ↦ g t + (t - hPrev) ^ 2 / (2 * τ)) x =
      c * f'' (x / h₀) / h₀ ^ 2 + 1 / τ := by
  have hpen1 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (t - hPrev) ^ 2 / (2 * τ))
      ((y - hPrev) / τ) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ ↦ t - hPrev) 1 y := by
      have hd : HasDerivAt (id - fun _ : ℝ ↦ hPrev) (1 - 0) y :=
        (hasDerivAt_id y).sub (hasDerivAt_const y hPrev)
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    exact ((hlin.pow 2).div_const (2 * τ)).congr_deriv (by field_simp [hτ]; ring)
  have hpen2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (t - hPrev) / τ) (1 / τ) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ ↦ t - hPrev) 1 y := by
      have hd : HasDerivAt (id - fun _ : ℝ ↦ hPrev) (1 - 0) y :=
        (hasDerivAt_id y).sub (hasDerivAt_const y hPrev)
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    simpa using hlin.div_const τ
  have h1 : ∀ y ≠ 0, HasDerivAt (fun t ↦ g t + (t - hPrev) ^ 2 / (2 * τ))
      (c * f' (y / h₀) / h₀ + (y - hPrev) / τ) y := by
    intro y hy
    have hd := (hasDerivAt_scaled_div hh₀ hy hg hf).add (hpen1 y)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h2 : ∀ y ≠ 0, HasDerivAt (fun t ↦ c * f' (t / h₀) / h₀ + (t - hPrev) / τ)
      (c * f'' (y / h₀) / h₀ ^ 2 + 1 / τ) y := by
    intro y hy
    have hd0 : HasDerivAt (fun t ↦ c * f' (t / h₀) / h₀) (c * f'' (y / h₀) / h₀ ^ 2) y :=
      ((hasDerivAt_scaled_div (c := c) hh₀ hy (fun _ _ ↦ rfl) hf').div_const h₀).congr_deriv
        (by ring)
    have hd := hd0.add (hpen2 y)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact @deriv2_eq_of_hasDerivAt_ne_zero (fun t ↦ g t + (t - hPrev) ^ 2 / (2 * τ))
    (fun t ↦ c * f' (t / h₀) / h₀ + (t - hPrev) / τ)
    (fun t ↦ c * f'' (t / h₀) / h₀ ^ 2 + 1 / τ) h1 h2 x hx

/-! ### Section 4.1: Baseline Case $\varepsilon_i^p = 0$ and $\kappa_i^p = 0$ -/

/-- Bending moment $M(x) = \frac{p}{2}(\ell - x)^2$ induced in a cantilever beam of length $\ell$
by a uniform transverse load of intensity $p$. -/
noncomputable def uniformLoadMoment (p ℓ x : ℝ) : ℝ :=
  (p / 2) * (ℓ - x) ^ 2

theorem uniformLoadMoment_def (p ℓ x : ℝ) :
    uniformLoadMoment p ℓ x = (p / 2) * (ℓ - x) ^ 2 :=
  rfl

/-- Derivative $M'(x) = -p(\ell - x)$ of the uniform-load bending moment. -/
theorem hasDerivAt_uniformLoadMoment (p ℓ x : ℝ) :
    HasDerivAt (uniformLoadMoment p ℓ) (-p * (ℓ - x)) x := by
  have hpow := (hasDerivAt_linear_sub ℓ x).pow 2
  have hmul := hpow.const_mul (p / 2)
  exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

/-- First derivative $M'(x) = -p(\ell - x)$ of `uniformLoadMoment`. -/
theorem deriv_uniformLoadMoment (p ℓ x : ℝ) :
    deriv (uniformLoadMoment p ℓ) x = -p * (ℓ - x) :=
  (hasDerivAt_uniformLoadMoment p ℓ x).deriv

/-- Second derivative $M''(x) = p$ of `uniformLoadMoment`. -/
theorem deriv2_uniformLoadMoment (p ℓ x : ℝ) :
    deriv^[2] (uniformLoadMoment p ℓ) x = p := by
  have hfn : deriv (uniformLoadMoment p ℓ) = fun t ↦ -p * (ℓ - t) := by
    ext t
    exact deriv_uniformLoadMoment p ℓ t
  have hd : HasDerivAt (fun t : ℝ ↦ -p * (ℓ - t)) p x := by
    have hmul := (hasDerivAt_linear_sub ℓ x).const_mul (-p)
    exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  rw [Function.iterate_succ_apply', Function.iterate_one, hfn]
  exact hd.deriv

/-- Vanishing of the uniform-load bending moment at the free end $x = \ell$: $M(\ell) = 0$. -/
@[simp]
theorem uniformLoadMoment_right (p ℓ : ℝ) :
    uniformLoadMoment p ℓ ℓ = 0 := by
  simp [uniformLoadMoment]

/-- Vanishing of the shear force $-M'(\ell) = 0$ at the free end $x = \ell$. -/
@[simp]
theorem deriv_uniformLoadMoment_right (p ℓ : ℝ) :
    deriv (uniformLoadMoment p ℓ) ℓ = 0 := by
  simp [deriv_uniformLoadMoment]

/-- Cross-sectional mean compliance density $\frac{12 M^2}{E h^3}$ for a beam without prestrain
or precurvature ($\varepsilon_i^p = 0$, $\kappa_i^p = 0$). -/
noncomputable def baselineComplianceDensity (E M h : ℝ) : ℝ :=
  12 * M ^ 2 / (E * h ^ 3)

theorem baselineComplianceDensity_def (E M h : ℝ) :
    baselineComplianceDensity E M h = 12 * M ^ 2 / (E * h ^ 3) :=
  rfl

/-- Equivalence between the cross-sectional strain-energy integral
$E\left(\varepsilon^2 h + \varepsilon \kappa h^2 + \frac{1}{3}\kappa^2 h^3\right)$ evaluated at
the unlayered equilibrium strain and curvature and `baselineComplianceDensity E M h`. -/
theorem baselineComplianceDensity_eq_strain_energy {E M h : ℝ} (hE : E ≠ 0) (hh : h ≠ 0) :
    let ε := homogEquilAxialStrain E M h
    let κ := homogEquilCurvature E M h
    E * (ε ^ 2 * h + ε * κ * h ^ 2 + (1 / 3) * κ ^ 2 * h ^ 3) =
      baselineComplianceDensity E M h := by
  dsimp only
  rw [homogEquilAxialStrain_def, homogEquilCurvature_def, baselineComplianceDensity_def]
  field_simp [hE, hh]
  ring

private lemma hasDerivAt_baselineComplianceDensity {E M h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (baselineComplianceDensity E M) (-36 * M ^ 2 / (E * h ^ 4)) h := by
  by_cases hE : E = 0
  · subst hE
    have hzero : baselineComplianceDensity 0 M = fun _ ↦ 0 := by
      ext t
      simp [baselineComplianceDensity]
    simpa [hzero] using hasDerivAt_const h (0 : ℝ)
  · have hden : E * h ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hh)
    have hd : HasDerivAt (fun t : ℝ ↦ E * t ^ 3) (E * (3 * h ^ 2 * 1)) h :=
      ((hasDerivAt_id h).pow 3).const_mul E
    have hdiv := (hasDerivAt_const h (12 * M ^ 2)).div hd hden
    exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by field_simp [hE, hh]; ring)

/-- Second derivative $\frac{d^2}{dh^2}\left(\frac{12 M^2}{E h^3}\right) = \frac{144 M^2}{E h^5}$
of the baseline compliance density for $h \ne 0$. -/
theorem deriv2_baselineComplianceDensity {E M h : ℝ} (hh : h ≠ 0) :
    deriv^[2] (baselineComplianceDensity E M) h = 144 * M ^ 2 / (E * h ^ 5) := by
  refine @deriv2_eq_of_hasDerivAt_ne_zero (baselineComplianceDensity E M)
    (fun t ↦ -36 * M ^ 2 / (E * t ^ 4)) (fun t ↦ 144 * M ^ 2 / (E * t ^ 5))
    (fun y hy ↦ hasDerivAt_baselineComplianceDensity hy) (fun y hy ↦ ?_) h hh
  by_cases hE : E = 0
  · subst hE
    have hzero : (fun t : ℝ ↦ -36 * M ^ 2 / (0 * t ^ 4)) = fun _ ↦ 0 := by
      ext t
      simp
    simpa [hzero] using hasDerivAt_const y (0 : ℝ)
  · have hden : E * y ^ 4 ≠ 0 := mul_ne_zero hE (pow_ne_zero 4 hy)
    have hd : HasDerivAt (fun t : ℝ ↦ E * t ^ 4) (E * (4 * y ^ 3 * 1)) y :=
      ((hasDerivAt_id y).pow 4).const_mul E
    have hdiv := (hasDerivAt_const y (-36 * M ^ 2)).div hd hden
    exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by field_simp [hE, hy]; ring)

/-- Strict convexity of `baselineComplianceDensity E M` on $(0, \infty)$ whenever $E > 0$ and
$M \ne 0$. -/
theorem strictConvexOn_baselineComplianceDensity {E M : ℝ} (hE : 0 < E) (hM : M ≠ 0) :
    StrictConvexOn ℝ (Ioi 0) (baselineComplianceDensity E M) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · refine continuousOn_const.div ?_ ?_
    · exact continuousOn_const.mul (continuousOn_id.pow 3)
    · intro h hh
      exact mul_ne_zero hE.ne' (pow_ne_zero 3 (ne_of_gt hh))
  · intro h hh
    rw [interior_Ioi] at hh
    rw [deriv2_baselineComplianceDensity (ne_of_gt hh)]
    have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
    exact div_pos (mul_pos (by norm_num) hM2) (mul_pos hE (pow_pos hh 5))

/-- Integral-level baseline compliance identity `\label{Ccase1}`: when $\varepsilon_j^p = 0$ and
$\kappa_j^p = 0$ for all layers, `multiLayerMeanCompliance` at step $i$ equals
$\int_0^\ell \frac{12 M(x)^2}{E h_i(x)^3}\,dx$. -/
theorem multiLayerMeanCompliance_zero_prestrain_eq {E ℓ : ℝ} (hE : E ≠ 0) (hℓ : 0 ≤ ℓ)
    (M : ℝ → ℝ) (hPrevSeq : ℕ → ℝ → ℝ) (i : ℕ) {hᵢ : ℝ → ℝ}
    (hhᵢ : ∀ x ∈ Icc (0 : ℝ) ℓ, hᵢ x ≠ 0) :
    multiLayerMeanCompliance E ℓ M hPrevSeq (fun _ _ ↦ 0) (fun _ _ ↦ 0) i hᵢ =
      ∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (hᵢ x) := by
  rw [multiLayerMeanCompliance_def, meanCompliance_eq_integral_cubic]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hℓ] at hx
  let hUpd := Function.update (fun j ↦ hPrevSeq j x) i (hᵢ x)
  obtain ⟨hε1, hκ1⟩ := multiLayerEquil_const_prestrain E (M x) 0 0 hUpd i
  obtain ⟨hε0, hκ0⟩ := oneLayerEquil_zero_prestrain E (M x) (hUpd 0) (hUpd i)
  have hUpd_i : hUpd i = hᵢ x := by simp [hUpd]
  rw [hε1, hκ1, hε0, hκ0, hUpd_i, complianceDensity_def]
  exact baselineComplianceDensity_eq_strain_energy hE (hhᵢ x hx)

/-! ### Section 4.2: Pure Axial Prestrain Case $\varepsilon_i^p = \varepsilon^p$ and
$\kappa_i^p = 0$ -/

/-- Cross-sectional mean compliance density under constant axial prestrain $\varepsilon_j^p =
\varepsilon^p$ and zero precurvature $\kappa_j^p = 0$ across all accreted layers. -/
noncomputable def axialPrestrainDensity (E M h₀ εp h : ℝ) : ℝ :=
  3 * (E * εp * h₀ ^ 2 + 2 * M) ^ 2 / (E * h ^ 3) -
    E * εp ^ 2 * (2 * h₀ - h) -
    6 * εp * h₀ * (E * εp * h₀ ^ 2 + 2 * M) / h ^ 2 +
    4 * E * εp ^ 2 * h₀ ^ 2 / h

theorem axialPrestrainDensity_def (E M h₀ εp h : ℝ) :
    axialPrestrainDensity E M h₀ εp h =
      3 * (E * εp * h₀ ^ 2 + 2 * M) ^ 2 / (E * h ^ 3) -
        E * εp ^ 2 * (2 * h₀ - h) -
        6 * εp * h₀ * (E * εp * h₀ ^ 2 + 2 * M) / h ^ 2 +
        4 * E * εp ^ 2 * h₀ ^ 2 / h :=
  rfl

/-- Equivalence between the multi-layer cross-sectional strain energy after $k$ accreted layers
with constant prestrain $\varepsilon_j^p = \varepsilon^p$ and $\kappa_j^p = 0$ and
`axialPrestrainDensity E M (h 0) εp (h k)`. -/
theorem axialPrestrainDensity_eq_multiLayer_energy {E M εp : ℝ} {h : ℕ → ℝ} {k : ℕ}
    (hE : E ≠ 0) (hhk : h k ≠ 0) :
    let ε := multiLayerEquilAxialStrain E M h (fun _ ↦ εp) (fun _ ↦ 0) k
    let κ := multiLayerEquilCurvature E M h (fun _ ↦ εp) (fun _ ↦ 0) k
    E * (ε ^ 2 * h k + ε * κ * h k ^ 2 + (1 / 3) * κ ^ 2 * h k ^ 3) =
      axialPrestrainDensity E M (h 0) εp (h k) := by
  dsimp only
  obtain ⟨hε, hκ⟩ := multiLayerEquil_const_prestrain E M εp 0 h k
  rw [hε, hκ, oneLayerEquilAxialStrain_def, oneLayerEquilCurvature_def, axialPrestrainDensity_def]
  field_simp [hE, hhk]
  ring

/-- Integral-level constant-prestrain compliance identity `\label{C1}`: when
$\varepsilon_j^p = \varepsilon^p$ and $\kappa_j^p = 0$ for all layers, `multiLayerMeanCompliance`
at step $i \ge 1$ equals $\int_0^\ell \mathrm{axialPrestrainDensity}\ E\ (M\ x)\ (h_0\ x)\
\varepsilon^p\ (h_i\ x)\,dx$. -/
theorem multiLayerMeanCompliance_const_axialPrestrain_eq {E ℓ εp : ℝ} (hE : E ≠ 0) (hℓ : 0 ≤ ℓ)
    (M : ℝ → ℝ) (hPrevSeq : ℕ → ℝ → ℝ) {i : ℕ} (hi : 1 ≤ i) {hᵢ : ℝ → ℝ}
    (hhᵢ : ∀ x ∈ Icc (0 : ℝ) ℓ, hᵢ x ≠ 0) :
    multiLayerMeanCompliance E ℓ M hPrevSeq (fun _ _ ↦ εp) (fun _ _ ↦ 0) i hᵢ =
      ∫ x in (0 : ℝ)..ℓ, axialPrestrainDensity E (M x) (hPrevSeq 0 x) εp (hᵢ x) := by
  rw [multiLayerMeanCompliance_def, meanCompliance_eq_integral_cubic]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hℓ] at hx
  let hUpd := Function.update (fun j ↦ hPrevSeq j x) i (hᵢ x)
  have hUpd_i : hUpd i = hᵢ x := by simp [hUpd]
  have hUpd_0 : hUpd 0 = hPrevSeq 0 x := by
    have h0ne : (0 : ℕ) ≠ i := by omega
    simp [hUpd, h0ne]
  rw [complianceDensity_def]
  have heq := axialPrestrainDensity_eq_multiLayer_energy (M := M x) (εp := εp) (h := hUpd) (k := i)
    hE (by rw [hUpd_i]; exact hhᵢ x hx)
  dsimp only at heq
  rwa [hUpd_0, hUpd_i] at heq

/-- Dimensionless axial-prestrain compliance function
$f(\hbar) = \frac{12\eta^2 - 12\eta\hbar + 12\eta + \hbar^4 - 2\hbar^3 + 4\hbar^2 - 6\hbar + 3}
{\hbar^3}$. -/
noncomputable def dimlessAxialCompliance (η hbar : ℝ) : ℝ :=
  (12 * η ^ 2 - 12 * η * hbar + 12 * η + hbar ^ 4 - 2 * hbar ^ 3 +
    4 * hbar ^ 2 - 6 * hbar + 3) / hbar ^ 3

theorem dimlessAxialCompliance_def (η hbar : ℝ) :
    dimlessAxialCompliance η hbar =
      (12 * η ^ 2 - 12 * η * hbar + 12 * η + hbar ^ 4 - 2 * hbar ^ 3 +
        4 * hbar ^ 2 - 6 * hbar + 3) / hbar ^ 3 :=
  rfl

/-- Dimensionless scaling identity rewriting `axialPrestrainDensity` in terms of
$\hbar = h / h_0$ and $\eta = M / (E h_0^2 \varepsilon^p)$. -/
theorem axialPrestrainDensity_eq_dimless {E M h₀ εp hbar : ℝ}
    (hE : E ≠ 0) (hh₀ : h₀ ≠ 0) (hεp : εp ≠ 0) (hhbar : hbar ≠ 0) :
    axialPrestrainDensity E M h₀ εp (hbar * h₀) =
      E * εp ^ 2 * h₀ * dimlessAxialCompliance (M / (E * h₀ ^ 2 * εp)) hbar := by
  rw [axialPrestrainDensity_def, dimlessAxialCompliance_def]
  field_simp [hE, hh₀, hεp, hhbar]
  ring

/-- Section 4.2.1 convexity equivalence: for $E > 0$, $h_0 > 0$, and $\varepsilon^p \ne 0$, the
mean-compliance integrand `axialPrestrainDensity E M h₀ εp` is convex on $[h_0, \infty)$ if and
only if the dimensionless compliance function `dimlessAxialCompliance (M / (E * h₀ ^ 2 * εp))`
is convex on $[1, \infty)$. -/
theorem convexOn_axialPrestrainDensity_iff_dimless {E M h₀ εp : ℝ}
    (hE : 0 < E) (hh₀ : 0 < h₀) (hεp : εp ≠ 0) :
    ConvexOn ℝ (Ici h₀) (axialPrestrainDensity E M h₀ εp) ↔
      ConvexOn ℝ (Ici 1) (dimlessAxialCompliance (M / (E * h₀ ^ 2 * εp))) := by
  set η : ℝ := M / (E * h₀ ^ 2 * εp)
  set C : ℝ := E * εp ^ 2 * h₀
  have hC : 0 < C := mul_pos (mul_pos hE (sq_pos_of_ne_zero hεp)) hh₀
  constructor
  · intro hc
    refine ⟨convex_Ici 1, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
    have huv_ge : 1 ≤ a * u + b * v := convex_Ici (1 : ℝ) hu hv ha hb hab
    have huv_pos : 0 < a * u + b * v := lt_of_lt_of_le zero_lt_one huv_ge
    have hu_h : u * h₀ ∈ Ici h₀ := le_mul_of_one_le_left hh₀.le hu
    have hv_h : v * h₀ ∈ Ici h₀ := le_mul_of_one_le_left hh₀.le hv
    have hineq := hc.2 hu_h hv_h ha hb hab
    simp only [smul_eq_mul] at hineq
    have hcomb : a * (u * h₀) + b * (v * h₀) = (a * u + b * v) * h₀ := by ring
    rw [hcomb, axialPrestrainDensity_eq_dimless hE.ne' hh₀.ne' hεp huv_pos.ne',
      axialPrestrainDensity_eq_dimless hE.ne' hh₀.ne' hεp hu_pos.ne',
      axialPrestrainDensity_eq_dimless hE.ne' hh₀.ne' hεp hv_pos.ne'] at hineq
    have hmul : C * dimlessAxialCompliance η (a * u + b * v) ≤
        C * (a * dimlessAxialCompliance η u + b * dimlessAxialCompliance η v) := by
      dsimp only [C, η] at hineq ⊢
      linarith
    exact le_of_mul_le_mul_left hmul hC
  · intro hf
    refine ⟨convex_Ici h₀, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hx_pos : 0 < x := lt_of_lt_of_le hh₀ hx
    have hy_pos : 0 < y := lt_of_lt_of_le hh₀ hy
    have hxy_ge : h₀ ≤ a * x + b * y := convex_Ici h₀ hx hy ha hb hab
    have hxy_pos : 0 < a * x + b * y := lt_of_lt_of_le hh₀ hxy_ge
    have hu : x / h₀ ∈ Ici 1 := (one_le_div hh₀).mpr hx
    have hv : y / h₀ ∈ Ici 1 := (one_le_div hh₀).mpr hy
    have hineq := hf.2 hu hv ha hb hab
    simp only [smul_eq_mul] at hineq
    have hscaled := mul_le_mul_of_nonneg_left hineq hC.le
    have hcomb : a * (x / h₀) + b * (y / h₀) = (a * x + b * y) / h₀ := by ring
    rw [hcomb] at hscaled
    have h1 := axialPrestrainDensity_eq_dimless (M := M) hE.ne' hh₀.ne' hεp
      (div_ne_zero hxy_pos.ne' hh₀.ne')
    have h2 := axialPrestrainDensity_eq_dimless (M := M) hE.ne' hh₀.ne' hεp
      (div_ne_zero hx_pos.ne' hh₀.ne')
    have h3 := axialPrestrainDensity_eq_dimless (M := M) hE.ne' hh₀.ne' hεp
      (div_ne_zero hy_pos.ne' hh₀.ne')
    rw [div_mul_cancel₀ _ hh₀.ne'] at h1 h2 h3
    rw [h1, h2, h3]
    dsimp only [C, η] at hscaled
    linarith

/-- First derivative of `dimlessAxialCompliance η` at any nonzero $\hbar$. -/
theorem hasDerivAt_dimlessAxialCompliance (η : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    HasDerivAt (dimlessAxialCompliance η)
      ((hbar ^ 4 - 4 * hbar ^ 2 + 12 * (2 * η + 1) * hbar - 9 * (2 * η + 1) ^ 2) /
        hbar ^ 4) hbar := by
  have ht1 := hasDerivAt_id hbar
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * hbar ^ 1 * 1) hbar := ht1.pow 2
  have ht3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * hbar ^ 2 * 1) hbar := ht1.pow 3
  have ht4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * hbar ^ 3 * 1) hbar := ht1.pow 4
  have hc1 := hasDerivAt_const hbar (12 * η ^ 2)
  have hc2 := hasDerivAt_const hbar (12 * η)
  have hc3 := hasDerivAt_const hbar (3 : ℝ)
  have hnum0 := ((((((hc1.sub (ht1.const_mul (12 * η))).add hc2).add ht4).sub
    (ht3.const_mul 2)).add (ht2.const_mul 4)).sub (ht1.const_mul 6)).add hc3
  have hnum : HasDerivAt
      (fun t : ℝ ↦ 12 * η ^ 2 - 12 * η * t + 12 * η + t ^ 4 - 2 * t ^ 3 +
        4 * t ^ 2 - 6 * t + 3)
      (-12 * η + 4 * hbar ^ 3 - 6 * hbar ^ 2 + 8 * hbar - 6) hbar :=
    (hnum0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp)).congr_deriv
      (by ring)
  have hdiv := hnum.div ht3 (pow_ne_zero 3 hhbar)
  exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by field_simp [hhbar]; ring)

private lemma hasDerivAt_dimlessAxialDeriv1 (η : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ (t ^ 4 - 4 * t ^ 2 + 12 * (2 * η + 1) * t - 9 * (2 * η + 1) ^ 2) / t ^ 4)
      (4 * (6 * η - u + 3) * (6 * η - 2 * u + 3) / u ^ 5) u := by
  have ht1 := hasDerivAt_id u
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u ^ 1 * 1) u := ht1.pow 2
  have ht4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * u ^ 3 * 1) u := ht1.pow 4
  have hc := hasDerivAt_const u (9 * (2 * η + 1) ^ 2)
  have hnum0 := ((ht4.sub (ht2.const_mul 4)).add (ht1.const_mul (12 * (2 * η + 1)))).sub hc
  have hnum : HasDerivAt
      (fun t : ℝ ↦ t ^ 4 - 4 * t ^ 2 + 12 * (2 * η + 1) * t - 9 * (2 * η + 1) ^ 2)
      (4 * u ^ 3 - 8 * u + 12 * (2 * η + 1)) u :=
    (hnum0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp)).congr_deriv
      (by ring)
  have hdiv := hnum.div ht4 (pow_ne_zero 4 hu)
  exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by field_simp [hu]; ring)

/-- Second derivative $f''(\hbar) = \frac{4(6\eta - \hbar + 3)(6\eta - 2\hbar + 3)}{\hbar^5}$ of
`dimlessAxialCompliance η` for $\hbar \ne 0$. -/
theorem deriv2_dimlessAxialCompliance_eq (η : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    deriv^[2] (dimlessAxialCompliance η) hbar =
      4 * (6 * η - hbar + 3) * (6 * η - 2 * hbar + 3) / hbar ^ 5 :=
  deriv2_eq_of_hasDerivAt_ne_zero
    (fun _ hy ↦ hasDerivAt_dimlessAxialCompliance η hy)
    (fun _ hy ↦ hasDerivAt_dimlessAxialDeriv1 η hy) hhbar

/-- Exact characterization of the non-convexity region $f''(\hbar) \le 0$ for $\hbar > 0$:
$\min(6\eta + 3, \frac{1}{2}(6\eta + 3)) \le \hbar \le \max(6\eta + 3, \frac{1}{2}(6\eta + 3))$. -/
theorem dimlessAxialCompliance_deriv2_nonpos_iff (η : ℝ) {hbar : ℝ} (hhbar : 0 < hbar) :
    deriv^[2] (dimlessAxialCompliance η) hbar ≤ 0 ↔
      min (6 * η + 3) ((6 * η + 3) / 2) ≤ hbar ∧
        hbar ≤ max (6 * η + 3) ((6 * η + 3) / 2) := by
  rw [deriv2_dimlessAxialCompliance_eq η (ne_of_gt hhbar)]
  have hpow : 0 < hbar ^ 5 := pow_pos hhbar 5
  rw [div_nonpos_iff]
  have hpos_iff : 4 * (6 * η - hbar + 3) * (6 * η - 2 * hbar + 3) ≤ 0 ∧ 0 ≤ hbar ^ 5 ↔
      (hbar - (6 * η + 3)) * (hbar - (6 * η + 3) / 2) ≤ 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, le_of_lt hpow⟩⟩
    · nlinarith [h.1]
    · nlinarith
  have hneg_imp : ¬ (0 ≤ 4 * (6 * η - hbar + 3) * (6 * η - 2 * hbar + 3) ∧ hbar ^ 5 ≤ 0) := by
    intro h
    linarith
  rw [or_iff_right hneg_imp, hpos_iff]
  set a := 6 * η + 3
  set b := (6 * η + 3) / 2
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    constructor
    · intro hmul
      rcases mul_nonpos_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · rw [min_eq_right hba, max_eq_left hba]
    constructor
    · intro hmul
      rcases mul_nonpos_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Benchmark at $M = 20, E = 10^5, h_0 = 0.3, \varepsilon^p = -0.01$ ($\eta = -2/9$): at the
initial height $\hbar = 1$, $f''(1) = -8/9 < 0$ is the exact global minimum of $f''$ on
$[1, \infty)$, and $f'(\hbar) > 0$ for every $\hbar \ge 1$ (accretion strictly increases
compliance). -/
theorem benchmark_neg_prestrain_deriv2_at_one :
    let E : ℝ := 10 ^ 5
    let M : ℝ := 20
    let h₀ : ℝ := 3 / 10
    let εp : ℝ := -1 / 100
    let η := M / (E * h₀ ^ 2 * εp)
    η = -2 / 9 ∧
      deriv^[2] (dimlessAxialCompliance η) 1 = -8 / 9 ∧
      (∀ hbar : ℝ, 1 ≤ hbar → -8 / 9 ≤ deriv^[2] (dimlessAxialCompliance η) hbar) ∧
      (∀ hbar : ℝ, 1 ≤ hbar → 0 < deriv (dimlessAxialCompliance η) hbar) := by
  dsimp only
  have hη : (20 : ℝ) / ((10 : ℝ) ^ 5 * (3 / 10 : ℝ) ^ 2 * (-1 / 100 : ℝ)) = -2 / 9 := by
    norm_num
  refine ⟨hη, ?_, ?_, ?_⟩
  · rw [hη, deriv2_dimlessAxialCompliance_eq (-2 / 9) one_ne_zero]
    norm_num
  · intro hbar hhbar
    have hpos : 0 < hbar := by linarith
    rw [hη, deriv2_dimlessAxialCompliance_eq (-2 / 9) (ne_of_gt hpos)]
    rw [le_div_iff₀ (pow_pos hpos 5)]
    have h2 : 1 ≤ hbar ^ 2 := one_le_pow₀ hhbar
    have h3 : 1 ≤ hbar ^ 3 := one_le_pow₀ hhbar
    have h4 : 1 ≤ hbar ^ 4 := one_le_pow₀ hhbar
    have hfac : 0 ≤ (hbar - 1) * (8 * hbar ^ 4 + 8 * hbar ^ 3 + 8 * hbar ^ 2 + 80 * hbar - 100) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : (hbar - 1) * (8 * hbar ^ 4 + 8 * hbar ^ 3 + 8 * hbar ^ 2 + 80 * hbar - 100) =
        9 * (4 * (6 * (-2 / 9 : ℝ) - hbar + 3) * (6 * (-2 / 9 : ℝ) - 2 * hbar + 3) -
          (-8 / 9 : ℝ) * hbar ^ 5) := by
      ring
    linarith
  · intro hbar hhbar
    have hpos : 0 < hbar := by linarith
    rw [hη, (hasDerivAt_dimlessAxialCompliance (-2 / 9) (ne_of_gt hpos)).deriv]
    refine div_pos ?_ (pow_pos hpos 4)
    have hu : 0 ≤ hbar - 1 := by linarith
    have hupos : 0 < 9 * (hbar - 1) ^ 4 + 36 * (hbar - 1) ^ 3 +
        18 * (hbar - 1) ^ 2 + 24 * (hbar - 1) + 8 := by positivity
    have hid : 9 * (hbar ^ 4 - 4 * hbar ^ 2 + 12 * (2 * (-2 / 9 : ℝ) + 1) * hbar -
        9 * (2 * (-2 / 9 : ℝ) + 1) ^ 2) =
        9 * (hbar - 1) ^ 4 + 36 * (hbar - 1) ^ 3 +
          18 * (hbar - 1) ^ 2 + 24 * (hbar - 1) + 8 := by
      ring
    linarith

/-- Benchmark at $M = 20, E = 10^5, h_0 = 0.3, \varepsilon^p = 0.01$ ($\eta = 2/9$):
$f''(5/2) < 0$ and $-0.051 < f''(2.56) < -0.050$, confirming mild non-convexity for tensile
prestrain. -/
theorem benchmark_pos_prestrain_nonconvex :
    let E : ℝ := 10 ^ 5
    let M : ℝ := 20
    let h₀ : ℝ := 3 / 10
    let εp : ℝ := 1 / 100
    let η := M / (E * h₀ ^ 2 * εp)
    η = 2 / 9 ∧
      deriv^[2] (dimlessAxialCompliance η) (5 / 2) < 0 ∧
      -51 / 1000 < deriv^[2] (dimlessAxialCompliance η) (64 / 25) ∧
      deriv^[2] (dimlessAxialCompliance η) (64 / 25) < -50 / 1000 := by
  dsimp only
  have hη : (20 : ℝ) / ((10 : ℝ) ^ 5 * (3 / 10 : ℝ) ^ 2 * (1 / 100 : ℝ)) = 2 / 9 := by
    norm_num
  refine ⟨hη, ?_, ?_, ?_⟩
  · rw [hη, deriv2_dimlessAxialCompliance_eq (2 / 9) (by norm_num)]
    norm_num
  · rw [hη, deriv2_dimlessAxialCompliance_eq (2 / 9) (by norm_num)]
    norm_num
  · rw [hη, deriv2_dimlessAxialCompliance_eq (2 / 9) (by norm_num)]
    norm_num

private lemma intervalIntegrable_div_pow_of_ge_pos {ℓ c : ℝ} (hℓ : 0 ≤ ℓ) (hc : 0 < c)
    {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 ℓ)
    (hle : ∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ u x) (d : ℝ) (k : ℕ) :
    IntervalIntegrable (fun x ↦ d / u x ^ k) volume 0 ℓ := by
  refine ⟨?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun x ↦ d / u x ^ k) (volume.restrict (Ioc 0 ℓ)) :=
      ((measurable_const.div (measurable_id.pow_const k)).comp_aemeasurable
        hu.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hconst : IntegrableOn (fun _ : ℝ ↦ |d| / c ^ k) (Ioc 0 ℓ) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
    have hux_ge : c ≤ u x := hle x (Ioc_subset_Icc_self hx)
    have hux_pos : 0 < u x := lt_of_lt_of_le hc hux_ge
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hux_pos k)]
    exact div_le_div_of_nonneg_left (abs_nonneg d) (pow_pos hc k)
      (pow_le_pow_left₀ (le_of_lt hc) hux_ge k)
  · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
    exact integrableOn_empty

/-- Zero material absorption in Remark `\label{rem3}` at the
benchmark parameters $E = 10^5, \ell = 20, M \equiv 20, h_0 \equiv 0.3, \varepsilon^p = -0.01$:
for every $\tau > 0$ and every mass cap $m_1 \ge 6 = h_0 \ell$, the unaccreted profile
$h_0 \equiv 0.3$ globally minimizes the regularized step-1 compliance over
`SubmassRegularizedAdmissibleHeights`. -/
theorem benchmark_neg_prestrain_zero_absorption {τ m₁ : ℝ} (hτ : 0 < τ) (hm₁ : 6 ≤ m₁) :
    let E : ℝ := 10 ^ 5
    let ℓ : ℝ := 20
    let M : ℝ → ℝ := fun _ ↦ 20
    let h₀ : ℝ → ℝ := fun _ ↦ 3 / 10
    let εp : ℝ → ℝ := fun _ ↦ -1 / 100
    IsSubmassRegularizedMinimizer ℓ τ m₁
      (oneLayerMeanCompliance E ℓ M h₀ εp (fun _ ↦ 0)) h₀ h₀ := by
  dsimp only
  set E : ℝ := 10 ^ 5
  set ℓ : ℝ := 20
  set M₀ : ℝ := 20
  set h₀c : ℝ := 3 / 10
  set εpc : ℝ := -1 / 100
  have hE : 0 < E := by norm_num [E]
  have hℓ : 0 ≤ ℓ := by norm_num [ℓ]
  have hh₀c : 0 < h₀c := by norm_num [h₀c]
  have hεpc : εpc ≠ 0 := by norm_num [εpc]
  have hm_base : beamMass ℓ (fun _ ↦ h₀c) ≤ m₁ := by
    rw [beamMass_const]
    dsimp only [h₀c, ℓ]
    linarith
  refine isSubmassRegularizedMinimizer_self_of_mono (c := fun _ y ↦
      axialPrestrainDensity E M₀ h₀c εpc y) hℓ hτ intervalIntegrable_const hm_base ?_ ?_ ?_
  · intro u hu
    have h1 := (multiLayerMeanCompliance_one_eq_oneLayerMeanCompliance E ℓ (fun _ ↦ M₀)
      (fun _ _ ↦ h₀c) (fun _ _ ↦ εpc) (fun _ _ ↦ 0) u).symm
    rw [h1]
    exact multiLayerMeanCompliance_const_axialPrestrain_eq hE.ne' hℓ (fun _ ↦ M₀)
      (fun _ _ ↦ h₀c) le_rfl (fun x hx ↦ ne_of_gt (lt_of_lt_of_le hh₀c (hu.1.2.2 x hx)))
  · intro u hu
    have ht1 := intervalIntegrable_div_pow_of_ge_pos hℓ hh₀c hu.1.1 hu.1.2.2
      (3 * (E * εpc * h₀c ^ 2 + 2 * M₀) ^ 2 / E) 3
    have ht2 : IntervalIntegrable (fun x ↦ E * εpc ^ 2 * (2 * h₀c - u x)) volume 0 ℓ :=
      (intervalIntegrable_const.sub hu.1.1).const_mul (E * εpc ^ 2)
    have ht3 := intervalIntegrable_div_pow_of_ge_pos hℓ hh₀c hu.1.1 hu.1.2.2
      (6 * εpc * h₀c * (E * εpc * h₀c ^ 2 + 2 * M₀)) 2
    have ht4 := intervalIntegrable_div_pow_of_ge_pos hℓ hh₀c hu.1.1 hu.1.2.2
      (4 * E * εpc ^ 2 * h₀c ^ 2) 1
    have hfun : (fun x ↦ axialPrestrainDensity E M₀ h₀c εpc (u x)) =
        fun x ↦ (3 * (E * εpc * h₀c ^ 2 + 2 * M₀) ^ 2 / E) / u x ^ 3 -
          E * εpc ^ 2 * (2 * h₀c - u x) -
          (6 * εpc * h₀c * (E * εpc * h₀c ^ 2 + 2 * M₀)) / u x ^ 2 +
          (4 * E * εpc ^ 2 * h₀c ^ 2) / u x ^ 1 := by
      ext x
      simp [axialPrestrainDensity, pow_one, div_div]
    rw [hfun]
    exact ((ht1.sub ht2).sub ht3).add ht4
  · intro _ _ y hy
    have hη : M₀ / (E * h₀c ^ 2 * εpc) = -2 / 9 := by
      dsimp only [M₀, E, h₀c, εpc]
      norm_num
    have hf_cont : ContinuousOn (dimlessAxialCompliance (-2 / 9)) (Ici 1) := by
      refine ContinuousOn.div ?_ (continuousOn_id.pow 3) ?_
      · fun_prop
      · intro z hz
        exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le zero_lt_one hz))
    have hf_mono : StrictMonoOn (dimlessAxialCompliance (-2 / 9)) (Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1) hf_cont fun z hz ↦ ?_
      rw [interior_Ici] at hz
      have hbench := benchmark_neg_prestrain_deriv2_at_one.2.2.2 z (le_of_lt hz)
      simpa [benchmark_neg_prestrain_deriv2_at_one.1] using hbench
    have hy_bar : 1 ≤ y / h₀c := (one_le_div hh₀c).mpr hy
    have h1_eq : axialPrestrainDensity E M₀ h₀c εpc h₀c =
        E * εpc ^ 2 * h₀c * dimlessAxialCompliance (-2 / 9) 1 := by
      have h := axialPrestrainDensity_eq_dimless (M := M₀) hE.ne' hh₀c.ne' hεpc one_ne_zero
      simpa [one_mul, hη] using h
    have hy_eq : axialPrestrainDensity E M₀ h₀c εpc y =
        E * εpc ^ 2 * h₀c * dimlessAxialCompliance (-2 / 9) (y / h₀c) := by
      have hy_pos : 0 < y := lt_of_lt_of_le hh₀c hy
      have h := axialPrestrainDensity_eq_dimless (M := M₀) hE.ne' hh₀c.ne' hεpc
        (div_ne_zero hy_pos.ne' hh₀c.ne')
      rwa [div_mul_cancel₀ y hh₀c.ne', hη] at h
    rw [h1_eq, hy_eq]
    exact mul_le_mul_of_nonneg_left (hf_mono.monotoneOn (le_refl 1) hy_bar hy_bar)
      (by positivity)

/-- Uniform lower bound $f''(\hbar) \ge -\frac{9}{2}(2\eta + 1)^2$ valid for all
$\eta \in \mathbb{R}$ and all admissible growth ratios $\hbar \ge 1$. -/
theorem dimlessAxialCompliance_deriv2_ge (η : ℝ) {hbar : ℝ} (hhbar : 1 ≤ hbar) :
    -(9 * (2 * η + 1) ^ 2 / 2) ≤ deriv^[2] (dimlessAxialCompliance η) hbar := by
  have hpos : 0 < hbar := by linarith
  rw [deriv2_dimlessAxialCompliance_eq η (ne_of_gt hpos)]
  have h5 : 1 ≤ hbar ^ 5 := one_le_pow₀ hhbar
  rw [le_div_iff₀ (pow_pos hpos 5)]
  set A := 2 * η + 1
  have hsq1 : 0 ≤ (9 * hbar ^ 5 - 9) * A ^ 2 := mul_nonneg (by linarith) (sq_nonneg A)
  have hsq2 : 0 ≤ (9 * A - 4 * hbar) ^ 2 := sq_nonneg (9 * A - 4 * hbar)
  have hid : (9 * hbar ^ 5 - 9) * A ^ 2 + (9 * A - 4 * hbar) ^ 2 =
      (4 * (6 * η - hbar + 3) * (6 * η - 2 * hbar + 3) +
        9 * A ^ 2 / 2 * hbar ^ 5) * 2 := by
    dsimp only [A]
    ring
  linarith

/-- Strict convexity on $[h_0, \infty)$ of the quadratically regularized compliance density
$h \mapsto \mathrm{axialPrestrainDensity}\ E\ M\ h_0\ \varepsilon^p\ h +
\frac{1}{2\tau}(h - h_{\mathrm{prev}})^2$ whenever the regularization parameter $\tau > 0$
satisfies $\frac{9 E (\varepsilon^p)^2 (2\eta + 1)^2}{2 h_0} < \frac{1}{\tau}$. -/
theorem strictConvexOn_regularizedAxialDensity {E M h₀ εp τ hPrev : ℝ}
    (hE : 0 < E) (hh₀ : 0 < h₀) (hεp : εp ≠ 0) (hτ : 0 < τ)
    (hreg : 9 * E * εp ^ 2 * (2 * (M / (E * h₀ ^ 2 * εp)) + 1) ^ 2 / (2 * h₀) < 1 / τ) :
    StrictConvexOn ℝ (Ici h₀)
      (fun h ↦ axialPrestrainDensity E M h₀ εp h + (h - hPrev) ^ 2 / (2 * τ)) := by
  set η := M / (E * h₀ ^ 2 * εp)
  refine strictConvexOn_of_deriv2_pos' (convex_Ici h₀) ?_ ?_
  · have h1 : ContinuousOn (fun h : ℝ ↦ 3 * (E * εp * h₀ ^ 2 + 2 * M) ^ 2 / (E * h ^ 3))
        (Ici h₀) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 3))
        (fun h hh ↦ mul_ne_zero hE.ne' (pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hh₀ hh))))
    have h2 : ContinuousOn (fun h : ℝ ↦ E * εp ^ 2 * (2 * h₀ - h)) (Ici h₀) :=
      continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
    have h3 : ContinuousOn
        (fun h : ℝ ↦ 6 * εp * h₀ * (E * εp * h₀ ^ 2 + 2 * M) / h ^ 2) (Ici h₀) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun h hh ↦ pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hh₀ hh)))
    have h4 : ContinuousOn (fun h : ℝ ↦ 4 * E * εp ^ 2 * h₀ ^ 2 / h) (Ici h₀) :=
      continuousOn_const.div continuousOn_id
        (fun h hh ↦ ne_of_gt (lt_of_lt_of_le hh₀ hh))
    have h5 : ContinuousOn (fun h : ℝ ↦ (h - hPrev) ^ 2 / (2 * τ)) (Ici h₀) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).div_const (2 * τ)
    exact (((h1.sub h2).sub h3).add h4).add h5
  · intro h hh
    have hhpos : 0 < h := lt_of_lt_of_le hh₀ hh
    have hhbar_ge : 1 ≤ h / h₀ := (one_le_div hh₀).mpr hh
    have hd2 : deriv^[2] (fun t ↦ axialPrestrainDensity E M h₀ εp t + (t - hPrev) ^ 2 / (2 * τ)) h =
        (E * εp ^ 2 * h₀) *
          (4 * (6 * η - (h / h₀) + 3) * (6 * η - 2 * (h / h₀) + 3) / (h / h₀) ^ 5) /
          h₀ ^ 2 + 1 / τ := by
      refine deriv2_scaled_div_add_quad_eq hh₀.ne' hτ.ne' (ne_of_gt hhpos) (fun y hy ↦ ?_)
        (fun u hu ↦ hasDerivAt_dimlessAxialCompliance η hu)
        (fun u hu ↦ hasDerivAt_dimlessAxialDeriv1 η hu)
      have hyu : y / h₀ ≠ 0 := div_ne_zero hy hh₀.ne'
      have hmul : y / h₀ * h₀ = y := div_mul_cancel₀ y hh₀.ne'
      simpa [hmul] using axialPrestrainDensity_eq_dimless hE.ne' hh₀.ne' hεp hyu
    rw [hd2, ← deriv2_dimlessAxialCompliance_eq η (ne_of_gt (div_pos hhpos hh₀))]
    have hcoeff_pos : 0 < E * εp ^ 2 * h₀ / h₀ ^ 2 := by positivity
    have hlow := dimlessAxialCompliance_deriv2_ge η hhbar_ge
    have hscaled : -(9 * E * εp ^ 2 * (2 * η + 1) ^ 2 / (2 * h₀)) ≤
        E * εp ^ 2 * h₀ * deriv^[2] (dimlessAxialCompliance η) (h / h₀) / h₀ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlow (le_of_lt hcoeff_pos)
      have heq_l : (E * εp ^ 2 * h₀ / h₀ ^ 2) * (-(9 * (2 * η + 1) ^ 2 / 2)) =
          -(9 * E * εp ^ 2 * (2 * η + 1) ^ 2 / (2 * h₀)) := by
        field_simp [hh₀.ne']
      have heq_r : (E * εp ^ 2 * h₀ / h₀ ^ 2) * deriv^[2] (dimlessAxialCompliance η) (h / h₀) =
          E * εp ^ 2 * h₀ * deriv^[2] (dimlessAxialCompliance η) (h / h₀) / h₀ ^ 2 := by
        ring
      linarith
    linarith

/-! ### Section 4.3: Pure Precurvature Case $\varepsilon_i^p = 0$ and $\kappa_i^p = \kappa^p$ -/

/-- First-step cross-sectional mean compliance density under zero axial prestrain
$\varepsilon_1^p = 0$ and constant precurvature $\kappa_1^p = \kappa^p$. -/
noncomputable def precurvatureDensity (E M h₀ κp h : ℝ) : ℝ :=
  4 * (E * κp * h₀ ^ 3 + 3 * M) ^ 2 / (3 * E * h ^ 3) -
    κp * (2 * E * κp * h₀ ^ 3 - E * κp * h ^ 3 + 6 * M) / 3 -
    2 * h₀ ^ 2 * κp * (E * κp * h₀ ^ 3 + 3 * M) / h ^ 2 +
    E * h₀ ^ 4 * κp ^ 2 / h

theorem precurvatureDensity_def (E M h₀ κp h : ℝ) :
    precurvatureDensity E M h₀ κp h =
      4 * (E * κp * h₀ ^ 3 + 3 * M) ^ 2 / (3 * E * h ^ 3) -
        κp * (2 * E * κp * h₀ ^ 3 - E * κp * h ^ 3 + 6 * M) / 3 -
        2 * h₀ ^ 2 * κp * (E * κp * h₀ ^ 3 + 3 * M) / h ^ 2 +
        E * h₀ ^ 4 * κp ^ 2 / h :=
  rfl

/-- Equivalence between the single-layer cross-sectional strain energy evaluated at the
equilibrium strain and curvature for $\varepsilon_1^p = 0, \kappa_1^p = \kappa^p$ and
`precurvatureDensity E M h₀ κp h₁`. -/
theorem precurvatureDensity_eq_oneLayer_energy {E M h₀ h₁ κp : ℝ}
    (hE : E ≠ 0) (hh₁ : h₁ ≠ 0) :
    let ε := oneLayerEquilAxialStrain E M h₀ h₁ 0 κp
    let κ := oneLayerEquilCurvature E M h₀ h₁ 0 κp
    E * (ε ^ 2 * h₁ + ε * κ * h₁ ^ 2 + (1 / 3) * κ ^ 2 * h₁ ^ 3) =
      precurvatureDensity E M h₀ κp h₁ := by
  dsimp only
  rw [oneLayerEquilAxialStrain_def, oneLayerEquilCurvature_def, precurvatureDensity_def]
  field_simp [hE, hh₁]
  ring

/-- Integral-level first-step pure-precurvature compliance identity `\label{C12}`: when
$\varepsilon_1^p = 0$ and $\kappa_1^p = \kappa^p$, `oneLayerMeanCompliance` equals
$\int_0^\ell \mathrm{precurvatureDensity}\ E\ (M\ x)\ (h_0\ x)\ \kappa^p\ (h_1\ x)\,dx$. -/
theorem oneLayerMeanCompliance_const_precurvature_eq {E ℓ κp : ℝ} (hE : E ≠ 0) (hℓ : 0 ≤ ℓ)
    (M h₀ : ℝ → ℝ) {h₁ : ℝ → ℝ} (hh₁ : ∀ x ∈ Icc (0 : ℝ) ℓ, h₁ x ≠ 0) :
    oneLayerMeanCompliance E ℓ M h₀ (fun _ ↦ 0) (fun _ ↦ κp) h₁ =
      ∫ x in (0 : ℝ)..ℓ, precurvatureDensity E (M x) (h₀ x) κp (h₁ x) := by
  rw [oneLayerMeanCompliance_def, meanCompliance_eq_integral_cubic]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hℓ] at hx
  rw [complianceDensity_def]
  exact precurvatureDensity_eq_oneLayer_energy hE (hh₁ x hx)

/-- Dimensionless pure-precurvature first-step compliance function
$g(\mu, \hbar) = \frac{1}{\hbar} - \frac{-\hbar^3 + 6\mu + 2}{3} - \frac{2(3\mu + 1)}{\hbar^2} +
\frac{4(3\mu + 1)^2}{3\hbar^3}$. -/
noncomputable def dimlessCurvatureCompliance (μ hbar : ℝ) : ℝ :=
  1 / hbar - (-hbar ^ 3 + 6 * μ + 2) / 3 -
    2 * (3 * μ + 1) / hbar ^ 2 + 4 * (3 * μ + 1) ^ 2 / (3 * hbar ^ 3)

theorem dimlessCurvatureCompliance_def (μ hbar : ℝ) :
    dimlessCurvatureCompliance μ hbar =
      1 / hbar - (-hbar ^ 3 + 6 * μ + 2) / 3 -
        2 * (3 * μ + 1) / hbar ^ 2 + 4 * (3 * μ + 1) ^ 2 / (3 * hbar ^ 3) :=
  rfl

/-- Dimensionless scaling identity rewriting `precurvatureDensity` in terms of $\hbar = h / h_0$
and $\mu = M / (E h_0^3 \kappa^p)$. -/
theorem precurvatureDensity_eq_dimless {E M h₀ κp hbar : ℝ}
    (hE : E ≠ 0) (hh₀ : h₀ ≠ 0) (hκp : κp ≠ 0) (hhbar : hbar ≠ 0) :
    precurvatureDensity E M h₀ κp (hbar * h₀) =
      E * h₀ ^ 3 * κp ^ 2 * dimlessCurvatureCompliance (M / (E * h₀ ^ 3 * κp)) hbar := by
  rw [precurvatureDensity_def, dimlessCurvatureCompliance_def]
  field_simp [hE, hh₀, hκp, hhbar]
  ring

private lemma hasDerivAt_dimlessCurvatureCompliance (μ : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    HasDerivAt (dimlessCurvatureCompliance μ)
      ((-hbar ^ 2 + hbar ^ 6 + 4 * (3 * μ + 1) * hbar - 4 * (3 * μ + 1) ^ 2) / hbar ^ 4)
      hbar := by
  have ht1 := hasDerivAt_id hbar
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * hbar ^ 1 * 1) hbar := ht1.pow 2
  have ht3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * hbar ^ 2 * 1) hbar := ht1.pow 3
  have hd1 := (hasDerivAt_const hbar (1 : ℝ)).div ht1 hhbar
  have hd2 :=
    ((ht3.neg.add (hasDerivAt_const hbar (6 * μ))).add (hasDerivAt_const hbar (2 : ℝ))).div_const 3
  have hd3 := (hasDerivAt_const hbar (2 * (3 * μ + 1))).div ht2 (pow_ne_zero 2 hhbar)
  have hd4 := (hasDerivAt_const hbar (4 * (3 * μ + 1) ^ 2)).div (ht3.const_mul 3)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hhbar))
  have hall := ((hd1.sub hd2).sub hd3).add hd4
  exact (hall.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [dimlessCurvatureCompliance])).congr_deriv
    (by simp only [id_eq]; field_simp [hhbar]; ring)

private lemma hasDerivAt_dimlessCurvatureDeriv1 (μ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ (-t ^ 2 + t ^ 6 + 4 * (3 * μ + 1) * t - 4 * (3 * μ + 1) ^ 2) / t ^ 4)
      ((2 / u ^ 5) *
        (72 * (μ + (8 - 3 * u) / 24) ^ 2 + u ^ 2 * (8 * u ^ 4 - 1) / 8)) u := by
  have ht1 := hasDerivAt_id u
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u ^ 1 * 1) u := ht1.pow 2
  have ht4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * u ^ 3 * 1) u := ht1.pow 4
  have ht6 : HasDerivAt (fun t : ℝ ↦ t ^ 6) (6 * u ^ 5 * 1) u := ht1.pow 6
  have hnum0 := ((ht2.neg.add ht6).add (ht1.const_mul (4 * (3 * μ + 1)))).sub
    (hasDerivAt_const u (4 * (3 * μ + 1) ^ 2))
  have hnum : HasDerivAt
      (fun t : ℝ ↦ -t ^ 2 + t ^ 6 + 4 * (3 * μ + 1) * t - 4 * (3 * μ + 1) ^ 2)
      (-(2 * u ^ 1 * 1) + 6 * u ^ 5 * 1 + 4 * (3 * μ + 1) * 1 - 0) u :=
    (hnum0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp)).congr_deriv
      (by ring)
  have hdiv := hnum.div ht4 (pow_ne_zero 4 hu)
  exact (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by field_simp [hu]; ring)

/-- Second derivative of `dimlessCurvatureCompliance μ` in completed-square form:
$\frac{\partial^2 g}{\partial \hbar^2}(\mu, \hbar) =
\frac{2}{\hbar^5}\left(72\left(\mu + \frac{8 - 3\hbar}{24}\right)^2 +
\frac{\hbar^2(8\hbar^4 - 1)}{8}\right)$ for $\hbar \ne 0$. -/
theorem deriv2_dimlessCurvatureCompliance_eq (μ : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    deriv^[2] (dimlessCurvatureCompliance μ) hbar =
      (2 / hbar ^ 5) *
        (72 * (μ + (8 - 3 * hbar) / 24) ^ 2 + hbar ^ 2 * (8 * hbar ^ 4 - 1) / 8) :=
  deriv2_eq_of_hasDerivAt_ne_zero
    (fun _ hy ↦ hasDerivAt_dimlessCurvatureCompliance μ hy)
    (fun _ hy ↦ hasDerivAt_dimlessCurvatureDeriv1 μ hy) hhbar

/-- Strict positivity $\frac{\partial^2 g}{\partial \hbar^2}(\mu, \hbar) > 0$ for every
$\mu \in \mathbb{R}$ and every growth ratio $\hbar \ge 1$. -/
theorem deriv2_dimlessCurvatureCompliance_pos (μ : ℝ) {hbar : ℝ} (hhbar : 1 ≤ hbar) :
    0 < deriv^[2] (dimlessCurvatureCompliance μ) hbar := by
  have hpos : 0 < hbar := by linarith
  rw [deriv2_dimlessCurvatureCompliance_eq μ (ne_of_gt hpos)]
  have h4 : 1 ≤ hbar ^ 4 := one_le_pow₀ hhbar
  have hsq : 0 ≤ 72 * (μ + (8 - 3 * hbar) / 24) ^ 2 := by positivity
  have hrem : 0 < hbar ^ 2 * (8 * hbar ^ 4 - 1) / 8 := by
    have h8 : 0 < 8 * hbar ^ 4 - 1 := by linarith
    positivity
  have hpref : 0 < 2 / hbar ^ 5 := by positivity
  exact mul_pos hpref (by linarith)

private lemma continuousOn_precurvatureDensity {E M h₀ κp : ℝ} (hE : 0 < E) (hh₀ : 0 < h₀) :
    ContinuousOn (precurvatureDensity E M h₀ κp) (Ici h₀) := by
  have h1 : ContinuousOn (fun h : ℝ ↦ 4 * (E * κp * h₀ ^ 3 + 3 * M) ^ 2 / (3 * E * h ^ 3))
      (Ici h₀) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 3))
      (fun h hh ↦ mul_ne_zero (mul_ne_zero (by norm_num) hE.ne')
        (pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hh₀ hh))))
  have h2 : ContinuousOn
      (fun h : ℝ ↦ κp * (2 * E * κp * h₀ ^ 3 - E * κp * h ^ 3 + 6 * M) / 3) (Ici h₀) :=
    (continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 3))).add
        continuousOn_const)).div_const 3
  have h3 : ContinuousOn
      (fun h : ℝ ↦ 2 * h₀ ^ 2 * κp * (E * κp * h₀ ^ 3 + 3 * M) / h ^ 2) (Ici h₀) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun h hh ↦ pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hh₀ hh)))
  have h4 : ContinuousOn (fun h : ℝ ↦ E * h₀ ^ 4 * κp ^ 2 / h) (Ici h₀) :=
    continuousOn_const.div continuousOn_id
      (fun h hh ↦ ne_of_gt (lt_of_lt_of_le hh₀ hh))
  exact ((h1.sub h2).sub h3).add h4

/-- Strict convexity on $[h_0, \infty)$ of the first-step pure-precurvature compliance density
`precurvatureDensity E M h₀ κp` for all $E > 0$, $h_0 > 0$, and $\kappa^p \ne 0$. -/
theorem strictConvexOn_precurvatureDensity {E M h₀ κp : ℝ}
    (hE : 0 < E) (hh₀ : 0 < h₀) (hκp : κp ≠ 0) :
    StrictConvexOn ℝ (Ici h₀) (precurvatureDensity E M h₀ κp) := by
  set μ := M / (E * h₀ ^ 3 * κp)
  refine strictConvexOn_of_deriv2_pos' (convex_Ici h₀)
    (continuousOn_precurvatureDensity hE hh₀) ?_
  intro h hh
  have hhpos : 0 < h := lt_of_lt_of_le hh₀ hh
  have hhbar_ge : 1 ≤ h / h₀ := (one_le_div hh₀).mpr hh
  have hd2 : deriv^[2] (precurvatureDensity E M h₀ κp) h =
      (E * h₀ ^ 3 * κp ^ 2) * deriv^[2] (dimlessCurvatureCompliance μ) (h / h₀) / h₀ ^ 2 := by
    rw [deriv2_dimlessCurvatureCompliance_eq μ (ne_of_gt (div_pos hhpos hh₀))]
    refine deriv2_scaled_div_eq hh₀.ne' (ne_of_gt hhpos) (fun y hy ↦ ?_)
      (fun u hu ↦ hasDerivAt_dimlessCurvatureCompliance μ hu)
      (fun u hu ↦ hasDerivAt_dimlessCurvatureDeriv1 μ hu)
    have hyu : y / h₀ ≠ 0 := div_ne_zero hy hh₀.ne'
    have hmul : y / h₀ * h₀ = y := div_mul_cancel₀ y hh₀.ne'
    simpa [hmul] using precurvatureDensity_eq_dimless hE.ne' hh₀.ne' hκp hyu
  rw [hd2]
  have hg_pos := deriv2_dimlessCurvatureCompliance_pos μ hhbar_ge
  positivity

private lemma const_height_le_integral_of_convexOn {ℓ h₀ m₁ : ℝ} (hℓ : 0 < ℓ)
    {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ (Ici h₀) g) (hg_cont : ContinuousOn g (Ici h₀))
    {u : ℝ → ℝ} (hu : u ∈ AdmissibleHeights ℓ (fun _ ↦ h₀) m₁)
    (hgu_int : IntervalIntegrable (fun x ↦ g (u x)) volume 0 ℓ) :
    (∫ _ in (0 : ℝ)..ℓ, g (m₁ / ℓ)) ≤ ∫ x in (0 : ℝ)..ℓ, g (u x) := by
  have hvol_ne0 : volume (Ioc (0 : ℝ) ℓ) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hvol_lt_top : volume (Ioc (0 : ℝ) ℓ) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hfs : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) ℓ), u x ∈ Ici h₀ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hu.2.2 x (Ioc_subset_Icc_self hx)
  have hjensen := hg_conv.map_set_average_le hg_cont isClosed_Ici hvol_ne0 hvol_lt_top hfs
    hu.1.1 hgu_int.1
  have hreal_vol : volume.real (Ioc (0 : ℝ) ℓ) = ℓ := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (le_of_lt hℓ)]
  have havg_u : (⨍ x in Ioc (0 : ℝ) ℓ, u x) = m₁ / ℓ := by
    rw [setAverage_eq, hreal_vol, smul_eq_mul, ← intervalIntegral.integral_of_le (le_of_lt hℓ),
      ← beamMass_def, hu.2.1, inv_mul_eq_div]
  have havg_gu : (⨍ x in Ioc (0 : ℝ) ℓ, g (u x)) =
      (∫ x in (0 : ℝ)..ℓ, g (u x)) / ℓ := by
    rw [setAverage_eq, hreal_vol, smul_eq_mul, ← intervalIntegral.integral_of_le (le_of_lt hℓ),
      inv_mul_eq_div]
  rw [havg_u, havg_gu, le_div_iff₀ hℓ] at hjensen
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hjensen

/-- Section 4.3.1 (unregularized, $\tau = +\infty$): under a spatially constant bending moment $M$
and constant initial height $h_0 > 0$, independently of the sign of $\kappa^p \ne 0$, the uniform
cross-sectional height profile $h_1(x) \equiv m_1 / \ell$ globally minimizes
`oneLayerMeanCompliance` over all admissible profiles with integrable cubic height power. -/
theorem uniformGrowth_isGrowthMinimizer_precurvature {E ℓ M h₀ κp m₁ : ℝ}
    (hE : 0 < E) (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hκp : κp ≠ 0) (hm₁ : h₀ * ℓ ≤ m₁) :
    (fun _ : ℝ ↦ m₁ / ℓ) ∈ AdmissibleHeights ℓ (fun _ ↦ h₀) m₁ ∧
      ∀ u ∈ AdmissibleHeights ℓ (fun _ ↦ h₀) m₁,
        IntervalIntegrable (fun x ↦ u x ^ 3) volume 0 ℓ →
        oneLayerMeanCompliance E ℓ (fun _ ↦ M) (fun _ ↦ h₀) (fun _ ↦ 0) (fun _ ↦ κp)
            (fun _ ↦ m₁ / ℓ) ≤
          oneLayerMeanCompliance E ℓ (fun _ ↦ M) (fun _ ↦ h₀) (fun _ ↦ 0) (fun _ ↦ κp) u := by
  have hc_ge : h₀ ≤ m₁ / ℓ := (le_div_iff₀ hℓ).mpr hm₁
  have hadm : (fun _ : ℝ ↦ m₁ / ℓ) ∈ AdmissibleHeights ℓ (fun _ ↦ h₀) m₁ := by
    refine ⟨intervalIntegrable_const, ?_, fun _ _ ↦ hc_ge⟩
    rw [beamMass_const, div_mul_cancel₀ m₁ hℓ.ne']
  refine ⟨hadm, fun u hu hu3 ↦ ?_⟩
  rw [oneLayerMeanCompliance_const_precurvature_eq hE.ne' (le_of_lt hℓ) _ _
      (fun _ _ ↦ ne_of_gt (lt_of_lt_of_le hh₀ hc_ge)),
    oneLayerMeanCompliance_const_precurvature_eq hE.ne' (le_of_lt hℓ) _ _
      (fun x hx ↦ ne_of_gt (lt_of_lt_of_le hh₀ (hu.2.2 x hx)))]
  have hgu_int : IntervalIntegrable (fun x ↦ precurvatureDensity E M h₀ κp (u x)) volume 0 ℓ := by
    have ht1 := intervalIntegrable_div_pow_of_ge_pos (le_of_lt hℓ) hh₀ hu.1 hu.2.2
      (4 * (E * κp * h₀ ^ 3 + 3 * M) ^ 2 / (3 * E)) 3
    have ht2 : IntervalIntegrable
        (fun x ↦ κp * (2 * E * κp * h₀ ^ 3 - E * κp * u x ^ 3 + 6 * M) / 3) volume 0 ℓ :=
      (((intervalIntegrable_const.sub (hu3.const_mul (E * κp))).add
        intervalIntegrable_const).const_mul κp).div_const 3
    have ht3 := intervalIntegrable_div_pow_of_ge_pos (le_of_lt hℓ) hh₀ hu.1 hu.2.2
      (2 * h₀ ^ 2 * κp * (E * κp * h₀ ^ 3 + 3 * M)) 2
    have ht4 := intervalIntegrable_div_pow_of_ge_pos (le_of_lt hℓ) hh₀ hu.1 hu.2.2
      (E * h₀ ^ 4 * κp ^ 2) 1
    have hfun : (fun x ↦ precurvatureDensity E M h₀ κp (u x)) =
        fun x ↦ (4 * (E * κp * h₀ ^ 3 + 3 * M) ^ 2 / (3 * E)) / u x ^ 3 -
          κp * (2 * E * κp * h₀ ^ 3 - E * κp * u x ^ 3 + 6 * M) / 3 -
          (2 * h₀ ^ 2 * κp * (E * κp * h₀ ^ 3 + 3 * M)) / u x ^ 2 +
          (E * h₀ ^ 4 * κp ^ 2) / u x ^ 1 := by
      ext x
      simp [precurvatureDensity, pow_one, div_div]
    rw [hfun]
    exact ((ht1.sub ht2).sub ht3).add ht4
  exact const_height_le_integral_of_convexOn hℓ
    (strictConvexOn_precurvatureDensity hE hh₀ hκp).convexOn
    (continuousOn_precurvatureDensity hE hh₀) hu hgu_int

/-- Section 4.3.1 (regularized, any $\tau > 0$): under a spatially constant bending moment $M$ and
constant initial height $h_0 > 0$, independently of the sign of $\kappa^p \ne 0$ and of $\tau > 0$,
the uniform profile $h_1(x) \equiv m_1 / \ell$ lies in `RegularizedAdmissibleHeights` and globally
minimizes `regularizedObjective` over all profiles in `RegularizedAdmissibleHeights` with
integrable cubic height power. -/
theorem uniformGrowth_isRegularizedMinimizer_precurvature {E ℓ τ M h₀ κp m₁ : ℝ}
    (hE : 0 < E) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hh₀ : 0 < h₀) (hκp : κp ≠ 0) (hm₁ : h₀ * ℓ ≤ m₁) :
    (fun _ : ℝ ↦ m₁ / ℓ) ∈ RegularizedAdmissibleHeights ℓ (fun _ ↦ h₀) m₁ ∧
      ∀ u ∈ RegularizedAdmissibleHeights ℓ (fun _ ↦ h₀) m₁,
        IntervalIntegrable (fun x ↦ u x ^ 3) volume 0 ℓ →
        regularizedObjective ℓ τ
            (oneLayerMeanCompliance E ℓ (fun _ ↦ M) (fun _ ↦ h₀) (fun _ ↦ 0) (fun _ ↦ κp))
            (fun _ ↦ h₀) (fun _ ↦ m₁ / ℓ) ≤
          regularizedObjective ℓ τ
            (oneLayerMeanCompliance E ℓ (fun _ ↦ M) (fun _ ↦ h₀) (fun _ ↦ 0) (fun _ ↦ κp))
            (fun _ ↦ h₀) u := by
  obtain ⟨hadm, hbase⟩ := uniformGrowth_isGrowthMinimizer_precurvature (M := M) hE hℓ hh₀ hκp hm₁
  refine ⟨⟨hadm, intervalIntegrable_const⟩, fun u hu hu3 ↦ ?_⟩
  have h1 := hbase u hu.1 hu3
  have hquad_conv : ConvexOn ℝ (Ici h₀) (fun y : ℝ ↦ (y - h₀) ^ 2) := by
    refine ⟨convex_Ici h₀, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : a * (x - h₀) ^ 2 + b * (y - h₀) ^ 2 - (a * x + b * y - h₀) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      ring
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    linarith
  have h2 := const_height_le_integral_of_convexOn hℓ hquad_conv
    ((continuousOn_id.sub continuousOn_const).pow 2) hu.1 hu.2
  have hpen : 0 ≤ (1 : ℝ) / (2 * τ) := div_nonneg zero_le_one (by linarith)
  have h2_scaled := mul_le_mul_of_nonneg_left h2 hpen
  rw [regularizedObjective_def, regularizedObjective_def]
  linarith

end Papers.arxiv_2605_13602

end
