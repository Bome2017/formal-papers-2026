module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadeus Brandes, "The Preservation
   Tradeoff: A Thermodynamic Bound in the Diminishing-Returns Regime", arXiv:2602.06046 (v2),
   https://arxiv.org/abs/2602.06046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06046.Stiffness
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Diminishing-Returns Regime and Unconditional 50% Upper Bound

This module formalizes Section 4, the upper-bound theory of Section 5, and Appendix A of
Amadeus Brandes's *"The Preservation Tradeoff: A Thermodynamic Bound in the Diminishing-Returns
Regime"* (`arXiv:2602.06046v2`):

1. **Exponential-saturation reliability & Diminishing-Returns Regime (Definition 1)**:
   $R(\kappa) = 1 - e^{-g(\kappa)}$ with $g(0) = 0$, $g'(\kappa) > 0$ for $\kappa > 0$, and $g$
   concave on $[0, \infty)$ (`ConcaveOn ℝ (Set.Ici 0) g`).
2. **Smooth saturation (Definition 2, Eq. 12)**: diminishing-returns regime with bounded rate decay
   $g'(0) / g'(1/2) \le M$ (e.g., $M \le 3$).
3. **Explicit stiffness formulas (Eqs. 13–14)**:
   $\mathcal{S}_\kappa = (e^{g(\kappa)} - 1) / (\kappa g'(\kappa))$ and, for the linear reference
   case $g(\kappa) = a\kappa$, $\mathcal{S}_\kappa = (e^{a\kappa} - 1) / (a\kappa)$.
4. **Lemma 1 & Appendix A $C^2$ derivatives (Eqs. 21–26)**: $\varphi(\kappa) = R(\kappa) -
\kappa R'(\kappa)$
   satisfies $\varphi(0) = 0$, $\varphi'(\kappa) = -\kappa R''(\kappa)$,
   $R''(\kappa) = (g''(\kappa) - (g'(\kappa))^2) e^{-g(\kappa)} < 0$, and $\varphi(\kappa) > 0$
   for all $\kappa > 0$.
5. **Theorem 1 (Upper Bound) & $\kappa^* < 1/2$ (Eq. 15, Eqs. 27–28)**: $\mathcal{S}_\kappa > 1$
for all
   $\kappa > 0$ with $\lim_{\kappa \to 0^+} \mathcal{S}_\kappa = 1$ (sharpness illustrated by
   $g(\kappa) = \sqrt{\kappa}$), implying $\kappa^* < 1/2$ at every interior optimum.

## Main declarations

* `Papers.arxiv_2602_06046.expSaturationReliability`,
  `Papers.arxiv_2602_06046.expSaturationReliability_def`,
  `Papers.arxiv_2602_06046.IsDiminishingReturnsRegime`,
  `Papers.arxiv_2602_06046.isDiminishingReturnsRegime_of_secondDeriv_nonpos`,
  `Papers.arxiv_2602_06046.isDiminishingReturnsRegime_linear`,
  `Papers.arxiv_2602_06046.IsSmoothSaturation`,
  `Papers.arxiv_2602_06046.isSmoothSaturation_linear`.
* `Papers.arxiv_2602_06046.preservationStiffness_expSaturation_eq`,
  `Papers.arxiv_2602_06046.preservationStiffness_linear_eq`.
* `Papers.arxiv_2602_06046.phiFunction`,
  `Papers.arxiv_2602_06046.hasDerivAt_second_expSaturation`,
  `Papers.arxiv_2602_06046.hasDerivAt_phiFunction`,
  `Papers.arxiv_2602_06046.lemma_one_phi_pos_of_twice_deriv`,
  `Papers.arxiv_2602_06046.lemma_one_phi_pos`.
* `Papers.arxiv_2602_06046.theorem_one_stiffness_gt_one`,
  `Papers.arxiv_2602_06046.theorem_one_stiffness_tendsto_one`,
  `Papers.arxiv_2602_06046.sqrt_exponent_stiffness_eq`,
  `Papers.arxiv_2602_06046.optimal_maintenance_lt_half_of_isLocalMax`,
  `Papers.arxiv_2602_06046.optimal_maintenance_lt_half_of_isMaxOn_Icc`.

## Source correspondence

In `main.tex` (`arXiv:2602.06046v2`):
* Section 4 (The Diminishing-Returns Regime):
  - Definition 1: `expSaturationReliability`, `IsDiminishingReturnsRegime`,
    `isDiminishingReturnsRegime_of_secondDeriv_nonpos`, `isDiminishingReturnsRegime_linear`.
  - Definition 2 (Eq. 12): `IsSmoothSaturation`, `isSmoothSaturation_linear`.
  - Eqs. 13 and 14:
    `preservationStiffness_expSaturation_eq`, `preservationStiffness_linear_eq`.
* Section 5 (The Preservation Band) & Appendix A:
  - Lemma 1 & Steps 1–4 (Eqs. 21–26): `phiFunction`, `hasDerivAt_second_expSaturation`,
    `hasDerivAt_phiFunction`, `lemma_one_phi_pos_of_twice_deriv`, `lemma_one_phi_pos`.
  - Theorem 1 (Eqs. 27–28): `theorem_one_stiffness_gt_one`,
    `theorem_one_stiffness_tendsto_one`, `sqrt_exponent_stiffness_eq`.
  - Eq. 15: `optimal_maintenance_lt_half_of_isLocalMax`,
    `optimal_maintenance_lt_half_of_isMaxOn_Icc`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_06046

open Filter Set
open scoped Topology

/-! ### Exponential-Saturation Reliability and Regime Definitions -/

/-- Exponential-saturation reliability function $R(\kappa) = 1 - e^{-g(\kappa)}$. -/
def expSaturationReliability (g : ℝ → ℝ) (κ : ℝ) : ℝ :=
  1 - Real.exp (-g κ)

/-- Definitional unfolding of `expSaturationReliability`. -/
theorem expSaturationReliability_def (g : ℝ → ℝ) (κ : ℝ) :
    expSaturationReliability g κ = 1 - Real.exp (-g κ) :=
  rfl

/-- Definition 1 (Diminishing-Returns Regime): a system operates in the diminishing-returns
regime if its reliability takes the form $R(\kappa) = 1 - e^{-g(\kappa)}$ with $g(0) = 0$, $g$
concave on $[0, \infty)$, and $g$ differentiable on $[0, \infty)$ with $g'(\kappa) > 0$ for all
$\kappa > 0$. -/
structure IsDiminishingReturnsRegime (g : ℝ → ℝ) : Prop where
  zero_eq : g 0 = 0
  concaveOn : ConcaveOn ℝ (Set.Ici 0) g
  differentiableOn : DifferentiableOn ℝ g (Set.Ici 0)
  deriv_pos : ∀ {κ : ℝ}, 0 < κ → 0 < deriv g κ

/-- Sufficient $C^2$ criterion for `IsDiminishingReturnsRegime`: if $g(0) = 0$, $g$ is
differentiable on $[0, \infty)$ with $g'(\kappa) > 0$ for $\kappa > 0$, and $g'$ has nonpositive
derivative $g''(\kappa) \le 0$ for $\kappa > 0$, then $g$ is concave on $[0, \infty)$ and
satisfies Definition 1. -/
theorem isDiminishingReturnsRegime_of_secondDeriv_nonpos {g g'' : ℝ → ℝ}
    (hg0 : g 0 = 0)
    (hdiff : DifferentiableOn ℝ g (Set.Ici 0))
    (hpos : ∀ {κ : ℝ}, 0 < κ → 0 < deriv g κ)
    (hg'' : ∀ {κ : ℝ}, 0 < κ → HasDerivAt (deriv g) (g'' κ) κ)
    (hnonpos : ∀ {κ : ℝ}, 0 < κ → g'' κ ≤ 0) :
    IsDiminishingReturnsRegime g where
  zero_eq := hg0
  concaveOn := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hdiff.continuousOn
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact (hdiff.differentiableAt (Ici_mem_nhds hx)).differentiableWithinAt) ?_
    rw [interior_Ici]
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx ↦ (hg'' hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact (hg'' hx).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioi]
    intro x hx
    rw [(hg'' hx).deriv]
    exact hnonpos hx
  differentiableOn := hdiff
  deriv_pos := hpos

/-- The linear reference exponent $g(\kappa) = a\kappa$ ($a > 0$) belongs to the
diminishing-returns regime. -/
theorem isDiminishingReturnsRegime_linear {a : ℝ} (ha : 0 < a) :
    IsDiminishingReturnsRegime (fun κ ↦ a * κ) where
  zero_eq := by simp
  concaveOn := (LinearMap.mulLeft ℝ a).concaveOn (convex_Ici 0)
  differentiableOn := (differentiable_id.const_mul a).differentiableOn
  deriv_pos := by
    intro κ _
    have hd : HasDerivAt (fun x : ℝ ↦ a * x) a κ := by
      simpa using (hasDerivAt_id κ).const_mul a
    rw [hd.deriv]
    exact ha

/-- Definition 2 (Smooth Saturation): a diminishing-returns system exhibits smooth saturation
with parameter $M > 0$ if $g'(0) > 0$, $g'(1/2) > 0$, and $g'(0) / g'(1/2) \le M$. -/
structure IsSmoothSaturation (g : ℝ → ℝ) (M : ℝ) : Prop extends IsDiminishingReturnsRegime g where
  bound_pos : 0 < M
  deriv_zero_pos : 0 < deriv g 0
  deriv_half_pos : 0 < deriv g (1 / 2)
  rate_ratio_le : deriv g 0 / deriv g (1 / 2) ≤ M

/-- The linear reference exponent $g(\kappa) = a\kappa$ ($a > 0$) exhibits smooth saturation
with $M = 1$. -/
theorem isSmoothSaturation_linear {a : ℝ} (ha : 0 < a) :
    IsSmoothSaturation (fun κ ↦ a * κ) 1 where
  toIsDiminishingReturnsRegime := isDiminishingReturnsRegime_linear ha
  bound_pos := zero_lt_one
  deriv_zero_pos := by
    have hd : HasDerivAt (fun x : ℝ ↦ a * x) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    rwa [hd.deriv]
  deriv_half_pos := by
    have hd : HasDerivAt (fun x : ℝ ↦ a * x) a (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul a
    rwa [hd.deriv]
  rate_ratio_le := by
    have hd0 : deriv (fun x : ℝ ↦ a * x) 0 = a := by
      simp
    have hdh : deriv (fun x : ℝ ↦ a * x) (1 / 2) = a := by
      simp
    rw [hd0, hdh, div_self ha.ne']

/-! ### Basic Properties and Explicit Stiffness Formulas -/

/-- At $\kappa = 0$, $R(0) = 1 - e^{-g(0)} = 0$ whenever $g(0) = 0$. -/
@[simp]
theorem expSaturationReliability_zero {g : ℝ → ℝ} (hg0 : g 0 = 0) :
    expSaturationReliability g 0 = 0 := by
  rw [expSaturationReliability_def, hg0, neg_zero, Real.exp_zero, sub_self]

/-- Strictly positive exponent $g(\kappa) > 0$ implies $0 < R(\kappa) < 1$. -/
theorem expSaturationReliability_mem_Ioo {g : ℝ → ℝ} {κ : ℝ} (hg : 0 < g κ) :
    expSaturationReliability g κ ∈ Set.Ioo 0 1 := by
  rw [expSaturationReliability_def]
  refine ⟨?_, ?_⟩
  · have hlt : Real.exp (-g κ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hg)
    linarith
  · have hpos : 0 < Real.exp (-g κ) := Real.exp_pos (-g κ)
    linarith

/-- In the diminishing-returns regime, $g(\kappa) > 0$ for every $\kappa > 0$. -/
theorem IsDiminishingReturnsRegime.pos_of_pos {g : ℝ → ℝ} (hg : IsDiminishingReturnsRegime g)
    {κ : ℝ} (hκ : 0 < κ) : 0 < g κ := by
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg.differentiableOn.continuousOn ?_
    rw [interior_Ici]
    intro x hx
    exact hg.deriv_pos hx
  have hlt := hmono (le_refl 0) hκ.le hκ
  rwa [hg.zero_eq] at hlt

/-- First derivative of $R(\kappa) = 1 - e^{-g(\kappa)}$:
$R'(\kappa) = g'(\kappa) e^{-g(\kappa)}$. -/
theorem hasDerivAt_expSaturationReliability {g : ℝ → ℝ} {g' κ : ℝ}
    (hg : HasDerivAt g g' κ) :
    HasDerivAt (expSaturationReliability g) (g' * Real.exp (-g κ)) κ := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (-g x)) (Real.exp (-g κ) * (-g')) κ := by
    convert (Real.hasDerivAt_exp (-g κ)).comp κ hg.neg using 1
    ext x
    simp
  exact ((hasDerivAt_const κ (1 : ℝ)).sub hexp).congr_deriv (by ring)

/-- Explicit stiffness formula (Eq. 13): for $R(\kappa) = 1 - e^{-g(\kappa)}$
with $\kappa \neq 0$ and $g'(\kappa) \neq 0$,
$\mathcal{S}_\kappa = (e^{g(\kappa)} - 1) / (\kappa g'(\kappa))$. -/
theorem preservationStiffness_expSaturation_eq {g : ℝ → ℝ} {g' κ : ℝ}
    (hκ : κ ≠ 0) (hg : HasDerivAt g g' κ) (hg' : g' ≠ 0) :
    preservationStiffness (expSaturationReliability g) κ =
      (Real.exp (g κ) - 1) / (κ * g') := by
  rw [preservationStiffness_eq_of_hasDerivAt (hasDerivAt_expSaturationReliability hg),
    expSaturationReliability_def, Real.exp_neg]
  have hexp : Real.exp (g κ) ≠ 0 := (Real.exp_pos (g κ)).ne'
  field_simp

/-- Linear reference stiffness formula (Eq. 14): for $g(\kappa) = a\kappa$
with $a \neq 0$ and $\kappa \neq 0$, $\mathcal{S}_\kappa = (e^{a\kappa} - 1) / (a\kappa)$. -/
theorem preservationStiffness_linear_eq {a κ : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0) :
    preservationStiffness (expSaturationReliability (fun x ↦ a * x)) κ =
      (Real.exp (a * κ) - 1) / (a * κ) := by
  have hg : HasDerivAt (fun x : ℝ ↦ a * x) a κ := by
    simpa using (hasDerivAt_id κ).const_mul a
  rw [preservationStiffness_expSaturation_eq hκ hg ha, mul_comm κ a]

/-! ### Lemma 1 and Appendix A Second-Derivative Proof -/

/-- Auxiliary response function $\varphi(\kappa) = R(\kappa) - \kappa R'(\kappa)$ of Lemma 1. -/
def phiFunction (R : ℝ → ℝ) (κ : ℝ) : ℝ :=
  R κ - κ * deriv R κ

/-- Definitional unfolding of `phiFunction`. -/
theorem phiFunction_def (R : ℝ → ℝ) (κ : ℝ) :
    phiFunction R κ = R κ - κ * deriv R κ :=
  rfl

/-- Lemma 1 Step 1 (Boundary behavior): $\varphi(0) = 0$ whenever $R(0) = 0$. -/
@[simp]
theorem phiFunction_zero {R : ℝ → ℝ} (hR0 : R 0 = 0) :
    phiFunction R 0 = 0 := by
  simp [phiFunction_def, hR0]

/-- Appendix A Step 3: for $R(\kappa) = 1 - e^{-g(\kappa)}$,
$R''(\kappa) = (g''(\kappa) - (g'(\kappa))^2) e^{-g(\kappa)}$. -/
theorem hasDerivAt_second_expSaturation {g g' g'' : ℝ → ℝ} {κ : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : HasDerivAt g' (g'' κ) κ) :
    HasDerivAt (deriv (expSaturationReliability g))
      ((g'' κ - (g' κ) ^ 2) * Real.exp (-g κ)) κ := by
  have hfun : deriv (expSaturationReliability g) = fun x ↦ g' x * Real.exp (-g x) := by
    ext x
    exact (hasDerivAt_expSaturationReliability (hg x)).deriv
  rw [hfun]
  have hexp : HasDerivAt (fun x ↦ Real.exp (-g x)) (Real.exp (-g κ) * (-g' κ)) κ := by
    convert (Real.hasDerivAt_exp (-g κ)).comp κ (hg κ).neg using 1
    ext x
    simp
  exact (hg'.mul hexp).congr_deriv (by ring)

/-- Appendix A Step 2: $\varphi'(\kappa) = -\kappa R''(\kappa)$. -/
theorem hasDerivAt_phiFunction {R : ℝ → ℝ} {r' r'' κ : ℝ}
    (hR : HasDerivAt R r' κ)
    (hR' : HasDerivAt (deriv R) r'' κ) :
    HasDerivAt (phiFunction R) (-κ * r'') κ := by
  have hprod : HasDerivAt (fun x : ℝ ↦ x * deriv R x) (1 * deriv R κ + κ * r'') κ :=
    (hasDerivAt_id κ).mul hR'
  rw [hR.deriv] at hprod
  exact (hR.sub hprod).congr_deriv (by ring)

/-- Lemma 1 (Appendix A $C^2$ derivation): for $R(\kappa) = 1 - e^{-g(\kappa)}$
with $g(0) = 0$, $g'(\kappa) > 0$, and $g''(\kappa) \le 0$, we have $\varphi(\kappa) > 0$ for all
$\kappa > 0$. -/
theorem lemma_one_phi_pos_of_twice_deriv {g g' g'' : ℝ → ℝ}
    (hg0 : g 0 = 0)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hpos : ∀ {κ : ℝ}, 0 < κ → 0 < g' κ)
    (hnonpos : ∀ {κ : ℝ}, 0 < κ → g'' κ ≤ 0)
    {κ : ℝ} (hκ : 0 < κ) :
    0 < phiFunction (expSaturationReliability g) κ := by
  set R := expSaturationReliability g
  have hR0 : R 0 = 0 := expSaturationReliability_zero hg0
  have hderiv : ∀ x, HasDerivAt (phiFunction R)
      (-x * ((g'' x - (g' x) ^ 2) * Real.exp (-g x))) x := fun x ↦
    hasDerivAt_phiFunction (hasDerivAt_expSaturationReliability (hg x))
      (hasDerivAt_second_expSaturation hg (hg' x))
  have hmono : StrictMonoOn (phiFunction R) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(hderiv x).deriv]
    have hsq : 0 < (g' x) ^ 2 := sq_pos_of_pos (hpos hx)
    have hgnp : g'' x ≤ 0 := hnonpos hx
    have hhexp : 0 < Real.exp (-g x) := Real.exp_pos (-g x)
    have hpos_prod : 0 < x * (((g' x) ^ 2 - g'' x) * Real.exp (-g x)) :=
      mul_pos hx (mul_pos (by linarith) hhexp)
    linarith
  have hlt := hmono (le_refl 0) hκ.le hκ
  rwa [phiFunction_zero hR0] at hlt

/-- Lemma 1 (general differentiable concave $g$): for any system in the
diminishing-returns regime, $\varphi(\kappa) = R(\kappa) - \kappa R'(\kappa) > 0$ for all
$\kappa > 0$. -/
theorem lemma_one_phi_pos {g : ℝ → ℝ} (hg : IsDiminishingReturnsRegime g)
    {κ : ℝ} (hκ : 0 < κ) :
    0 < phiFunction (expSaturationReliability g) κ := by
  have hg_diff : DifferentiableAt ℝ g κ := hg.differentiableOn.differentiableAt (Ici_mem_nhds hκ)
  have hslope : deriv g κ * κ ≤ g κ - g 0 := by
    have hsec : ∀ t ∈ Set.Ioo (0 : ℝ) 1, slope g κ (t * κ) * κ ≤ g κ - g 0 := by
      intro t ht
      have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
      have hk_mem : κ ∈ Set.Ici 0 := hκ.le
      have hconv := hg.concaveOn.2 h0_mem hk_mem
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, mul_zero, zero_add] at hconv
      rw [slope_def_field]
      have hden : t * κ - κ = -((1 - t) * κ) := by ring
      have h1mt : 0 < (1 - t) * κ := mul_pos (sub_pos.mpr ht.2) hκ
      rw [hden, div_neg, neg_mul, div_mul_eq_mul_div, neg_le, le_div_iff₀ h1mt]
      nlinarith
    have ht_tendsto : Tendsto (fun t : ℝ ↦ t * κ) (𝓝[<] 1) (𝓝[≠] κ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : ContinuousAt (fun t : ℝ ↦ t * κ) 1 := continuousAt_id.mul continuousAt_const
        have hwithin : ContinuousWithinAt (fun t : ℝ ↦ t * κ) (Set.Iio 1) 1 :=
          h1.continuousWithinAt
        rw [ContinuousWithinAt, one_mul] at hwithin
        exact hwithin
      · filter_upwards [eventually_nhdsWithin_of_forall (fun t (ht : t < 1) ↦ ht)] with t ht
        exact (mul_lt_of_lt_one_left hκ ht).ne
    have hlim : Tendsto (fun t : ℝ ↦ slope g κ (t * κ) * κ) (𝓝[<] 1) (𝓝 (deriv g κ * κ)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hg_diff.hasDerivAt).comp ht_tendsto).mul_const κ
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hsec t ht
  rw [hg.zero_eq, sub_zero] at hslope
  have hgk_pos : 0 < g κ := hg.pos_of_pos hκ
  have hexp_lt : g κ < Real.exp (g κ) - 1 := by
    linarith [Real.add_one_lt_exp hgk_pos.ne']
  have hR_deriv : HasDerivAt (expSaturationReliability g) (deriv g κ * Real.exp (-g κ)) κ :=
    hasDerivAt_expSaturationReliability hg_diff.hasDerivAt
  rw [phiFunction_def, hR_deriv.deriv, expSaturationReliability_def]
  have hrew : 1 - Real.exp (-g κ) - κ * (deriv g κ * Real.exp (-g κ)) =
      (Real.exp (g κ) - 1 - κ * deriv g κ) * Real.exp (-g κ) := by
    rw [Real.exp_neg]
    have hexp_ne : Real.exp (g κ) ≠ 0 := (Real.exp_pos (g κ)).ne'
    field_simp
  rw [hrew, mul_comm κ (deriv g κ)]
  have hpos_num : 0 < Real.exp (g κ) - 1 - deriv g κ * κ := by linarith
  exact mul_pos hpos_num (Real.exp_pos (-g κ))

/-! ### Theorem 1 (Upper Bound) and Unconditional $\kappa^* < 1/2$ -/

/-- **Theorem 1 (Upper Bound, part 1)**: for any system in the diminishing-returns regime, the
preservation stiffness satisfies $\mathcal{S}_\kappa > 1$ for all $\kappa > 0$. -/
theorem theorem_one_stiffness_gt_one {g : ℝ → ℝ} (hg : IsDiminishingReturnsRegime g)
    {κ : ℝ} (hκ : 0 < κ) :
    1 < preservationStiffness (expSaturationReliability g) κ := by
  have hg_diff : DifferentiableAt ℝ g κ := hg.differentiableOn.differentiableAt (Ici_mem_nhds hκ)
  have hR : HasDerivAt (expSaturationReliability g) (deriv g κ * Real.exp (-g κ)) κ :=
    hasDerivAt_expSaturationReliability hg_diff.hasDerivAt
  have hr'_pos : 0 < deriv g κ * Real.exp (-g κ) :=
    mul_pos (hg.deriv_pos hκ) (Real.exp_pos (-g κ))
  rw [one_lt_preservationStiffness_iff_of_hasDerivAt hκ hr'_pos hR]
  have hphi := lemma_one_phi_pos hg hκ
  rw [phiFunction_def, hR.deriv] at hphi
  linarith

/-- **Theorem 1 (Upper Bound, part 2)**: in the diminishing-returns regime, if $g$ is
differentiable at $0$ with $g'(0) > 0$ and $g'$ is right-continuous at $0$, then
$\lim_{\kappa \to 0^+} \mathcal{S}_\kappa = 1$. -/
theorem theorem_one_stiffness_tendsto_one {g : ℝ → ℝ}
    (hg : IsDiminishingReturnsRegime g)
    (hg0_deriv : HasDerivAt g (deriv g 0) 0)
    (hg'_cont : ContinuousWithinAt (deriv g) (Set.Ioi 0) 0)
    (hg'0_pos : 0 < deriv g 0) :
    Tendsto (preservationStiffness (expSaturationReliability g)) (𝓝[>] 0) (𝓝 1) := by
  set R := expSaturationReliability g
  have hR0 : R 0 = 0 := expSaturationReliability_zero hg.zero_eq
  have hR0_deriv : HasDerivAt R (deriv g 0) 0 := by
    simpa [hg.zero_eq] using hasDerivAt_expSaturationReliability hg0_deriv
  have hslope : Tendsto (slope R 0) (𝓝[≠] 0) (𝓝 (deriv g 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hR0_deriv
  have hslope_pos : Tendsto (fun κ : ℝ ↦ R κ / κ) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
    have hsub : Tendsto (slope R 0) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun x (hx : x ∈ Set.Ioi 0) ↦ hx.ne'))
    refine hsub.congr fun κ ↦ ?_
    rw [slope_def_field, hR0, sub_zero, sub_zero]
  have hexp0 : Tendsto (fun κ : ℝ ↦ Real.exp (-g κ)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x ↦ Real.exp (-g x)) 0 :=
      Real.continuous_exp.continuousAt.comp hg0_deriv.continuousAt.neg
    have hwithin : ContinuousWithinAt (fun x ↦ Real.exp (-g x)) (Set.Ioi 0) 0 :=
      hcont.continuousWithinAt
    rw [ContinuousWithinAt, hg.zero_eq, neg_zero, Real.exp_zero] at hwithin
    exact hwithin
  have hR'_tendsto : Tendsto (deriv R) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
    have hprod : Tendsto (fun κ : ℝ ↦ deriv g κ * Real.exp (-g κ)) (𝓝[>] 0) (𝓝 (deriv g 0 * 1)) :=
      Tendsto.mul hg'_cont hexp0
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_forall (fun x (hx : 0 < x) ↦ hx)] with x hx
    have hd : DifferentiableAt ℝ g x := hg.differentiableOn.differentiableAt (Ici_mem_nhds hx)
    exact (hasDerivAt_expSaturationReliability hd.hasDerivAt).deriv.symm
  have hdiv : Tendsto (fun κ : ℝ ↦ (R κ / κ) / deriv R κ) (𝓝[>] 0)
      (𝓝 (deriv g 0 / deriv g 0)) :=
    hslope_pos.div hR'_tendsto hg'0_pos.ne'
  rw [div_self hg'0_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_forall (fun x (hx : 0 < x) ↦ hx)] with _ _
  rw [preservationStiffness_def, div_div, mul_comm]

/-- Sharpness of finite $g'(0)$ in Theorem 1: for the infinite-initial-slope concave exponent
$g(\kappa) = \sqrt{\kappa}$ ($\kappa > 0$),
$\mathcal{S}_\kappa = 2 (e^{\sqrt{\kappa}} - 1) / \sqrt{\kappa} > 2$. -/
theorem sqrt_exponent_stiffness_eq {κ : ℝ} (hκ : 0 < κ) :
    preservationStiffness (expSaturationReliability Real.sqrt) κ =
      2 * ((Real.exp (Real.sqrt κ) - 1) / Real.sqrt κ) := by
  have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hg : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt κ)) κ := Real.hasDerivAt_sqrt hκ.ne'
  have hg' : (1 / (2 * Real.sqrt κ)) ≠ 0 := by positivity
  rw [preservationStiffness_expSaturation_eq hκ.ne' hg hg']
  have hsq_mul : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
  field_simp [hκ.ne', hsq_pos.ne']
  have hsq_pow : Real.sqrt κ ^ 2 = κ := by
    rw [sq, hsq_mul]
  rw [hsq_pow]

/-- Unconditional upper bound (Eq. 15): for any system in the
diminishing-returns regime, every interior local maximizer $\kappa^* \in (0, 1)$ of effective
throughput satisfies $\kappa^* < 1 / 2$. -/
theorem optimal_maintenance_lt_half_of_isLocalMax {g : ℝ → ℝ}
    (hg : IsDiminishingReturnsRegime g) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1)
    (hmax : IsLocalMax (effectiveThroughput (expSaturationReliability g)) κ) :
    κ < 1 / 2 := by
  have hg_diff : DifferentiableAt ℝ g κ := hg.differentiableOn.differentiableAt (Ici_mem_nhds hκ.1)
  have hR : HasDerivAt (expSaturationReliability g) (deriv g κ * Real.exp (-g κ)) κ :=
    hasDerivAt_expSaturationReliability hg_diff.hasDerivAt
  have hRpos : 0 < expSaturationReliability g κ :=
    (expSaturationReliability_mem_Ioo (hg.pos_of_pos hκ.1)).1
  have hid := stiffness_odds_identity_of_isLocalMax hκ hmax hR hRpos.ne'
  have hgt := theorem_one_stiffness_gt_one hg hκ.1
  rw [hid] at hgt
  exact (one_lt_resourceOdds_iff hκ.1).mp hgt

/-- Unconditional upper bound (Eq. 15, global optimum): for any system in the
diminishing-returns regime, every interior global maximizer $\kappa^* \in (0, 1)$ of effective
throughput on $[0, 1]$ satisfies $\kappa^* < 1 / 2$. -/
theorem optimal_maintenance_lt_half_of_isMaxOn_Icc {g : ℝ → ℝ}
    (hg : IsDiminishingReturnsRegime g) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1)
    (hmax : IsMaxOn (effectiveThroughput (expSaturationReliability g)) (Set.Icc 0 1) κ) :
    κ < 1 / 2 :=
  optimal_maintenance_lt_half_of_isLocalMax hg hκ (hmax.isLocalMax (Icc_mem_nhds hκ.1 hκ.2))

end Papers.arxiv_2602_06046
