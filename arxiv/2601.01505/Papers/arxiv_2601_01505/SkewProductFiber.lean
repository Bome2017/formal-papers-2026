module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ioffredi, Stefano Marmi, Matteo
   Tanzi, "Chaos and Synchronization in Financial Leverages Dynamics: Modeling Systemic Risk
   with Coupled Unimodal Maps", arXiv:2601.01505 (v2), https://arxiv.org/abs/2601.01505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.LorenzMap.SkewProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2601_01505.UnimodalAndSync

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Skew-Product Dynamics: Fiber Synchronization and Negative Lyapunov Exponent

This module formalizes the skew-product limit ($\pi_1 = 0, \pi_2 = 1$) introduced in
Section 3.3.1 (`\label{Sec:Skew}`, `main.tex`, lines 486–535) of Ioffredi, Marmi, and Tanzi
(`arXiv:2601.01505v2`):

1. **Fiber map $f_y(x)$ and its analytic properties (`main.tex`, lines 493–499)**:
   `fiberMap` defines
   $$f_y(x) = \left(\frac{\omega_1}{x^2} +
     \frac{(1 - \omega_1)\gamma^2\alpha^2\Sigma_\varepsilon}{(1 + \gamma - y)^2}\right)^{-1/2}.$$
   `twoBankStep_zero_weight_eq` shows that `twoBankStep` at $\pi_1 = 0, \pi_2 = 1$ is the skew
   product $(x, y) \mapsto (f_y(x), T(y))$, and `twoBankStep_zero_weight_skewProd` conjugates it
   via coordinate swap to `Dynamics.skewProd (singleMap p ω₂) (fiberMap p ω₁)`.
   `hasDerivAt_fiberMap`, `fiberMap_strictMonoOn`, `fiberMap_strictAnti_param`,
   `fiberMap_strictConcaveOn`, and `tendsto_fiberMap_atTop` prove that for $\omega_1 \in (0, 1)$
   and $y < 1 + \gamma$, $f_y$ is strictly increasing, strictly concave, strictly decreasing in
   the forcing state $y$, and approaches the horizontal asymptote
   $(1 + \gamma - y) / (\sqrt{1 - \omega_1}\,\gamma\alpha\sqrt{\Sigma_\varepsilon})$ as
   $x \to \infty$.
2. **Invertible extension $\hat{I}$ (`main.tex`, lines 515–516)**:
   `NaturalExt` defines $\hat{I} = \{(\lambda_{2,i})_{i \in \mathbb{Z}} \in I^{\mathbb{Z}} :
   \forall i \in \mathbb{Z},\; T(\lambda_{2,i}) = \lambda_{2,i+1}\}$, equipped with the shift
   homeomorphism `naturalExtShift` ($\hat{T} : \hat{I} \simeqₜ \hat{I}$) and $n$-step fiber
   composition `fiberIter` ($f^n_{\pmb{\lambda}}$).
3. **Theorem 2 (Synchronization on the Fiber, `main.tex`, lines 519–524)**:
   `fiber_synchronization_of_pos` (and its specialization `fiber_synchronization` to $[1, \infty)$)
   proves that for $\omega_1 \in [0, 1)$, any forcing orbit $\pmb{\lambda} \in \hat{I}$ in a
   compact subinterval $[1, M_2] \subset [1, 1 + \gamma)$, and any positive initial conditions
   $\lambda_{1,0}, \lambda_{1,0}' > 0$ (in particular $\lambda_{1,0}, \lambda_{1,0}' \in
   [1, \infty)$),
   $\lim_{n \to \infty} |f^n_{\pmb{\lambda}}(\lambda_{1,0}) - f^n_{\pmb{\lambda}}(\lambda_{1,0}')|
   = 0$.
4. **Theorem 3 (Negative Lyapunov Exponent on the Fiber, `main.tex`, lines 529–534)**:
   `deriv_fiberIter_eq` proves the exact telescoping derivative identity
   $(f^n_{\pmb{\lambda}})'(x_0) = \omega_1^n (f^n_{\pmb{\lambda}}(x_0) / x_0)^3$, and
   `fiber_lyapunov_exponent_eq` / `fiber_negative_lyapunov_exponent` establish
   $\lim_{n \to \infty} \frac{1}{n} \log |(f^n_{\pmb{\lambda}})'(\lambda_{1,0})| =
   \log \omega_1 < 0$
   for all $\omega_1 \in (0, 1)$ and $\lambda_{1,0} \in [1, \infty)$.

## Main declarations

- `fiberMap`, `twoBankStep_zero_weight_eq`, `twoBankStep_zero_weight_skewProd`, `fiberMap_pos`,
  `hasDerivAt_fiberMap`, `fiberMap_strictMonoOn`, `fiberMap_strictAnti_param`,
  `fiberMap_strictConcaveOn`, `tendsto_fiberMap_atTop`: fiber map and shape properties.
- `NaturalExt`, `naturalExtShift`, `fiberIter`: invertible extension and $n$-step fiber iterates.
- `fiber_synchronization_of_pos`, `fiber_synchronization`: Theorem 2 (Synchronization on the
  Fiber).
- `deriv_fiberIter_eq`, `fiber_lyapunov_exponent_eq`, `fiber_negative_lyapunov_exponent`:
  Theorem 3 (Negative Lyapunov Exponent on the Fiber).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.01505v2`), Section 3.3.1
(`\label{Sec:Skew}`, lines 486–535).

## Formalization notes

- None. Note that Theorem 2 requires $\omega_1 \in [0, 1)$ and Theorem 3 requires
  $\omega_1 \in (0, 1)$ (at $\omega_1 = 0$, $f_y$ is constant with zero derivative; at
  $\omega_1 = 1$, $f_y(x) = x$ is the identity with zero Lyapunov exponent).
-/

namespace Papers.arxiv_2601_01505

open Filter Topology PaperLib

@[expose] public section

/-! ### Fiber Map $f_y(x)$ and Its Analytic Shape Properties -/

/-- Fiber update map $f_y : \mathbb{R} \to \mathbb{R}$ for the forced small bank in the
skew-product regime $\pi_1 = 0, \pi_2 = 1$ (`main.tex`, line 497):
$$f_y(x) = \left(\frac{\omega_1}{x^2} +
  \frac{(1 - \omega_1)\gamma^2\alpha^2\Sigma_\varepsilon}{(1 + \gamma - y)^2}\right)^{-1/2}.$$ -/
noncomputable def fiberMap (p : ModelParams) (ω₁ y x : ℝ) : ℝ :=
  (ω₁ / x ^ 2 + (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding for `fiberMap`. -/
lemma fiberMap_def (p : ModelParams) (ω₁ y x : ℝ) :
    fiberMap p ω₁ y x =
      (ω₁ / x ^ 2 + (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2) ^
        (-(1 / 2 : ℝ)) :=
  rfl

/-- Note that `fiberMap p ω₁ y x = singleMap p ω₁ x` when $y = x$, and in general `fiberMap`
replaces the self-leverage denominator $(1 + \gamma - x)^2$ by $(1 + \gamma - y)^2$. -/
lemma fiberMap_self_eq_singleMap (p : ModelParams) (ω₁ x : ℝ) :
    fiberMap p ω₁ x x = singleMap p ω₁ x := by
  simp only [fiberMap_def, singleMap_def]
  ring_nf

/-- At $\pi_1 = 0$ and $\pi_2 = 1$, `twoBankStep` reduces to the skew-product system
$(x, y) \mapsto (f_y(x), T(y))$ (`main.tex`, lines 493–498 and 512–514). -/
theorem twoBankStep_zero_weight_eq (p : ModelParams) (ω₁ ω₂ : ℝ) (z : ℝ × ℝ) :
    twoBankStep p ω₁ ω₂ 0 1 z = (fiberMap p ω₁ z.2 z.1, singleMap p ω₂ z.2) := by
  ext <;> simp only [twoBankStep_def, fiberMap_def, singleMap_def, zero_mul, one_mul, zero_add]
  ring_nf

/-- Skew-product formulation at $\pi_1 = 0, \pi_2 = 1$ using `Dynamics.skewProd`: swapping the
coordinates $(x, y) \mapsto (y, x)$ conjugates `twoBankStep p ω₁ ω₂ 0 1` to
`Dynamics.skewProd (singleMap p ω₂) (fiberMap p ω₁)`. -/
theorem twoBankStep_zero_weight_skewProd (p : ModelParams) (ω₁ ω₂ : ℝ) (z : ℝ × ℝ) :
    (twoBankStep p ω₁ ω₂ 0 1 z).swap =
      Dynamics.skewProd (singleMap p ω₂) (fiberMap p ω₁) z.swap := by
  rw [twoBankStep_zero_weight_eq, Dynamics.skewProd_apply]
  rfl

/-- Positivity of `fiberMap p ω₁ y x` for $\omega_1 \in [0, 1)$ and $y < 1 + \gamma$. -/
lemma fiberMap_pos (p : ModelParams) {ω₁ y : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    (hy : y < 1 + p.γ) (x : ℝ) :
    0 < fiberMap p ω₁ y x := by
  rw [fiberMap_def]
  refine Real.rpow_pos_of_pos ?_ _
  have h1 : 0 ≤ ω₁ / x ^ 2 := div_nonneg hω0 (sq_nonneg x)
  have h2 : 0 < (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 := by
    positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma, sub_pos.mpr hy]
  linarith

/-- Exact derivative formula for `fiberMap p ω₁ y` at $x > 0$:
$$f_y'(x) = \frac{\omega_1}{(\omega_1 + B(y) x^2)^{3/2}} =
  \omega_1 \left(\frac{f_y(x)}{x}\right)^3,$$
where
$B(y) = \frac{(1 - \omega_1)\gamma^2\alpha^2\Sigma_\varepsilon}{(1 + \gamma - y)^2}$. -/
lemma hasDerivAt_fiberMap (p : ModelParams) {ω₁ y x : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    (hy : y < 1 + p.γ) (hx : 0 < x) :
    HasDerivAt (fiberMap p ω₁ y)
      (ω₁ /
        (ω₁ + ((1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps /
          (1 + p.γ - y) ^ 2) * x ^ 2) ^ (3 / 2 : ℝ)) x := by
  set B : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2
  have hB_pos : 0 < B := by
    dsimp [B]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma, sub_pos.mpr hy]
  have hrad_pos : 0 < ω₁ + B * x ^ 2 := by positivity
  have hD_pos : 0 < ω₁ / x ^ 2 + B := by
    have : 0 ≤ ω₁ / x ^ 2 := div_nonneg hω0 (sq_nonneg x)
    linarith
  have hD_deriv : HasDerivAt (fun t : ℝ ↦ ω₁ * (t ^ 2)⁻¹ + B) (-2 * ω₁ / x ^ 3) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have hinv := hp.inv (pow_ne_zero 2 hx.ne')
    convert (hinv.const_mul ω₁).add_const B using 1
    norm_num
    field_simp [hx.ne']
  have hrpow := HasDerivAt.rpow_const hD_deriv (p := -(1 / 2 : ℝ)) (Or.inl hD_pos.ne')
  have heq_fn : (fun t : ℝ ↦ (ω₁ * (t ^ 2)⁻¹ + B) ^ (-(1 / 2 : ℝ))) = fiberMap p ω₁ y := by
    ext t
    simp [fiberMap_def, B, div_eq_mul_inv]
  rw [heq_fn] at hrpow
  convert hrpow using 1
  have hD_eq : ω₁ * (x ^ 2)⁻¹ + B = (ω₁ + B * x ^ 2) / x ^ 2 := by
    field_simp [hx.ne']
  rw [hD_eq, Real.div_rpow hrad_pos.le (sq_nonneg x)]
  have hden_pow : ((x ^ 2) ^ (-(1 / 2 : ℝ) - 1)) = (x ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    have hpow3 : (x ^ 3)⁻¹ = x ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_neg hx.le]
      norm_num
    rw [hpow3]
    congr 1
    norm_num
  have hnum_pow : ((ω₁ + B * x ^ 2) ^ (-(1 / 2 : ℝ) - 1)) =
      ((ω₁ + B * x ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hrad_pos.le]
    congr 1
    norm_num
  rw [hnum_pow, hden_pow]
  have hrad_ne : (ω₁ + B * x ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hrad_pos _).ne'
  field_simp [hx.ne', hrad_ne]

/-- Telescoping derivative relation $f_y'(x) = \omega_1 (f_y(x) / x)^3$ for $\omega_1 \in [0, 1)$,
$y < 1 + \gamma$, and $x > 0$. -/
lemma deriv_fiberMap_eq_mul_cube (p : ModelParams) {ω₁ y x : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    (hy : y < 1 + p.γ) (hx : 0 < x) :
    deriv (fiberMap p ω₁ y) x = ω₁ * (fiberMap p ω₁ y x / x) ^ 3 := by
  rw [(hasDerivAt_fiberMap p hω0 hω1 hy hx).deriv]
  set B : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2
  have hB_pos : 0 < B := by
    dsimp [B]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma, sub_pos.mpr hy]
  have hrad_pos : 0 < ω₁ + B * x ^ 2 := by positivity
  have hf_eq : fiberMap p ω₁ y x = x / Real.sqrt (ω₁ + B * x ^ 2) := by
    simpa [fiberMap_def, B] using rpow_neg_half_inv_sq_add hω0 hB_pos hx
  have hdiv : x / Real.sqrt (ω₁ + B * x ^ 2) / x = (Real.sqrt (ω₁ + B * x ^ 2))⁻¹ := by
    field_simp [hx.ne']
  rw [hf_eq, hdiv, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul hrad_pos.le]
  have h32 : (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 := by norm_num
  rw [h32, div_eq_mul_inv]

/-- Monotonicity of `fiberMap p ω₁ y` (`main.tex`, line 499): for $\omega_1 \in (0, 1)$ and
$y < 1 + \gamma$, $f_y$ is strictly increasing on $(0, \infty)$. -/
theorem fiberMap_strictMonoOn (p : ModelParams) {ω₁ y : ℝ} (hω0 : 0 < ω₁) (hω1 : ω₁ < 1)
    (hy : y < 1 + p.γ) :
    StrictMonoOn (fiberMap p ω₁ y) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_fiberMap p hω0.le hω1 hy hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [deriv_fiberMap_eq_mul_cube p hω0.le hω1 hy hx]
    have hf := fiberMap_pos p hω0.le hω1 hy x
    exact mul_pos hω0 (pow_pos (div_pos hf hx) 3)

/-- Strict anti-monotonicity of $y \mapsto f_y(x)$ on $(-\infty, 1 + \gamma)$ for
$\omega_1 \in [0, 1)$ and $x > 0$: larger forcing leverage $y$ yields strictly smaller forced
leverage $f_y(x)$. -/
theorem fiberMap_strictAnti_param (p : ModelParams) {ω₁ x y₁ y₂ : ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hx : 0 < x) (hy₂ : y₂ < 1 + p.γ) (hy : y₁ < y₂) :
    fiberMap p ω₁ y₂ x < fiberMap p ω₁ y₁ x := by
  have hy₁ : y₁ < 1 + p.γ := lt_trans hy hy₂
  have hd₁ : 0 < 1 + p.γ - y₁ := sub_pos.mpr hy₁
  have hd₂ : 0 < 1 + p.γ - y₂ := sub_pos.mpr hy₂
  have hC_pos : 0 < (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps := by
    positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
  have hD₁_pos : 0 < ω₁ / x ^ 2 +
      (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y₁) ^ 2 := by
    have : 0 ≤ ω₁ / x ^ 2 := div_nonneg hω0 (sq_nonneg x)
    positivity
  have hD_lt :
      ω₁ / x ^ 2 + (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y₁) ^ 2 <
        ω₁ / x ^ 2 + (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y₂) ^ 2 := by
    gcongr
  simpa [fiberMap_def] using
    Real.rpow_lt_rpow_of_neg hD₁_pos hD_lt (by norm_num : -(1 / 2 : ℝ) < 0)

/-- Strict concavity of `fiberMap p ω₁ y` (`main.tex`, line 499): for $\omega_1 \in (0, 1)$ and
$y < 1 + \gamma$, $f_y$ is strictly concave on $(0, \infty)$. -/
theorem fiberMap_strictConcaveOn (p : ModelParams) {ω₁ y : ℝ} (hω0 : 0 < ω₁) (hω1 : ω₁ < 1)
    (hy : y < 1 + p.γ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fiberMap p ω₁ y) := by
  set B : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2
  have hB_pos : 0 < B := by
    dsimp [B]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma, sub_pos.mpr hy]
  have hderiv_anti : StrictAntiOn (deriv (fiberMap p ω₁ y)) (Set.Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hx₁_nonneg : 0 ≤ x₁ := le_of_lt hx₁
    have heq₁ : deriv (fiberMap p ω₁ y) x₁ = ω₁ / (ω₁ + B * x₁ ^ 2) ^ (3 / 2 : ℝ) :=
      (hasDerivAt_fiberMap p hω0.le hω1 hy hx₁).deriv
    have heq₂ : deriv (fiberMap p ω₁ y) x₂ = ω₁ / (ω₁ + B * x₂ ^ 2) ^ (3 / 2 : ℝ) :=
      (hasDerivAt_fiberMap p hω0.le hω1 hy hx₂).deriv
    rw [heq₁, heq₂]
    have hr₁ : 0 < ω₁ + B * x₁ ^ 2 := by positivity
    have hr₂ : 0 < ω₁ + B * x₂ ^ 2 := by positivity
    have hrad_lt : ω₁ + B * x₁ ^ 2 < ω₁ + B * x₂ ^ 2 := by
      gcongr
    have hpow_lt : (ω₁ + B * x₁ ^ 2) ^ (3 / 2 : ℝ) < (ω₁ + B * x₂ ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow hr₁.le hrad_lt (by norm_num)
    exact div_lt_div_of_pos_left hω0 (Real.rpow_pos_of_pos hr₁ _) hpow_lt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_fiberMap p hω0.le hω1 hy hx).continuousAt.continuousWithinAt
  · simpa [interior_Ioi] using hderiv_anti

/-- Horizontal asymptote of `fiberMap p ω₁ y` as $x \to \infty$ (`main.tex`, line 499):
$$\lim_{x \to \infty} f_y(x) =
  \frac{1 + \gamma - y}{\sqrt{1 - \omega_1}\,\gamma\alpha\sqrt{\Sigma_\varepsilon}}.$$ -/
theorem tendsto_fiberMap_atTop (p : ModelParams) {ω₁ y : ℝ} (hω1 : ω₁ < 1) (hy : y < 1 + p.γ) :
    Tendsto (fiberMap p ω₁ y) atTop
      (nhds (((1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2) ^
        (-(1 / 2 : ℝ)))) := by
  set B : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2
  have hB_pos : 0 < B := by
    dsimp [B]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma, sub_pos.mpr hy]
  have hlim_zero : Tendsto (fun x : ℝ ↦ ω₁ / x ^ 2) atTop (nhds 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
    exact tendsto_const_nhds.div_atTop hpow
  have hlim_sum : Tendsto (fun x : ℝ ↦ ω₁ / x ^ 2 + B) atTop (nhds B) := by
    simpa using hlim_zero.add_const B
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) B :=
    Real.continuousAt_rpow_const _ _ (Or.inl hB_pos.ne')
  have heq : (fun x : ℝ ↦ (ω₁ / x ^ 2 + B) ^ (-(1 / 2 : ℝ))) = fiberMap p ω₁ y :=
    funext fun x ↦ by simp [fiberMap_def, B]
  rw [← heq]
  exact hcont.tendsto.comp hlim_sum

/-! ### Invertible Extension $\hat{I}$ and $n$-Step Fiber Composition -/

/-- Invertible extension (natural extension) $\hat{I}$ of the forcing bank map $T$ on a subset
$I \subseteq \mathbb{R}$ (`main.tex`, line 515):
$$\hat{I} = \{(\lambda_{2,i})_{i \in \mathbb{Z}} \in I^{\mathbb{Z}} :
  \forall i \in \mathbb{Z},\; T(\lambda_{2,i}) = \lambda_{2,i+1}\}.$$ -/
def NaturalExt (p : ModelParams) (ω₂ : ℝ) (I : Set ℝ) : Type :=
  {η : ℤ → ℝ // ∀ i : ℤ, η i ∈ I ∧ singleMap p ω₂ (η i) = η (i + 1)}

/-- Subtype product topology on `NaturalExt p ω₂ I`. -/
instance instTopologicalSpaceNaturalExt (p : ModelParams) (ω₂ : ℝ) (I : Set ℝ) :
    TopologicalSpace (NaturalExt p ω₂ I) :=
  instTopologicalSpaceSubtype

/-- Extensionality for `NaturalExt`. -/
@[ext]
lemma NaturalExt.ext {p : ModelParams} {ω₂ : ℝ} {I : Set ℝ} {η₁ η₂ : NaturalExt p ω₂ I}
    (h : ∀ i : ℤ, η₁.1 i = η₂.1 i) : η₁ = η₂ :=
  Subtype.ext (funext h)

/-- Left-shift homeomorphism $\hat{T} : \hat{I} \simeqₜ \hat{I}$ sending
$(\lambda_{2,i})_{i \in \mathbb{Z}} \mapsto (\lambda_{2,i+1})_{i \in \mathbb{Z}}$
(`main.tex`, line 515). -/
def naturalExtShift (p : ModelParams) (ω₂ : ℝ) (I : Set ℝ) :
    NaturalExt p ω₂ I ≃ₜ NaturalExt p ω₂ I where
  toFun η := ⟨fun i ↦ η.1 (i + 1), fun i ↦ η.2 (i + 1)⟩
  invFun η := ⟨fun i ↦ η.1 (i - 1), fun i ↦ by
    have h := η.2 (i - 1)
    simpa [sub_add_cancel] using h⟩
  left_inv η := by ext i; simp
  right_inv η := by ext i; simp
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_pi fun i ↦ continuous_apply (i + 1)).comp
      continuous_subtype_val) _
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_pi fun i ↦ continuous_apply (i - 1)).comp
      continuous_subtype_val) _

/-- Coordinate evaluation of `naturalExtShift`. -/
@[simp]
lemma naturalExtShift_apply_val (p : ModelParams) (ω₂ : ℝ) (I : Set ℝ)
    (η : NaturalExt p ω₂ I) (i : ℤ) :
    (naturalExtShift p ω₂ I η).1 i = η.1 (i + 1) :=
  rfl

/-- Coordinate evaluation of the inverse of `naturalExtShift`. -/
@[simp]
lemma naturalExtShift_symm_apply_val (p : ModelParams) (ω₂ : ℝ) (I : Set ℝ)
    (η : NaturalExt p ω₂ I) (i : ℤ) :
    ((naturalExtShift p ω₂ I).symm η).1 i = η.1 (i - 1) :=
  rfl

/-- Coordinate evaluation of iterates $\hat{T}^n(\pmb{\lambda})$ for $n \in \mathbb{N}$. -/
@[simp]
lemma naturalExtShift_iterate_apply_val (p : ModelParams) (ω₂ : ℝ) (I : Set ℝ)
    (n : ℕ) (η : NaturalExt p ω₂ I) (i : ℤ) :
    ((naturalExtShift p ω₂ I)^[n] η).1 i = η.1 (i + (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', naturalExtShift_apply_val, ih, Nat.cast_add, Nat.cast_one]
    exact congrArg η.1 (by ring)

/-- $n$-step non-autonomous fiber composition
$f^n_{\pmb{\lambda}} = f_{\lambda_{2,n-1}} \circ \dots \circ f_{\lambda_{2,0}}$
(`main.tex`, line 516). -/
noncomputable def fiberIter (p : ModelParams) (ω₁ : ℝ) (η : ℤ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => fiberMap p ω₁ (η (n : ℤ)) (fiberIter p ω₁ η n x)

/-- Zero-iterate simp lemma for `fiberIter`. -/
@[simp]
lemma fiberIter_zero (p : ModelParams) (ω₁ : ℝ) (η : ℤ → ℝ) (x : ℝ) :
    fiberIter p ω₁ η 0 x = x :=
  rfl

/-- Successor-iterate simp lemma for `fiberIter`. -/
@[simp]
lemma fiberIter_succ (p : ModelParams) (ω₁ : ℝ) (η : ℤ → ℝ) (n : ℕ) (x : ℝ) :
    fiberIter p ω₁ η (n + 1) x = fiberMap p ω₁ (η (n : ℤ)) (fiberIter p ω₁ η n x) :=
  rfl

/-- Cocycle composition law
$f^{m+n}_{\pmb{\lambda}}(x) = f^m_{\hat{T}^n \pmb{\lambda}}(f^n_{\pmb{\lambda}}(x))$. -/
lemma fiberIter_add (p : ModelParams) (ω₁ : ℝ) (η : ℤ → ℝ) (m n : ℕ) (x : ℝ) :
    fiberIter p ω₁ η (m + n) x =
      fiberIter p ω₁ (fun i ↦ η (i + (n : ℤ))) m (fiberIter p ω₁ η n x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, fiberIter_succ, ih, fiberIter_succ]
    congr 2

/-! ### Theorem 2: Synchronization on the Fiber (`main.tex`, lines 519–524) -/

/-- Generalization of fiber synchronization to all positive initial conditions:
for $\omega_1 \in [0, 1)$, any forcing orbit $\pmb{\lambda} \in \hat{I}$ with
$I \subseteq [1, M_2]$ ($M_2 < 1 + \gamma$), and any positive initial conditions
$\lambda_{1,0}, \lambda_{1,0}' \in (0, \infty)$ of the forced bank,
$$\lim_{n \to \infty} \left|f^n_{\pmb{\lambda}}(\lambda_{1,0}) -
  f^n_{\pmb{\lambda}}(\lambda_{1,0}')\right| = 0.$$ -/
theorem fiber_synchronization_of_pos (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I)
    {x₀ x₀' : ℝ} (hx₀ : 0 < x₀) (hx₀' : 0 < x₀') :
    Tendsto (fun n : ℕ ↦ |fiberIter p ω₁ η.1 n x₀ - fiberIter p ω₁ η.1 n x₀'|)
      atTop (nhds 0) := by
  set Bmin : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / p.γ ^ 2
  set Bmax : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - M₂) ^ 2
  have h1M₂ : 1 ≤ M₂ := by
    have h0 := hI (η.2 0).1
    exact le_trans h0.1 h0.2
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hBmin_pos : 0 < Bmin := by
    dsimp [Bmin]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
  have hBmax_pos : 0 < Bmax := by
    dsimp [Bmax]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma, hdenom_M₂]
  have hB_bounds : ∀ i : ℤ,
      let B := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 i) ^ 2
      Bmin ≤ B ∧ B ≤ Bmax := by
    intro i B
    have hi := hI (η.2 i).1
    have hd_pos : 0 < 1 + p.γ - η.1 i := by linarith [hi.2]
    have hd_lo : 1 + p.γ - M₂ ≤ 1 + p.γ - η.1 i := by linarith [hi.2]
    have hd_hi : 1 + p.γ - η.1 i ≤ p.γ := by linarith [hi.1]
    refine ⟨?_, ?_⟩
    · dsimp [Bmin, B]; gcongr; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
    · dsimp [Bmax, B]; gcongr; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
  set c : ℝ := min (min x₀ x₀') (Real.sqrt ((1 - ω₁) / Bmax))
  have hc_pos : 0 < c :=
    lt_min (lt_min hx₀ hx₀') (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hω1) hBmax_pos))
  have hc_le_x₀ : c ≤ x₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le_x₀' : c ≤ x₀' := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_sq_le : c ^ 2 ≤ (1 - ω₁) / Bmax := by
    have h1 : c ≤ Real.sqrt ((1 - ω₁) / Bmax) := min_le_right _ _
    calc
      c ^ 2 ≤ (Real.sqrt ((1 - ω₁) / Bmax)) ^ 2 := pow_le_pow_left₀ hc_pos.le h1 2
      _ = (1 - ω₁) / Bmax := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hω1.le) hBmax_pos.le)
  have hBmax_le_c : Bmax ≤ (1 - ω₁) / c ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc_pos)]
    rw [le_div_iff₀ hBmax_pos] at hc_sq_le
    linarith
  have hinv_lower : ∀ (i : ℤ) {u : ℝ}, c ≤ u → c ≤ fiberMap p ω₁ (η.1 i) u := by
    intro i u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hc_pos hu
    have hBi := (hB_bounds i).2
    have hD_le : ω₁ / u ^ 2 +
        (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 i) ^ 2 ≤
          1 / c ^ 2 := by
      have h1 : ω₁ / u ^ 2 ≤ ω₁ / c ^ 2 := by gcongr
      have h2 : ω₁ / c ^ 2 + (1 - ω₁) / c ^ 2 = 1 / c ^ 2 := by ring
      linarith
    have hstep_pos : 0 < ω₁ / u ^ 2 +
        (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 i) ^ 2 := by
      have : 0 ≤ ω₁ / u ^ 2 := div_nonneg hω0 (sq_nonneg u)
      linarith [(hB_bounds i).1]
    have hrpow : (1 / c ^ 2) ^ (-(1 / 2 : ℝ)) ≤ fiberMap p ω₁ (η.1 i) u := by
      rw [fiberMap_def]
      exact Real.rpow_le_rpow_of_nonpos hstep_pos hD_le (by norm_num)
    have hbase : (1 / c ^ 2) ^ (-(1 / 2 : ℝ)) = c := by
      rw [one_div, Real.inv_rpow (sq_nonneg c), ← Real.rpow_neg (sq_nonneg c),
        ← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]
      norm_num
    rwa [hbase] at hrpow
  have horb_lower : ∀ (u : ℝ), c ≤ u → ∀ n : ℕ, c ≤ fiberIter p ω₁ η.1 n u := by
    intro u hu n
    induction n with
    | zero => exact hu
    | succ n ih => exact hinv_lower n ih
  set q : ℝ := ω₁ / (ω₁ + Bmin * c ^ 2)
  have hq0 : 0 ≤ q := div_nonneg hω0 (by positivity)
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos hc_pos]
  have hproj_decay : ∀ n : ℕ,
      projectiveDist (fiberIter p ω₁ η.1 n x₀) (fiberIter p ω₁ η.1 n x₀') ≤
        q ^ n * projectiveDist x₀ x₀' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [fiberIter_succ]
      set u := fiberIter p ω₁ η.1 n x₀
      set v := fiberIter p ω₁ η.1 n x₀'
      have hu_c : c ≤ u := horb_lower x₀ hc_le_x₀ n
      have hv_c : c ≤ v := horb_lower x₀' hc_le_x₀' n
      have hu_pos : 0 < u := lt_of_lt_of_le hc_pos hu_c
      have hv_pos : 0 < v := lt_of_lt_of_le hc_pos hv_c
      set B := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 n) ^ 2
      have hB_ge : Bmin ≤ B := (hB_bounds n).1
      have hB_pos : 0 < B := lt_of_lt_of_le hBmin_pos hB_ge
      have h1 : projectiveDist (fiberMap p ω₁ (η.1 n) u) (fiberMap p ω₁ (η.1 n) v) ≤
          (ω₁ / (ω₁ + B * min u v ^ 2)) * projectiveDist u v := by
        simpa [fiberMap_def, B] using projectiveDist_step_le hω0 hB_pos hu_pos hv_pos
      have hm_c : c ≤ min u v := le_min hu_c hv_c
      have hq_step : ω₁ / (ω₁ + B * min u v ^ 2) ≤ q := by
        dsimp [q]; gcongr
      calc
        projectiveDist (fiberMap p ω₁ (η.1 n) u) (fiberMap p ω₁ (η.1 n) v)
            ≤ (ω₁ / (ω₁ + B * min u v ^ 2)) * projectiveDist u v := h1
        _ ≤ q * projectiveDist u v :=
              mul_le_mul_of_nonneg_right hq_step (projectiveDist_nonneg hu_pos hv_pos)
        _ ≤ q * (q ^ n * projectiveDist x₀ x₀') :=
              mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * projectiveDist x₀ x₀' := by ring
  have hsum_bdd : ∀ n : ℕ,
      fiberIter p ω₁ η.1 (n + 1) x₀ + fiberIter p ω₁ η.1 (n + 1) x₀' ≤
        2 * Bmin ^ (-(1 / 2 : ℝ)) := by
    intro n
    simp only [fiberIter_succ]
    have hB_ge : Bmin ≤ (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 n) ^ 2 :=
      (hB_bounds n).1
    have hcomp : ∀ u : ℝ, fiberMap p ω₁ (η.1 n) u ≤ Bmin ^ (-(1 / 2 : ℝ)) := by
      intro u
      have hu0 : 0 ≤ ω₁ / u ^ 2 := div_nonneg hω0 (sq_nonneg u)
      rw [fiberMap_def]
      exact Real.rpow_le_rpow_of_nonpos hBmin_pos (by linarith) (by norm_num)
    have h1 := hcomp (fiberIter p ω₁ η.1 n x₀)
    have h2 := hcomp (fiberIter p ω₁ η.1 n x₀')
    linarith
  set M : ℝ := max (x₀ + x₀') (2 * Bmin ^ (-(1 / 2 : ℝ)))
  have hM_nonneg : 0 ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hdiff_bdd : ∀ n : ℕ,
      |fiberIter p ω₁ η.1 n x₀ - fiberIter p ω₁ η.1 n x₀'| ≤
        M * projectiveDist x₀ x₀' * q ^ n := by
    intro n
    have hu_pos : 0 < fiberIter p ω₁ η.1 n x₀ := lt_of_lt_of_le hc_pos (horb_lower x₀ hc_le_x₀ n)
    have hv_pos : 0 < fiberIter p ω₁ η.1 n x₀' :=
      lt_of_lt_of_le hc_pos (horb_lower x₀' hc_le_x₀' n)
    have hsum_pos : 0 < fiberIter p ω₁ η.1 n x₀ + fiberIter p ω₁ η.1 n x₀' := by linarith
    have hsum_le : fiberIter p ω₁ η.1 n x₀ + fiberIter p ω₁ η.1 n x₀' ≤ M := by
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact le_trans (hsum_bdd k) (le_max_right _ _)
    rw [abs_sub_eq_add_mul_projectiveDist hsum_pos.ne']
    have hpd_nonneg := projectiveDist_nonneg hu_pos hv_pos
    calc
      (fiberIter p ω₁ η.1 n x₀ + fiberIter p ω₁ η.1 n x₀') *
          projectiveDist (fiberIter p ω₁ η.1 n x₀) (fiberIter p ω₁ η.1 n x₀')
          ≤ M * projectiveDist (fiberIter p ω₁ η.1 n x₀) (fiberIter p ω₁ η.1 n x₀') :=
            mul_le_mul_of_nonneg_right hsum_le hpd_nonneg
      _ ≤ M * (q ^ n * projectiveDist x₀ x₀') :=
            mul_le_mul_of_nonneg_left (hproj_decay n) hM_nonneg
      _ = M * projectiveDist x₀ x₀' * q ^ n := by ring
  have hlim_zero : Tendsto (fun n : ℕ ↦ M * projectiveDist x₀ x₀' * q ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
      (M * projectiveDist x₀ x₀')
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hdiff_bdd hlim_zero

/-- **Theorem 2 (Synchronization on the Fiber, `main.tex`, lines 519–524)**:
for $\omega_1 \in [0, 1)$, any forcing orbit $\pmb{\lambda} \in \hat{I}$ with
$I \subseteq [1, M_2]$ ($M_2 < 1 + \gamma$), and any initial conditions
$\lambda_{1,0}, \lambda_{1,0}' \in [1, \infty)$ of the forced bank,
$$\lim_{n \to \infty} \left|f^n_{\pmb{\lambda}}(\lambda_{1,0}) -
  f^n_{\pmb{\lambda}}(\lambda_{1,0}')\right| = 0.$$ -/
theorem fiber_synchronization (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I)
    {x₀ x₀' : ℝ} (hx₀ : 1 ≤ x₀) (hx₀' : 1 ≤ x₀') :
    Tendsto (fun n : ℕ ↦ |fiberIter p ω₁ η.1 n x₀ - fiberIter p ω₁ η.1 n x₀'|)
      atTop (nhds 0) :=
  fiber_synchronization_of_pos p hω0 hω1 hM₂ hI η
    (lt_of_lt_of_le zero_lt_one hx₀) (lt_of_lt_of_le zero_lt_one hx₀')

/-! ### Theorem 3: Negative Lyapunov Exponent on the Fiber (`main.tex`, lines 529–534) -/

/-- Exact telescoping derivative identity for the $n$-step fiber composition:
$$(f^n_{\pmb{\lambda}})'(x_0) = \omega_1^n \left(\frac{f^n_{\pmb{\lambda}}(x_0)}{x_0}\right)^3$$
for all $\omega_1 \in [0, 1)$, $x_0 > 0$, and forcing values $\eta(k) < 1 + \gamma$. -/
theorem deriv_fiberIter_eq (p : ModelParams) {ω₁ : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    {η : ℤ → ℝ} (hη : ∀ k : ℕ, η (k : ℤ) < 1 + p.γ) {x₀ : ℝ} (hx₀ : 0 < x₀) (n : ℕ) :
    HasDerivAt (fiberIter p ω₁ η n) (ω₁ ^ n * (fiberIter p ω₁ η n x₀ / x₀) ^ 3) x₀ ∧
      0 < fiberIter p ω₁ η n x₀ := by
  induction n with
  | zero =>
    refine ⟨?_, hx₀⟩
    convert hasDerivAt_id x₀ using 1
    · ext x; rfl
    · simp [hx₀.ne']
  | succ n ih =>
    rcases ih with ⟨hd_n, hpos_n⟩
    have hpos_succ : 0 < fiberIter p ω₁ η (n + 1) x₀ :=
      fiberMap_pos p hω0 hω1 (hη n) _
    have hd_step := hasDerivAt_fiberMap p hω0 hω1 (hη n) hpos_n
    have hd_step' : HasDerivAt (fiberMap p ω₁ (η (n : ℤ)))
        (ω₁ * (fiberIter p ω₁ η (n + 1) x₀ / fiberIter p ω₁ η n x₀) ^ 3)
        (fiberIter p ω₁ η n x₀) := by
      rw [← hd_step.deriv] at hd_step
      rw [deriv_fiberMap_eq_mul_cube p hω0 hω1 (hη n) hpos_n] at hd_step
      exact hd_step
    have hcomp : HasDerivAt (fiberIter p ω₁ η (n + 1))
        ((ω₁ * (fiberIter p ω₁ η (n + 1) x₀ / fiberIter p ω₁ η n x₀) ^ 3) *
          (ω₁ ^ n * (fiberIter p ω₁ η n x₀ / x₀) ^ 3)) x₀ :=
      HasDerivAt.comp x₀ hd_step' hd_n
    refine ⟨?_, hpos_succ⟩
    convert hcomp using 1
    field_simp [hx₀.ne', hpos_n.ne']
    rw [pow_succ']

/-- **Theorem 3 (Negative Lyapunov Exponent on the Fiber, exact value, `main.tex`, lines 529–534)**:
for $\omega_1 \in (0, 1)$, any forcing orbit $\pmb{\lambda} \in \hat{I}$ with
$I \subseteq [1, M_2]$ ($M_2 < 1 + \gamma$), and any $\lambda_{1,0} \in [1, \infty)$, the fiber
Lyapunov exponent equals $\log \omega_1$:
$$\Lambda_1(\lambda_{1,0}, \pmb{\lambda}) =
  \lim_{n \to \infty} \frac{1}{n} \log \left|(f^n_{\pmb{\lambda}})'(\lambda_{1,0})\right| =
  \log \omega_1.$$ -/
theorem fiber_lyapunov_exponent_eq (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 < ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log |deriv (fiberIter p ω₁ η.1 n) x₀|)
      atTop (nhds (Real.log ω₁)) := by
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀
  have hη_lt : ∀ k : ℕ, η.1 (k : ℤ) < 1 + p.γ := fun k ↦
    lt_of_le_of_lt (hI (η.2 (k : ℤ)).1).2 hM₂
  set Bmin : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / p.γ ^ 2
  set Bmax : ℝ := (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - M₂) ^ 2
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hBmin_pos : 0 < Bmin := by
    dsimp [Bmin]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
  have hBmax_pos : 0 < Bmax := by
    dsimp [Bmax]; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma, hdenom_M₂]
  set c : ℝ := min 1 (Real.sqrt ((1 - ω₁) / Bmax))
  have hc_pos : 0 < c :=
    lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hω1) hBmax_pos))
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_sq_le : c ^ 2 ≤ (1 - ω₁) / Bmax := by
    have h1 : c ≤ Real.sqrt ((1 - ω₁) / Bmax) := min_le_right _ _
    calc
      c ^ 2 ≤ (Real.sqrt ((1 - ω₁) / Bmax)) ^ 2 := pow_le_pow_left₀ hc_pos.le h1 2
      _ = (1 - ω₁) / Bmax := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hω1.le) hBmax_pos.le)
  have hBmax_le_c : Bmax ≤ (1 - ω₁) / c ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc_pos)]
    rw [le_div_iff₀ hBmax_pos] at hc_sq_le
    linarith
  have horb_lower : ∀ n : ℕ, c ≤ fiberIter p ω₁ η.1 n x₀ := by
    intro n
    induction n with
    | zero => exact le_trans hc_le_one hx₀
    | succ n ih =>
      simp only [fiberIter_succ]
      have hu_pos : 0 < fiberIter p ω₁ η.1 n x₀ := lt_of_lt_of_le hc_pos ih
      have hi := hI (η.2 (n : ℤ)).1
      have hd_pos : 0 < 1 + p.γ - η.1 (n : ℤ) := by linarith [hi.2]
      have hd_lo : 1 + p.γ - M₂ ≤ 1 + p.γ - η.1 (n : ℤ) := by linarith [hi.2]
      have hBi : (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps /
          (1 + p.γ - η.1 (n : ℤ)) ^ 2 ≤ Bmax := by
        dsimp [Bmax]; gcongr; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
      have hD_le : ω₁ / (fiberIter p ω₁ η.1 n x₀) ^ 2 +
          (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 (n : ℤ)) ^ 2 ≤
          1 / c ^ 2 := by
        have h1 : ω₁ / (fiberIter p ω₁ η.1 n x₀) ^ 2 ≤ ω₁ / c ^ 2 := by gcongr
        have h2 : ω₁ / c ^ 2 + (1 - ω₁) / c ^ 2 = 1 / c ^ 2 := by ring
        linarith
      have hstep_pos : 0 < ω₁ / (fiberIter p ω₁ η.1 n x₀) ^ 2 +
          (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - η.1 (n : ℤ)) ^ 2 := by
        have : 0 ≤ ω₁ / (fiberIter p ω₁ η.1 n x₀) ^ 2 := div_nonneg hω0.le (sq_nonneg _)
        have hBi_lo : Bmin ≤ (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps /
            (1 + p.γ - η.1 (n : ℤ)) ^ 2 := by
          have hd_hi : 1 + p.γ - η.1 (n : ℤ) ≤ p.γ := by linarith [hi.1]
          dsimp [Bmin]; gcongr; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
        linarith
      have hrpow : (1 / c ^ 2) ^ (-(1 / 2 : ℝ)) ≤
          fiberMap p ω₁ (η.1 (n : ℤ)) (fiberIter p ω₁ η.1 n x₀) := by
        rw [fiberMap_def]
        exact Real.rpow_le_rpow_of_nonpos hstep_pos hD_le (by norm_num)
      have hbase : (1 / c ^ 2) ^ (-(1 / 2 : ℝ)) = c := by
        rw [one_div, Real.inv_rpow (sq_nonneg c), ← Real.rpow_neg (sq_nonneg c),
          ← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le]
        norm_num
      rwa [hbase] at hrpow
  set U : ℝ := max x₀ (Bmin ^ (-(1 / 2 : ℝ)))
  have hU_pos : 0 < U := lt_of_lt_of_le hx₀_pos (le_max_left _ _)
  have horb_upper : ∀ n : ℕ, fiberIter p ω₁ η.1 n x₀ ≤ U := by
    intro n
    cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      simp only [fiberIter_succ]
      have hi := hI (η.2 (n : ℤ)).1
      have hd_pos : 0 < 1 + p.γ - η.1 (n : ℤ) := by linarith [hi.2]
      have hd_hi : 1 + p.γ - η.1 (n : ℤ) ≤ p.γ := by linarith [hi.1]
      have hBi : Bmin ≤ (1 - ω₁) * p.γ ^ 2 * p.α ^ 2 * p.sigmaEps /
          (1 + p.γ - η.1 (n : ℤ)) ^ 2 := by
        dsimp [Bmin]; gcongr; positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
      have hu0 : 0 ≤ ω₁ / (fiberIter p ω₁ η.1 n x₀) ^ 2 :=
        div_nonneg hω0.le (sq_nonneg _)
      rw [fiberMap_def]
      exact le_trans (Real.rpow_le_rpow_of_nonpos hBmin_pos (by linarith) (by norm_num))
        (le_max_right _ _)
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) * Real.log |deriv (fiberIter p ω₁ η.1 n) x₀| =
        Real.log ω₁ + (3 / (n : ℝ)) * Real.log (fiberIter p ω₁ η.1 n x₀ / x₀) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rcases deriv_fiberIter_eq p hω0.le hω1 hη_lt hx₀_pos n with ⟨hd, hpos⟩
    rw [hd.deriv]
    have hderiv_pos : 0 < ω₁ ^ n * (fiberIter p ω₁ η.1 n x₀ / x₀) ^ 3 := by positivity
    rw [abs_of_pos hderiv_pos,
      Real.log_mul (pow_pos hω0 n).ne' (pow_pos (div_pos hpos hx₀_pos) 3).ne',
      Real.log_pow, Real.log_pow]
    push_cast
    field_simp [hn_pos.ne']
  have hlog_bdd : ∀ n : ℕ, |Real.log (fiberIter p ω₁ η.1 n x₀ / x₀)| ≤
      max |Real.log (c / x₀)| |Real.log (U / x₀)| := by
    intro n
    have hlo : c / x₀ ≤ fiberIter p ω₁ η.1 n x₀ / x₀ :=
      div_le_div_of_nonneg_right (horb_lower n) hx₀_pos.le
    have hhi : fiberIter p ω₁ η.1 n x₀ / x₀ ≤ U / x₀ :=
      div_le_div_of_nonneg_right (horb_upper n) hx₀_pos.le
    have hcx_pos : 0 < c / x₀ := div_pos hc_pos hx₀_pos
    have hux_pos : 0 < fiberIter p ω₁ η.1 n x₀ / x₀ :=
      div_pos (lt_of_lt_of_le hc_pos (horb_lower n)) hx₀_pos
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := Real.log_le_log hcx_pos hlo
      linarith [neg_abs_le (Real.log (c / x₀)),
        le_max_left |Real.log (c / x₀)| |Real.log (U / x₀)|]
    · have h2 := Real.log_le_log hux_pos hhi
      linarith [le_abs_self (Real.log (U / x₀)),
        le_max_right |Real.log (c / x₀)| |Real.log (U / x₀)|]
  set B_log : ℝ := max |Real.log (c / x₀)| |Real.log (U / x₀)|
  have hB_log_nonneg : 0 ≤ B_log := le_trans (abs_nonneg _) (le_max_left _ _)
  have hrem_zero : Tendsto
      (fun n : ℕ ↦ (3 / (n : ℝ)) * Real.log (fiberIter p ω₁ η.1 n x₀ / x₀)) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ (3 * B_log) / (n : ℝ)) ?_ ?_
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 / (n : ℝ))]
      have hmul := mul_le_mul_of_nonneg_left (hlog_bdd n) (by positivity : 0 ≤ 3 / (n : ℝ))
      convert hmul using 1
      ring
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ Real.log ω₁ + (3 / (n : ℝ)) * Real.log (fiberIter p ω₁ η.1 n x₀ / x₀))
      atTop (nhds (Real.log ω₁)) := by
    simpa using tendsto_const_nhds.add hrem_zero
  exact hsum_lim.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Theorem 3 (Negative Lyapunov Exponent on the Fiber, `main.tex`, lines 529–534)**:
for $\omega_1 \in (0, 1)$, any forcing orbit $\pmb{\lambda} \in \hat{I}$ with
$I \subseteq [1, M_2]$ ($M_2 < 1 + \gamma$), and any $\lambda_{1,0} \in [1, \infty)$, the fiber
Lyapunov exponent is strictly negative:
$$\Lambda_1(\lambda_{1,0}, \pmb{\lambda}) =
  \lim_{n \to \infty} \frac{1}{n} \log \left|(f^n_{\pmb{\lambda}})'(\lambda_{1,0})\right| < 0.$$ -/
theorem fiber_negative_lyapunov_exponent (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 < ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I)
    {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    ∃ Λ : ℝ, Λ < 0 ∧
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.log |deriv (fiberIter p ω₁ η.1 n) x₀|)
        atTop (nhds Λ) :=
  ⟨Real.log ω₁, Real.log_neg hω0 hω1, fiber_lyapunov_exponent_eq p hω0 hω1 hM₂ hI η hx₀⟩

end

end Papers.arxiv_2601_01505
