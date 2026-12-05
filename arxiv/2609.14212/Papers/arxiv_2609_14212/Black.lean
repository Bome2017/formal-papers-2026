module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sun, "Gaussian Normalized Coordinates
   and Risk-Neutral CDF Deformations", arXiv:2609.14212 (v1), https://arxiv.org/abs/2609.14212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14212.GaussianDeformation
public import Papers.arxiv_2609_14212.BreedenLitzenberger
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Black Normalized Coordinates and One-Coordinate Smile Reconstruction

This module formalizes the Black implied-volatility normalized-coordinate framework and
one-coordinate reconstruction theory from Jian Sun, *Gaussian Normalized Coordinates and
Risk-Neutral CDF Deformations* (`arXiv:2609.14212v1`, Sections 4–5).

Let $k = \log(K / F)$ denote log-forward moneyness and $v(k) > 0$ denote total Black implied
volatility. The Fukasawa normalized coordinates are
$$a(k) = \frac{k}{v(k)} - \frac{v(k)}{2}, \qquad b(k) = \frac{k}{v(k)} + \frac{v(k)}{2},$$
which satisfy $b(k) - a(k) = v(k)$ and $\phi(a(k)) = e^k \phi(b(k))$. Setting
$\eta(k) = v'(k)$, both the pricing-measure log-moneyness CDF $h_Q(k) = \mathbb{Q}(\log X \le k)$
in the $b$-coordinate and the share-measure CDF $h_S(k) = \mathbb{S}(\log X \le k)$ in the
$a$-coordinate are governed by the same Gaussian CDF deformation $\eta$:
$$h_Q(k) = \Phi(b(k)) + \phi(b(k))\,\eta(k), \qquad h_S(k) = \Phi(a(k)) + \phi(a(k))\,\eta(k),$$
yielding two-sided Mills-ratio barriers $-R(-b(k)) \le \eta(k) \le R(b(k))$ and
$-R(-a(k)) \le \eta(k) \le R(a(k))$. Translating the Gaussian density deformation back to
log-moneyness reproduces the Black butterfly factor:
$$b'(k)\,m_b(b(k)) = a'(k)\,m_a(a(k)) = v''(k) + v(k)\,a'(k)\,b'(k).$$
In Section 5, parameterizing $a = A(b)$ yields $v(b) = b - A(b)$, $k(b) = (b^2 - A(b)^2) / 2$,
$\eta(b) = (1 - A'(b)) / (b - A(b)A'(b))$, and the first-order reconstruction ODE
$$v'(b) = \frac{\eta(b)\,v(b)}{1 - (b - v(b))\,\eta(b)}.$$

## Main declarations

- `fukasawaA`, `fukasawaB`, `blackCallPrice`, `blackPutPrice`: Fukasawa coordinates $a, b$,
  forward-normalized Black call and put prices, put-call parity, PDF relation
  $\phi(a) = e^k\phi(b)$, and first derivatives.
- `black_analytic_cdf_deformations`, `black_cdf_deformations_eventually`,
  `black_cdf_deformations`, `black_millsRatio_bounds`: Proposition 4.1 identifying $\eta = v'(k)$
  as both the pricing-measure CDF deformation in $b$ and the share-measure CDF deformation in $a$,
  together with the two-sided Mills-ratio barriers.
- `blackButterflyFactor`, `black_density_deformation_of_inverse`, `black_density_deformation`:
  Theorem 4.2 equating $b'(k)\,m_b(b(k))$, $a'(k)\,m_a(a(k))$, and the Black butterfly factor
  $v''(k) + v(k)\,a'(k)\,b'(k)$ via the Inverse Function Theorem, plus their sign equivalence.
- `black_const_volatility_example`, `black_skewed_witness`: Example 4.3 (constant Black volatility)
  and a global non-Gaussian skewed smile witness $v(k) = \frac{1}{2} + \frac{1}{16}\arctan k$.
- `blackVolFromFukasawaA`, `logStrikeFromFukasawaA`, `logStrikeFromBlackVol`,
  `black_one_coordinate_deformation`, `black_one_coordinate_deformation_of_inverse`,
  `black_reconstruction_ode`, `black_reconstruction_ode_iff`: Proposition 5.1 one-coordinate
  parameterization and reconstruction ODE.

## Source correspondence

`Gaussian_Normalized_Coordinates.tex`:
- Section 4 (`\label{sec:black}`, `\label{eq:ab-def}`–`\label{eq:black-call}`):
  `fukasawaA`, `fukasawaB`, `fukasawaB_sub_fukasawaA`, `fukasawaB_sq_sub_fukasawaA_sq`,
  `stdNormPDF_fukasawaA`, `hasDerivAt_fukasawaA`, `hasDerivAt_fukasawaB`, `blackCallPrice`,
  `blackPutPrice`, `blackPutPrice_sub_blackCallPrice`, `hasDerivAt_blackCallPrice`.
- `\label{prop:black-cdfs}` (`\label{eq:black-cdf-f2}`–`\label{eq:black-eta-cdf}`,
  `\label{eq:black-mills-b}`, `\label{eq:black-mills-a}`): `black_analytic_cdf_deformations`,
  `black_cdf_deformations_eventually`, `black_cdf_deformations`, `black_millsRatio_bounds`.
- `\label{thm:black-density}` (`\label{eq:black-M-density}`, `\label{eq:black-equivalent-density}`)
  and Example 4.3: `blackButterflyFactor`, `black_density_deformation_of_inverse`,
  `black_density_deformation`, `black_const_volatility_example`, `black_skewed_witness`.
- Section 5 (`\label{sec:reconstruction}`, `\label{prop:one-coordinate}`,
  `\label{eq:a-of-b}`–`\label{eq:black-reconstruction-ode}`): `blackVolFromFukasawaA`,
  `logStrikeFromFukasawaA`, `logStrikeFromBlackVol`, `black_one_coordinate_deformation`,
  `black_one_coordinate_deformation_of_inverse`, `black_reconstruction_ode`,
  `black_reconstruction_ode_iff`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2609_14212

/-! ### Fukasawa normalized coordinates and Black option prices -/

/-- The first Fukasawa normalized coordinate $a(k) = k / v(k) - v(k) / 2$ (equal to $-d_1$)
for log-forward moneyness $k$ and total Black implied volatility $v(k)$. -/
def fukasawaA (v : ℝ → ℝ) (k : ℝ) : ℝ :=
  k / v k - v k / 2

/-- Defining formula for `fukasawaA`. -/
@[simp]
theorem fukasawaA_def (v : ℝ → ℝ) (k : ℝ) :
    fukasawaA v k = k / v k - v k / 2 :=
  rfl

/-- The second Fukasawa normalized coordinate $b(k) = k / v(k) + v(k) / 2$ (equal to $-d_2$)
for log-forward moneyness $k$ and total Black implied volatility $v(k)$. -/
def fukasawaB (v : ℝ → ℝ) (k : ℝ) : ℝ :=
  k / v k + v k / 2

/-- Defining formula for `fukasawaB`. -/
@[simp]
theorem fukasawaB_def (v : ℝ → ℝ) (k : ℝ) :
    fukasawaB v k = k / v k + v k / 2 :=
  rfl

/-- Difference of the Fukasawa coordinates: $b(k) - a(k) = v(k)$. -/
theorem fukasawaB_sub_fukasawaA (v : ℝ → ℝ) (k : ℝ) :
    fukasawaB v k - fukasawaA v k = v k := by
  rw [fukasawaB_def, fukasawaA_def]
  ring

/-- Difference of squares of the Fukasawa coordinates: $b(k)^2 - a(k)^2 = 2 k$ whenever
$v(k) \ne 0$. -/
theorem fukasawaB_sq_sub_fukasawaA_sq {v : ℝ → ℝ} {k : ℝ} (hv : v k ≠ 0) :
    fukasawaB v k ^ 2 - fukasawaA v k ^ 2 = 2 * k := by
  rw [fukasawaB_def, fukasawaA_def]
  field_simp [hv]
  ring

/-- Gaussian density ratio identity across the two Fukasawa coordinates:
$\phi(a(k)) = e^k \phi(b(k))$ whenever $v(k) \ne 0$. -/
theorem stdNormPDF_fukasawaA {v : ℝ → ℝ} {k : ℝ} (hv : v k ≠ 0) :
    stdNormPDF (fukasawaA v k) = Real.exp k * stdNormPDF (fukasawaB v k) := by
  rw [stdNormPDF_def, stdNormPDF_def,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsq : -(fukasawaA v k ^ 2 / 2) = k + -(fukasawaB v k ^ 2 / 2) := by
    have h2k : fukasawaB v k ^ 2 - fukasawaA v k ^ 2 = 2 * k :=
      fukasawaB_sq_sub_fukasawaA_sq hv
    linarith
  rw [hsq, Real.exp_add]
  ring

/-- Derivative of $a(k) = k / v(k) - v(k) / 2$:
$a'(k) = (1 - b(k)\,v'(k)) / v(k)$ whenever $v$ has derivative $v'$ at $k$ and $v(k) \ne 0$. -/
theorem hasDerivAt_fukasawaA {v : ℝ → ℝ} {k v' : ℝ}
    (hv : HasDerivAt v v' k) (hv_ne : v k ≠ 0) :
    HasDerivAt (fukasawaA v) ((1 - fukasawaB v k * v') / v k) k := by
  have hdiv : HasDerivAt (fun u ↦ u / v u) ((1 * v k - k * v') / v k ^ 2) k :=
    (hasDerivAt_id k).fun_div hv hv_ne
  have hhalf : HasDerivAt (fun u ↦ v u / 2) (v' / 2) k := hv.div_const 2
  have hsub := hdiv.sub hhalf
  have hderiv_eq :
      (1 * v k - k * v') / v k ^ 2 - v' / 2 = (1 - fukasawaB v k * v') / v k := by
    rw [fukasawaB_def]
    field_simp [hv_ne]
    ring
  rw [funext (fukasawaA_def v)]
  exact hsub.congr_deriv hderiv_eq

/-- Pointwise `deriv` formula for `fukasawaA`. -/
theorem deriv_fukasawaA {v : ℝ → ℝ} {k : ℝ}
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    deriv (fukasawaA v) k = (1 - fukasawaB v k * deriv v k) / v k :=
  (hasDerivAt_fukasawaA hv.hasDerivAt hv_ne).deriv

/-- Derivative of $b(k) = k / v(k) + v(k) / 2$:
$b'(k) = (1 - a(k)\,v'(k)) / v(k)$ whenever $v$ has derivative $v'$ at $k$ and $v(k) \ne 0$. -/
theorem hasDerivAt_fukasawaB {v : ℝ → ℝ} {k v' : ℝ}
    (hv : HasDerivAt v v' k) (hv_ne : v k ≠ 0) :
    HasDerivAt (fukasawaB v) ((1 - fukasawaA v k * v') / v k) k := by
  have hdiv : HasDerivAt (fun u ↦ u / v u) ((1 * v k - k * v') / v k ^ 2) k :=
    (hasDerivAt_id k).fun_div hv hv_ne
  have hhalf : HasDerivAt (fun u ↦ v u / 2) (v' / 2) k := hv.div_const 2
  have hadd := hdiv.add hhalf
  have hderiv_eq :
      (1 * v k - k * v') / v k ^ 2 + v' / 2 = (1 - fukasawaA v k * v') / v k := by
    rw [fukasawaA_def]
    field_simp [hv_ne]
    ring
  rw [funext (fukasawaB_def v)]
  exact hadd.congr_deriv hderiv_eq

/-- Pointwise `deriv` formula for `fukasawaB`. -/
theorem deriv_fukasawaB {v : ℝ → ℝ} {k : ℝ}
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    deriv (fukasawaB v) k = (1 - fukasawaA v k * deriv v k) / v k :=
  (hasDerivAt_fukasawaB hv.hasDerivAt hv_ne).deriv

/-- Product identity $v(k)\,a'(k) = 1 - b(k)\,v'(k)$. -/
theorem mul_deriv_fukasawaA {v : ℝ → ℝ} {k : ℝ}
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    v k * deriv (fukasawaA v) k = 1 - fukasawaB v k * deriv v k := by
  rw [deriv_fukasawaA hv hv_ne, mul_div_cancel₀ _ hv_ne]

/-- Product identity $v(k)\,b'(k) = 1 - a(k)\,v'(k)$. -/
theorem mul_deriv_fukasawaB {v : ℝ → ℝ} {k : ℝ}
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    v k * deriv (fukasawaB v) k = 1 - fukasawaA v k * deriv v k := by
  rw [deriv_fukasawaB hv hv_ne, mul_div_cancel₀ _ hv_ne]

/-- Forward-normalized Black call price as a function of log-forward moneyness $k$:
$c(k) = \Phi(-a(k)) - e^k \Phi(-b(k))$. -/
def blackCallPrice (v : ℝ → ℝ) (k : ℝ) : ℝ :=
  stdNormCDF (-fukasawaA v k) - Real.exp k * stdNormCDF (-fukasawaB v k)

/-- Defining formula for `blackCallPrice`. -/
theorem blackCallPrice_def (v : ℝ → ℝ) (k : ℝ) :
    blackCallPrice v k =
      stdNormCDF (-fukasawaA v k) - Real.exp k * stdNormCDF (-fukasawaB v k) :=
  rfl

/-- Forward-normalized Black put price as a function of log-forward moneyness $k$:
$p(k) = e^k \Phi(b(k)) - \Phi(a(k))$. -/
def blackPutPrice (v : ℝ → ℝ) (k : ℝ) : ℝ :=
  Real.exp k * stdNormCDF (fukasawaB v k) - stdNormCDF (fukasawaA v k)

/-- Defining formula for `blackPutPrice`. -/
theorem blackPutPrice_def (v : ℝ → ℝ) (k : ℝ) :
    blackPutPrice v k =
      Real.exp k * stdNormCDF (fukasawaB v k) - stdNormCDF (fukasawaA v k) :=
  rfl

/-- Normalized Black put-call parity in log-forward moneyness: $p(k) - c(k) = e^k - 1$. -/
theorem blackPutPrice_sub_blackCallPrice (v : ℝ → ℝ) (k : ℝ) :
    blackPutPrice v k - blackCallPrice v k = Real.exp k - 1 := by
  rw [blackPutPrice_def, blackCallPrice_def, stdNormCDF_neg (fukasawaA v k),
    stdNormCDF_neg (fukasawaB v k)]
  ring

/-- Log-strike derivative of the forward-normalized Black call price:
$c'(k) = e^k (\phi(b(k))\,v'(k) - \Phi(-b(k)))$ whenever $v$ has derivative $v'$ at $k$ and
$v(k) \ne 0$. -/
theorem hasDerivAt_blackCallPrice {v : ℝ → ℝ} {k v' : ℝ}
    (hv : HasDerivAt v v' k) (hv_ne : v k ≠ 0) :
    HasDerivAt (blackCallPrice v)
      (Real.exp k * (stdNormPDF (fukasawaB v k) * v' - stdNormCDF (-fukasawaB v k))) k := by
  have ha := hasDerivAt_fukasawaA hv hv_ne
  have hb := hasDerivAt_fukasawaB hv hv_ne
  have hcdfA : HasDerivAt (fun u ↦ stdNormCDF (-fukasawaA v u))
      (stdNormPDF (-fukasawaA v k) * -((1 - fukasawaB v k * v') / v k)) k :=
    (hasDerivAt_stdNormCDF (-fukasawaA v k)).comp k ha.neg
  have hcdfB : HasDerivAt (fun u ↦ stdNormCDF (-fukasawaB v u))
      (stdNormPDF (-fukasawaB v k) * -((1 - fukasawaA v k * v') / v k)) k :=
    (hasDerivAt_stdNormCDF (-fukasawaB v k)).comp k hb.neg
  have hexpB : HasDerivAt (fun u ↦ Real.exp u * stdNormCDF (-fukasawaB v u))
      (Real.exp k * stdNormCDF (-fukasawaB v k) +
        Real.exp k * (stdNormPDF (-fukasawaB v k) * -((1 - fukasawaA v k * v') / v k))) k :=
    (Real.hasDerivAt_exp k).fun_mul hcdfB
  have hsub := hcdfA.sub hexpB
  have hderiv_eq :
      stdNormPDF (-fukasawaA v k) * -((1 - fukasawaB v k * v') / v k) -
        (Real.exp k * stdNormCDF (-fukasawaB v k) +
          Real.exp k * (stdNormPDF (-fukasawaB v k) * -((1 - fukasawaA v k * v') / v k))) =
      Real.exp k * (stdNormPDF (fukasawaB v k) * v' - stdNormCDF (-fukasawaB v k)) := by
    rw [stdNormPDF_neg, stdNormPDF_neg, stdNormPDF_fukasawaA hv_ne,
      ← fukasawaB_sub_fukasawaA v k]
    field_simp [hv_ne]
    ring
  rw [funext (blackCallPrice_def v)]
  exact hsub.congr_deriv hderiv_eq

/-- Pointwise `deriv` formula for `blackCallPrice`. -/
theorem deriv_blackCallPrice {v : ℝ → ℝ} {k : ℝ}
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    deriv (blackCallPrice v) k =
      Real.exp k * (stdNormPDF (fukasawaB v k) * deriv v k - stdNormCDF (-fukasawaB v k)) :=
  (hasDerivAt_blackCallPrice hv.hasDerivAt hv_ne).deriv

/-! ### Risk-neutral and share-measure CDF deformations and Mills-ratio barriers -/

/-- Analytic Black CDF deformation identities: for differentiable $v$ at $k$ with $v(k) \ne 0$,
setting $\eta = v'(k)$, $h_Q = 1 + e^{-k} c'(k)$, and $h_S = e^k h_Q - p(k)$, we have
$h_Q = \Phi(b(k)) + \phi(b(k))\,\eta$ and $h_S = \Phi(a(k)) + \phi(a(k))\,\eta$, with
$\eta = (h_Q - \Phi(b(k)))/\phi(b(k)) = (h_S - \Phi(a(k)))/\phi(a(k))$. -/
theorem black_analytic_cdf_deformations {v : ℝ → ℝ} {k : ℝ}
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    let η := deriv v k
    let hQ := 1 + Real.exp (-k) * deriv (blackCallPrice v) k
    let hS := Real.exp k * hQ - blackPutPrice v k
    hQ = stdNormCDF (fukasawaB v k) + stdNormPDF (fukasawaB v k) * η ∧
      hS = stdNormCDF (fukasawaA v k) + stdNormPDF (fukasawaA v k) * η ∧
      η = (hQ - stdNormCDF (fukasawaB v k)) / stdNormPDF (fukasawaB v k) ∧
      η = (hS - stdNormCDF (fukasawaA v k)) / stdNormPDF (fukasawaA v k) := by
  intro η hQ hS
  have hexp_cancel : Real.exp (-k) * Real.exp k = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhQ : hQ = stdNormCDF (fukasawaB v k) + stdNormPDF (fukasawaB v k) * η := by
    dsimp only [hQ, η]
    rw [deriv_blackCallPrice hv hv_ne, ← mul_assoc, hexp_cancel, one_mul,
      stdNormCDF_neg (fukasawaB v k)]
    ring
  have hhS : hS = stdNormCDF (fukasawaA v k) + stdNormPDF (fukasawaA v k) * η := by
    dsimp only [hS]
    rw [hhQ, blackPutPrice_def, stdNormPDF_fukasawaA hv_ne]
    ring
  have hηQ : η = (hQ - stdNormCDF (fukasawaB v k)) / stdNormPDF (fukasawaB v k) := by
    rw [hhQ, add_sub_cancel_left, mul_div_cancel_left₀ _ (stdNormPDF_ne_zero _)]
  have hηS : η = (hS - stdNormCDF (fukasawaA v k)) / stdNormPDF (fukasawaA v k) := by
    rw [hhS, add_sub_cancel_left, mul_div_cancel_left₀ _ (stdNormPDF_ne_zero _)]
  exact ⟨hhQ, hhS, hηQ, hηS⟩

/-- Measure-theoretic Black risk-neutral and share-measure CDF deformations: when the log-strike
call expectation `u ↦ callExpectation Q X (Real.exp u)` matches `blackCallPrice v` near `k` and
`∫ ω, X ω ∂Q = 1`, the pricing-measure CDF $h_Q(k) = \mathbb{Q}(\log X \le k)$ and share-measure
CDF $h_S(k) = \mathbb{S}(\log X \le k)$ satisfy
$h_Q(k) = \Phi(b(k)) + \phi(b(k))\,\eta(k)$ and $h_S(k) = \Phi(a(k)) + \phi(a(k))\,\eta(k)$ with
$\eta(k) = v'(k)$. -/
theorem black_cdf_deformations_eventually {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX_int : Integrable X Q) (hX_mean : ∫ ω, X ω ∂Q = 1)
    {v : ℝ → ℝ} {k : ℝ}
    (hprice : (fun u ↦ callExpectation Q X (Real.exp u)) =ᶠ[nhds k] blackCallPrice v)
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    let hQ : ℝ → ℝ := fun u ↦ Q.real {ω | Real.log (X ω) ≤ u}
    let hS : ℝ → ℝ := fun u ↦ (shareMeasure Q X).real {ω | Real.log (X ω) ≤ u}
    let η := deriv v
    hQ k = stdNormCDF (fukasawaB v k) + stdNormPDF (fukasawaB v k) * η k ∧
      hS k = stdNormCDF (fukasawaA v k) + stdNormPDF (fukasawaA v k) * η k ∧
      η k = (hQ k - stdNormCDF (fukasawaB v k)) / stdNormPDF (fukasawaB v k) ∧
      η k = (hS k - stdNormCDF (fukasawaA v k)) / stdNormPDF (fukasawaA v k) := by
  intro hQ hS η
  have hc_hasDeriv : HasDerivAt (fun u ↦ callExpectation Q X (Real.exp u))
      (Real.exp k * (stdNormPDF (fukasawaB v k) * deriv v k -
        stdNormCDF (-fukasawaB v k))) k :=
    (hasDerivAt_blackCallPrice hv.hasDerivAt hv_ne).congr_of_eventuallyEq hprice
  have hQ_eq : hQ k = 1 + Real.exp (-k) * deriv (blackCallPrice v) k := by
    dsimp only [hQ]
    rw [← one_add_exp_neg_mul_deriv_callExpectation_exp hX_pos hX_int k
      hc_hasDeriv.differentiableAt, hc_hasDeriv.deriv, deriv_blackCallPrice hv hv_ne]
  have hput_eq : putExpectation Q X (Real.exp k) = blackPutPrice v k := by
    have hpc := putExpectation_sub_callExpectation hX_int (Real.exp k)
    have hc_val : callExpectation Q X (Real.exp k) = blackCallPrice v k := hprice.self_of_nhds
    have hbc := blackPutPrice_sub_blackCallPrice v k
    rw [hX_mean, hc_val] at hpc
    linarith
  have hS_eq : hS k = Real.exp k * (1 + Real.exp (-k) * deriv (blackCallPrice v) k) -
      blackPutPrice v k := by
    have hdecomp := putExpectation_exp_eq_mul_prob_sub_shareMeasure hX_pos hX_int k
    change putExpectation Q X (Real.exp k) = Real.exp k * hQ k - hS k at hdecomp
    rw [hput_eq, hQ_eq] at hdecomp
    linarith
  obtain ⟨hhQ, hhS, hηQ, hηS⟩ := black_analytic_cdf_deformations hv hv_ne
  have hhQ' : hQ k = stdNormCDF (fukasawaB v k) + stdNormPDF (fukasawaB v k) * η k := by
    rw [hQ_eq]
    exact hhQ
  have hhS' : hS k = stdNormCDF (fukasawaA v k) + stdNormPDF (fukasawaA v k) * η k := by
    rw [hS_eq]
    exact hhS
  have hηQ' : η k = (hQ k - stdNormCDF (fukasawaB v k)) / stdNormPDF (fukasawaB v k) := by
    rw [hQ_eq]
    exact hηQ
  have hηS' : η k = (hS k - stdNormCDF (fukasawaA v k)) / stdNormPDF (fukasawaA v k) := by
    rw [hS_eq]
    exact hηS
  exact ⟨hhQ', hhS', hηQ', hηS'⟩

/-- Global version of `black_cdf_deformations_eventually` when
`callExpectation Q X (Real.exp u) = blackCallPrice v u` holds for all $u \in \mathbb{R}$. -/
theorem black_cdf_deformations {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX_int : Integrable X Q) (hX_mean : ∫ ω, X ω ∂Q = 1)
    {v : ℝ → ℝ} (hprice : ∀ u, callExpectation Q X (Real.exp u) = blackCallPrice v u)
    {k : ℝ} (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    let hQ : ℝ → ℝ := fun u ↦ Q.real {ω | Real.log (X ω) ≤ u}
    let hS : ℝ → ℝ := fun u ↦ (shareMeasure Q X).real {ω | Real.log (X ω) ≤ u}
    let η := deriv v
    hQ k = stdNormCDF (fukasawaB v k) + stdNormPDF (fukasawaB v k) * η k ∧
      hS k = stdNormCDF (fukasawaA v k) + stdNormPDF (fukasawaA v k) * η k ∧
      η k = (hQ k - stdNormCDF (fukasawaB v k)) / stdNormPDF (fukasawaB v k) ∧
      η k = (hS k - stdNormCDF (fukasawaA v k)) / stdNormPDF (fukasawaA v k) :=
  black_cdf_deformations_eventually hX_pos hX_int hX_mean
    (Eventually.of_forall hprice) hv hv_ne

/-- Two-sided Mills-ratio barriers in both Fukasawa coordinates: under the pricing measure $Q$ and
share measure $\mathbb{S}$, the digital bounds $0 \le h_Q(k) \le 1$ and $0 \le h_S(k) \le 1$ force
$-R(-b(k)) \le v'(k) \le R(b(k))$ and $-R(-a(k)) \le v'(k) \le R(a(k))$. -/
theorem black_millsRatio_bounds {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {X : Ω → ℝ} (hX_pos : ∀ᵐ ω ∂Q, 0 < X ω)
    (hX_int : Integrable X Q) (hX_mean : ∫ ω, X ω ∂Q = 1)
    {v : ℝ → ℝ} {k : ℝ}
    (hprice : (fun u ↦ callExpectation Q X (Real.exp u)) =ᶠ[nhds k] blackCallPrice v)
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    (-millsRatio (-fukasawaB v k) ≤ deriv v k ∧ deriv v k ≤ millsRatio (fukasawaB v k)) ∧
      (-millsRatio (-fukasawaA v k) ≤ deriv v k ∧ deriv v k ≤ millsRatio (fukasawaA v k)) := by
  have hS_prob : IsProbabilityMeasure (shareMeasure Q X) :=
    isProbabilityMeasure_shareMeasure (hX_pos.mono fun _ h ↦ h.le) hX_int hX_mean
  obtain ⟨hhQ, hhS, _, _⟩ :=
    black_cdf_deformations_eventually hX_pos hX_int hX_mean hprice hv hv_ne
  dsimp only at hhQ hhS
  set s : Set Ω := {ω | Real.log (X ω) ≤ k}
  have hQ_rel : (fun _ : ℝ ↦ Q.real s) (fukasawaB v k) =
      cdfFromGaussianDeformation (fun _ ↦ deriv v k) (fukasawaB v k) := by
    rw [cdfFromGaussianDeformation_def]
    exact hhQ
  have hS_rel : (fun _ : ℝ ↦ (shareMeasure Q X).real s) (fukasawaA v k) =
      cdfFromGaussianDeformation (fun _ ↦ deriv v k) (fukasawaA v k) := by
    rw [cdfFromGaussianDeformation_def]
    exact hhS
  have hQ_bounds : 0 ≤ Q.real s ∧ Q.real s ≤ 1 := ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hS_bounds : 0 ≤ (shareMeasure Q X).real s ∧ (shareMeasure Q X).real s ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  exact ⟨(@cdf_bounds_iff_millsRatio_bounds (fun _ ↦ Q.real s) (fun _ ↦ deriv v k)
      (fukasawaB v k) hQ_rel).mp hQ_bounds,
    (@cdf_bounds_iff_millsRatio_bounds (fun _ ↦ (shareMeasure Q X).real s) (fun _ ↦ deriv v k)
      (fukasawaA v k) hS_rel).mp hS_bounds⟩

/-! ### Black butterfly factor and density deformation identity -/

/-- The Black butterfly convexity factor in log-forward moneyness:
$v''(k) + v(k)\,a'(k)\,b'(k)$. -/
def blackButterflyFactor (v : ℝ → ℝ) (k : ℝ) : ℝ :=
  deriv (deriv v) k + v k * deriv (fukasawaA v) k * deriv (fukasawaB v) k

/-- Defining formula for `blackButterflyFactor`. -/
theorem blackButterflyFactor_def (v : ℝ → ℝ) (k : ℝ) :
    blackButterflyFactor v k =
      deriv (deriv v) k + v k * deriv (fukasawaA v) k * deriv (fukasawaB v) k :=
  rfl

/-- Explicit slope form of `blackButterflyFactor` when $v$ is differentiable at $k$ with
$v(k) \ne 0$. -/
theorem blackButterflyFactor_eq {v : ℝ → ℝ} {k : ℝ}
    (hv : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    blackButterflyFactor v k =
      deriv (deriv v) k +
        (1 - fukasawaB v k * deriv v k) * (1 - fukasawaA v k * deriv v k) / v k := by
  rw [blackButterflyFactor_def, deriv_fukasawaA hv hv_ne, deriv_fukasawaB hv hv_ne]
  field_simp [hv_ne]

/-- Black density deformation identity given explicit local inverse maps $k_b$ and $k_a$ of the
Fukasawa coordinates $b$ and $a$:
$b'(k_0)\,m_b(b_0) = a'(k_0)\,m_a(a_0) = v''(k_0) + v(k_0)\,a'(k_0)\,b'(k_0)$, and under
increasing coordinates $a'(k_0) > 0$, $b'(k_0) > 0$, nonnegativity of $m_b$, $m_a$, and the Black
butterfly factor are equivalent. -/
theorem black_density_deformation_of_inverse {v k_of_b k_of_a : ℝ → ℝ} {k₀ : ℝ}
    (hv1 : DifferentiableAt ℝ v k₀) (hv2 : DifferentiableAt ℝ (deriv v) k₀) (hv_ne : v k₀ ≠ 0)
    (ha_pos : 0 < deriv (fukasawaA v) k₀) (hb_pos : 0 < deriv (fukasawaB v) k₀)
    (hkb_inv : k_of_b (fukasawaB v k₀) = k₀)
    (hkb_deriv : HasDerivAt k_of_b (deriv (fukasawaB v) k₀)⁻¹ (fukasawaB v k₀))
    (hka_inv : k_of_a (fukasawaA v k₀) = k₀)
    (hka_deriv : HasDerivAt k_of_a (deriv (fukasawaA v) k₀)⁻¹ (fukasawaA v k₀)) :
    let η := deriv v
    let η_b : ℝ → ℝ := fun b ↦ η (k_of_b b)
    let η_a : ℝ → ℝ := fun a ↦ η (k_of_a a)
    let b₀ := fukasawaB v k₀
    let a₀ := fukasawaA v k₀
    deriv (fukasawaB v) k₀ * gaussianDensityDeformation η_b b₀ = blackButterflyFactor v k₀ ∧
      deriv (fukasawaA v) k₀ * gaussianDensityDeformation η_a a₀ = blackButterflyFactor v k₀ ∧
      ((0 ≤ gaussianDensityDeformation η_b b₀ ↔ 0 ≤ gaussianDensityDeformation η_a a₀) ∧
        (0 ≤ gaussianDensityDeformation η_b b₀ ↔ 0 ≤ blackButterflyFactor v k₀)) := by
  intro η η_b η_a b₀ a₀
  have hηb_deriv : HasDerivAt η_b (deriv (deriv v) k₀ * (deriv (fukasawaB v) k₀)⁻¹) b₀ := by
    have hv2' : HasDerivAt η (deriv (deriv v) k₀) (k_of_b b₀) := by
      rw [hkb_inv]
      exact hv2.hasDerivAt
    exact hv2'.comp b₀ hkb_deriv
  have hηa_deriv : HasDerivAt η_a (deriv (deriv v) k₀ * (deriv (fukasawaA v) k₀)⁻¹) a₀ := by
    have hv2' : HasDerivAt η (deriv (deriv v) k₀) (k_of_a a₀) := by
      rw [hka_inv]
      exact hv2.hasDerivAt
    exact hv2'.comp a₀ hka_deriv
  have hηb_val : η_b b₀ = deriv v k₀ := by
    dsimp only [η_b, η, b₀]
    rw [hkb_inv]
  have hηa_val : η_a a₀ = deriv v k₀ := by
    dsimp only [η_a, η, a₀]
    rw [hka_inv]
  have hmulA : v k₀ * deriv (fukasawaA v) k₀ = 1 - fukasawaB v k₀ * deriv v k₀ :=
    mul_deriv_fukasawaA hv1 hv_ne
  have hmulB : v k₀ * deriv (fukasawaB v) k₀ = 1 - fukasawaA v k₀ * deriv v k₀ :=
    mul_deriv_fukasawaB hv1 hv_ne
  have hmb_eq : deriv (fukasawaB v) k₀ * gaussianDensityDeformation η_b b₀ =
      blackButterflyFactor v k₀ := by
    rw [gaussianDensityDeformation_def, hηb_deriv.deriv, hηb_val, blackButterflyFactor_def]
    dsimp only [b₀]
    have hb_ne : deriv (fukasawaB v) k₀ ≠ 0 := hb_pos.ne'
    calc
      deriv (fukasawaB v) k₀ *
          (1 + deriv (deriv v) k₀ * (deriv (fukasawaB v) k₀)⁻¹ - fukasawaB v k₀ * deriv v k₀)
          = deriv (deriv v) k₀ +
              deriv (fukasawaB v) k₀ * (1 - fukasawaB v k₀ * deriv v k₀) := by
            field_simp [hb_ne]
            ring
      _ = deriv (deriv v) k₀ + deriv (fukasawaB v) k₀ * (v k₀ * deriv (fukasawaA v) k₀) := by
            rw [hmulA]
      _ = deriv (deriv v) k₀ + v k₀ * deriv (fukasawaA v) k₀ * deriv (fukasawaB v) k₀ := by ring
  have hma_eq : deriv (fukasawaA v) k₀ * gaussianDensityDeformation η_a a₀ =
      blackButterflyFactor v k₀ := by
    rw [gaussianDensityDeformation_def, hηa_deriv.deriv, hηa_val, blackButterflyFactor_def]
    dsimp only [a₀]
    have ha_ne : deriv (fukasawaA v) k₀ ≠ 0 := ha_pos.ne'
    calc
      deriv (fukasawaA v) k₀ *
          (1 + deriv (deriv v) k₀ * (deriv (fukasawaA v) k₀)⁻¹ - fukasawaA v k₀ * deriv v k₀)
          = deriv (deriv v) k₀ +
              deriv (fukasawaA v) k₀ * (1 - fukasawaA v k₀ * deriv v k₀) := by
            field_simp [ha_ne]
            ring
      _ = deriv (deriv v) k₀ + deriv (fukasawaA v) k₀ * (v k₀ * deriv (fukasawaB v) k₀) := by
            rw [hmulB]
      _ = deriv (deriv v) k₀ + v k₀ * deriv (fukasawaA v) k₀ * deriv (fukasawaB v) k₀ := by ring
  have hiff_b : 0 ≤ gaussianDensityDeformation η_b b₀ ↔ 0 ≤ blackButterflyFactor v k₀ := by
    rw [← hmb_eq]
    exact ⟨fun h ↦ mul_nonneg hb_pos.le h, fun h ↦ nonneg_of_mul_nonneg_right h hb_pos⟩
  have hiff_a : 0 ≤ gaussianDensityDeformation η_a a₀ ↔ 0 ≤ blackButterflyFactor v k₀ := by
    rw [← hma_eq]
    exact ⟨fun h ↦ mul_nonneg ha_pos.le h, fun h ↦ nonneg_of_mul_nonneg_right h ha_pos⟩
  exact ⟨hmb_eq, hma_eq, ⟨hiff_b.trans hiff_a.symm, hiff_b⟩⟩

/-- **Black density deformation identity** via the Inverse Function Theorem on the Fukasawa
coordinates $a(k)$ and $b(k)$: for $C^2$ total implied volatility $v$ with $v(k_0) > 0$,
$a'(k_0) > 0$, and $b'(k_0) > 0$,
$$b'(k_0)\,m_b(b(k_0)) = a'(k_0)\,m_a(a(k_0)) = v''(k_0) + v(k_0)\,a'(k_0)\,b'(k_0),$$
and $m_b(b(k_0)) \ge 0 \iff m_a(a(k_0)) \ge 0 \iff v''(k_0) + v(k_0)\,a'(k_0)\,b'(k_0) \ge 0$. -/
theorem black_density_deformation {v : ℝ → ℝ} {k₀ : ℝ}
    (hv : ContDiffAt ℝ 2 v k₀) (hv_pos : 0 < v k₀)
    (ha_pos : 0 < deriv (fukasawaA v) k₀) (hb_pos : 0 < deriv (fukasawaB v) k₀) :
    let ha_c2 : ContDiffAt ℝ 2 (fukasawaA v) k₀ := by
      rw [funext (fukasawaA_def v)]
      exact (contDiffAt_id.div hv hv_pos.ne').sub (hv.div_const 2)
    let hb_c2 : ContDiffAt ℝ 2 (fukasawaB v) k₀ := by
      rw [funext (fukasawaB_def v)]
      exact (contDiffAt_id.div hv hv_pos.ne').add (hv.div_const 2)
    let ha_strict : HasStrictDerivAt (fukasawaA v) (deriv (fukasawaA v) k₀) k₀ :=
      ha_c2.hasStrictDerivAt
        (by
          rw [deriv_fukasawaA (hv.differentiableAt (by decide)) hv_pos.ne']
          exact hasDerivAt_fukasawaA (hv.differentiableAt (by decide)).hasDerivAt hv_pos.ne')
        (by decide)
    let hb_strict : HasStrictDerivAt (fukasawaB v) (deriv (fukasawaB v) k₀) k₀ :=
      hb_c2.hasStrictDerivAt
        (by
          rw [deriv_fukasawaB (hv.differentiableAt (by decide)) hv_pos.ne']
          exact hasDerivAt_fukasawaB (hv.differentiableAt (by decide)).hasDerivAt hv_pos.ne')
        (by decide)
    let k_of_a := ha_strict.localInverse (fukasawaA v) (deriv (fukasawaA v) k₀) k₀ ha_pos.ne'
    let k_of_b := hb_strict.localInverse (fukasawaB v) (deriv (fukasawaB v) k₀) k₀ hb_pos.ne'
    let η := deriv v
    deriv (fukasawaB v) k₀ *
        gaussianDensityDeformation (fun b ↦ η (k_of_b b)) (fukasawaB v k₀) =
      blackButterflyFactor v k₀ ∧
    deriv (fukasawaA v) k₀ *
        gaussianDensityDeformation (fun a ↦ η (k_of_a a)) (fukasawaA v k₀) =
      blackButterflyFactor v k₀ ∧
    ((0 ≤ gaussianDensityDeformation (fun b ↦ η (k_of_b b)) (fukasawaB v k₀) ↔
        0 ≤ gaussianDensityDeformation (fun a ↦ η (k_of_a a)) (fukasawaA v k₀)) ∧
      (0 ≤ gaussianDensityDeformation (fun b ↦ η (k_of_b b)) (fukasawaB v k₀) ↔
        0 ≤ blackButterflyFactor v k₀)) := by
  intro ha_c2 hb_c2 ha_strict hb_strict k_of_a k_of_b η
  have hv1 : DifferentiableAt ℝ v k₀ := hv.differentiableAt (by decide)
  have hv2 : DifferentiableAt ℝ (deriv v) k₀ :=
    (hv.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hkb_inv : k_of_b (fukasawaB v k₀) = k₀ :=
    (hb_strict.eventually_left_inverse hb_pos.ne').self_of_nhds
  have hka_inv : k_of_a (fukasawaA v k₀) = k₀ :=
    (ha_strict.eventually_left_inverse ha_pos.ne').self_of_nhds
  have hkb_deriv : HasDerivAt k_of_b (deriv (fukasawaB v) k₀)⁻¹ (fukasawaB v k₀) :=
    (hb_strict.to_localInverse hb_pos.ne').hasDerivAt
  have hka_deriv : HasDerivAt k_of_a (deriv (fukasawaA v) k₀)⁻¹ (fukasawaA v k₀) :=
    (ha_strict.to_localInverse ha_pos.ne').hasDerivAt
  exact black_density_deformation_of_inverse hv1 hv2 hv_pos.ne' ha_pos hb_pos
    hkb_inv hkb_deriv hka_inv hka_deriv

/-! ### Constant Black volatility benchmark and non-Gaussian skewed smile witness -/

/-- Constant Black volatility benchmark: for $v(k) \equiv v_0 > 0$, we have $\eta(k) = 0$,
$a'(k) = b'(k) = 1 / v_0$, and $v''(k) + v(k)\,a'(k)\,b'(k) = 1 / v_0 > 0$. -/
theorem black_const_volatility_example {v₀ : ℝ} (hv₀ : 0 < v₀) (k : ℝ) :
    let v : ℝ → ℝ := fun _ ↦ v₀
    deriv v k = 0 ∧
      deriv (fukasawaA v) k = 1 / v₀ ∧
      deriv (fukasawaB v) k = 1 / v₀ ∧
      blackButterflyFactor v k = 1 / v₀ ∧
      0 < blackButterflyFactor v k := by
  intro v
  have hv_diff : DifferentiableAt ℝ v k := differentiableAt_const v₀
  have hη : deriv v k = 0 := deriv_const k v₀
  have ha' : deriv (fukasawaA v) k = 1 / v₀ := by
    rw [deriv_fukasawaA hv_diff hv₀.ne', hη, mul_zero, sub_zero]
  have hb' : deriv (fukasawaB v) k = 1 / v₀ := by
    rw [deriv_fukasawaB hv_diff hv₀.ne', hη, mul_zero, sub_zero]
  have hbf : blackButterflyFactor v k = 1 / v₀ := by
    rw [blackButterflyFactor_def, ha', hb']
    have h2 : deriv (deriv v) k = 0 := by
      have hconst : deriv v = fun _ ↦ (0 : ℝ) := funext fun u ↦ deriv_const u v₀
      rw [hconst, deriv_const']
    rw [h2, zero_add]
    dsimp only [v]
    field_simp [hv₀.ne']
  exact ⟨hη, ha', hb', hbf, hbf.symm ▸ one_div_pos.mpr hv₀⟩

/-- Non-Gaussian skewed Black implied-volatility smile witness
$v(k) = \frac{1}{2} + \frac{1}{16} \arctan k$: globally $C^2$, strictly positive ($v(k) > 0$),
with strictly increasing Fukasawa coordinates $a'(k) > 0$ and $b'(k) > 0$, strictly positive
Black butterfly factor $v''(k) + v(k)\,a'(k)\,b'(k) > 0$, and strictly nonzero skew
$\eta(k) = v'(k) \ne 0$ for all $k \in \mathbb{R}$. -/
theorem black_skewed_witness (k : ℝ) :
    let v : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) + (1 / 16 : ℝ) * Real.arctan u
    ContDiffAt ℝ 2 v k ∧
      0 < v k ∧
      0 < deriv (fukasawaA v) k ∧
      0 < deriv (fukasawaB v) k ∧
      0 < blackButterflyFactor v k ∧
      deriv v k ≠ 0 := by
  intro v
  have hv_c2 : ContDiffAt ℝ 2 v k :=
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan (n := 2)))).contDiffAt
  have hv_diff : DifferentiableAt ℝ v k := hv_c2.differentiableAt (by decide)
  have hv1_eq : deriv v = fun u ↦ (1 / 16 : ℝ) * (1 + u ^ 2)⁻¹ := by
    ext u
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) + (1 / 16 : ℝ) * Real.arctan x)
        ((1 / 16 : ℝ) * (1 + u ^ 2)⁻¹) u :=
      ((hasDerivAt_const u (1 / 2 : ℝ)).fun_add
        ((Real.hasDerivAt_arctan u).const_mul (1 / 16 : ℝ))).congr_deriv (by ring)
    exact hd.deriv
  have hv2_eq : deriv (deriv v) k = (1 / 16 : ℝ) * (-(2 * k) / (1 + k ^ 2) ^ 2) := by
    rw [hv1_eq]
    have hden : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
    have hpow : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_pow 2 k).const_add 1
    have hinv : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (-(2 * k) / (1 + k ^ 2) ^ 2) k :=
      hpow.inv hden
    exact (hinv.const_mul (1 / 16 : ℝ)).deriv
  have harctan_lb : -(1 / 8 : ℝ) < (1 / 16 : ℝ) * Real.arctan k := by
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have ha : -(Real.pi / 2) < Real.arctan k := Real.neg_pi_div_two_lt_arctan k
    linarith
  have harctan_ub : (1 / 16 : ℝ) * Real.arctan k < 1 / 8 := by
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    have ha : Real.arctan k < Real.pi / 2 := Real.arctan_lt_pi_div_two k
    linarith
  have hv_lb : (3 / 8 : ℝ) < v k := by
    dsimp only [v]
    linarith
  have hv_ub : v k < 5 / 8 := by
    dsimp only [v]
    linarith
  have hv_pos : 0 < v k := by linarith
  have hv'_val : deriv v k = (1 / 16 : ℝ) * (1 + k ^ 2)⁻¹ := by rw [hv1_eq]
  have hv'_pos : 0 < deriv v k := by
    rw [hv'_val]
    positivity
  have hden_ge_one : (1 : ℝ) ≤ 1 + k ^ 2 := by linarith [sq_nonneg k]
  have hden_pos : (0 : ℝ) < 1 + k ^ 2 := by positivity
  have habs_k_le : |k| ≤ (1 + k ^ 2) / 2 := by
    nlinarith [sq_nonneg (|k| - 1), sq_abs k]
  have hk_div_bound : |k / (1 + k ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    linarith
  have hfirst_ub : k / v k * deriv v k ≤ 1 / 12 := by
    have hrew : k / v k * deriv v k = (k / (1 + k ^ 2)) * ((1 / 16 : ℝ) / v k) := by
      rw [hv'_val]
      ring
    have hk_le : k / (1 + k ^ 2) ≤ 1 / 2 := (abs_le.mp hk_div_bound).2
    have hinv_le : (1 / 16 : ℝ) / v k ≤ 1 / 6 := by
      rw [div_le_iff₀ hv_pos]
      linarith
    have hinv_nonneg : 0 ≤ (1 / 16 : ℝ) / v k := by positivity
    rw [hrew]
    calc
      (k / (1 + k ^ 2)) * ((1 / 16 : ℝ) / v k)
          ≤ (1 / 2) * ((1 / 16 : ℝ) / v k) := mul_le_mul_of_nonneg_right hk_le hinv_nonneg
      _ ≤ (1 / 2) * (1 / 6) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ = 1 / 12 := by norm_num
  have hsecond_nonneg : 0 ≤ (v k / 2) * deriv v k := by positivity
  have hsecond_ub : (v k / 2) * deriv v k ≤ 5 / 256 := by
    have hinv_le : (1 + k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden_ge_one
    rw [hv'_val]
    nlinarith
  have hnumA_gt : (3 / 4 : ℝ) < 1 - fukasawaB v k * deriv v k := by
    rw [fukasawaB_def]
    have hdist : (k / v k + v k / 2) * deriv v k =
        k / v k * deriv v k + (v k / 2) * deriv v k := by ring
    linarith
  have hnumB_gt : (3 / 4 : ℝ) < 1 - fukasawaA v k * deriv v k := by
    rw [fukasawaA_def]
    have hdist : (k / v k - v k / 2) * deriv v k =
        k / v k * deriv v k - (v k / 2) * deriv v k := by ring
    linarith
  have ha'_gt : (1 : ℝ) < deriv (fukasawaA v) k := by
    rw [deriv_fukasawaA hv_diff hv_pos.ne', lt_div_iff₀ hv_pos]
    linarith
  have hb'_gt : (1 : ℝ) < deriv (fukasawaB v) k := by
    rw [deriv_fukasawaB hv_diff hv_pos.ne', lt_div_iff₀ hv_pos]
    linarith
  have ha'_pos : 0 < deriv (fukasawaA v) k := by linarith
  have hb'_pos : 0 < deriv (fukasawaB v) k := by linarith
  have hbf_pos : 0 < blackButterflyFactor v k := by
    rw [blackButterflyFactor_def, hv2_eq]
    have hv2_lb : -(1 / 16 : ℝ) ≤ (1 / 16 : ℝ) * (-(2 * k) / (1 + k ^ 2) ^ 2) := by
      have h2k_le : 2 * (k / (1 + k ^ 2)) ≤ 1 := by linarith [(abs_le.mp hk_div_bound).2]
      have h2 : -(2 * k) / (1 + k ^ 2) ^ 2 =
          -(2 * (k / (1 + k ^ 2)) * (1 + k ^ 2)⁻¹) := by
        field_simp [hden_pos.ne']
      have hinv_le : (1 + k ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden_ge_one
      have hinv_nn : 0 ≤ (1 + k ^ 2)⁻¹ := by positivity
      have hprod_le : 2 * (k / (1 + k ^ 2)) * (1 + k ^ 2)⁻¹ ≤ 1 := by
        calc
          2 * (k / (1 + k ^ 2)) * (1 + k ^ 2)⁻¹
              ≤ 1 * (1 + k ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h2k_le hinv_nn
          _ = (1 + k ^ 2)⁻¹ := one_mul _
          _ ≤ 1 := hinv_le
      linarith
    have hprod_gt : (3 / 8 : ℝ) < v k * deriv (fukasawaA v) k * deriv (fukasawaB v) k := by
      calc
        (3 / 8 : ℝ) = (3 / 8 : ℝ) * 1 * 1 := by norm_num
        _ < v k * deriv (fukasawaA v) k * deriv (fukasawaB v) k := by
          gcongr
    linarith
  exact ⟨hv_c2, hv_pos, ha'_pos, hb'_pos, hbf_pos, hv'_pos.ne'⟩

/-! ### One-coordinate reconstruction in the Black convention -/

/-- Total Black implied volatility parameterized as a function of the Fukasawa coordinate $b$
when $a = A(b)$: $v(b) = b - A(b)$. -/
def blackVolFromFukasawaA (A : ℝ → ℝ) (b : ℝ) : ℝ :=
  b - A b

/-- Defining formula for `blackVolFromFukasawaA`. -/
@[simp]
theorem blackVolFromFukasawaA_def (A : ℝ → ℝ) (b : ℝ) :
    blackVolFromFukasawaA A b = b - A b :=
  rfl

/-- Log-forward moneyness parameterized as a function of the Fukasawa coordinate $b$ when
$a = A(b)$: $k(b) = (b^2 - A(b)^2) / 2$. -/
def logStrikeFromFukasawaA (A : ℝ → ℝ) (b : ℝ) : ℝ :=
  (b ^ 2 - A b ^ 2) / 2

/-- Defining formula for `logStrikeFromFukasawaA`. -/
@[simp]
theorem logStrikeFromFukasawaA_def (A : ℝ → ℝ) (b : ℝ) :
    logStrikeFromFukasawaA A b = (b ^ 2 - A b ^ 2) / 2 :=
  rfl

/-- Log-forward moneyness as a function of $b$ and $v(b) = b - A(b)$:
$k(b) = b\,v(b) - v(b)^2 / 2$. -/
def logStrikeFromBlackVol (v : ℝ → ℝ) (b : ℝ) : ℝ :=
  b * v b - v b ^ 2 / 2

/-- Defining formula for `logStrikeFromBlackVol`. -/
@[simp]
theorem logStrikeFromBlackVol_def (v : ℝ → ℝ) (b : ℝ) :
    logStrikeFromBlackVol v b = b * v b - v b ^ 2 / 2 :=
  rfl

/-- Equivalence of the two log-moneyness parameterizations $k(b) = (b^2 - A(b)^2) / 2$ and
$k(b) = b\,v(b) - v(b)^2 / 2$ when $v(b) = b - A(b)$. -/
theorem logStrikeFromFukasawaA_eq_logStrikeFromBlackVol (A : ℝ → ℝ) (b : ℝ) :
    logStrikeFromFukasawaA A b = logStrikeFromBlackVol (blackVolFromFukasawaA A) b := by
  rw [logStrikeFromFukasawaA_def, logStrikeFromBlackVol_def, blackVolFromFukasawaA_def]
  ring

/-- Derivative of $v(b) = b - A(b)$: $v'(b) = 1 - A'(b)$. -/
theorem hasDerivAt_blackVolFromFukasawaA {A : ℝ → ℝ} {b A' : ℝ} (hA : HasDerivAt A A' b) :
    HasDerivAt (blackVolFromFukasawaA A) (1 - A') b := by
  rw [funext (blackVolFromFukasawaA_def A)]
  exact (hasDerivAt_id b).sub hA

/-- Pointwise `deriv` formula for `blackVolFromFukasawaA`. -/
theorem deriv_blackVolFromFukasawaA {A : ℝ → ℝ} {b : ℝ} (hA : DifferentiableAt ℝ A b) :
    deriv (blackVolFromFukasawaA A) b = 1 - deriv A b :=
  (hasDerivAt_blackVolFromFukasawaA hA.hasDerivAt).deriv

/-- Derivative of $k(b) = (b^2 - A(b)^2) / 2$: $k'(b) = b - A(b)\,A'(b)$. -/
theorem hasDerivAt_logStrikeFromFukasawaA {A : ℝ → ℝ} {b A' : ℝ} (hA : HasDerivAt A A' b) :
    HasDerivAt (logStrikeFromFukasawaA A) (b - A b * A') b := by
  have hb2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * b) b := by
    simpa using hasDerivAt_pow 2 b
  have hA2 : HasDerivAt (fun u : ℝ ↦ A u ^ 2) (2 * A b * A') b := by
    have h0 := (hasDerivAt_pow 2 (A b)).comp b hA
    exact h0.congr_deriv (by ring)
  have hdiv := (hb2.sub hA2).div_const 2
  rw [funext (logStrikeFromFukasawaA_def A)]
  exact hdiv.congr_deriv (by ring)

/-- Pointwise `deriv` formula for `logStrikeFromFukasawaA`. -/
theorem deriv_logStrikeFromFukasawaA {A : ℝ → ℝ} {b : ℝ} (hA : DifferentiableAt ℝ A b) :
    deriv (logStrikeFromFukasawaA A) b = b - A b * deriv A b :=
  (hasDerivAt_logStrikeFromFukasawaA hA.hasDerivAt).deriv

/-- Derivative of $k(b) = b\,v(b) - v(b)^2 / 2$: $k'(b) = v(b) + (b - v(b))\,v'(b)$. -/
theorem hasDerivAt_logStrikeFromBlackVol {v : ℝ → ℝ} {b v' : ℝ} (hv : HasDerivAt v v' b) :
    HasDerivAt (logStrikeFromBlackVol v) (v b + (b - v b) * v') b := by
  have hmul : HasDerivAt (fun u ↦ u * v u) (1 * v b + b * v') b :=
    (hasDerivAt_id b).fun_mul hv
  have hv2 : HasDerivAt (fun u ↦ v u ^ 2 / 2) ((2 * v b * v') / 2) b := by
    have h0 := (hasDerivAt_pow 2 (v b)).comp b hv
    exact (h0.div_const 2).congr_deriv (by ring)
  have hsub := hmul.sub hv2
  rw [funext (logStrikeFromBlackVol_def v)]
  exact hsub.congr_deriv (by ring)

/-- Pointwise `deriv` formula for `logStrikeFromBlackVol`. -/
theorem deriv_logStrikeFromBlackVol {v : ℝ → ℝ} {b : ℝ} (hv : DifferentiableAt ℝ v b) :
    deriv (logStrikeFromBlackVol v) b = v b + (b - v b) * deriv v b :=
  (hasDerivAt_logStrikeFromBlackVol hv.hasDerivAt).deriv

/-- One-coordinate Black CDF deformation formula in terms of $a = A(b)$: when
$b - A(b)\,A'(b) > 0$,
$$\eta(b) = \frac{dv / db}{dk / db} = \frac{1 - A'(b)}{b - A(b)\,A'(b)}.$$ -/
theorem black_one_coordinate_deformation {A : ℝ → ℝ} {b : ℝ}
    (hA : DifferentiableAt ℝ A b) (horient : 0 < b - A b * deriv A b) :
    0 < deriv (logStrikeFromFukasawaA A) b ∧
      deriv (blackVolFromFukasawaA A) b / deriv (logStrikeFromFukasawaA A) b =
        (1 - deriv A b) / (b - A b * deriv A b) := by
  rw [deriv_blackVolFromFukasawaA hA, deriv_logStrikeFromFukasawaA hA]
  exact ⟨horient, rfl⟩

/-- Inverse-map form of the one-coordinate deformation formula: if $b_{\mathrm{of\_k}}$ is a
differentiable local inverse of $k(b) = (b^2 - A(b)^2)/2$ at $k_0 = k(b_0)$ with
$b_0 - A(b_0)A'(b_0) > 0$, then $(v \circ b_{\mathrm{of\_k}})'(k_0) =
(1 - A'(b_0)) / (b_0 - A(b_0)A'(b_0))$. -/
theorem black_one_coordinate_deformation_of_inverse {A b_of_k : ℝ → ℝ} {b₀ : ℝ}
    (hA : DifferentiableAt ℝ A b₀)
    (hbk_inv : b_of_k (logStrikeFromFukasawaA A b₀) = b₀)
    (hbk_right : (fun k ↦ logStrikeFromFukasawaA A (b_of_k k)) =ᶠ[nhds
      (logStrikeFromFukasawaA A b₀)] id)
    (hbk_diff : DifferentiableAt ℝ b_of_k (logStrikeFromFukasawaA A b₀)) :
    deriv (fun k ↦ blackVolFromFukasawaA A (b_of_k k)) (logStrikeFromFukasawaA A b₀) =
      (1 - deriv A b₀) / (b₀ - A b₀ * deriv A b₀) := by
  set k₀ := logStrikeFromFukasawaA A b₀
  have hk_deriv : HasDerivAt (logStrikeFromFukasawaA A) (b₀ - A b₀ * deriv A b₀) (b_of_k k₀) := by
    rw [hbk_inv]
    exact hasDerivAt_logStrikeFromFukasawaA hA.hasDerivAt
  have hcomp_id : HasDerivAt (fun k ↦ logStrikeFromFukasawaA A (b_of_k k)) 1 k₀ :=
    (hasDerivAt_id k₀).congr_of_eventuallyEq hbk_right
  have hchain : (b₀ - A b₀ * deriv A b₀) * deriv b_of_k k₀ = 1 :=
    (hk_deriv.comp k₀ hbk_diff.hasDerivAt).unique hcomp_id
  have hbk_deriv_val : deriv b_of_k k₀ = 1 / (b₀ - A b₀ * deriv A b₀) := by
    rw [one_div]
    exact (inv_eq_of_mul_eq_one_right hchain).symm
  have hv_deriv : HasDerivAt (blackVolFromFukasawaA A) (1 - deriv A b₀) (b_of_k k₀) := by
    rw [hbk_inv]
    exact hasDerivAt_blackVolFromFukasawaA hA.hasDerivAt
  have hv_comp := hv_deriv.comp k₀ hbk_diff.hasDerivAt
  have hmul_eq : (1 - deriv A b₀) * deriv b_of_k k₀ =
      (1 - deriv A b₀) / (b₀ - A b₀ * deriv A b₀) := by
    rw [hbk_deriv_val, mul_one_div]
  exact (hv_comp.congr_deriv hmul_eq).deriv

/-- One-coordinate Black reconstruction ODE: if $v(b) > 0$ is differentiable at $b$ with
increasing log-moneyness $k'(b) = v(b) + (b - v(b))\,v'(b) > 0$, then setting
$\eta(b) = v'(b) / k'(b)$, we have $1 - (b - v(b))\,\eta(b) > 0$ and $v$ solves
$$v'(b) = \frac{\eta(b)\,v(b)}{1 - (b - v(b))\,\eta(b)}.$$ -/
theorem black_reconstruction_ode {v : ℝ → ℝ} {b : ℝ}
    (hv : DifferentiableAt ℝ v b) (hv_pos : 0 < v b)
    (hk_pos : 0 < deriv (logStrikeFromBlackVol v) b) :
    let η := deriv v b / deriv (logStrikeFromBlackVol v) b
    0 < 1 - (b - v b) * η ∧
      deriv v b = η * v b / (1 - (b - v b) * η) := by
  intro η
  have hk_eq : deriv (logStrikeFromBlackVol v) b = v b + (b - v b) * deriv v b :=
    deriv_logStrikeFromBlackVol hv
  have horient_eq : 1 - (b - v b) * η = v b / deriv (logStrikeFromBlackVol v) b := by
    dsimp only [η]
    field_simp [hk_pos.ne']
    linarith
  have horient_pos : 0 < 1 - (b - v b) * η := by
    rw [horient_eq]
    exact div_pos hv_pos hk_pos
  have hode : deriv v b = η * v b / (1 - (b - v b) * η) := by
    dsimp only [η]
    rw [eq_div_iff horient_pos.ne']
    have hmul_eq :
        deriv v b * (1 - (b - v b) * (deriv v b / deriv (logStrikeFromBlackVol v) b)) =
          deriv v b * v b / deriv (logStrikeFromBlackVol v) b := by
      field_simp [hk_pos.ne']
      rw [hk_eq]
      ring
    rw [hmul_eq]
    ring
  exact ⟨horient_pos, hode⟩

/-- Equivalence between the one-coordinate reconstruction ODE and the skew-slope relation under
the coordinate orientation condition $1 - (b - v(b))\,\eta > 0$. -/
theorem black_reconstruction_ode_iff {v : ℝ → ℝ} {b η : ℝ}
    (hv : DifferentiableAt ℝ v b) (hv_pos : 0 < v b)
    (horient : 0 < 1 - (b - v b) * η) :
    deriv v b = η * v b / (1 - (b - v b) * η) ↔
      0 < deriv (logStrikeFromBlackVol v) b ∧
        deriv v b / deriv (logStrikeFromBlackVol v) b = η := by
  have hk_eq : deriv (logStrikeFromBlackVol v) b = v b + (b - v b) * deriv v b :=
    deriv_logStrikeFromBlackVol hv
  constructor
  · intro hode
    have hk_val : deriv (logStrikeFromBlackVol v) b = v b / (1 - (b - v b) * η) := by
      rw [hk_eq, hode]
      field_simp [horient.ne']
      ring
    have hk_pos : 0 < deriv (logStrikeFromBlackVol v) b := by
      rw [hk_val]
      exact div_pos hv_pos horient
    have hη_eq : deriv v b / deriv (logStrikeFromBlackVol v) b = η := by
      rw [hode, hk_val, mul_div_assoc]
      exact mul_div_cancel_right₀ η (div_pos hv_pos horient).ne'
    exact ⟨hk_pos, hη_eq⟩
  · rintro ⟨hk_pos, rfl⟩
    exact (black_reconstruction_ode hv hv_pos hk_pos).2

end Papers.arxiv_2609_14212

end
