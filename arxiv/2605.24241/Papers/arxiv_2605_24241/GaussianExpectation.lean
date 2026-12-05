module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Federico Pontiroli, Ivan
   Romanò, "The petrol station game: the regional average price. A mean field analysis",
   arXiv:2605.24241, https://arxiv.org/abs/2605.24241. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Cost Functional, Gaussian Expectation, and Best-Reply Well-Posedness

This module formalizes Section 2 and Subsection 2.1 of Bagagiolo, Pontiroli, and Romanò
(`arXiv:2605.24241`), defining the four stage cost components (`c₁`, `c₂`, `c₃`, `c₄`), the
total stage cost `c`, and the closed-form expected cost `φ_{γ,δ}(p) = 𝔼[c(p_i⁻, p̄, p)]` under
a standard normal estimation error `ε_i ~ N(0, 1)`. It establishes the first and second
derivatives, strict convexity, coercivity, and existence and uniqueness of the optimal next-day
price `p_i⁺`.

## Main declarations

* `Papers.«arxiv-2605.24241».stdNormalPdf` / `Papers.«arxiv-2605.24241».stdNormalCdf`:
  standard normal density `N'` and cumulative distribution function `N`.
* `Papers.«arxiv-2605.24241».stageCost`: total single-station cost
  `c(pMinus, pBar, p) = c₁ + c₂ + c₃ + c₄`.
* `Papers.«arxiv-2605.24241».expectedCost`: closed-form expected cost `φ_{γ,δ}(p)`.
* `Papers.«arxiv-2605.24241».integral_stageCost_eq_expectedCost`: equivalence between the
  probabilistic expectation `∫ ω, stageCost ... ∂P` for `ε ~ N(0, 1)` and `expectedCost`.
* `Papers.«arxiv-2605.24241».hasDerivAt_expectedCost`,
  `Papers.«arxiv-2605.24241».hasDerivAt_expectedCostDeriv`,
  `Papers.«arxiv-2605.24241».strictConvexOn_expectedCost`: first and second derivatives and
  strict convexity of `φ_{γ,δ}` (Proposition `prop:phigammadelta`).
* `Papers.«arxiv-2605.24241».existsUnique_isMinOn_expectedCost`,
  `Papers.«arxiv-2605.24241».isMinOn_expectedCost_iff_expectedCostDeriv_eq_zero`,
  `Papers.«arxiv-2605.24241».bestReply`: unique global minimizer `p_i⁺` and its first-order
  characterization `φ'_{γ,δ}(p_i⁺) = 0` (Corollary `cor:varphi`).

## Source correspondence

* `1main.tex` lines 168–217 (`eq:tildap`, `eq:competition`, `eq:fidelity`, `eq:reputation`,
  `eq:absoluteprice`, `eq:cost`, `eq:minimization`).
* `1main.tex` lines 236–292 (`prop:phigammadelta`, `eq:varphiprimo`, `eq:varphisecondo`,
  `cor:varphi`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal

namespace Papers.arxiv_2605_24241

/-! ### Standard normal density and cumulative distribution function -/

/-- Standard normal probability density function `N'(x) = (√(2π))⁻¹ exp(-x² / 2)`. -/
noncomputable def stdNormalPdf (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Standard normal cumulative distribution function `N(x) = P(Z ≤ x)` for `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

theorem stdNormalPdf_def (x : ℝ) : stdNormalPdf x = gaussianPDFReal 0 1 x := by
  unfold stdNormalPdf; rfl

theorem stdNormalCdf_def (x : ℝ) : stdNormalCdf x = cdf (gaussianReal 0 1) x := by
  unfold stdNormalCdf; rfl

lemma stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x := by
  rw [stdNormalPdf_def]
  exact gaussianPDFReal_pos 0 1 x one_ne_zero

lemma stdNormalPdf_nonneg (x : ℝ) : 0 ≤ stdNormalPdf x :=
  (stdNormalPdf_pos x).le

lemma stdNormalPdf_le_inv_sqrt_two_pi (x : ℝ) : stdNormalPdf x ≤ (√(2 * π))⁻¹ := by
  rw [stdNormalPdf_def, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : rexp (-(x ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hsq : 0 ≤ x ^ 2 / 2 := by positivity
    linarith
  calc
    (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2)) ≤ (√(2 * π))⁻¹ * 1 := by gcongr
    _ = (√(2 * π))⁻¹ := mul_one _

lemma hasDerivAt_stdNormalPdf (x : ℝ) :
    HasDerivAt stdNormalPdf (-x * stdNormalPdf x) x := by
  have h : stdNormalPdf = gaussianPDFReal 0 1 := funext stdNormalPdf_def
  rw [h]
  simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x

lemma hasDerivAt_stdNormalCdf (x : ℝ) :
    HasDerivAt stdNormalCdf (stdNormalPdf x) x := by
  have h1 : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [h1, stdNormalPdf_def]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

@[simp]
lemma stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

lemma stdNormalCdf_pos (x : ℝ) : 0 < stdNormalCdf x := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

lemma stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

lemma strictMono_stdNormalCdf : StrictMono stdNormalCdf := by
  have h : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [h]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

lemma tendsto_stdNormalCdf_atTop : Tendsto stdNormalCdf atTop (𝓝 1) := by
  have h : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [h]
  exact tendsto_cdf_atTop (gaussianReal 0 1)

lemma tendsto_stdNormalCdf_atBot : Tendsto stdNormalCdf atBot (𝓝 0) := by
  have h : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [h]
  exact tendsto_cdf_atBot (gaussianReal 0 1)

/-! ### Gaussian tail moments -/

private lemma integrable_id_mul_stdNormalPdf :
    Integrable (fun x : ℝ ↦ x * stdNormalPdf x) := by
  have h1 : Integrable (fun x : ℝ ↦ x * rexp (-x ^ 2 / 2)) := by
    have h0 := integrable_mul_exp_neg_mul_sq (b := 1 / 2) one_half_pos
    refine h0.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  have h2 := h1.const_mul (√(2 * π))⁻¹
  refine h2.congr (ae_of_all _ fun x ↦ ?_)
  simp only [stdNormalPdf_def, TauCeti.Probability.gaussianPDFReal_zero_one]
  ring

private lemma integral_Ioi_mul_stdNormalPdf (a : ℝ) :
    (∫ x in Ioi a, x * stdNormalPdf x) = stdNormalPdf a := by
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt (fun t ↦ -stdNormalPdf t) (x * stdNormalPdf x) x := by
    intro x _
    convert (hasDerivAt_stdNormalPdf x).neg using 1
    ring
  have hleft : Tendsto (fun t ↦ -stdNormalPdf t) (𝓝[≥] a) (𝓝 (-stdNormalPdf a)) :=
    (hasDerivAt_stdNormalPdf a).neg.continuousAt.continuousWithinAt
  have htend : Tendsto (fun t ↦ -stdNormalPdf t) atTop (𝓝 0) := by
    have h0 : Tendsto stdNormalPdf atTop (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ ↦ t * stdNormalPdf t) atTop (𝓝 0) := by
        simp_rw [stdNormalPdf_def]
        exact TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
          atTop_le_cocompact
      have hdiv : Tendsto (fun t : ℝ ↦ (t * stdNormalPdf t) * t⁻¹) atTop (𝓝 (0 * 0)) :=
        hc.mul tendsto_inv_atTop_zero
      rw [mul_zero] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ht.ne']
    simpa using h0.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hleft
    hderiv integrable_id_mul_stdNormalPdf.integrableOn htend
  simpa using hftc

private lemma integral_Ioi_stdNormalPdf (a : ℝ) :
    (∫ x in Ioi a, stdNormalPdf x) = 1 - stdNormalCdf a := by
  simp_rw [stdNormalPdf_def, stdNormalCdf_def]
  have h1 := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero a
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h1
  exact h1

private lemma integrable_stdNormalPdf_mul_max_sub (a : ℝ) :
    Integrable (fun x : ℝ ↦ stdNormalPdf x * max (x - a) 0) := by
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ stdNormalPdf x * max (x - a) 0) volume := by
    simp_rw [stdNormalPdf_def]
    fun_prop
  refine ((integrable_id_mul_stdNormalPdf.abs).add
    ((integrable_gaussianPDFReal 0 1).const_mul |a|)).mono' haes (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdNormalPdf_nonneg x)]
  have hmax : |max (x - a) 0| ≤ |x| + |a| := by
    rcases le_total (x - a) 0 with h | h
    · rw [max_eq_right h, abs_zero]
      positivity
    · rw [max_eq_left h, abs_of_nonneg h]
      linarith [le_abs_self x, neg_abs_le a]
  have hpdf : 0 ≤ stdNormalPdf x := stdNormalPdf_nonneg x
  calc
    stdNormalPdf x * |max (x - a) 0| ≤ stdNormalPdf x * (|x| + |a|) := by gcongr
    _ = |x * stdNormalPdf x| + |a| * gaussianPDFReal 0 1 x := by
      rw [abs_mul, abs_of_nonneg hpdf, stdNormalPdf_def]
      ring

private lemma integral_max_sub_gaussianReal (a : ℝ) :
    (∫ x, max (x - a) 0 ∂gaussianReal 0 1) = stdNormalPdf a - a * (1 - stdNormalCdf a) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← stdNormalPdf_def]
  have hint1 := integrable_stdNormalPdf_mul_max_sub a
  have hsplit := integral_add_compl (measurableSet_Ioi (a := a)) hint1
  have hcompl : (∫ x in (Ioi a)ᶜ, stdNormalPdf x * max (x - a) 0) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp only [mem_compl_iff, mem_Ioi, not_lt] at hx
    rw [max_eq_right (sub_nonpos.mpr hx), mul_zero]
  rw [hcompl, add_zero] at hsplit
  rw [← hsplit]
  have heqOn : EqOn (fun x ↦ stdNormalPdf x * max (x - a) 0)
      (fun x ↦ x * stdNormalPdf x - a * stdNormalPdf x) (Ioi a) := by
    intro x hx
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hx))]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heqOn]
  have hint_x : IntegrableOn (fun x ↦ x * stdNormalPdf x) (Ioi a) :=
    integrable_id_mul_stdNormalPdf.integrableOn
  have hint_a : IntegrableOn (fun x ↦ a * stdNormalPdf x) (Ioi a) := by
    simp_rw [stdNormalPdf_def]
    exact ((integrable_gaussianPDFReal 0 1).const_mul a).integrableOn
  rw [integral_sub hint_x hint_a, integral_const_mul, integral_Ioi_mul_stdNormalPdf,
    integral_Ioi_stdNormalPdf]

private lemma integral_id_gaussianReal :
    (∫ x, x ∂gaussianReal 0 1) = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← stdNormalPdf_def]
  have hint : Integrable (fun x : ℝ ↦ stdNormalPdf x * x) := by
    simpa [mul_comm] using integrable_id_mul_stdNormalPdf
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint
  rw [compl_Ioi] at hsplit
  have hneg := integral_comp_neg_Iic (0 : ℝ) (fun x : ℝ ↦ stdNormalPdf x * x)
  have hodd : ∀ x, stdNormalPdf (-x) * (-x) = -(stdNormalPdf x * x) := by
    intro x
    simp only [stdNormalPdf_def, TauCeti.Probability.gaussianPDFReal_zero_neg]
    ring
  simp_rw [hodd, integral_neg, neg_zero] at hneg
  linarith

private lemma integrable_max_sub_gaussianReal (a : ℝ) :
    Integrable (fun x : ℝ ↦ max (x - a) 0) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← stdNormalPdf_def]
  exact integrable_stdNormalPdf_mul_max_sub a

private lemma integrable_id_gaussianReal :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _), ← stdNormalPdf_def]
  exact integrable_id_mul_stdNormalPdf

private lemma integral_sub_max_gaussianReal (a : ℝ) :
    (∫ x, max (a - x) 0 ∂gaussianReal 0 1) = stdNormalPdf a + a * stdNormalCdf a := by
  have hdecomp : (fun x : ℝ ↦ max (a - x) 0) = fun x ↦ max (x - a) 0 + (a - x) := by
    ext x
    rcases le_total x a with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  have hint_max := integrable_max_sub_gaussianReal a
  have hint_aff : Integrable (fun x : ℝ ↦ a - x) (gaussianReal 0 1) :=
    (integrable_const a).sub integrable_id_gaussianReal
  rw [hdecomp, integral_add hint_max hint_aff,
    integral_sub (integrable_const a) integrable_id_gaussianReal,
    integral_const, probReal_univ, one_smul, integral_id_gaussianReal, sub_zero,
    integral_max_sub_gaussianReal]
  ring

/-! ### Stage cost functions and expected cost -/

/-- Competition cost `c₁(p̃, p) = α [p̃ - p]₊` penalizing prices below the estimated average. -/
noncomputable def competitionCost (α pTilde p : ℝ) : ℝ :=
  α * max (pTilde - p) 0

/-- Fidelity cost `c₂(p̃, p) = β [p - p̃]₊` penalizing prices above the estimated average. -/
noncomputable def fidelityCost (β pTilde p : ℝ) : ℝ :=
  β * max (p - pTilde) 0

/-- Reputation cost `c₃(p⁻, p) = (γ / 2)(p - p⁻)²` penalizing day-to-day price changes. -/
noncomputable def reputationCost (γ pMinus p : ℝ) : ℝ :=
  γ / 2 * (p - pMinus) ^ 2

/-- Absolute price cost `c₄(p) = (δ / 2) p²` penalizing high absolute prices. -/
noncomputable def absolutePriceCost (δ p : ℝ) : ℝ :=
  δ / 2 * p ^ 2

/-- Total single-station stage cost `c(p⁻, p̃, p) = c₁ + c₂ + c₃ + c₄`. -/
noncomputable def stageCost (α β γ δ pMinus pTilde p : ℝ) : ℝ :=
  competitionCost α pTilde p + fidelityCost β pTilde p +
    reputationCost γ pMinus p + absolutePriceCost δ p

/-- Closed-form expected stage cost `φ_{γ,δ}(p) = 𝔼[c(p⁻, p̄ + σ ε, p)]` for `ε ~ N(0, 1)`. -/
noncomputable def expectedCost (α β γ δ σ pMinus pBar p : ℝ) : ℝ :=
  let z := (p - pBar) / σ
  α * σ * (stdNormalPdf z - z * (1 - stdNormalCdf z)) +
    β * σ * (stdNormalPdf z + z * stdNormalCdf z) +
    γ / 2 * (p - pMinus) ^ 2 + δ / 2 * p ^ 2

theorem expectedCost_def (α β γ δ σ pMinus pBar p : ℝ) :
    expectedCost α β γ δ σ pMinus pBar p =
      let z := (p - pBar) / σ
      α * σ * (stdNormalPdf z - z * (1 - stdNormalCdf z)) +
        β * σ * (stdNormalPdf z + z * stdNormalCdf z) +
        γ / 2 * (p - pMinus) ^ 2 + δ / 2 * p ^ 2 := by
  unfold expectedCost; rfl

/-- For any random variable `ε ~ N(0, 1)`, the probabilistic expectation of `stageCost` equals
`expectedCost`. -/
theorem integral_stageCost_eq_expectedCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    (α β γ δ : ℝ) {σ : ℝ} (hσ : 0 < σ) (pMinus pBar p : ℝ) :
    (∫ ω, stageCost α β γ δ pMinus (pBar + σ * ε ω) p ∂P) =
      expectedCost α β γ δ σ pMinus pBar p := by
  let z : ℝ := (p - pBar) / σ
  have hcomp : (fun ω ↦ stageCost α β γ δ pMinus (pBar + σ * ε ω) p) =
      (fun x : ℝ ↦ stageCost α β γ δ pMinus (pBar + σ * x) p) ∘ ε := rfl
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ stageCost α β γ δ pMinus (pBar + σ * x) p) (gaussianReal 0 1) := by
    unfold stageCost competitionCost fidelityCost reputationCost absolutePriceCost
    fun_prop
  rw [hcomp, hε.integral_comp hmeas]
  have h1 : ∀ x : ℝ, max (pBar + σ * x - p) 0 = σ * max (x - z) 0 := by
    intro x
    have hlin : pBar + σ * x - p = σ * (x - z) := by
      simp only [z]; field_simp [hσ.ne']; ring
    rw [hlin, mul_max_of_nonneg _ _ hσ.le, mul_zero]
  have h2 : ∀ x : ℝ, max (p - (pBar + σ * x)) 0 = σ * max (z - x) 0 := by
    intro x
    have hlin : p - (pBar + σ * x) = σ * (z - x) := by
      simp only [z]; field_simp [hσ.ne']; ring
    rw [hlin, mul_max_of_nonneg _ _ hσ.le, mul_zero]
  have hintegrand : (fun x : ℝ ↦ stageCost α β γ δ pMinus (pBar + σ * x) p) =
      fun x : ℝ ↦ (α * σ) * max (x - z) 0 + (β * σ) * max (z - x) 0 +
        (γ / 2 * (p - pMinus) ^ 2 + δ / 2 * p ^ 2) := by
    ext x
    simp only [stageCost, competitionCost, fidelityCost, reputationCost, absolutePriceCost, h1, h2]
    ring
  rw [hintegrand]
  have hint_sub := integrable_max_sub_gaussianReal z
  have hint_rsub : Integrable (fun x : ℝ ↦ max (z - x) 0) (gaussianReal 0 1) := by
    have hdecomp : (fun x : ℝ ↦ max (z - x) 0) = fun x ↦ max (x - z) 0 + (z - x) := by
      ext x
      rcases le_total x z with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), zero_add]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        ring
    rw [hdecomp]
    exact hint_sub.add ((integrable_const z).sub integrable_id_gaussianReal)
  rw [integral_add (f := fun x ↦ α * σ * max (x - z) 0 + β * σ * max (z - x) 0)
      (g := fun _ ↦ γ / 2 * (p - pMinus) ^ 2 + δ / 2 * p ^ 2)
      ((hint_sub.const_mul _).add (hint_rsub.const_mul _)) (integrable_const _),
    integral_add (hint_sub.const_mul _) (hint_rsub.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_max_sub_gaussianReal, integral_sub_max_gaussianReal]
  simp only [expectedCost_def, z]
  ring

/-! ### Derivatives, strict convexity, coercivity, and unique minimizer -/

/-- First derivative `φ'_{γ,δ}(p)` of the expected stage cost (`eq:varphiprimo`). -/
noncomputable def expectedCostDeriv (α β γ δ σ pMinus pBar p : ℝ) : ℝ :=
  -α * (1 - stdNormalCdf ((p - pBar) / σ)) + β * stdNormalCdf ((p - pBar) / σ) +
    γ * (p - pMinus) + δ * p

/-- Second derivative `φ''_{γ,δ}(p)` of the expected stage cost (`eq:varphisecondo`). -/
noncomputable def expectedCostSecondDeriv (α β γ δ σ pBar p : ℝ) : ℝ :=
  α / σ * stdNormalPdf ((p - pBar) / σ) + β / σ * stdNormalPdf ((p - pBar) / σ) + γ + δ

theorem expectedCostDeriv_def (α β γ δ σ pMinus pBar p : ℝ) :
    expectedCostDeriv α β γ δ σ pMinus pBar p =
      -α * (1 - stdNormalCdf ((p - pBar) / σ)) + β * stdNormalCdf ((p - pBar) / σ) +
        γ * (p - pMinus) + δ * p := by
  unfold expectedCostDeriv; rfl

theorem expectedCostSecondDeriv_def (α β γ δ σ pBar p : ℝ) :
    expectedCostSecondDeriv α β γ δ σ pBar p =
      α / σ * stdNormalPdf ((p - pBar) / σ) + β / σ * stdNormalPdf ((p - pBar) / σ) +
        γ + δ := by
  unfold expectedCostSecondDeriv; rfl

private lemma hasDerivAt_tailUpper (z : ℝ) :
    HasDerivAt (fun t ↦ stdNormalPdf t - t * (1 - stdNormalCdf t)) (-(1 - stdNormalCdf z)) z := by
  have h1 := hasDerivAt_stdNormalPdf z
  have h2 := (hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_stdNormalCdf z))
  convert h1.sub h2 using 1
  · ext t; simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
  · simp only [id_eq, Pi.sub_apply]; ring

private lemma hasDerivAt_tailLower (z : ℝ) :
    HasDerivAt (fun t ↦ stdNormalPdf t + t * stdNormalCdf t) (stdNormalCdf z) z := by
  have h1 := hasDerivAt_stdNormalPdf z
  have h2 := (hasDerivAt_id z).mul (hasDerivAt_stdNormalCdf z)
  convert h1.add h2 using 1
  · ext t; simp only [id_eq, Pi.add_apply, Pi.mul_apply]
  · simp only [id_eq]; ring

/-- Proposition `prop:phigammadelta` (first derivative): `φ_{γ,δ}` is differentiable on `ℝ` with
derivative `expectedCostDeriv`. -/
theorem hasDerivAt_expectedCost (α β γ δ : ℝ) {σ : ℝ} (hσ : 0 < σ) (pMinus pBar p : ℝ) :
    HasDerivAt (expectedCost α β γ δ σ pMinus pBar)
      (expectedCostDeriv α β γ δ σ pMinus pBar p) p := by
  have hfn : expectedCost α β γ δ σ pMinus pBar = fun q ↦
      α * σ * (stdNormalPdf ((q - pBar) / σ) -
          (q - pBar) / σ * (1 - stdNormalCdf ((q - pBar) / σ))) +
        β * σ * (stdNormalPdf ((q - pBar) / σ) +
          (q - pBar) / σ * stdNormalCdf ((q - pBar) / σ)) +
        γ / 2 * (q - pMinus) ^ 2 + δ / 2 * q ^ 2 :=
    funext fun q ↦ expectedCost_def α β γ δ σ pMinus pBar q
  rw [hfn]
  have hz : HasDerivAt (fun q ↦ (q - pBar) / σ) (1 / σ) p := by
    simpa using ((hasDerivAt_id p).sub_const pBar).div_const σ
  have h1 := ((hasDerivAt_tailUpper ((p - pBar) / σ)).comp p hz).const_mul (α * σ)
  have h2 := ((hasDerivAt_tailLower ((p - pBar) / σ)).comp p hz).const_mul (β * σ)
  have h3 := (((hasDerivAt_id p).sub_const pMinus).pow 2).const_mul (γ / 2)
  have h4 := ((hasDerivAt_id p).pow 2).const_mul (δ / 2)
  convert ((h1.add h2).add h3).add h4 using 1
  · ext q; simp only [Function.comp_apply, Pi.add_apply, Pi.pow_apply, id_eq]
  · simp only [expectedCostDeriv_def, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hσ.ne']

/-- Proposition `prop:phigammadelta` (second derivative): `φ'_{γ,δ}` is differentiable on `ℝ` with
derivative `expectedCostSecondDeriv`. -/
theorem hasDerivAt_expectedCostDeriv (α β γ δ : ℝ) {σ : ℝ} (hσ : 0 < σ) (pMinus pBar p : ℝ) :
    HasDerivAt (expectedCostDeriv α β γ δ σ pMinus pBar)
      (expectedCostSecondDeriv α β γ δ σ pBar p) p := by
  have hfn : expectedCostDeriv α β γ δ σ pMinus pBar = fun q ↦
      -α * (1 - stdNormalCdf ((q - pBar) / σ)) + β * stdNormalCdf ((q - pBar) / σ) +
        γ * (q - pMinus) + δ * q :=
    funext fun q ↦ expectedCostDeriv_def α β γ δ σ pMinus pBar q
  rw [hfn]
  have hz : HasDerivAt (fun q ↦ (q - pBar) / σ) (1 / σ) p := by
    simpa using ((hasDerivAt_id p).sub_const pBar).div_const σ
  have hN := (hasDerivAt_stdNormalCdf ((p - pBar) / σ)).comp p hz
  have h1 : HasDerivAt (fun q ↦ -α * (1 - stdNormalCdf ((q - pBar) / σ)))
      (-α * (0 - stdNormalPdf ((p - pBar) / σ) * (1 / σ))) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub hN).const_mul (-α)
  have h2 : HasDerivAt (fun q ↦ β * stdNormalCdf ((q - pBar) / σ))
      (β * (stdNormalPdf ((p - pBar) / σ) * (1 / σ))) p :=
    hN.const_mul β
  have h3 : HasDerivAt (fun q ↦ γ * (q - pMinus)) (γ * 1) p :=
    ((hasDerivAt_id p).sub_const pMinus).const_mul γ
  have h4 : HasDerivAt (fun q ↦ δ * q) (δ * 1) p :=
    (hasDerivAt_id p).const_mul δ
  convert ((h1.add h2).add h3).add h4 using 1
  simp only [expectedCostSecondDeriv_def]
  field_simp [hσ.ne']
  ring

lemma expectedCostSecondDeriv_pos {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (pBar p : ℝ) :
    0 < expectedCostSecondDeriv α β γ δ σ pBar p := by
  simp only [expectedCostSecondDeriv_def]
  have h1 : 0 < α / σ * stdNormalPdf ((p - pBar) / σ) :=
    mul_pos (div_pos hα hσ) (stdNormalPdf_pos _)
  have h2 : 0 < β / σ * stdNormalPdf ((p - pBar) / σ) :=
    mul_pos (div_pos hβ hσ) (stdNormalPdf_pos _)
  linarith

/-- `φ'_{γ,δ}` is strictly increasing on `ℝ` whenever `α, β, σ > 0` and `γ, δ ≥ 0`. -/
theorem strictMono_expectedCostDeriv {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    StrictMono (expectedCostDeriv α β γ δ σ pMinus pBar) :=
  strictMono_of_deriv_pos fun p ↦ by
    rw [(hasDerivAt_expectedCostDeriv α β γ δ hσ pMinus pBar p).deriv]
    exact expectedCostSecondDeriv_pos hα hβ hγ hδ hσ pBar p

/-- Proposition `prop:phigammadelta` (strict convexity): `φ_{γ,δ}` is strictly convex on `ℝ`. -/
theorem strictConvexOn_expectedCost {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    StrictConvexOn ℝ univ (expectedCost α β γ δ σ pMinus pBar) := by
  have hcont : Continuous (expectedCost α β γ δ σ pMinus pBar) :=
    continuous_iff_continuousAt.mpr fun p ↦
      (hasDerivAt_expectedCost α β γ δ hσ pMinus pBar p).continuousAt
  have hderiv : deriv (expectedCost α β γ δ σ pMinus pBar) =
      expectedCostDeriv α β γ δ σ pMinus pBar :=
    funext fun p ↦ (hasDerivAt_expectedCost α β γ δ hσ pMinus pBar p).deriv
  have hmonoOn : StrictMonoOn (deriv (expectedCost α β γ δ σ pMinus pBar)) (interior univ) := by
    rw [hderiv]
    exact (strictMono_expectedCostDeriv hα hβ hγ hδ hσ pMinus pBar).strictMonoOn _
  exact hmonoOn.strictConvexOn_of_deriv convex_univ hcont.continuousOn

/-- Coercivity of `φ_{γ,δ}`: `lim_{|p| → ∞} φ_{γ,δ}(p) = +∞`. -/
theorem tendsto_expectedCost_cocompact {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    Tendsto (expectedCost α β γ δ σ pMinus pBar) (cocompact ℝ) atTop := by
  have hlower : ∀ p : ℝ,
      min α β * |p - pBar| ≤ expectedCost α β γ δ σ pMinus pBar p := by
    intro p
    let z := (p - pBar) / σ
    have hpdf : 0 ≤ stdNormalPdf z := stdNormalPdf_nonneg z
    have hcdf0 : 0 ≤ stdNormalCdf z := by
      rw [stdNormalCdf_def]; exact cdf_nonneg (gaussianReal 0 1) z
    have hcdf1 : 0 ≤ 1 - stdNormalCdf z := by
      rw [stdNormalCdf_def]; exact sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) z)
    have htail1 : 0 ≤ stdNormalPdf z - z * (1 - stdNormalCdf z) := by
      have heq := integral_max_sub_gaussianReal z
      rw [← heq]
      exact integral_nonneg fun x ↦ le_max_right _ _
    have htail2 : 0 ≤ stdNormalPdf z + z * stdNormalCdf z := by
      have heq := integral_sub_max_gaussianReal z
      rw [← heq]
      exact integral_nonneg fun x ↦ le_max_right _ _
    have htail1_ge : -z ≤ stdNormalPdf z - z * (1 - stdNormalCdf z) := by linarith
    have htail2_ge : z ≤ stdNormalPdf z + z * stdNormalCdf z := by linarith
    have hquad1 : 0 ≤ γ / 2 * (p - pMinus) ^ 2 := by positivity
    have hquad2 : 0 ≤ δ / 2 * p ^ 2 := by positivity
    rcases le_total 0 (p - pBar) with hp | hp
    · rw [abs_of_nonneg hp]
      have hz_ge : p - pBar ≤ σ * (stdNormalPdf z + z * stdNormalCdf z) := by
        have hmul := mul_le_mul_of_nonneg_left htail2_ge hσ.le
        have hsz : σ * z = p - pBar := mul_div_cancel₀ _ hσ.ne'
        linarith
      have hmin_le : min α β ≤ β := min_le_right _ _
      calc
        min α β * (p - pBar) ≤ β * (p - pBar) := by gcongr
        _ ≤ β * (σ * (stdNormalPdf z + z * stdNormalCdf z)) := by gcongr
        _ ≤ expectedCost α β γ δ σ pMinus pBar p := by
          simp only [expectedCost_def, z]
          have h1 : 0 ≤ α * σ * (stdNormalPdf ((p - pBar) / σ) -
              (p - pBar) / σ * (1 - stdNormalCdf ((p - pBar) / σ))) := by
            have := mul_nonneg (mul_nonneg hα.le hσ.le) htail1
            simpa [z] using this
          linarith
    · rw [abs_of_nonpos hp]
      have hz_ge : -(p - pBar) ≤ σ * (stdNormalPdf z - z * (1 - stdNormalCdf z)) := by
        have hmul := mul_le_mul_of_nonneg_left htail1_ge hσ.le
        have hsz : σ * z = p - pBar := mul_div_cancel₀ _ hσ.ne'
        linarith
      have hmin_le : min α β ≤ α := min_le_left _ _
      have hneg_nonneg : 0 ≤ -(p - pBar) := neg_nonneg.mpr hp
      calc
        min α β * -(p - pBar) ≤ α * -(p - pBar) := by gcongr
        _ ≤ α * (σ * (stdNormalPdf z - z * (1 - stdNormalCdf z))) := by gcongr
        _ ≤ expectedCost α β γ δ σ pMinus pBar p := by
          simp only [expectedCost_def, z]
          have h2 : 0 ≤ β * σ * (stdNormalPdf ((p - pBar) / σ) +
              (p - pBar) / σ * stdNormalCdf ((p - pBar) / σ)) := by
            have := mul_nonneg (mul_nonneg hβ.le hσ.le) htail2
            simpa [z] using this
          linarith
  have hc : Tendsto (fun p : ℝ ↦ min α β * |p - pBar|) (cocompact ℝ) atTop := by
    have habs : Tendsto (fun p : ℝ ↦ |p - pBar|) (cocompact ℝ) atTop := by
      refine tendsto_atTop_mono (fun p ↦ ?_)
        (tendsto_norm_cocompact_atTop.atTop_add (tendsto_const_nhds (x := -|pBar|)))
      simpa [Real.norm_eq_abs, sub_eq_add_neg] using abs_sub_abs_le_abs_sub p pBar
    exact Tendsto.const_mul_atTop (lt_min hα hβ) habs
  exact tendsto_atTop_mono hlower hc

/-- `φ'_{γ,δ}` takes negative values for sufficiently small `p` whenever `α, σ > 0` and
`γ, δ ≥ 0`. -/
lemma exists_expectedCostDeriv_lt_zero {α β γ δ σ : ℝ} (hα : 0 < α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    ∃ a : ℝ, expectedCostDeriv α β γ δ σ pMinus pBar a < 0 := by
  have hz : Tendsto (fun p : ℝ ↦ (p - pBar) / σ) atBot atBot :=
    (tendsto_id.atBot_add (tendsto_const_nhds (x := -pBar))).atBot_div_const hσ
  have hN : Tendsto (fun p : ℝ ↦ stdNormalCdf ((p - pBar) / σ)) atBot (𝓝 0) :=
    tendsto_stdNormalCdf_atBot.comp hz
  have hlim0 : Tendsto (fun p : ℝ ↦ -α * (1 - stdNormalCdf ((p - pBar) / σ)) +
      β * stdNormalCdf ((p - pBar) / σ)) atBot (𝓝 (-α)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hN).const_mul (-α) |>.add (hN.const_mul β)
    simpa using h
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp
    (hlim0.eventually (gt_mem_nhds (by linarith : -α < -(α / 2))))
  let a := min a₀ (min pMinus 0)
  refine ⟨a, ?_⟩
  have ha1 : -α * (1 - stdNormalCdf ((a - pBar) / σ)) +
      β * stdNormalCdf ((a - pBar) / σ) < -(α / 2) :=
    ha₀ a (min_le_left _ _)
  have ha2 : a ≤ pMinus := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
  have hγa : γ * (a - pMinus) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ (sub_nonpos.mpr ha2)
  have hδa : δ * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ ha3
  simp only [expectedCostDeriv_def]
  linarith

/-- `φ'_{γ,δ}` takes positive values for sufficiently large `p` whenever `β, σ > 0` and
`γ, δ ≥ 0`. -/
lemma exists_expectedCostDeriv_gt_zero {α β γ δ σ : ℝ} (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    ∃ b : ℝ, 0 < expectedCostDeriv α β γ δ σ pMinus pBar b := by
  have hz : Tendsto (fun p : ℝ ↦ (p - pBar) / σ) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -pBar))).atTop_div_const hσ
  have hN : Tendsto (fun p : ℝ ↦ stdNormalCdf ((p - pBar) / σ)) atTop (𝓝 1) :=
    tendsto_stdNormalCdf_atTop.comp hz
  have hlim0 : Tendsto (fun p : ℝ ↦ -α * (1 - stdNormalCdf ((p - pBar) / σ)) +
      β * stdNormalCdf ((p - pBar) / σ)) atTop (𝓝 β) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hN).const_mul (-α) |>.add (hN.const_mul β)
    simpa using h
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    (hlim0.eventually (lt_mem_nhds (by linarith : β / 2 < β)))
  let b := max b₀ (max pMinus 0)
  refine ⟨b, ?_⟩
  have hb1 : β / 2 < -α * (1 - stdNormalCdf ((b - pBar) / σ)) +
      β * stdNormalCdf ((b - pBar) / σ) :=
    hb₀ b (le_max_left _ _)
  have hb2 : pMinus ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb3 : 0 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hγb : 0 ≤ γ * (b - pMinus) := mul_nonneg hγ (sub_nonneg.mpr hb2)
  have hδb : 0 ≤ δ * b := mul_nonneg hδ hb3
  simp only [expectedCostDeriv_def]
  linarith

/-- Corollary `cor:varphi` (root uniqueness): `φ'_{γ,δ}` has a unique root on `ℝ` whenever
`α, β, σ > 0` and `γ, δ ≥ 0`. -/
theorem existsUnique_expectedCostDeriv_eq_zero {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    ∃! p : ℝ, expectedCostDeriv α β γ δ σ pMinus pBar p = 0 := by
  have hmono := strictMono_expectedCostDeriv hα hβ hγ hδ hσ pMinus pBar
  have hcont : Continuous (expectedCostDeriv α β γ δ σ pMinus pBar) :=
    continuous_iff_continuousAt.mpr fun p ↦
      (hasDerivAt_expectedCostDeriv α β γ δ hσ pMinus pBar p).continuousAt
  obtain ⟨a, ha⟩ := exists_expectedCostDeriv_lt_zero hα hγ hδ hσ pMinus pBar
  obtain ⟨b, hb⟩ := exists_expectedCostDeriv_gt_zero hβ hγ hδ hσ pMinus pBar
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have := hmono hlt
    linarith
  have hmem : (0 : ℝ) ∈ Icc (expectedCostDeriv α β γ δ σ pMinus pBar a)
      (expectedCostDeriv α β γ δ σ pMinus pBar b) := ⟨ha.le, hb.le⟩
  obtain ⟨p, _, hp⟩ := intermediate_value_Icc hab hcont.continuousOn hmem
  exact ⟨p, hp, fun q hq ↦ hmono.injective (hq.trans hp.symm)⟩

/-- Corollary `cor:varphi` (first-order optimality): a price `p` is a global minimizer of
`φ_{γ,δ}` on `ℝ` if and only if `φ'_{γ,δ}(p) = 0`. -/
theorem isMinOn_expectedCost_iff_expectedCostDeriv_eq_zero {α β γ δ σ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar p : ℝ) :
    IsMinOn (expectedCost α β γ δ σ pMinus pBar) univ p ↔
      expectedCostDeriv α β γ δ σ pMinus pBar p = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (expectedCost α β γ δ σ pMinus pBar) p :=
      hmin.isLocalMin Filter.univ_mem
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_expectedCost α β γ δ hσ pMinus pBar p)
  · intro hzero
    have hmono := strictMono_expectedCostDeriv hα hβ hγ hδ hσ pMinus pBar
    have hderiv : deriv (expectedCost α β γ δ σ pMinus pBar) =
        expectedCostDeriv α β γ δ σ pMinus pBar :=
      funext fun q ↦ (hasDerivAt_expectedCost α β γ δ hσ pMinus pBar q).deriv
    have hdiff : Differentiable ℝ (expectedCost α β γ δ σ pMinus pBar) :=
      fun q ↦ (hasDerivAt_expectedCost α β γ δ hσ pMinus pBar q).differentiableAt
    have hanti : AntitoneOn (expectedCost α β γ δ σ pMinus pBar) (Iic p) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic p) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun q hq ↦ ?_
      rw [interior_Iic, mem_Iio] at hq
      rw [hderiv, ← hzero]
      exact (hmono hq).le
    have hmon : MonotoneOn (expectedCost α β γ δ σ pMinus pBar) (Ici p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici p) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun q hq ↦ ?_
      rw [interior_Ici, mem_Ioi] at hq
      rw [hderiv, ← hzero]
      exact (hmono hq).le
    rw [isMinOn_iff]
    intro q _
    rcases le_total q p with hqp | hpq
    · exact hanti hqp le_rfl hqp
    · exact hmon le_rfl hpq hpq

/-- Corollary `cor:varphi` (existence and uniqueness of minimizer): `φ_{γ,δ}` has a unique
global minimizer on `ℝ`. -/
theorem existsUnique_isMinOn_expectedCost {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    ∃! p : ℝ, IsMinOn (expectedCost α β γ δ σ pMinus pBar) univ p := by
  simp_rw [isMinOn_expectedCost_iff_expectedCostDeriv_eq_zero hα hβ hγ hδ hσ pMinus pBar]
  exact existsUnique_expectedCostDeriv_eq_zero hα hβ hγ hδ hσ pMinus pBar

/-- Unique optimal next-day price `p_i⁺ = argmin_{p ∈ ℝ} φ_{γ,δ}(p)` (`eq:minimization`), defined as
the unique root of `expectedCostDeriv` when `α, β, σ > 0` and `γ, δ ≥ 0` (and `0` outside the
domain). -/
noncomputable def bestReply (α β γ δ σ pMinus pBar : ℝ) : ℝ :=
  if h : 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ 0 < σ then
    (existsUnique_expectedCostDeriv_eq_zero
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 pMinus pBar).choose
  else 0

/-- First-order optimality condition `φ'_{γ,δ}(p_i⁺) = 0` for `bestReply`. -/
theorem expectedCostDeriv_bestReply {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    expectedCostDeriv α β γ δ σ pMinus pBar (bestReply α β γ δ σ pMinus pBar) = 0 := by
  have h : 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ 0 < σ := ⟨hα, hβ, hγ, hδ, hσ⟩
  simp only [bestReply, h]
  exact (existsUnique_expectedCostDeriv_eq_zero hα hβ hγ hδ hσ pMinus pBar).choose_spec.1

/-- `bestReply` is a global minimizer of `expectedCost` on `ℝ`. -/
theorem isMinOn_expectedCost_bestReply {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar : ℝ) :
    IsMinOn (expectedCost α β γ δ σ pMinus pBar) univ (bestReply α β γ δ σ pMinus pBar) :=
  (isMinOn_expectedCost_iff_expectedCostDeriv_eq_zero hα hβ hγ hδ hσ pMinus pBar _).mpr
    (expectedCostDeriv_bestReply hα hβ hγ hδ hσ pMinus pBar)

/-- Characterization of `bestReply` by the first-order condition `φ'_{γ,δ}(p) = 0`. -/
theorem bestReply_eq_iff {α β γ δ σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσ : 0 < σ) (pMinus pBar p : ℝ) :
    bestReply α β γ δ σ pMinus pBar = p ↔ expectedCostDeriv α β γ δ σ pMinus pBar p = 0 := by
  constructor
  · rintro rfl
    exact expectedCostDeriv_bestReply hα hβ hγ hδ hσ pMinus pBar
  · intro hp
    exact (existsUnique_expectedCostDeriv_eq_zero hα hβ hγ hδ hσ pMinus pBar).unique
      (expectedCostDeriv_bestReply hα hβ hγ hδ hσ pMinus pBar) hp

/-- Remark `rmrk:calculation`: for fixed `(p̄, p_i⁻)` and `α, β, σ > 0`, the unique minimizer
`bestReply α β γ δ σ pMinus pBar` converges as `(γ, δ) → (0, 0)` (with `γ, δ ≥ 0`) to the
unregularized minimizer `bestReply α β 0 0 σ pMinus pBar`. -/
theorem tendsto_bestReply_zero {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 < σ)
    (pMinus pBar : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ bestReply α β q.1 q.2 σ pMinus pBar)
      (𝓝[(Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ))] (0, 0))
      (𝓝 (bestReply α β 0 0 σ pMinus pBar)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set p₀ := bestReply α β 0 0 σ pMinus pBar
  have h0 := expectedCostDeriv_bestReply hα hβ le_rfl le_rfl hσ pMinus pBar
  have hmono0 := strictMono_expectedCostDeriv hα hβ le_rfl le_rfl hσ pMinus pBar
  have hlt : expectedCostDeriv α β 0 0 σ pMinus pBar (p₀ - ε / 2) < 0 :=
    calc
      expectedCostDeriv α β 0 0 σ pMinus pBar (p₀ - ε / 2) <
          expectedCostDeriv α β 0 0 σ pMinus pBar p₀ := hmono0 (show p₀ - ε / 2 < p₀ by linarith)
      _ = 0 := h0
  have hgt : 0 < expectedCostDeriv α β 0 0 σ pMinus pBar (p₀ + ε / 2) :=
    calc
      0 = expectedCostDeriv α β 0 0 σ pMinus pBar p₀ := h0.symm
      _ < expectedCostDeriv α β 0 0 σ pMinus pBar (p₀ + ε / 2) :=
        hmono0 (show p₀ < p₀ + ε / 2 by linarith)
  have hcont_l : Continuous (fun q : ℝ × ℝ ↦
      expectedCostDeriv α β q.1 q.2 σ pMinus pBar (p₀ - ε / 2)) := by
    simp_rw [expectedCostDeriv_def]; fun_prop
  have hcont_r : Continuous (fun q : ℝ × ℝ ↦
      expectedCostDeriv α β q.1 q.2 σ pMinus pBar (p₀ + ε / 2)) := by
    simp_rw [expectedCostDeriv_def]; fun_prop
  have hev_l : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      expectedCostDeriv α β q.1 q.2 σ pMinus pBar (p₀ - ε / 2) < 0 :=
    hcont_l.continuousAt.eventually (gt_mem_nhds hlt)
  have hev_r : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      0 < expectedCostDeriv α β q.1 q.2 σ pMinus pBar (p₀ + ε / 2) :=
    hcont_r.continuousAt.eventually (lt_mem_nhds hgt)
  filter_upwards [nhdsWithin_le_nhds hev_l, nhdsWithin_le_nhds hev_r, self_mem_nhdsWithin]
    with q hql hqr hqmem
  rcases hqmem with ⟨hγ, hδ⟩
  change 0 ≤ q.1 at hγ
  change 0 ≤ q.2 at hδ
  have hmono := strictMono_expectedCostDeriv hα hβ hγ hδ hσ pMinus pBar
  have hq0 := expectedCostDeriv_bestReply hα hβ hγ hδ hσ pMinus pBar
  have hlower : p₀ - ε / 2 < bestReply α β q.1 q.2 σ pMinus pBar := by
    by_contra hle
    push Not at hle
    have := hmono.monotone hle
    linarith
  have hupper : bestReply α β q.1 q.2 σ pMinus pBar < p₀ + ε / 2 := by
    by_contra hle
    push Not at hle
    have := hmono.monotone hle
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2605_24241
