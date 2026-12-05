module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Variance

/-!
# Exact Integral Identities for Traveling Pulses (`arXiv:2609.30515v1`)

Defines the population-weighted average, covariance, and variance functionals over an infected
traveling pulse `i_e` with total prevalence `I_e`, and proves the three exact moment identities
for the moving-frame growth rate `g₁`: vanishing mean growth rate, the Price equation counterpart
relating wave speed to growth-position covariance, and Fisher's fundamental theorem counterpart
together with its time-dependent balance identity and leading-order Gaussian check.

## Main declarations

* `Papers.arxiv_2609_30515.pulseAvg`, `pulseCov`, `pulseVar`:
  Population-weighted average, covariance, and variance over `i_e`.
* `Papers.arxiv_2609_30515.pulseAvg_g1_eq_zero`:
  Exact vanishing mean growth rate identity `⟨g₁⟩ = 0`.
* `Papers.arxiv_2609_30515.pulseAvg_g1_mul_id_eq`, `pulseCov_g1_id_eq`:
  Price equation counterpart `cov[g₁, u] = c`.
* `Papers.arxiv_2609_30515.pulseVar_g1_add_eq`:
  Fisher's fundamental theorem counterpart `var[g₁] + ε² ⟨g₁''⟩ = c ⟨g₁'⟩`.
* `Papers.arxiv_2609_30515.fisherBalance`, `fisherBalance_of_hasDerivAt`:
  Time-dependent moving-frame Fisher balance identity.
* `Papers.arxiv_2609_30515.pulseCov_infectedAsy_linear`, `pulseVar_infectedAsy_linear`:
  Leading-order Gaussian covariance and variance check for `infectedAsy`.

## Source correspondence

Results correspond to `arxiv-submission-01.tex` (§2.3, `arXiv:2609.30515v1`).
-/

namespace Papers.arxiv_2609_30515

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Population-Weighted Averages, Covariance, and Variance -/

/-- Population-weighted average `⟨f⟩ = I_e⁻¹ ∫ f(u) i_e(u) du` over the infected profile. -/
noncomputable def pulseAvg (i_e : ℝ → ℝ) (I_e : ℝ) (f : ℝ → ℝ) : ℝ :=
  I_e⁻¹ * ∫ u, f u * i_e u

/-- Unfolding formula for `pulseAvg`. -/
theorem pulseAvg_def :
    pulseAvg = fun i_e I_e f ↦ I_e⁻¹ * ∫ u, f u * i_e u := by
  rfl

/-- Pointwise evaluation formula for `pulseAvg`. -/
@[simp]
theorem pulseAvg_apply (i_e : ℝ → ℝ) (I_e : ℝ) (f : ℝ → ℝ) :
    pulseAvg i_e I_e f = I_e⁻¹ * ∫ u, f u * i_e u := by
  rfl

/-- Population-weighted covariance `cov[f, g] = ⟨(f - ⟨f⟩)(g - ⟨g⟩)⟩`. -/
noncomputable def pulseCov (i_e : ℝ → ℝ) (I_e : ℝ) (f g : ℝ → ℝ) : ℝ :=
  pulseAvg i_e I_e (fun u ↦ (f u - pulseAvg i_e I_e f) * (g u - pulseAvg i_e I_e g))

/-- Unfolding formula for `pulseCov`. -/
theorem pulseCov_def :
    pulseCov = fun i_e I_e f g ↦
      pulseAvg i_e I_e (fun u ↦ (f u - pulseAvg i_e I_e f) * (g u - pulseAvg i_e I_e g)) := by
  rfl

/-- Pointwise evaluation formula for `pulseCov`. -/
theorem pulseCov_apply (i_e : ℝ → ℝ) (I_e : ℝ) (f g : ℝ → ℝ) :
    pulseCov i_e I_e f g =
      pulseAvg i_e I_e (fun u ↦ (f u - pulseAvg i_e I_e f) * (g u - pulseAvg i_e I_e g)) := by
  rfl

/-- Population-weighted variance `var[f] = cov[f, f]`. -/
noncomputable def pulseVar (i_e : ℝ → ℝ) (I_e : ℝ) (f : ℝ → ℝ) : ℝ :=
  pulseCov i_e I_e f f

/-- Unfolding formula for `pulseVar`. -/
theorem pulseVar_def :
    pulseVar = fun i_e I_e f ↦ pulseCov i_e I_e f f := by
  rfl

/-- Pointwise evaluation formula for `pulseVar`. -/
@[simp]
theorem pulseVar_apply (i_e : ℝ → ℝ) (I_e : ℝ) (f : ℝ → ℝ) :
    pulseVar i_e I_e f = pulseCov i_e I_e f f := by
  rfl

/-- Constant functions have `pulseAvg` equal to the constant when `∫ i_e = I_e ≠ 0`. -/
theorem pulseAvg_const {i_e : ℝ → ℝ} {I_e : ℝ} (hI_eq : ∫ u, i_e u = I_e)
    (hI_ne : I_e ≠ 0) (c : ℝ) :
    pulseAvg i_e I_e (fun _ ↦ c) = c := by
  rw [pulseAvg_apply, integral_const_mul, hI_eq]
  field_simp

/-- The unit constant function has `pulseAvg` equal to `1` when `∫ i_e = I_e ≠ 0`. -/
theorem pulseAvg_one {i_e : ℝ → ℝ} {I_e : ℝ} (hI_eq : ∫ u, i_e u = I_e) (hI_ne : I_e ≠ 0) :
    pulseAvg i_e I_e (fun _ ↦ 1) = 1 :=
  pulseAvg_const hI_eq hI_ne 1

/-- Additivity of `pulseAvg`. -/
theorem pulseAvg_add {i_e : ℝ → ℝ} {I_e : ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun u ↦ f u * i_e u)) (hg : Integrable (fun u ↦ g u * i_e u)) :
    pulseAvg i_e I_e (fun u ↦ f u + g u) = pulseAvg i_e I_e f + pulseAvg i_e I_e g := by
  simp only [pulseAvg_apply, add_mul]
  rw [integral_add hf hg, mul_add]

/-- Subtractivity of `pulseAvg`. -/
theorem pulseAvg_sub {i_e : ℝ → ℝ} {I_e : ℝ} {f g : ℝ → ℝ}
    (hf : Integrable (fun u ↦ f u * i_e u)) (hg : Integrable (fun u ↦ g u * i_e u)) :
    pulseAvg i_e I_e (fun u ↦ f u - g u) = pulseAvg i_e I_e f - pulseAvg i_e I_e g := by
  simp only [pulseAvg_apply, sub_mul]
  rw [integral_sub hf hg, mul_sub]

/-- Left scalar homogeneity of `pulseAvg`. -/
theorem pulseAvg_const_mul (i_e : ℝ → ℝ) (I_e c : ℝ) (f : ℝ → ℝ) :
    pulseAvg i_e I_e (fun u ↦ c * f u) = c * pulseAvg i_e I_e f := by
  simp only [pulseAvg_apply, mul_assoc]
  rw [integral_const_mul]
  ring

/-- Right scalar homogeneity of `pulseAvg`. -/
theorem pulseAvg_mul_const (i_e : ℝ → ℝ) (I_e c : ℝ) (f : ℝ → ℝ) :
    pulseAvg i_e I_e (fun u ↦ f u * c) = pulseAvg i_e I_e f * c := by
  simpa only [mul_comm _ c] using
    (pulseAvg_const_mul i_e I_e c f).trans (mul_comm c (pulseAvg i_e I_e f))

/-- Negation under `pulseAvg`. -/
theorem pulseAvg_neg (i_e : ℝ → ℝ) (I_e : ℝ) (f : ℝ → ℝ) :
    pulseAvg i_e I_e (fun u ↦ -f u) = -pulseAvg i_e I_e f := by
  simp only [pulseAvg_apply, neg_mul, integral_neg, mul_neg]

/-- Translation invariance of `pulseAvg`. -/
theorem pulseAvg_translate (i_e : ℝ → ℝ) (I_e a : ℝ) (f : ℝ → ℝ) :
    pulseAvg (fun x ↦ i_e (x - a)) I_e (fun x ↦ f (x - a)) = pulseAvg i_e I_e f := by
  simp only [pulseAvg_apply]
  rw [integral_sub_right_eq_self (fun u ↦ f u * i_e u) a]

/-- Symmetry of `pulseCov`. -/
theorem pulseCov_symm (i_e : ℝ → ℝ) (I_e : ℝ) (f g : ℝ → ℝ) :
    pulseCov i_e I_e f g = pulseCov i_e I_e g f := by
  simp only [pulseCov_apply, mul_comm]

/-- Translation invariance of `pulseCov`. -/
theorem pulseCov_translate (i_e : ℝ → ℝ) (I_e a : ℝ) (f g : ℝ → ℝ) :
    pulseCov (fun x ↦ i_e (x - a)) I_e (fun x ↦ f (x - a)) (fun x ↦ g (x - a)) =
      pulseCov i_e I_e f g := by
  simp only [pulseCov_apply, pulseAvg_translate]
  exact pulseAvg_translate i_e I_e a
    (fun u ↦ (f u - pulseAvg i_e I_e f) * (g u - pulseAvg i_e I_e g))

/-- Translation invariance of `pulseVar`. -/
theorem pulseVar_translate (i_e : ℝ → ℝ) (I_e a : ℝ) (f : ℝ → ℝ) :
    pulseVar (fun x ↦ i_e (x - a)) I_e (fun x ↦ f (x - a)) = pulseVar i_e I_e f := by
  simp only [pulseVar_apply, pulseCov_translate]

/-- Expression of `pulseVar` as a centered second moment. -/
theorem pulseVar_eq_pulseAvg_sq (i_e : ℝ → ℝ) (I_e : ℝ) (f : ℝ → ℝ) :
    pulseVar i_e I_e f = pulseAvg i_e I_e (fun u ↦ (f u - pulseAvg i_e I_e f) ^ 2) := by
  simp only [pulseVar_apply, pulseCov_apply, sq]

/-- Nonnegativity of `pulseVar` for a nonnegative profile `i_e` and `0 ≤ I_e`. -/
theorem pulseVar_nonneg {i_e : ℝ → ℝ} {I_e : ℝ} (hI : 0 ≤ I_e) (hi : ∀ u, 0 ≤ i_e u)
    (f : ℝ → ℝ) :
    0 ≤ pulseVar i_e I_e f := by
  rw [pulseVar_eq_pulseAvg_sq, pulseAvg_apply]
  refine mul_nonneg (inv_nonneg.mpr hI) (integral_nonneg fun u ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hi u)

/-- Expansion `cov[f, g] = ⟨f g⟩ - ⟨f⟩ ⟨g⟩` when `∫ i_e = I_e ≠ 0`. -/
theorem pulseCov_eq_sub {i_e : ℝ → ℝ} {I_e : ℝ} {f g : ℝ → ℝ}
    (hI_eq : ∫ u, i_e u = I_e) (hI_ne : I_e ≠ 0) (hi : Integrable i_e)
    (hf : Integrable (fun u ↦ f u * i_e u)) (hg : Integrable (fun u ↦ g u * i_e u))
    (hfg : Integrable (fun u ↦ f u * g u * i_e u)) :
    pulseCov i_e I_e f g =
      pulseAvg i_e I_e (fun u ↦ f u * g u) - pulseAvg i_e I_e f * pulseAvg i_e I_e g := by
  set μf := pulseAvg i_e I_e f
  set μg := pulseAvg i_e I_e g
  have h1 : Integrable (fun u ↦ f u * g u * i_e u - μg * (f u * i_e u)) :=
    hfg.sub (hf.const_mul μg)
  have h2 : Integrable (fun u ↦ μf * (g u * i_e u) - μf * μg * i_e u) :=
    (hg.const_mul μf).sub (hi.const_mul (μf * μg))
  have hexp : (fun u ↦ (f u - μf) * (g u - μg) * i_e u) =
      fun u ↦ (f u * g u * i_e u - μg * (f u * i_e u)) -
        (μf * (g u * i_e u) - μf * μg * i_e u) := by
    ext u; ring
  rw [pulseCov_apply, pulseAvg_apply, hexp, integral_sub h1 h2,
    integral_sub hfg (hf.const_mul μg), integral_sub (hg.const_mul μf) (hi.const_mul (μf * μg)),
    integral_const_mul, integral_const_mul, integral_const_mul, hI_eq]
  have hf_int : ∫ u, f u * i_e u = μf * I_e := by
    simp only [μf, pulseAvg_apply]; field_simp
  have hg_int : ∫ u, g u * i_e u = μg * I_e := by
    simp only [μg, pulseAvg_apply]; field_simp
  rw [hf_int, hg_int, pulseAvg_apply]
  field_simp
  ring

/-- Expansion `var[f] = ⟨f²⟩ - ⟨f⟩²` when `∫ i_e = I_e ≠ 0`. -/
theorem pulseVar_eq_sub {i_e : ℝ → ℝ} {I_e : ℝ} {f : ℝ → ℝ}
    (hI_eq : ∫ u, i_e u = I_e) (hI_ne : I_e ≠ 0) (hi : Integrable i_e)
    (hf : Integrable (fun u ↦ f u * i_e u))
    (hfsq : Integrable (fun u ↦ f u ^ 2 * i_e u)) :
    pulseVar i_e I_e f =
      pulseAvg i_e I_e (fun u ↦ f u ^ 2) - pulseAvg i_e I_e f ^ 2 := by
  have hfg : Integrable (fun u ↦ f u * f u * i_e u) := by
    simpa only [sq] using hfsq
  have hcov := pulseCov_eq_sub hI_eq hI_ne hi hf hf hfg
  simpa only [pulseVar_apply, sq] using hcov

/-- Simplified covariance formula `cov[f, g] = ⟨f g⟩` when `⟨f⟩ = 0`. -/
theorem pulseCov_eq_pulseAvg_mul_of_mean_zero {i_e : ℝ → ℝ} {I_e : ℝ} {f g : ℝ → ℝ}
    (hmean : pulseAvg i_e I_e f = 0) (hfg : Integrable (fun u ↦ f u * g u * i_e u))
    (hf : Integrable (fun u ↦ f u * i_e u)) :
    pulseCov i_e I_e f g = pulseAvg i_e I_e (fun u ↦ f u * g u) := by
  by_cases hI : I_e = 0
  · simp only [pulseCov_apply, pulseAvg_apply, hI, inv_zero, zero_mul]
  · set μg := pulseAvg i_e I_e g
    have hf_int : ∫ u, f u * i_e u = 0 := by
      simp only [pulseAvg_apply] at hmean
      exact (mul_eq_zero.mp hmean).resolve_left (inv_ne_zero hI)
    have hexp : (fun u ↦ (f u - pulseAvg i_e I_e f) * (g u - μg) * i_e u) =
        fun u ↦ f u * g u * i_e u - μg * (f u * i_e u) := by
      ext u; rw [hmean]; ring
    rw [pulseCov_apply, pulseAvg_apply, hexp, integral_sub hfg (hf.const_mul μg),
      integral_const_mul, hf_int, mul_zero, sub_zero, pulseAvg_apply]

/-- Simplified variance formula `var[f] = ⟨f²⟩` when `⟨f⟩ = 0`. -/
theorem pulseVar_eq_pulseAvg_sq_of_mean_zero {i_e : ℝ → ℝ} {I_e : ℝ} {f : ℝ → ℝ}
    (hmean : pulseAvg i_e I_e f = 0) :
    pulseVar i_e I_e f = pulseAvg i_e I_e (fun u ↦ f u ^ 2) := by
  simp only [pulseVar_eq_pulseAvg_sq, hmean, sub_zero]

/-! ### Exact Mean Identity -/

private theorem integral_three_add {f g h : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ u, (f u + g u + h u)) = (∫ u, f u) + (∫ u, g u) + ∫ u, h u := by
  have h12 := integral_add hf hg
  have h123 := integral_add (hf.add hg) hh
  dsimp only [Pi.add_apply] at h12 h123
  rw [h123, h12]

private theorem integrable_of_integral_ne_zero {f : ℝ → ℝ} {I : ℝ}
    (hI_eq : I = ∫ u, f u) (hI_ne : I ≠ 0) : Integrable f := by
  by_contra hnot
  apply hI_ne
  rw [hI_eq, integral_undef hnot]

/-- Exact vanishing of `∫ g₁(u) i_e(u) du` from decay of `i_e` and `i_e'` at `±∞`. -/
theorem integral_g1_mul_eq_zero_of_tendsto (ε c : ℝ) (i_e i_e' i_e'' g₁ : ℝ → ℝ)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ g₁ u * i_e u))
    (hi_bot : Tendsto i_e atBot (𝓝 0)) (hi_top : Tendsto i_e atTop (𝓝 0))
    (hi'_bot : Tendsto i_e' atBot (𝓝 0)) (hi'_top : Tendsto i_e' atTop (𝓝 0)) :
    ∫ u, g₁ u * i_e u = 0 := by
  have hi'_int : ∫ u, i_e' u = 0 := by
    simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto hi_d1 hint_i' hi_bot hi_top
  have hi''_int : ∫ u, i_e'' u = 0 := by
    simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto hi_d2 hint_i'' hi'_bot hi'_top
  have hsum : ∫ u, (ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u) = 0 := by
    simp_rw [h_ode]
    simp
  rw [integral_three_add (hint_i''.const_mul (ε ^ 2)) (hint_i'.const_mul c) hint_g1,
    integral_const_mul, integral_const_mul, hi''_int, hi'_int, mul_zero, mul_zero,
    add_zero, zero_add] at hsum
  exact hsum

/-- Exact mean growth-rate identity `⟨g₁⟩ = 0` under boundary decay of `i_e` and `i_e'`. -/
theorem pulseAvg_g1_eq_zero_of_tendsto (ε c I_e : ℝ) (i_e i_e' i_e'' g₁ : ℝ → ℝ)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ g₁ u * i_e u))
    (hi_bot : Tendsto i_e atBot (𝓝 0)) (hi_top : Tendsto i_e atTop (𝓝 0))
    (hi'_bot : Tendsto i_e' atBot (𝓝 0)) (hi'_top : Tendsto i_e' atTop (𝓝 0)) :
    pulseAvg i_e I_e g₁ = 0 := by
  rw [pulseAvg_apply, integral_g1_mul_eq_zero_of_tendsto ε c i_e i_e' i_e'' g₁ hi_d1 hi_d2 h_ode
    hint_i' hint_i'' hint_g1 hi_bot hi_top hi'_bot hi'_top, mul_zero]

/-- Exact mean growth-rate identity `⟨g₁⟩ = 0` for an integrable pulse with `I_e = ∫ i_e ≠ 0`. -/
theorem pulseAvg_g1_eq_zero (ε c I_e : ℝ) (i_e i_e' i_e'' g₁ : ℝ → ℝ)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ g₁ u * i_e u)) :
    pulseAvg i_e I_e g₁ = 0 := by
  have hint_i : Integrable i_e := integrable_of_integral_ne_zero hI_eq hI_ne
  have hi'_int : ∫ u, i_e' u = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hi_d1 hint_i' hint_i
  have hi''_int : ∫ u, i_e'' u = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hi_d2 hint_i'' hint_i'
  have hsum : ∫ u, (ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u) = 0 := by
    simp_rw [h_ode]
    simp
  rw [integral_three_add (hint_i''.const_mul (ε ^ 2)) (hint_i'.const_mul c) hint_g1,
    integral_const_mul, integral_const_mul, hi''_int, hi'_int, mul_zero, mul_zero,
    add_zero, zero_add] at hsum
  rw [pulseAvg_apply, hsum, mul_zero]

/-- Vanishing mean growth rate `⟨pulseG1⟩ = 0` for a traveling pulse solution. -/
theorem IsTravelingPulse.pulseAvg_pulseG1_eq_zero {ε c R₀ m w S_e I_e : ℝ}
    {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e u)) :
    pulseAvg i_e I_e (pulseG1 R₀ S_e K r_e) = 0 := by
  rw [isTravelingPulse_iff] at hpulse
  exact pulseAvg_g1_eq_zero ε c I_e i_e i_e' i_e'' (pulseG1 R₀ S_e K r_e)
    (fun u ↦ (hpulse u).1) (fun u ↦ (hpulse u).2.1) (fun u ↦ (hpulse u).2.2.2.1)
    hI_eq hI_ne hint_i' hint_i'' hint_g1

/-! ### Price Equation Counterpart -/

private theorem integral_id_mul_deriv2_eq_zero {i_e i_e' i_e'' : ℝ → ℝ}
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (hint : Integrable (fun u ↦ u * i_e'' u))
    (hbot : Tendsto (fun u ↦ u * i_e' u - i_e u) atBot (𝓝 0))
    (htop : Tendsto (fun u ↦ u * i_e' u - i_e u) atTop (𝓝 0)) :
    ∫ u, u * i_e'' u = 0 := by
  have hderiv : ∀ u, HasDerivAt (fun x ↦ x * i_e' x - i_e x) (u * i_e'' u) u := by
    intro u
    have h1 : HasDerivAt (fun x ↦ x * i_e' x) (1 * i_e' u + u * i_e'' u) u :=
      (hasDerivAt_id u).mul (hi_d2 u)
    convert h1.sub (hi_d1 u) using 1
    ring
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop

private theorem integral_id_mul_deriv_eq_neg {i_e i_e' : ℝ → ℝ}
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hint_i : Integrable i_e) (hint_ui' : Integrable (fun u ↦ u * i_e' u))
    (hbot : Tendsto (fun u ↦ u * i_e u) atBot (𝓝 0))
    (htop : Tendsto (fun u ↦ u * i_e u) atTop (𝓝 0)) :
    ∫ u, u * i_e' u = -∫ u, i_e u := by
  have hu : ∀ x ∈ tsupport i_e, HasDerivAt (fun y : ℝ ↦ y) ((fun _ : ℝ ↦ (1 : ℝ)) x) x :=
    fun x _ ↦ hasDerivAt_id x
  have hv : ∀ x ∈ tsupport (fun y : ℝ ↦ y), HasDerivAt i_e (i_e' x) x :=
    fun x _ ↦ hi_d1 x
  have h1i : Integrable ((fun _ : ℝ ↦ (1 : ℝ)) * i_e) := by
    simpa only [Pi.mul_def, one_mul] using hint_i
  have h := integral_mul_deriv_eq_deriv_mul hu hv hint_ui' h1i hbot htop
  simpa only [sub_zero, zero_sub, Pi.mul_def, one_mul] using h

/-- First moment identity `⟨u g₁(u)⟩ = c` obtained by multiplying the pulse ODE by `u`. -/
theorem pulseAvg_g1_mul_id_eq (ε c I_e : ℝ) (i_e i_e' i_e'' g₁ : ℝ → ℝ)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_ui' : Integrable (fun u ↦ u * i_e' u))
    (hint_ui'' : Integrable (fun u ↦ u * i_e'' u))
    (hint_ug1 : Integrable (fun u ↦ g₁ u * u * i_e u))
    (hui_bot : Tendsto (fun u ↦ u * i_e u) atBot (𝓝 0))
    (hui_top : Tendsto (fun u ↦ u * i_e u) atTop (𝓝 0))
    (hui'_bot : Tendsto (fun u ↦ u * i_e' u - i_e u) atBot (𝓝 0))
    (hui'_top : Tendsto (fun u ↦ u * i_e' u - i_e u) atTop (𝓝 0)) :
    pulseAvg i_e I_e (fun u ↦ g₁ u * u) = c := by
  have hint_i : Integrable i_e := integrable_of_integral_ne_zero hI_eq hI_ne
  have h_ui'' := integral_id_mul_deriv2_eq_zero hi_d1 hi_d2 hint_ui'' hui'_bot hui'_top
  have h_ui' := integral_id_mul_deriv_eq_neg hi_d1 hint_i hint_ui' hui_bot hui_top
  rw [← hI_eq] at h_ui'
  have hsum : ∫ u, (ε ^ 2 * (u * i_e'' u) + c * (u * i_e' u) + g₁ u * u * i_e u) = 0 := by
    have hpt : (fun u ↦ ε ^ 2 * (u * i_e'' u) + c * (u * i_e' u) + g₁ u * u * i_e u) =
        fun _ ↦ 0 := by
      ext u
      calc ε ^ 2 * (u * i_e'' u) + c * (u * i_e' u) + g₁ u * u * i_e u
          = u * (ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u) := by ring
        _ = u * 0 := by rw [h_ode u]
        _ = 0 := mul_zero u
    rw [hpt, integral_zero]
  rw [integral_three_add (hint_ui''.const_mul (ε ^ 2)) (hint_ui'.const_mul c) hint_ug1,
    integral_const_mul, integral_const_mul, h_ui'', h_ui', mul_zero, zero_add] at hsum
  have hint_eq : ∫ u, g₁ u * u * i_e u = c * I_e := by linarith
  rw [pulseAvg_apply, hint_eq]
  field_simp

/-- Price equation counterpart `cov[g₁, u] = c` for the traveling pulse ODE. -/
theorem pulseCov_g1_id_eq (ε c I_e : ℝ) (i_e i_e' i_e'' g₁ : ℝ → ℝ)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ g₁ u * i_e u))
    (hint_ui' : Integrable (fun u ↦ u * i_e' u))
    (hint_ui'' : Integrable (fun u ↦ u * i_e'' u))
    (hint_ug1 : Integrable (fun u ↦ g₁ u * u * i_e u))
    (hui_bot : Tendsto (fun u ↦ u * i_e u) atBot (𝓝 0))
    (hui_top : Tendsto (fun u ↦ u * i_e u) atTop (𝓝 0))
    (hui'_bot : Tendsto (fun u ↦ u * i_e' u - i_e u) atBot (𝓝 0))
    (hui'_top : Tendsto (fun u ↦ u * i_e' u - i_e u) atTop (𝓝 0)) :
    pulseCov i_e I_e g₁ id = c := by
  have hmean := pulseAvg_g1_eq_zero ε c I_e i_e i_e' i_e'' g₁ hi_d1 hi_d2 h_ode
    hI_eq hI_ne hint_i' hint_i'' hint_g1
  have hcov := pulseCov_eq_pulseAvg_mul_of_mean_zero (g := id) hmean
    (by simpa only [id_eq] using hint_ug1) hint_g1
  rw [hcov]
  simpa only [id_eq] using pulseAvg_g1_mul_id_eq ε c I_e i_e i_e' i_e'' g₁ hi_d1 hi_d2 h_ode
    hI_eq hI_ne hint_ui' hint_ui'' hint_ug1 hui_bot hui_top hui'_bot hui'_top

/-- Price equation counterpart `cov[pulseG1, id] = c` for a traveling pulse solution. -/
theorem IsTravelingPulse.pulseCov_pulseG1_id_eq {ε c R₀ m w S_e I_e : ℝ}
    {K i_e i_e' i_e'' r_e r_e' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e u))
    (hint_ui' : Integrable (fun u ↦ u * i_e' u))
    (hint_ui'' : Integrable (fun u ↦ u * i_e'' u))
    (hint_ug1 : Integrable (fun u ↦ pulseG1 R₀ S_e K r_e u * u * i_e u))
    (hui_bot : Tendsto (fun u ↦ u * i_e u) atBot (𝓝 0))
    (hui_top : Tendsto (fun u ↦ u * i_e u) atTop (𝓝 0))
    (hui'_bot : Tendsto (fun u ↦ u * i_e' u - i_e u) atBot (𝓝 0))
    (hui'_top : Tendsto (fun u ↦ u * i_e' u - i_e u) atTop (𝓝 0)) :
    pulseCov i_e I_e (pulseG1 R₀ S_e K r_e) id = c := by
  rw [isTravelingPulse_iff] at hpulse
  exact pulseCov_g1_id_eq ε c I_e i_e i_e' i_e'' (pulseG1 R₀ S_e K r_e)
    (fun u ↦ (hpulse u).1) (fun u ↦ (hpulse u).2.1) (fun u ↦ (hpulse u).2.2.2.1)
    hI_eq hI_ne hint_i' hint_i'' hint_g1 hint_ui' hint_ui'' hint_ug1
    hui_bot hui_top hui'_bot hui'_top

/-! ### Fisher's Fundamental Theorem Counterpart -/

private theorem integral_g1_mul_deriv2_eq {i_e i_e' i_e'' g₁ g₁' g₁'' : ℝ → ℝ}
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (hg_d1 : ∀ u, HasDerivAt g₁ (g₁' u) u)
    (hg_d2 : ∀ u, HasDerivAt g₁' (g₁'' u) u)
    (hint_g1i'' : Integrable (fun u ↦ g₁ u * i_e'' u))
    (hint_g1''i : Integrable (fun u ↦ g₁'' u * i_e u))
    (hg1i'_bot : Tendsto (fun u ↦ g₁ u * i_e' u) atBot (𝓝 0))
    (hg1i'_top : Tendsto (fun u ↦ g₁ u * i_e' u) atTop (𝓝 0))
    (hg1'i_bot : Tendsto (fun u ↦ g₁' u * i_e u) atBot (𝓝 0))
    (hg1'i_top : Tendsto (fun u ↦ g₁' u * i_e u) atTop (𝓝 0)) :
    ∫ u, g₁ u * i_e'' u = ∫ u, g₁'' u * i_e u := by
  have hderiv : ∀ u, HasDerivAt (fun x ↦ g₁ x * i_e' x - g₁' x * i_e x)
      (g₁ u * i_e'' u - g₁'' u * i_e u) u := by
    intro u
    have h1 := (hg_d1 u).mul (hi_d2 u)
    have h2 := (hg_d2 u).mul (hi_d1 u)
    convert h1.sub h2 using 1
    ring
  have hbot : Tendsto (fun u ↦ g₁ u * i_e' u - g₁' u * i_e u) atBot (𝓝 0) := by
    simpa only [sub_zero] using hg1i'_bot.sub hg1'i_bot
  have htop : Tendsto (fun u ↦ g₁ u * i_e' u - g₁' u * i_e u) atTop (𝓝 0) := by
    simpa only [sub_zero] using hg1i'_top.sub hg1'i_top
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv (hint_g1i''.sub hint_g1''i) hbot htop
  rw [sub_zero, integral_sub hint_g1i'' hint_g1''i, sub_eq_zero] at hzero
  exact hzero

private theorem integral_g1_mul_deriv_eq {i_e i_e' g₁ g₁' : ℝ → ℝ}
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hg_d1 : ∀ u, HasDerivAt g₁ (g₁' u) u)
    (hint_g1i' : Integrable (fun u ↦ g₁ u * i_e' u))
    (hint_g1'i : Integrable (fun u ↦ g₁' u * i_e u))
    (hg1i_bot : Tendsto (fun u ↦ g₁ u * i_e u) atBot (𝓝 0))
    (hg1i_top : Tendsto (fun u ↦ g₁ u * i_e u) atTop (𝓝 0)) :
    ∫ u, g₁ u * i_e' u = -∫ u, g₁' u * i_e u := by
  have hu : ∀ x ∈ tsupport i_e, HasDerivAt g₁ (g₁' x) x := fun x _ ↦ hg_d1 x
  have hv : ∀ x ∈ tsupport g₁, HasDerivAt i_e (i_e' x) x := fun x _ ↦ hi_d1 x
  have h := integral_mul_deriv_eq_deriv_mul hu hv hint_g1i' hint_g1'i hg1i_bot hg1i_top
  simpa only [sub_zero, zero_sub, Pi.mul_def] using h

/-- Second-moment balance `⟨g₁²⟩ + ε² ⟨g₁''⟩ = c ⟨g₁'⟩` obtained by multiplying the ODE by
`g₁`. -/
theorem pulseAvg_g1_sq_add_eq (ε c I_e : ℝ) (i_e i_e' i_e'' g₁ g₁' g₁'' : ℝ → ℝ)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (hg_d1 : ∀ u, HasDerivAt g₁ (g₁' u) u)
    (hg_d2 : ∀ u, HasDerivAt g₁' (g₁'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hint_g1i'' : Integrable (fun u ↦ g₁ u * i_e'' u))
    (hint_g1''i : Integrable (fun u ↦ g₁'' u * i_e u))
    (hint_g1i' : Integrable (fun u ↦ g₁ u * i_e' u))
    (hint_g1'i : Integrable (fun u ↦ g₁' u * i_e u))
    (hint_g1sq : Integrable (fun u ↦ g₁ u ^ 2 * i_e u))
    (hg1i_bot : Tendsto (fun u ↦ g₁ u * i_e u) atBot (𝓝 0))
    (hg1i_top : Tendsto (fun u ↦ g₁ u * i_e u) atTop (𝓝 0))
    (hg1i'_bot : Tendsto (fun u ↦ g₁ u * i_e' u) atBot (𝓝 0))
    (hg1i'_top : Tendsto (fun u ↦ g₁ u * i_e' u) atTop (𝓝 0))
    (hg1'i_bot : Tendsto (fun u ↦ g₁' u * i_e u) atBot (𝓝 0))
    (hg1'i_top : Tendsto (fun u ↦ g₁' u * i_e u) atTop (𝓝 0)) :
    pulseAvg i_e I_e (fun u ↦ g₁ u ^ 2) + ε ^ 2 * pulseAvg i_e I_e g₁'' =
      c * pulseAvg i_e I_e g₁' := by
  have hibp2 := integral_g1_mul_deriv2_eq hi_d1 hi_d2 hg_d1 hg_d2 hint_g1i'' hint_g1''i
    hg1i'_bot hg1i'_top hg1'i_bot hg1'i_top
  have hibp1 := integral_g1_mul_deriv_eq hi_d1 hg_d1 hint_g1i' hint_g1'i hg1i_bot hg1i_top
  have hsum : ∫ u, (ε ^ 2 * (g₁ u * i_e'' u) + c * (g₁ u * i_e' u) + g₁ u ^ 2 * i_e u) = 0 := by
    have hpt : (fun u ↦ ε ^ 2 * (g₁ u * i_e'' u) + c * (g₁ u * i_e' u) + g₁ u ^ 2 * i_e u) =
        fun _ ↦ 0 := by
      ext u
      calc ε ^ 2 * (g₁ u * i_e'' u) + c * (g₁ u * i_e' u) + g₁ u ^ 2 * i_e u
          = g₁ u * (ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u) := by ring
        _ = g₁ u * 0 := by rw [h_ode u]
        _ = 0 := mul_zero _
    rw [hpt, integral_zero]
  rw [integral_three_add (hint_g1i''.const_mul (ε ^ 2)) (hint_g1i'.const_mul c) hint_g1sq,
    integral_const_mul, integral_const_mul, hibp2, hibp1, mul_neg] at hsum
  have hint_rel : (∫ u, g₁ u ^ 2 * i_e u) + ε ^ 2 * ∫ u, g₁'' u * i_e u =
      c * ∫ u, g₁' u * i_e u := by
    linarith
  simp only [pulseAvg_apply]
  calc (I_e⁻¹ * ∫ u, g₁ u ^ 2 * i_e u) + ε ^ 2 * (I_e⁻¹ * ∫ u, g₁'' u * i_e u)
      = I_e⁻¹ * ((∫ u, g₁ u ^ 2 * i_e u) + ε ^ 2 * ∫ u, g₁'' u * i_e u) := by ring
    _ = I_e⁻¹ * (c * ∫ u, g₁' u * i_e u) := by rw [hint_rel]
    _ = c * (I_e⁻¹ * ∫ u, g₁' u * i_e u) := by ring

/-- Fisher's fundamental theorem counterpart `var[g₁] + ε² ⟨g₁''⟩ = c ⟨g₁'⟩`. -/
theorem pulseVar_g1_add_eq (ε c I_e : ℝ) (i_e i_e' i_e'' g₁ g₁' g₁'' : ℝ → ℝ)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (hg_d1 : ∀ u, HasDerivAt g₁ (g₁' u) u)
    (hg_d2 : ∀ u, HasDerivAt g₁' (g₁'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ g₁ u * i_e u))
    (hint_g1i'' : Integrable (fun u ↦ g₁ u * i_e'' u))
    (hint_g1''i : Integrable (fun u ↦ g₁'' u * i_e u))
    (hint_g1i' : Integrable (fun u ↦ g₁ u * i_e' u))
    (hint_g1'i : Integrable (fun u ↦ g₁' u * i_e u))
    (hint_g1sq : Integrable (fun u ↦ g₁ u ^ 2 * i_e u))
    (hg1i_bot : Tendsto (fun u ↦ g₁ u * i_e u) atBot (𝓝 0))
    (hg1i_top : Tendsto (fun u ↦ g₁ u * i_e u) atTop (𝓝 0))
    (hg1i'_bot : Tendsto (fun u ↦ g₁ u * i_e' u) atBot (𝓝 0))
    (hg1i'_top : Tendsto (fun u ↦ g₁ u * i_e' u) atTop (𝓝 0))
    (hg1'i_bot : Tendsto (fun u ↦ g₁' u * i_e u) atBot (𝓝 0))
    (hg1'i_top : Tendsto (fun u ↦ g₁' u * i_e u) atTop (𝓝 0)) :
    pulseVar i_e I_e g₁ + ε ^ 2 * pulseAvg i_e I_e g₁'' = c * pulseAvg i_e I_e g₁' := by
  have hmean := pulseAvg_g1_eq_zero ε c I_e i_e i_e' i_e'' g₁ hi_d1 hi_d2 h_ode
    hI_eq hI_ne hint_i' hint_i'' hint_g1
  rw [pulseVar_eq_pulseAvg_sq_of_mean_zero hmean]
  exact pulseAvg_g1_sq_add_eq ε c I_e i_e i_e' i_e'' g₁ g₁' g₁'' hi_d1 hi_d2 hg_d1 hg_d2 h_ode
    hint_g1i'' hint_g1''i hint_g1i' hint_g1'i hint_g1sq
    hg1i_bot hg1i_top hg1i'_bot hg1i'_top hg1'i_bot hg1'i_top

/-- Fisher's fundamental theorem counterpart for `pulseG1` along a traveling pulse solution. -/
theorem IsTravelingPulse.pulseVar_pulseG1_add_eq {ε c R₀ m w S_e I_e : ℝ}
    {K i_e i_e' i_e'' r_e r_e' g₁' g₁'' : ℝ → ℝ}
    (hpulse : IsTravelingPulse ε c R₀ m w S_e K i_e i_e' i_e'' r_e r_e')
    (hg_d1 : ∀ u, HasDerivAt (pulseG1 R₀ S_e K r_e) (g₁' u) u)
    (hg_d2 : ∀ u, HasDerivAt g₁' (g₁'' u) u)
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e u))
    (hint_g1i'' : Integrable (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e'' u))
    (hint_g1''i : Integrable (fun u ↦ g₁'' u * i_e u))
    (hint_g1i' : Integrable (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e' u))
    (hint_g1'i : Integrable (fun u ↦ g₁' u * i_e u))
    (hint_g1sq : Integrable (fun u ↦ pulseG1 R₀ S_e K r_e u ^ 2 * i_e u))
    (hg1i_bot : Tendsto (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e u) atBot (𝓝 0))
    (hg1i_top : Tendsto (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e u) atTop (𝓝 0))
    (hg1i'_bot : Tendsto (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e' u) atBot (𝓝 0))
    (hg1i'_top : Tendsto (fun u ↦ pulseG1 R₀ S_e K r_e u * i_e' u) atTop (𝓝 0))
    (hg1'i_bot : Tendsto (fun u ↦ g₁' u * i_e u) atBot (𝓝 0))
    (hg1'i_top : Tendsto (fun u ↦ g₁' u * i_e u) atTop (𝓝 0)) :
    pulseVar i_e I_e (pulseG1 R₀ S_e K r_e) + ε ^ 2 * pulseAvg i_e I_e g₁'' =
      c * pulseAvg i_e I_e g₁' := by
  rw [isTravelingPulse_iff] at hpulse
  exact pulseVar_g1_add_eq ε c I_e i_e i_e' i_e'' (pulseG1 R₀ S_e K r_e) g₁' g₁''
    (fun u ↦ (hpulse u).1) (fun u ↦ (hpulse u).2.1) hg_d1 hg_d2 (fun u ↦ (hpulse u).2.2.2.1)
    hI_eq hI_ne hint_i' hint_i'' hint_g1 hint_g1i'' hint_g1''i hint_g1i' hint_g1'i hint_g1sq
    hg1i_bot hg1i_top hg1i'_bot hg1i'_top hg1'i_bot hg1'i_top

/-! ### Time-Dependent Fisher Balance -/

/-- Time derivative of a traveling-wave profile `s ↦ g₁ (x - c * s)` is `-c * g₁'(x - c * t)`. -/
theorem hasDerivAt_traveling_time {g₁ : ℝ → ℝ} {c x t g₁'_val : ℝ}
    (hg : HasDerivAt g₁ g₁'_val (x - c * t)) :
    HasDerivAt (fun s ↦ g₁ (x - c * s)) (-(c * g₁'_val)) t := by
  have harg : HasDerivAt (fun s ↦ x - c * s) (-c) t :=
    (hasDerivAt_const_mul c).const_sub x
  have hcomp : HasDerivAt (fun s ↦ g₁ (x - c * s)) ((-c) • g₁'_val) t := hg.scomp t harg
  rwa [show (-c) • g₁'_val = -(c * g₁'_val) by rw [smul_eq_mul]; ring] at hcomp

/-- First spatial derivative of `y ↦ g₁ (y - c * t)` is `g₁'(x - c * t)`. -/
theorem hasDerivAt_traveling_space {g₁ : ℝ → ℝ} {c x t g₁'_val : ℝ}
    (hg : HasDerivAt g₁ g₁'_val (x - c * t)) :
    HasDerivAt (fun y ↦ g₁ (y - c * t)) g₁'_val x := by
  have harg : HasDerivAt (fun y ↦ y - c * t) 1 x := (hasDerivAt_id x).sub_const (c * t)
  have hcomp : HasDerivAt (fun y ↦ g₁ (y - c * t)) ((1 : ℝ) • g₁'_val) x := hg.scomp x harg
  rwa [one_smul] at hcomp

/-- Second spatial derivative of `y ↦ g₁' (y - c * t)` is `g₁''(x - c * t)`. -/
theorem hasDerivAt_traveling_space_second {g₁' : ℝ → ℝ} {c x t g₁''_val : ℝ}
    (hg' : HasDerivAt g₁' g₁''_val (x - c * t)) :
    HasDerivAt (fun y ↦ g₁' (y - c * t)) g₁''_val x :=
  hasDerivAt_traveling_space hg'

/-- Time-dependent moving-frame Fisher balance identity:
`var[g₁] + ε² ⟨∂ₓ² G₁⟩ = -⟨∂ₜ G₁⟩`. -/
theorem fisherBalance (ε c I_e t : ℝ) (i_e i_e' i_e'' g₁ g₁' g₁'' : ℝ → ℝ)
    (i : ℝ → ℝ → ℝ) (hi : ∀ x, i x t = i_e (x - c * t))
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (hg_d1 : ∀ u, HasDerivAt g₁ (g₁' u) u)
    (hg_d2 : ∀ u, HasDerivAt g₁' (g₁'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ g₁ u * i_e u))
    (hint_g1i'' : Integrable (fun u ↦ g₁ u * i_e'' u))
    (hint_g1''i : Integrable (fun u ↦ g₁'' u * i_e u))
    (hint_g1i' : Integrable (fun u ↦ g₁ u * i_e' u))
    (hint_g1'i : Integrable (fun u ↦ g₁' u * i_e u))
    (hint_g1sq : Integrable (fun u ↦ g₁ u ^ 2 * i_e u))
    (hg1i_bot : Tendsto (fun u ↦ g₁ u * i_e u) atBot (𝓝 0))
    (hg1i_top : Tendsto (fun u ↦ g₁ u * i_e u) atTop (𝓝 0))
    (hg1i'_bot : Tendsto (fun u ↦ g₁ u * i_e' u) atBot (𝓝 0))
    (hg1i'_top : Tendsto (fun u ↦ g₁ u * i_e' u) atTop (𝓝 0))
    (hg1'i_bot : Tendsto (fun u ↦ g₁' u * i_e u) atBot (𝓝 0))
    (hg1'i_top : Tendsto (fun u ↦ g₁' u * i_e u) atTop (𝓝 0)) :
    pulseVar i_e I_e g₁ + ε ^ 2 * pulseAvg (fun x ↦ i x t) I_e (fun x ↦ g₁'' (x - c * t)) =
      -pulseAvg (fun x ↦ i x t) I_e (fun x ↦ -(c * g₁' (x - c * t))) := by
  have hi_eq : (fun x ↦ i x t) = fun x ↦ i_e (x - c * t) := funext hi
  rw [hi_eq, pulseAvg_translate, pulseAvg_neg, neg_neg, pulseAvg_const_mul, pulseAvg_translate]
  exact pulseVar_g1_add_eq ε c I_e i_e i_e' i_e'' g₁ g₁' g₁'' hi_d1 hi_d2 hg_d1 hg_d2 h_ode
    hI_eq hI_ne hint_i' hint_i'' hint_g1 hint_g1i'' hint_g1''i hint_g1i' hint_g1'i hint_g1sq
    hg1i_bot hg1i_top hg1i'_bot hg1i'_top hg1'i_bot hg1'i_top

/-- Time-dependent Fisher balance expressed with explicit PDE derivative fields `G₁_t` and
`G₁_xx`. -/
theorem fisherBalance_of_hasDerivAt (ε c I_e t : ℝ) (i_e i_e' i_e'' g₁ g₁' g₁'' : ℝ → ℝ)
    (i G₁ G₁_t G₁_x G₁_xx : ℝ → ℝ → ℝ)
    (hi : ∀ x, i x t = i_e (x - c * t))
    (hG1 : ∀ x s, G₁ x s = g₁ (x - c * s))
    (hG1_t : ∀ x, HasDerivAt (fun s ↦ G₁ x s) (G₁_t x t) t)
    (hG1_x : ∀ y, HasDerivAt (fun z ↦ G₁ z t) (G₁_x y t) y)
    (hG1_xx : ∀ x, HasDerivAt (fun y ↦ G₁_x y t) (G₁_xx x t) x)
    (hi_d1 : ∀ u, HasDerivAt i_e (i_e' u) u)
    (hi_d2 : ∀ u, HasDerivAt i_e' (i_e'' u) u)
    (hg_d1 : ∀ u, HasDerivAt g₁ (g₁' u) u)
    (hg_d2 : ∀ u, HasDerivAt g₁' (g₁'' u) u)
    (h_ode : ∀ u, ε ^ 2 * i_e'' u + c * i_e' u + g₁ u * i_e u = 0)
    (hI_eq : I_e = ∫ u, i_e u) (hI_ne : I_e ≠ 0)
    (hint_i' : Integrable i_e') (hint_i'' : Integrable i_e'')
    (hint_g1 : Integrable (fun u ↦ g₁ u * i_e u))
    (hint_g1i'' : Integrable (fun u ↦ g₁ u * i_e'' u))
    (hint_g1''i : Integrable (fun u ↦ g₁'' u * i_e u))
    (hint_g1i' : Integrable (fun u ↦ g₁ u * i_e' u))
    (hint_g1'i : Integrable (fun u ↦ g₁' u * i_e u))
    (hint_g1sq : Integrable (fun u ↦ g₁ u ^ 2 * i_e u))
    (hg1i_bot : Tendsto (fun u ↦ g₁ u * i_e u) atBot (𝓝 0))
    (hg1i_top : Tendsto (fun u ↦ g₁ u * i_e u) atTop (𝓝 0))
    (hg1i'_bot : Tendsto (fun u ↦ g₁ u * i_e' u) atBot (𝓝 0))
    (hg1i'_top : Tendsto (fun u ↦ g₁ u * i_e' u) atTop (𝓝 0))
    (hg1'i_bot : Tendsto (fun u ↦ g₁' u * i_e u) atBot (𝓝 0))
    (hg1'i_top : Tendsto (fun u ↦ g₁' u * i_e u) atTop (𝓝 0)) :
    pulseVar (fun x ↦ i x t) I_e (fun x ↦ G₁ x t) +
        ε ^ 2 * pulseAvg (fun x ↦ i x t) I_e (fun x ↦ G₁_xx x t) =
      -pulseAvg (fun x ↦ i x t) I_e (fun x ↦ G₁_t x t) := by
  have ht_eq : ∀ x, G₁_t x t = -(c * g₁' (x - c * t)) := by
    intro x
    have h1 : HasDerivAt (fun s ↦ G₁ x s) (-(c * g₁' (x - c * t))) t := by
      simpa only [hG1] using hasDerivAt_traveling_time (hg_d1 (x - c * t))
    exact (hG1_t x).unique h1
  have hx_eq : (fun y ↦ G₁_x y t) = fun y ↦ g₁' (y - c * t) := by
    ext y
    have h1 : HasDerivAt (fun z ↦ G₁ z t) (g₁' (y - c * t)) y := by
      simpa only [hG1] using hasDerivAt_traveling_space (hg_d1 (y - c * t))
    exact (hG1_x y).unique h1
  have hxx_eq : ∀ x, G₁_xx x t = g₁'' (x - c * t) := by
    intro x
    have h1 : HasDerivAt (fun y ↦ G₁_x y t) (g₁'' (x - c * t)) x := by
      rw [hx_eq]
      exact hasDerivAt_traveling_space_second (hg_d2 (x - c * t))
    exact (hG1_xx x).unique h1
  have hvar : pulseVar (fun x ↦ i x t) I_e (fun x ↦ G₁ x t) = pulseVar i_e I_e g₁ := by
    have hi_eq : (fun x ↦ i x t) = fun x ↦ i_e (x - c * t) := funext hi
    have hG_eq : (fun x ↦ G₁ x t) = fun x ↦ g₁ (x - c * t) := funext fun x ↦ hG1 x t
    rw [hi_eq, hG_eq, pulseVar_translate]
  rw [hvar]
  simp_rw [hxx_eq, ht_eq]
  exact fisherBalance ε c I_e t i_e i_e' i_e'' g₁ g₁' g₁'' i hi hi_d1 hi_d2 hg_d1 hg_d2 h_ode
    hI_eq hI_ne hint_i' hint_i'' hint_g1 hint_g1i'' hint_g1''i hint_g1i' hint_g1'i hint_g1sq
    hg1i_bot hg1i_top hg1i'_bot hg1i'_top hg1'i_bot hg1'i_top

/-! ### Leading-Order Gaussian Covariance and Variance Check -/

/-- Integrability of the leading-order Gaussian profile `infectedAsy I_asy σ_asy`. -/
theorem integrable_infectedAsy (I_asy σ_asy : ℝ) :
    Integrable (infectedAsy I_asy σ_asy) := by
  rw [infectedAsy_def]
  exact (ProbabilityTheory.integrable_gaussianPDFReal 0 (Real.toNNReal (σ_asy ^ 2))).const_mul _

/-- Total mass of the leading-order Gaussian profile `infectedAsy I_asy σ_asy` for `0 < σ_asy`. -/
theorem integral_infectedAsy {I_asy σ_asy : ℝ} (hσ : 0 < σ_asy) :
    ∫ u, infectedAsy I_asy σ_asy u = I_asy := by
  have hv : Real.toNNReal (σ_asy ^ 2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ))
  simp_rw [infectedAsy_apply]
  rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv, mul_one]

/-- Population-weighted average over `infectedAsy` equals expectation under `gaussianReal`. -/
theorem pulseAvg_infectedAsy {I_asy σ_asy : ℝ} (hσ : 0 < σ_asy) (hI : I_asy ≠ 0)
    (f : ℝ → ℝ) :
    pulseAvg (infectedAsy I_asy σ_asy) I_asy f =
      ∫ u, f u ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ_asy ^ 2))) := by
  have hv : Real.toNNReal (σ_asy ^ 2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ))
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv, pulseAvg_apply]
  have hfn : (fun u ↦ f u * infectedAsy I_asy σ_asy u) =
      fun u ↦ I_asy * (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (σ_asy ^ 2)) u •
        f u) := by
    ext u
    rw [infectedAsy_apply, smul_eq_mul]
    ring
  rw [hfn, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]

/-- The mean antigenic position under `infectedAsy I_asy σ_asy` vanishes. -/
theorem pulseAvg_infectedAsy_id {I_asy σ_asy : ℝ} (hσ : 0 < σ_asy) (hI : I_asy ≠ 0) :
    pulseAvg (infectedAsy I_asy σ_asy) I_asy id = 0 := by
  rw [pulseAvg_infectedAsy hσ hI]
  exact ProbabilityTheory.integral_id_gaussianReal

/-- The leading-order linear growth rate `g₁_0 * u` has zero average under `infectedAsy`. -/
theorem pulseAvg_infectedAsy_linear {I_asy σ_asy : ℝ} (hσ : 0 < σ_asy) (hI : I_asy ≠ 0)
    (g₁_0 : ℝ) :
    pulseAvg (infectedAsy I_asy σ_asy) I_asy (fun u ↦ g₁_0 * u) = 0 := by
  have hid : (fun u : ℝ ↦ g₁_0 * u) = fun u ↦ g₁_0 * id u := rfl
  rw [hid, pulseAvg_const_mul, pulseAvg_infectedAsy_id hσ hI, mul_zero]

/-- Second moment of antigenic position under `infectedAsy I_asy σ_asy` equals `σ_asy²`. -/
theorem pulseAvg_infectedAsy_sq {I_asy σ_asy : ℝ} (hσ : 0 < σ_asy) (hI : I_asy ≠ 0) :
    pulseAvg (infectedAsy I_asy σ_asy) I_asy (fun u ↦ u ^ 2) = σ_asy ^ 2 := by
  rw [pulseAvg_infectedAsy hσ hI]
  set v := Real.toNNReal (σ_asy ^ 2)
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
  have hmean : ∫ x : ℝ, x ∂(ProbabilityTheory.gaussianReal 0 v) = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  change ∫ ω : ℝ, (ω - ∫ x : ℝ, x ∂(ProbabilityTheory.gaussianReal 0 v)) ^ 2
      ∂(ProbabilityTheory.gaussianReal 0 v) = ↑v at hvar
  rw [hmean] at hvar
  simp only [sub_zero] at hvar
  rw [hvar, Real.coe_toNNReal _ (sq_nonneg σ_asy)]

/-- Leading-order covariance `cov[g₁_0 u, u] = g₁_0 σ_asy²` under `infectedAsy`. -/
theorem pulseCov_infectedAsy_linear {I_asy σ_asy : ℝ} (hσ : 0 < σ_asy) (hI : I_asy ≠ 0)
    (g₁_0 : ℝ) :
    pulseCov (infectedAsy I_asy σ_asy) I_asy (fun u ↦ g₁_0 * u) id = g₁_0 * σ_asy ^ 2 := by
  rw [pulseCov_apply, pulseAvg_infectedAsy_linear hσ hI g₁_0, pulseAvg_infectedAsy_id hσ hI]
  have hfn : (fun u ↦ (g₁_0 * u - 0) * (id u - 0)) = fun u ↦ g₁_0 * (u ^ 2) := by
    ext u; simp only [sub_zero, id_eq]; ring
  rw [hfn, pulseAvg_const_mul, pulseAvg_infectedAsy_sq hσ hI]

/-- Leading-order variance `var[g₁_0 u] = g₁_0² σ_asy²` under `infectedAsy`. -/
theorem pulseVar_infectedAsy_linear {I_asy σ_asy : ℝ} (hσ : 0 < σ_asy) (hI : I_asy ≠ 0)
    (g₁_0 : ℝ) :
    pulseVar (infectedAsy I_asy σ_asy) I_asy (fun u ↦ g₁_0 * u) = g₁_0 ^ 2 * σ_asy ^ 2 := by
  rw [pulseVar_eq_pulseAvg_sq_of_mean_zero (pulseAvg_infectedAsy_linear hσ hI g₁_0)]
  have hfn : (fun u ↦ (g₁_0 * u) ^ 2) = fun u ↦ g₁_0 ^ 2 * (u ^ 2) := by
    ext u; ring
  rw [hfn, pulseAvg_const_mul, pulseAvg_infectedAsy_sq hσ hI]

/-- Closure check: when `g₁_0 σ_asy² = c_asy`, the Gaussian covariance equals `c_asy`. -/
theorem pulseCov_infectedAsy_linear_of_closure {I_asy σ_asy g₁_0 c_asy : ℝ}
    (hσ : 0 < σ_asy) (hI : I_asy ≠ 0) (hclosure : g₁_0 * σ_asy ^ 2 = c_asy) :
    pulseCov (infectedAsy I_asy σ_asy) I_asy (fun u ↦ g₁_0 * u) id = c_asy := by
  rw [pulseCov_infectedAsy_linear hσ hI g₁_0, hclosure]

/-- Closure check: when `g₁_0 σ_asy² = c_asy`, the Gaussian variance equals `g₁_0 c_asy`. -/
theorem pulseVar_infectedAsy_linear_of_closure {I_asy σ_asy g₁_0 c_asy : ℝ}
    (hσ : 0 < σ_asy) (hI : I_asy ≠ 0) (hclosure : g₁_0 * σ_asy ^ 2 = c_asy) :
    pulseVar (infectedAsy I_asy σ_asy) I_asy (fun u ↦ g₁_0 * u) = g₁_0 * c_asy := by
  rw [pulseVar_infectedAsy_linear hσ hI g₁_0, sq, mul_assoc, hclosure]

end

end Papers.arxiv_2609_30515
