module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Zong, Yige Wang, Jiashuo Jiang,
   "Cross-Epoch Adaptive Rollout Optimization for RL Post-Training", arXiv:2606.05606 (v1),
   https://arxiv.org/abs/2606.05606v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ConjugateDisintegration
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Beta-Posterior Informativeness and Saturating Rollout Utility

Formalizes Section 3 of
`arXiv:2606.05606v1` (*Cross-Epoch Adaptive Rollout Optimization for RL Post-Training*):

- Ideal prompt learnability `I(p) = p(1 - p)` (`idealLearnability`), vanishing on `{0, 1}` and
  attaining its unique maximum `1 / 4` at `p = 1 / 2`.
- Beta posterior mean, variance, and informativeness score `q = E[p(1 - p)] = ab / ((a+b)(a+b+1))`
  (`betaPosteriorMean`, `betaPosteriorVar`, `betaInfoScore`), together with the Beta--Binomial
  conjugate posterior update via `ProbabilityTheory.betaBinomialPosteriorKernel` and
  `ProbabilityTheory.condDistrib_apply_eq_betaMeasure_of_le`.
- Exponential saturating utility `U(q, s) = 1 - exp(-η q s)` (`ceroUtility`), its derivative
  `η q exp(-η q s) ∈ (0, η q]`, strict monotonicity in both `s` and `q`, and strict concavity.

## Main declarations

- `Papers.arxiv_2606_05606.idealLearnability`, `idealLearnability_le_one_fourth`,
  `idealLearnability_eq_one_fourth_iff`.
- `Papers.arxiv_2606_05606.betaPosteriorMean`, `betaPosteriorMean_eq`,
  `Papers.arxiv_2606_05606.betaPosteriorVar`, `betaPosteriorVar_eq`,
  `Papers.arxiv_2606_05606.betaInfoScore`, `betaInfoScore_eq`,
  `Papers.arxiv_2606_05606.betaBinomialPosterior_infoScore_eq`.
- `Papers.arxiv_2606_05606.ceroUtility`, `ceroUtility_strictMono_of_pos`,
  `ceroUtility_strictMono_info`, `hasDerivAt_ceroUtility`, `strictConcaveOn_ceroUtility`.

## Source correspondence

- `paper.tex` (`\label{sec:informativeness}`, lines 324--403).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_05606

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

/-! ### Ideal learnability and Beta posterior moments -/

/-- Ideal prompt learnability `I(p) = p(1 - p)`, i.e., the variance of a `Bernoulli(p)` reward. -/
def idealLearnability (p : ℝ) : ℝ := p * (1 - p)

/-- Definitional unfolding of `idealLearnability`. -/
theorem idealLearnability_def (p : ℝ) : idealLearnability p = p * (1 - p) := rfl

@[simp, grind =]
theorem idealLearnability_zero : idealLearnability 0 = 0 := by simp [idealLearnability]

@[simp, grind =]
theorem idealLearnability_one : idealLearnability 1 = 0 := by simp [idealLearnability]

/-- On `[0, 1]`, `idealLearnability p` is nonnegative. -/
theorem idealLearnability_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ idealLearnability p :=
  mul_nonneg hp0 (sub_nonneg.mpr hp1)

/-- On `(0, 1)`, `idealLearnability p` is strictly positive. -/
theorem idealLearnability_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < idealLearnability p :=
  mul_pos hp0 (sub_pos.mpr hp1)

/-- Across all real `p`, `idealLearnability p ≤ 1 / 4`. -/
theorem idealLearnability_le_one_fourth (p : ℝ) : idealLearnability p ≤ 1 / 4 := by
  rw [idealLearnability_def]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- `idealLearnability p = 1 / 4` if and only if `p = 1 / 2`. -/
theorem idealLearnability_eq_one_fourth_iff (p : ℝ) :
    idealLearnability p = 1 / 4 ↔ p = 1 / 2 := by
  rw [idealLearnability_def]
  constructor
  · intro h
    have hsq : (p - 1 / 2) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h; rw [h]; norm_num

/-- Posterior mean `E[p]` under `Beta(a, b)`. -/
noncomputable def betaPosteriorMean (a b : ℝ) : ℝ :=
  ∫ p, p ∂betaMeasure a b

/-- Definitional unfolding of `betaPosteriorMean`. -/
theorem betaPosteriorMean_def (a b : ℝ) :
    betaPosteriorMean a b = ∫ p, p ∂betaMeasure a b := rfl

/-- Closed-form Beta posterior mean `a / (a + b)` for `a, b > 0`. -/
theorem betaPosteriorMean_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaPosteriorMean a b = a / (a + b) :=
  TauCeti.Probability.integral_id_betaMeasure ha hb

/-- Posterior variance `Var(p)` under `Beta(a, b)`. -/
noncomputable def betaPosteriorVar (a b : ℝ) : ℝ :=
  variance id (betaMeasure a b)

/-- Definitional unfolding of `betaPosteriorVar`. -/
theorem betaPosteriorVar_def (a b : ℝ) :
    betaPosteriorVar a b = variance id (betaMeasure a b) := rfl

/-- Closed-form Beta posterior variance `ab / ((a + b)^2 (a + b + 1))` for `a, b > 0`. -/
theorem betaPosteriorVar_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaPosteriorVar a b = a * b / ((a + b) ^ 2 * (a + b + 1)) :=
  TauCeti.Probability.variance_id_betaMeasure ha hb

/-- Posterior informativeness score `q = E[p(1 - p)]` under `Beta(a, b)`. -/
noncomputable def betaInfoScore (a b : ℝ) : ℝ :=
  ∫ p, idealLearnability p ∂betaMeasure a b

/-- Definitional unfolding of `betaInfoScore`. -/
theorem betaInfoScore_def (a b : ℝ) :
    betaInfoScore a b = ∫ p, idealLearnability p ∂betaMeasure a b := rfl

/-- Closed-form posterior informativeness `q = ab / ((a + b)(a + b + 1))` for `a, b > 0`. -/
theorem betaInfoScore_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaInfoScore a b = a * b / ((a + b) * (a + b + 1)) := by
  rw [betaInfoScore_def]
  have h1 := TauCeti.Probability.integral_pow_betaMeasure ha hb 1
  have h2 := TauCeti.Probability.integral_pow_betaMeasure ha hb 2
  have hi1 : Integrable (fun p : ℝ ↦ p) (betaMeasure a b) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure ha hb 1
  have hi2 : Integrable (fun p : ℝ ↦ p ^ 2) (betaMeasure a b) :=
    TauCeti.Probability.integrable_pow_betaMeasure ha hb 2
  have hfun : (fun p : ℝ ↦ idealLearnability p) = fun p : ℝ ↦ p - p ^ 2 := by
    ext p; rw [idealLearnability_def]; ring
  rw [hfun, integral_sub hi1 hi2]
  simp only [pow_one, Nat.cast_one] at h1
  norm_num only [Nat.cast_ofNat] at h2
  rw [h1, h2]
  have ha1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
  have hab1 : Real.Gamma (a + b + 1) = (a + b) * Real.Gamma (a + b) :=
    Real.Gamma_add_one (add_pos ha hb).ne'
  have ha2 : Real.Gamma (a + 2) = (a + 1) * a * Real.Gamma a := by
    rw [show a + 2 = a + 1 + 1 by ring, Real.Gamma_add_one (by linarith : a + 1 ≠ 0), ha1]; ring
  have hab2 : Real.Gamma (a + b + 2) = (a + b + 1) * (a + b) * Real.Gamma (a + b) := by
    rw [show a + b + 2 = a + b + 1 + 1 by ring,
      Real.Gamma_add_one (by linarith : a + b + 1 ≠ 0), hab1]; ring
  rw [ha1, hab1, ha2, hab2]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  field_simp [hga, hgab, (add_pos ha hb).ne', (by linarith : a + b + 1 ≠ 0)]
  ring

/-- Relationship between informativeness, posterior mean, and posterior variance:
`betaInfoScore a b = p * (1 - p) - σ²` where `p = betaPosteriorMean a b` and
`σ² = betaPosteriorVar a b`. -/
theorem betaInfoScore_eq_mean_sub_var {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaInfoScore a b =
      idealLearnability (betaPosteriorMean a b) - betaPosteriorVar a b := by
  rw [betaInfoScore_eq ha hb, idealLearnability_def, betaPosteriorMean_eq ha hb,
    betaPosteriorVar_eq ha hb]
  field_simp [(add_pos ha hb).ne', (by linarith : a + b + 1 ≠ 0)]
  ring

/-- For `a, b > 0`, `betaInfoScore a b` is strictly positive and strictly less than `1 / 4`. -/
theorem betaInfoScore_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaInfoScore a b ∈ Ioo (0 : ℝ) (1 / 4) := by
  rw [betaInfoScore_eq ha hb]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (a - b), mul_pos ha hb, add_pos ha hb]

/-- Under a `Beta(a, b)` prior (`a, b > 0`), observing `s ≤ n` binary successes shifts the
posterior informativeness to `(a + s)(b + n - s) / ((a + b + n)(a + b + n + 1))`. -/
theorem betaBinomialPosterior_infoScore_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n s : ℕ}
    (hs : s ≤ n) :
    (∫ p, idealLearnability p ∂betaBinomialPosteriorKernel n a b s) =
      (a + s) * (b + ((n - s : ℕ) : ℝ)) / ((a + b + n) * (a + b + n + 1)) := by
  have has : 0 < a + (s : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg s)
  have hbns : 0 < b + ((n - s : ℕ) : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n - s))
  rw [betaBinomialPosteriorKernel_apply_of_le a b hs, ← betaInfoScore_def,
    betaInfoScore_eq has hbns, Nat.cast_sub hs]
  congr 1; ring

/-- When `(ϑ, Y) ~ Beta(a, b) ⊗ κ_{Bin, n}` (`a, b > 0`) and `s ≤ n` successes are observed, the
regular conditional posterior `condDistrib ϑ Y P s` yields the updated informativeness score. -/
theorem condDistrib_betaInfoScore_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ϑ : Ω → ℝ} {Y : Ω → ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P) {n s : ℕ} (hs : s ≤ n)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = betaMeasure a b ⊗ₘ clampedBinomialKernel n) :
    (∫ p, idealLearnability p ∂condDistrib ϑ Y P s) =
      (a + s) * (b + ((n - s : ℕ) : ℝ)) / ((a + b + n) * (a + b + n + 1)) := by
  rw [condDistrib_apply_eq_betaMeasure_of_le ha hb hϑ hY hjoint hs,
    ← betaBinomialPosteriorKernel_apply_of_le a b hs,
    betaBinomialPosterior_infoScore_eq ha hb hs]

/-! ### Exponential saturating utility `U(q, n) = 1 - exp(-η q n)` -/

/-- Prompt-level saturating rollout utility `U(q, n) = 1 - exp(-η q n)`. -/
noncomputable def ceroUtility (η q n : ℝ) : ℝ := 1 - Real.exp (-(η * q) * n)

/-- Definitional unfolding of `ceroUtility`. -/
theorem ceroUtility_def (η q n : ℝ) :
    ceroUtility η q n = 1 - Real.exp (-(η * q) * n) := rfl

@[simp, grind =]
theorem ceroUtility_zero (η q : ℝ) : ceroUtility η q 0 = 0 := by
  simp [ceroUtility]

/-- For `η ≥ 0`, `q ≥ 0`, and `n ≥ 0`, `0 ≤ ceroUtility η q n`. -/
theorem ceroUtility_nonneg {η q n : ℝ} (hη : 0 ≤ η) (hq : 0 ≤ q) (hn : 0 ≤ n) :
    0 ≤ ceroUtility η q n := by
  rw [ceroUtility_def, sub_nonneg, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hη hq)) hn

/-- Globally, `ceroUtility η q n < 1`. -/
theorem ceroUtility_lt_one (η q n : ℝ) : ceroUtility η q n < 1 := by
  rw [ceroUtility_def]; linarith [Real.exp_pos (-(η * q) * n)]

/-- Derivative of `n ↦ ceroUtility η q n` is `(η * q) * exp(-(η * q) * n)`. -/
theorem hasDerivAt_ceroUtility (η q n : ℝ) :
    HasDerivAt (ceroUtility η q) ((η * q) * Real.exp (-(η * q) * n)) n := by
  have hmul : HasDerivAt (fun s : ℝ ↦ -(η * q) * s) (-(η * q)) n := by
    simpa using (hasDerivAt_id n).const_mul (-(η * q))
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(η * q) * s))
      (Real.exp (-(η * q) * n) * (-(η * q))) n := hmul.exp
  have hsub := (hasDerivAt_const n (1 : ℝ)).sub hexp
  have heq : 0 - Real.exp (-(η * q) * n) * -(η * q) = (η * q) * Real.exp (-(η * q) * n) := by
    ring
  rw [heq] at hsub
  exact hsub

/-- For `η * q > 0`, `n ↦ ceroUtility η q n` is strictly increasing on `ℝ`. -/
theorem ceroUtility_strictMono {η q : ℝ} (hc : 0 < η * q) :
    StrictMono (ceroUtility η q) := by
  intro n₁ n₂ hlt
  rw [ceroUtility_def, ceroUtility_def]
  have h1 : -(η * q) * n₂ < -(η * q) * n₁ := by nlinarith
  linarith [Real.exp_strictMono h1]

/-- For `η > 0` and `n > 0`, `q ↦ ceroUtility η q n` is strictly increasing on `ℝ`. -/
theorem ceroUtility_strictMono_info {η n : ℝ} (hη : 0 < η) (hn : 0 < n) :
    StrictMono (fun q ↦ ceroUtility η q n) := by
  intro q₁ q₂ hlt
  dsimp only
  rw [ceroUtility_def, ceroUtility_def]
  have h1 : -(η * q₂) * n < -(η * q₁) * n := by nlinarith [mul_pos hη hn]
  linarith [Real.exp_strictMono h1]

/-- For `c > 0`, the derivative `c * exp(-c n)` satisfies `0 < c * exp(-c n) ≤ c` for `n ≥ 0`. -/
theorem ceroUtility_deriv_mem_Ioc {η q n : ℝ} (hc : 0 < η * q) (hn : 0 ≤ n) :
    (η * q) * Real.exp (-(η * q) * n) ∈ Ioc (0 : ℝ) (η * q) := by
  refine ⟨mul_pos hc (Real.exp_pos _), ?_⟩
  have hexp : Real.exp (-(η * q) * n) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

/-- For `η * q > 0`, `n ↦ ceroUtility η q n` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_ceroUtility {η q : ℝ} (hc : 0 < η * q) :
    StrictConcaveOn ℝ univ (ceroUtility η q) := by
  have hconv : StrictConvexOn ℝ univ (fun n ↦ Real.exp (-(η * q) * n)) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : -(η * q) * (a * x + b * y) = a * (-(η * q) * x) + b * (-(η * q) * y) := by ring
    have hne : -(η * q) * x ≠ -(η * q) * y := fun heq ↦ hxy (by nlinarith)
    have hsc := strictConvexOn_exp.2 (mem_univ (-(η * q) * x)) (mem_univ (-(η * q) * y))
      hne ha hb hab
    simp only [smul_eq_mul] at hsc
    rwa [← hlin] at hsc
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsc := hconv.2 (mem_univ x) (mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul, ceroUtility_def] at hsc ⊢
  nlinarith

/-- For `η * q ≥ 0`, `n ↦ ceroUtility η q n` is concave on `ℝ`. -/
theorem concaveOn_ceroUtility {η q : ℝ} (hc : 0 ≤ η * q) :
    ConcaveOn ℝ univ (ceroUtility η q) := by
  rcases eq_or_lt_of_le hc with h0 | hpos
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp [ceroUtility_def, ← h0]
  · exact (strictConcaveOn_ceroUtility hpos).concaveOn

end Papers.arxiv_2606_05606
