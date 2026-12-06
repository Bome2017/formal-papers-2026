module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Papers.arxiv_2610_16233.GaussianModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Quantile

/-!
# Asymptotic Recall Trade-Off and Optimal Mixture Selection in Gaussian Data Mixing

This module formalizes the asymptotic recall trade-off, Pareto-optimal mixing regime, required
acceptance radii, optimal mixture existence, mixture-independent hallucination lower bound, and
composite-dominance characterization ($1 / 2 < a_*$ under equal recall targets) for the additive
Gaussian rules-and-facts data-mixing model under standard Lean axioms, reusing the canonical
standard normal quantile `ProbabilityTheory.stdNormalQuantile` ($\Phi^{-1}$).

## Main declarations

* `Papers.arxiv_2610_16233.gaussianParetoRegime`,
  `Papers.arxiv_2610_16233.gaussianRecallTradeoff`,
  `Papers.arxiv_2610_16233.limitingRecall_of_theta_eq_zero`: strict opposite monotonicity of
  asymptotic atomic and composite recalls for $\theta \ne 0$, Pareto-optimality of the full mixing
  interval $[0, 1]$, and constant collapse at $\theta = 0$.
* `Papers.arxiv_2610_16233.atomicRequiredRadius`,
  `Papers.arxiv_2610_16233.compositeRequiredRadius`,
  `Papers.arxiv_2610_16233.jointRequiredRadius`,
  `Papers.arxiv_2610_16233.mixtureLimitingFPR`,
  `Papers.arxiv_2610_16233.exists_isMinOn_mixtureLimitingFPR`,
  `Papers.arxiv_2610_16233.optimalMixtureRecall_pointwise`,
  `Papers.arxiv_2610_16233.optimalMixtureRecall`: minimal acceptance radii achieving target
  asymptotic recalls $(\alpha_{\mathrm{a}}, \alpha_{\mathrm{c}}) \in (0, 1)^2$, attainment of the
  optimal mixture $a_* \in [0, 1]$, and mixture-independent lower bound on the limiting
  false-positive rate $\beta(r_*(a_*))$ in terms of `ProbabilityTheory.stdNormalQuantile`.
* `Papers.arxiv_2610_16233.strictMonoOn_atomicRequiredRadius`,
  `Papers.arxiv_2610_16233.strictAntiOn_compositeRequiredRadius`,
  `Papers.arxiv_2610_16233.atomicRequiredRadius_half_lt_compositeRequiredRadius_half`,
  `Papers.arxiv_2610_16233.interior_optimal_mixture_of_lt`,
  `Papers.arxiv_2610_16233.boundary_optimal_mixture_of_le`,
  `Papers.arxiv_2610_16233.remark_optimal_mixture`: strict monotonicity of $r_{\mathrm{ato}}(a)$
  and $r_{\mathrm{comp}}(a)$, strict dominance $1 / 2 < a_*$ when $\alpha_{\mathrm{a}} =
  \alpha_{\mathrm{c}}$, and complete interior versus boundary minimizer classification.

## Source correspondence

Source files: `rules-and-facts.tex` and `Appendix.tex`.

* Prose trade-off analysis following Theorem 4.2 (`rules-and-facts.tex:205`):
  `gaussianParetoRegime`, `gaussianRecallTradeoff`, `limitingRecall_of_theta_eq_zero`.
* Corollary 4.1 (`rules-and-facts.tex:207-226`, `Appendix.tex:930-976`):
  `atomicRequiredRadius`, `compositeRequiredRadius`,
  `jointRequiredRadius`, `mixtureLimitingFPR`, `exists_isMinOn_mixtureLimitingFPR`,
  `optimalMixtureRecall_pointwise`, `optimalMixtureRecall`.
* Remark 4.2 following Corollary 4.1 (`rules-and-facts.tex:230-234`):
  `strictMonoOn_atomicRequiredRadius`, `strictAntiOn_compositeRequiredRadius`,
  `atomicRequiredRadius_half_lt_compositeRequiredRadius_half`, `interior_optimal_mixture_of_lt`,
  `boundary_optimal_mixture_of_le`, `remark_optimal_mixture`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_16233

private lemma stdNormalQuantile_le_stdNormalCdf_iff {p z : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    stdNormalQuantile p ≤ z ↔ p ≤ stdNormalCdf z := by
  rw [stdNormalQuantile_eq_quantile, stdNormalCdf_def]
  exact Measure.quantile_le_iff _ hp.1 hp.2

/-! ### 2. Asymptotic Recall Trade-Off and Pareto-Optimal Mixing Regime -/

private lemma hasDerivAt_limitingAtomicRecall_of_pos (θ σ_B r a : ℝ) :
    HasDerivAt (fun x ↦ limitingAtomicRecall θ σ_B x r)
      ((θ / σ_B) * (stdNormalPdf ((r + a * θ) / σ_B) - stdNormalPdf ((r - a * θ) / σ_B))) a := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (r + x * θ) / σ_B) (θ / σ_B) a := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id a).mul_const θ).const_add r).div_const σ_B
  have h2 : HasDerivAt (fun x : ℝ ↦ (r - x * θ) / σ_B) (-(θ / σ_B)) a := by
    simpa [neg_div] using (((hasDerivAt_id a).mul_const θ).const_sub r).div_const σ_B
  have hc1 : HasDerivAt (fun x : ℝ ↦ stdNormalCdf ((r + x * θ) / σ_B))
      (stdNormalPdf ((r + a * θ) / σ_B) * (θ / σ_B)) a :=
    (hasDerivAt_stdNormalCdf ((r + a * θ) / σ_B)).comp a h1
  have hc2 : HasDerivAt (fun x : ℝ ↦ stdNormalCdf ((r - x * θ) / σ_B))
      (stdNormalPdf ((r - a * θ) / σ_B) * (-(θ / σ_B))) a :=
    (hasDerivAt_stdNormalCdf ((r - a * θ) / σ_B)).comp a h2
  have hsum : HasDerivAt
      (fun x : ℝ ↦ stdNormalCdf ((r + x * θ) / σ_B) + stdNormalCdf ((r - x * θ) / σ_B) - 1)
      (stdNormalPdf ((r + a * θ) / σ_B) * (θ / σ_B) +
        stdNormalPdf ((r - a * θ) / σ_B) * (-(θ / σ_B))) a :=
    (hc1.add hc2).sub_const 1
  have hfn : (fun x : ℝ ↦ limitingAtomicRecall θ σ_B x r) =
      fun x ↦ stdNormalCdf ((r + x * θ) / σ_B) + stdNormalCdf ((r - x * θ) / σ_B) - 1 := by
    ext x; rw [limitingAtomicRecall_def]; ring
  rw [hfn]
  convert hsum using 1
  ring

private lemma hasDerivAt_limitingCompositeRecall_of_pos (θ σ_c r a : ℝ) :
    HasDerivAt (fun x ↦ limitingCompositeRecall θ σ_c x r)
      ((θ / σ_c) * (stdNormalPdf ((r - (1 - a) * θ) / σ_c) -
        stdNormalPdf ((r + (1 - a) * θ) / σ_c))) a := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have hcomp := (hasDerivAt_limitingAtomicRecall_of_pos θ σ_c r (1 - a)).comp a hsub
  have heq : (fun x ↦ limitingCompositeRecall θ σ_c x r) =
      ((fun y ↦ limitingAtomicRecall θ σ_c y r) ∘ fun x ↦ 1 - x) := by
    ext x; exact limitingCompositeRecall_eq_limitingAtomicRecall θ σ_c x r
  rw [heq]
  convert hcomp using 1
  ring

private lemma stdNormalPdf_lt_iff_sq {u v : ℝ} :
    stdNormalPdf u < stdNormalPdf v ↔ v ^ 2 < u ^ 2 := by
  rw [stdNormalPdf_eq, stdNormalPdf_eq, mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- The asymptotic Pareto-optimal composite mixing regime of `[0, 1]` at parameter `θ`, scales
`(σ_B, σ_c)`, and radius `r`: a proportion `a ∈ [0, 1]` is Pareto-optimal for the asymptotic
recall pair $(\alpha^{\mathrm{ato}}(r; a), \alpha^{\mathrm{comp}}(r; a))$ if no `a' ∈ [0, 1]`
dominates `a` in both recalls with at least one strict improvement. -/
@[nolint defsWithUnderscore]
def gaussianParetoRegime (θ σ_B σ_c r : ℝ) : Set ℝ :=
  {a ∈ Set.Icc 0 1 |
    ¬∃ a' ∈ Set.Icc 0 1,
      limitingAtomicRecall θ σ_B a r ≤ limitingAtomicRecall θ σ_B a' r ∧
      limitingCompositeRecall θ σ_c a r ≤ limitingCompositeRecall θ σ_c a' r ∧
      (limitingAtomicRecall θ σ_B a r < limitingAtomicRecall θ σ_B a' r ∨
       limitingCompositeRecall θ σ_c a r < limitingCompositeRecall θ σ_c a' r)}

/-- Definitional unfolding of `gaussianParetoRegime`. -/
theorem gaussianParetoRegime_def (θ σ_B σ_c r : ℝ) :
    gaussianParetoRegime θ σ_B σ_c r =
      {a ∈ Set.Icc 0 1 |
        ¬∃ a' ∈ Set.Icc 0 1,
          limitingAtomicRecall θ σ_B a r ≤ limitingAtomicRecall θ σ_B a' r ∧
          limitingCompositeRecall θ σ_c a r ≤ limitingCompositeRecall θ σ_c a' r ∧
          (limitingAtomicRecall θ σ_B a r < limitingAtomicRecall θ σ_B a' r ∨
           limitingCompositeRecall θ σ_c a r < limitingCompositeRecall θ σ_c a' r)} := by rfl

/-- Membership characterization of `gaussianParetoRegime`. -/
@[simp, grind =]
theorem mem_gaussianParetoRegime_iff {θ σ_B σ_c r a : ℝ} :
    a ∈ gaussianParetoRegime θ σ_B σ_c r ↔
      a ∈ Set.Icc 0 1 ∧
        ¬∃ a' ∈ Set.Icc 0 1,
          limitingAtomicRecall θ σ_B a r ≤ limitingAtomicRecall θ σ_B a' r ∧
          limitingCompositeRecall θ σ_c a r ≤ limitingCompositeRecall θ σ_c a' r ∧
          (limitingAtomicRecall θ σ_B a r < limitingAtomicRecall θ σ_B a' r ∨
           limitingCompositeRecall θ σ_c a r < limitingCompositeRecall θ σ_c a' r) := Iff.rfl

/-- Asymptotic recall trade-off under nonzero rule shift $\theta \ne 0$: for every radius $r > 0$,
$\alpha^{\mathrm{ato}}(r; a)$ is strictly decreasing on $[0, 1]$ with strictly negative derivative
on $(0, 1]$, $\alpha^{\mathrm{comp}}(r; a)$ is strictly increasing on $[0, 1]$ with strictly
positive derivative on $[0, 1)$, and every mixing proportion $a \in [0, 1]$ is Pareto-optimal. -/
theorem gaussianRecallTradeoff
    {θ σ_B σ_X r : ℝ} (hθ : θ ≠ 0) (hσB : 0 < σ_B) (hσX : 0 < σ_X) (hr : 0 < r) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    StrictAntiOn (fun a ↦ limitingAtomicRecall θ σ_B a r) (Set.Icc 0 1) ∧
      StrictMonoOn (fun a ↦ limitingCompositeRecall θ σ_c a r) (Set.Icc 0 1) ∧
      (∀ a ∈ Set.Ioc 0 1, deriv (fun x ↦ limitingAtomicRecall θ σ_B x r) a < 0) ∧
      (∀ a ∈ Set.Ico 0 1, 0 < deriv (fun x ↦ limitingCompositeRecall θ σ_c x r) a) ∧
      gaussianParetoRegime θ σ_B σ_c r = Set.Icc 0 1 := by
  intro σ_c
  have hσc : 0 < σ_c := Real.sqrt_pos.mpr (by positivity)
  have hato_deriv_neg : ∀ a : ℝ, 0 < a →
      deriv (fun x ↦ limitingAtomicRecall θ σ_B x r) a < 0 := fun a ha_pos ↦ by
    rw [(hasDerivAt_limitingAtomicRecall_of_pos θ σ_B r a).deriv]
    rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
    · have hfac : θ / σ_B < 0 := div_neg_of_neg_of_pos hθ_neg hσB
      have hpdf : 0 < stdNormalPdf ((r + a * θ) / σ_B) - stdNormalPdf ((r - a * θ) / σ_B) := by
        rw [sub_pos, stdNormalPdf_lt_iff_sq, div_pow, div_pow,
          div_lt_div_iff_of_pos_right (sq_pos_of_pos hσB)]
        nlinarith [mul_neg_of_pos_of_neg (mul_pos hr ha_pos) hθ_neg]
      exact mul_neg_of_neg_of_pos hfac hpdf
    · have hfac : 0 < θ / σ_B := div_pos hθ_pos hσB
      have hpdf : stdNormalPdf ((r + a * θ) / σ_B) - stdNormalPdf ((r - a * θ) / σ_B) < 0 := by
        rw [sub_neg, stdNormalPdf_lt_iff_sq, div_pow, div_pow,
          div_lt_div_iff_of_pos_right (sq_pos_of_pos hσB)]
        nlinarith [mul_pos (mul_pos hr ha_pos) hθ_pos]
      exact mul_neg_of_pos_of_neg hfac hpdf
  have hcomp_deriv_pos : ∀ a : ℝ, a < 1 →
      0 < deriv (fun x ↦ limitingCompositeRecall θ σ_c x r) a := fun a ha_lt1 ↦ by
    rw [(hasDerivAt_limitingCompositeRecall_of_pos θ σ_c r a).deriv]
    have h1a : 0 < 1 - a := by linarith
    rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
    · have hfac : θ / σ_c < 0 := div_neg_of_neg_of_pos hθ_neg hσc
      have hpdf : stdNormalPdf ((r - (1 - a) * θ) / σ_c) -
          stdNormalPdf ((r + (1 - a) * θ) / σ_c) < 0 := by
        rw [sub_neg, stdNormalPdf_lt_iff_sq, div_pow, div_pow,
          div_lt_div_iff_of_pos_right (sq_pos_of_pos hσc)]
        nlinarith [mul_neg_of_pos_of_neg (mul_pos hr h1a) hθ_neg]
      exact mul_pos_of_neg_of_neg hfac hpdf
    · have hfac : 0 < θ / σ_c := div_pos hθ_pos hσc
      have hpdf : 0 < stdNormalPdf ((r - (1 - a) * θ) / σ_c) -
          stdNormalPdf ((r + (1 - a) * θ) / σ_c) := by
        rw [sub_pos, stdNormalPdf_lt_iff_sq, div_pow, div_pow,
          div_lt_div_iff_of_pos_right (sq_pos_of_pos hσc)]
        nlinarith [mul_pos (mul_pos hr h1a) hθ_pos]
      exact mul_pos hfac hpdf
  have hato_anti : StrictAntiOn (fun a ↦ limitingAtomicRecall θ σ_B a r) (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ fun a ha ↦ ?_
    · exact fun a _ ↦
        (hasDerivAt_limitingAtomicRecall_of_pos θ σ_B r a).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ha
      exact hato_deriv_neg a ha.1
  have hcomp_mono : StrictMonoOn (fun a ↦ limitingCompositeRecall θ σ_c a r) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun a ha ↦ ?_
    · exact fun a _ ↦
        (hasDerivAt_limitingCompositeRecall_of_pos θ σ_c r a).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ha
      exact hcomp_deriv_pos a ha.2
  refine ⟨hato_anti, hcomp_mono, (fun a ha ↦ hato_deriv_neg a ha.1),
    (fun a ha ↦ hcomp_deriv_pos a ha.2), ?_⟩
  ext a
  rw [mem_gaussianParetoRegime_iff]
  refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
  rintro ⟨a', ha', hle_ato, hle_comp, hstrict⟩
  rcases lt_trichotomy a a' with hlt | rfl | hgt
  · exact (hato_anti ha ha' hlt).not_ge hle_ato
  · rcases hstrict with h1 | h2 <;> exact lt_irrefl _ (by assumption)
  · exact (hcomp_mono ha' ha hgt).not_ge hle_comp

/-- Degenerate zero-shift collapse ($\theta = 0$): when the rule shift vanishes, both limiting
recalls become constant in the mixing proportion $a$, and atomic recall strictly dominates
composite recall for every $r > 0$. -/
theorem limitingRecall_of_theta_eq_zero
    {σ_B σ_X r : ℝ} (hσB : 0 < σ_B) (hσX : 0 < σ_X) (hr : 0 < r) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    (∀ a : ℝ, limitingAtomicRecall 0 σ_B a r = 2 * stdNormalCdf (r / σ_B) - 1) ∧
      (∀ a : ℝ, limitingCompositeRecall 0 σ_c a r = 2 * stdNormalCdf (r / σ_c) - 1) ∧
      (∀ a : ℝ, limitingCompositeRecall 0 σ_c a r < limitingAtomicRecall 0 σ_B a r) := by
  intro σ_c
  have hσc_gt : σ_B < σ_c := by
    have hlt : σ_B ^ 2 < σ_B ^ 2 + σ_X ^ 2 := by linarith [sq_pos_of_pos hσX]
    simpa [σ_c, Real.sqrt_sq hσB.le] using Real.sqrt_lt_sqrt (sq_nonneg σ_B) hlt
  have hato : ∀ a : ℝ, limitingAtomicRecall 0 σ_B a r = 2 * stdNormalCdf (r / σ_B) - 1 :=
    fun a ↦ by simp [limitingAtomicRecall_def]; ring
  have hcomp : ∀ a : ℝ, limitingCompositeRecall 0 σ_c a r = 2 * stdNormalCdf (r / σ_c) - 1 :=
    fun a ↦ by simp [limitingCompositeRecall_def]; ring
  refine ⟨hato, hcomp, fun a ↦ ?_⟩
  rw [hato, hcomp]
  have hdiv_lt : r / σ_c < r / σ_B := div_lt_div_of_pos_left hr hσB hσc_gt
  linarith [strictMono_stdNormalCdf hdiv_lt]

/-! ### 3. Required Acceptance Radii and Optimal Mixture Lower Bound -/

/-- Minimal acceptance radius $r_{\mathrm{ato}}(a) = \inf\{r \ge 0 : \alpha^{\mathrm{ato}}(r; a)
\ge \alpha_0\}$ at which the limiting atomic recall reaches target $\alpha_0$. -/
@[nolint defsWithUnderscore]
def atomicRequiredRadius (θ σ_B α₀ a : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ α₀ ≤ limitingAtomicRecall θ σ_B a r}

/-- Definitional unfolding of `atomicRequiredRadius`. -/
theorem atomicRequiredRadius_def (θ σ_B α₀ a : ℝ) :
    atomicRequiredRadius θ σ_B α₀ a =
      sInf {r : ℝ | 0 ≤ r ∧ α₀ ≤ limitingAtomicRecall θ σ_B a r} := by rfl

/-- Minimal acceptance radius $r_{\mathrm{comp}}(a) = \inf\{r \ge 0 :
\alpha^{\mathrm{comp}}(r; a) \ge \alpha_0\}$ at which the limiting composite recall reaches target
$\alpha_0$. -/
@[nolint defsWithUnderscore]
def compositeRequiredRadius (θ σ_c α₀ a : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ α₀ ≤ limitingCompositeRecall θ σ_c a r}

/-- Definitional unfolding of `compositeRequiredRadius`. -/
theorem compositeRequiredRadius_def (θ σ_c α₀ a : ℝ) :
    compositeRequiredRadius θ σ_c α₀ a =
      sInf {r : ℝ | 0 ≤ r ∧ α₀ ≤ limitingCompositeRecall θ σ_c a r} := by rfl

/-- Duality $r_{\mathrm{comp}}(a) = r_{\mathrm{ato}}^{\sigma_c}(1 - a)$ under $a \mapsto 1 - a$. -/
theorem compositeRequiredRadius_eq_atomic (θ σ_c α₀ a : ℝ) :
    compositeRequiredRadius θ σ_c α₀ a = atomicRequiredRadius θ σ_c α₀ (1 - a) := by rfl

/-- Joint required acceptance radius $r_{\alpha_0}(a) = \max\{r_{\mathrm{ato}}(a),
r_{\mathrm{comp}}(a)\}$ achieving target recall $\alpha_0$ on both populations simultaneously. -/
@[nolint defsWithUnderscore]
def jointRequiredRadius (θ σ_B σ_c α₀ a : ℝ) : ℝ :=
  max (atomicRequiredRadius θ σ_B α₀ a) (compositeRequiredRadius θ σ_c α₀ a)

/-- Definitional unfolding of `jointRequiredRadius`. -/
theorem jointRequiredRadius_def (θ σ_B σ_c α₀ a : ℝ) :
    jointRequiredRadius θ σ_B σ_c α₀ a =
      max (atomicRequiredRadius θ σ_B α₀ a) (compositeRequiredRadius θ σ_c α₀ a) := by rfl

/-- Limiting false-positive rate $\beta_{\alpha_0}(a) = \beta(r_{\alpha_0}(a))$ incurred by mixture
proportion $a$ at joint target recall $\alpha_0$. -/
@[nolint defsWithUnderscore]
def mixtureLimitingFPR (θ σ_B σ_c α₀ a : ℝ) : ℝ :=
  limitingGaussianFPR (jointRequiredRadius θ σ_B σ_c α₀ a)

/-- Definitional unfolding of `mixtureLimitingFPR`. -/
theorem mixtureLimitingFPR_def (θ σ_B σ_c α₀ a : ℝ) :
    mixtureLimitingFPR θ σ_B σ_c α₀ a =
      limitingGaussianFPR (jointRequiredRadius θ σ_B σ_c α₀ a) := by rfl

private lemma hasDerivAt_limitingAtomicRecall_radius (θ σ a r : ℝ) :
    HasDerivAt (fun x ↦ limitingAtomicRecall θ σ a x)
      ((stdNormalPdf ((r - a * θ) / σ) + stdNormalPdf ((r + a * θ) / σ)) / σ) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - a * θ) / σ) (1 / σ) r := by
    simpa using ((hasDerivAt_id r).sub_const (a * θ)).div_const σ
  have h2 : HasDerivAt (fun x : ℝ ↦ (x + a * θ) / σ) (1 / σ) r := by
    simpa using ((hasDerivAt_id r).add_const (a * θ)).div_const σ
  have hc1 : HasDerivAt (fun x : ℝ ↦ stdNormalCdf ((x - a * θ) / σ))
      (stdNormalPdf ((r - a * θ) / σ) * (1 / σ)) r :=
    (hasDerivAt_stdNormalCdf ((r - a * θ) / σ)).comp r h1
  have hc2 : HasDerivAt (fun x : ℝ ↦ stdNormalCdf ((x + a * θ) / σ))
      (stdNormalPdf ((r + a * θ) / σ) * (1 / σ)) r :=
    (hasDerivAt_stdNormalCdf ((r + a * θ) / σ)).comp r h2
  have hsum : HasDerivAt
      (fun x : ℝ ↦ stdNormalCdf ((x - a * θ) / σ) + stdNormalCdf ((x + a * θ) / σ) - 1)
      (stdNormalPdf ((r - a * θ) / σ) * (1 / σ) + stdNormalPdf ((r + a * θ) / σ) * (1 / σ)) r :=
    (hc1.add hc2).sub_const 1
  have hfn : (fun x : ℝ ↦ limitingAtomicRecall θ σ a x) =
      fun x ↦ stdNormalCdf ((x - a * θ) / σ) + stdNormalCdf ((x + a * θ) / σ) - 1 := by
    ext x; exact limitingAtomicRecall_def θ σ a x
  rw [hfn]
  convert hsum using 1
  ring

/-- Strict monotonicity of $r \mapsto \alpha^{\mathrm{ato}}(r; a)$ on $\mathbb{R}$ when $\sigma >
0$. -/
theorem strictMono_limitingAtomicRecall_radius (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    StrictMono (fun r ↦ limitingAtomicRecall θ σ a r) := by
  refine strictMono_of_deriv_pos fun r ↦ ?_
  rw [(hasDerivAt_limitingAtomicRecall_radius θ σ a r).deriv]
  exact div_pos (add_pos (stdNormalPdf_pos _) (stdNormalPdf_pos _)) hσ

/-- Continuity of $(a, r) \mapsto \alpha^{\mathrm{ato}}(r; a)$ for all $\theta, \sigma \in
\mathbb{R}$. -/
theorem continuous_limitingAtomicRecall_uncurry (θ σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ limitingAtomicRecall θ σ p.1 p.2) := by
  have hfn : (fun p : ℝ × ℝ ↦ limitingAtomicRecall θ σ p.1 p.2) = fun p ↦
      stdNormalCdf ((p.2 - p.1 * θ) / σ) + stdNormalCdf ((p.2 + p.1 * θ) / σ) - 1 := by
    ext p; exact limitingAtomicRecall_def θ σ p.1 p.2
  rw [hfn]
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ (p.2 - p.1 * θ) / σ) :=
    (continuous_snd.sub (continuous_fst.mul continuous_const)).div_const σ
  have hc2 : Continuous (fun p : ℝ × ℝ ↦ (p.2 + p.1 * θ) / σ) :=
    (continuous_snd.add (continuous_fst.mul continuous_const)).div_const σ
  exact ((continuous_stdNormalCdf.comp hc1).add (continuous_stdNormalCdf.comp hc2)).sub
    continuous_const

/-- Upper limit $\lim_{r \to +\infty} \alpha^{\mathrm{ato}}(r; a) = 1$ for $\sigma > 0$. -/
theorem tendsto_limitingAtomicRecall_atTop (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    Tendsto (fun r ↦ limitingAtomicRecall θ σ a r) atTop (𝓝 1) := by
  have hfn : (fun r ↦ limitingAtomicRecall θ σ a r) = fun r ↦
      stdNormalCdf ((r - a * θ) / σ) + stdNormalCdf ((r + a * θ) / σ) - 1 := by
    ext r; exact limitingAtomicRecall_def θ σ a r
  rw [hfn]
  have h1 : Tendsto (fun r : ℝ ↦ (r - a * θ) / σ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-(a * θ)) tendsto_id).atTop_div_const hσ
  have h2 : Tendsto (fun r : ℝ ↦ (r + a * θ) / σ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (a * θ) tendsto_id).atTop_div_const hσ
  simpa using ((tendsto_stdNormalCdf_atTop.comp h1).add
    (tendsto_stdNormalCdf_atTop.comp h2)).sub_const (1 : ℝ)

/-- At zero radius, $\alpha^{\mathrm{ato}}(0; a) = 0$ for every $\theta, \sigma, a \in \mathbb{R}$.
-/
@[simp]
theorem limitingAtomicRecall_zero_radius (θ σ a : ℝ) :
    limitingAtomicRecall θ σ a 0 = 0 := by
  rw [limitingAtomicRecall_def, zero_sub, zero_add, neg_div, stdNormalCdf_neg]
  ring

/-- Exact root characterization of `atomicRequiredRadius`: for $\sigma > 0$ and $\alpha_0 \in
(0, 1)$, $r_{\mathrm{ato}}(a) > 0$ is the unique nonnegative radius at which
$\alpha^{\mathrm{ato}}(r; a) = \alpha_0$, and $\alpha_0 \le \alpha^{\mathrm{ato}}(r; a) \iff
r_{\mathrm{ato}}(a) \le r$ for all $r \ge 0$. -/
theorem atomicRequiredRadius_spec (θ : ℝ) {σ α₀ : ℝ} (hσ : 0 < σ)
    (hα : α₀ ∈ Set.Ioo 0 1) (a : ℝ) :
    0 < atomicRequiredRadius θ σ α₀ a ∧
      limitingAtomicRecall θ σ a (atomicRequiredRadius θ σ α₀ a) = α₀ ∧
      ∀ r : ℝ, 0 ≤ r →
        (α₀ ≤ limitingAtomicRecall θ σ a r ↔ atomicRequiredRadius θ σ α₀ a ≤ r) := by
  have hmono := strictMono_limitingAtomicRecall_radius θ hσ a
  have hcont : Continuous (fun r ↦ limitingAtomicRecall θ σ a r) :=
    (continuous_limitingAtomicRecall_uncurry θ σ).comp (continuous_const.prodMk continuous_id)
  have h0 : limitingAtomicRecall θ σ a 0 = 0 := limitingAtomicRecall_zero_radius θ σ a
  have htop := tendsto_limitingAtomicRecall_atTop θ hσ a
  obtain ⟨R, hR_pos, hR_gt⟩ : ∃ R : ℝ, 0 ≤ R ∧ α₀ ≤ limitingAtomicRecall θ σ a R := by
    obtain ⟨R₀, hR₀⟩ := (htop.eventually (eventually_gt_nhds hα.2)).exists_forall_of_atTop
    exact ⟨max R₀ 0, le_max_right _ _, (hR₀ (max R₀ 0) (le_max_left _ _)).le⟩
  have hmem_Icc : α₀ ∈ Set.Icc (limitingAtomicRecall θ σ a 0) (limitingAtomicRecall θ σ a R) :=
    ⟨by linarith [hα.1, h0], hR_gt⟩
  obtain ⟨r₀, hr₀_Icc, hr₀_eq⟩ := intermediate_value_Icc hR_pos hcont.continuousOn hmem_Icc
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_Icc.1 with rfl | hpos
    · linarith [hα.1, h0, hr₀_eq]
    · exact hpos
  have hset_eq : {r : ℝ | 0 ≤ r ∧ α₀ ≤ limitingAtomicRecall θ σ a r} = Set.Ici r₀ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨_, hge⟩ ↦ ?_, fun hle ↦ ⟨hr₀_pos.le.trans hle, ?_⟩⟩
    · rw [← hr₀_eq] at hge
      exact hmono.le_iff_le.mp hge
    · rw [← hr₀_eq]
      exact hmono.monotone hle
  have hsInf : atomicRequiredRadius θ σ α₀ a = r₀ := by
    rw [atomicRequiredRadius_def, hset_eq, csInf_Ici]
  rw [hsInf]
  refine ⟨hr₀_pos, hr₀_eq, fun r _ ↦ ?_⟩
  rw [← hr₀_eq]
  exact hmono.le_iff_le

/-- Exact root characterization of `compositeRequiredRadius` via duality. -/
theorem compositeRequiredRadius_spec (θ : ℝ) {σ_c α₀ : ℝ} (hσc : 0 < σ_c)
    (hα : α₀ ∈ Set.Ioo 0 1) (a : ℝ) :
    0 < compositeRequiredRadius θ σ_c α₀ a ∧
      limitingCompositeRecall θ σ_c a (compositeRequiredRadius θ σ_c α₀ a) = α₀ ∧
      ∀ r : ℝ, 0 ≤ r →
        (α₀ ≤ limitingCompositeRecall θ σ_c a r ↔ compositeRequiredRadius θ σ_c α₀ a ≤ r) := by
  simpa only [compositeRequiredRadius_eq_atomic,
    limitingCompositeRecall_eq_limitingAtomicRecall] using
    atomicRequiredRadius_spec θ hσc hα (1 - a)

/-- Continuity of $a \mapsto r_{\mathrm{ato}}(a)$ on $\mathbb{R}$ when $\sigma > 0$ and $\alpha_0
\in (0, 1)$. -/
theorem continuous_atomicRequiredRadius (θ : ℝ) {σ α₀ : ℝ} (hσ : 0 < σ)
    (hα : α₀ ∈ Set.Ioo 0 1) :
    Continuous (fun a ↦ atomicRequiredRadius θ σ α₀ a) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hr₀_pos, hr₀_eq, _⟩ := atomicRequiredRadius_spec θ hσ hα a₀
  set r₀ := atomicRequiredRadius θ σ α₀ a₀
  set r_lo := max 0 (r₀ - ε / 2)
  set r_hi := r₀ + ε / 2
  have hlo_lt : r_lo < r₀ := max_lt hr₀_pos (by linarith)
  have hhi_gt : r₀ < r_hi := by dsimp [r_hi]; linarith
  have hval_lo : limitingAtomicRecall θ σ a₀ r_lo < α₀ := by
    rw [← hr₀_eq]; exact strictMono_limitingAtomicRecall_radius θ hσ a₀ hlo_lt
  have hval_hi : α₀ < limitingAtomicRecall θ σ a₀ r_hi := by
    rw [← hr₀_eq]; exact strictMono_limitingAtomicRecall_radius θ hσ a₀ hhi_gt
  have hcont_lo : ContinuousAt (fun a ↦ limitingAtomicRecall θ σ a r_lo) a₀ :=
    ((continuous_limitingAtomicRecall_uncurry θ σ).comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have hcont_hi : ContinuousAt (fun a ↦ limitingAtomicRecall θ σ a r_hi) a₀ :=
    ((continuous_limitingAtomicRecall_uncurry θ σ).comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have hev := (hcont_lo.eventually (eventually_lt_nhds hval_lo)).and
    (hcont_hi.eventually (eventually_gt_nhds hval_hi))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun a ha ↦ ?_⟩
  obtain ⟨ha_lo, ha_hi⟩ := hball ha
  obtain ⟨hra_pos, hra_eq, hra_iff⟩ := atomicRequiredRadius_spec θ hσ hα a
  have hle_hi : atomicRequiredRadius θ σ α₀ a ≤ r_hi :=
    (hra_iff r_hi (by dsimp [r_hi]; linarith)).mp ha_hi.le
  have hgt_lo : r_lo < atomicRequiredRadius θ σ α₀ a := by
    by_contra hle
    push Not at hle
    have := (hra_iff r_lo (le_max_left 0 _)).mpr hle
    linarith
  have hgt_sub : r₀ - ε / 2 < atomicRequiredRadius θ σ α₀ a :=
    (le_max_right 0 (r₀ - ε / 2)).trans_lt hgt_lo
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by dsimp [r_hi] at hle_hi; linarith, by dsimp [r_hi] at hle_hi; linarith⟩

/-- Continuity of $a \mapsto r_{\mathrm{comp}}(a)$ on $\mathbb{R}$ when $\sigma_c > 0$ and
$\alpha_0 \in (0, 1)$. -/
theorem continuous_compositeRequiredRadius (θ : ℝ) {σ_c α₀ : ℝ} (hσc : 0 < σ_c)
    (hα : α₀ ∈ Set.Ioo 0 1) :
    Continuous (fun a ↦ compositeRequiredRadius θ σ_c α₀ a) := by
  have hfn : (fun a ↦ compositeRequiredRadius θ σ_c α₀ a) =
      (fun b ↦ atomicRequiredRadius θ σ_c α₀ b) ∘ fun a ↦ 1 - a := rfl
  rw [hfn]
  exact (continuous_atomicRequiredRadius θ hσc hα).comp (continuous_const.sub continuous_id)

/-- Continuity of $a \mapsto \beta_{\alpha_0}(a)$ on $\mathbb{R}$ when $\sigma_B, \sigma_c > 0$ and
$\alpha_0 \in (0, 1)$. -/
theorem continuous_mixtureLimitingFPR (θ : ℝ) {σ_B σ_c α₀ : ℝ}
    (hσB : 0 < σ_B) (hσc : 0 < σ_c) (hα : α₀ ∈ Set.Ioo 0 1) :
    Continuous (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) := by
  have hrad : Continuous (fun a ↦ jointRequiredRadius θ σ_B σ_c α₀ a) :=
    (continuous_atomicRequiredRadius θ hσB hα).max (continuous_compositeRequiredRadius θ hσc hα)
  have hfpr : Continuous limitingGaussianFPR :=
    ((continuous_const.mul continuous_stdNormalCdf).sub continuous_const)
  exact hfpr.comp hrad

/-- Attainment of an optimal mixture $a_* \in [0, 1]$ minimizing $\beta_{\alpha_0}(a)$ on $[0, 1]$.
-/
theorem exists_isMinOn_mixtureLimitingFPR (θ : ℝ) {σ_B σ_c α₀ : ℝ}
    (hσB : 0 < σ_B) (hσc : 0 < σ_c) (hα : α₀ ∈ Set.Ioo 0 1) :
    ∃ a_star ∈ Set.Icc 0 1, IsMinOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a)
      (Set.Icc 0 1) a_star :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuous_mixtureLimitingFPR θ hσB hσc hα).continuousOn

/-- Mixture-independent lower bound on any radius achieving target recall $\alpha_0 \in (0, 1)$ on
both atomic and composite populations simultaneously:
$r \ge \frac{|\theta|}{2} + \frac{\sigma_B + \sigma_c}{2} \Phi^{-1}(\alpha_0)$ (in particular, for
$\theta > 0$, $r \ge \frac{\theta}{2} + \frac{\sigma_B + \sigma_c}{2} \Phi^{-1}(\alpha_0)$). -/
theorem radius_lower_bound_of_recalls_ge
    (θ : ℝ) {σ_B σ_c α₀ a r : ℝ}
    (hσB : 0 < σ_B) (hσc : 0 < σ_c) (hα : α₀ ∈ Set.Ioo 0 1)
    (hato : α₀ ≤ limitingAtomicRecall θ σ_B a r)
    (hcomp : α₀ ≤ limitingCompositeRecall θ σ_c a r) :
    θ / 2 + (σ_B + σ_c) / 2 * stdNormalQuantile α₀ ≤ r := by
  have hphi_ato : α₀ ≤ stdNormalCdf ((r - a * θ) / σ_B) := by
    have hlt1 : stdNormalCdf ((r + a * θ) / σ_B) ≤ 1 := stdNormalCdf_le_one _
    rw [limitingAtomicRecall_def] at hato
    linarith
  have hphi_comp : α₀ ≤ stdNormalCdf ((r - (1 - a) * θ) / σ_c) := by
    have hlt1 : stdNormalCdf ((r + (1 - a) * θ) / σ_c) ≤ 1 := stdNormalCdf_le_one _
    rw [limitingCompositeRecall_def] at hcomp
    linarith
  have hq_ato : stdNormalQuantile α₀ ≤ (r - a * θ) / σ_B :=
    (stdNormalQuantile_le_stdNormalCdf_iff hα).mpr hphi_ato
  have hq_comp : stdNormalQuantile α₀ ≤ (r - (1 - a) * θ) / σ_c :=
    (stdNormalQuantile_le_stdNormalCdf_iff hα).mpr hphi_comp
  have hr1 : a * θ + σ_B * stdNormalQuantile α₀ ≤ r := by
    have := (le_div_iff₀ hσB).mp hq_ato; linarith
  have hr2 : (1 - a) * θ + σ_c * stdNormalQuantile α₀ ≤ r := by
    have := (le_div_iff₀ hσc).mp hq_comp; linarith
  linarith

/-- Pointwise mixture-independent lower bound on the limiting false-positive rate
$\beta_{\alpha_0}(a)$ for every mixing proportion $a \in [0, 1]$. -/
theorem optimalMixtureRecall_pointwise
    (θ : ℝ) {σ_B σ_X α₀ : ℝ}
    (hσB : 0 < σ_B) (hσX : 0 < σ_X) (hα : α₀ ∈ Set.Ioo (1 / 2) 1) (a : ℝ) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    2 * stdNormalCdf (θ / 2 + (σ_B + σ_c) / 2 * stdNormalQuantile α₀) - 1 ≤
      mixtureLimitingFPR θ σ_B σ_c α₀ a := by
  intro σ_c
  have hσc : 0 < σ_c := Real.sqrt_pos.mpr (by positivity)
  have hα01 : α₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  set r_star := jointRequiredRadius θ σ_B σ_c α₀ a
  obtain ⟨hr_ato_pos, _, hr_ato_iff⟩ := atomicRequiredRadius_spec θ hσB hα01 a
  obtain ⟨_, _, hr_comp_iff⟩ := compositeRequiredRadius_spec θ hσc hα01 a
  have hr_nonneg : 0 ≤ r_star := hr_ato_pos.le.trans (le_max_left _ _)
  have hato_ge : α₀ ≤ limitingAtomicRecall θ σ_B a r_star :=
    (hr_ato_iff r_star hr_nonneg).mpr (le_max_left _ _)
  have hcomp_ge : α₀ ≤ limitingCompositeRecall θ σ_c a r_star :=
    (hr_comp_iff r_star hr_nonneg).mpr (le_max_right _ _)
  have hr_lb := radius_lower_bound_of_recalls_ge θ hσB hσc hα01 hato_ge hcomp_ge
  rw [mixtureLimitingFPR_def, limitingGaussianFPR_def]
  linarith [strictMono_stdNormalCdf.monotone hr_lb]

/-- Optimal mixture recall lower bound: for $\theta \in \mathbb{R}$, $\sigma_B, \sigma_X > 0$, and
target recall $\alpha_0 \in (1 / 2, 1)$, $\beta_{\alpha_0}(a)$ attains its minimum on $[0, 1]$ and
$\min_{a \in [0, 1]} \beta_{\alpha_0}(a) \ge 2 \Phi(\theta / 2 + (\sigma_B + \sigma_c) / 2
\cdot \Phi^{-1}(\alpha_0)) - 1$. -/
theorem optimalMixtureRecall
    (θ : ℝ) {σ_B σ_X α₀ : ℝ} (hσB : 0 < σ_B) (hσX : 0 < σ_X)
    (hα : α₀ ∈ Set.Ioo (1 / 2) 1) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    ∃ a_star ∈ Set.Icc 0 1,
      IsMinOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc 0 1) a_star ∧
      2 * stdNormalCdf (θ / 2 + (σ_B + σ_c) / 2 * stdNormalQuantile α₀) - 1 ≤
        mixtureLimitingFPR θ σ_B σ_c α₀ a_star := by
  intro σ_c
  have hσc : 0 < σ_c := Real.sqrt_pos.mpr (by positivity)
  have hα01 : α₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨a_star, ha_mem, ha_min⟩ := exists_isMinOn_mixtureLimitingFPR θ hσB hσc hα01
  exact ⟨a_star, ha_mem, ha_min, optimalMixtureRecall_pointwise θ hσB hσX hα a_star⟩

/-! ### 4. Monotonicity of Required Radii and Composite-Dominance Characterization -/

/-- Strict monotonicity of $a \mapsto r_{\mathrm{ato}}(a)$ on $[0, 1]$ when $\theta \ne 0$,
$\sigma_B > 0$, and $\alpha_0 \in (0, 1)$. -/
theorem strictMonoOn_atomicRequiredRadius
    {θ σ_B α₀ : ℝ} (hθ : θ ≠ 0) (hσB : 0 < σ_B) (hα : α₀ ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun a ↦ atomicRequiredRadius θ σ_B α₀ a) (Set.Icc 0 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  dsimp only
  obtain ⟨hr₂_pos, hr₂_eq, _⟩ := atomicRequiredRadius_spec θ hσB hα a₂
  obtain ⟨_, hr₁_eq, _⟩ := atomicRequiredRadius_spec θ hσB hα a₁
  have hanti := (gaussianRecallTradeoff hθ hσB one_pos hr₂_pos).1
  have hrecall_gt : limitingAtomicRecall θ σ_B a₂ (atomicRequiredRadius θ σ_B α₀ a₂) <
      limitingAtomicRecall θ σ_B a₁ (atomicRequiredRadius θ σ_B α₀ a₂) :=
    hanti ha₁ ha₂ hlt
  have hcmp : limitingAtomicRecall θ σ_B a₁ (atomicRequiredRadius θ σ_B α₀ a₁) <
      limitingAtomicRecall θ σ_B a₁ (atomicRequiredRadius θ σ_B α₀ a₂) := by
    linarith [hr₁_eq, hr₂_eq, hrecall_gt]
  exact (strictMono_limitingAtomicRecall_radius θ hσB a₁).lt_iff_lt.mp hcmp

/-- Strict antotonicity of $a \mapsto r_{\mathrm{comp}}(a)$ on $[0, 1]$ when $\theta \ne 0$,
$\sigma_c > 0$, and $\alpha_0 \in (0, 1)$. -/
theorem strictAntiOn_compositeRequiredRadius
    {θ σ_c α₀ : ℝ} (hθ : θ ≠ 0) (hσc : 0 < σ_c) (hα : α₀ ∈ Set.Ioo 0 1) :
    StrictAntiOn (fun a ↦ compositeRequiredRadius θ σ_c α₀ a) (Set.Icc 0 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  dsimp only
  rw [compositeRequiredRadius_eq_atomic, compositeRequiredRadius_eq_atomic]
  exact strictMonoOn_atomicRequiredRadius hθ hσc hα
    ⟨by linarith [ha₂.2], by linarith [ha₂.1]⟩
    ⟨by linarith [ha₁.2], by linarith [ha₁.1]⟩
    (by linarith)

/-- At the balanced mixture $a = 1 / 2$, when $\sigma_B, \sigma_X > 0$ and $\alpha_0 \in
(1 / 2, 1)$, the composite required radius strictly exceeds the atomic required radius:
$r_{\mathrm{comp}}(1 / 2) > r_{\mathrm{ato}}(1 / 2)$. -/
theorem atomicRequiredRadius_half_lt_compositeRequiredRadius_half
    (θ : ℝ) {σ_B σ_X α₀ : ℝ} (hσB : 0 < σ_B) (hσX : 0 < σ_X) (hα : α₀ ∈ Set.Ioo (1 / 2) 1) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    atomicRequiredRadius θ σ_B α₀ (1 / 2) < compositeRequiredRadius θ σ_c α₀ (1 / 2) := by
  intro σ_c
  have hσc_gt : σ_B < σ_c := by
    have hlt : σ_B ^ 2 < σ_B ^ 2 + σ_X ^ 2 := by linarith [sq_pos_of_pos hσX]
    simpa [σ_c, Real.sqrt_sq hσB.le] using Real.sqrt_lt_sqrt (sq_nonneg σ_B) hlt
  have hσc : 0 < σ_c := lt_trans hσB hσc_gt
  have hα01 : α₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  obtain ⟨hr_ato_pos, hr_ato_eq, _⟩ := atomicRequiredRadius_spec θ hσB hα01 (1 / 2)
  obtain ⟨_, hr_comp_eq, _⟩ := compositeRequiredRadius_spec θ hσc hα01 (1 / 2)
  set r₁ := atomicRequiredRadius θ σ_B α₀ (1 / 2)
  set μ : ℝ := (1 / 2 : ℝ) * θ
  have hpos_minus : 0 < r₁ - μ := by
    have hphi : 1 / 2 < stdNormalCdf ((r₁ - μ) / σ_B) := by
      have hle1 : stdNormalCdf ((r₁ + μ) / σ_B) ≤ 1 := stdNormalCdf_le_one _
      have heq := hr_ato_eq
      rw [limitingAtomicRecall_def] at heq
      dsimp [r₁, μ] at heq ⊢
      linarith [hα.1]
    rw [← stdNormalCdf_zero] at hphi
    have hdiv_pos : 0 < (r₁ - μ) / σ_B := strictMono_stdNormalCdf.lt_iff_lt.mp hphi
    exact (div_pos_iff_of_pos_right hσB).mp hdiv_pos
  have hpos_plus : 0 < r₁ + μ := by
    have hphi : 1 / 2 < stdNormalCdf ((r₁ + μ) / σ_B) := by
      have hle1 : stdNormalCdf ((r₁ - μ) / σ_B) ≤ 1 := stdNormalCdf_le_one _
      have heq := hr_ato_eq
      rw [limitingAtomicRecall_def] at heq
      dsimp [r₁, μ] at heq ⊢
      linarith [hα.1]
    rw [← stdNormalCdf_zero] at hphi
    have hdiv_pos : 0 < (r₁ + μ) / σ_B := strictMono_stdNormalCdf.lt_iff_lt.mp hphi
    exact (div_pos_iff_of_pos_right hσB).mp hdiv_pos
  have hlt1 : (r₁ - μ) / σ_c < (r₁ - μ) / σ_B := div_lt_div_of_pos_left hpos_minus hσB hσc_gt
  have hlt2 : (r₁ + μ) / σ_c < (r₁ + μ) / σ_B := div_lt_div_of_pos_left hpos_plus hσB hσc_gt
  have hcomp_lt_ato : limitingCompositeRecall θ σ_c (1 / 2) r₁ < α₀ := by
    rw [← hr_ato_eq, limitingCompositeRecall_def, limitingAtomicRecall_def]
    have h1mc : (1 - (1 / 2 : ℝ)) * θ = μ := by dsimp [μ]; ring
    have hhalf : (1 / 2 : ℝ) * θ = μ := rfl
    rw [h1mc, hhalf]
    linarith [strictMono_stdNormalCdf hlt1, strictMono_stdNormalCdf hlt2]
  rw [← hr_comp_eq, limitingCompositeRecall_eq_limitingAtomicRecall,
    limitingCompositeRecall_eq_limitingAtomicRecall] at hcomp_lt_ato
  exact (strictMono_limitingAtomicRecall_radius θ hσc (1 - 1 / 2)).lt_iff_lt.mp hcomp_lt_ato

private lemma strictMono_limitingGaussianFPR : StrictMono limitingGaussianFPR := fun _ _ hlt ↦ by
  rw [limitingGaussianFPR_def, limitingGaussianFPR_def]
  linarith [strictMono_stdNormalCdf hlt]

/-- Interior optimal-mixture regime: if $r_{\mathrm{comp}}(1) < r_{\mathrm{ato}}(1)$ (under
$\theta > 0$, $\sigma_B, \sigma_X > 0$, $\alpha_0 \in (1 / 2, 1)$), then there exists a unique
$a_* \in (0, 1)$ with $r_{\mathrm{ato}}(a_*) = r_{\mathrm{comp}}(a_*)$; moreover $1 / 2 < a_*$,
$\beta_{\alpha_0}$ is strictly decreasing on $[0, a_*]$ and strictly increasing on $[a_*, 1]$, and
$a_*$ is the unique global minimizer of $\beta_{\alpha_0}$ on $[0, 1]$. -/
theorem interior_optimal_mixture_of_lt
    {θ σ_B σ_X α₀ : ℝ} (hθ : 0 < θ) (hσB : 0 < σ_B) (hσX : 0 < σ_X)
    (hα : α₀ ∈ Set.Ioo (1 / 2) 1)
    (h1_lt : compositeRequiredRadius θ (Real.sqrt (σ_B ^ 2 + σ_X ^ 2)) α₀ 1 <
      atomicRequiredRadius θ σ_B α₀ 1) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    ∃! a_star : ℝ, a_star ∈ Set.Ioo 0 1 ∧
      atomicRequiredRadius θ σ_B α₀ a_star = compositeRequiredRadius θ σ_c α₀ a_star ∧
      1 / 2 < a_star ∧
      StrictAntiOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc 0 a_star) ∧
      StrictMonoOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc a_star 1) ∧
      ∀ a ∈ Set.Icc 0 1, a ≠ a_star →
        mixtureLimitingFPR θ σ_B σ_c α₀ a_star < mixtureLimitingFPR θ σ_B σ_c α₀ a := by
  intro σ_c
  have hσc : 0 < σ_c := Real.sqrt_pos.mpr (by positivity)
  have hα01 : α₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  have hmono_ato := strictMonoOn_atomicRequiredRadius hθ.ne' hσB hα01
  have hanti_comp := strictAntiOn_compositeRequiredRadius hθ.ne' hσc hα01
  have hhalf_lt := atomicRequiredRadius_half_lt_compositeRequiredRadius_half θ hσB hσX hα
  set diff : ℝ → ℝ := fun a ↦
    atomicRequiredRadius θ σ_B α₀ a - compositeRequiredRadius θ σ_c α₀ a
  have hdiff_cont : Continuous diff :=
    (continuous_atomicRequiredRadius θ hσB hα01).sub
      (continuous_compositeRequiredRadius θ hσc hα01)
  have hdiff_mono : StrictMonoOn diff (Set.Icc 0 1) := fun a₁ ha₁ a₂ ha₂ hlt ↦ by
    dsimp [diff]
    linarith [hmono_ato ha₁ ha₂ hlt, hanti_comp ha₁ ha₂ hlt]
  have hdiff_half : diff (1 / 2) < 0 := sub_neg.mpr hhalf_lt
  have hdiff_one : 0 < diff 1 := sub_pos.mpr h1_lt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (diff (1 / 2)) (diff 1) := ⟨hdiff_half.le, hdiff_one.le⟩
  obtain ⟨a_star, ha_Icc, ha_eq0⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hdiff_cont.continuousOn h0_mem
  have ha_gt_half : 1 / 2 < a_star := by
    rcases eq_or_lt_of_le ha_Icc.1 with h_eq | hlt
    · exfalso; rw [← h_eq] at ha_eq0; linarith [hdiff_half]
    · exact hlt
  have ha_lt_one : a_star < 1 := by
    rcases eq_or_lt_of_le ha_Icc.2 with rfl | hlt
    · exfalso; linarith [hdiff_one, ha_eq0]
    · exact hlt
  have ha_Ioo : a_star ∈ Set.Ioo 0 1 := ⟨by linarith, ha_lt_one⟩
  have ha_bal : atomicRequiredRadius θ σ_B α₀ a_star = compositeRequiredRadius θ σ_c α₀ a_star :=
    sub_eq_zero.mp ha_eq0
  have hanti_fpr : StrictAntiOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a)
      (Set.Icc 0 a_star) := by
    intro a₁ ha₁ a₂ ha₂ hlt
    dsimp only
    have ha₁01 : a₁ ∈ Set.Icc 0 1 := ⟨ha₁.1, ha₁.2.trans ha_Ioo.2.le⟩
    have ha₂01 : a₂ ∈ Set.Icc 0 1 := ⟨ha₂.1, ha₂.2.trans ha_Ioo.2.le⟩
    have hle1 : diff a₁ ≤ 0 := by
      rw [← ha_eq0]
      exact hdiff_mono.monotoneOn ha₁01 ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩ (lt_of_lt_of_le hlt ha₂.2).le
    have hle2 : diff a₂ ≤ 0 := by
      rw [← ha_eq0]
      exact hdiff_mono.monotoneOn ha₂01 ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩ ha₂.2
    have hmax1 : jointRequiredRadius θ σ_B σ_c α₀ a₁ = compositeRequiredRadius θ σ_c α₀ a₁ :=
      max_eq_right (sub_nonpos.mp hle1)
    have hmax2 : jointRequiredRadius θ σ_B σ_c α₀ a₂ = compositeRequiredRadius θ σ_c α₀ a₂ :=
      max_eq_right (sub_nonpos.mp hle2)
    rw [mixtureLimitingFPR_def, mixtureLimitingFPR_def, hmax1, hmax2]
    exact strictMono_limitingGaussianFPR (hanti_comp ha₁01 ha₂01 hlt)
  have hmono_fpr : StrictMonoOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a)
      (Set.Icc a_star 1) := by
    intro a₁ ha₁ a₂ ha₂ hlt
    dsimp only
    have ha₁01 : a₁ ∈ Set.Icc 0 1 := ⟨ha_Ioo.1.le.trans ha₁.1, ha₁.2⟩
    have ha₂01 : a₂ ∈ Set.Icc 0 1 := ⟨ha_Ioo.1.le.trans ha₂.1, ha₂.2⟩
    have hge1 : 0 ≤ diff a₁ := by
      rw [← ha_eq0]
      exact hdiff_mono.monotoneOn ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩ ha₁01 ha₁.1
    have hge2 : 0 ≤ diff a₂ := by
      rw [← ha_eq0]
      exact hdiff_mono.monotoneOn ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩ ha₂01 (ha₁.1.trans hlt.le)
    have hmax1 : jointRequiredRadius θ σ_B σ_c α₀ a₁ = atomicRequiredRadius θ σ_B α₀ a₁ :=
      max_eq_left (sub_nonneg.mp hge1)
    have hmax2 : jointRequiredRadius θ σ_B σ_c α₀ a₂ = atomicRequiredRadius θ σ_B α₀ a₂ :=
      max_eq_left (sub_nonneg.mp hge2)
    rw [mixtureLimitingFPR_def, mixtureLimitingFPR_def, hmax1, hmax2]
    exact strictMono_limitingGaussianFPR (hmono_ato ha₁01 ha₂01 hlt)
  have huniq_min : ∀ a ∈ Set.Icc 0 1, a ≠ a_star →
      mixtureLimitingFPR θ σ_B σ_c α₀ a_star < mixtureLimitingFPR θ σ_B σ_c α₀ a := by
    intro a ha hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti_fpr ⟨ha.1, hlt.le⟩ ⟨ha_Ioo.1.le, le_rfl⟩ hlt
    · exact hmono_fpr ⟨le_rfl, ha_Ioo.2.le⟩ ⟨hgt.le, ha.2⟩ hgt
  refine ⟨a_star, ⟨ha_Ioo, ha_bal, ha_gt_half, hanti_fpr, hmono_fpr, huniq_min⟩, ?_⟩
  rintro y ⟨hy_Ioo, hy_bal, _, _, _, _⟩
  have hy_diff : diff y = 0 := sub_eq_zero.mpr hy_bal
  exact hdiff_mono.injOn ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩
    (hy_diff.trans ha_eq0.symm)

/-- Boundary optimal-mixture regime: if $r_{\mathrm{ato}}(1) \le r_{\mathrm{comp}}(1)$ (under
$\theta > 0$, $\sigma_B, \sigma_X > 0$, $\alpha_0 \in (0, 1)$), then $\beta_{\alpha_0}$ is strictly
decreasing on $[0, 1]$ and its unique minimizer on $[0, 1]$ is pure composite training $a_* = 1$
(in particular $1 / 2 < a_*$). -/
theorem boundary_optimal_mixture_of_le
    {θ σ_B σ_X α₀ : ℝ} (hθ : 0 < θ) (hσB : 0 < σ_B) (hσX : 0 < σ_X)
    (hα : α₀ ∈ Set.Ioo 0 1)
    (h1_le : atomicRequiredRadius θ σ_B α₀ 1 ≤
      compositeRequiredRadius θ (Real.sqrt (σ_B ^ 2 + σ_X ^ 2)) α₀ 1) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    StrictAntiOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc 0 1) ∧
      ∀ a ∈ Set.Icc 0 1, a ≠ 1 →
        mixtureLimitingFPR θ σ_B σ_c α₀ 1 < mixtureLimitingFPR θ σ_B σ_c α₀ a := by
  intro σ_c
  have hσc : 0 < σ_c := Real.sqrt_pos.mpr (by positivity)
  have hmono_ato := strictMonoOn_atomicRequiredRadius hθ.ne' hσB hα
  have hanti_comp := strictAntiOn_compositeRequiredRadius hθ.ne' hσc hα
  have hmax_eq : ∀ a ∈ Set.Icc 0 1,
      jointRequiredRadius θ σ_B σ_c α₀ a = compositeRequiredRadius θ σ_c α₀ a := by
    intro a ha
    have h1 : atomicRequiredRadius θ σ_B α₀ a ≤ atomicRequiredRadius θ σ_B α₀ 1 :=
      hmono_ato.monotoneOn ha ⟨zero_le_one, le_rfl⟩ ha.2
    have h2 : compositeRequiredRadius θ σ_c α₀ 1 ≤ compositeRequiredRadius θ σ_c α₀ a :=
      hanti_comp.antitoneOn ha ⟨zero_le_one, le_rfl⟩ ha.2
    exact max_eq_right (h1.trans (h1_le.trans h2))
  have hanti_fpr : StrictAntiOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc 0 1) := by
    intro a₁ ha₁ a₂ ha₂ hlt
    dsimp only
    rw [mixtureLimitingFPR_def, mixtureLimitingFPR_def, hmax_eq a₁ ha₁, hmax_eq a₂ ha₂]
    exact strictMono_limitingGaussianFPR (hanti_comp ha₁ ha₂ hlt)
  refine ⟨hanti_fpr, fun a ha hne ↦ ?_⟩
  have hlt : a < 1 := lt_of_le_of_ne ha.2 hne
  exact hanti_fpr ha ⟨zero_le_one, le_rfl⟩ hlt

/-- Complete characterization of the unique optimal mixture $a_* \in [0, 1]$ minimizing the
limiting false-positive rate $\beta_{\alpha_0}(a)$ for $\theta > 0$, $\sigma_B, \sigma_X > 0$, and
$\alpha_0 \in (1 / 2, 1)$: there is a unique minimizer $a_* \in [0, 1]$, and in every case
$1 / 2 < a_*$ (composite facts receive strictly more than half of the optimal training mixture). -/
theorem remark_optimal_mixture
    {θ σ_B σ_X α₀ : ℝ} (hθ : 0 < θ) (hσB : 0 < σ_B) (hσX : 0 < σ_X)
    (hα : α₀ ∈ Set.Ioo (1 / 2) 1) :
    let σ_c : ℝ := Real.sqrt (σ_B ^ 2 + σ_X ^ 2)
    ∃! a_star : ℝ, a_star ∈ Set.Icc 0 1 ∧
      IsMinOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc 0 1) a_star ∧
      1 / 2 < a_star := by
  intro σ_c
  have hα01 : α₀ ∈ Set.Ioo 0 1 := ⟨by linarith [hα.1], hα.2⟩
  rcases lt_or_ge (compositeRequiredRadius θ σ_c α₀ 1)
      (atomicRequiredRadius θ σ_B α₀ 1) with hlt | hle
  · obtain ⟨a_star, ⟨ha_Ioo, _, ha_gt_half, _, _, huniq_min⟩, _⟩ :=
      interior_optimal_mixture_of_lt hθ hσB hσX hα hlt
    have ha_Icc : a_star ∈ Set.Icc 0 1 := ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩
    have hisMin : IsMinOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc 0 1) a_star := by
      intro a ha
      rcases eq_or_ne a a_star with rfl | hne
      · exact le_rfl
      · exact (huniq_min a ha hne).le
    refine ⟨a_star, ⟨ha_Icc, hisMin, ha_gt_half⟩, ?_⟩
    rintro y ⟨hy_Icc, hy_min, _⟩
    by_contra hne
    exact (huniq_min y hy_Icc hne).not_ge (hy_min ha_Icc)
  · obtain ⟨_, huniq1⟩ := boundary_optimal_mixture_of_le hθ hσB hσX hα01 hle
    have h1_Icc : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hisMin : IsMinOn (fun a ↦ mixtureLimitingFPR θ σ_B σ_c α₀ a) (Set.Icc 0 1) 1 := by
      intro a ha
      rcases eq_or_ne a 1 with rfl | hne
      · exact le_rfl
      · exact (huniq1 a ha hne).le
    refine ⟨1, ⟨h1_Icc, hisMin, by norm_num⟩, ?_⟩
    rintro y ⟨hy_Icc, hy_min, _⟩
    by_contra hne
    exact (huniq1 y hy_Icc hne).not_ge (hy_min h1_Icc)

end Papers.arxiv_2610_16233
