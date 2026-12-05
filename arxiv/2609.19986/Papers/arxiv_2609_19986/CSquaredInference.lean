module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makito Oku, "Revisiting the Brunner-Munzel
   test from the viewpoint of local linear approximation", arXiv:2609.19986 (2026),
   https://arxiv.org/abs/2609.19986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_19986.CSquaredTest
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# The Schüürhuis–Konietschke–Brunner $C^2$ Test Statistic, $p$-Value, and Confidence Interval $I_3$

Formalizes the test statistics, two-tailed standard-normal $p$-value, and quadratic-inversion
confidence interval $I_3$ in Section 3 ("The $C^2$ test", `main.tex`, lines 219–244) of Makito
Oku, *Revisiting the Brunner-Munzel test from the viewpoint of local linear approximation*
(`arXiv:2609.19986`):

1. **$C^2$ and $C$ test statistics and two-tailed normal $p$-value**
   (`Papers.arxiv_2609_19986.cSquaredStat`, `Papers.arxiv_2609_19986.cSquaredStatWithFallback`,
   `Papers.arxiv_2609_19986.cStat`, `Papers.arxiv_2609_19986.cStat_sq`,
   `Papers.arxiv_2609_19986.gaussianSurvival`, `Papers.arxiv_2609_19986.cSquaredPValue`,
   `Papers.arxiv_2609_19986.cSquaredPValue_mem_Ioc`): including the
   $\tilde{s} = 0 \mapsto \min(n, m)$ fallback on line 223.
2. **Score-inversion confidence interval $I_3$** (`Papers.arxiv_2609_19986.cSquaredConfIntAt`,
   `Papers.arxiv_2609_19986.cSquaredConfInt`,
   `Papers.arxiv_2609_19986.cSquaredConfIntAt_subset_Icc`,
   `Papers.arxiv_2609_19986.cSquaredConfInt_subset_Icc`): range containment $I_3 \subseteq [0, 1]$
   and point-estimate inclusion $\hat{\theta} \in I_3$ for $n, m \ge 2$ and $0 < \hat{\theta} < 1$.
3. **Source statement discrepancy on line 240 (`p < 0.05 ↔ 1 / 2 ∉ I₃`) and sharp repair**:
   - Under `1.96 = 49 / 25` in , $1 / 2 \notin I_3 \iff C^2 > 1.96^2$, whereas
     $p = 2 S(|C|) < 0.05 \iff |C| > \Phi^{-1}(0.975) \approx 1.9599639845$.
   - Two compiling counterexamples on genuine samples with $\min(n, m) \ge 15$ and
     $0 < \hat{\theta} < 1$ (`README.md`, `## Formalization Notes`):
     `counterexample_cSquared_fallback_tie_pValue_vs_confInt` ($n = m = 15$, all ties) and
     `counterexample_cSquared_posVar_noTies_pValue_vs_confInt` ($n = 48, m = 49$, zero ties,
     $\tilde{s}^2 > 0$).
   - Repaired exact equivalence `cSquaredPValue_lt_iff_half_notMem_cSquaredConfIntAt` (and
     specialization `cSquaredPValue_lt_pointZeroFive_iff_repaired`) replacing the rounded constant
     $1.96$ by `(gaussianReal 0 1).quantile (1 - α / 2)` for $\tilde{s}^2 > 0$.

## Main declarations

- `Papers.arxiv_2609_19986.cSquaredStat`, `Papers.arxiv_2609_19986.cSquaredStatWithFallback`,
  `Papers.arxiv_2609_19986.cStat`, `Papers.arxiv_2609_19986.cStat_sq`,
  `Papers.arxiv_2609_19986.gaussianSurvival`, `Papers.arxiv_2609_19986.cSquaredPValue`,
  `Papers.arxiv_2609_19986.cSquaredPValue_mem_Ioc`.
- `Papers.arxiv_2609_19986.cSquaredConfIntAt`, `Papers.arxiv_2609_19986.cSquaredConfInt`,
  `Papers.arxiv_2609_19986.cSquaredConfIntAt_subset_Icc`,
  `Papers.arxiv_2609_19986.cSquaredConfInt_subset_Icc`,
  `Papers.arxiv_2609_19986.half_notMem_cSquaredConfIntAt_iff`.
- `Papers.arxiv_2609_19986.cSquaredPValue_lt_iff_half_notMem_cSquaredConfIntAt`,
  `Papers.arxiv_2609_19986.cSquaredPValue_lt_pointZeroFive_iff_repaired`.
- `Papers.arxiv_2609_19986.counterexample_cSquared_fallback_tie_pValue_vs_confInt`,
  `Papers.arxiv_2609_19986.counterexample_cSquared_posVar_noTies_pValue_vs_confInt`.

## Source correspondence

Anchored to `arXiv:2609.19986`, Section 3 (`main.tex`, lines 219–244):
- Lines 219–234, , , : `cSquaredStat`,
  `cSquaredStatWithFallback`, `cStat`, `cStat_sq`, `gaussianSurvival`, `cSquaredPValue`,
  `cSquaredPValue_mem_Ioc`.
- Lines 235–240, : `cSquaredConfIntAt`, `cSquaredConfInt`,
  `cSquaredConfIntAt_subset_Icc`, `cSquaredConfInt_subset_Icc`,
  `half_notMem_cSquaredConfIntAt_iff`, `cSquaredPValue_lt_iff_half_notMem_cSquaredConfIntAt`,
  `cSquaredPValue_lt_pointZeroFive_iff_repaired`,
  `counterexample_cSquared_fallback_tie_pValue_vs_confInt`,
  `counterexample_cSquared_posVar_noTies_pValue_vs_confInt`.

## Formalization notes

Line 240 states $p < 0.05 \Leftrightarrow 1 / 2 \notin I_3$ where  defines
$a = 1.96^2 \tilde{s}^2 / (\hat{\theta}(1 - \hat{\theta}))$. Because $1.96 > \Phi^{-1}(0.975)
\approx 1.95996398$, samples with $\tilde{s}^2 > 0$, $\min(n, m) \ge 15$, zero ties, and
$\Phi^{-1}(0.975)^2 < C^2 < 1.96^2$ satisfy $p < 0.05$ yet $1 / 2 \in I_3$
(`counterexample_cSquared_posVar_noTies_pValue_vs_confInt`); moreover, under the recommended
$\tilde{s} = 0 \mapsto C^2 = \min(n, m)$ convention on line 223, an all-ties sample of sizes
$n = m = 15$ satisfies $0 < \hat{\theta} = 1 / 2 < 1$ and $p = 2 S(\sqrt{15}) < 0.05$ while
$I_3 = \{1 / 2\} \ni 1 / 2$ (`counterexample_cSquared_fallback_tie_pValue_vs_confInt`). Replacing
$1.96$ by `(gaussianReal 0 1).quantile (975 / 1000)` with $\tilde{s}^2 > 0$ restores exact
equivalence (`cSquaredPValue_lt_pointZeroFive_iff_repaired`). See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory Finset Set TauCeti ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_19986

/-! ### 1. $C^2$ and $C$ test statistics, normal $p$-value, and confidence interval $I_3$ -/

section CSquaredInference

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Schüürhuis–Konietschke–Brunner $C^2$ test statistic (, `main.tex`, line 221):
$C^2 = ((\hat{\theta} - 1 / 2) / \tilde{s})^2 \cdot 4\hat{\theta}(1 - \hat{\theta})$. -/
noncomputable def cSquaredStat (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  let θ := sampleStochasticSuperiority x y
  ((θ - 1 / 2) / √(cSquaredVar x y)) ^ 2 * (4 * θ * (1 - θ))

/-- Unfolding formula for `cSquaredStat`. -/
theorem cSquaredStat_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredStat x y =
      ((sampleStochasticSuperiority x y - 1 / 2) / √(cSquaredVar x y)) ^ 2 *
        (4 * sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y)) := rfl

/-- When $0 < \tilde{s}^2$, $C^2 = 4 \hat{\theta}(1 - \hat{\theta})(\hat{\theta} - 1 / 2)^2 /
\tilde{s}^2$. -/
theorem cSquaredStat_eq_div {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hs : 0 < cSquaredVar x y) :
    cSquaredStat x y =
      4 * sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) *
        (sampleStochasticSuperiority x y - 1 / 2) ^ 2 / cSquaredVar x y := by
  rw [cSquaredStat_def, div_pow, _root_.Real.sq_sqrt hs.le]
  ring

/-- Regularized $C^2$ test statistic setting $C^2 = \min(n, m)$ when $\tilde{s} = 0$
(`main.tex`, line 223). -/
noncomputable def cSquaredStatWithFallback (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  if √(cSquaredVar x y) = 0 then (min (Fintype.card ι₁) (Fintype.card ι₂) : ℝ)
  else cSquaredStat x y

/-- Unfolding formula for `cSquaredStatWithFallback`. -/
theorem cSquaredStatWithFallback_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredStatWithFallback x y =
      if √(cSquaredVar x y) = 0 then (min (Fintype.card ι₁) (Fintype.card ι₂) : ℝ)
      else cSquaredStat x y := rfl

/-- Signed square-root $C$ test statistic (, `main.tex`, line 225):
$C = \frac{\hat{\theta} - 1 / 2}{\tilde{s}} \cdot 2\sqrt{\hat{\theta}(1 - \hat{\theta})}$. -/
noncomputable def cStat (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  let θ := sampleStochasticSuperiority x y
  (θ - 1 / 2) / √(cSquaredVar x y) * (2 * √(θ * (1 - θ)))

/-- Unfolding formula for `cStat`. -/
theorem cStat_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cStat x y =
      (sampleStochasticSuperiority x y - 1 / 2) / √(cSquaredVar x y) *
        (2 * √(sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) := rfl

/-- When $0 < \tilde{s}^2$, squaring `cStat` recovers `cSquaredStat` (`main.tex`,
lines 224–226). -/
theorem cStat_sq {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hs : 0 < cSquaredVar x y) :
    cStat x y ^ 2 = cSquaredStat x y := by
  rw [cStat_def, cSquaredStat_eq_div hs, mul_pow, div_pow, mul_pow,
    _root_.Real.sq_sqrt hs.le]
  have hθ0 : 0 ≤ sampleStochasticSuperiority x y := sampleStochasticSuperiority_nonneg x y
  have hθ1 : sampleStochasticSuperiority x y ≤ 1 := sampleStochasticSuperiority_le_one x y
  rw [_root_.Real.sq_sqrt (mul_nonneg hθ0 (sub_nonneg.mpr hθ1))]
  ring

/-- Survival function $S(t) = 1 - \Phi(t)$ of the standard normal distribution
$\mathcal{N}(0, 1)$ (`main.tex`, line 233). -/
noncomputable def gaussianSurvival (t : ℝ) : ℝ :=
  1 - cdf (ProbabilityTheory.gaussianReal 0 1) t

/-- Unfolding formula for `gaussianSurvival`. -/
theorem gaussianSurvival_def (t : ℝ) :
    gaussianSurvival t = 1 - cdf (ProbabilityTheory.gaussianReal 0 1) t := rfl

/-- Two-tailed normal $p$-value $p = 2 S(|C|)$ of the $C^2$ test (, `main.tex`,
line 231). -/
noncomputable def cSquaredPValue (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  2 * gaussianSurvival |cStat x y|

/-- Unfolding formula for `cSquaredPValue`. -/
theorem cSquaredPValue_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredPValue x y = 2 * gaussianSurvival |cStat x y| := rfl

/-- When $0 < \tilde{s}^2$, the two-tailed $C^2$ normal $p$-value lies in $(0, 1]$
(`main.tex`, line 231). -/
theorem cSquaredPValue_mem_Ioc {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hs : 0 < cSquaredVar x y) :
    cSquaredPValue x y ∈ Set.Ioc 0 1 := by
  rw [cSquaredPValue_def, gaussianSurvival_def, Set.mem_Ioc,
    ← _root_.Real.sqrt_sq_eq_abs, cStat_sq hs]
  have hcdf_0 : cdf (ProbabilityTheory.gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdf_ge : 1 / 2 ≤ cdf (ProbabilityTheory.gaussianReal 0 1) √(cSquaredStat x y) := by
    rw [← hcdf_0]
    exact monotone_cdf _ (_root_.Real.sqrt_nonneg _)
  have hcdf_lt : cdf (ProbabilityTheory.gaussianReal 0 1) √(cSquaredStat x y) < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _
  exact ⟨by linarith, by linarith⟩

/-- Score-inversion confidence interval $I_3(z)$ at critical value $z$ (,
`main.tex`, line 237), with $a = z^2 \tilde{s}^2 / (\hat{\theta}(1 - \hat{\theta}))$. -/
noncomputable def cSquaredConfIntAt (z : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Set ℝ :=
  let θ := sampleStochasticSuperiority x y
  let a := z ^ 2 * cSquaredVar x y / (θ * (1 - θ))
  let disc := √(a ^ 2 + 4 * a * θ * (1 - θ))
  Set.Icc ((2 * θ + a - disc) / (2 * (1 + a))) ((2 * θ + a + disc) / (2 * (1 + a)))

/-- Unfolding formula for `cSquaredConfIntAt`. -/
theorem cSquaredConfIntAt_def (z : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredConfIntAt z x y =
      Set.Icc
        ((2 * sampleStochasticSuperiority x y +
            z ^ 2 * cSquaredVar x y /
              (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y)) -
            √((z ^ 2 * cSquaredVar x y /
                (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) ^ 2 +
              4 * (z ^ 2 * cSquaredVar x y /
                (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) *
                sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) /
          (2 * (1 + z ^ 2 * cSquaredVar x y /
            (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y)))))
        ((2 * sampleStochasticSuperiority x y +
            z ^ 2 * cSquaredVar x y /
              (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y)) +
            √((z ^ 2 * cSquaredVar x y /
                (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) ^ 2 +
              4 * (z ^ 2 * cSquaredVar x y /
                (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) *
                sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) /
          (2 * (1 + z ^ 2 * cSquaredVar x y /
            (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))))) := rfl

/-- Published 95% confidence interval $I_3$ using $z = 1.96 = 49 / 25$ (,
`main.tex`, line 237). -/
noncomputable def cSquaredConfInt (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Set ℝ :=
  cSquaredConfIntAt (196 / 100) x y

/-- Unfolding formula for `cSquaredConfInt`. -/
theorem cSquaredConfInt_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    cSquaredConfInt x y = cSquaredConfIntAt (196 / 100) x y := rfl

/-- Range containment $I_3(z) \subseteq [0, 1]$ and point-estimate inclusion
$\hat{\theta} \in I_3(z)$ whenever $n, m \ge 2$ and $0 < \hat{\theta} < 1$ (`main.tex`,
line 240). -/
theorem cSquaredConfIntAt_subset_Icc {z : ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂)
    (h0 : 0 < sampleStochasticSuperiority x y) (h1 : sampleStochasticSuperiority x y < 1) :
    cSquaredConfIntAt z x y ⊆ Set.Icc 0 1 ∧
      sampleStochasticSuperiority x y ∈ cSquaredConfIntAt z x y := by
  set θ := sampleStochasticSuperiority x y
  set a := z ^ 2 * cSquaredVar x y / (θ * (1 - θ))
  set disc := √(a ^ 2 + 4 * a * θ * (1 - θ))
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (sq_nonneg _) (cSquaredVar_nonneg hn hm x y))
    (mul_nonneg h0.le (sub_nonneg.mpr h1.le))
  have h1a : 0 < 1 + a := by linarith
  have hdisc_nn : 0 ≤ disc := _root_.Real.sqrt_nonneg _
  have hdisc_le_lo : disc ≤ 2 * θ + a := by
    rw [← _root_.Real.sqrt_sq (by linarith : 0 ≤ 2 * θ + a)]
    refine _root_.Real.sqrt_le_sqrt ?_
    have hdiff : (2 * θ + a) ^ 2 - (a ^ 2 + 4 * a * θ * (1 - θ)) = 4 * θ ^ 2 * (1 + a) := by ring
    have hnn : 0 ≤ 4 * θ ^ 2 * (1 + a) := by positivity
    linarith
  have hdisc_le_hi : disc ≤ 2 * (1 - θ) + a := by
    rw [← _root_.Real.sqrt_sq (by linarith : 0 ≤ 2 * (1 - θ) + a)]
    refine _root_.Real.sqrt_le_sqrt ?_
    have hdiff : (2 * (1 - θ) + a) ^ 2 - (a ^ 2 + 4 * a * θ * (1 - θ)) =
        4 * (1 - θ) ^ 2 * (1 + a) := by ring
    have hnn : 0 ≤ 4 * (1 - θ) ^ 2 * (1 + a) := by positivity
    linarith
  have hdisc_ge_mid : |a * (2 * θ - 1)| ≤ disc := by
    rw [← _root_.Real.sqrt_sq_eq_abs]
    refine _root_.Real.sqrt_le_sqrt ?_
    have hdiff : (a ^ 2 + 4 * a * θ * (1 - θ)) - (a * (2 * θ - 1)) ^ 2 =
        4 * a * (1 + a) * θ * (1 - θ) := by ring
    have hnn : 0 ≤ 4 * a * (1 + a) * θ * (1 - θ) :=
      mul_nonneg (mul_nonneg (by positivity) h0.le) (sub_nonneg.mpr h1.le)
    linarith
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rw [cSquaredConfIntAt_def, Set.mem_Icc] at hu
    change (2 * θ + a - disc) / (2 * (1 + a)) ≤ u ∧ u ≤ (2 * θ + a + disc) / (2 * (1 + a)) at hu
    refine ⟨le_trans (div_nonneg (by linarith) (by linarith)) hu.1,
      le_trans hu.2 ((div_le_one (by linarith)).mpr (by linarith))⟩
  · rw [cSquaredConfIntAt_def, Set.mem_Icc]
    change (2 * θ + a - disc) / (2 * (1 + a)) ≤ θ ∧ θ ≤ (2 * θ + a + disc) / (2 * (1 + a))
    rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
    have habs := abs_le.mp hdisc_ge_mid
    exact ⟨by nlinarith [habs.1], by nlinarith [habs.2]⟩

/-- The 95% confidence interval $I_3$ satisfies $I_3 \subseteq [0, 1]$ and $\hat{\theta} \in I_3$
whenever $n, m \ge 2$ and $0 < \hat{\theta} < 1$ (`main.tex`, line 240). -/
theorem cSquaredConfInt_subset_Icc {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂)
    (h0 : 0 < sampleStochasticSuperiority x y) (h1 : sampleStochasticSuperiority x y < 1) :
    cSquaredConfInt x y ⊆ Set.Icc 0 1 ∧
      sampleStochasticSuperiority x y ∈ cSquaredConfInt x y :=
  cSquaredConfIntAt_subset_Icc hn hm h0 h1

/-- Quadratic score-inversion equivalence: for $0 < z$, $0 < \hat{\theta} < 1$, and
$0 < \tilde{s}^2$, $(1 / 2) \notin I_3(z) \iff z < |C|$ (`main.tex`, line 240). -/
theorem half_notMem_cSquaredConfIntAt_iff {z : ℝ} {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hz : 0 < z) (h0 : 0 < sampleStochasticSuperiority x y)
    (h1 : sampleStochasticSuperiority x y < 1) (hs : 0 < cSquaredVar x y) :
    (1 / 2 : ℝ) ∉ cSquaredConfIntAt z x y ↔ z < |cStat x y| := by
  set θ := sampleStochasticSuperiority x y
  set u := θ * (1 - θ)
  set v := z ^ 2 * cSquaredVar x y
  set a := v / u
  set disc := √(a ^ 2 + 4 * a * θ * (1 - θ))
  have hu : 0 < u := mul_pos h0 (sub_pos.mpr h1)
  have hv : 0 < v := mul_pos (sq_pos_of_pos hz) hs
  have ha : 0 < a := div_pos hv hu
  have h1a : 0 < 1 + a := by linarith
  have hmem : (1 / 2 : ℝ) ∈ cSquaredConfIntAt z x y ↔ |cStat x y| ≤ z := by
    rw [cSquaredConfIntAt_def, Set.mem_Icc]
    change (2 * θ + a - disc) / (2 * (1 + a)) ≤ 1 / 2 ∧
      1 / 2 ≤ (2 * θ + a + disc) / (2 * (1 + a)) ↔ _
    rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
    have h1_iff : (2 * θ + a - disc ≤ 1 / 2 * (2 * (1 + a)) ∧
        1 / 2 * (2 * (1 + a)) ≤ 2 * θ + a + disc) ↔ |2 * θ - 1| ≤ disc := by
      rw [abs_le]
      constructor
      · rintro ⟨hL, hR⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hL, hR⟩; exact ⟨by linarith, by linarith⟩
    have h2_iff : |2 * θ - 1| ≤ disc ↔ 4 * (θ - 1 / 2) ^ 2 ≤ a ^ 2 + 4 * a * u := by
      have hdisc_u : disc = √(a ^ 2 + 4 * a * u) := by
        dsimp only [disc, u]; congr 1; ring
      rw [hdisc_u, ← _root_.Real.sqrt_sq_eq_abs, _root_.Real.sqrt_le_sqrt_iff (by positivity)]
      have hsq_id : (2 * θ - 1) ^ 2 = 4 * (θ - 1 / 2) ^ 2 := by ring
      rw [hsq_id]
    have h3_iff : 4 * (θ - 1 / 2) ^ 2 ≤ a ^ 2 + 4 * a * u ↔ cStat x y ^ 2 ≤ z ^ 2 := by
      rw [cStat_sq hs, cSquaredStat_eq_div hs, div_le_iff₀ hs]
      have h4u : 4 * (θ - 1 / 2) ^ 2 = 1 - 4 * u := by dsimp only [u]; ring
      rw [h4u]
      dsimp only [a]
      have hmul_u2 : (1 - 4 * u ≤ (v / u) ^ 2 + 4 * (v / u) * u) ↔
          (1 - 4 * u) * u ^ 2 ≤ ((v / u) ^ 2 + 4 * (v / u) * u) * u ^ 2 :=
        (mul_le_mul_iff_left₀ (sq_pos_of_pos hu)).symm
      rw [hmul_u2]
      have hclear : ((v / u) ^ 2 + 4 * (v / u) * u) * u ^ 2 = v ^ 2 + 4 * v * u ^ 2 := by
        field_simp [hu.ne']
      rw [hclear]
      have hfac : ((v ^ 2 + 4 * v * u ^ 2) - (1 - 4 * u) * u ^ 2) =
          (u + v) * (v - u * (1 - 4 * u)) := by ring
      have huv_pos : 0 < u + v := add_pos hu hv
      have h4u_eq : u * (1 - 4 * u) = 4 * θ * (1 - θ) * (θ - 1 / 2) ^ 2 := by
        dsimp only [u]; ring
      constructor
      · intro h
        have hnonneg : 0 ≤ (u + v) * (v - u * (1 - 4 * u)) := by linarith [hfac]
        have hv_ge : u * (1 - 4 * u) ≤ v := by nlinarith
        dsimp only [v] at hv_ge
        linarith [h4u_eq]
      · intro h
        have hv_ge : u * (1 - 4 * u) ≤ v := by dsimp only [v]; linarith [h4u_eq]
        have hnonneg : 0 ≤ (u + v) * (v - u * (1 - 4 * u)) :=
          mul_nonneg huv_pos.le (sub_nonneg.mpr hv_ge)
        linarith [hfac]
    have h4_iff : cStat x y ^ 2 ≤ z ^ 2 ↔ |cStat x y| ≤ z := by
      rw [← sq_abs (cStat x y)]
      exact sq_le_sq₀ (abs_nonneg _) hz.le
    exact h1_iff.trans (h2_iff.trans (h3_iff.trans h4_iff))
  rw [hmem, not_le]

/-- **Repaired $p$-value / confidence interval equivalence (`main.tex`, line 240)**: at any level
$\alpha \in (0, 1)$, when $0 < \hat{\theta} < 1$ and $0 < \tilde{s}^2$, $p < \alpha$ holds if and
only if $1 / 2$ lies outside the confidence interval `cSquaredConfIntAt z_α x y` evaluated at the
exact standard Gaussian quantile $z_\alpha = \Phi^{-1}(1 - \alpha / 2)$. -/
theorem cSquaredPValue_lt_iff_half_notMem_cSquaredConfIntAt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (h0 : 0 < sampleStochasticSuperiority x y)
    (h1 : sampleStochasticSuperiority x y < 1) (hs : 0 < cSquaredVar x y) :
    cSquaredPValue x y < α ↔
      (1 / 2 : ℝ) ∉
        cSquaredConfIntAt ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / 2)) x y := by
  set μ := ProbabilityTheory.gaussianReal 0 1
  set q := μ.quantile (1 - α / 2)
  have hcont : Continuous (cdf μ) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal (m := 0) (v := 1) (n := 1)
      one_ne_zero).continuous
  have hq_cdf : cdf μ q = 1 - α / 2 :=
    Measure.cdf_quantile μ hcont (by linarith) (by linarith)
  have hq_pos : 0 < q := by
    rw [← (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, hq_cdf]
    linarith
  have hp_iff : cSquaredPValue x y < α ↔ 1 - α / 2 < cdf μ |cStat x y| := by
    rw [cSquaredPValue_def, gaussianSurvival_def]
    change 2 * (1 - cdf μ |cStat x y|) < α ↔ _
    constructor <;> intro h <;> linarith
  have hcdf_iff : 1 - α / 2 < cdf μ |cStat x y| ↔ q < |cStat x y| := by
    rw [← hq_cdf]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt
  rw [hp_iff, hcdf_iff, half_notMem_cSquaredConfIntAt_iff hq_pos h0 h1 hs]

/-- Specialization of `cSquaredPValue_lt_iff_half_notMem_cSquaredConfIntAt` to $\alpha = 0.05$:
$p < 0.05 \iff 1 / 2 \notin I_3(\Phi^{-1}(0.975))$ whenever $0 < \hat{\theta} < 1$ and
$0 < \tilde{s}^2$. -/
theorem cSquaredPValue_lt_pointZeroFive_iff_repaired {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (h0 : 0 < sampleStochasticSuperiority x y) (h1 : sampleStochasticSuperiority x y < 1)
    (hs : 0 < cSquaredVar x y) :
    cSquaredPValue x y < 5 / 100 ↔
      (1 / 2 : ℝ) ∉
        cSquaredConfIntAt ((ProbabilityTheory.gaussianReal 0 1).quantile (975 / 1000)) x y := by
  have h := cSquaredPValue_lt_iff_half_notMem_cSquaredConfIntAt
    (by norm_num : (0 : ℝ) < 5 / 100) (by norm_num : (5 / 100 : ℝ) < 1) h0 h1 hs
  have hq : (1 - (5 / 100 : ℝ) / 2) = 975 / 1000 := by norm_num
  rwa [hq] at h

/-! ### 2. Compiling counterexamples to `main.tex`, line 240 (`README.md`) -/

/-- Upper bound `cdf (gaussianReal 0 1) (195999 / 100000) > 975 / 1000` (equivalently
`(gaussianReal 0 1).quantile (975 / 1000) < 195999 / 100000`) proved via the 16-term alternating
Taylor lower bound `erf_taylor_bounds` on `Real.erf`. -/
private lemma nineSevenFive_lt_cdf_gaussian_cutoff :
    (975 / 1000 : ℝ) < cdf (ProbabilityTheory.gaussianReal 0 1) (195999 / 100000) := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
  set a : ℝ := (195999 / 100000 : ℝ) / √2
  have ha_pos : 0 < a := div_pos (by norm_num) (_root_.Real.sqrt_pos.mpr two_pos)
  have ha_sq : a ^ 2 = 38415608001 / 20000000000 := by
    dsimp only [a]
    rw [div_pow, _root_.Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlow := (erf_taylor_bounds ha_pos.le 8).1
  have hsum_eq : (2 / √_root_.Real.pi) *
      (∑ k ∈ Finset.range (2 * 8),
        (-1 : ℝ) ^ k * a ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1))) =
      (195999 / 50000 : ℝ) * (∑ k ∈ Finset.range 16,
        (-1 : ℝ) ^ k * (38415608001 / 20000000000 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1))) /
        √(2 * _root_.Real.pi) := by
    have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k * a ^ (2 * k + 1) / ((k.factorial : ℝ) * (2 * k + 1)) =
        a * ((-1 : ℝ) ^ k * (38415608001 / 20000000000 : ℝ) ^ k /
          ((k.factorial : ℝ) * (2 * k + 1))) := fun k ↦ by
      rw [pow_add, pow_one, pow_mul, ha_sq]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have h16 : (2 * 8 : ℕ) = 16 := rfl
    rw [h16]
    dsimp only [a]
    have hsqrt_prod : √_root_.Real.pi * √2 = √(2 * _root_.Real.pi) := by
      rw [mul_comm, ← _root_.Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi_ne : √_root_.Real.pi ≠ 0 := (_root_.Real.sqrt_pos.mpr _root_.Real.pi_pos).ne'
    have h2_ne : √2 ≠ 0 := (_root_.Real.sqrt_pos.mpr two_pos).ne'
    rw [← hsqrt_prod]
    field_simp [hpi_ne, h2_ne]
    ring
  rw [hsum_eq] at hlow
  have hpi_lt : _root_.Real.pi < 3.141593 := _root_.Real.pi_lt_d6
  have hsqrt_2pi_pos : 0 < √(2 * _root_.Real.pi) :=
    _root_.Real.sqrt_pos.mpr (mul_pos two_pos _root_.Real.pi_pos)
  have hsqrt_2pi_lt : √(2 * _root_.Real.pi) < 250663 / 100000 := by
    rw [_root_.Real.sqrt_lt' (by norm_num)]
    linarith
  have hmain_gt : (19 / 20 : ℝ) < (195999 / 50000 : ℝ) * (∑ k ∈ Finset.range 16,
      (-1 : ℝ) ^ k * (38415608001 / 20000000000 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1))) /
      √(2 * _root_.Real.pi) := by
    rw [lt_div_iff₀ hsqrt_2pi_pos]
    have hnum_gt : (19 / 20 : ℝ) * (250663 / 100000) < (195999 / 50000 : ℝ) *
        (∑ k ∈ Finset.range 16,
          (-1 : ℝ) ^ k * (38415608001 / 20000000000 : ℝ) ^ k /
            ((k.factorial : ℝ) * (2 * k + 1))) := by
      norm_num [Finset.sum_range_succ]
    nlinarith
  linarith

private lemma sum_fin_ite {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (a b : ℝ)
    (c₁ c₂ : ℕ) (hc₁ : (Finset.univ.filter p).card = c₁)
    (hc₂ : (Finset.univ.filter fun i ↦ ¬ p i).card = c₂) :
    (∑ i : Fin n, if p i then a else b) = (c₁ : ℝ) * a + (c₂ : ℝ) * b := by
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hc₁, hc₂]

/-- **Counterexample A to `main.tex`, line 240 (`README.md`, `## Formalization Notes`)**: for
$n = m = 15$ ($\min(n, m) \ge 15$) with all observations equal to $0$
($0 < \hat{\theta} = 1 / 2 < 1$, $\tilde{s}^2 = 0$), the recommended fallback
$C^2 = \min(n, m) = 15$ gives two-tailed normal $p$-value $2 S(\sqrt{15}) < 0.05$, whereas
$I_3 = \{1 / 2\}$ still contains $1 / 2$. -/
theorem counterexample_cSquared_fallback_tie_pValue_vs_confInt :
    let x : Fin 15 → ℝ := fun _ ↦ 0
    let y : Fin 15 → ℝ := fun _ ↦ 0
    15 ≤ min (Fintype.card (Fin 15)) (Fintype.card (Fin 15)) ∧
    0 < sampleStochasticSuperiority x y ∧
    sampleStochasticSuperiority x y < 1 ∧
    cSquaredVar x y = 0 ∧
    cSquaredStatWithFallback x y = 15 ∧
    2 * gaussianSurvival (√15) < 5 / 100 ∧
    (1 / 2 : ℝ) ∈ cSquaredConfInt x y := by
  intro x y
  have htheta : sampleStochasticSuperiority x y = 1 / 2 := by
    simp [x, y]
  have hsx : bmVarX x y = 0 := by
    rw [bmVarX_eq_besselSampleVar, besselSampleVar_def]
    have hdiff : ∀ i : Fin 15,
        pooledRankLeft x y i - midrank x i = ∑ j : Fin 15, heaviside (x i - y j) :=
      fun i ↦ ((sum_heaviside_sub_eq_midrank_sub_pooledRankLeft x y i).1).symm
    simp_rw [hdiff]
    simp [x, y, heaviside_zero]
  have hsy : bmVarY x y = 0 := by
    rw [bmVarY_eq_besselSampleVar, besselSampleVar_def]
    have hdiff : ∀ j : Fin 15,
        pooledRankRight x y j - midrank y j = ∑ i : Fin 15, heaviside (y j - x i) :=
      fun j ↦ (sum_heaviside_sub_eq_pooledRankRight_sub_midrank x y j).symm
    simp_rw [hdiff]
    simp [x, y, heaviside_zero]
  have hties : crossTieCount x y = 225 := by
    simp [crossTieCount_def, x, y]; norm_num
  have hs : cSquaredVar x y = 0 := by
    rw [cSquaredVar_def, hsx, hsy, htheta, hties]
    simp only [Fintype.card_fin]
    norm_num
  have hfb : cSquaredStatWithFallback x y = 15 := by
    simp [cSquaredStatWithFallback_def, hs]
  have hp : 2 * gaussianSurvival (√15) < 5 / 100 := by
    rw [gaussianSurvival_def]
    have hlt : (195999 / 100000 : ℝ) < √15 := by
      rw [_root_.Real.lt_sqrt (by norm_num)]; norm_num
    have hcdf : (975 / 1000 : ℝ) < cdf (ProbabilityTheory.gaussianReal 0 1) (√15) :=
      lt_trans nineSevenFive_lt_cdf_gaussian_cutoff
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hlt)
    linarith
  have hmem : (1 / 2 : ℝ) ∈ cSquaredConfInt x y := by
    rw [cSquaredConfInt_def, cSquaredConfIntAt_def, hs, htheta, Set.mem_Icc]
    norm_num
  exact ⟨by simp, by linarith, by linarith, hs, hfb, hp, hmem⟩

/-- **Counterexample B to `main.tex`, line 240 (`README.md`, `## Formalization Notes`)**: for
$n = 48$ and $m = 49$ ($\min(n, m) = 48 \ge 15$) with zero ties ($x_i = -1$ for $i < 20$ and $+1$
for $i \ge 20$; $y_j = -2$ for $j < 6$ and $0$ for $j \ge 6$), we have
$\hat{\theta} = 215 / 588 \in (0, 1)$, $\tilde{s}^2 = 141685 / 32499936 > 0$, and
$C^2 = 109410971 / 28480662 \in (\Phi^{-1}(0.975)^2, 1.96^2)$, yielding $p < 0.05$ simultaneously
with $1 / 2 \in I_3$. -/
theorem counterexample_cSquared_posVar_noTies_pValue_vs_confInt :
    let x : Fin 48 → ℝ := fun i ↦ if i.val < 20 then -1 else 1
    let y : Fin 49 → ℝ := fun j ↦ if j.val < 6 then -2 else 0
    15 ≤ min (Fintype.card (Fin 48)) (Fintype.card (Fin 49)) ∧
    crossTieCount x y = 0 ∧
    0 < sampleStochasticSuperiority x y ∧
    sampleStochasticSuperiority x y < 1 ∧
    0 < cSquaredVar x y ∧
    cSquaredStat x y = 109410971 / 28480662 ∧
    cSquaredPValue x y < 5 / 100 ∧
    (1 / 2 : ℝ) ∈ cSquaredConfInt x y := by
  intro x y
  have hno_tie : ∀ (i : Fin 48) (j : Fin 49), x i ≠ y j := fun i j ↦ by
    dsimp only [x, y]
    split_ifs <;> norm_num
  have hties : crossTieCount x y = 0 := by
    rw [crossTieCount_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (hno_tie i j)
  have hrow : ∀ i : Fin 48, (∑ j : Fin 49, heaviside (y j - x i)) =
      if i.val < 20 then 43 else 0 := fun i ↦ by
    by_cases hi : i.val < 20
    · simp only [hi, ↓reduceIte]
      have hterm : ∀ j : Fin 49, heaviside (y j - x i) = if j.val < 6 then 0 else 1 := fun j ↦ by
        by_cases hj : j.val < 6
        · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
        · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
      simp_rw [hterm]
      rw [sum_fin_ite _ _ _ 6 43 (by decide) (by decide)]
      norm_num
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.val < 6
      · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
      · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
  have hcol : ∀ j : Fin 49, (∑ i : Fin 48, heaviside (y j - x i)) =
      if j.val < 6 then 0 else 20 := fun j ↦ by
    by_cases hj : j.val < 6
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i.val < 20
      · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
      · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
    · simp only [hj, ↓reduceIte]
      have hterm : ∀ i : Fin 48, heaviside (y j - x i) = if i.val < 20 then 1 else 0 := fun i ↦ by
        by_cases hi : i.val < 20
        · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
        · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
      simp_rw [hterm]
      rw [sum_fin_ite _ _ _ 20 28 (by decide) (by decide)]
      norm_num
  have htheta : sampleStochasticSuperiority x y = 215 / 588 := by
    rw [sampleStochasticSuperiority_def]
    simp_rw [hrow]
    rw [sum_fin_ite _ _ _ 20 28 (by decide) (by decide), Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hsum_r_sq : (∑ i : Fin 48, ((∑ j : Fin 49, heaviside (y j - x i)) -
      (49 : ℝ) * sampleStochasticSuperiority x y) ^ 2) = 64715 / 3 := by
    have hterm : ∀ i : Fin 48,
        ((∑ j : Fin 49, heaviside (y j - x i)) - (49 : ℝ) * sampleStochasticSuperiority x y) ^ 2 =
          if i.val < 20 then (301 / 12) ^ 2 else (215 / 12) ^ 2 := fun i ↦ by
      rw [hrow, htheta]
      split_ifs <;> norm_num
    simp_rw [hterm]
    rw [sum_fin_ite _ _ _ 20 28 (by decide) (by decide)]
    norm_num
  have hsum_c_sq : (∑ j : Fin 49, ((∑ i : Fin 48, heaviside (y j - x i)) -
      (48 : ℝ) * sampleStochasticSuperiority x y) ^ 2) = 103200 / 49 := by
    have hterm : ∀ j : Fin 49,
        ((∑ i : Fin 48, heaviside (y j - x i)) - (48 : ℝ) * sampleStochasticSuperiority x y) ^ 2 =
          if j.val < 6 then (860 / 49) ^ 2 else (120 / 49) ^ 2 := fun j ↦ by
      rw [hcol, htheta]
      split_ifs <;> norm_num
    simp_rw [hterm]
    rw [sum_fin_ite _ _ _ 6 43 (by decide) (by decide)]
    norm_num
  have hsum_A_sq : (∑ i : Fin 48, ∑ j : Fin 49,
      (heaviside (y j - x i) - sampleStochasticSuperiority x y) ^ 2) = 80195 / 147 := by
    have hrow_sq : ∀ i : Fin 48, (∑ j : Fin 49,
        (heaviside (y j - x i) - sampleStochasticSuperiority x y) ^ 2) =
        if i.val < 20 then 43 * (373 / 588) ^ 2 + 6 * (215 / 588) ^ 2
        else 49 * (215 / 588) ^ 2 := fun i ↦ by
      by_cases hi : i.val < 20
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ j : Fin 49,
            (heaviside (y j - x i) - sampleStochasticSuperiority x y) ^ 2 =
              if j.val < 6 then (215 / 588) ^ 2 else (373 / 588) ^ 2 := fun j ↦ by
          rw [htheta]
          by_cases hj : j.val < 6
          · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
          · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
        simp_rw [hterm]
        rw [sum_fin_ite _ _ _ 6 43 (by decide) (by decide)]
        ring
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ j : Fin 49,
            (heaviside (y j - x i) - sampleStochasticSuperiority x y) ^ 2 = (215 / 588) ^ 2 :=
          fun j ↦ by
            rw [htheta]
            by_cases hj : j.val < 6
            · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
            · simp only [x, y, hi, hj, ↓reduceIte]; norm_num [heaviside_def]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
    simp_rw [hrow_sq]
    rw [sum_fin_ite _ _ _ 20 28 (by decide) (by decide)]
    norm_num
  have hnum := numerator_cSquaredVar_eq_interaction
    (by decide : 2 ≤ Fintype.card (Fin 48))
    (by decide : 2 ≤ Fintype.card (Fin 49)) (x := x) (y := y)
  dsimp only at hnum
  have hs : cSquaredVar x y = 141685 / 32499936 := by
    rw [cSquaredVar_def]
    have hnum_val : (((Fintype.card (Fin 48) : ℝ) - 1) * bmVarX x y +
        ((Fintype.card (Fin 49) : ℝ) - 1) * bmVarY x y -
        (Fintype.card (Fin 48) : ℝ) * (Fintype.card (Fin 49) : ℝ) *
          sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y) +
        crossTieCount x y / 4) = 1133480 / 49 := by
      rw [hnum]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      rw [hsum_r_sq, hsum_c_sq, hsum_A_sq]
      norm_num
    rw [hnum_val]
    simp only [Fintype.card_fin]
    norm_num
  have hs_pos : 0 < cSquaredVar x y := by rw [hs]; norm_num
  have hc2 : cSquaredStat x y = 109410971 / 28480662 := by
    rw [cSquaredStat_eq_div hs_pos, htheta, hs]
    norm_num
  have hmem : (1 / 2 : ℝ) ∈ cSquaredConfInt x y := by
    by_contra hnot
    rw [cSquaredConfInt_def,
      half_notMem_cSquaredConfIntAt_iff (by norm_num) (by linarith) (by linarith) hs_pos] at hnot
    have hsq : (196 / 100 : ℝ) ^ 2 < |cStat x y| ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 196 / 100), abs_abs]
        exact hnot)
    rw [sq_abs, cStat_sq hs_pos, hc2] at hsq
    norm_num at hsq
  have hp : cSquaredPValue x y < 5 / 100 := by
    rw [cSquaredPValue_def, gaussianSurvival_def]
    have hcut_lt : (195999 / 100000 : ℝ) < |cStat x y| := by
      have hsq : (195999 / 100000 : ℝ) ^ 2 < |cStat x y| ^ 2 := by
        rw [sq_abs, cStat_sq hs_pos, hc2]; norm_num
      nlinarith [abs_nonneg (cStat x y)]
    have hcdf_gt : (975 / 1000 : ℝ) < cdf (ProbabilityTheory.gaussianReal 0 1) |cStat x y| :=
      lt_trans nineSevenFive_lt_cdf_gaussian_cutoff
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hcut_lt)
    linarith
  refine ⟨by decide, hties, by linarith, by linarith, hs_pos, hc2, hp, hmem⟩

end CSquaredInference

end Papers.arxiv_2609_19986
