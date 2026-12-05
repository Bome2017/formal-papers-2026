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

public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2609_19986.LocalLinearApproximation
public import Papers.arxiv_2609_19986.MidranksAndMannWhitney
public import TauCeti.Probability.Distributions.StudentT.Cdf
public import TauCeti.Probability.Quantile
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# The Brunner–Munzel Test Statistic, Degrees of Freedom, Confidence Intervals, and Permutations

Formalizes the Brunner–Munzel test procedure, confidence intervals, and studentized permutation
calibration in Section 2 ("The Brunner-Munzel test", `main.tex`, lines 151–197) of Makito Oku,
*Revisiting the Brunner-Munzel test from the viewpoint of local linear approximation*
(`arXiv:2609.19986`):

1. **Brunner–Munzel variance estimator and $W$ statistic** (`Papers.arxiv_2609_19986.bmVarX`,
   `Papers.arxiv_2609_19986.bmVarY`, `Papers.arxiv_2609_19986.bmVar`,
   `Papers.arxiv_2609_19986.bmStat`): Bessel sample variances of $R_i^x - r_i^x$ and
   $R_j^y - r_j^y$, complete-separation vanishing under $x_i < y_j$ or $y_j < x_i$, and equivalent
   pooled rank-mean formulas for $W$.
2. **Satterthwaite degrees of freedom, Student-$t$ $p$-value, and confidence intervals**:
   `bmDegreesOfFreedom` with classic $\min(n-1, m-1) \le \nu \le n + m - 2$ sandwich, two-tailed
   $p$-value `bmPValue` ($p = 2 S_\nu(|W|) \in (0, 1]$), linear-$t$ confidence interval
   `bmConfIntLinear` ($p < 0.05 \iff 1/2 \notin I_1$, plus explicit $[0, 1]$-overshoot witness),
   and logit-transformed confidence interval `bmConfIntLogit` ($I_2 \subseteq (0, 1)$).
3. **Studentized permutation Brunner–Munzel test**: `bmPooledAbsStat`, `bmPermutationPValue`, and
   exact finite-sample Type-I error control ($\mathbb{P}(p_{\mathrm{perm}} \le \alpha) \le
   \alpha$) for arbitrarily small $(n, m)$ under identical laws via
   `PaperLib.Statistics.Resampling.PermutationTest`.

## Main declarations

- `Papers.arxiv_2609_19986.bmVarX`, `Papers.arxiv_2609_19986.bmVarY`,
  `Papers.arxiv_2609_19986.bmVar`, `Papers.arxiv_2609_19986.bmVarX_eq_besselSampleVar`,
  `Papers.arxiv_2609_19986.bmVarY_eq_besselSampleVar`,
  `Papers.arxiv_2609_19986.bmVar_eq_zero_of_lt`, `Papers.arxiv_2609_19986.bmVar_eq_zero_of_gt`.
- `Papers.arxiv_2609_19986.bmStat`, `Papers.arxiv_2609_19986.bmStat_eq_pooledRankMean_div_sqrt`,
  `Papers.arxiv_2609_19986.bmDegreesOfFreedom`,
  `Papers.arxiv_2609_19986.bmDegreesOfFreedom_bounds`,
  `Papers.arxiv_2609_19986.studentTSurvival`,
  `Papers.arxiv_2609_19986.bmPValue`, `Papers.arxiv_2609_19986.bmPValue_mem_Ioc`.
- `Papers.arxiv_2609_19986.bmConfIntLinear`,
  `Papers.arxiv_2609_19986.bmPValue_lt_iff_half_notMem_bmConfIntLinear`,
  `Papers.arxiv_2609_19986.exists_bmConfIntLinear_not_subset_Icc`,
  `Papers.arxiv_2609_19986.logit`, `Papers.arxiv_2609_19986.sigmoid_eq_exp_div_one_add_exp`,
  `Papers.arxiv_2609_19986.logit_sigmoid_inv`, `Papers.arxiv_2609_19986.bmConfIntLogit`,
  `Papers.arxiv_2609_19986.bmConfIntLogit_subset_Ioo`.
- `Papers.arxiv_2609_19986.bmPooledAbsStat`,
  `Papers.arxiv_2609_19986.measurable_bmPooledAbsStat`,
  `Papers.arxiv_2609_19986.bmPermutationPValue`,
  `Papers.arxiv_2609_19986.measureReal_bmPermutationPValue_le`.

## Source correspondence

Anchored to `arXiv:2609.19986`, Section 2 (`main.tex`, lines 151–197):
- Lines 151–176, , , , ,
  , : `bmVarX`, `bmVarY`, `bmVar`, `bmVarX_eq_besselSampleVar`,
  `bmVarY_eq_besselSampleVar`, `bmVar_eq_zero_of_lt`, `bmVar_eq_zero_of_gt`, `bmStat`,
  `bmStat_eq_pooledRankMean_div_sqrt`, `bmDegreesOfFreedom`, `bmDegreesOfFreedom_bounds`,
  `studentTSurvival`, `bmPValue`, `bmPValue_mem_Ioc`.
- Lines 177–196, , , : `bmConfIntLinear`,
  `bmPValue_lt_iff_half_notMem_bmConfIntLinear`, `exists_bmConfIntLinear_not_subset_Icc`,
  `logit`, `sigmoid_eq_exp_div_one_add_exp`, `logit_sigmoid_inv`, `bmConfIntLogit`,
  `bmConfIntLogit_subset_Ioo`, `bmPooledAbsStat`, `bmPermutationPValue`,
  `measureReal_bmPermutationPValue_le`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Finset Set TauCeti ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_19986

/-! ### 1. Brunner–Munzel variance estimator, $W$ statistic, degrees of freedom, and CIs -/

section BrunnerMunzelTest

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- First-group Brunner–Munzel rank-difference sample variance $s_x^2$:
$(n - 1)^{-1} \sum_i (R_i^x - r_i^x - \bar{R}_x + (n + 1)/2)^2$. -/
noncomputable def bmVarX (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (((Fintype.card ι₁ : ℝ) - 1)⁻¹) *
    ∑ i : ι₁, (pooledRankLeft x y i - midrank x i - pooledRankMeanLeft x y +
      ((Fintype.card ι₁ : ℝ) + 1) / 2) ^ 2

/-- Unfolding formula for `bmVarX`. -/
theorem bmVarX_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmVarX x y =
      (((Fintype.card ι₁ : ℝ) - 1)⁻¹) *
        ∑ i : ι₁, (pooledRankLeft x y i - midrank x i - pooledRankMeanLeft x y +
          ((Fintype.card ι₁ : ℝ) + 1) / 2) ^ 2 := rfl

/-- Second-group Brunner–Munzel rank-difference sample variance $s_y^2$:
$(m - 1)^{-1} \sum_j (R_j^y - r_j^y - \bar{R}_y + (m + 1)/2)^2$. -/
noncomputable def bmVarY (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (((Fintype.card ι₂ : ℝ) - 1)⁻¹) *
    ∑ j : ι₂, (pooledRankRight x y j - midrank y j - pooledRankMeanRight x y +
      ((Fintype.card ι₂ : ℝ) + 1) / 2) ^ 2

/-- Unfolding formula for `bmVarY`. -/
theorem bmVarY_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmVarY x y =
      (((Fintype.card ι₂ : ℝ) - 1)⁻¹) *
        ∑ j : ι₂, (pooledRankRight x y j - midrank y j - pooledRankMeanRight x y +
          ((Fintype.card ι₂ : ℝ) + 1) / 2) ^ 2 := rfl

/-- Brunner–Munzel variance estimator $s^2 = s_x^2 / (nm^2) + s_y^2 / (n^2m)$. -/
noncomputable def bmVar (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  bmVarX x y / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) ^ 2) +
    bmVarY x y / ((Fintype.card ι₁ : ℝ) ^ 2 * (Fintype.card ι₂ : ℝ))

/-- Unfolding formula for `bmVar`. -/
theorem bmVar_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmVar x y =
      bmVarX x y / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) ^ 2) +
        bmVarY x y / ((Fintype.card ι₁ : ℝ) ^ 2 * (Fintype.card ι₂ : ℝ)) := rfl

/-- Identification of $s_x^2$ as the Bessel sample variance of $i \mapsto R_i^x - r_i^x$
(`main.tex`, line 157). -/
theorem bmVarX_eq_besselSampleVar (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmVarX x y = besselSampleVar (fun i : ι₁ ↦ pooledRankLeft x y i - midrank x i) := by
  rcases isEmpty_or_nonempty ι₁ with h1 | h1
  · simp [bmVarX_def, besselSampleVar_def]
  · have hn : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [bmVarX_def, besselSampleVar_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_sub_distrib, ← pooledRankSumLeft_def, sum_midrank, pooledRankMeanLeft_def]
    field_simp [hn]; ring

/-- Identification of $s_y^2$ as the Bessel sample variance of $j \mapsto R_j^y - r_j^y$
(`main.tex`, line 157). -/
theorem bmVarY_eq_besselSampleVar (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmVarY x y = besselSampleVar (fun j : ι₂ ↦ pooledRankRight x y j - midrank y j) := by
  rcases isEmpty_or_nonempty ι₂ with h2 | h2
  · simp [bmVarY_def, besselSampleVar_def]
  · have hm : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [bmVarY_def, besselSampleVar_def]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Finset.sum_sub_distrib, ← pooledRankSumRight_def, sum_midrank, pooledRankMeanRight_def]
    field_simp [hm]; ring

/-- `bmVarX` is always nonnegative. -/
@[simp]
theorem bmVarX_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ bmVarX x y := by
  rw [bmVarX_eq_besselSampleVar]; exact besselSampleVar_nonneg _

/-- `bmVarY` is always nonnegative. -/
@[simp]
theorem bmVarY_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ bmVarY x y := by
  rw [bmVarY_eq_besselSampleVar]; exact besselSampleVar_nonneg _

/-- `bmVar` is always nonnegative. -/
@[simp]
theorem bmVar_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ bmVar x y := by
  rw [bmVar_def]
  exact add_nonneg (div_nonneg (bmVarX_nonneg x y) (by positivity))
    (div_nonneg (bmVarY_nonneg x y) (by positivity))

/-- Under complete separation $x_i < y_j$ for all $i, j$ (`main.tex`, line 157), all three
Brunner–Munzel variance quantities vanish: $s_x^2 = 0$, $s_y^2 = 0$, and $s^2 = 0$. -/
theorem bmVar_eq_zero_of_lt {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hsep : ∀ i j, x i < y j) :
    bmVarX x y = 0 ∧ bmVarY x y = 0 ∧ bmVar x y = 0 := by
  have hx : (fun i : ι₁ ↦ pooledRankLeft x y i - midrank x i) = fun _ ↦ 0 := by
    ext i
    rw [← (sum_heaviside_sub_eq_midrank_sub_pooledRankLeft x y i).1]
    exact Finset.sum_eq_zero fun j _ ↦ heaviside_of_neg (sub_neg.mpr (hsep i j))
  have hy : (fun j : ι₂ ↦ pooledRankRight x y j - midrank y j) = fun _ ↦ (Fintype.card ι₁ : ℝ) := by
    ext j
    rw [← sum_heaviside_sub_eq_pooledRankRight_sub_midrank]
    have h1 : ∀ i : ι₁, heaviside (y j - x i) = 1 := fun i ↦
      heaviside_of_pos (sub_pos.mpr (hsep i j))
    simp [h1]
  have hsx : bmVarX x y = 0 := by rw [bmVarX_eq_besselSampleVar, hx, besselSampleVar_const]
  have hsy : bmVarY x y = 0 := by rw [bmVarY_eq_besselSampleVar, hy, besselSampleVar_const]
  exact ⟨hsx, hsy, by simp [bmVar_def, hsx, hsy]⟩

/-- Symmetrically, under complete separation $y_j < x_i$ for all $i, j$ (`main.tex`, line 157),
$s_x^2 = 0$, $s_y^2 = 0$, and $s^2 = 0$. -/
theorem bmVar_eq_zero_of_gt {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hsep : ∀ i j, y j < x i) :
    bmVarX x y = 0 ∧ bmVarY x y = 0 ∧ bmVar x y = 0 := by
  have hx : (fun i : ι₁ ↦ pooledRankLeft x y i - midrank x i) = fun _ ↦ (Fintype.card ι₂ : ℝ) := by
    ext i
    rw [← (sum_heaviside_sub_eq_midrank_sub_pooledRankLeft x y i).1]
    have h1 : ∀ j : ι₂, heaviside (x i - y j) = 1 := fun j ↦
      heaviside_of_pos (sub_pos.mpr (hsep i j))
    simp [h1]
  have hy : (fun j : ι₂ ↦ pooledRankRight x y j - midrank y j) = fun _ ↦ 0 := by
    ext j
    rw [← sum_heaviside_sub_eq_pooledRankRight_sub_midrank]
    exact Finset.sum_eq_zero fun i _ ↦ heaviside_of_neg (sub_neg.mpr (hsep i j))
  have hsx : bmVarX x y = 0 := by rw [bmVarX_eq_besselSampleVar, hx, besselSampleVar_const]
  have hsy : bmVarY x y = 0 := by rw [bmVarY_eq_besselSampleVar, hy, besselSampleVar_const]
  exact ⟨hsx, hsy, by simp [bmVar_def, hsx, hsy]⟩

/-- Brunner–Munzel test statistic $W = (\hat{\theta} - 1/2) / \sqrt{s^2}$. -/
noncomputable def bmStat (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (sampleStochasticSuperiority x y - 1 / 2) / √(bmVar x y)

/-- Unfolding formula for `bmStat`. -/
theorem bmStat_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmStat x y = (sampleStochasticSuperiority x y - 1 / 2) / √(bmVar x y) := rfl

/-- **Equivalent Rank-Mean Expressions for $W$** (`main.tex`, lines 161–164): for nonempty finite
samples of sizes $n, m \ge 1$ with $N = n + m$,
$W = \frac{\bar{R}_y - \bar{R}_x}{N} \cdot \frac{nm}{\sqrt{n s_x^2 + m s_y^2}} =
\frac{nm(\bar{R}_y - \bar{R}_x)}{(n + m)\sqrt{n s_x^2 + m s_y^2}}$. -/
theorem bmStat_eq_pooledRankMean_div_sqrt [Nonempty ι₁] [Nonempty ι₂]
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmStat x y =
        ((pooledRankMeanRight x y - pooledRankMeanLeft x y) /
            ((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ))) *
          (((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) /
            √((Fintype.card ι₁ : ℝ) * bmVarX x y + (Fintype.card ι₂ : ℝ) * bmVarY x y)) ∧
      bmStat x y =
        ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) *
            (pooledRankMeanRight x y - pooledRankMeanLeft x y)) /
          (((Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ)) *
            √((Fintype.card ι₁ : ℝ) * bmVarX x y + (Fintype.card ι₂ : ℝ) * bmVarY x y)) := by
  set n : ℝ := (Fintype.card ι₁ : ℝ)
  set m : ℝ := (Fintype.card ι₂ : ℝ)
  have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm0 : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hnm : 0 < n * m := mul_pos hn0 hm0
  have hs_eq : √(bmVar x y) = √(n * bmVarX x y + m * bmVarY x y) / (n * m) := by
    have hcomb : bmVar x y = (n * bmVarX x y + m * bmVarY x y) / (n * m) ^ 2 := by
      rw [bmVar_def]; change bmVarX x y / (n * m ^ 2) + bmVarY x y / (n ^ 2 * m) = _
      field_simp [hn0.ne', hm0.ne']
    rw [hcomb, _root_.Real.sqrt_div
      (add_nonneg (mul_nonneg hn0.le (bmVarX_nonneg x y)) (mul_nonneg hm0.le (bmVarY_nonneg x y))),
      _root_.Real.sqrt_sq hnm.le]
  have h1 : bmStat x y =
      ((pooledRankMeanRight x y - pooledRankMeanLeft x y) / (n + m)) *
        ((n * m) / √(n * bmVarX x y + m * bmVarY x y)) := by
    rw [bmStat_def, sampleStochasticSuperiority_eq_pooledRankMean_sub_div_add_half, hs_eq]
    change ((pooledRankMeanRight x y - pooledRankMeanLeft x y) / (n + m) + 1 / 2 - 1 / 2) /
      (√(n * bmVarX x y + m * bmVarY x y) / (n * m)) = _
    rw [add_sub_cancel_right, div_div_eq_mul_div, mul_div_assoc]
  refine ⟨h1, h1.trans ?_⟩
  rw [div_mul_div_comm, mul_comm (n + m),
    mul_comm (pooledRankMeanRight x y - pooledRankMeanLeft x y)]

/-- Satterthwaite–Welch degrees of freedom $\nu$ for the Brunner–Munzel $t$-approximation:
$\nu = (s_x^2 / m + s_y^2 / n)^2 / (s_x^4 / ((n - 1) m^2) + s_y^4 / (n^2 (m - 1)))$. -/
noncomputable def bmDegreesOfFreedom (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (bmVarX x y / (Fintype.card ι₂ : ℝ) + bmVarY x y / (Fintype.card ι₁ : ℝ)) ^ 2 /
    ((bmVarX x y) ^ 2 / (((Fintype.card ι₁ : ℝ) - 1) * (Fintype.card ι₂ : ℝ) ^ 2) +
      (bmVarY x y) ^ 2 / ((Fintype.card ι₁ : ℝ) ^ 2 * ((Fintype.card ι₂ : ℝ) - 1)))

/-- Unfolding formula for `bmDegreesOfFreedom`. -/
theorem bmDegreesOfFreedom_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmDegreesOfFreedom x y =
      (bmVarX x y / (Fintype.card ι₂ : ℝ) + bmVarY x y / (Fintype.card ι₁ : ℝ)) ^ 2 /
        ((bmVarX x y) ^ 2 / (((Fintype.card ι₁ : ℝ) - 1) * (Fintype.card ι₂ : ℝ) ^ 2) +
          (bmVarY x y) ^ 2 / ((Fintype.card ι₁ : ℝ) ^ 2 * ((Fintype.card ι₂ : ℝ) - 1))) := rfl

/-- When $n, m \ge 2$ and $s^2 > 0$, the Satterthwaite degrees of freedom $\nu$ satisfies the
classic sandwich $\min(n - 1, m - 1) \le \nu \le n + m - 2$ (in particular $0 < \nu$). -/
theorem bmDegreesOfFreedom_bounds (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hs : 0 < bmVar x y) :
    min ((Fintype.card ι₁ : ℝ) - 1) ((Fintype.card ι₂ : ℝ) - 1) ≤ bmDegreesOfFreedom x y ∧
    bmDegreesOfFreedom x y ≤ (Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ) - 2 ∧
    0 < bmDegreesOfFreedom x y := by
  set n : ℝ := (Fintype.card ι₁ : ℝ)
  set m : ℝ := (Fintype.card ι₂ : ℝ)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hn1 : 0 < n - 1 := by linarith
  have hm1 : 0 < m - 1 := by linarith
  set a : ℝ := bmVarX x y / m
  set b : ℝ := bmVarY x y / n
  have ha : 0 ≤ a := div_nonneg (bmVarX_nonneg x y) (by linarith)
  have hb : 0 ≤ b := div_nonneg (bmVarY_nonneg x y) (by linarith)
  have hab_pos : 0 < a + b := by
    rw [bmVar_def] at hs
    have heq : bmVarX x y / (n * m ^ 2) + bmVarY x y / (n ^ 2 * m) = (a + b) / (n * m) := by
      dsimp [a, b]; field_simp [show n ≠ 0 by linarith, show m ≠ 0 by linarith]
    change 0 < bmVarX x y / (n * m ^ 2) + bmVarY x y / (n ^ 2 * m) at hs
    rw [heq] at hs
    exact (div_pos_iff_of_pos_right (by positivity : 0 < n * m)).mp hs
  have hnu : bmDegreesOfFreedom x y =
      (a + b) ^ 2 / (a ^ 2 / (n - 1) + b ^ 2 / (m - 1)) := by
    rw [bmDegreesOfFreedom_def]
    change (a + b) ^ 2 / ((bmVarX x y) ^ 2 / ((n - 1) * m ^ 2) +
      (bmVarY x y) ^ 2 / (n ^ 2 * (m - 1))) = _
    congr 1
    dsimp [a, b]
    field_simp [hn1.ne', hm1.ne', show n ≠ 0 by linarith, show m ≠ 0 by linarith]
  have hden_pos : 0 < a ^ 2 / (n - 1) + b ^ 2 / (m - 1) := by
    have hsq_pos : 0 < a ^ 2 + b ^ 2 := by
      linarith [sq_pos_of_pos hab_pos, sq_nonneg (a - b), add_sq a b, sub_sq a b]
    rcases lt_or_eq_of_le (sq_nonneg a) with ha2 | ha2
    · exact add_pos_of_pos_of_nonneg (div_pos ha2 hn1) (div_nonneg (sq_nonneg b) hm1.le)
    · have hb2 : 0 < b ^ 2 := by linarith
      exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg a) hn1.le) (div_pos hb2 hm1)
  have hlow : min (n - 1) (m - 1) ≤ bmDegreesOfFreedom x y := by
    rw [hnu, le_div_iff₀ hden_pos]
    have hmin_pos : 0 < min (n - 1) (m - 1) := lt_min hn1 hm1
    have h1 : a ^ 2 / (n - 1) ≤ a ^ 2 / min (n - 1) (m - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg a) hmin_pos (min_le_left _ _)
    have h2 : b ^ 2 / (m - 1) ≤ b ^ 2 / min (n - 1) (m - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg b) hmin_pos (min_le_right _ _)
    have h3 : min (n - 1) (m - 1) * (a ^ 2 / (n - 1) + b ^ 2 / (m - 1)) ≤ a ^ 2 + b ^ 2 := by
      calc min (n - 1) (m - 1) * (a ^ 2 / (n - 1) + b ^ 2 / (m - 1))
          ≤ min (n - 1) (m - 1) * (a ^ 2 / min (n - 1) (m - 1) + b ^ 2 / min (n - 1) (m - 1)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hmin_pos.le
        _ = a ^ 2 + b ^ 2 := by field_simp [hmin_pos.ne']
    nlinarith
  have hhigh : bmDegreesOfFreedom x y ≤ n + m - 2 := by
    rw [hnu, div_le_iff₀ hden_pos]
    have hcs : ((n - 1) + (m - 1)) * (a ^ 2 / (n - 1) + b ^ 2 / (m - 1)) - (a + b) ^ 2 =
        (a * (m - 1) - b * (n - 1)) ^ 2 / ((n - 1) * (m - 1)) := by
      field_simp [hn1.ne', hm1.ne']; ring
    have hnn : 0 ≤ (a * (m - 1) - b * (n - 1)) ^ 2 / ((n - 1) * (m - 1)) := by positivity
    linarith
  exact ⟨hlow, hhigh, lt_of_lt_of_le (lt_min hn1 hm1) hlow⟩

/-- Survival function $S_\nu(t) = 1 - F_\nu(t)$ of Student's $t$-distribution with $\nu$ degrees of
freedom (`TauCeti.Probability.studentTMeasure ν`). -/
noncomputable def studentTSurvival (ν t : ℝ) : ℝ :=
  1 - cdf (TauCeti.Probability.studentTMeasure ν) t

/-- Unfolding formula for `studentTSurvival`. -/
theorem studentTSurvival_def (ν t : ℝ) :
    studentTSurvival ν t = 1 - cdf (TauCeti.Probability.studentTMeasure ν) t := rfl

/-- Two-tailed $p$-value $p = 2 S_\nu(|W|)$ of the Brunner–Munzel test. -/
noncomputable def bmPValue (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  2 * studentTSurvival (bmDegreesOfFreedom x y) |bmStat x y|

/-- Unfolding formula for `bmPValue`. -/
theorem bmPValue_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmPValue x y = 2 * studentTSurvival (bmDegreesOfFreedom x y) |bmStat x y| := rfl

/-- When $0 < \nu$, the two-tailed Brunner–Munzel $p$-value lies in $(0, 1]$ (equaling $1$ iff
$W = 0$). -/
theorem bmPValue_mem_Ioc {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hν : 0 < bmDegreesOfFreedom x y) :
    bmPValue x y ∈ Set.Ioc 0 1 := by
  set ν := bmDegreesOfFreedom x y
  have hprob : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  rw [bmPValue_def, studentTSurvival_def, Set.mem_Ioc]
  have hcdf_0 : cdf (TauCeti.Probability.studentTMeasure ν) 0 = 1 / 2 := by
    rw [TauCeti.Probability.cdf_studentTMeasure_eq hν, ite_eq_right (by norm_num)]
    have harg : ν / (ν + (0 : ℝ) ^ 2) = 1 := by simp [hν.ne']
    rw [harg, TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by linarith) one_half_pos le_rfl]
    ring
  have hcdf_ge : 1 / 2 ≤ cdf (TauCeti.Probability.studentTMeasure ν) |bmStat x y| := by
    rw [← hcdf_0]
    exact monotone_cdf _ (abs_nonneg _)
  have hcdf_lt : cdf (TauCeti.Probability.studentTMeasure ν) |bmStat x y| < 1 := by
    have hlt := TauCeti.Probability.strictMono_cdf_studentTMeasure hν
      (by linarith : |bmStat x y| < |bmStat x y| + 1)
    exact lt_of_lt_of_le hlt (cdf_le_one _ _)
  exact ⟨by linarith, by linarith⟩

/-- Direct linear 95% confidence interval $I_1 = [\hat{\theta} - Q_\nu(0.975) s, \hat{\theta} +
Q_\nu(0.975) s]$ associated with the Brunner–Munzel test. -/
noncomputable def bmConfIntLinear (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Set ℝ :=
  let θ_hat := sampleStochasticSuperiority x y
  let q := (TauCeti.Probability.studentTMeasure (bmDegreesOfFreedom x y)).quantile (975 / 1000)
  let s := √(bmVar x y)
  Set.Icc (θ_hat - q * s) (θ_hat + q * s)

/-- Unfolding formula for `bmConfIntLinear`. -/
theorem bmConfIntLinear_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmConfIntLinear x y =
      Set.Icc
        (sampleStochasticSuperiority x y -
          (TauCeti.Probability.studentTMeasure (bmDegreesOfFreedom x y)).quantile (975 / 1000) *
            √(bmVar x y))
        (sampleStochasticSuperiority x y +
          (TauCeti.Probability.studentTMeasure (bmDegreesOfFreedom x y)).quantile (975 / 1000) *
            √(bmVar x y)) := rfl

/-- Compatibility between the two-tailed Student-$t$ $p$-value and the linear confidence interval
$I_1$: whenever $0 < \nu$ and $0 < s^2$, $p < 0.05 \iff 1 / 2 \notin I_1$. -/
theorem bmPValue_lt_iff_half_notMem_bmConfIntLinear {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hn : 2 ≤ Fintype.card ι₁) (hm : 2 ≤ Fintype.card ι₂) (hs : 0 < bmVar x y) :
    bmPValue x y < 5 / 100 ↔ (1 / 2 : ℝ) ∉ bmConfIntLinear x y := by
  have hν : 0 < bmDegreesOfFreedom x y := (bmDegreesOfFreedom_bounds hn hm hs).2.2
  set ν := bmDegreesOfFreedom x y
  set μ := TauCeti.Probability.studentTMeasure ν
  have hprob : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  have hs_sqrt : 0 < √(bmVar x y) := _root_.Real.sqrt_pos.mpr hs
  have hq_cdf : cdf μ (μ.quantile (975 / 1000)) = 975 / 1000 :=
    Measure.cdf_quantile μ (TauCeti.Probability.continuous_cdf_studentTMeasure hν)
      (by norm_num) (by norm_num)
  have hp_iff : bmPValue x y < 5 / 100 ↔ 975 / 1000 < cdf μ |bmStat x y| := by
    rw [bmPValue_def, studentTSurvival_def]
    change 2 * (1 - cdf μ |bmStat x y|) < 5 / 100 ↔ _
    constructor <;> intro h <;> linarith
  have hcdf_iff : 975 / 1000 < cdf μ |bmStat x y| ↔ μ.quantile (975 / 1000) < |bmStat x y| := by
    have hsm := (TauCeti.Probability.strictMono_cdf_studentTMeasure hν).lt_iff_lt
      (a := μ.quantile (975 / 1000)) (b := |bmStat x y|)
    rw [hq_cdf] at hsm
    exact hsm
  have hmem_iff : (1 / 2 : ℝ) ∈ bmConfIntLinear x y ↔ |bmStat x y| ≤ μ.quantile (975 / 1000) := by
    rw [bmConfIntLinear_def, Set.mem_Icc, bmStat_def, abs_div, abs_of_pos hs_sqrt,
      div_le_iff₀ hs_sqrt, abs_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rw [hp_iff, hcdf_iff, hmem_iff, not_le]

/-- Concrete boundary-overshoot witness (`main.tex`, line 181): on $x = (1, 2)$ and $y = (2, 2)$
($\hat{\theta} = 3 / 4$, $s = 1 / 4$, $\nu = 1$), the upper endpoint of `bmConfIntLinear x y`
strictly exceeds $1$, so $I_1 \not\subseteq [0, 1]$. -/
theorem exists_bmConfIntLinear_not_subset_Icc :
    let x : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![2, 2]
    ¬ (bmConfIntLinear x y ⊆ Set.Icc 0 1) := by
  intro x y hsub
  have htheta : sampleStochasticSuperiority x y = 3 / 4 := by
    simp only [sampleStochasticSuperiority_def, Fin.sum_univ_two, Fintype.card_fin, x, y]
    norm_num [heaviside_def]
  have hsx : bmVarX x y = 1 / 2 := by
    rw [bmVarX_eq_besselSampleVar, besselSampleVar_def]
    have hdiff : ∀ i : Fin 2,
        pooledRankLeft x y i - midrank x i = ∑ j : Fin 2, heaviside (x i - y j) :=
      fun i ↦ ((sum_heaviside_sub_eq_midrank_sub_pooledRankLeft x y i).1).symm
    simp_rw [hdiff]
    simp only [Fintype.card_fin, Fin.sum_univ_two, x, y]
    norm_num [heaviside_def]
  have hsy : bmVarY x y = 0 := by
    rw [bmVarY_eq_besselSampleVar, besselSampleVar_def]
    have hdiff : ∀ j : Fin 2,
        pooledRankRight x y j - midrank y j = ∑ i : Fin 2, heaviside (y j - x i) :=
      fun j ↦ (sum_heaviside_sub_eq_pooledRankRight_sub_midrank x y j).symm
    simp_rw [hdiff]
    simp only [Fintype.card_fin, Fin.sum_univ_two, x, y]
    norm_num [heaviside_def]
  have hs : bmVar x y = 1 / 16 := by
    rw [bmVar_def, hsx, hsy]; simp only [Fintype.card_fin]; norm_num
  have hnu : bmDegreesOfFreedom x y = 1 := by
    rw [bmDegreesOfFreedom_def, hsx, hsy]; simp only [Fintype.card_fin]; norm_num
  have hq_gt_one : 1 < (TauCeti.Probability.studentTMeasure 1).quantile (975 / 1000) := by
    have hprob : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_studentTMeasure one_pos
    rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num),
      TauCeti.Probability.studentTMeasure_one,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    have harctan : _root_.Real.arctan ((1 - 0) / (1 : ℝ≥0)) = _root_.Real.pi / 4 := by
      simp [_root_.Real.arctan_one]
    rw [harctan]
    have hdiv : _root_.Real.pi / 4 / _root_.Real.pi = 1 / 4 := by
      field_simp [_root_.Real.pi_pos.ne']
    rw [hdiv]
    norm_num
  have hupper_mem : sampleStochasticSuperiority x y +
      (TauCeti.Probability.studentTMeasure (bmDegreesOfFreedom x y)).quantile (975 / 1000) *
        √(bmVar x y) ∈ bmConfIntLinear x y := by
    rw [bmConfIntLinear_def, Set.mem_Icc]
    have hq_pos : 0 < (TauCeti.Probability.studentTMeasure 1).quantile (975 / 1000) :=
      lt_trans zero_lt_one hq_gt_one
    have hnn : 0 ≤ (TauCeti.Probability.studentTMeasure (bmDegreesOfFreedom x y)).quantile
        (975 / 1000) * √(bmVar x y) := by
      rw [hnu]; exact mul_nonneg hq_pos.le (_root_.Real.sqrt_nonneg _)
    exact ⟨by linarith, le_rfl⟩
  have hle1 : sampleStochasticSuperiority x y +
      (TauCeti.Probability.studentTMeasure (bmDegreesOfFreedom x y)).quantile (975 / 1000) *
        √(bmVar x y) ≤ 1 := (hsub hupper_mem).2
  have hsqrt_s : √(bmVar x y) = 1 / 4 := by
    rw [hs, show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, _root_.Real.sqrt_sq (by norm_num)]
  rw [htheta, hnu, hsqrt_s] at hle1
  linarith

/-- Logit transformation $g(u) = \log(u / (1 - u))$ on $(0, 1)$, paired with its inverse
`Real.sigmoid` ($g^{-1}(z) = \exp(z) / (1 + \exp(z)) = (1 + \exp(-z))^{-1}$). -/
noncomputable def logit (u : ℝ) : ℝ := _root_.Real.log (u / (1 - u))

/-- Unfolding formula for `logit`. -/
theorem logit_def (u : ℝ) : logit u = _root_.Real.log (u / (1 - u)) := rfl

/-- Explicit exponential-ratio form $\exp(z) / (1 + \exp(z))$ of `Real.sigmoid z`. -/
theorem sigmoid_eq_exp_div_one_add_exp (z : ℝ) :
    _root_.Real.sigmoid z = _root_.Real.exp z / (1 + _root_.Real.exp z) := by
  rw [_root_.Real.sigmoid_def, _root_.Real.exp_neg]
  have hexp : 0 < _root_.Real.exp z := _root_.Real.exp_pos z
  field_simp [hexp.ne']
  ring

/-- `Real.sigmoid` and `logit` are two-sided inverses between $\mathbb{R}$ and $(0, 1)$. -/
theorem logit_sigmoid_inv :
    (∀ z : ℝ, logit (_root_.Real.sigmoid z) = z) ∧
    (∀ {u : ℝ}, 0 < u → u < 1 → _root_.Real.sigmoid (logit u) = u) :=
  ⟨fun z ↦ _root_.Real.log_sigmoid_div_one_sub z,
   fun hu0 hu1 ↦ _root_.Real.sigmoid_log_div_one_sub hu0 hu1⟩

/-- Logit-transformed 95% confidence interval $I_2$ associated with the Brunner–Munzel test:
$I_2 = [g^{-1}(g(\hat{\theta}) - \delta), g^{-1}(g(\hat{\theta}) + \delta)]$ where
$\delta = (196 / 100) s / (\hat{\theta}(1 - \hat{\theta}))$. -/
noncomputable def bmConfIntLogit (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Set ℝ :=
  let θ_hat := sampleStochasticSuperiority x y
  let δ := (196 / 100 : ℝ) * √(bmVar x y) / (θ_hat * (1 - θ_hat))
  Set.Icc (_root_.Real.sigmoid (logit θ_hat - δ)) (_root_.Real.sigmoid (logit θ_hat + δ))

/-- Unfolding formula for `bmConfIntLogit`. -/
theorem bmConfIntLogit_def (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    bmConfIntLogit x y =
      Set.Icc
        (_root_.Real.sigmoid (logit (sampleStochasticSuperiority x y) -
          (196 / 100 : ℝ) * √(bmVar x y) /
            (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))))
        (_root_.Real.sigmoid (logit (sampleStochasticSuperiority x y) +
          (196 / 100 : ℝ) * √(bmVar x y) /
            (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y)))) := rfl

/-- Whenever $0 < \hat{\theta} < 1$, the logit-transformed confidence interval $I_2$ satisfies
$I_2 \subseteq (0, 1)$ and $\hat{\theta} \in I_2$ (`main.tex`, line 185). -/
theorem bmConfIntLogit_subset_Ioo {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (h0 : 0 < sampleStochasticSuperiority x y) (h1 : sampleStochasticSuperiority x y < 1) :
    bmConfIntLogit x y ⊆ Set.Ioo 0 1 ∧
      sampleStochasticSuperiority x y ∈ bmConfIntLogit x y := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · rw [bmConfIntLogit_def, Set.mem_Icc] at hu
    exact ⟨lt_of_lt_of_le (_root_.Real.sigmoid_pos _) hu.1,
      lt_of_le_of_lt hu.2 (_root_.Real.sigmoid_lt_one _)⟩
  · rw [bmConfIntLogit_def, Set.mem_Icc]
    have hδ : 0 ≤ (196 / 100 : ℝ) * √(bmVar x y) /
        (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y)) :=
      div_nonneg (by positivity) (mul_nonneg h0.le (sub_nonneg.mpr h1.le))
    have hmid : _root_.Real.sigmoid (logit (sampleStochasticSuperiority x y)) =
        sampleStochasticSuperiority x y :=
      _root_.Real.sigmoid_log_div_one_sub h0 h1
    refine ⟨?_, ?_⟩
    · calc
        _root_.Real.sigmoid (logit (sampleStochasticSuperiority x y) -
            (196 / 100 : ℝ) * √(bmVar x y) /
              (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) ≤
          _root_.Real.sigmoid (logit (sampleStochasticSuperiority x y)) :=
            _root_.Real.sigmoid_monotone (by linarith)
        _ = sampleStochasticSuperiority x y := hmid
    · calc
        sampleStochasticSuperiority x y =
          _root_.Real.sigmoid (logit (sampleStochasticSuperiority x y)) := hmid.symm
        _ ≤ _root_.Real.sigmoid (logit (sampleStochasticSuperiority x y) +
              (196 / 100 : ℝ) * √(bmVar x y) /
                (sampleStochasticSuperiority x y * (1 - sampleStochasticSuperiority x y))) :=
            _root_.Real.sigmoid_monotone (by linarith)

end BrunnerMunzelTest

/-! ### 2. Studentized permutation Brunner–Munzel test (`main.tex`, lines 189–196) -/

section PermutationBM

/-- Split a pooled observation vector `z : Fin (n + m) → ℝ` into the first `n` observations and
the remaining `m` observations, and evaluate the two-sided studentized Brunner–Munzel magnitude
`|bmStat|`. -/
noncomputable def bmPooledAbsStat (n m : ℕ) (z : Fin (n + m) → ℝ) : ℝ :=
  |bmStat (fun i : Fin n ↦ z (Fin.castAdd m i)) (fun j : Fin m ↦ z (Fin.natAdd n j))|

/-- Unfolding formula for `bmPooledAbsStat`. -/
theorem bmPooledAbsStat_def (n m : ℕ) (z : Fin (n + m) → ℝ) :
    bmPooledAbsStat n m z =
      |bmStat (fun i : Fin n ↦ z (Fin.castAdd m i)) (fun j : Fin m ↦ z (Fin.natAdd n j))| := rfl

/-- `bmPooledAbsStat n m` is Borel measurable on `Fin (n + m) → ℝ`. -/
theorem measurable_bmPooledAbsStat (n m : ℕ) : Measurable (bmPooledAbsStat n m) := by
  let xFn : (Fin (n + m) → ℝ) → Fin n → ℝ := fun z i ↦ z (Fin.castAdd m i)
  let yFn : (Fin (n + m) → ℝ) → Fin m → ℝ := fun z j ↦ z (Fin.natAdd n j)
  have hx_meas : ∀ i : Fin n, Measurable (fun z : Fin (n + m) → ℝ ↦ xFn z i) :=
    fun i ↦ measurable_pi_apply (Fin.castAdd m i)
  have hy_meas : ∀ j : Fin m, Measurable (fun z : Fin (n + m) → ℝ ↦ yFn z j) :=
    fun j ↦ measurable_pi_apply (Fin.natAdd n j)
  have htheta_meas : Measurable (fun z ↦ sampleStochasticSuperiority (xFn z) (yFn z)) := by
    simp only [sampleStochasticSuperiority_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_heaviside.comp ((hy_meas j).sub (hx_meas i))).div_const _
  have hsx_meas : Measurable (fun z ↦ bmVarX (xFn z) (yFn z)) := by
    simp_rw [bmVarX_eq_besselSampleVar, besselSampleVar_def]
    have hdiff : ∀ (z : Fin (n + m) → ℝ) (i : Fin n),
        pooledRankLeft (xFn z) (yFn z) i - midrank (xFn z) i =
          ∑ j : Fin m, heaviside (xFn z i - yFn z j) :=
      fun z i ↦ ((sum_heaviside_sub_eq_midrank_sub_pooledRankLeft (xFn z) (yFn z) i).1).symm
    simp_rw [hdiff]
    have hd_meas : ∀ i : Fin n,
        Measurable (fun z : Fin (n + m) → ℝ ↦ ∑ j : Fin m, heaviside (xFn z i - yFn z j)) :=
      fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_heaviside.comp ((hx_meas i).sub (hy_meas j))
    exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
      ((hd_meas i).sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        hd_meas k))).pow_const 2
  have hsy_meas : Measurable (fun z ↦ bmVarY (xFn z) (yFn z)) := by
    simp_rw [bmVarY_eq_besselSampleVar, besselSampleVar_def,
      ← sum_heaviside_sub_eq_pooledRankRight_sub_midrank]
    have hd_meas : ∀ j : Fin m,
        Measurable (fun z : Fin (n + m) → ℝ ↦ ∑ i : Fin n, heaviside (yFn z j - xFn z i)) :=
      fun j ↦ Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_heaviside.comp ((hy_meas j).sub (hx_meas i))
    exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      ((hd_meas j).sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        hd_meas k))).pow_const 2
  have hvar_meas : Measurable (fun z ↦ bmVar (xFn z) (yFn z)) := by
    simp only [bmVar_def]
    exact (hsx_meas.div_const _).add (hsy_meas.div_const _)
  have hstat_meas : Measurable (bmPooledAbsStat n m) := by
    unfold bmPooledAbsStat bmStat
    exact continuous_abs.measurable.comp ((htheta_meas.sub measurable_const).div
      (_root_.Real.continuous_sqrt.measurable.comp hvar_meas))
  exact hstat_meas

/-- Exact permutation-based Brunner–Munzel $p$-value (Neubert and Brunner, 2007; `main.tex`,
lines 189–196), defined as the Fisher–Pitman permutation `randomizationPValue` of
`bmPooledAbsStat n m` over `DomMulAct (Equiv.Perm (Fin (n + m)))`. -/
noncomputable def bmPermutationPValue {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  randomizationPValue (DomMulAct (Equiv.Perm (Fin (n + m)))) (bmPooledAbsStat n m)
    (Fin.append x y)

/-- Unfolding formula for `bmPermutationPValue`. -/
theorem bmPermutationPValue_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    bmPermutationPValue x y =
      randomizationPValue (DomMulAct (Equiv.Perm (Fin (n + m)))) (bmPooledAbsStat n m)
        (Fin.append x y) := rfl

/-- **Finite-Sample Conservativeness / Type-I Error Control of the Permutation BM Test**
(`main.tex`, lines 189–196): for any sample sizes $n, m$ (arbitrarily small), any common Borel
probability distribution $F$ on $\mathbb{R}$, and any significance level $\alpha \ge 0$,
$\mathbb{P}(p_{\mathrm{perm}}(X, Y) \le \alpha) \le \alpha$ under independent i.i.d. samples
$X_1, \dots, X_n, Y_1, \dots, Y_m \sim F$ (never exceeding $\alpha$). -/
theorem measureReal_bmPermutationPValue_le {n m : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F]
    {α : ℝ} (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Fin n ↦ F).prod (Measure.pi fun _ : Fin m ↦ F)).real
      {p : (Fin n → ℝ) × (Fin m → ℝ) | bmPermutationPValue p.1 p.2 ≤ α} ≤ α := by
  have hmp : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2)
      ((Measure.pi fun _ : Fin n ↦ F).prod (Measure.pi fun _ : Fin m ↦ F))
      (Measure.pi fun _ : Fin (n + m) ↦ F) := by
    let e_sum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ ℝ)
    let e_fin := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) ↦ ℝ) finSumFinEquiv
    have hmp1 : MeasurePreserving e_sum.symm
        ((Measure.pi fun _ : Fin n ↦ F).prod (Measure.pi fun _ : Fin m ↦ F))
        (Measure.pi fun _ : Fin n ⊕ Fin m ↦ F) :=
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m ↦ F)).symm
    have hmp2 : MeasurePreserving e_fin
        (Measure.pi fun _ : Fin n ⊕ Fin m ↦ F)
        (Measure.pi fun _ : Fin (n + m) ↦ F) :=
      measurePreserving_piCongrLeft (fun _ : Fin (n + m) ↦ F) finSumFinEquiv
    have hmeas_app : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2) := by
      refine Measurable.of_eval fun k ↦ Fin.addCases ?_ ?_ k
      · intro i
        simp only [Fin.append_left]
        exact (measurable_pi_apply i).comp measurable_fst
      · intro j
        simp only [Fin.append_right]
        exact (measurable_pi_apply j).comp measurable_snd
    refine (hmp2.comp hmp1).congr hmeas_app (Filter.Eventually.of_forall fun p ↦ ?_)
    ext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    rcases s with i | j
    · simp [e_fin, e_sum, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        MeasurableEquiv.sumPiEquivProdPi, Fin.append_left]
    · simp [e_fin, e_sum, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        MeasurableEquiv.sumPiEquivProdPi, Fin.append_right]
  let G := DomMulAct (Equiv.Perm (Fin (n + m)))
  have hmeas_set : MeasurableSet
      {z : Fin (n + m) → ℝ | randomizationPValue G (bmPooledAbsStat n m) z ≤ α} := by
    classical
    have hmeas_pv : Measurable (fun z : Fin (n + m) → ℝ ↦
        randomizationPValue G (bmPooledAbsStat n m) z) := by
      have hcard_meas : Measurable (fun z : Fin (n + m) → ℝ ↦
          (orbitGeCount G (bmPooledAbsStat n m) z : ℝ)) := by
        have heq : (fun z : Fin (n + m) → ℝ ↦ (orbitGeCount G (bmPooledAbsStat n m) z : ℝ)) =
            fun z ↦ ∑ g : G,
              if bmPooledAbsStat n m z ≤ bmPooledAbsStat n m (g • z) then (1 : ℝ) else 0 := by
          ext z
          rw [orbitGeCount_def, Finset.card_filter]
          push_cast
          rfl
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun g _ ↦
          Measurable.ite (measurableSet_le (measurable_bmPooledAbsStat n m)
            ((measurable_bmPooledAbsStat n m).comp (measurable_const_smul g)))
            measurable_const measurable_const
      simpa only [randomizationPValue_def] using hcard_meas.div_const _
    exact hmeas_pv measurableSet_Iic
  have hpre : {p : (Fin n → ℝ) × (Fin m → ℝ) | bmPermutationPValue p.1 p.2 ≤ α} =
      (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2) ⁻¹'
        {z | randomizationPValue G (bmPooledAbsStat n m) z ≤ α} := rfl
  rw [hpre, measureReal_def, hmp.measure_preimage hmeas_set.nullMeasurableSet, ← measureReal_def]
  exact measureReal_permutation_pi_le F (measurable_bmPooledAbsStat n m) hα

end PermutationBM

end Papers.arxiv_2609_19986
