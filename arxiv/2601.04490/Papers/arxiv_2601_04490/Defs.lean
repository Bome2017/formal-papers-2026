module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "The Weighted Kolmogorov
   Metric Does Not Restore the Berry--Esseen Rate: Exact Rates for Heavy-Tailed Sums and an
   Impossibility Theorem", arXiv:2601.04490 (v2), https://arxiv.org/abs/2601.04490. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.Cdf.MultivariateConvergence
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Weighted Kolmogorov Risk Metric, Assumptions, and Operational Definitions

This module defines the core mathematical objects of `esson_born.tex`
(`arXiv:2601.04490v2`) inside `namespace Papers.arxiv_2601_04490` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:
* The exhaustion weight $w_q(t) := (1 + h(t))^{-q}$ and weighted Kolmogorov metric $d_{K,h,q}$
  on cumulative distribution functions and Borel probability measures on $\mathbb{R}$.
* The sub-cubic moment assumption ($\mathbb{E}|X - \mu|^{2+\delta} < \infty$,
  $\sigma^2 = \mathrm{Var}(X) \in (0, \infty)$), regular exhaustion assumption ($h \asymp |t|$ at
  infinity), local boundedness refinement, and asymptotic comparability relation $f \asymp g$.
* The regularly varying tail predicate, truncated core variable $X_i^{(R)}$, truncated third moment
  $M_3(R)$, truncated core variance $\tau_R^2$, tail remainder, and standardized partial sums $Z_n$.
* The multivariate weighted Kolmogorov metric $d^{(d)}_{K,h,q}$ on $\mathbb{R}^d$ and the
  operational calibration/diagnostic constructions (hybrid acceptance, grid robustness
  $d_{\mathrm{rob}}$, VaR-centered exhaustion $h_\alpha$, and parametric bootstrap critical values
  and $p$-values).

## Main declarations

* `Papers.arxiv_2601_04490.exhaustionWeight`,
  `Papers.arxiv_2601_04490.weightedKolmogorovDist`,
  `Papers.arxiv_2601_04490.weightedKolmogorovMeasureDist`.
* `Papers.arxiv_2601_04490.HasSubCubicMoment`,
  `Papers.arxiv_2601_04490.IsRegularExhaustion`,
  `Papers.arxiv_2601_04490.IsLocallyBoundedExhaustion`,
  `Papers.arxiv_2601_04490.AsympInf`,
  `Papers.arxiv_2601_04490.HasPaperRegVarTail`.
* `Papers.arxiv_2601_04490.coreTruncRV`,
  `Papers.arxiv_2601_04490.truncThirdMoment`,
  `Papers.arxiv_2601_04490.truncCoreVar`,
  `Papers.arxiv_2601_04490.tailRemainder`,
  `Papers.arxiv_2601_04490.stdPartialSum`.
* `Papers.arxiv_2601_04490.multivariateWeightedKolmogorovDist`,
  `Papers.arxiv_2601_04490.multivariateWeightedKolmogorovMeasureDist`,
  `Papers.arxiv_2601_04490.hybridAccept`,
  `Papers.arxiv_2601_04490.gridRobustnessDist`,
  `Papers.arxiv_2601_04490.varCenteredExhaustion`,
  `Papers.arxiv_2601_04490.bootstrapCriticalValue`,
  `Papers.arxiv_2601_04490.bootstrapPValue`.

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`).
* Eq. (1.1): `exhaustionWeight`, `weightedKolmogorovDist`, `weightedKolmogorovMeasureDist`.
* Assumption 1.1: `HasSubCubicMoment`.
* Assumption 1.2: `IsRegularExhaustion`, `IsLocallyBoundedExhaustion`.
* Section 2: `coreTruncRV`, `truncThirdMoment`, `truncCoreVar`, `tailRemainder`, `stdPartialSum`.
* Section 6: `hybridAccept`, `gridRobustnessDist`, `bootstrapCriticalValue`, `bootstrapPValue`.
* Definitions retained from the earlier January 2026 version to support Appendix A: `AsympInf`,
  `HasPaperRegVarTail`, `multivariateWeightedKolmogorovDist`,
  `multivariateWeightedKolmogorovMeasureDist`, `varCenteredExhaustion`.

## Formalization notes

Local `IsCdf` and `genInvCdf` definitions are provided in this module and bridged to Mathlib's
`ProbabilityTheory.cdf` (`isCdf_cdf`) and TauCeti's `Measure.quantile` (`genInvCdf_cdf`), keeping
this module self-contained with respect to the pinned `TauCeti` quantile API.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2601_04490

/-! ### 0. Cumulative Distribution Function Predicate and Generalized Inverse -/

/-- A function `F : ℝ → ℝ` is a cumulative distribution function if it is monotone,
right-continuous, tends to `0` at `-∞`, and tends to `1` at `+∞` (matching Mathlib's
`ProbabilityTheory.cdf` via `isCdf_cdf`). -/
structure IsCdf (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  right_continuous : ∀ x : ℝ, ContinuousWithinAt F (Set.Ici x) x
  tendsto_atBot : Tendsto F atBot (𝓝 0)
  tendsto_atTop : Tendsto F atTop (𝓝 1)

/-- Nonnegativity of any cumulative distribution function `IsCdf F`. -/
theorem IsCdf.nonneg {F : ℝ → ℝ} (hF : IsCdf F) (x : ℝ) : 0 ≤ F x :=
  hF.mono.le_of_tendsto hF.tendsto_atBot x

/-- Upper bound `F x ≤ 1` for any cumulative distribution function `IsCdf F`. -/
theorem IsCdf.le_one {F : ℝ → ℝ} (hF : IsCdf F) (x : ℝ) : F x ≤ 1 :=
  hF.mono.ge_of_tendsto hF.tendsto_atTop x

/-- Every measure's `ProbabilityTheory.cdf` satisfies `IsCdf`. -/
theorem isCdf_cdf (μ : Measure ℝ) : IsCdf (cdf μ) :=
  ⟨monotone_cdf μ, fun x ↦ (cdf μ).right_continuous x, tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩

/-- Generalized inverse (lower quantile) `genInvCdf F u := inf {x : ℝ | u ≤ F x}`. -/
def genInvCdf (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {x : ℝ | u ≤ F x}

/-- Evaluation lemma for `genInvCdf`. -/
lemma genInvCdf_apply (F : ℝ → ℝ) (u : ℝ) : genInvCdf F u = sInf {x : ℝ | u ≤ F x} := by rfl

/-- Bridge identifying `genInvCdf (cdf μ)` with `TauCeti`'s `Measure.quantile`. -/
theorem genInvCdf_cdf (μ : Measure ℝ) (u : ℝ) : genInvCdf (cdf μ) u = μ.quantile u := by
  rw [genInvCdf_apply, Measure.quantile_def]

/-! ### 1. Weighted Kolmogorov Weight and Metric -/

/-- The exhaustion weight $w_q(t) := (1 + h(t))^{-q}$ associated with an exhaustion function
$h : \mathbb{R} \to [0, \infty)$ and exponent $q \in \mathbb{R}$. -/
def exhaustionWeight (h : ℝ → ℝ) (q t : ℝ) : ℝ :=
  (1 + h t) ^ (-q)

/-- Unfolding identity for `exhaustionWeight`. -/
lemma exhaustionWeight_def (h : ℝ → ℝ) (q t : ℝ) :
    exhaustionWeight h q t = (1 + h t) ^ (-q) := by rfl

/-- Evaluation lemma for `exhaustionWeight`. -/
@[simp]
lemma exhaustionWeight_apply (h : ℝ → ℝ) (q t : ℝ) :
    exhaustionWeight h q t = (1 + h t) ^ (-q) := by rfl

/-- Positivity of `exhaustionWeight` whenever `0 ≤ h t`. -/
theorem exhaustionWeight_pos {h : ℝ → ℝ} {t : ℝ} (hh : 0 ≤ h t) (q : ℝ) :
    0 < exhaustionWeight h q t := by
  rw [exhaustionWeight_apply]
  exact Real.rpow_pos_of_pos (by linarith) (-q)

/-- Upper bound `exhaustionWeight h q t ≤ 1` whenever `0 ≤ h t` and `0 ≤ q`. -/
theorem exhaustionWeight_le_one {h : ℝ → ℝ} {t : ℝ} (hh : 0 ≤ h t) {q : ℝ} (hq : 0 ≤ q) :
    exhaustionWeight h q t ≤ 1 := by
  rw [exhaustionWeight_apply, Real.rpow_neg (by linarith)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hq)

/-- Antitonicity of `exhaustionWeight` in the exponent $q$ when $0 \le h(t)$. -/
theorem exhaustionWeight_anti_exponent {h : ℝ → ℝ} {t : ℝ} (hh : 0 ≤ h t) {q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) :
    exhaustionWeight h q₂ t ≤ exhaustionWeight h q₁ t := by
  rw [exhaustionWeight_apply, exhaustionWeight_apply]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- Weighted Kolmogorov distance between two real distribution functions $F, G : \mathbb{R} \to
\mathbb{R}$: $d_{K,h,q}(F, G) := \sup_{t \in \mathbb{R}} (1 + h(t))^{-q} |F(t) - G(t)|$. -/
def weightedKolmogorovDist (h : ℝ → ℝ) (q : ℝ) (F G : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ exhaustionWeight h q t * |F t - G t|)

/-- Unfolding identity for `weightedKolmogorovDist`. -/
lemma weightedKolmogorovDist_def (h : ℝ → ℝ) (q : ℝ) (F G : ℝ → ℝ) :
    weightedKolmogorovDist h q F G =
      sSup (Set.range fun t : ℝ ↦ exhaustionWeight h q t * |F t - G t|) := by rfl

/-- Weighted Kolmogorov distance between two Borel measures on $\mathbb{R}$ via their cumulative
distribution functions `ProbabilityTheory.cdf`. -/
def weightedKolmogorovMeasureDist (h : ℝ → ℝ) (q : ℝ) (μ ν : Measure ℝ) : ℝ :=
  weightedKolmogorovDist h q (cdf μ) (cdf ν)

/-- Unfolding identity for `weightedKolmogorovMeasureDist`. -/
lemma weightedKolmogorovMeasureDist_def (h : ℝ → ℝ) (q : ℝ) (μ ν : Measure ℝ) :
    weightedKolmogorovMeasureDist h q μ ν = weightedKolmogorovDist h q (cdf μ) (cdf ν) := by rfl

/-- Pointwise nonnegativity of the weighted discrepancy integrand when `0 ≤ h t`. -/
theorem weightedKolmogorovDist_term_nonneg {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t)
    (q : ℝ) (F G : ℝ → ℝ) (t : ℝ) :
    0 ≤ exhaustionWeight h q t * |F t - G t| :=
  mul_nonneg (exhaustionWeight_pos (hh t) q).le (abs_nonneg _)

/-- Boundedness above of the weighted discrepancy range when `F` and `G` take values in `[0, 1]`,
`0 ≤ h t`, and `0 ≤ q`. -/
theorem bddAbove_weightedKolmogorovDist_range {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {q : ℝ}
    (hq : 0 ≤ q) {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) :
    BddAbove (Set.range fun t : ℝ ↦ exhaustionWeight h q t * |F t - G t|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hdiff : |F t - G t| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hF1 t, hG0 t], by linarith [hG1 t, hF0 t]⟩
  exact (mul_le_mul (exhaustionWeight_le_one (hh t) hq) hdiff (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- Pointwise domination: `w_q(t) * |F t - G t| ≤ d_{K,h,q}(F, G)` whenever the range is bounded
above. -/
theorem mul_abs_sub_le_weightedKolmogorovDist {h : ℝ → ℝ} (q : ℝ) {F G : ℝ → ℝ}
    (hbdd : BddAbove (Set.range fun t : ℝ ↦ exhaustionWeight h q t * |F t - G t|)) (t : ℝ) :
    exhaustionWeight h q t * |F t - G t| ≤ weightedKolmogorovDist h q F G :=
  le_csSup hbdd ⟨t, rfl⟩

/-- Least-upper-bound characterization of `weightedKolmogorovDist` on `[0, 1]`-valued functions. -/
theorem weightedKolmogorovDist_le_iff {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t) {q : ℝ} (hq : 0 ≤ q)
    {F G : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) {c : ℝ} :
    weightedKolmogorovDist h q F G ≤ c ↔ ∀ t : ℝ, exhaustionWeight h q t * |F t - G t| ≤ c := by
  refine ⟨fun h t ↦ (mul_abs_sub_le_weightedKolmogorovDist q
    (bddAbove_weightedKolmogorovDist_range hh hq hF0 hF1 hG0 hG1) t).trans h, fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact h t

/-- Measure-level bound: `w_q(t) * |cdf μ t - cdf ν t| ≤ weightedKolmogorovMeasureDist h q μ ν`. -/
theorem mul_abs_cdf_sub_le_weightedKolmogorovMeasureDist {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t)
    {q : ℝ} (hq : 0 ≤ q) (μ ν : Measure ℝ) (t : ℝ) :
    exhaustionWeight h q t * |cdf μ t - cdf ν t| ≤ weightedKolmogorovMeasureDist h q μ ν :=
  mul_abs_sub_le_weightedKolmogorovDist q
    (bddAbove_weightedKolmogorovDist_range hh hq (cdf_nonneg μ) (cdf_le_one μ)
      (cdf_nonneg ν) (cdf_le_one ν)) t

/-- Measure-level least-upper-bound characterization of `weightedKolmogorovMeasureDist`. -/
theorem weightedKolmogorovMeasureDist_le_iff {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t)
    {q : ℝ} (hq : 0 ≤ q) (μ ν : Measure ℝ) {c : ℝ} :
    weightedKolmogorovMeasureDist h q μ ν ≤ c ↔
      ∀ t : ℝ, exhaustionWeight h q t * |cdf μ t - cdf ν t| ≤ c :=
  weightedKolmogorovDist_le_iff hh hq (cdf_nonneg μ) (cdf_le_one μ) (cdf_nonneg ν) (cdf_le_one ν)

/-- Upper bound `weightedKolmogorovMeasureDist h q μ ν ≤ sSup_t |cdf μ t - cdf ν t|` when
`0 ≤ h t` and `0 ≤ q`. -/
theorem weightedKolmogorovMeasureDist_le_sSup_abs_cdf_sub {h : ℝ → ℝ} (hh : ∀ t, 0 ≤ h t)
    {q : ℝ} (hq : 0 ≤ q) (μ ν : Measure ℝ) :
    weightedKolmogorovMeasureDist h q μ ν ≤ sSup (Set.range fun t : ℝ ↦ |cdf μ t - cdf ν t|) := by
  rw [weightedKolmogorovMeasureDist_le_iff hh hq]
  intro t
  have hbdd : BddAbove (Set.range fun s : ℝ ↦ |cdf μ s - cdf ν s|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one μ s, cdf_nonneg ν s],
      by linarith [cdf_le_one ν s, cdf_nonneg μ s]⟩
  calc exhaustionWeight h q t * |cdf μ t - cdf ν t|
      ≤ 1 * |cdf μ t - cdf ν t| :=
          mul_le_mul_of_nonneg_right (exhaustionWeight_le_one (hh t) hq) (abs_nonneg _)
    _ = |cdf μ t - cdf ν t| := one_mul _
    _ ≤ sSup (Set.range fun s : ℝ ↦ |cdf μ s - cdf ν s|) := le_csSup hbdd ⟨t, rfl⟩

/-! ### 2. Standing Assumptions and Regular Variation -/

/-- Assumption 1.1: there exists $\delta \in (0, 1]$ such that
$\mathbb{E}|X - \mu|^{2+\delta} < \infty$ and $\sigma^2 = \mathrm{Var}(X) \in (0, \infty)$. -/
def HasSubCubicMoment {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (δ : ℝ) :
    Prop :=
  0 < δ ∧ δ ≤ 1 ∧ AEMeasurable X P ∧ Integrable (fun ω ↦ |X ω - P[X]| ^ (2 + δ)) P ∧
    0 < Var[X; P]

/-- Characterization of `HasSubCubicMoment`. -/
@[simp]
lemma hasSubCubicMoment_iff {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω} {δ : ℝ} :
    HasSubCubicMoment X P δ ↔
      0 < δ ∧ δ ≤ 1 ∧ AEMeasurable X P ∧ Integrable (fun ω ↦ |X ω - P[X]| ^ (2 + δ)) P ∧
        0 < Var[X; P] :=
  Iff.rfl

/-- Asymptotic growth part of Assumption 1.2: $h : \mathbb{R} \to [0, \infty)$ is Borel measurable,
$h(t) \to \infty$ as $|t| \to \infty$, and there exist $c_1, c_2 > 0$ and $t_0 \ge 0$ such that
$c_1 |t| \le h(t) \le c_2 |t|$ for all $|t| \ge t_0$. Local boundedness (the remaining clause of
Assumption 1.2) is formalized separately as `IsLocallyBoundedExhaustion`. -/
def IsRegularExhaustion (h : ℝ → ℝ) (c₁ c₂ t₀ : ℝ) : Prop :=
  Measurable h ∧ (∀ t : ℝ, 0 ≤ h t) ∧ Tendsto h (cocompact ℝ) atTop ∧
    0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ |t| → c₁ * |t| ≤ h t ∧ h t ≤ c₂ * |t|

/-- Characterization of `IsRegularExhaustion`. -/
@[simp]
lemma isRegularExhaustion_iff {h : ℝ → ℝ} {c₁ c₂ t₀ : ℝ} :
    IsRegularExhaustion h c₁ c₂ t₀ ↔
      Measurable h ∧ (∀ t : ℝ, 0 ≤ h t) ∧ Tendsto h (cocompact ℝ) atTop ∧
        0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ |t| → c₁ * |t| ≤ h t ∧ h t ≤ c₂ * |t| :=
  Iff.rfl

/-- Local boundedness of an exhaustion function on compact symmetric intervals `[-R, R]`
(Assumption 1.2). -/
def IsLocallyBoundedExhaustion (h : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → BddAbove (h '' Set.Icc (-R) R)

/-- Characterization of `IsLocallyBoundedExhaustion`. -/
@[simp]
lemma isLocallyBoundedExhaustion_iff {h : ℝ → ℝ} :
    IsLocallyBoundedExhaustion h ↔ ∀ R : ℝ, 0 ≤ R → BddAbove (h '' Set.Icc (-R) R) :=
  Iff.rfl

/-- Every continuous function is locally bounded in the sense of `IsLocallyBoundedExhaustion`. -/
theorem isLocallyBoundedExhaustion_of_continuous {h : ℝ → ℝ} (hc : Continuous h) :
    IsLocallyBoundedExhaustion h :=
  fun _R _ ↦ (isCompact_Icc.image hc).bddAbove

/-- Coarse asymptotic comparability $f \asymp g$ as $|t| \to \infty$ (supporting Lemma 1.4, and
Remark 3.4 of the January 2026 version): there exist $a_1, a_2 > 0$, $b_1, b_2 \ge 0$, and
$t_0 \ge 0$ such that $a_1 g(t) - b_1 \le f(t) \le a_2 g(t) + b_2$ for all $|t| \ge t_0$. -/
def AsympInf (f g : ℝ → ℝ) : Prop :=
  ∃ a₁ > 0, ∃ a₂ > 0, ∃ b₁ ≥ 0, ∃ b₂ ≥ 0, ∃ t₀ ≥ 0,
    ∀ t : ℝ, t₀ ≤ |t| → a₁ * g t - b₁ ≤ f t ∧ f t ≤ a₂ * g t + b₂

/-- Characterization of `AsympInf`. -/
@[simp]
lemma asympInf_iff {f g : ℝ → ℝ} :
    AsympInf f g ↔
      ∃ a₁ > 0, ∃ a₂ > 0, ∃ b₁ ≥ 0, ∃ b₂ ≥ 0, ∃ t₀ ≥ 0,
        ∀ t : ℝ, t₀ ≤ |t| → a₁ * g t - b₁ ≤ f t ∧ f t ≤ a₂ * g t + b₂ :=
  Iff.rfl

/-- Regularly varying two-sided tail predicate (Definition 3.7 of the January 2026 version,
supporting Appendix A Item 8): a probability measure $\mu$ on $\mathbb{R}$ has a two-sided
regularly varying tail of index $\alpha > 0$ if $\mu(\{y : |y| > x\}) = x^{-\alpha} L(x)$ for
sufficiently large $x$, where $L$ is nonnegative and slowly varying at infinity. -/
def HasPaperRegVarTail (μ : Measure ℝ) (α : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < α ∧
    ∃ L : ℝ → ℝ, (∀ x : ℝ, 0 ≤ L x) ∧ Asymptotics.IsSlowlyVarying L ∧
      ∀ᶠ x in atTop, μ.real {y : ℝ | x < |y|} = x ^ (-α) * L x

/-- Characterization of `HasPaperRegVarTail`. -/
@[simp]
lemma hasPaperRegVarTail_iff {μ : Measure ℝ} {α : ℝ} :
    HasPaperRegVarTail μ α ↔
      IsProbabilityMeasure μ ∧ 0 < α ∧
        ∃ L : ℝ → ℝ, (∀ x : ℝ, 0 ≤ L x) ∧ Asymptotics.IsSlowlyVarying L ∧
          ∀ᶠ x in atTop, μ.real {y : ℝ | x < |y|} = x ^ (-α) * L x :=
  Iff.rfl

/-! ### 3. Core/Tail Truncation Objects and Standardized Sums -/

/-- The centered truncated variable
$X^{(R)} := (X - \mu)\mathbf{1}_{\{h(X) \le R\}} - \mathbb{E}[(X - \mu)\mathbf{1}_{\{h(X) \le R\}}]$
(Section 2, Remark 2.3; Lemma 4.1 of the January 2026 version, catalogued in Appendix A Item 3). -/
def coreTruncRV {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) (ω : Ω) : ℝ :=
  ({y : ℝ | h y ≤ R}.indicator (fun y ↦ y - P[X]) (X ω)) -
    ∫ ω', {y : ℝ | h y ≤ R}.indicator (fun y ↦ y - P[X]) (X ω') ∂P

/-- Unfolding identity for `coreTruncRV`. -/
lemma coreTruncRV_def {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) :
    coreTruncRV h X P R = fun ω ↦
      ({y : ℝ | h y ≤ R}.indicator (fun y ↦ y - P[X]) (X ω)) -
        ∫ ω', {y : ℝ | h y ≤ R}.indicator (fun y ↦ y - P[X]) (X ω') ∂P := by rfl

/-- Evaluation lemma for `coreTruncRV`. -/
@[simp]
lemma coreTruncRV_apply {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) (ω : Ω) :
    coreTruncRV h X P R ω =
      ({y : ℝ | h y ≤ R}.indicator (fun y ↦ y - P[X]) (X ω)) -
        ∫ ω', {y : ℝ | h y ≤ R}.indicator (fun y ↦ y - P[X]) (X ω') ∂P := by rfl

/-- The truncated third absolute moment
$M_3(R) := \mathbb{E}[|X - \mu|^3 \mathbf{1}_{\{h(X) \le R\}}]$
(Section 2; Proposition 3.11 of the January 2026 version). -/
def truncThirdMoment {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) : ℝ :=
  ∫ ω, {y : ℝ | h y ≤ R}.indicator (fun y ↦ |y - P[X]| ^ 3) (X ω) ∂P

/-- Unfolding identity for `truncThirdMoment`. -/
lemma truncThirdMoment_def {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) :
    truncThirdMoment h X P R =
      ∫ ω, {y : ℝ | h y ≤ R}.indicator (fun y ↦ |y - P[X]| ^ 3) (X ω) ∂P := by rfl

/-- Nonnegativity of `truncThirdMoment`. -/
theorem truncThirdMoment_nonneg {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ)
    (P : Measure Ω) (R : ℝ) :
    0 ≤ truncThirdMoment h X P R := by
  rw [truncThirdMoment_def]
  exact integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) _

/-- The truncated core variance $\tau_R^2 := \mathrm{Var}(X^{(R)})$
(Section 2; Lemma 4.1 of the January 2026 version, catalogued in Appendix A Item 3). -/
def truncCoreVar {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) : ℝ :=
  Var[coreTruncRV h X P R; P]

/-- Unfolding identity for `truncCoreVar`. -/
lemma truncCoreVar_def {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) :
    truncCoreVar h X P R = Var[coreTruncRV h X P R; P] := by rfl

/-- The $(2 + \delta)$-tail remainder
$\mathbb{E}[|X - \mu|^{2+\delta} \mathbf{1}_{\{h(X) > R\}}]$. -/
def tailRemainder {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (δ R : ℝ) : ℝ :=
  ∫ ω, {y : ℝ | R < h y}.indicator (fun y ↦ |y - P[X]| ^ (2 + δ)) (X ω) ∂P

/-- Unfolding identity for `tailRemainder`. -/
lemma tailRemainder_def {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ) (P : Measure Ω)
    (δ R : ℝ) :
    tailRemainder h X P δ R =
      ∫ ω, {y : ℝ | R < h y}.indicator (fun y ↦ |y - P[X]| ^ (2 + δ)) (X ω) ∂P := by rfl

/-- Nonnegativity of `tailRemainder`. -/
theorem tailRemainder_nonneg {Ω : Type*} [MeasurableSpace Ω] (h : ℝ → ℝ) (X : Ω → ℝ)
    (P : Measure Ω) (δ R : ℝ) :
    0 ≤ tailRemainder h X P δ R := by
  rw [tailRemainder_def]
  exact integral_nonneg fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Standardized partial sum $Z_n := \frac{1}{\sigma \sqrt{n}} \sum_{i=0}^{n-1} (X_i - \mu)$. -/
def stdPartialSum {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ)
    (ω : Ω) : ℝ :=
  (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])

/-- Unfolding identity for `stdPartialSum`. -/
lemma stdPartialSum_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    stdPartialSum X P n = fun ω ↦
      (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) := by rfl

/-- Evaluation lemma for `stdPartialSum`. -/
@[simp]
lemma stdPartialSum_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ)
    (ω : Ω) :
    stdPartialSum X P n ω =
      (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) := by rfl

/-! ### 4. Multivariate Weighted Kolmogorov Distance (Appendix A Item 4) -/

/-- Weighted multivariate Kolmogorov distance on $(\mathbb{R}^d, \le)$ (Definition 6.1 of the
January 2026 version, supporting Appendix A Item 4):
$d^{(d)}_{K,h,q}(F, G) := \sup_{x \in \mathbb{R}^d} (1 + h(x))^{-q} |F(x) - G(x)|$. -/
def multivariateWeightedKolmogorovDist {d : ℕ} (h : (Fin d → ℝ) → ℝ) (q : ℝ)
    (F G : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup (Set.range fun x : Fin d → ℝ ↦ (1 + h x) ^ (-q) * |F x - G x|)

/-- Unfolding identity for `multivariateWeightedKolmogorovDist`. -/
lemma multivariateWeightedKolmogorovDist_def {d : ℕ} (h : (Fin d → ℝ) → ℝ) (q : ℝ)
    (F G : (Fin d → ℝ) → ℝ) :
    multivariateWeightedKolmogorovDist h q F G =
      sSup (Set.range fun x : Fin d → ℝ ↦ (1 + h x) ^ (-q) * |F x - G x|) := by rfl

/-- Measure-level multivariate weighted Kolmogorov distance via `MeasureTheory.jointCdf`. -/
def multivariateWeightedKolmogorovMeasureDist {d : ℕ} (h : (Fin d → ℝ) → ℝ) (q : ℝ)
    (μ ν : Measure (Fin d → ℝ)) : ℝ :=
  multivariateWeightedKolmogorovDist h q (jointCdf μ) (jointCdf ν)

/-- Unfolding identity for `multivariateWeightedKolmogorovMeasureDist`. -/
lemma multivariateWeightedKolmogorovMeasureDist_def {d : ℕ} (h : (Fin d → ℝ) → ℝ) (q : ℝ)
    (μ ν : Measure (Fin d → ℝ)) :
    multivariateWeightedKolmogorovMeasureDist h q μ ν =
      multivariateWeightedKolmogorovDist h q (jointCdf μ) (jointCdf ν) := by rfl

/-! ### 5. Operational Hybrid Validation, Grid Robustness, VaR Centering & Bootstrap (Section 6) -/

/-- Hybrid acceptance rule (Section 6, reframed from Equation (8.1) of the January 2026 version):
accept iff $d_{K,h,q}(\widehat{F}_n, F_\theta) \le \varepsilon_{\mathrm{core}}$ and
$\mathcal{T}_{\mathrm{tail}}(\widehat{F}_n, F_\theta) \le \varepsilon_{\mathrm{tail}}$. -/
def hybridAccept (h : ℝ → ℝ) (q : ℝ) (tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (εCore εTail : ℝ) (Fhat Fmodel : ℝ → ℝ) : Prop :=
  weightedKolmogorovDist h q Fhat Fmodel ≤ εCore ∧ tailDiag Fhat Fmodel ≤ εTail

/-- Characterization of `hybridAccept`. -/
@[simp]
lemma hybridAccept_iff (h : ℝ → ℝ) (q : ℝ) (tailDiag : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (εCore εTail : ℝ) (Fhat Fmodel : ℝ → ℝ) :
    hybridAccept h q tailDiag εCore εTail Fhat Fmodel ↔
      weightedKolmogorovDist h q Fhat Fmodel ≤ εCore ∧ tailDiag Fhat Fmodel ≤ εTail :=
  Iff.rfl

/-- Worst-case grid robustness statistic $d_{\mathrm{rob}}(F, G) := \sup_{q \in Q} d_{K,h,q}(F, G)$
over a nonempty finite grid $Q$ (Section 6, reframed from Section 8.2 of the January 2026
version). -/
def gridRobustnessDist (h : ℝ → ℝ) (Q : Finset ℝ) (F G : ℝ → ℝ) : ℝ :=
  if hQ : Q.Nonempty then Q.sup' hQ fun q ↦ weightedKolmogorovDist h q F G else 0

/-- Unfolding identity for `gridRobustnessDist` on nonempty grids. -/
lemma gridRobustnessDist_eq_sup' {h : ℝ → ℝ} {Q : Finset ℝ} (hQ : Q.Nonempty) (F G : ℝ → ℝ) :
    gridRobustnessDist h Q F G = Q.sup' hQ fun q ↦ weightedKolmogorovDist h q F G := by
  rw [gridRobustnessDist]; split_ifs; rfl

/-- VaR-centered exhaustion $h_\alpha(t) := |t - \mathrm{VaR}_\alpha(F)|$, where
$\mathrm{VaR}_\alpha(F) = \mathrm{genInvCdf}\; F\; \alpha$ (Section 8.3 of the January 2026
version, retained in Appendix A Item 8). -/
def varCenteredExhaustion (F : ℝ → ℝ) (α t : ℝ) : ℝ :=
  |t - genInvCdf F α|

/-- Unfolding identity for `varCenteredExhaustion`. -/
lemma varCenteredExhaustion_def (F : ℝ → ℝ) (α t : ℝ) :
    varCenteredExhaustion F α t = |t - genInvCdf F α| := by rfl

/-- Evaluation lemma for `varCenteredExhaustion`. -/
@[simp]
lemma varCenteredExhaustion_apply (F : ℝ → ℝ) (α t : ℝ) :
    varCenteredExhaustion F α t = |t - genInvCdf F α| := by rfl

/-- Parametric bootstrap empirical $(1 - \alpha)$ critical value (Section 6, reframed from
Section 8.4 of the January 2026 version):
$c_{1-\alpha} := \inf\{x \in \mathbb{R} :
B^{-1} \sum_{b=0}^{B-1} \mathbf{1}\{d^{*(b)} \le x\} \ge 1 - \alpha\}$. -/
def bootstrapCriticalValue {B : ℕ} (dBoot : Fin B → ℝ) (α : ℝ) : ℝ :=
  sInf {x : ℝ | 1 - α ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0}

/-- Unfolding identity for `bootstrapCriticalValue`. -/
lemma bootstrapCriticalValue_def {B : ℕ} (dBoot : Fin B → ℝ) (α : ℝ) :
    bootstrapCriticalValue dBoot α =
      sInf {x : ℝ | 1 - α ≤ (B : ℝ)⁻¹ * ∑ b : Fin B, if dBoot b ≤ x then (1 : ℝ) else 0} := by
  rfl

/-- Approximate bootstrap $p$-value (Section 6, reframed from Section 8.4 of the January 2026
version):
$\widehat{p} := B^{-1} \sum_{b=0}^{B-1} \mathbf{1}\{d^{*(b)} \ge d_{\mathrm{obs}}\}$. -/
def bootstrapPValue {B : ℕ} (dBoot : Fin B → ℝ) (dObs : ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, if dObs ≤ dBoot b then (1 : ℝ) else 0

/-- Unfolding identity for `bootstrapPValue`. -/
lemma bootstrapPValue_def {B : ℕ} (dBoot : Fin B → ℝ) (dObs : ℝ) :
    bootstrapPValue dBoot dObs =
      (B : ℝ)⁻¹ * ∑ b : Fin B, if dObs ≤ dBoot b then (1 : ℝ) else 0 := by
  rfl

end Papers.arxiv_2601_04490
