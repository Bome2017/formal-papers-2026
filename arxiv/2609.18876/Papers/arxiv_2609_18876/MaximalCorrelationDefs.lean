module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18876.RankBallPosterior
public import PaperLib.Statistics.Dependence.Correlation

import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Maximal Correlation Definitions and Matrix Additive Characters (`arxiv-2609.18876`)

This module formalizes Definition 5, PMF expectation/variance/covariance
helpers, data-processing monotonicity of maximal correlation, and matrix additive character
orthogonality for Section 2.5 ("Maximal-Correlation Secrecy") of Alejandro Cohen, Rafael G. L.
D'Oliveira, and Alex Sprintson, *"Low-Rank Masking for Single-Server Matrix Multiplication"*
(`arXiv:2609.18876v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2609_18876.integral_pmf_top`, `Papers.arxiv_2609_18876.variance_pmf_top`,
  `Papers.arxiv_2609_18876.covariance_pmf_top`, `Papers.arxiv_2609_18876.sum_toReal_pmf`,
  `Papers.arxiv_2609_18876.sum_toReal_map_pmf`:
  expectation, variance, and covariance formulas for finite probability mass functions.
-  `Papers.arxiv_2609_18876.maxCorr`, `Papers.arxiv_2609_18876.maxCorr_def`,
  `Papers.arxiv_2609_18876.maxCorr_nonneg`,
  `Papers.arxiv_2609_18876.maxCorr_le_one`,
  `Papers.arxiv_2609_18876.abs_pearsonCorr_le_maxCorr`,
  `Papers.arxiv_2609_18876.maxCorr_map_snd_le`:
  Hirschfeld--Gebelein--Rényi maximal correlation $\rho_{\mathrm{m}}(M; \mathcal{T})$ on finite
  joint probability mass functions, its bounds, and post-processing monotonicity.
-  `Papers.arxiv_2609_18876.ProvidesSingleMaxCorrSecrecy`,
  `Papers.arxiv_2609_18876.ProvidesMaxCorrSecrecy`:
  $\rho$-maximal-correlation secrecy predicates for single-upload ($X = A + R$) and full-view
  ($\mathcal{T} = (X, Y, X Y)$) protocols under uniform inputs.
- `Papers.arxiv_2609_18876.matAddChar`, `Papers.arxiv_2609_18876.sum_star_matAddChar_mul`,
  `Papers.arxiv_2609_18876.sum_matAddChar_eq_ite`:
  matrix additive characters $\chi_H(M) = \psi(\sum_{i,j} H_{ij} M_{ij})$ and character
  orthogonality over finite fields.

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.5:
  - `\label{def:correlation}` (lines 185–191): `Papers.arxiv_2609_18876.maxCorr`,
    `Papers.arxiv_2609_18876.ProvidesSingleMaxCorrSecrecy`,
    `Papers.arxiv_2609_18876.ProvidesMaxCorrSecrecy`.
  - `\label{thm:rho}` & `\label{thm:converse}` (lines 213, 250–257):
    `Papers.arxiv_2609_18876.maxCorr_map_snd_le`, `Papers.arxiv_2609_18876.matAddChar`,
    `Papers.arxiv_2609_18876.sum_star_matAddChar_mul`,
    `Papers.arxiv_2609_18876.sum_matAddChar_eq_ite`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal Matrix

/-! ### Section 1: Finite-PMF Moments and Maximal Correlation (Definition 5) -/

section MaximalCorrelation

private lemma memLp_pmf_top {Ω : Type*} [Finite Ω] (p : PMF Ω) (f : Ω → ℝ) :
    MeasureTheory.MemLp (m0 := ⊤) f 2 (@PMF.toMeasure Ω ⊤ p) := by
  have hdisc : @DiscreteMeasurableSpace Ω ⊤ := @DiscreteMeasurableSpace.mk Ω ⊤ (fun _ ↦ trivial)
  have hprob : @MeasureTheory.IsProbabilityMeasure Ω ⊤ (@PMF.toMeasure Ω ⊤ p) :=
    @PMF.toMeasure.isProbabilityMeasure Ω ⊤ p
  have hfin : @MeasureTheory.IsFiniteMeasure Ω ⊤ (@PMF.toMeasure Ω ⊤ p) :=
    ⟨by rw [@MeasureTheory.IsProbabilityMeasure.measure_univ Ω ⊤ _ hprob]; exact ENNReal.one_lt_top⟩
  exact @MeasureTheory.MemLp.of_discrete (α := Ω) (F := ℝ) (m0 := ⊤) (f := f) (p := 2)
    (μ := @PMF.toMeasure Ω ⊤ p) _ hdisc _ hfin

/-- Expectation of `f : Ω → ℝ` under `@PMF.toMeasure Ω ⊤ p` on a finite type `Ω`. -/
lemma integral_pmf_top {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) :
    MeasureTheory.integral (μ := @PMF.toMeasure Ω ⊤ p) f =
      ∑ ω : Ω, (p ω).toReal * f ω := by
  have hsing : @MeasurableSingletonClass Ω ⊤ := @MeasurableSingletonClass.mk Ω ⊤ (fun _ ↦ trivial)
  have hprob : @MeasureTheory.IsProbabilityMeasure Ω ⊤ (@PMF.toMeasure Ω ⊤ p) :=
    @PMF.toMeasure.isProbabilityMeasure Ω ⊤ p
  have hfin : @MeasureTheory.IsFiniteMeasure Ω ⊤ (@PMF.toMeasure Ω ⊤ p) :=
    ⟨by rw [@MeasureTheory.IsProbabilityMeasure.measure_univ Ω ⊤ _ hprob]; exact ENNReal.one_lt_top⟩
  have hint : MeasureTheory.Integrable f (@PMF.toMeasure Ω ⊤ p) :=
    @MeasureTheory.Integrable.of_finite (α := Ω) (β := ℝ) (m := ⊤)
      (μ := @PMF.toMeasure Ω ⊤ p) (f := f) _ _ hsing hfin
  rw [MeasureTheory.integral_fintype (mX := ⊤) (μ := @PMF.toMeasure Ω ⊤ p) hint]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [@MeasureTheory.measureReal_def Ω ⊤ (@PMF.toMeasure Ω ⊤ p) {ω},
    @PMF.toMeasure_apply_singleton Ω ⊤ p ω trivial, smul_eq_mul]

/-- Variance of `f : Ω → ℝ` under `@PMF.toMeasure Ω ⊤ p` on a finite type `Ω`. -/
lemma variance_pmf_top {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℝ) :
    @ProbabilityTheory.variance Ω ⊤ f (@PMF.toMeasure Ω ⊤ p) =
      (∑ ω : Ω, (p ω).toReal * f ω ^ 2) - (∑ ω : Ω, (p ω).toReal * f ω) ^ 2 := by
  have hprob : @MeasureTheory.IsProbabilityMeasure Ω ⊤ (@PMF.toMeasure Ω ⊤ p) :=
    @PMF.toMeasure.isProbabilityMeasure Ω ⊤ p
  rw [@ProbabilityTheory.variance_eq_sub Ω ⊤ (@PMF.toMeasure Ω ⊤ p) hprob f
    (memLp_pmf_top p f)]
  change MeasureTheory.integral (μ := @PMF.toMeasure Ω ⊤ p) (fun ω ↦ f ω ^ 2) -
      (MeasureTheory.integral (μ := @PMF.toMeasure Ω ⊤ p) f) ^ 2 = _
  rw [integral_pmf_top p (fun ω ↦ f ω ^ 2), integral_pmf_top p f]

/-- Covariance of `f, g : Ω → ℝ` under `@PMF.toMeasure Ω ⊤ p` on a finite type `Ω`. -/
lemma covariance_pmf_top {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f g : Ω → ℝ) :
    @ProbabilityTheory.covariance Ω ⊤ f g (@PMF.toMeasure Ω ⊤ p) =
      (∑ ω : Ω, (p ω).toReal * (f ω * g ω)) -
        (∑ ω : Ω, (p ω).toReal * f ω) * (∑ ω : Ω, (p ω).toReal * g ω) := by
  have hprob : @MeasureTheory.IsProbabilityMeasure Ω ⊤ (@PMF.toMeasure Ω ⊤ p) :=
    @PMF.toMeasure.isProbabilityMeasure Ω ⊤ p
  rw [@ProbabilityTheory.covariance_eq_sub Ω ⊤ f g (@PMF.toMeasure Ω ⊤ p) hprob
    (memLp_pmf_top p f) (memLp_pmf_top p g)]
  change MeasureTheory.integral (μ := @PMF.toMeasure Ω ⊤ p) (fun ω ↦ f ω * g ω) -
      MeasureTheory.integral (μ := @PMF.toMeasure Ω ⊤ p) f *
        MeasureTheory.integral (μ := @PMF.toMeasure Ω ⊤ p) g = _
  rw [integral_pmf_top p (fun ω ↦ f ω * g ω), integral_pmf_top p f, integral_pmf_top p g]

/-- Total real probability mass of a PMF on a finite type equals `1`. -/
lemma sum_toReal_pmf {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    ∑ ω : Ω, (p ω).toReal = 1 := by
  have htsum : (∑ ω : Ω, p ω) = 1 := (tsum_fintype p).symm.trans (PMF.tsum_coe p)
  rw [← ENNReal.toReal_sum fun ω _ ↦ p.apply_ne_top ω, htsum, ENNReal.toReal_one]

/-- Pushforward expectation formula for `p.map f` on finite types. -/
lemma sum_toReal_map_pmf {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map f) b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have hterm : ∀ b : β, ((p.map f) b).toReal =
      ∑ a : α, if b = f a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact p.apply_ne_top a; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : b = f a
    · simp [h]
    · simp [h]
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

/-- **Definition 5**: The maximal correlation
$\rho_{\mathrm{m}}(M; \mathcal{T})$ of a finite joint distribution `pMT : PMF (α × β)` is the
supremum of $|\mathrm{Corr}(f(M), g(\mathcal{T}))|$ over real-valued functions $f : \alpha \to
\mathbb{R}$ and $g : \beta \to \mathbb{R}$ for which $f(M)$ and $g(\mathcal{T})$ have strictly
positive variance. -/
noncomputable def maxCorr {α β : Type*}
    (pMT : PMF (α × β)) : ℝ :=
  sSup {r : ℝ | ∃ (f : α → ℝ) (g : β → ℝ),
    0 < @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ f ω.1) (@PMF.toMeasure (α × β) ⊤ pMT) ∧
    0 < @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ g ω.2) (@PMF.toMeasure (α × β) ⊤ pMT) ∧
    r = |@ProbabilityTheory.pearsonCorr (α × β) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2)
      (@PMF.toMeasure (α × β) ⊤ pMT)|}

/-- Definitional unfolding of `maxCorr`. -/
theorem maxCorr_def {α β : Type*} (pMT : PMF (α × β)) :
    maxCorr pMT =
      sSup {r : ℝ | ∃ (f : α → ℝ) (g : β → ℝ),
        0 < @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ f ω.1)
          (@PMF.toMeasure (α × β) ⊤ pMT) ∧
        0 < @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ g ω.2)
          (@PMF.toMeasure (α × β) ⊤ pMT) ∧
        r = |@ProbabilityTheory.pearsonCorr (α × β) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2)
          (@PMF.toMeasure (α × β) ⊤ pMT)|} := rfl

private lemma abs_pearsonCorr_pmf_le_one {α β : Type*} [Finite α] [Finite β]
    (pMT : PMF (α × β)) (f : α → ℝ) (g : β → ℝ) :
    |@ProbabilityTheory.pearsonCorr (α × β) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2)
      (@PMF.toMeasure (α × β) ⊤ pMT)| ≤ 1 := by
  have hprob : @MeasureTheory.IsProbabilityMeasure (α × β) ⊤ (@PMF.toMeasure (α × β) ⊤ pMT) :=
    @PMF.toMeasure.isProbabilityMeasure (α × β) ⊤ pMT
  have hfin : @MeasureTheory.IsFiniteMeasure (α × β) ⊤ (@PMF.toMeasure (α × β) ⊤ pMT) :=
    ⟨by rw [@MeasureTheory.IsProbabilityMeasure.measure_univ (α × β) ⊤ _ hprob]
        exact ENNReal.one_lt_top⟩
  exact @ProbabilityTheory.abs_pearsonCorr_le_one (α × β) ⊤
    (fun ω ↦ f ω.1) (fun ω ↦ g ω.2) (@PMF.toMeasure (α × β) ⊤ pMT) hfin
    (memLp_pmf_top pMT (fun ω ↦ f ω.1)) (memLp_pmf_top pMT (fun ω ↦ g ω.2))

/-- Maximal correlation `maxCorr pMT` is always nonnegative. -/
theorem maxCorr_nonneg {α β : Type*} (pMT : PMF (α × β)) :
    0 ≤ maxCorr pMT := by
  rw [maxCorr_def]
  refine Real.sSup_nonneg fun r hr ↦ ?_
  rcases hr with ⟨_, _, _, _, rfl⟩
  exact abs_nonneg _

/-- Maximal correlation `maxCorr pMT` is at most `1`. -/
theorem maxCorr_le_one {α β : Type*} [Finite α] [Finite β] (pMT : PMF (α × β)) :
    maxCorr pMT ≤ 1 := by
  rw [maxCorr_def]
  refine Real.sSup_le (fun r hr ↦ ?_) zero_le_one
  rcases hr with ⟨f, g, _, _, rfl⟩
  exact abs_pearsonCorr_pmf_le_one pMT f g

/-- For any real-valued functions `f : α → ℝ` and `g : β → ℝ`, the absolute Pearson correlation
`|Corr(f(M), g(T))|` is bounded above by `maxCorr pMT`. -/
theorem abs_pearsonCorr_le_maxCorr {α β : Type*} [Finite α] [Finite β]
    (pMT : PMF (α × β)) (f : α → ℝ) (g : β → ℝ) :
    |@ProbabilityTheory.pearsonCorr (α × β) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ g ω.2)
      (@PMF.toMeasure (α × β) ⊤ pMT)| ≤ maxCorr pMT := by
  let μ := @PMF.toMeasure (α × β) ⊤ pMT
  let X : α × β → ℝ := fun ω ↦ f ω.1
  let Y : α × β → ℝ := fun ω ↦ g ω.2
  by_cases hV : 0 < @ProbabilityTheory.variance (α × β) ⊤ X μ ∧
      0 < @ProbabilityTheory.variance (α × β) ⊤ Y μ
  · rw [maxCorr_def]
    refine le_csSup ⟨1, fun r hr ↦ ?_⟩ ⟨f, g, hV.1, hV.2, rfl⟩
    rcases hr with ⟨f', g', _, _, rfl⟩
    exact abs_pearsonCorr_pmf_le_one pMT f' g'
  · have hzero : @ProbabilityTheory.pearsonCorr (α × β) ⊤ X Y μ = 0 := by
      rw [ProbabilityTheory.pearsonCorr_def]
      rw [not_and_or] at hV
      rcases hV with hVX | hVY
      · have hle : @ProbabilityTheory.variance (α × β) ⊤ X μ ≤ 0 := not_lt.mp hVX
        have heq : @ProbabilityTheory.variance (α × β) ⊤ X μ = 0 :=
          le_antisymm hle (ProbabilityTheory.variance_nonneg X μ)
        simp [heq]
      · have hle : @ProbabilityTheory.variance (α × β) ⊤ Y μ ≤ 0 := not_lt.mp hVY
        have heq : @ProbabilityTheory.variance (α × β) ⊤ Y μ = 0 :=
          le_antisymm hle (ProbabilityTheory.variance_nonneg Y μ)
        simp [heq]
    rw [hzero, abs_zero]
    exact maxCorr_nonneg pMT

/-- Data-processing monotonicity of maximal correlation under post-processing the observation:
$\rho_{\mathrm{m}}(M; \pi(\mathcal{T})) \le \rho_{\mathrm{m}}(M; \mathcal{T})$ for any map
$\pi : \beta \to \gamma$. -/
theorem maxCorr_map_snd_le {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (pMT : PMF (α × β)) (π : β → γ) :
    maxCorr (pMT.map fun ω ↦ (ω.1, π ω.2)) ≤ maxCorr pMT := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  let qMT : PMF (α × γ) := pMT.map fun ω ↦ (ω.1, π ω.2)
  have hint : ∀ u : α × γ → ℝ,
      ∑ z, (qMT z).toReal * u z = ∑ ω, (pMT ω).toReal * u (ω.1, π ω.2) := fun u ↦
    sum_toReal_map_pmf pMT (fun ω ↦ (ω.1, π ω.2)) u
  rw [maxCorr_def]
  refine Real.sSup_le (fun r hr ↦ ?_) (maxCorr_nonneg pMT)
  rcases hr with ⟨f, h, _, _, rfl⟩
  have hVf : @ProbabilityTheory.variance (α × γ) ⊤ (fun z ↦ f z.1) (@PMF.toMeasure _ ⊤ qMT) =
      @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ f ω.1) (@PMF.toMeasure _ ⊤ pMT) := by
    rw [variance_pmf_top, variance_pmf_top, hint (fun z ↦ f z.1 ^ 2), hint (fun z ↦ f z.1)]
  have hVh : @ProbabilityTheory.variance (α × γ) ⊤ (fun z ↦ h z.2) (@PMF.toMeasure _ ⊤ qMT) =
      @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ h (π ω.2)) (@PMF.toMeasure _ ⊤ pMT) := by
    rw [variance_pmf_top, variance_pmf_top, hint (fun z ↦ h z.2 ^ 2), hint (fun z ↦ h z.2)]
  have hcov : @ProbabilityTheory.covariance (α × γ) ⊤ (fun z ↦ f z.1) (fun z ↦ h z.2)
      (@PMF.toMeasure _ ⊤ qMT) =
      @ProbabilityTheory.covariance (α × β) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ h (π ω.2))
        (@PMF.toMeasure _ ⊤ pMT) := by
    rw [covariance_pmf_top, covariance_pmf_top, hint (fun z ↦ f z.1 * h z.2),
      hint (fun z ↦ f z.1), hint (fun z ↦ h z.2)]
  have hcorr : |@ProbabilityTheory.pearsonCorr (α × γ) ⊤ (fun z ↦ f z.1) (fun z ↦ h z.2)
      (@PMF.toMeasure _ ⊤ qMT)| =
      |@ProbabilityTheory.pearsonCorr (α × β) ⊤ (fun ω ↦ f ω.1) (fun ω ↦ h (π ω.2))
        (@PMF.toMeasure _ ⊤ pMT)| := by
    rw [ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def, hcov, hVf, hVh]
  rw [hcorr]
  exact abs_pearsonCorr_le_maxCorr pMT f (fun b ↦ h (π b))

/-- **Definition 5 (`\label{def:correlation}`, single-upload)**: A masking method `method` with
parameters `(n, r)` over `F` provides $\rho$-maximal-correlation secrecy for a single upload if
$\rho_{\mathrm{m}}(A; A + R) \le \rho$ when $A$ is uniform over $F^{n \times n}$. -/
def ProvidesSingleMaxCorrSecrecy (method : MaskSamplingMethod) (n r : ℕ)
    (F : Type*) [Field F] [Fintype F] (ρ : ℝ) : Prop :=
  maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
    (maskPMF n n F r method)) ≤ ρ

/-- Definitional unfolding of `ProvidesSingleMaxCorrSecrecy`. -/
theorem providesSingleMaxCorrSecrecy_def (method : MaskSamplingMethod) (n r : ℕ)
    (F : Type*) [Field F] [Fintype F] (ρ : ℝ) :
    ProvidesSingleMaxCorrSecrecy method n r F ρ =
      (maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
        (maskPMF n n F r method)) ≤ ρ) := rfl

/-- Characterization of `ProvidesSingleMaxCorrSecrecy`. -/
@[simp, grind =]
theorem providesSingleMaxCorrSecrecy_iff (method : MaskSamplingMethod) (n r : ℕ)
    (F : Type*) [Field F] [Fintype F] (ρ : ℝ) :
    ProvidesSingleMaxCorrSecrecy method n r F ρ ↔
      maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
        (maskPMF n n F r method)) ≤ ρ := Iff.rfl

/-- **Definition 5 (`\label{def:correlation}`, full server view)**: A masking method `method` with
parameters `(n, r)` over `F` provides $\rho$-maximal-correlation secrecy against the complete
server view $\mathcal{T} = (X, Y, X Y)$ if $\rho_{\mathrm{m}}((A, B); \mathcal{T}) \le \rho$
when $(A, B)$ is uniform over $F^{n \times n} \times F^{n \times n}$. -/
def ProvidesMaxCorrSecrecy (method : MaskSamplingMethod) (n r : ℕ)
    (F : Type*) [Field F] [Fintype F] (ρ : ℝ) : Prop :=
  maxCorr (pairFullViewPMF
    (PMF.uniformFintype (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (maskPMF n n F r method) (maskPMF n n F r method)) ≤ ρ

/-- Definitional unfolding of `ProvidesMaxCorrSecrecy`. -/
theorem providesMaxCorrSecrecy_def (method : MaskSamplingMethod) (n r : ℕ)
    (F : Type*) [Field F] [Fintype F] (ρ : ℝ) :
    ProvidesMaxCorrSecrecy method n r F ρ =
      (maxCorr (pairFullViewPMF
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
        (maskPMF n n F r method) (maskPMF n n F r method)) ≤ ρ) := rfl

/-- Characterization of `ProvidesMaxCorrSecrecy`. -/
@[simp, grind =]
theorem providesMaxCorrSecrecy_iff (method : MaskSamplingMethod) (n r : ℕ)
    (F : Type*) [Field F] [Fintype F] (ρ : ℝ) :
    ProvidesMaxCorrSecrecy method n r F ρ ↔
      maxCorr (pairFullViewPMF
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
        (maskPMF n n F r method) (maskPMF n n F r method)) ≤ ρ := Iff.rfl

end MaximalCorrelation

/-! ### Section 2: Matrix Additive Characters and Orthogonality -/

section MatrixCharacters

/-- Matrix additive character $\chi_H(M) = \psi\bigl(\sum_{i,j} H_{ij} M_{ij}\bigr)$ for
$H, M \in F^{m \times n}$ and an additive character $\psi : F \to \mathbb{C}$. -/
def matAddChar {m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (H M : Matrix (Fin m) (Fin n) F) : ℂ :=
  ψ (∑ i, ∑ j, H i j * M i j)

/-- Definitional unfolding of `matAddChar`. -/
theorem matAddChar_def {m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (H M : Matrix (Fin m) (Fin n) F) :
    matAddChar ψ H M = ψ (∑ i, ∑ j, H i j * M i j) := rfl

@[simp]
theorem matAddChar_zero_left {m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (M : Matrix (Fin m) (Fin n) F) :
    matAddChar ψ 0 M = 1 := by
  simp [matAddChar_def]

@[simp]
theorem matAddChar_zero_right {m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (H : Matrix (Fin m) (Fin n) F) :
    matAddChar ψ H 0 = 1 := by
  simp [matAddChar_def]

/-- Left additivity of matrix additive characters: $\chi_{H_1 + H_2}(M) = \chi_{H_1}(M)
\chi_{H_2}(M)$. -/
theorem matAddChar_add_left {m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (H₁ H₂ M : Matrix (Fin m) (Fin n) F) :
    matAddChar ψ (H₁ + H₂) M = matAddChar ψ H₁ M * matAddChar ψ H₂ M := by
  simp only [matAddChar_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
    ψ.map_add_eq_mul]

/-- Right additivity of matrix additive characters: $\chi_H(M_1 + M_2) = \chi_H(M_1)
\chi_H(M_2)$. -/
theorem matAddChar_add_right {m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (H M₁ M₂ : Matrix (Fin m) (Fin n) F) :
    matAddChar ψ H (M₁ + M₂) = matAddChar ψ H M₁ * matAddChar ψ H M₂ := by
  simp only [matAddChar_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
    ψ.map_add_eq_mul]

/-- Complex conjugation of a matrix additive character negates the frequency matrix:
$\overline{\chi_H(M)} = \chi_{-H}(M)$. -/
theorem star_matAddChar {m n : ℕ} {F : Type*} [CommRing F] [Finite F]
    (ψ : AddChar F ℂ) (H M : Matrix (Fin m) (Fin n) F) :
    star (matAddChar ψ H M) = matAddChar ψ (-H) M := by
  rw [matAddChar_def, matAddChar_def, Complex.star_def, ← AddChar.map_neg_eq_conj]
  congr 1
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Every matrix additive character takes values on the unit circle: $\|\chi_H(M)\| = 1$. -/
theorem norm_matAddChar {m n : ℕ} {F : Type*} [CommRing F] [Finite F]
    (ψ : AddChar F ℂ) (H M : Matrix (Fin m) (Fin n) F) :
    ‖matAddChar ψ H M‖ = 1 := by
  rw [matAddChar_def]
  exact AddChar.norm_apply ψ _

/-- Symmetry of the matrix character pairing: $\chi_H(M) = \chi_M(H)$. -/
theorem matAddChar_comm {m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (H M : Matrix (Fin m) (Fin n) F) :
    matAddChar ψ H M = matAddChar ψ M H := by
  simp only [matAddChar_def, mul_comm]

/-- Left multiplication adjointness: $\chi_H(L M) = \chi_{L^T H}(M)$. -/
theorem matAddChar_mul_left {k m n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (L : Matrix (Fin k) (Fin m) F) (H : Matrix (Fin k) (Fin n) F)
    (M : Matrix (Fin m) (Fin n) F) :
    matAddChar ψ H (L * M) = matAddChar ψ (Lᵀ * H) M := by
  rw [matAddChar_def, matAddChar_def]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- Right multiplication adjointness: $\chi_H(M R) = \chi_{H R^T}(M)$. -/
theorem matAddChar_mul_right {m n k : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (H : Matrix (Fin m) (Fin k) F) (M : Matrix (Fin m) (Fin n) F)
    (R : Matrix (Fin n) (Fin k) F) :
    matAddChar ψ H (M * R) = matAddChar ψ (H * Rᵀ) M := by
  rw [matAddChar_def, matAddChar_def]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_comm (M i l) (R l j)]

private def matFunEquiv (m n : ℕ) (F : Type*) :
    Matrix (Fin m) (Fin n) F ≃ (Fin m × Fin n → F) where
  toFun M ij := M ij.1 ij.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv M := by ext i j; rfl
  right_inv f := by ext ⟨i, j⟩; rfl

/-- Orthogonality of matrix additive characters over a finite field:
$\sum_{M \in F^{m \times n}} \overline{\chi_{H_1}(M)} \chi_{H_2}(M) =
\mathbf{1}\{H_1 = H_2\} \cdot |F|^{mn}$. -/
theorem sum_star_matAddChar_mul {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (H₁ H₂ : Matrix (Fin m) (Fin n) F) :
    ∑ M : Matrix (Fin m) (Fin n) F, star (matAddChar ψ H₁ M) * matAddChar ψ H₂ M =
      (by
        classical
        exact if H₁ = H₂ then (Fintype.card F : ℂ) ^ (m * n) else 0) := by
  classical
  have hprod : ∀ M : Matrix (Fin m) (Fin n) F,
      star (matAddChar ψ H₁ M) * matAddChar ψ H₂ M = matAddChar ψ (H₂ - H₁) M := fun M ↦ by
    rw [star_matAddChar, ← matAddChar_add_left, neg_add_eq_sub]
  simp_rw [hprod]
  let e := matFunEquiv m n F
  have hdot : ∀ M : Matrix (Fin m) (Fin n) F,
      matAddChar ψ (H₂ - H₁) M = ψ (e (H₂ - H₁) ⬝ᵥ e M) := fun M ↦ by
    rw [matAddChar_def]
    congr 1
    rw [dotProduct, Fintype.sum_prod_type]
    rfl
  simp_rw [hdot]
  rw [Fintype.sum_equiv e (fun M ↦ ψ (e (H₂ - H₁) ⬝ᵥ e M))
    (fun z ↦ ψ (e (H₂ - H₁) ⬝ᵥ z)) (fun _ ↦ rfl)]
  rw [AddChar.sum_apply_dotProduct (AddChar.IsPrimitive.of_ne_one hψ) (e (H₂ - H₁))]
  have heq : e (H₂ - H₁) = 0 ↔ H₁ = H₂ := by
    constructor
    · intro h
      have hsub : H₂ - H₁ = 0 := e.injective (by
        ext ⟨i, j⟩
        exact congr_fun h (i, j))
      exact (sub_eq_zero.mp hsub).symm
    · rintro rfl
      ext ⟨i, j⟩
      simp [e, matFunEquiv]
  simp [heq, Fintype.card_prod, Fintype.card_fin]

/-- Total sum of a nontrivial matrix additive character over $F^{m \times n}$:
$\sum_{M \in F^{m \times n}} \chi_H(M) = \mathbf{1}\{H = 0\} \cdot |F|^{mn}$. -/
theorem sum_matAddChar_eq_ite {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (H : Matrix (Fin m) (Fin n) F) :
    ∑ M : Matrix (Fin m) (Fin n) F, matAddChar ψ H M =
      (by
        classical
        exact if H = 0 then (Fintype.card F : ℂ) ^ (m * n) else 0) := by
  classical
  have h := sum_star_matAddChar_mul ψ hψ (0 : Matrix (Fin m) (Fin n) F) H
  simpa [eq_comm] using h

end MatrixCharacters

end

end Papers.arxiv_2609_18876
